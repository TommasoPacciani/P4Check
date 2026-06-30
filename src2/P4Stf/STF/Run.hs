{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Concrete STF replay against the @src2@ evaluator.
--
-- An @.stf@ test is a temporal trace: control-plane setup ('add'/'setdefault'),
-- a sequence of input @packet@s, and @expect@ed outputs. This module maps a
-- parsed 'STF.STFFile' onto the unified input model ('RunInput' + per-packet
-- 'PacketInput'), drives the device through the exposed step primitives, and
-- compares the produced 'OutCopy' set against the expectations.
--
-- Driving (DEC #2 / Option B): the core exposes the single-packet step
-- primitives ('Driver.prepareP4' → 'p4Instantiate' / 'p4Step'); sequencing them
-- into a trace is the application's job, so the fold lives here. The persistent
-- (register/counter/meter) state threads across steps via the 'StateT' inside a
-- single 'runIWithContext'; the @'C@ base monad collapses with 'runIdentity'.
--
-- Coverage is gradual: the control plane currently maps table entries and
-- default-action overrides; an @.stf@ using any other directive is reported by
-- 'stfUnsupported' so the harness can skip it explicitly rather than mis-run it.
module STF.Run
  ( StfVerdict(..)
  , StfRun(..)
  , stfToControlPlaneInput
  , stfRunInput
  , stfPacketInputs
  , tableSchemas
  , stfUnsupported
  , runStf
  , stfReplayRung
  , checkStf
  , cpStmt
  , litExpr
  , mkActionRef
  ) where

import Data.Bits (shiftR)
import Data.Either (isLeft)
import Data.Functor.Identity (runIdentity)
import Data.List (intercalate, nub, findIndex, find, isInfixOf)
import Data.Maybe (fromMaybe)
import Data.Char (toLower)
import Control.Applicative ((<|>))
import System.FilePath (takeFileName)
import Data.Word (Word8)
import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Text.Megaparsec.Pos (initialPos)
import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import qualified Core as C
import qualified STF.Ast as STF
import ControlPlane (CPExt(..), CPProgram)

import Foundation.Type (Error, InterpError(..), VType(..), ValType, ExprTy(..))
import Eval.ParserFuel (typeWidthBits)
import Runtime.Ops (toIdent, someBVWidth, mkConWordN)
import Runtime.Value (Value(..), OutCopy(..), EmittedPacket(..), Packet(..), packetCursorFromBytes)
import Runtime.Value.Conversion (serializedBitsToBytes)
import Runtime.Packet (emittedPacketCursor)
import Runtime.Extern (registerReadById, registerWriteById)
import Runtime.Stateful.Instance (eiCarrier)
import Foundation.Stateful (StatefulSchemaId, StatefulKind(..), cElemType)
import Runtime.Env
  ( RunConfig(..)
  , MissingInputPolicy(..)
  , ControlPlaneInput(..), emptyControlPlaneInput
  , ReplicationConfig(..), Replica(..), MirrorSession(..)
  , AssocMap, EvalContext(..), StaticContext(..), TableDenotation(..), TableShape(..), TableAction(..)
  , controlPlaneTableNameMatches, controlPlaneKeyNameMatches, controlPlaneActionNameMatches
  , resolveStatefulSchemaId, lookupStatefulSchemaStatic, interpError
  , emptyConfig, rtPersistentState )
import Runtime.Monad (runIWithContext)
import Eval.Input (PacketInput(..), RunInput(..), SeedMode(..), seedPersistentState)
import Driver (prepareP4At, requireRung, PreparedP4(..), RunP4Error(..), Rung(..), RungChoice(..))
import Runtime.Target (archOfTarget)

--------------------------------------------------------------------------------
-- Control plane: STF table data -> ControlPlaneConfig
--------------------------------------------------------------------------------

-- | Convert STF table entries, default actions, and packet-replication
-- directives into the fixed control-plane input. Entries are grouped by
-- (fully-qualified) table name, preserving the first-occurrence order of tables
-- and the insertion order of rows within a table. Replication directives
-- (bmv2 multicast + clone/mirror sessions) become 'cpcReplication'.
-- | Convert STF packet-replication directives into the folded control-plane
-- input. Table entries and default actions flow through the per-epoch
-- 'CPProgram' (see 'stfEpochs'/'cpAdd'), not this run-level input; only the
-- replication directives (bmv2 multicast + clone/mirror sessions) live here, as
-- 'cpiReplication'.
stfToControlPlaneInput :: STF.STFFile -> ControlPlaneInput 'C
stfToControlPlaneInput stf = emptyControlPlaneInput
  { cpiReplication = stfReplication
  }
  where
    -- Packet replication from STF control-plane directives. bmv2 multicast:
    -- 'mc_node_create' assigns node handles in creation order (0-based), each
    -- carrying a replica id and a port list; 'mc_node_associate' links a node to
    -- a group; a group's replica set is the union of its nodes' (rid, port).
    -- 'mirroring_add' is a single-port clone session (one replica, rid 0);
    -- 'mirroring_add_mc' indirects a session to a multicast group.
    stfReplication :: ReplicationConfig
    stfReplication = ReplicationConfig
      { replMcastGroups    = [ (g, groupReplicas g) | STF.McMgrpCreate g <- mcCmds ]
      , replMirrorSessions = [ (STF.meSession e, MirrorSession [Replica 0 (STF.mePort e) 0 Nothing Nothing] Nothing False)
                             | e <- STF.stfMirroringEntries stf ]
      , replMirrorMcGroups = [ (STF.mmeSession e, STF.mmeGroup e) | e <- STF.stfMirrorMcCmds stf ]
      }
      where
        mcCmds = STF.stfMulticastCmds stf
        nodes  = zip [0 :: Integer ..] [ (rid, ports) | STF.McNodeCreate rid ports <- mcCmds ]
        groupReplicas g =
          concat [ [ Replica rid p 0 Nothing Nothing | p <- ports ]
                 | STF.McNodeAssociate g' h <- mcCmds, g' == g
                 , Just (rid, ports) <- [lookup h nodes] ]

--------------------------------------------------------------------------------
-- Control plane: STF directives -> per-epoch CPProgram (the live input model)
--------------------------------------------------------------------------------

-- | The per-table key/action schema the control-plane converter needs,
-- projected from the prepared static context.
tableSchemas :: PreparedP4 mode -> AssocMap P4.Name TableShape
tableSchemas p = [ (n, tdShape td) | (n, td) <- scTables (ecStatic (p4Context p)) ]

-- | Walk the STF statements in source order; each input @packet@ carries the
-- control-plane commands issued since the previous packet (interleaved
-- control-plane reconfiguration). Directives after the last packet are dropped.
stfEpochs :: AssocMap P4.Name TableShape -> STF.STFFile -> Either Error [(CPProgram, STF.PacketIO)]
stfEpochs sch = go [] . STF.stfStatements
  where
    go acc (STF.StmtTableAdd   te : r) = do
      stmt <- cpAdd sch te
      go (acc ++ [stmt]) r
    go acc (STF.StmtSetDefault da : r) = do
      stmt <- cpSetDefault sch da
      go (acc ++ [stmt]) r
    go acc (STF.StmtPacket p@STF.PacketIn{} : r) =
      ((acc, p) :) <$> go [] r
    go acc (_ : r)                     = go acc r
    go _   []                          = Right []

stfError :: String -> Either Error a
stfError = Left . Right . InterpError

-- | A synthesized source location for control-plane IR built from an STF file.
stfLoc :: P4.Location
stfLoc = initialPos "<stf>"

-- | Wrap a control-plane op as a Core statement (the @EArch@ extension hole).
cpStmt :: CPExt -> C.Stmt CPExt
cpStmt op = C.Stmt stfLoc (C.SExpr (C.Expr (C.Ann TVoid stfLoc) (C.EArch op)))

-- | A typed Core literal: a bool for a @bool@ column\/argument, an integer
-- otherwise (the value/mask STF carries is always an integer).
litExpr :: ValType -> Integer -> C.Expr CPExt
litExpr ty v = C.Expr (C.Ann (TVal ty) stfLoc) (C.ELit lit)
  where lit = case ty of TBool -> C.LBool (v /= 0); _ -> C.LInt v

-- | Resolve an STF (bare or partially-qualified) table name to its qualified
-- 'scTables' key — which is also the key the apply reads by, so the stored entry
-- is found — and the schema. Fails loud on an unknown table.
resolveTable :: AssocMap P4.Name TableShape -> String -> Either Error (P4.Name, TableShape)
resolveTable sch t =
  case [ (idKey, sh) | (idKey, sh) <- sch, controlPlaneTableNameMatches t (tsControlName sh) ] of
    [ns]     -> Right ns                       -- identity key (scTables key) + shape
    []       -> stfError ("stf: command on unknown table " ++ t)
    _        -> stfError ("stf: ambiguous table name " ++ t)

-- | An STF @add@ as a 'CPAdd': resolve named/positional keys to the table's
-- positional key order (unmentioned columns are wildcards), build a positional
-- 'C.Entry'. Fails loud on an unknown table or an unresolved key name (the
-- backend-specific spellings the renderer does not reproduce).
cpAdd :: AssocMap P4.Name TableShape -> STF.TableEntry -> Either Error (C.Stmt CPExt)
cpAdd sch te = do
  (qname, shape) <- resolveTable sch (STF.teTableName te)
  let nKeys = length (tsKeys shape)
  placed <- traverse (slot qname shape nKeys) (STF.teKeys te)
  actionRef <- mkActionRef shape (STF.teAction te) (STF.teActionArgs te)
  let keyset = [ maybe C.KDontCare (keysetOf (tsKeys shape !! i)) (lookup i placed)
               | i <- [0 .. nKeys - 1] ]
      entry  = C.Entry { C.enKeySet   = keyset
                       , C.enAction   = actionRef
                       , C.enPriority = Just (litExpr TInteger (STF.tePriority te))
                       , C.enAnnPriority = Nothing
                       , C.enConst    = False }
  Right (cpStmt (CPAdd qname entry))
  where
    slot qname shape keyCount mk = case STF.mkKeyRef mk of
      STF.MatchKeyPosition i
        | 0 <= i && i < keyCount -> Right (i, mk)
        | otherwise -> stfError ("stf: key.field" ++ show i ++ " out of range in table " ++ qname)
      STF.MatchKeyName n     ->
        case findIndex (maybe False (controlPlaneKeyNameMatches n)) (tsKeyNames shape) of
          Just i  -> Right (i, mk)
          Nothing -> stfError ("stf: unresolved key " ++ n ++ " in table " ++ qname
                               ++ knownKeySuffix (tsKeyNames shape))
    knownKeySuffix ks =
      case [ n | Just n <- ks ] of
        [] -> "; table has no named key columns"
        ns -> "; known key columns: " ++ intercalate ", " ns

-- | An STF @setdefault@ as a 'CPSetDefault'.
cpSetDefault :: AssocMap P4.Name TableShape -> STF.DefaultAction -> Either Error (C.Stmt CPExt)
cpSetDefault sch da = do
  (qname, shape) <- resolveTable sch (STF.daTableName da)
  actionRef <- mkActionRef shape (STF.daAction da) (STF.daActionArgs da)
  Right (cpStmt (CPSetDefault qname actionRef))

-- | A Core 'C.ActionRef' from an STF action name + args. The STF name addresses
-- the CONTROL plane, so it is matched against each action's control name; the
-- emitted 'C.Ref' carries the INTERNAL identity name the table installs by.
-- Action args are positional (STF lists them in declaration order), typed by the
-- action's directionless parameter types. Total and loud: unknown/ambiguous
-- action or arity mismatch fails rather than padding or defaulting.
mkActionRef :: TableShape -> String -> [STF.ActionArg] -> Either Error (C.ActionRef CPExt)
mkActionRef shape an args =
  case [ ta | ta <- tsActions shape, controlPlaneActionNameMatches an (taControlName ta) ] of
    [ta]
      | length (taParamTypes ta) == length args ->
          Right (C.ActionRef (C.mkSharedRef (taIdentity ta))
                             (zipWith litExpr (taParamTypes ta) (map STF.aaValue args)))
      | otherwise -> stfError ("stf: action " ++ an ++ " arity " ++ show (length args)
                               ++ " /= " ++ show (length (taParamTypes ta)))
    []  -> stfError ("stf: unknown action " ++ an ++ " for table " ++ tsControlName shape)
    _   -> stfError ("stf: ambiguous action " ++ an ++ " for table " ++ tsControlName shape)

-- | One STF match key as a positional 'C.KeysetPattern', per the column's match
-- kind and width. Fails loud on a match shape that cannot be represented.
keysetOf :: (C.KeyMatchKind, ValType) -> STF.MatchKey -> C.KeysetPattern CPExt
keysetOf (kmk, ty) mk = case (kmk, STF.mkValue mk) of
  (C.SelectorKey, _)                                -> C.KDontCare
  (C.ValueMatch C.MKExact,   STF.MatchValue v _)    -> C.KValue (litExpr ty v)
  (C.ValueMatch C.MKTernary, STF.MatchValue v mm)   -> C.KMask (litExpr ty v) (litExpr ty (fromMaybe allOnes mm))
  (C.ValueMatch C.MKOptional,STF.MatchValue v mm)   -> optionalKey v mm
  (C.ValueMatch C.MKRange,   STF.MatchValue v _)    -> C.KRange (litExpr ty v) (litExpr ty v)
  (C.ValueMatch C.MKLpm,     STF.MatchPrefix v pl _) -> C.KMask (litExpr ty v) (litExpr ty (lpmMask pl))
  (C.ValueMatch C.MKLpm,     STF.MatchValue v _)    -> C.KValue (litExpr ty v)
  _                                                 -> error "stf: unsupported key match shape"
  where
    w       = fromMaybe 0 (typeWidthBits ty)
    allOnes = 2 ^ w - 1
    lpmMask pl = allOnes - (2 ^ (w - min w pl) - 1)   -- top @pl@ bits set
    -- An @optional@ key is "either an exact match, or a wildcard matching any
    -- value for the entire field" (psa.p4) — NOT a masked match, so it must
    -- never lower to a 'C.KMask' (a boolean key cannot satisfy one: bitwise '&'
    -- is illegal on bool). A wildcard arrives as an all-zero mask, an exact
    -- value as no mask (or an all-ones one); a partial mask is not a
    -- representable optional and fails loud.
    optionalKey v Nothing = C.KValue (litExpr ty v)
    optionalKey v (Just m)
      | m == 0       = C.KDontCare
      | m == allOnes = C.KValue (litExpr ty v)
      | otherwise    = error ("stf: optional key has partial mask " ++ show m
                              ++ " (optional is exact-or-wildcard only)")

--------------------------------------------------------------------------------
-- Input model construction
--------------------------------------------------------------------------------

-- | The per-run environment for a concrete STF replay: the fixed control plane,
-- no resumed persistent state (a fresh switch), the STF run config, and no
-- symbolic constraints.
stfRunInput :: STF.STFFile -> RunInput 'C
stfRunInput stf = RunInput
  { riControl     = stfToControlPlaneInput stf
  , riSeed        = SeedInitial
  , riRunConfig   = runConfig
  , riConstraints = []
  , riBinders     = []
  }
  where
    -- Concrete replay: the control-plane input is concrete entries with concrete
    -- fan-out (the 'emptyControlPlaneInput' default, 'CPByEntries'/'FanoutConcrete'),
    -- fixed across the trace; Permissive missing-input policy. The recirculation
    -- re-entry cap guards a runaway resubmit/recirculate/clone loop.
    runConfig = RunConfig
      { rcRecircBound     = 8
      , rcSymbolNamespace = "stf"
      , rcMissingPolicy   = Permissive
      }

-- | One 'PacketInput' per STF input @packet@, in source order, each carrying the
-- control-plane program issued since the previous packet (D1). The port is built
-- at its natural (value-derived) width; 'Arch.V1Model.seedStdInput' normalizes it
-- to @ingress_port@'s declared width from the metadata schema, so no width
-- constant is committed here.
stfPacketInputs :: AssocMap P4.Name TableShape -> STF.STFFile -> Either Error [PacketInput 'C]
stfPacketInputs sch stf = do
  epochs <- stfEpochs sch stf
  Right (map packetInput epochs)
  where
    packetInput (cp, pin) = PacketInput
      { piPacket   = packetCursorFromBytes (resolveBytes (STF.piData pin))
      , piPort     = bvOfInteger (toInteger (STF.piPort pin))
      , piMetadata = metadata
      , piControl  = cp
      , piTime     = Nothing
      }
    -- An input packet is concrete. A don't-care nibble is rejected upstream by
    -- 'stfUnsupported' (the harness reds the test before a run), so reaching one
    -- here is an invariant violation, not a value to fabricate.
    resolveBytes =
      map (either
             (const (error "stfPacketInputs: don't-care nibble in input packet \
                           \(stfUnsupported must reject it before a run)"))
             id)
    -- The trace-recorded environment inputs (e.g. ingress_global_timestamp) so
    -- the program reads the same values the trace ran with. The declared field
    -- width comes from the arch schema at the seed site (which casts), so each
    -- value is built here at its natural width.
    metadata = [ (name, VBits True (bvOfInteger v))
               | (name, v) <- Map.toList (STF.stfInputOverrides stf) ]
    -- A non-negative integer as a width-erased BV at its minimal width.
    bvOfInteger n = mkConWordN (max 1 (bitLen n)) n
    bitLen 0 = 0
    bitLen m = 1 + bitLen (m `div` 2)

--------------------------------------------------------------------------------
-- Register seed + read-back (control-plane register commands)
--------------------------------------------------------------------------------

-- | A resolved register_write seed: write 'rsVal' into 'rsSchema' at index
-- 'rsIdx' before any packet is stepped. 'rsName' is the STF register name (the
-- primitive's diagnostic/seed key).
data RegSeed = RegSeed
  { rsSchema :: !StatefulSchemaId, rsName :: !String, rsIdx :: !(Value 'C), rsVal :: !(Value 'C) }

-- | A resolved register_read assertion: read 'raSchema' at 'raIdx' from the
-- post-run state and compare against the expectation carried by 'raCmd'.
data RegAssert = RegAssert
  { raSchema :: !StatefulSchemaId, raName :: !String, raIdx :: !(Value 'C), raCmd :: !STF.RegisterCmd }

-- | Resolve an STF file's register commands against the static schema. Writes
-- and resets fold (in source order) into the pre-packet seed — a reset clears
-- its register's pending writes, a write sets one cell — and reads with an
-- expected value become post-run assertions. Fails loud on an unknown register,
-- a register with no element type, or a non-scalar element (Slice 0 supports
-- @bit<W>@\/@bool@ register elements).
resolveRegisters :: StaticContext 'C -> [STF.RegisterCmd] -> Either Error ([RegSeed], [RegAssert])
resolveRegisters sc cmds = do
  seeds   <- foldM step [] cmds
  asserts <- traverse mkAssert [ c | c@STF.RegisterRead{ rcExpectedValue = Just _ } <- cmds ]
  Right ([ RegSeed sid nm idx val | (sid, nm, _ix, idx, val) <- seeds ], asserts)
  where
    step acc = \case
      STF.RegisterReset nm -> do
        (sid, _) <- schemaElem nm
        Right [ e | e@(sid', _, _, _, _) <- acc, sid' /= sid ]
      STF.RegisterWrite nm ix v -> do
        (sid, ety) <- schemaElem nm
        val        <- valueOfType ety v
        Right (replace sid ix (sid, nm, ix, indexValue ix, val) acc)
      STF.RegisterRead{} -> Right acc

    mkAssert c@(STF.RegisterRead nm ix _) = do
      (sid, _) <- schemaElem nm
      Right (RegAssert sid nm (indexValue ix) c)
    mkAssert _ = stfError "resolveRegisters: non-read command in assertion list"

    -- Replace the pending write at (schema, index) in place; else append (order).
    replace sid ix e acc
      | any (\(s, _, i, _, _) -> s == sid && i == ix) acc =
          [ if s == sid && i == ix then e else o | o@(s, _, i, _, _) <- acc ]
      | otherwise = acc ++ [e]

    schemaElem nm = do
      sid <- either stfError Right (resolveStatefulSchemaId StatefulRegister nm sc)
      ei  <- either stfError Right (lookupStatefulSchemaStatic sid sc)
      ety <- maybe (stfError ("stf: register has no element type: " ++ nm)) Right
                   (cElemType (eiCarrier ei))
      Right (sid, ety)

    -- A register index as a width-erased 64-bit value; the primitive reads it as
    -- an integer (vBitsToSymInteger) and bounds-checks against the static size.
    indexValue ix = VBits True (mkConWordN 64 ix)

    valueOfType ty v = case ty of
      TBits w -> Right (VBits True (mkConWordN (fromInteger w) v))
      TBool   -> Right (VBool True (v /= 0))
      _       -> stfError ("stf: register element type unsupported (Slice 0 = bit/bool): " ++ show ty)

-- | The integer view of a scalar concrete register cell (for read-back compare).
valueInteger :: Value 'C -> Either String Integer
valueInteger (VBits _ bv) = Right (toInteger bv)
valueInteger (VBool _ b)  = Right (if b then 1 else 0)
valueInteger _            = Left "stf: register read is not a scalar value"

--------------------------------------------------------------------------------
-- Execute (Option B fold over the exposed step primitives)
--------------------------------------------------------------------------------

-- | The product of a concrete STF replay: the per-packet guarded-copy output
-- set, plus the actual post-run values read for each @register_read@ assertion
-- (paired with its command so 'checkStf' can compare against the expectation).
data StfRun = StfRun
  { srOutputs :: [[OutCopy 'C]]
  , srRegReads :: [(STF.RegisterCmd, Integer)]
  }

-- | Replay an STF trace concretely: prepare once, seed the registers from the
-- @register_write@\/@register_reset@ commands, step each input packet (threading
-- persistent state), then read back the @register_read@ assertions against the
-- post-run state. 'Left' is a dispatch\/elaboration failure; the inner 'Either'
-- is an evaluation error.
runStf :: RungChoice -> P4.Program -> STF.STFFile -> Either RunP4Error (Either Error StfRun)
runStf rc prog stf =
  -- An arch program with a concrete replay device must replay at the Device rung
  -- (never the abstract architecture rung — that is the bug this floor guards).
  -- An abstract-only arch (TNA/T2NA: no device, decisions 14–15) floors at
  -- Architecture; an architecture-less program floors at Language.
  let floorRung = case prog of
        P4.Program (Just a) _ _ -> if archHasDeviceRung a then Device else Architecture
        _                       -> Language
  in case requireRung floorRung rc of
    Left err -> Left err
    Right _  ->
      let ri = stfRunInput stf
      in case prepareP4At rc prog ri of
       Left err -> Left err
       Right p ->
         case ( stfPacketInputs (tableSchemas p) stf
              , resolveRegisters (ecStatic (p4Context p)) (STF.stfRegisterCmds stf) ) of
           (Left err, _) -> Right (Left err)
           (_, Left err) -> Right (Left err)
           (Right pins, Right (seeds, asserts)) ->
             Right
               $ fmap (\((r, _st), _w, _l) -> r)
               $ runIdentity
               $ runIWithContext @'C
                   (do p4Instantiate p
                       mapM_ (\s -> registerWriteById Nothing (rsName s) (rsSchema s) (rsIdx s) (rsVal s)) seeds
                       outs  <- mapM (p4Step p) pins
                       reads <- mapM
                                  (\a -> do
                                      v <- registerReadById Nothing (raName a) (raSchema a) (raIdx a)
                                      either interpError (\iv -> pure (raCmd a, iv)) (valueInteger v))
                                  asserts
                       pure (StfRun outs reads))
                   (p4Context p)
                   ((emptyConfig @'C) { rtPersistentState = seedPersistentState (riSeed ri) })
                   (toIdent (rcSymbolNamespace (riRunConfig ri)))

-- | The concrete device an STF replay targets, as the CALLER's pick: read from
-- the test's filename (the author's device suffix, e.g. @-bmv2@, @_ubpf@,
-- @-ebpf-kernel@) when it carries a device token compatible with the program's
-- architecture, otherwise the architecture's canonical replay device. STF is a
-- real-device trace, so this is replay-HARNESS policy — NOT a semantic-model fact
-- (the model in "Runtime.Target" never names a device) — shared by the STF
-- harnesses; 'runStf' still independently requires a 'Device' rung. A 'Nothing'
-- filename (inline-program harnesses) derives purely from the architecture. An
-- architecture with no replay device is a loud 'UnsupportedArch'.
stfReplayRung :: Maybe FilePath -> P4.Program -> Either RunP4Error RungChoice
stfReplayRung mname (P4.Program march _ _) = case march of
  -- An architecture-less (pure-language / custom-package) program has no device:
  -- its maximal realizable rung is Language, so it replays at SpecOf Core.
  Nothing   -> Right AtLanguage
  Just arch ->
    let named = do
          path <- mname
          let base = map toLower (takeFileName path)
          dev <- snd <$> find (\(tok, _) -> tok `isInfixOf` base)
                   [ ("ebpf-kernel", P4.EbpfKernel)
                   , ("bmv2",        P4.Bmv2)
                   , ("ubpf",        P4.Ubpf)
                   , ("ebpf",        P4.EbpfKernel)
                   , ("xdp",         P4.Xdp)
                   , ("dpdk",        if arch == P4.PNA then P4.PnaDpdk else P4.PsaDpdk)
                   , ("psa",         P4.PsaBmv2)
                   , ("pna",         P4.PnaBmv2) ]
          -- only trust the filename token when it agrees with the parsed $arch
          if archOfTarget dev == arch then Just dev else Nothing
    -- A device-ful arch replays at its Device rung; an abstract-only arch
    -- (TNA/T2NA, decisions 14–15) has no device and replays at Architecture.
    in Right (maybe AtArchitecture AtDevice (named <|> defaultReplayDevice arch))

-- | Whether an architecture has a concrete device rung at all. Single source of
-- truth: an arch is device-ful iff some 'P4.Target' realizes it. TNA/T2NA were
-- removed from 'P4.Target' (decisions 14–15), so they are abstract-only.
archHasDeviceRung :: P4.Architecture -> Bool
archHasDeviceRung arch = any ((== arch) . archOfTarget) [minBound .. maxBound]

-- | The canonical DEFAULT replay device for an architecture, used only when the
-- STF filename carries no device token to disambiguate (an arch may have several
-- devices — e.g. PSA has bmv2\/dpdk — which the filename token selects; this is
-- just the no-hint fallback). 'Nothing' for an abstract-only arch (TNA/T2NA).
defaultReplayDevice :: P4.Architecture -> Maybe P4.Target
defaultReplayDevice = \case
  P4.V1Model -> Just P4.Bmv2
  P4.PSA     -> Just P4.PsaBmv2
  P4.PNA     -> Just P4.PnaBmv2
  P4.EBPF    -> Just P4.EbpfKernel
  P4.UBPF    -> Just P4.Ubpf
  P4.XDP     -> Just P4.Xdp
  _          -> Nothing

--------------------------------------------------------------------------------
-- Compare (per-port FIFO; an output not consumed by an expectation is a failure)
--------------------------------------------------------------------------------

-- | The verdict of comparing produced outputs against an STF's expectations.
data StfVerdict = StfPass | StfFail [String]
  deriving (Eq, Show)

-- | Match the produced outputs against the @expect@ lines. Outputs are observed
-- independently per egress port (real switches only guarantee per-port order);
-- each expectation consumes the next produced packet on its port, in file order.
-- An expectation with no payload accepts any packet on that port; @$@ requires an
-- exact-length match (else the given bytes are a prefix); don't-care nibbles are
-- skipped. Any leftover produced packet, or a port that produced fewer than
-- expected, is a failure.
checkStf :: STF.STFFile -> StfRun -> StfVerdict
checkStf stf (StfRun outsByPacket regReads) =
  if null errs then StfPass else StfFail errs
  where
    actuals = [ (toInteger p, emitted (ocPacket oc))
              | outs <- outsByPacket, oc <- outs, ocPresent oc
              , Just p <- [ocPort oc] ]
    expects = [ (toInteger (STF.pePort pe), pe) | pe <- STF.getExpectedOutputs stf ]
    ports   = nub (map fst actuals ++ map fst expects)
    errs    = packetErrs ++ regErrs
    packetErrs = concatMap perPort ports

    -- register_read assertions: the post-run cell must equal the expectation.
    regErrs = [ "register " ++ nm ++ "[" ++ show ix ++ "]: expected " ++ show e ++ ", got " ++ show a
              | (STF.RegisterRead nm ix (Just e), a) <- regReads, e /= a ]

    perPort p = matchSeq p [ pe | (q, pe) <- expects, q == p ]
                           [ b  | (q, b)  <- actuals, q == p ]

    matchSeq _ []      []      = []
    matchSeq p (e:es)  (a:as)  = matchOne p e a ++ matchSeq p es as
    matchSeq p (_:_)   []      = ["port " ++ show p ++ ": missing expected output"]
    matchSeq p []      (_:_)   = ["port " ++ show p ++ ": unexpected extra output"]

    matchOne _ (STF.PacketExpect _ Nothing _)       _ = []
    matchOne p (STF.PacketExpect _ (Just bs) exact) a
      | matches   = []
      | otherwise = [ "port " ++ show p ++ ": packet mismatch (expected "
                      ++ STF.pp bs ++ ", got " ++ STF.pp (map Right a) ++ ")" ]
      where
        matches | exact     = STF.compareBytes a bs
                | otherwise = length a >= length bs && STF.compareBytes (take (length bs) a) bs
    matchOne p _ _ = ["port " ++ show p ++ ": malformed expectation"]

    -- The live wire bytes of a deparsed copy: emitted headers followed by the
    -- unparsed packet tail, top-aligned and MSB-first.
    emitted :: EmittedPacket 'C -> [Word8]
    emitted ep
      | live <= 0        = []
      | otherwise        = map fromIntegral
          (serializedBitsToBytes
             (toInteger (bits pkt) `shiftR` (someBVWidth (bits pkt) - live), live))
      where
        pkt = emittedPacketCursor ep
        live = fromIntegral (wireLen pkt)

--------------------------------------------------------------------------------
-- Directive coverage
--------------------------------------------------------------------------------

-- | The out-of-scope directives present in an STF (for the harness to skip a
-- test rather than mis-run it). Currently handled: input/expect packets, table
-- @add@, and @setdefault@.
stfUnsupported :: STF.STFFile -> [String]
stfUnsupported stf = nub (directiveReasons ++ inputReasons)
  where
    directiveReasons = [ describe s | s <- STF.stfStatements stf, not (supported s) ]
    inputReasons = [ "input packet with don't-care nibble"
                   | pin <- STF.getInputPackets stf, any isLeft (STF.piData pin) ]

    supported STF.StmtPacket{}     = True
    supported STF.StmtTableAdd{}   = True
    supported STF.StmtSetDefault{} = True
    supported STF.StmtMirrorAdd{}   = True
    supported STF.StmtMirrorAddMc{} = True
    supported STF.StmtMulticast{}   = True
    supported STF.StmtRegister{}    = True
    supported _                    = False

    describe STF.StmtMirrorAdd{}   = "mirroring_add"
    describe STF.StmtMirrorAddMc{} = "mirroring_add_mc"
    describe STF.StmtMirrorGet{}   = "mirroring_get"
    describe STF.StmtMulticast{}   = "multicast command"
    describe STF.StmtRegister{}    = "register command"
    describe STF.StmtMeter{}       = "meter command"
    describe STF.StmtWait{}        = "wait"
    describe _                     = "unsupported directive"
