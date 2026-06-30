{-# LANGUAGE DeriveDataTypeable #-}
-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/Arch/PSA.hs.
--
-- The psa.p4 extern grammar. Full language: @type PsaExpr = Core.Expr PsaExt@.
-- Replaces psaExternCall string dispatch in P4semantics/Arch/PSA.hs. The
-- forwarding-path predicates (psa_*) read a metadata struct and yield a bool;
-- send_to_port/multicast/drop assign output metadata. Register/Counter/Meter
-- use the shared 'StatefulSchemaId' storage with PSA's return-value surface
-- (today handled by the core stateful path; amExternMethodCall is Nothing for PSA).
module Arch.PSA (PsaExt(..), PsaExpr) where

import qualified Surface.Ast as P4
import qualified Grisette.Unified as U
import Grisette (bv, con, toSym, mrgReturn, symNot, freshString, (.&&))

import Core (Expr, Ref)
import Core (renderFQN, CParam(..))
import Foundation.Type (VType(..), ExprTy(..), InterpError(AssumptionViolated))
import Runtime.Value (Value(..), Packet(..), EmittedPacket(..), OutCopy(..), PacketPath(..))
import Runtime.Value.Conversion (someBVEqInt, vBitsToSymInteger, intToSomeBV, someBVToInteger)
import Runtime.Object (ObjectId)
import Runtime.Checksum
  ( getChecksumObject, putChecksumObject, checksumClear, checksumAdd
  , checksumSubtract, checksumGet, checksumResult, checksumSetState
  , hashBitsByAlgo, applyHashRange )
import Runtime.Ops (toIdent, someBVWidth)
import Runtime.Packet (emittedPacketCursor)
import Runtime.Fresh (freshDefinedValueFromType)
import Runtime.Cast (castValue)
import Runtime.Context (currentControlPlaneInput, currentStaticEnv)
import Foundation.Stateful (CounterRepr(..), MeterMode(..))
import Runtime.Monad (mrgModify', get, put, localEvalContext, askEvalContext, throwRealError)
import Runtime.Env
  ( EvalCStep, EvalI, interpError, RuntimeState, rtPacket
  , rtPersistentState, ecSymbolNamespace, ecRunConfig, rcRecircBound, ecTime
  , cpiReplication, replMcastGroups, replMirrorSessions, replMirrorMcGroups
  , Replica(..), MirrorSession(..), scTarget
  , ecStatic, scObjectGraph, objectIdOf )
import Elaborate (ArchElab(..), ResolvedExtern(..), TypeError(..), Ctx(..), GlobalEnv(..), ObjectDescriptor(..), resolveObject)
import Elaborate.Stateful
  ( elabRegisterFromArgs, elabCounterEnumStyle, elabMeterEnumStyle
  , elabDirectCounterEnumStyle, elabDirectMeterEnumStyle )
import Runtime.Object (ObjectId)
import Control.Monad.Except (throwError)
import Control.Monad.Reader (asks, ask)
import qualified Data.Map as Map
import Eval (EvalArchExt(..), evalExpr, assignLValue, readVarCell)
import Arch.Model
  ( ArchDriver(..), StageNode(..), runStage
  , readBusField, setBusField, busFieldBV, seedDeparseBuffer, getEmitted, bvOfWidth
  , staticallyDead, snapshotPreserved, restorePreserved, seedMetaFields, recordParserError, assume )
import Runtime.Target (asMetaSchema, tmArch, MetaBus(..), MetaField(..), FieldFill(..))
import Runtime.ArchState (PreservedMeta(..), emptyPreservedMeta)
import Data.Proxy (Proxy(..))
import Data.Data (Data)

type PsaExpr = Expr PsaExt

data PsaExt
  -- Forwarding / metadata assignment --------------------------------------------
  = PsaSendToPort !(Expr PsaExt) !(Expr PsaExt)  -- ^ send_to_port(meta, port)
  | PsaMulticast  !(Expr PsaExt) !(Expr PsaExt)  -- ^ multicast(meta, group)
  | PsaIngressDrop !(Expr PsaExt)                -- ^ ingress_drop(meta)
  | PsaEgressDrop  !(Expr PsaExt)                -- ^ egress_drop(meta)

  -- Packet-path predicates (read meta, return bool) -----------------------------
  | PsaCloneI2E    !(Expr PsaExt)                -- ^ psa_clone_i2e(meta)
  | PsaCloneE2E    !(Expr PsaExt)                -- ^ psa_clone_e2e(meta)
  | PsaResubmit    !(Expr PsaExt)                -- ^ psa_resubmit(meta)
  | PsaNormal      !(Expr PsaExt)                -- ^ psa_normal(meta)
  | PsaRecirculate !(Expr PsaExt) !(Expr PsaExt) -- ^ psa_recirculate(egressMeta, deparserMeta)

  -- InternetChecksum (incremental ones'-complement-16 object) -------------------
  -- The receiver 'ObjectId' keys the per-packet accumulator in the local extern
  -- store; the accumulator holds the raw (uncomplemented) running sum.
  | PsaICClear    !Ref                       -- ^ clear()
  | PsaICAdd      !Ref !(Expr PsaExt)         -- ^ add(data)
  | PsaICSubtract !Ref !(Expr PsaExt)         -- ^ subtract(data)
  | PsaICGet      !Ref                        -- ^ get() → bit<16> (complemented)
  | PsaICGetState !Ref                        -- ^ get_state() → bit<16> (raw accumulator)
  | PsaICSetState !Ref !(Expr PsaExt)         -- ^ set_state(raw)

  -- Hash<O> (stateless; algorithm pinned from the ctor arg at elaboration) ------
  | PsaHashGet !String !Integer !(Maybe (Expr PsaExt, Expr PsaExt)) !(Expr PsaExt)
  --           ^algo    ^out width O   ^optional (base, max)            ^data
  deriving (Eq, Show, Data)


--------------------------------------------------------------------------------
-- Elaboration of psa.p4 free-function externs
--------------------------------------------------------------------------------

-- | Lifts @psaExternCall@'s string dispatch. send_to_port/multicast/drop assign
-- output metadata (void); the psa_* path predicates read metadata and yield a
-- bool. Register/Counter/Meter go through the shared State path, so 'elabMethod'
-- is 'Nothing'.
instance ArchElab PsaExt where
  archExtern re = case (reHead re, reMethod re, reObject re, reArgs re) of
    -- forwarding / metadata free functions ------------------------------------
    ("", "send_to_port", _, [m, p]) -> Just (pure (PsaSendToPort m p))
    ("", "multicast",    _, [m, g]) -> Just (pure (PsaMulticast m g))
    ("", "ingress_drop", _, [m])    -> Just (pure (PsaIngressDrop m))
    ("", "egress_drop",  _, [m])    -> Just (pure (PsaEgressDrop m))
    ("", "psa_clone_i2e", _, [m])   -> Just (pure (PsaCloneI2E m))
    ("", "psa_clone_e2e", _, [m])   -> Just (pure (PsaCloneE2E m))
    ("", "psa_resubmit",  _, [m])   -> Just (pure (PsaResubmit m))
    ("", "psa_normal",    _, [m])   -> Just (pure (PsaNormal m))
    ("", "psa_recirculate", _, [e, d]) -> Just (pure (PsaRecirculate e d))
    -- InternetChecksum (incremental ones'-complement-16 object) ---------------
    ("InternetChecksum", "clear",     Just o, [])  -> Just (pure (PsaICClear o))
    ("InternetChecksum", "add",       Just o, [d]) -> Just (pure (PsaICAdd o d))
    ("InternetChecksum", "subtract",  Just o, [d]) -> Just (pure (PsaICSubtract o d))
    ("InternetChecksum", "get",       Just o, [])  -> Just (pure (PsaICGet o))
    ("InternetChecksum", "get_state", Just o, [])  -> Just (pure (PsaICGetState o))
    ("InternetChecksum", "set_state", Just o, [s]) -> Just (pure (PsaICSetState o s))
    -- Hash<O> (algorithm pinned from the ctor arg) ----------------------------
    ("Hash", "get_hash", _, [d])        -> Just (mkPsaHash Nothing d)
    ("Hash", "get_hash", _, [b, d, mx]) -> Just (mkPsaHash (Just (b, mx)) d)
    _ -> Nothing
    where
      -- The @Hash@ algorithm is a constructor argument (@Hash<O>(algo)@), not a
      -- call argument, so it is read off the instance's retained ctor args and
      -- pinned onto the node; eval is then a stateless dispatch. The output
      -- width @O@ comes from the (already-grounded) return type.
      mkPsaHash mRange d = do
        ctx <- ask
        algo <- case reObjName re >>= resolveObject ctx of
                  Just (_, desc) | Just a <- ctorAlgo (odCtorArgs desc) -> pure a
                  _ -> throwError (NotYetImplemented
                         ("PSA Hash: unsupported or missing algorithm for instance "
                          ++ maybe "<?>" id (reObjName re)) (reLoc re))
        w <- case reReturn re of
               TVal (TBits bw) -> pure bw
               _ -> throwError (NotYetImplemented "PSA Hash: result type is not bit<W>" (reLoc re))
        pure (PsaHashGet algo w mRange d)

      -- The first ctor arg is a @PSA_HashAlgorithm_t@ enum member access; map it
      -- to the kernel-canonical algorithm name.
      ctorAlgo args = case args of
        (a : _) | P4.BinaryOperation P4.Member _ r <- argExpr a
                , P4.NameUsage (P4.NameRef _ mem)  <- P4.locVal r -> canonAlgo mem
        _ -> Nothing
      argExpr (P4.Argument _ e)        = P4.locVal e
      argExpr (P4.NamedArgument _ _ e) = P4.locVal e
      canonAlgo = \case
        "IDENTITY"          -> Just "identity"
        "CRC32"             -> Just "crc32"
        "CRC16"             -> Just "crc16"
        "CRC32_CUSTOM"      -> Just "crc32_custom"
        "CRC16_CUSTOM"      -> Just "crc16_custom"
        "ONES_COMPLEMENT16" -> Just "csum16"
        _                   -> Nothing
  archNativeSelectRange _ = False

  -- PSA's stateful externs: @Register<T,S>@ (1-arg + 2-arg @initial_value@
  -- overload), @Counter<W,S>@ / @DirectCounter<W>@ keyed by
  -- @PSA_CounterType_t@, @Meter<S>@ / @DirectMeter@ keyed by
  -- @PSA_MeterType_t@. Enum members are uppercase, matching the upstream
  -- @psa.p4@ declarations.
  elabStatefulExtern _ ets sc inst@(P4.Instantiation _ tref _ _ _) =
    case P4.locVal tref of
      P4.TypeName (P4.NameRef _ n)            -> dispatch n
      P4.SpecializedType (P4.NameRef _ n) _   -> dispatch n
      _                                       -> Nothing
    where
      dispatch = \case
        "Register"      -> Just (elabRegisterFromArgs            ets sc inst)
        "Counter"       -> Just (elabCounterEnumStyle       psaCounter ets sc inst)
        "DirectCounter" -> Just (elabDirectCounterEnumStyle psaCounter inst)
        "Meter"         -> Just (elabMeterEnumStyle         psaMeter   ets sc inst)
        "DirectMeter"   -> Just (elabDirectMeterEnumStyle   psaMeter   inst)
        _               -> Nothing
      psaCounter = [("PACKETS", Packets), ("BYTES", Bytes), ("PACKETS_AND_BYTES", PacketsAndBytes)]
      psaMeter   = [("PACKETS", MeterPackets), ("BYTES", MeterBytes)]
  elabStatefulExtern _ _ _ _ = Nothing


--------------------------------------------------------------------------------
-- Evaluation of psa.p4 externs (eval-side mirror of the ArchElab instance)
--------------------------------------------------------------------------------

-- | Dispatch a typed PSA extern node in the real runtime. PSA forwarding is
-- metadata-driven: @send_to_port@/@multicast@/@*_drop@ assign fields of the
-- output-metadata struct (read-modify-write of the whole struct through
-- 'assignLValue'), and the @psa_*@ path predicates read those fields back and
-- yield a bool. The pipeline driver reads the same fields off the metadata bus
-- to decide drop / unicast / multicast / clone / resubmit / recirculate.
instance EvalArchExt PsaExt where
  evalArchExt :: forall mode. EvalCStep mode
              => P4.Location -> PsaExt -> EvalI mode (Value mode)
  evalArchExt _loc ext = case ext of

    -- send_to_port(meta, port): egress_port := port, multicast_group := 0, drop := false.
    PsaSendToPort m portE -> do
      portVal <- evalExpr portE
      setFields m [ ("egress_port",     portVal)
                  , ("multicast_group", VBits (toSym True) (bv 32 (0 :: Integer)))
                  , ("drop",            VBool (toSym True) (toSym False)) ]

    -- multicast(meta, group): multicast_group := group, drop := false.
    PsaMulticast m groupE -> do
      groupVal <- evalExpr groupE
      setFields m [ ("multicast_group", groupVal)
                  , ("drop",            VBool (toSym True) (toSym False)) ]

    -- ingress_drop(meta) / egress_drop(meta): drop := true.
    PsaIngressDrop m -> setFields m [ ("drop", VBool (toSym True) (toSym True)) ]
    PsaEgressDrop  m -> setFields m [ ("drop", VBool (toSym True) (toSym True)) ]

    -- psa_clone_i2e/e2e(meta): return the metadata 'clone' flag.
    PsaCloneI2E m -> VBool (toSym True) <$> boolField m "clone"
    PsaCloneE2E m -> VBool (toSym True) <$> boolField m "clone"

    -- psa_resubmit(meta): not drop && resubmit.
    PsaResubmit m -> do
      d <- boolField m "drop"
      r <- boolField m "resubmit"
      mrgReturn (VBool (toSym True) (symNot d .&& r))

    -- psa_normal(meta): not drop && not resubmit.
    PsaNormal m -> do
      d <- boolField m "drop"
      r <- boolField m "resubmit"
      mrgReturn (VBool (toSym True) (symNot d .&& symNot r))

    -- psa_recirculate(egressMeta, deparserMeta): not drop && deparser egress_port
    -- equals the recirculation port. PSA_PORT_RECIRCULATE is fixed by the
    -- architecture (0xfffffffa), held here like v1model holds its drop port.
    PsaRecirculate egressMetaE deparserMetaE -> do
      d    <- boolField egressMetaE "drop"
      port <- bitsField deparserMetaE "egress_port"
      mrgReturn (VBool (toSym True)
                       (symNot d .&& someBVEqInt @mode port 0xfffffffa))

    -- InternetChecksum: per-packet accumulator keyed by the receiver ObjectId.
    -- The accumulator is the raw running one's-complement sum; @get@ returns its
    -- complement (RFC 1624), @get_state@/@set_state@ expose the raw sum.
    PsaICClear o   -> do oid <- oidOf o; putChecksumObject oid (checksumClear @mode) >> mrgReturn VVoid
    PsaICAdd o d   -> do
      oid  <- oidOf o
      v    <- evalExpr d
      obj  <- getChecksumObject oid
      obj' <- checksumAdd v obj
      putChecksumObject oid obj'
      mrgReturn VVoid
    PsaICSubtract o d -> do
      oid  <- oidOf o
      v    <- evalExpr d
      obj  <- getChecksumObject oid
      obj' <- checksumSubtract v obj
      putChecksumObject oid obj'
      mrgReturn VVoid
    PsaICGet o      -> do oid <- oidOf o; checksumResult @mode <$> getChecksumObject oid
    PsaICGetState o -> do oid <- oidOf o; checksumGet <$> getChecksumObject oid
    PsaICSetState o s -> do
      oid <- oidOf o
      v <- evalExpr s
      putChecksumObject oid (checksumSetState v)
      mrgReturn VVoid

    -- Hash<O>: stateless; algorithm pinned at elaboration. 1-arg form adapts the
    -- algorithm's natural-width hash to O; 3-arg form applies the range.
    PsaHashGet algo w mRange d -> do
      raw <- hashBitsByAlgo algo =<< evalExpr d
      case mRange of
        Nothing -> mrgReturn (VBits (toSym True)
                     (intToSomeBV @mode (fromIntegral w) (someBVToInteger @mode raw)))
        Just (baseE, maxE) -> do
          base <- evalExpr baseE
          mx   <- evalExpr maxE
          applyHashRange w raw base mx

    where
      -- Resolve a receiver reference to its per-instance 'ObjectId' at dispatch
      -- (the eval seam): the object graph is the canonical instance-graph
      -- allocation; a residual generative ref fails loud inside 'objectIdOf'.
      oidOf :: Ref -> EvalI mode ObjectId
      oidOf ref = do
        sc <- ecStatic <$> askEvalContext @mode
        pure (objectIdOf (scObjectGraph sc) ref)

      -- Read-modify-write the metadata struct, overriding the named fields.
      setFields :: Expr PsaExt -> [(String, Value mode)] -> EvalI mode (Value mode)
      setFields m updates = do
        cur <- evalExpr m
        case cur of
          VStruct fields ->
            case filter (`notElem` map fst fields) (map fst updates) of
              [] -> do
                assignLValue m
                  (VStruct [ (fn, maybe v id (lookup fn updates)) | (fn, v) <- fields ])
                mrgReturn VVoid
              missing -> interpError ("PSA extern: metadata struct has no field(s) " ++ show missing)
          _ -> interpError "PSA extern: metadata argument is not a struct"

      -- Read a boolean field's value off the metadata struct.
      boolField :: Expr PsaExt -> String -> EvalI mode (U.GetBool mode)
      boolField m fn = do
        v <- evalExpr m
        case v of
          VStruct fields -> case lookup fn fields of
            Just (VBool _ b) -> mrgReturn b
            _ -> interpError ("PSA extern: field '" ++ fn ++ "' is not a bool")
          _ -> interpError "PSA extern: metadata argument is not a struct"

      -- Read a bit<>-typed field's value off the metadata struct.
      bitsField :: Expr PsaExt -> String -> EvalI mode (U.GetSomeWordN mode)
      bitsField m fn = do
        v <- evalExpr m
        case v of
          VStruct fields -> case lookup fn fields of
            Just (VBits _ b) -> mrgReturn b
            _ -> interpError ("PSA extern: field '" ++ fn ++ "' is not bit<>")
          _ -> interpError "PSA extern: metadata argument is not a struct"


--------------------------------------------------------------------------------
-- The PSA device-model driver (ArchDriver)
--------------------------------------------------------------------------------

instance ArchDriver PsaExt where
  adParserDisposition :: forall mode. EvalCStep mode => Proxy PsaExt -> P4.Name -> EvalI mode ()
  adParserDisposition _ = recordParserError

  -- The PSA packet-management schedule (present-guard / always-descend / single
  -- re-entry cap — the v1model design, D1). PSA is metadata-driven: the forwarding
  -- decision is read off the per-struct metadata buses, not 'rtArchState'. The
  -- ingress deparser emits a packet that the egress parser RE-PARSES (the
  -- mid-pipeline emit→reparse handoff carries the opaque payload tail, D6). PRE is
  -- realized as the clone/multicast fan-out below (no apply); BQE is out of scope
  -- (only 'class_of_service' rides through). Each re-entry (resubmit / recirculate
  -- / clone) shares one 'rcRecircBound'; exceeding it is a loud error gated by the
  -- live path. Per-cycle metadata is re-seeded (packet_path code, fresh inputs);
  -- the clock instant is threaded from the arrival time, advancing by a
  -- non-negative residence delay at each egress/recirculate boundary, so the
  -- timestamps are monotone (egress ≥ ingress, recirculate ≥ prior) by
  -- construction.
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy PsaExt -> [StageNode] -> [(P4.Name, Int)]
                  -> EvalI mode [OutCopy mode]
  adDrivePipeline _ stages emitBounds =
    case stages of
      [ StagePackage _ [ip, ig, idp]   -- IngressPipeline(parser, ingress, deparser)
        , StageExtern _ _              -- PacketReplicationEngine(): no apply; replication is the fan-out below
        , StagePackage _ [ep, eg, edp] -- EgressPipeline(parser, egress, deparser)
        , StageExtern _ _              -- BufferingQueueingEngine(): out of scope (only class_of_service rides through)
        ] -> do
        wIngress <- emitBoundOf idp
        wEgress  <- emitBoundOf edp
        cap      <- (rcRecircBound . ecRunConfig) <$> askEvalContext @mode
        wPort    <- fieldWidth busIngOut "egress_port"
        -- Seed the architecture INPUT fields ('ingress_port', 'FromPort' from the
        -- harness) into both ingress input buses BEFORE snapshotting 'orig', so
        -- re-entry's 'reentryReset orig' carries them; the schedule overrides
        -- 'ingress_port' to PSA_PORT_RECIRCULATE only on recirculate.
        seedInputs busIngParserIn
        seedInputs busIngIn
        orig     <- get
        -- Preserved-metadata buses (program-defined struct TYPE names, at
        -- struct-param index 1 of the frozen PSA signatures): user_meta in the
        -- Ingress control, resubmit_meta in the IngressDeparser, recirculate_meta in
        -- the EgressDeparser. user_meta does NOT cross a pipeline boundary (reset to
        -- the start-of-packet 'orig' value); resubmit_meta/recirculate_meta carry
        -- across re-entry and must survive 'drive's 'reentryReset orig'.
        metaBus   <- secondStructBus ig
        resubBus  <- secondStructBus idp
        recircBus <- secondStructBus edp
        metaFresh <- readVarCell metaBus
        let cloneFreshReset = PreservedMeta Nothing [ ((metaBus, []), metaFresh) ]
        let
          -- Full ingress pass (initial / resubmit / recirculate), ALWAYS descended;
          -- the symbolic forwarding decision rides 'present'. Clone I2E is
          -- independent; resubmit and normal forwarding are mutually-exclusive
          -- guards on the same fixed vector, their states merged on 'resubmit'.
          drive :: Int -> Packet mode -> Integer -> Maybe (U.GetSomeWordN mode)
                -> U.GetInteger mode -> U.GetBool mode -> PreservedMeta mode -> EvalI mode [OutCopy mode]
          drive depth pkt path portOverride nowTs present pmeta
            | staticallyDead present = mrgReturn []
            | depth > cap = runGuarded present
                              (interpError "ArchDriver PsaExt: re-entry bound exceeded")
                            >> mrgReturn []
            | otherwise = do
                runGuarded present $ do
                  reentryReset orig
                  restorePreserved pmeta
                  mrgModify' @mode (\c -> c { rtPacket = pkt })
                  resetIngressOutputMeta
                  -- 'ingress_port' is the harness 'FromPort' value restored by
                  -- 'reentryReset orig' (initial / resubmit); recirculate overrides
                  -- it to PSA_PORT_RECIRCULATE.
                  maybe (mrgReturn ())
                        (\p -> setBitsBV busIngParserIn "ingress_port" p
                            >> setBitsBV busIngIn "ingress_port" p)
                        portOverride
                  setPath   busIngParserIn path
                  setPath   busIngIn path
                  -- The ingress instant is the clock value entering this pass (the
                  -- arrival time on the first pass; the prior egress instant on a
                  -- recirculation), so the timestamp honours the clock thread.
                  setTs busIngIn "ingress_timestamp" nowTs
                  _ <- runStage ip
                  adParserDisposition (Proxy @PsaExt) busIngIn
                  runStage ig >> mrgReturn ()
                seedDeparseBuffer wIngress
                runGuarded present (runStage idp >> mrgReturn ())
                epIngress   <- getEmitted
                postIngress <- get
                dropI    <- boolBus busIngOut "drop"
                resub    <- boolBus busIngOut "resubmit"
                cloneI   <- boolBus busIngOut "clone"
                cosV     <- readBusField busIngOut "class_of_service"
                sessV    <- readBusField busIngOut "clone_session_id"
                mgBV     <- busFieldBV   busIngOut "multicast_group"
                egPortBV <- busFieldBV   busIngOut "egress_port"
                let normalG = present .&& symNot dropI .&& symNot resub
                    resubG  = present .&& symNot dropI .&& resub
                    cloneIG = present .&& cloneI            -- psa_clone_i2e = istd.clone (independent of drop/resubmit)
                -- clone I2E (independent): copies of the ingress-emitted packet to egress.
                i2eOuts <- cloneFanout postIngress cloneIG sessV epIngress pathCloneI2E cosV nowTs (depth + 1)
                -- resubmit XOR normal forwarding (mutually exclusive on the same vector).
                put postIngress
                pmResub   <- snapshotPreserved [ (resubBus, []) ]
                resubOuts <- drive (depth + 1) pkt pathResubmit portOverride nowTs resubG pmResub
                sResub <- get
                put postIngress
                fwdOuts <- forward postIngress depth normalG mgBV egPortBV epIngress cosV nowTs
                sFwd <- get
                U.mrgIf @mode resub (put sResub) (put sFwd)
                mrgReturn (i2eOuts ++ resubOuts ++ fwdOuts)

          -- drop / unicast / multicast fan-out from the post-ingress metadata; each
          -- copy is a fixed vector position gated by its forwarding guard ∧ present.
          forward :: RuntimeState mode -> Int -> U.GetBool mode -> U.GetSomeWordN mode
                  -> U.GetSomeWordN mode -> EmittedPacket mode -> Value mode
                  -> U.GetInteger mode -> EvalI mode [OutCopy mode]
          forward base depth normalG mgBV egPortBV epIngress cosV nowTs = do
            cp <- currentControlPlaneInput @mode
            let unicastG = normalG .&& someBVEqInt @mode mgBV 0
            uni <- runEgress base depth unicastG egPortBV pathUnicast 0 cosV nowTs epIngress
            mcasts <- sequence
              [ runEgress base depth (normalG .&& someBVEqInt @mode mgBV (fromInteger gid))
                          (bvOfWidth wPort (repPort r)) pathMulticast (repRid r) cosV nowTs epIngress
              | (gid, reps) <- replMcastGroups (cpiReplication cp), r <- reps ]
            mrgReturn (uni ++ concat mcasts)

          -- Egress pass for one copy (reset to its base so copies are independent):
          -- reparse the handed-off packet, run egress, then E2E clone + recirculate
          -- (both always descended under their guard), and this copy's OutCopy
          -- (gated by ¬drop ∧ ¬recirculate). Recirculate re-enters the full pipeline
          -- on the egress-emitted packet (ingress_port = PSA_PORT_RECIRCULATE).
          runEgress :: RuntimeState mode -> Int -> U.GetBool mode -> U.GetSomeWordN mode
                    -> Integer -> Integer -> Value mode -> U.GetInteger mode
                    -> EmittedPacket mode -> EvalI mode [OutCopy mode]
          runEgress base depth present egPort path instanceId cosV nowTs inEp
            | staticallyDead present = mrgReturn []
            | depth > cap = runGuarded present
                              (interpError "ArchDriver PsaExt: re-entry bound exceeded (egress)")
                            >> mrgReturn []
            | otherwise = nsLocal ("egress.p" ++ show path ++ ".i" ++ show instanceId) $ do
                put base
                -- The egress instant is the ingress instant plus a non-negative
                -- residence (queueing) delay: zero delay in 'C, a fresh delay in
                -- 'S, so the egress timestamp is at/after ingress by construction.
                egTs <- advanceTs busEgrIn "egress_timestamp" nowTs
                runGuarded present $ do
                  mrgModify' @mode (\c -> c { rtPacket = packetOf inEp })
                  resetEgressOutputMeta
                  restorePreserved cloneFreshReset
                  setBitsBV busEgrParserIn "egress_port" egPort
                  setPath   busEgrParserIn path
                  setBusField busEgrIn "class_of_service" cosV
                  setBitsBV busEgrIn "egress_port" egPort
                  setPath   busEgrIn path
                  setBitsN  busEgrIn "instance" instanceId
                  setTs busEgrIn "egress_timestamp" egTs
                  setBitsBV busEgrDeparseIn "egress_port" egPort
                  _ <- runStage ep
                  adParserDisposition (Proxy @PsaExt) busEgrIn
                  runStage eg >> mrgReturn ()
                seedDeparseBuffer wEgress
                runGuarded present (runStage edp >> mrgReturn ())
                epEgress <- getEmitted
                postE    <- get
                dropE    <- boolBus busEgrOut "drop"
                cloneE   <- boolBus busEgrOut "clone"
                sessE    <- readBusField busEgrOut "clone_session_id"
                depPort  <- busFieldBV  busEgrDeparseIn "egress_port"
                let recircG = present .&& symNot dropE .&& someBVEqInt @mode depPort (fromInteger portRecirculate)
                    e2eG    = present .&& cloneE          -- psa_clone_e2e = ostd.clone
                pmRecirc   <- snapshotPreserved [ (recircBus, []) ]
                recircOuts <- drive (depth + 1) (packetOf epEgress) pathRecirculate
                                    (Just (bvOfWidth wPort portRecirculate)) egTs recircG pmRecirc
                sRecirc <- get
                put postE
                e2eOuts <- cloneFanout postE e2eG sessE epEgress pathCloneE2E cosV egTs (depth + 1)
                sE2e <- get
                put postE
                runGuarded recircG (put sRecirc)
                sAfterRecirc <- get
                U.mrgIf @mode e2eG (put sE2e) (put sAfterRecirc)
                let thisOut = OutCopy (present .&& symNot dropE .&& symNot recircG) (Just egPort) epEgress
                                      (ocPathOf path) (Just (bvOfWidth 16 instanceId))
                                      (case cosV of VBits _ b -> Just b; _ -> Nothing)
                mrgReturn (thisOut : recircOuts ++ e2eOuts)

          -- Faithful clone-session fan-out: a clone session resolves to a replica
          -- set exactly like a multicast group. An mc-backed session
          -- (cpcMirrorMcGroups: session → group id) expands to every group replica
          -- (instance = replica id); a single-port session (cpcMirrorSessions) is
          -- the degenerate one-replica case (instance 0). Each copy is guarded by
          -- the symbolic clone_session_id match.
          cloneFanout :: RuntimeState mode -> U.GetBool mode -> Value mode
                      -> EmittedPacket mode -> Integer -> Value mode -> U.GetInteger mode
                      -> Int -> EvalI mode [OutCopy mode]
          cloneFanout base active sessV inEp path cosV nowTs depth = do
            cp <- currentControlPlaneInput @mode
            sessI <- vBitsToSymInteger @mode sessV
            mcOuts <- sequence
              [ runEgress base depth (active .&& (sessI U..== fromInteger s))
                          (bvOfWidth wPort (repPort r)) path (repRid r) cosV nowTs inEp
              | (s, gid) <- replMirrorMcGroups (cpiReplication cp)
              , r <- maybe [] id (lookup gid (replMcastGroups (cpiReplication cp))) ]
            spOuts <- sequence
              [ runEgress base depth (active .&& (sessI U..== fromInteger s))
                          (bvOfWidth wPort (repPort r)) path (repRid r) cosV nowTs inEp
              | (s, sess) <- replMirrorSessions (cpiReplication cp), r <- msReplicas sess ]
            mrgReturn (concat mcOuts ++ concat spOuts)

        now0 <- ecTime <$> askEvalContext @mode
        drive 0 (rtPacket orig) pathNormal Nothing now0 trueB emptyPreservedMeta
      _ -> interpError
        "ArchDriver PsaExt: expected main = PSA_Switch(IngressPipeline(p,c,d), \
        \PacketReplicationEngine(), EgressPipeline(p,c,d), BufferingQueueingEngine())"
    where
      -- PSA packet-path codes (PSA_PacketPath_t enum order, psa.p4) and the
      -- recirculation port (PSA_PORT_RECIRCULATE) — arch-owned constants (D3),
      -- held here as v1model holds its drop port / instance_type codes.
      pathNormal, pathUnicast, pathMulticast, pathCloneI2E, pathCloneE2E, pathResubmit, pathRecirculate :: Integer
      pathNormal      = 0
      pathUnicast     = 1
      pathMulticast   = 2
      pathCloneI2E    = 3
      pathCloneE2E    = 4
      pathResubmit    = 5
      pathRecirculate = 6
      -- Map the PSA PSA_PacketPath_t ordinal this egress copy was produced under
      -- to the arch-agnostic OutCopy provenance.
      ocPathOf :: Integer -> PacketPath
      ocPathOf p
        | p == pathUnicast     = PNormalUnicast
        | p == pathMulticast   = PNormalMulticast
        | p == pathCloneI2E    = PCloneI2E
        | p == pathCloneE2E    = PCloneE2E
        | p == pathResubmit    = PResubmit
        | p == pathRecirculate = PRecirculate
        | otherwise            = PNormal
      portRecirculate :: Integer
      portRecirculate = 0xfffffffa

      -- The PSA metadata buses (one type-keyed VStruct each, seeded by the generic
      -- bus binding in Driver.drivePipeline).
      busIngParserIn, busIngIn, busIngOut, busEgrParserIn, busEgrIn, busEgrOut, busEgrDeparseIn :: String
      busIngParserIn  = "psa_ingress_parser_input_metadata_t"
      busIngIn        = "psa_ingress_input_metadata_t"
      busIngOut       = "psa_ingress_output_metadata_t"
      busEgrParserIn  = "psa_egress_parser_input_metadata_t"
      busEgrIn        = "psa_egress_input_metadata_t"
      busEgrOut       = "psa_egress_output_metadata_t"
      busEgrDeparseIn = "psa_egress_deparser_input_metadata_t"

      emitBoundOf :: StageNode -> EvalI mode Int
      emitBoundOf st = maybe (interpError ("ArchDriver PsaExt: no deparser emit bound for stage '" ++ stageName st ++ "'"))
                             mrgReturn (lookup (stageName st) emitBounds)
      stageName :: StageNode -> P4.Name
      stageName (StageBlock _ fqn _) = renderFQN fqn
      stageName (StagePackage _ _)   = error "ArchDriver PsaExt: a package has no stage name"
      stageName (StageExtern _ _)    = error "ArchDriver PsaExt: an extern has no stage name"

      -- The program-defined inter-block struct TYPE name at struct-param index 1 of
      -- a PSA block (the bus key): user_meta (Ingress/Egress control), resubmit_meta
      -- (IngressDeparser), recirculate_meta (EgressDeparser) — all at position 1 by
      -- the frozen PSA signatures. (Deferred: a semantic lookup off the package type
      -- variables instead of position.)
      secondStructBus :: StageNode -> EvalI mode P4.Name
      secondStructBus st = case [ tn | CParam _ (TVal (TStruct tn _)) _ _ <- params st ] of
        (_ : b : _) -> mrgReturn b
        _           -> interpError ("ArchDriver PsaExt: cannot resolve the preserved-metadata bus from stage '"
                                    ++ stageName st ++ "'")
        where params (StageBlock _ _ ps) = ps
              params (StagePackage _ _)  = []
              params (StageExtern _ _)   = []

      -- Output-metadata initials (psa.p4): seeded by interpreting each struct's
      -- 'InitConst' fields from the arch model ('asMetaSchema') — drop, clone,
      -- resubmit, class_of_service, multicast_group; clone_session_id/egress_port
      -- are 'LeaveUndefined' (the kernel skips them). The whole struct is handed to
      -- the kernel: output structs carry only 'InitConst'/'LeaveUndefined' fields,
      -- so no input/fresh value is minted here.
      resetIngressOutputMeta :: EvalI mode ()
      resetIngressOutputMeta = seedOutputs busIngOut
      resetEgressOutputMeta :: EvalI mode ()
      resetEgressOutputMeta = seedOutputs busEgrOut

      -- The intrinsic-metadata field list for one bus, read back from the arch
      -- model (the single source of shape + 'FieldFill').
      psaSchema :: P4.Name -> EvalI mode [MetaField]
      psaSchema bus = do
        sc <- currentStaticEnv @mode
        case [ mbFields b | b <- asMetaSchema (tmArch (scTarget sc)), mbStruct b == bus ] of
          (fs : _) -> pure fs
          []       -> interpError ("ArchDriver PsaExt: " ++ bus ++ " schema missing from the arch model")
      -- Seed the architecture INPUT fields of a bus (FromPort/FromInput/Derived);
      -- the timestamps are excluded (the schedule sets them from the threaded
      -- clock instant via 'setTs'/'advanceTs').
      seedInputs :: P4.Name -> EvalI mode ()
      seedInputs bus = do
        fs <- psaSchema bus
        seedMetaFields bus (filter (inputFill . mfFill) fs)
        where inputFill FromPort    = True
              inputFill FromInput   = True
              inputFill (Derived _) = True
              inputFill _           = False
      -- Seed a whole output bus: the kernel applies each field's 'InitConst' and
      -- skips 'LeaveUndefined'.
      seedOutputs :: P4.Name -> EvalI mode ()
      seedOutputs bus = psaSchema bus >>= seedMetaFields bus

      -- packet_path is a plain enum (TInteger ⇒ VInteger, D10).
      setPath :: String -> Integer -> EvalI mode ()
      setPath bus code = setBusField bus "packet_path" (VInteger (toSym True) (toSym code))
      setBitsBV :: String -> String -> U.GetSomeWordN mode -> EvalI mode ()
      setBitsBV bus fn b = setBusField bus fn (VBits (toSym True) b)
      setBitsN :: String -> String -> Integer -> EvalI mode ()
      setBitsN bus fn n = do
        w <- fieldWidth bus fn
        setBusField bus fn (VBits (toSym True) (bvOfWidth w n))

      -- Field bit-width read from the bus value (so no width is fabricated — it
      -- comes from the elaborated include struct via the seeded bus).
      fieldWidth :: String -> String -> EvalI mode Int
      fieldWidth bus fn = do
        v <- readBusField bus fn
        case v of
          VBits _ b -> mrgReturn (someBVWidth b)
          _         -> interpError ("ArchDriver PsaExt: " ++ bus ++ "." ++ fn ++ " is not bit<>")
      boolBus :: String -> String -> EvalI mode (U.GetBool mode)
      boolBus bus fn = do
        v <- readBusField bus fn
        case v of
          VBool _ b -> mrgReturn b
          _         -> interpError ("ArchDriver PsaExt: " ++ bus ++ "." ++ fn ++ " is not bool")

      -- Allocate a fresh defined-symbolic value of a bit field's type plus its
      -- integer view (for the monotonic-timestamp assume); the caller commits it to
      -- the bus and prunes non-monotonic paths under the present guard.
      -- Set a timestamp field to a clock instant, cast to the field's bit width.
      setTs :: String -> String -> U.GetInteger mode -> EvalI mode ()
      setTs bus fn t = do
        w <- fieldWidth bus fn
        castValue (VInteger (toSym True) t) (TBits (fromIntegral w)) >>= setBusField bus fn
      -- Advance the threaded clock instant across a timing boundary by a
      -- non-negative residence delay: 'C adds zero (no modeled queueing), 'S adds
      -- a fresh delay (sized to the field width) assumed >= 0, so the resulting
      -- instant is at/after the entry instant by construction.
      advanceTs :: String -> String -> U.GetInteger mode -> EvalI mode (U.GetInteger mode)
      advanceTs bus fn now = U.withMode @mode
        (mrgReturn now)
        (do w  <- fieldWidth bus fn
            dv <- freshDefinedValueFromType @mode (\nm -> toIdent <$> freshString nm) (bus ++ "." ++ fn ++ ".delay") (TBits (fromIntegral w))
            d  <- vBitsToSymInteger @mode dv
            assume (d U..>= 0)
            mrgReturn (now + d))

      runGuarded :: U.GetBool mode -> EvalI mode () -> EvalI mode ()
      runGuarded p act = U.mrgIf @mode p act (mrgReturn ())
      -- Reset to a base state for re-entry, preserving switch-lifetime persistent
      -- (register) state so a re-entered packet sees earlier writes.
      reentryReset :: RuntimeState mode -> EvalI mode ()
      reentryReset st = do
        cur <- get
        put st { rtPersistentState = rtPersistentState cur }
      -- Run a sub-computation under a distinct symbol namespace (independent fresh
      -- seeds per copy).
      nsLocal :: String -> EvalI mode a -> EvalI mode a
      nsLocal tag = localEvalContext @mode
        (\c -> c { ecSymbolNamespace = bump (ecSymbolNamespace c) })
        where bump ns = if null ns then tag else ns ++ "." ++ tag
      trueB :: U.GetBool mode
      trueB = U.withMode @mode True (con True)
      -- Recirculated / clone packet: emitted headers followed by the unparsed tail.
      packetOf :: EmittedPacket mode -> Packet mode
      packetOf = emittedPacketCursor
