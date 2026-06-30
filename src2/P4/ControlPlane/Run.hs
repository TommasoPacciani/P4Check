{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The control-plane DSL interpreter: @runCP@ runs a 'CPProgram' (a 'Core'
-- 'Block' over the 'CPExt' table-op grammar) between packets, mutating the
-- switch-lifetime 'rtControlPlane' state. It is the dual of symbolic table
-- input — declarative table contents supplied as a co-program.
--
-- This is the mint side of the data-vs-interpretation seam: every op produces
-- 'InstalledEntry' / 'ActionChoice' *data* and writes it into 'rtControlPlane'.
-- Turning that data back into match-action rows is 'Eval.applyTable's job.
module ControlPlane.Run
  ( runCP
  , seedProgramEntries
  ) where

import Control.Monad (forM, zipWithM)
import Data.Bits (popCount)
import Data.List (findIndex)
import Data.Maybe (catMaybes, fromMaybe, isNothing, listToMaybe)

import Grisette (mrgReturn, symNot, toSym, (.&&), (.||))
import qualified Grisette.Unified as U
import Text.Megaparsec.Pos (initialPos)

import qualified Surface.Ast as P4
import qualified Core as C
import ControlPlane (CPExt(..), CPProgram)
import Eval
  ( EvalArchExt(..), evalExpr, evalStmt
  , controlPlaneSymNamespace, prefixMask, clampInt )
import Eval.TableShape (RankSource(..), tableRegime, resolveEntryPriorities)
import Eval.ParserFuel (typeWidthBits)
import Runtime.BinOp (evalBinOp)
import Runtime.Context (currentStaticEnv)
import Runtime.Fresh (freshDefinedValueFromType)
import Foundation.Stateful (statefulSchemaId, StatefulKind(..))
import Runtime.Value.Conversion (vBitsToSymInteger)
import Runtime.Monad (get, mrgModify', throwRealError)
import Runtime.Env
  ( EvalI, EvalCStep, interpError, scTables, scValueSets, scTarget, tdShape, TableShape(..), TableAction(..)
  , AssocMap
  , ColPattern(..), ActionChoice(..), InstalledEntry(..), EntryAction(..), TableRules(..)
  , CPTables(..), ValueSetRules(..), ValueSetEntry(..), ControlPlaneState(..)
  , MeterConfig(..), MeterParams(..)
  , rtControlPlane )
import Runtime.Target (idEntryAnnPriority, tmImpl, sbMeterAlgo, idStateful)
import qualified Runtime.Target as T
import Foundation.Type (VType(..), ValType, ExprTy(..), InterpError(AssumptionViolated))
import Runtime.Value (Value(..))

-- | Run a control-plane program: it reuses the Core statement evaluator wholesale
-- (trust-by-construction — only controller nodes ever fill the 'CPExt' hole).
runCP :: forall mode. EvalCStep mode => CPProgram -> EvalI mode ()
runCP = mapM_ (evalStmt @CPExt)

instance EvalArchExt CPExt where
  evalArchExt :: forall mode. EvalCStep mode
              => P4.Location -> CPExt -> EvalI mode (Value mode)
  evalArchExt _loc = \case
    CPSkip         -> mrgReturn VVoid
    CPHavoc t      -> do s <- shapeOf t; havoc t s;                          mrgReturn VVoid
    CPHavocAll     -> do sc <- currentStaticEnv @mode
                         mapM_ (\(t, td) -> havoc t (tdShape td)) (scTables sc)
                         mapM_ (uncurry havocValueSet) (scValueSets sc)
                         mrgReturn VVoid
    CPAdd    t e   -> do s <- shapeOf t; cpInstallEntry s t e;               mrgReturn VVoid
    CPRemove t k mp   -> do s <- shapeOf t; onEntries t (removeBy s k mp);     mrgReturn VVoid
    CPModify t k mp a -> do s <- shapeOf t; eact <- entryAction s t a; onEntries t (modifyBy s k mp eact); mrgReturn VVoid
    CPSetDefault t a  -> do s <- shapeOf t; ac <- concreteChoice s t a; onDefault t ac; mrgReturn VVoid
    CPSetMeter m es   -> do setMeterConfig m es;                              mrgReturn VVoid
    CPAddValueSet{}    -> interpError "control plane: value_set programming not yet modelled"
    CPRemoveValueSet{} -> interpError "control plane: value_set programming not yet modelled"
    where
      -- CPSetMeter: install a meter instance's rate/burst parameters. The marker
      -- algorithm is an architecture fact ('sbMeterAlgo') that fixes how many
      -- numbers the controller supplies and how they are interpreted.
      setMeterConfig :: P4.Name -> [C.Expr CPExt] -> EvalI mode ()
      setMeterConfig m es = do
        vals <- mapM (\e -> evalExpr e >>= vBitsToSymInteger @mode) es
        algo <- sbMeterAlgo . idStateful . tmImpl . scTarget <$> currentStaticEnv @mode
        params <- case (algo, vals) of
          (T.TrTCM, [cir, cbs, pir, pbs]) -> mrgReturn (TrTCMParams cir cbs pir pbs)
          (T.SrTCM, [cir, cbs, ebs])      -> mrgReturn (SrTCMParams cir cbs ebs)
          (T.TrTCM, _) -> interpError ("control plane: trTCM meter '" ++ m ++ "' expects [cir, cbs, pir, pbs]")
          (T.SrTCM, _) -> interpError ("control plane: srTCM meter '" ++ m ++ "' expects [cir, cbs, ebs]")
        let sid = statefulSchemaId StatefulMeter m
        mrgModify' @mode $ \rt ->
          rt { rtControlPlane = (rtControlPlane rt)
                 { cpsMeters = upsert sid (MeterConfig params) (cpsMeters (rtControlPlane rt)) } }

      -- CPSetDefault: set a table's default action (entries model only).
      onDefault :: P4.Name -> ActionChoice mode -> EvalI mode ()
      onDefault t ac = get >>= \rt -> case cpsTables (rtControlPlane rt) of
        ByEntries m pools -> do let rules = fromMaybe (TableRules [] Nothing) (lookup t m)
                                setTables (ByEntries (upsert t rules { trDefault = Just ac } m) pools)
        ByActions _ -> interpError ("control plane: set-default on actions-model table " ++ t)

      -- CPHavoc: re-choose the whole table. Entries model ⇒ @size@ open rows with
      -- fresh presence/patterns/rank/action; actions model ⇒ a no-op: under
      -- 'ByActions' every apply mints its own action choice, so the table's
      -- contents are already re-chosen at each read and an explicit havoc adds
      -- nothing. (The verification pipeline never seeds the actions model via a
      -- controller op; this branch is reached by the STF symbolic-inclusion replay,
      -- whose epoch-0 'CPHavocAll' is now subsumed by per-apply minting.)
      havoc :: P4.Name -> TableShape -> EvalI mode ()
      havoc t s = get >>= \rt -> case cpsTables (rtControlPlane rt) of
        ByActions _ -> mrgReturn ()
        ByEntries m pools -> case tsSize s of
          Just n | n > 0 -> do
            -- A shared profile\/selector pool is havoc'd once per instance: the
            -- first table to havoc mints @poolSize@ fresh members under the
            -- instance name; tables that share it reuse the same members.
            pools' <- case tsImpl s of
              Just (prof, sz) | isNothing (lookup prof pools) -> do
                members <- mapM (\k -> havocChoice prof s ("m" ++ show k)) [0 .. sz - 1]
                mrgReturn (upsert prof members pools)
              _ -> mrgReturn pools
            countV <- fresh t TInteger "numInstalled"
            es     <- mapM (mintOpen t s countV) [0 .. n - 1]
            dflt   <- havocChoice t s "default"
            setTables (ByEntries (upsert t (TableRules es (Just dflt)) m) pools')
          _ -> interpError ("control plane: havoc needs a positive size for table " ++ t)

      -- CPHavocAll value_set leg: re-choose a value_set's membership — @size@ open
      -- member slots, each a fresh presence bit and a fresh per-column pattern
      -- ('freshCol', the same mint the entries model uses for a table row). The
      -- §13.6 dual of a table havoc; the membership a @select@-on-value_set tests.
      havocValueSet :: P4.Name -> ([(C.KeyMatchKind, ValType)], Integer) -> EvalI mode ()
      havocValueSet vs (cols, sz)
        | sz <= 0   = mrgReturn ()
        | otherwise = do
            countV <- fresh vs TInteger "numInstalled"
            es <- forM [0 .. sz - 1] $ \i -> do
              let tag = "m" ++ show i
              inst <- evalBinOp P4.LEQ (VInteger (toSym True) (litI (i + 1))) countV >>= asBool
              cps  <- zipWithM (freshCol vs tag) [0 ..] cols
              mrgReturn ValueSetEntry { vseInstalled = inst, vsePattern = map fst cps }
            modifyValueSets (upsert vs (ValueSetRules es))

      -- One fresh open entry: installed iff its slot is below the (fresh) count,
      -- fresh column patterns, regime rank, fresh action choice.
      mintOpen :: P4.Name -> TableShape -> Value mode -> Integer
               -> EvalI mode (InstalledEntry mode)
      mintOpen t s countV i = do
        let tag = "e" ++ show i
        inst <- evalBinOp P4.LEQ (VInteger (toSym True) (litI (i + 1))) countV >>= asBool
        cps  <- zipWithM (freshCol t tag) [0 ..] (tsKeys s)
        let cols  = map fst cps
            plens = catMaybes (map snd cps)
        rank <- case tableRegime s of
                  PrefixLength    -> mrgReturn (fromMaybe (litI 0) (listToMaybe plens))
                  NumericPriority -> fresh t TInteger (tag ++ "_prio") >>= asInt
                  NoRank          -> mrgReturn (litI 0)
        act  <- case tsImpl s of
                  Just (_, poolSize) -> do
                    member <- fresh t TInteger (tag ++ "_member") >>= asInt
                    -- A controller references an existing pool member, so the
                    -- member index must lie in [0, poolSize). An out-of-range
                    -- index denotes no real controller configuration; prune it.
                    lo <- evalBinOp P4.LEQ (VInteger (toSym True) (litI 0)) (VInteger (toSym True) member) >>= asBool
                    hi <- evalBinOp P4.LEQ (VInteger (toSym True) member) (VInteger (toSym True) (litI (toInteger (poolSize - 1)))) >>= asBool
                    U.mrgIf @mode (lo .&& hi) (mrgReturn ()) (throwRealError (Right AssumptionViolated))
                    mrgReturn (ActMember member)
                  Nothing -> ActDirect <$> havocChoice t s tag
        mrgReturn InstalledEntry { eInstalled = inst, eKey = cols, eRank = rank, eAction = act }

      -- The mint half of the symbolic column match: fresh pattern value(s) typed
      -- by the schema column type, packaged as a 'ColPattern' (plus the lpm prefix
      -- length, the column's rank contribution). @optional@ is exact-or-wildcard
      -- (psa.p4: "either an exact match, or a wildcard matching any value for the
      -- entire field"), so it mints the union of those two reachable states under
      -- a fresh present bit — never a mask (a boolean optional key cannot take one).
      freshCol :: P4.Name -> String -> Int -> (C.KeyMatchKind, ValType)
               -> EvalI mode (ColPattern mode, Maybe (U.GetInteger mode))
      freshCol t tag j (kmk, ty) = case kmk of
        C.SelectorKey             -> mrgReturn (CWild, Nothing)
        C.ValueMatch C.MKExact    -> do v <- fv "v";                  mrgReturn (CExact v, Nothing)
        C.ValueMatch C.MKTernary  -> do v <- fv "v"; m <- fv "m";     mrgReturn (CMask v m, Nothing)
        C.ValueMatch C.MKRange    -> do lo <- fv "lo"; hi <- fv "hi"; mrgReturn (CRange lo hi, Nothing)
        C.ValueMatch C.MKOptional -> do
          v       <- fv "v"
          present <- freshBit t (col "present")
          cp      <- U.mrgIf @mode present (mrgReturn (CExact v)) (mrgReturn CWild)
          mrgReturn (cp, Nothing)
        C.ValueMatch C.MKLpm      -> do
          v   <- fv "v"
          plV <- fresh t TInteger (col "plen") >>= (`clampInt` w)
          m   <- prefixMask w plV
          pl  <- asInt plV
          mrgReturn (CMask v m, Just pl)
        where
          fv r  = fresh t ty (col r)
          col r = tag ++ "_c" ++ show j ++ "_" ++ r
          w     = fromMaybe 0 (typeWidthBits ty)

      -- CPRemove / CPModify identify an installed entry by key *identity* (key
      -- patterns plus, in the priority regime, the entry's rank == the requested
      -- priority) and edit it via the symbolic presence/action bits (length-stable,
      -- mergeable): a removed entry has its installed bit cleared; a modified entry
      -- has its action conditionally repointed. Both no-op when no entry matches.
      removeBy :: TableShape -> [C.KeysetPattern CPExt] -> Maybe (C.Expr CPExt)
               -> [InstalledEntry mode] -> EvalI mode [InstalledEntry mode]
      removeBy s k mPrioE es = do
        kpat  <- mapM evalKeyset k
        mPrio <- traverse (\e -> evalExpr e >>= asInt) mPrioE
        forM es $ \e -> do
          hit <- matchEntry s mPrio kpat e
          mrgReturn e { eInstalled = eInstalled e .&& symNot hit }

      modifyBy :: TableShape -> [C.KeysetPattern CPExt] -> Maybe (C.Expr CPExt)
               -> EntryAction mode -> [InstalledEntry mode] -> EvalI mode [InstalledEntry mode]
      modifyBy s k mPrioE eact es = do
        kpat  <- mapM evalKeyset k
        mPrio <- traverse (\e -> evalExpr e >>= asInt) mPrioE
        forM es $ \e -> do
          hit <- matchEntry s mPrio kpat e
          act <- U.mrgIf @mode (eInstalled e .&& hit) (mrgReturn eact) (mrgReturn (eAction e))
          mrgReturn e { eAction = act }

      -- Entry identity: key patterns equal, plus — in the 'NumericPriority' regime
      -- when a priority is supplied — the stored rank equals the requested priority.
      matchEntry :: TableShape -> Maybe (U.GetInteger mode) -> [ColPattern mode]
                 -> InstalledEntry mode -> EvalI mode (U.GetBool mode)
      matchEntry s mPrio kpat e = do
        k <- keyEq (eKey e) kpat
        case (tableRegime s, mPrio) of
          (NumericPriority, Just pr) -> do
            r <- evalBinOp P4.Eq (VInteger (toSym True) (eRank e)) (VInteger (toSym True) pr) >>= asBool
            mrgReturn (k .&& r)
          _ -> mrgReturn k

      -- Symbolic key identity: same arity and per-column same constructor with
      -- (symbolically) equal operands.
      keyEq :: [ColPattern mode] -> [ColPattern mode] -> EvalI mode (U.GetBool mode)
      keyEq a b
        | length a /= length b = mrgReturn (toSym False)
        | otherwise            = foldr (.&&) (toSym True) <$> zipWithM colEq a b
        where
          colEq (CExact x)     (CExact y)     = veq x y
          colEq (CMask x mx)   (CMask y my)   = (.&&) <$> veq x y <*> veq mx my
          colEq (CRange lx hx) (CRange ly hy) = (.&&) <$> veq lx ly <*> veq hx hy
          colEq CWild          CWild          = mrgReturn (toSym True)
          colEq _              _              = mrgReturn (toSym False)
          veq u v = evalBinOp P4.Eq u v >>= asBool

      -- Symbolic minting: fresh structured-symbolic values under this table's
      -- control-plane symbol namespace.
      fresh :: P4.Name -> ValType -> String -> EvalI mode (Value mode)
      fresh t ty nm = freshDefinedValueFromType @mode (controlPlaneSymNamespace t) nm ty

      freshBit :: P4.Name -> String -> EvalI mode (U.GetBool mode)
      freshBit t nm = fresh t TBool nm >>= asBool

      asBool :: Value mode -> EvalI mode (U.GetBool mode)
      asBool = \case VBool _ b -> mrgReturn b
                     _         -> interpError "control plane: expected boolean value"

      asInt :: Value mode -> EvalI mode (U.GetInteger mode)
      asInt = \case VInteger _ i -> mrgReturn i
                    _            -> interpError "control plane: expected integer value"

upsert :: Eq k => k -> v -> [(k, v)] -> [(k, v)]
upsert k v m = (k, v) : filter ((/= k) . fst) m

--------------------------------------------------------------------------------
-- The concrete-mint surface, generic over the architecture extension @x@.
--
-- These build 'InstalledEntry' / 'ActionChoice' *data* from an IR 'C.Entry' and
-- write it into 'rtControlPlane'. They are shared by the 'CPExt' 'CPAdd' dispatch
-- (at @x = CPExt@) and by 'seedProgramEntries' (at the program's own @x@), so the
-- STF-driven add and the program-declared initial @entries@ mint identically.
--------------------------------------------------------------------------------

-- | The control-plane-facing shape of a table, by name (4a).
shapeOf :: forall mode. EvalCStep mode => P4.Name -> EvalI mode TableShape
shapeOf t = currentStaticEnv @mode >>= \sc ->
  maybe (interpError ("control plane: unknown table " ++ t))
        (pure . tdShape) (lookup t (scTables sc))

-- | Read the entries map, apply a structural edit, write it back (preserving
-- the table's default); entry ops on an actions-model table fail loud.
onEntries :: forall mode. EvalCStep mode
          => P4.Name
          -> ([InstalledEntry mode] -> EvalI mode [InstalledEntry mode])
          -> EvalI mode ()
onEntries t f = get >>= \rt -> case cpsTables (rtControlPlane rt) of
  ByEntries m pools -> do let rules = fromMaybe (TableRules [] Nothing) (lookup t m)
                          es' <- f (trEntries rules)
                          setTables (ByEntries (upsert t rules { trEntries = es' } m) pools)
  ByActions _ -> interpError ("control plane: entry op on actions-model table " ++ t)

-- | Install one IR entry into the entries-model control-plane state, exactly as
-- 'CPAdd' does: resolve its action (a direct choice, or a member appended to the
-- shared profile pool) and prepend the minted 'InstalledEntry'. Shared by the
-- 'CPAdd' dispatch and 'seedProgramEntries'.
cpInstallEntry :: forall x mode. (EvalArchExt x, EvalCStep mode)
               => TableShape -> P4.Name -> C.Entry x -> EvalI mode ()
cpInstallEntry s t e@(C.Entry _ action _ _ _) = do
  eact <- entryAction s t action
  onEntries t (\es -> (: es) <$> mintAdd s eact e)

-- | CPAdd: the concrete dual — evaluate the IR entry into the same shape. The
-- action is supplied as a precomputed 'EntryAction' (a direct choice, or a pool
-- member already appended to the shared profile pool).
mintAdd :: forall x mode. (EvalArchExt x, EvalCStep mode)
        => TableShape -> EntryAction mode -> C.Entry x -> EvalI mode (InstalledEntry mode)
mintAdd s eact (C.Entry keyset _action mPrio _ _) = do
  cols <- mapM evalKeyset keyset
  let rank = case tableRegime s of
        PrefixLength    -> sum [ maybe 0 (toInteger . popCount) (constInt mE) | C.KMask _ mE <- keyset ]
        NumericPriority -> fromMaybe 0 (mPrio >>= constInt)
        NoRank          -> 0
  mrgReturn InstalledEntry { eInstalled = toSym True, eKey = cols
                           , eRank = litI rank, eAction = eact }

-- | An entry's action, dispatched by table implementation: a profile\/selector
-- table appends the resolved choice as a member of the shared pool and the entry
-- references it by index ('ActMember'); a plain table stores the choice directly
-- ('ActDirect').
entryAction :: forall x mode. (EvalArchExt x, EvalCStep mode)
            => TableShape -> P4.Name -> C.ActionRef x -> EvalI mode (EntryAction mode)
entryAction s t a = do
  ac <- concreteChoice s t a
  case tsImpl s of
    Just (prof, _) -> ActMember <$> appendMember prof ac
    Nothing        -> mrgReturn (ActDirect ac)

-- | Append a member to a profile instance's shared pool, returning its index.
appendMember :: forall mode. EvalCStep mode
             => P4.Name -> ActionChoice mode -> EvalI mode (U.GetInteger mode)
appendMember prof ac = get >>= \rt -> case cpsTables (rtControlPlane rt) of
  ByEntries m pools -> do let p = fromMaybe [] (lookup prof pools)
                          setTables (ByEntries m (upsert prof (p ++ [ac]) pools))
                          mrgReturn (litI (toInteger (length p)))
  ByActions _ -> interpError ("control plane: profile member add on actions-model table " ++ prof)

-- | A concrete action choice for a named 'ActionRef': its static index plus its
-- evaluated arguments.
concreteChoice :: forall x mode. (EvalArchExt x, EvalCStep mode)
               => TableShape -> P4.Name -> C.ActionRef x -> EvalI mode (ActionChoice mode)
concreteChoice s t (C.ActionRef an args) = do
  vals  <- mapM evalExpr args
  case findIndex ((== C.refName an) . taIdentity) (tsActions s) of
    Just i  -> mrgReturn ActionChoice { acWhich = litI (toInteger i)
                                      , acData = [(taIdentity (tsActions s !! i), vals)] }
    Nothing -> interpError ("control plane: action " ++ C.refName an ++ " not in table " ++ t)

-- | A keyset pattern as a stored 'ColPattern' (operands evaluated to values).
evalKeyset :: forall x mode. (EvalArchExt x, EvalCStep mode)
           => C.KeysetPattern x -> EvalI mode (ColPattern mode)
evalKeyset = \case
  C.KValue e     -> CExact <$> evalExpr e
  C.KMask v m    -> CMask  <$> evalExpr v <*> evalExpr m
  C.KRange lo hi -> CRange <$> evalExpr lo <*> evalExpr hi
  C.KDontCare    -> mrgReturn CWild
  C.KDefault     -> mrgReturn CWild
  C.KSetRef _    -> interpError "control plane: value_set keyset unsupported"

setTables :: forall mode. EvalCStep mode => CPTables mode -> EvalI mode ()
setTables tc = mrgModify' @mode
  (\c -> c { rtControlPlane = (rtControlPlane c) { cpsTables = tc } })

modifyValueSets :: forall mode. EvalCStep mode
                => (AssocMap P4.Name (ValueSetRules mode) -> AssocMap P4.Name (ValueSetRules mode))
                -> EvalI mode ()
modifyValueSets f = mrgModify' @mode
  (\c -> c { rtControlPlane = (rtControlPlane c) { cpsValueSets = f (cpsValueSets (rtControlPlane c)) } })

-- | A symbolic action choice over all the table's actions: a fresh selector index
-- and fresh data for every action's control-plane (directionless) params (eager
-- over the action list), under the table's 'controlPlaneSymNamespace'. Shared by
-- the 'ByEntries' open-row mint (its default action + profile/selector members)
-- and the 'ByActions' harness seed ('mintAllChoices').
havocChoice :: forall mode. EvalCStep mode
            => P4.Name -> TableShape -> String -> EvalI mode (ActionChoice mode)
havocChoice t s tag = do
  whichV <- freshDefinedValueFromType @mode (controlPlaneSymNamespace t) (tag ++ "_which") TInteger
  which  <- case whichV of
              VInteger _ i -> mrgReturn i
              _            -> interpError "control plane: expected integer value"
  -- A controller can only install an entry whose action is installable (NOT
  -- @defaultonly), so the open row's action index must name one of those actions.
  -- Models picking an out-of-range / @defaultonly index denote no real controller
  -- configuration; prune them through the 'AssumptionViolated' channel. (An open
  -- row that is not installed has an irrelevant index, so constraining it removes
  -- no installed-configuration behaviour.)
  let installable = [ i | (i, ok) <- zip [0 :: Int ..] (tsInstallable s), ok ]
  validWhich <- case installable of
    [] -> mrgReturn (toSym False)
    _  -> foldr (.||) (toSym False) <$>
            traverse (\i -> evalBinOp P4.Eq (VInteger (toSym True) which) (VInteger (toSym True) (litI (toInteger i))) >>= asBool)
                     installable
  U.mrgIf @mode validWhich (mrgReturn ()) (throwRealError (Right AssumptionViolated))
  dat    <- forM (tsActions s) $ \ta ->
    (,) (taIdentity ta) <$> zipWithM
      (\i pty -> freshDefinedValueFromType @mode (controlPlaneSymNamespace t) (tag ++ "_" ++ taIdentity ta ++ "_" ++ show i) pty)
      [0 :: Int ..] (taParamTypes ta)
  mrgReturn ActionChoice { acWhich = which, acData = dat }
  where
    asBool :: Value mode -> EvalI mode (U.GetBool mode)
    asBool = \case VBool _ b -> mrgReturn b
                   _         -> interpError "havocChoice: expected bool"

litI :: forall mode. EvalCStep mode => Integer -> U.GetInteger mode
litI = toSym

constInt :: C.Expr x -> Maybe Integer
constInt e = case C.eNode e of
  C.ELit (C.LInt n) -> Just n
  C.ECoerce inner   -> constInt inner
  _                 -> Nothing

-- | Seed a program's mutable (non-@const@) initial @entries@ into the
-- control-plane state once at device start — the program-declared rules a
-- controller may later change. @const@ entries (and whole @const entries@
-- tables) are immutable and stay on the data-plane's fixed-row path, so they are
-- not seeded here. The §14.2.1.4.1 positional priority assignment is resolved
-- over each table's full entry list (so seeded entries share the const entries'
-- priority space) via 'resolveEntryPriorities'. No-op under the actions model
-- (no entries to hold) and harmlessly overwritten by 'CPHavocAll' under the
-- symbolic-entries model.
seedProgramEntries :: forall x mode. (EvalArchExt x, EvalCStep mode)
                   => C.Program x -> EvalI mode ()
seedProgramEntries (C.Program _ _ decls) = get >>= \rt -> case cpsTables (rtControlPlane rt) of
  ByActions _ -> mrgReturn ()
  ByEntries{} -> do
    sc <- currentStaticEnv @mode
    let annPol = idEntryAnnPriority (tmImpl (scTarget sc))
    sequence_
      [ cpInstallEntry s (C.tblName t) e { C.enPriority = Just (priLit prio) }
      | C.DTable t <- decls
      , not (C.tblConst t)
      , Just td <- [lookup (C.tblName t) (scTables sc)]
      , let s = tdShape td
      , (prio, e) <- zip (resolveEntryPriorities (C.tblLargestPriorityWins t) annPol (C.tblEntries t))
                         (C.tblEntries t)
      , not (C.enConst e) ]
  where
    -- A resolved §14.2.1.4.1 priority as an integer literal, so 'mintAdd' reads
    -- it through the same explicit-priority path the STF add uses. The annotation
    -- type is irrelevant — 'mintAdd' only inspects the literal payload.
    priLit :: Integer -> C.Expr x
    priLit p = C.Expr (C.Ann (TVal TInteger) noLoc) (C.ELit (C.LInt p))
    noLoc = initialPos "<seed>"
