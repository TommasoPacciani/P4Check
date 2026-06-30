{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Single-epoch transition extraction (S2): run the instrumented src2 evaluator
-- once from a fully-symbolic register pre-state ('SeedFresh') to read off the
-- transition RELATION, and once from the device-start seed ('SeedInitial', zero
-- packets) to read off the initial CONDITION, then lift both into a
-- 'SymbolicStepSystem' for nuXmv. The semantics are USED, never reimplemented:
-- the interpreter ('buildTracePrepared'), instrumentation
-- ('instrumentBoundaries'), atom evaluator ('evalAtom') and well-formedness
-- predicate ('wellFormedJoint') are invoked exactly as the k-induction engine
-- invokes them.
--
-- The register substrate is the unified symbolic array: a lane's post array is a
-- functional @store@-term over its fresh pre-symbol (never a re-minted symbol),
-- so @next(r) := lower(post)@ with the pre-symbol lowering directly to the
-- current-state var — no post-state\/rename machinery. Out-of-bounds disposition
-- (undefined read \/ no-op write) is already baked into the term by the
-- register-apply site, so no domain exclusion is emitted.
--
-- This module is Part 1 (registers + atoms + init + domain). Control-plane
-- witnesses (ByActions 'Fresh'\/'Fixed') are Parts 2\/3; until then a program
-- that mints any witness fails loud ('ControlPlaneUnsupported'), never silently
-- unsound.
module Verify.NuXmv.Extract
  ( extractStepSystem
  , ExtractError(..)
  , DecodeContext(..)
  ) where

import Data.Bifunctor (first)
import Data.List (nub)
import Data.Foldable (traverse_)
import Data.Maybe (fromMaybe, isNothing)
import qualified Data.Map.Strict as Map
import Data.String (fromString)
import GHC.TypeNats (KnownNat, type (<=))
import qualified Type.Reflection as R

import Grisette
  ( Union, con, simpleMerge, toGuardedList, bv, symOr, (.==)
  , pattern SomeSymWordN, SomeSymWordN, SymWordN )
import Grisette.Unified (EvalModeTag(..))
import Grisette.Internal.SymPrim.SymArray (SymArray(..))
import qualified Grisette.Internal.SymPrim.SymArray as Arr
import Grisette.Internal.SymPrim.SymBool (SymBool)
import Grisette.Internal.SymPrim.SymBV (SymIntN)
import Grisette.Internal.SymPrim.Prim.Internal.Term (showUntyped, pattern SymTerm)
import Grisette.Internal.Core.Data.Class.SimpleMergeable (SimpleMergeable)

import qualified Surface.Ast as P4
import Driver (PreparedP4(..), prepareP4)
import Runtime.Env
  ( EvalContext(..), StaticContext(..), RunConfig(..)
  , CPInputModel(..), ActionLifetime(..), cpiTables
  , TableDenotation(..), TableShape(..), TableAction(..), tsImpl, PersistentState(..)
  , ApplyWitness(..)
  , lookupMaybe )
import Runtime.Ops (integerToBV, boolToSymWordN1, concatBits)
import Runtime.Stateful (statefulLaneId)
import Runtime.Stateful.Lane (StatefulLane(..), StatefulObject(..))
import Runtime.Stateful.Instance (eiCarrier)
import Runtime.Value (Value(..))
import Foundation.Stateful (StatefulSchemaId, LaneId)
import Foundation.Ref (KeyMatchKind(..))
import Eval.Input (RunInput(..), SeedMode(..), PacketInput(..))
import Foundation.Type (Error, ValType)

import Verify.Trace (StepObs(..), JointState, buildTracePrepared, traceWitnesses)
import Verify.WellFormed (CarrierMap, wellFormedJoint)
import Verify.Atom (evalAtom)
import Verify.Spec
  ( E(..), Binder, binderName, binderSnapName
  , collectAtoms, collectHits, rewriteBindersE, bindersToRunInput )
import Verify.Instrument (instrumentBoundaries)
import Verify.Engine (mkConsistency)

import Verify.NuXmv.Lower
  ( LowerError, LowerM, runLower, lowerBool
  , lowerBoolArray, lowerWordArray, lowerIntArray )
import Verify.NuXmv.Model
  ( SymbolicStepSystem, mkSymbolicStepSystem
  , StepConstraint(..), StepConstraintKind(..)
  , StepInputSource, StepFrozenSource(..) )
import Verify.NuXmv.Syntax (SmvExpr, SmvVarClass(..), var, orE)

--------------------------------------------------------------------------------
-- Public surface
--------------------------------------------------------------------------------

-- | What went wrong extracting the step system.
data ExtractError
  = UnboundedLane String              -- ^ IntegerLane (counter/meter): out of scope for now
  | NonSymbolBase String              -- ^ a SeedFresh pre-lane array is not a bare symbol (misuse)
  | ControlPlaneUnsupported ActionLifetime Int  -- ^ Part 3: Fixed witnesses present, not yet encoded
  | ByEntriesUnsupported Int          -- ^ CPByEntries with witnesses: ByActions-only backend
  | ConsistencyFailed String          -- ^ mkConsistency rejected the witnesses (unknown table)
  | UnlowerableKey String String      -- ^ a Fixed table's key/data column is not a packable scalar
  | PrepareFailed String
  | InstrumentFailed String
  | TraceEmpty String                 -- ^ no successful leaf to extract a relation/seed from
  | LaneMismatch String               -- ^ a fresh lane has no matching initial/post lane
  | SystemInvalid String              -- ^ mkSymbolicStepSystem rejected the assembly
  | LowerFailed LowerError
  deriving (Show)

-- | Everything S3's translate-back feeds 'Verify.Counterexample.concretizeCounterexample'.
data DecodeContext = DecodeContext
  { dcSchemas  :: [(String, TableShape)]   -- ^ table schemas (witness decode)
  , dcObs      :: [StepObs 'S]             -- ^ the one epoch's symbolic observations
  , dcPins     :: [PacketInput 'S]         -- ^ the per-epoch packet inputs (one here)
  , dcLifetime :: Maybe ActionLifetime     -- ^ CPByActions lifetime (Nothing = CPByEntries)
  }

-- | Extract the single-epoch transition system + decode context for one property.
extractStepSystem
  :: P4.Program
  -> RunInput 'S            -- ^ @baseRun@: riControl = CPByActions {Fixed|Fresh}
  -> [Binder]
  -> [E]                    -- ^ the formula's distinct atoms to latch
  -> PacketInput 'S         -- ^ the one symbolic packet input for the step
  -> Either ExtractError (SymbolicStepSystem, DecodeContext, [(E, String)])
extractStepSystem prog baseRun binders atoms pin = do
  -- Instrumentation plan (mirrors Verify.Engine.verifyLTL).
  let rew = rewriteBindersE (map binderName binders)
      uniqueAtoms = nub atoms
      plans = [(a, collectAtoms (rew a)) | a <- uniqueAtoms]
      offsetList = scanl (+) 0 (map (length . snd) plans)
      globalAtoms =
        [ (gid, expr, loc)
        | ((_a, locals), off) <- zip plans offsetList
        , (gid, (_lid, expr, loc)) <- zip [off ..] locals ]
      hits = nub (concatMap (collectHits . rew) uniqueAtoms)
      atomLabels = [(a, "ap_" ++ show i) | (i, a) <- zip [0 :: Int ..] uniqueAtoms]
      -- Each atom paired with its label and its base offset into the global atom
      -- list (both 'atomLabels' and 'offsetList' are in 'uniqueAtoms' order, so
      -- the offset is carried directly — no partial lookup with a default).
      atomPlan = zipWith (\(a, nm) off -> (a, nm, off)) atomLabels offsetList

  instrumented <- first InstrumentFailed (instrumentBoundaries prog globalAtoms hits)

  let base' = rcSymbolNamespace (riRunConfig baseRun)
      riWith ns seed = baseRun
        { riSeed = seed
        , riBinders = bindersToRunInput binders
        , riRunConfig = (riRunConfig baseRun) { rcSymbolNamespace = ns } }
      riInitial = riWith (base' ++ ".base") SeedInitial
      riFresh = riWith (base' ++ ".step") SeedFresh

  p <- first (PrepareFailed . show) (prepareP4 instrumented riInitial)

  let static = ecStatic (p4Context p)
      carriers :: CarrierMap
      carriers = [ (sid, eiCarrier ei) | (sid, ei) <- scExternInstances static ]
      schemas = [ (n, tdShape td) | (n, td) <- scTables static ]
      cpModel = cpiTables (riControl baseRun)
      lifetime = case cpModel of CPByActions lt -> Just lt; CPByEntries -> Nothing

      freshTrace = buildTracePrepared p riFresh [pin]
      initialTrace = buildTracePrepared p riInitial []

  -- The fresh pre-state (relation seed) and the device-start seed (init).
  (freshPreJoint, freshObs) <- firstRight "fresh epoch" freshTrace
  (initPreJoint, _initObs) <- firstRight "initial seed" initialTrace
  let freshPrePS = fst freshPreJoint
      initialPS = fst initPreJoint

  -- Control-plane witnesses. 'Fresh': the witness symbols default to IVAR
  -- (re-rolled each step = fresh per epoch); the only obligation is within-epoch
  -- functional consistency (equal key ⇒ equal entry), emitted as one INVAR via
  -- the engine's 'mkConsistency'. 'Fixed': entries must persist across steps, so
  -- IVAR is wrong — per (direct) table a frozen packed-entry function-of-key
  -- array ties each witness's @(hit, which, all-action data)@ to @f(key)@; equal
  -- keys then give equal entries at every step structurally. CPByEntries is out
  -- of scope (this backend is ByActions-only).
  let witnesses = traceWitnesses freshObs
      isDirect tname = case lookup tname (scTables static) of
        Just td -> Right (isNothing (tsImpl (tdShape td)))
        Nothing -> Left ("functional-consistency witness names unknown table: " ++ tname)
  (controlInvars, controlFrozen) <- case (lifetime, witnesses) of
    (_, [])          -> Right ([], [])
    (Just Fresh, _)  -> (\c -> ([c], [])) <$> first ConsistencyFailed (mkConsistency Fresh isDirect freshObs)
    (Just Fixed, ws) -> buildFixed schemas (map snd ws)
    (Nothing, ws)    -> Left (ByEntriesUnsupported (length ws))

  -- Per-lane plans (value + definedness-taint sibling), from the fresh pre-state.
  lanePlans <-
    concat <$> traverse
      (\(sid, preObj) -> do
          initObj <- maybe (Left (LaneMismatch ("missing initial object " ++ show sid))) Right
                       (initialPS >>= \ps -> lookupMaybe (psStatefulObjects ps) sid)
          concat <$> traverse (planLane freshTrace sid initObj) (soBase preObj))
      (maybe [] psStatefulObjects freshPrePS)

  -- Roles: register value+taint pre-symbols are STATE; binder snapshot + Fixed
  -- table entry symbols are FROZEN; everything else (packet, OOB-undefined, Fresh
  -- witnesses) is IVAR. UndefinedInit registers contribute no init symbol — their
  -- state var is simply unconstrained at t=0 (see 'seededInit').
  let stateNames = map lpName lanePlans
      binderFrozen = map (binderSnapName . binderName) binders
      frozenNames = binderFrozen ++ controlFrozen
      roleOf n
        | n `elem` stateNames = SmvStateVar
        | n `elem` frozenNames = SmvFrozenVar
        | otherwise = SmvInputVar

      -- Latched-label sources.
      mergedAtomBool off a = simpleMerge (fmap (atomLeaf off a) freshTrace)
      atomLeaf off a = \case
        Right (_, o : _) -> either (const (con False)) id (evalAtom binders off o a)
        _ -> con False
      mergedBad = simpleMerge (fmap badLeaf freshTrace)
      badLeaf = \case
        Right (_, o : _) -> soBad o
        _ -> con True
      domainBool = wellFormedJoint carriers freshPreJoint

      lowerAll = do
        nexts <- traverse (\lp -> (,) (lpName lp) <$> lpNext lp) lanePlans
        inits <- sequence [ (,) (lpName lp) <$> act | lp <- lanePlans, Just act <- [lpInit lp] ]
        labels <- traverse (\(a, nm, off) -> (,) nm <$> lowerBool (mergedAtomBool off a)) atomPlan
        badExpr <- lowerBool mergedBad
        domExpr <- lowerBool domainBool
        ctrlExprs <- traverse lowerBool controlInvars
        pure (nexts, inits, labels, badExpr, domExpr, ctrlExprs)

  ((nextAssigns, initAssigns, labelExprs, badExpr, domExpr, ctrlExprs), table, rawConstraints) <-
    first LowerFailed (runLower roleOf mempty lowerAll)

  let labelAssigns =
        ("bad", False, orE [var "bad", badExpr])
          : [(nm, False, e) | (nm, e) <- labelExprs]
      constraints =
        StepConstraint "domain.well_formed" StrategySideCondition domExpr
          : [ StepConstraint ("control.consistency." ++ show i) StrategySideCondition e
            | (i, e) <- zip [0 :: Int ..] ctrlExprs ]
          ++ [ StepConstraint ("domain.lowered." ++ show i) FiniteIndexBounds e
             | (i, e) <- zip [0 :: Int ..] rawConstraints ]
      inputSources :: Map.Map String StepInputSource
      inputSources = Map.empty                                 -- packet fields = plain IVARs (no range)
      frozenSources =
        Map.fromList
          [ (binderSnapName (binderName b), QuantifiedValueBinder (binderName b)) | b <- binders ]

  system <-
    first SystemInvalid $
      mkSymbolicStepSystem base' table inputSources frozenSources
        initAssigns nextAssigns labelAssigns constraints []

  pure
    ( system
    , DecodeContext
        { dcSchemas = schemas
        , dcObs = freshObs
        , dcPins = [pin]
        , dcLifetime = lifetime
        }
    , atomLabels
    )

--------------------------------------------------------------------------------
-- Per-lane harvest
--------------------------------------------------------------------------------

-- | One register lane's contribution: an SMV array state var, its @next@ (merged
-- post array), and its @init@ predicate. @init@ is 'Just' a device-start
-- 'CONSTARRAY' for a seeded register (@initial_value@ / @ZeroInit@); it is
-- 'Nothing' for an @UndefinedInit@ register, whose start contents are arbitrary
-- and so leave the state var unconstrained at t=0 (governed by @next@ thereafter)
-- — the faithful init-predicate shape, with no second symbol to de-collide.
data LanePlan = LanePlan
  { lpName :: String
  , lpNext :: LowerM SmvExpr
  , lpInit :: Maybe (LowerM SmvExpr)
  }

type FreshTrace = Union (Either Error (JointState 'S, [StepObs 'S]))

-- | Build the value plan (and definedness-taint sibling plan, if present) for one
-- fresh pre-state lane.
planLane :: FreshTrace -> StatefulSchemaId -> StatefulObject 'S -> StatefulLane 'S -> Either ExtractError [LanePlan]
planLane freshTrace sid initObj preLane = do
  let lid = statefulLaneId preLane
  initLane <- requireLane sid lid initObj
  case preLane of
    BoolLane _ mTaint (preVal :: SymArray (SymWordN w) SymBool) -> do
      initVal <- requireSel "bool value" lid (selBoolVal @w) initLane
      valName <- arraySymbolName preVal
      postVal <- mergedArr @SymBool @w freshTrace preVal (selBoolVal @w) sid lid
      let valPlan = LanePlan valName (lowerBoolArray @w postVal)
                      (seededInit initVal (lowerBoolArray @w initVal))
      taintPlans <- planTaint @w freshTrace sid lid mTaint initLane (selBoolTaint @w)
      pure (valPlan : taintPlans)
    BitsLane _ mTaint (preVal :: SymArray (SymWordN w) (SymWordN n)) -> do
      initVal <- requireSel "bits value" lid (selBitsVal @w @n) initLane
      valName <- arraySymbolName preVal
      postVal <- mergedArr @(SymWordN n) @w freshTrace preVal (selBitsVal @w @n) sid lid
      let valPlan = LanePlan valName (lowerWordArray @w @n postVal)
                      (seededInit initVal (lowerWordArray @w @n initVal))
      taintPlans <- planTaint @w freshTrace sid lid mTaint initLane (selBitsTaint @w)
      pure (valPlan : taintPlans)
    IntLane _ mTaint (preVal :: SymArray (SymWordN w) (SymIntN n)) -> do
      initVal <- requireSel "int value" lid (selIntVal @w @n) initLane
      valName <- arraySymbolName preVal
      postVal <- mergedArr @(SymIntN n) @w freshTrace preVal (selIntVal @w @n) sid lid
      let valPlan = LanePlan valName (lowerIntArray @w @n postVal)
                      (seededInit initVal (lowerIntArray @w @n initVal))
      taintPlans <- planTaint @w freshTrace sid lid mTaint initLane (selIntTaint @w)
      pure (valPlan : taintPlans)
    IntegerLane _ _ _ -> Left (UnboundedLane (show lid))

-- | The definedness-taint sibling plan (a @bool@ array), when the lane carries
-- one. The selector pulls the matching post lane's taint @Maybe@.
planTaint
  :: forall w. (KnownNat w, 1 <= w)
  => FreshTrace -> StatefulSchemaId -> LaneId
  -> Maybe (SymArray (SymWordN w) SymBool)
  -> StatefulLane 'S
  -> (StatefulLane 'S -> Maybe (SymArray (SymWordN w) SymBool))
  -> Either ExtractError [LanePlan]
planTaint freshTrace sid lid mTaintPre initLane selTaint =
  case mTaintPre of
    Nothing -> Right []
    Just preTaint -> do
      initTaint <- maybe (Left (LaneMismatch ("missing init taint for " ++ show lid))) Right (selTaint initLane)
      taintName <- arraySymbolName preTaint
      postTaint <- mergedArr @SymBool @w freshTrace preTaint selTaint sid lid
      Right [ LanePlan taintName (lowerBoolArray @w postTaint)
                (seededInit initTaint (lowerBoolArray @w initTaint)) ]

-- | Merge a lane's array across the result 'Union': project the post lane's
-- array on each successful leaf, stutter to the pre array on an error\/no-commit
-- leaf (a faulted epoch restores the pre-state, so 'soPersistent' already
-- stutters). Fails loud if a SUCCESSFUL leaf is missing this post lane — that is
-- an evaluator\/extraction invariant violation, not a legitimate stutter.
mergedArr
  :: forall ev w. SimpleMergeable (SymArray (SymWordN w) ev)
  => FreshTrace
  -> SymArray (SymWordN w) ev
  -> (StatefulLane 'S -> Maybe (SymArray (SymWordN w) ev))
  -> StatefulSchemaId -> LaneId
  -> Either ExtractError (SymArray (SymWordN w) ev)
mergedArr freshTrace preArr sel sid lid = do
  traverse_ checkLeaf (toGuardedList freshTrace)
  Right (simpleMerge (fmap proj freshTrace))
  where
    laneArr o = soPersistent o >>= \ps -> laneAt ps sid lid >>= sel
    checkLeaf (_, Right (_, o : _))
      | Nothing <- laneArr o =
          Left (LaneMismatch ("successful leaf lacks post lane " ++ show lid
                              ++ " in object " ++ show sid))
    checkLeaf _ = Right ()
    proj = \case
      Right (_, o : _) -> fromMaybe preArr (laneArr o)
      _ -> preArr

--------------------------------------------------------------------------------
-- Typed lane selectors (match constructor + existential widths via eqTypeRep)
--------------------------------------------------------------------------------

selBoolVal :: forall w. KnownNat w => StatefulLane 'S -> Maybe (SymArray (SymWordN w) SymBool)
selBoolVal = \case
  BoolLane _ _ (v :: SymArray (SymWordN w') SymBool) ->
    case R.eqTypeRep (R.typeRep @w) (R.typeRep @w') of Just R.HRefl -> Just v; _ -> Nothing
  _ -> Nothing

selBoolTaint :: forall w. KnownNat w => StatefulLane 'S -> Maybe (SymArray (SymWordN w) SymBool)
selBoolTaint = \case
  BoolLane _ mdef (_ :: SymArray (SymWordN w') SymBool) ->
    case R.eqTypeRep (R.typeRep @w) (R.typeRep @w') of Just R.HRefl -> mdef; _ -> Nothing
  _ -> Nothing

selBitsVal :: forall w n. (KnownNat w, KnownNat n) => StatefulLane 'S -> Maybe (SymArray (SymWordN w) (SymWordN n))
selBitsVal = \case
  BitsLane _ _ (v :: SymArray (SymWordN w') (SymWordN n')) ->
    case (R.eqTypeRep (R.typeRep @w) (R.typeRep @w'), R.eqTypeRep (R.typeRep @n) (R.typeRep @n')) of
      (Just R.HRefl, Just R.HRefl) -> Just v; _ -> Nothing
  _ -> Nothing

selBitsTaint :: forall w. KnownNat w => StatefulLane 'S -> Maybe (SymArray (SymWordN w) SymBool)
selBitsTaint = \case
  BitsLane _ mdef (_ :: SymArray (SymWordN w') (SymWordN n')) ->
    case R.eqTypeRep (R.typeRep @w) (R.typeRep @w') of Just R.HRefl -> mdef; _ -> Nothing
  _ -> Nothing

selIntVal :: forall w n. (KnownNat w, KnownNat n) => StatefulLane 'S -> Maybe (SymArray (SymWordN w) (SymIntN n))
selIntVal = \case
  IntLane _ _ (v :: SymArray (SymWordN w') (SymIntN n')) ->
    case (R.eqTypeRep (R.typeRep @w) (R.typeRep @w'), R.eqTypeRep (R.typeRep @n) (R.typeRep @n')) of
      (Just R.HRefl, Just R.HRefl) -> Just v; _ -> Nothing
  _ -> Nothing

selIntTaint :: forall w. KnownNat w => StatefulLane 'S -> Maybe (SymArray (SymWordN w) SymBool)
selIntTaint = \case
  IntLane _ mdef (_ :: SymArray (SymWordN w') (SymIntN n')) ->
    case R.eqTypeRep (R.typeRep @w) (R.typeRep @w') of Just R.HRefl -> mdef; _ -> Nothing
  _ -> Nothing

--------------------------------------------------------------------------------
-- Helpers
--------------------------------------------------------------------------------

-- | The Grisette symbol name behind a fresh pre-state lane array (a bare
-- symbol). Fails loud if not a plain symbol (only on a non-fresh pre-state).
arraySymbolName :: SymArray k v -> Either ExtractError String
arraySymbolName (SymArray t) = case t of
  SymTerm ts -> Right (showUntyped ts)
  _ -> Left (NonSymbolBase (show t))

-- | A lane's @init@ predicate: 'Just' the device-start lowering for a seeded
-- register (its init array is a 'CONSTARRAY' from @initial_value@ / @ZeroInit@),
-- or 'Nothing' for an @UndefinedInit@ register, whose init array is the bare seed
-- symbol — modelled as an unconstrained state var at t=0 rather than a second
-- symbol that would have to be de-collided from the step pre-state.
seededInit :: SymArray k v -> LowerM SmvExpr -> Maybe (LowerM SmvExpr)
seededInit (SymArray (SymTerm _)) _   = Nothing
seededInit _                      act = Just act

requireLane :: StatefulSchemaId -> LaneId -> StatefulObject 'S -> Either ExtractError (StatefulLane 'S)
requireLane sid lid obj =
  case [ l | l <- soBase obj, statefulLaneId l == lid ] of
    l : _ -> Right l
    [] -> Left (LaneMismatch ("missing lane " ++ show lid ++ " in " ++ show sid))

requireSel :: String -> LaneId -> (StatefulLane 'S -> Maybe a) -> StatefulLane 'S -> Either ExtractError a
requireSel what lid sel lane =
  maybe (Left (LaneMismatch (what ++ " lane shape mismatch at " ++ show lid))) Right (sel lane)

laneAt :: PersistentState 'S -> StatefulSchemaId -> LaneId -> Maybe (StatefulLane 'S)
laneAt ps sid lid = do
  obj <- lookupMaybe (psStatefulObjects ps) sid
  case [ l | l <- soBase obj, statefulLaneId l == lid ] of
    l : _ -> Just l
    [] -> Nothing

-- | The first successful leaf of a trace 'Union' (the pre-state seed is identical
-- across leaves; any leaf's @(j0, obs)@ serves).
firstRight :: String -> FreshTrace -> Either ExtractError (JointState 'S, [StepObs 'S])
firstRight what u =
  case [ x | (_, Right x) <- toGuardedList u ] of
    x : _ -> Right x
    [] -> Left (TraceEmpty what)

--------------------------------------------------------------------------------
-- Fixed control plane: per-table frozen packed-entry function-of-key array
--------------------------------------------------------------------------------

-- | Encode 'Fixed' control-plane consistency. Group witnesses by table; for each
-- DIRECT table (profile/selector tables stay the unconstrained over-approx, as
-- in the engine), introduce ONE frozen array @t.entry : array word[K] of
-- word[E]@ (@K@ = Σ key-column widths, @E@ = 1 + whichBits + Σ all-action param
-- widths) and, per witness, an INVAR @pack(awHit, awWhich, awData) = t.entry[
-- concat(awKey)]@ plus the @awWhich ∈ installable@ range INVAR. Sharing the
-- array (by name) across sites and steps makes equal-key ⇒ equal-entry hold at
-- every step structurally — exactly the Fixed lifetime.
buildFixed :: [(String, TableShape)] -> [ApplyWitness 'S] -> Either ExtractError ([SymBool], [String])
buildFixed schemas ws =
  let byTable = Map.toList (Map.fromListWith (flip (++)) [(awTable w, [w]) | w <- ws])
  in do
    perTable <- traverse tableInvars byTable
    pure (concatMap fst perTable, concatMap snd perTable)
  where
    tableInvars (tname, tws) = case lookup tname schemas of
      Nothing -> Left (ConsistencyFailed ("Fixed witness names unknown table: " ++ tname))
      Just shape
        | isNothing (tsImpl shape) -> do  -- direct table only
            invars <- concat <$> traverse (witnessInvars tname shape) tws
            pure (invars, [fixedArrName tname])
        | otherwise -> Right ([], [])     -- profile/selector: unconstrained over-approx

-- | The entry-equality + range INVARs contributed by one witness.
witnessInvars :: String -> TableShape -> ApplyWitness 'S -> Either ExtractError [SymBool]
witnessInvars tname shape w = do
  let actions = tsActions shape
      whichBits = bitsFor (length actions)
      installable = [ c | (c, True) <- zip [0 :: Integer ..] (tsInstallable shape) ]
  if length (tsKeys shape) /= length (awKey w)
    then Left (UnlowerableKey tname
                ("witness key arity " ++ show (length (awKey w))
                 ++ " /= schema key arity " ++ show (length (tsKeys shape))))
    else pure ()
  let keyVals = [ v | ((km, _ty), v) <- zip (tsKeys shape) (awKey w), km /= SelectorKey ]
  keyBits <- traverse (valueBits tname) keyVals
  dataBits <- concat <$> traverse (actionDataBits tname w) actions
  let keySome = concatAll keyBits
      entrySome = concatAll ([boolToSymWordN1 (awHit w), integerToBV whichBits (awWhich w)] ++ dataBits)
      rangeInv = symOr [ awWhich w .== fromInteger c | c <- installable ]
  entryInv <- mkEntryInvar (fixedArrName tname) keySome entrySome
  Right [entryInv, rangeInv]

-- | The packed-entry equality INVAR, recovering the (existential) key\/entry
-- widths from the concatenated bitvectors to name one frozen array per table.
mkEntryInvar :: String -> SomeSymWordN -> SomeSymWordN -> Either ExtractError SymBool
mkEntryInvar name keySome entrySome =
  case (keySome, entrySome) of
    (SomeSymWordN (keyW :: SymWordN k), SomeSymWordN (entW :: SymWordN e)) ->
      Right (entW .== Arr.select (fromString name :: SymArray (SymWordN k) (SymWordN e)) keyW)
    _ -> Left (UnlowerableKey name "key/entry bitvector has undetermined width")

-- | All-action control-plane data bits for one action (matching 'mkConsistency'
-- 'entryEq', which compares every action's data).
actionDataBits :: String -> ApplyWitness 'S -> TableAction -> Either ExtractError [SomeSymWordN]
actionDataBits tname w ta = case lookup (taIdentity ta) (awData w) of
  Nothing -> Left (UnlowerableKey tname ("no control-plane data for action " ++ show (taIdentity ta)))
  Just vs
    | length vs /= length (taParamTypes ta) ->
        Left (UnlowerableKey tname ("action " ++ show (taIdentity ta) ++ " data arity mismatch"))
    | otherwise -> traverse (valueBits tname) vs

-- | A control-plane scalar 'Value' as packable bits. Unbounded\/compound values
-- are out of scope (loud).
valueBits :: String -> Value 'S -> Either ExtractError SomeSymWordN
valueBits tname = \case
  VBits _ sbv -> Right sbv
  VBool _ b   -> Right (boolToSymWordN1 b)
  VInt _ wdt i -> Right (integerToBV (fromInteger wdt) i)
  VInteger _ _ -> Left (UnlowerableKey tname "unbounded integer key/data value")
  _           -> Left (UnlowerableKey tname "non-scalar (compound) key/data value")

-- | Concatenate packable columns MSB-first; an empty key is a single constant
-- cell (one entry).
concatAll :: [SomeSymWordN] -> SomeSymWordN
concatAll [] = bv 1 (0 :: Integer)
concatAll (x : xs) = foldl (concatBits @'S) x xs

fixedArrName :: String -> String
fixedArrName tname = "__p4check_fixed_" ++ tname

-- | Bits needed to index @n@ actions (indices @[0, n)@), at least 1.
bitsFor :: Int -> Int
bitsFor n = max 1 (go (max 0 (n - 1)) 0)
  where
    go 0 acc = acc
    go k acc = go (k `div` 2) (acc + 1 :: Int)
