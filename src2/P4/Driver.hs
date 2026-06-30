{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeAbstractions #-}

-- | The program driver: assemble the static context from an elaborated program,
-- seed persistent (stateful) state, and run the architecture's device pipeline.
--
-- This is the @x@-polymorphic spine (parameterized by the TTG architecture
-- extension via 'ArchDriver'); the value→type dispatch that picks a concrete
-- @x@ from a parsed program's 'P4.Architecture' lands with the first concrete
-- 'ArchDriver' instance. See @.plans/p4c/v1model-driver.md@ §8.
module Driver
  ( buildStaticContext
  , instantiate
  , populatePersistent
  , seedFresh
  , drivePipeline
  , runProgram
  , stepP4
  , stepReset
  , stepPacket
  , PreparedP4(..)
  , prepareP4
  , prepareP4At
  , seedAndAssume
  , RunP4Error(..)
  , Elaborated(..)
  , elaborateP4
  , elaborateP4With
  , elaborateP4At
  , resolveRung
  , requireRung
  , Rung(..)
  , RungChoice(..)
  , compileBinder
  , runP4
  , stepP4Traced
  , replayTracedPrepared
  ) where

import Data.Proxy (Proxy(..))
import Data.Data (Data)
import Data.Functor.Identity (runIdentity)
import Data.Void (Void)
import qualified Data.Map.Strict as Map
import qualified Data.Text as T
import qualified Grisette.Unified as U
import Grisette (Identifier(baseIdent), SExpr(Atom, List, NumberAtom), withMetadata, localIdentifier, mrgReturn, ssym, ssymBV, identifier, con, toSym)

import qualified Surface.Ast as P4
import qualified Core as D
import Arch.Model (ArchDriver(..), StageNode(..))
import Arch.V1Model (V1Ext)
import Arch.PSA (PsaExt)
import Arch.PNA (PnaBmv2Ext, PnaTcExt)
import Arch.Tofino (TnaExt)
import Arch.Bpf (EbpfExt, UbpfExt, XdpExt)
import Eval (bindProgram, bindAbstractMethods, evalBlock, EvalArchExt, mkEvalOps)
import Eval.Bind (BoundScope(..))
import ControlPlane (CPExt)
import ControlPlane.Run (seedProgramEntries)   -- + the EvalArchExt CPExt instance (epoch control-plane runner)
import Elaborate (TypeError, ElabWarning, runElabBase)
import Elaborate.Base (ArchElab)
import Elaborate.Program (elabProgram)
import Elaborate.Decl (GlobalEnv(..))
import Elaborate.InstanceGraph (evalInstanceGraph)
import Elaborate.Monomorphize (MonoProgram(..), monomorphize)
import Driver.DebugExpr (NodeExprEval, nodeExprAction)
import Runtime.Env
  ( EvalI, EvalCStep
  , StaticContext(..), EvalContext(..), ObjectGraph(..), PersistentState(..)
  , RuntimeState(..), RunConfig(..), CPInputModel(..), cpiTables
  , Lookup(..), AssocMap
  , emptyConfig, interpError, addVar )
import Foundation.Type (Error, VType(..), ExprTy(..), ValType, InterpError(AssumptionViolated))
import Runtime.Value (Value(..))
import Runtime.Cell (valueToCell)
import Eval.Input (PacketInput(..), RunInput(..), SeedMode(..), seedPersistentState)
import Runtime.Monad
  ( askEvalContext, localEvalContext, get, put
  , runIWithContext, runIWithContextAndTrace, Warnings, Logs, mrgModify', throwRealError
  , Step, StepLabel(..), stepLabel, traceNodeLabeled, selectTraceRoot, emptyTraceRoot, TraceForest )
import Runtime.Ops (toIdent)
import Runtime.Value (OutCopy, liftConcrete)
import Runtime.Stateful (constantStatefulObject, undefinedStatefulObject, freshStatefulObject, RegisterInitPolicy(..))
import Runtime.Target (targetFor, archOfTarget, architectureOf, TargetModel, tmChoice, tmImpl, idRegisterInit, Rung(..), RungChoice(..), rungOf)
import Runtime.Stateful.Lane (StatefulObject)
import Runtime.Stateful.Instance (ExternInstance(..), CellShape(..))
import Foundation.Stateful
  ( Carrier(..), Indexing(..), counterReprType, keyWidthForSize, lanesOfType, meterCellType )
import Runtime.Fresh (defaultValueFromType)
import Eval.ParserFuel (deparserEmitBound)

-- | Assemble the read-only static context from the elaborated program, its
-- global environment, and the monomorphized program (the §18.2 instance graph
-- resolved to per-instance FQN-named copies). Callables/tables come from the
-- Core binding pass ('bindProgram') over the FLAT FQN-named monomorphized decls;
-- the per-instance stateful externs come from the monomorphizer
-- ('mpExternInstances'); the resolved pipeline tree is 'mpStages'. The remaining
-- slots are empty — the spine does not yet populate types/object-graph/extern-
-- dispatch (filled as the run path needs).
buildStaticContext
  :: forall x mode. (EvalArchExt x, EvalCStep mode)
  => TargetModel -> GlobalEnv -> D.Program x -> MonoProgram x -> StaticContext mode
buildStaticContext tm ge (D.Program arch tgt _) mono =
  StaticContext
    { scProgram              = Nothing
    , scArchitecture         = Just (architectureOf (tmChoice tm))
    , scBindings             = [[]]
    , scCompileTimeValues    = [ [ (n, liftConcrete v)
                                 | (n, (_, Just v)) <- Map.toList (geConsts ge) ] ]
    , scTypes                = Map.toList (geTypeDecls ge)
    , scPackageTypes         = []
    , scExternTypes          = Map.toList (geExternTypes ge)
    , scExternFns            = Map.toList (geExternFns ge)
    , scErrors               = []
    , scObjectGraph          = ObjectGraph [mpObjects mono]
    , scExternInstances      = mpExternInstances mono
    , scDirectCounterOwners  = [ (D.refName cnt, (D.tblName t, D.tblSize t))
                               | D.DTable t <- mpDecls mono
                               , Just cnt <- [D.tblDirectCounter t] ]
    , scTarget               = tm
    , scExternDispatch       = Nothing
    , scAfterExtract         = Nothing
    , scCallables            = bsCallables bound
    , scObjectInits          = bindAbstractMethods bound (mpAbstractMethods mono)
    , scTables               = bsTables bound
    , scValueSets            = [ (n, (cols, sz)) | D.DValueSet _ n _ cols sz <- mpDecls mono ]
    , scStages               = mpStages mono
    }
  where
    bound = bindProgram (D.Program arch tgt (mpDecls mono))

-- | Seed the persistent state: one 'StatefulObject' per seedable extern
-- instance, from the per-instance (monomorphized) 'scExternInstances'. Registers
-- honour their user-supplied @initial_value@ (2-arg ctor) or else the arch's
-- 'RegisterInitPolicy'; counters start at zero with a direct counter's cell
-- array dimensioned to its owner table's entry count (§3); meters are not yet
-- modeled (plan §8) and get no object. Runs before the pipeline so a
-- read-before-write sees the defined initial contents.
instantiate
  :: forall mode. EvalCStep mode
  => EvalI mode ()
instantiate = do
  tm <- scTarget . ecStatic <$> askEvalContext @mode
  populatePersistent (seedInitial tm)

-- | The persistent-state population spine, shared by every seed mode: dimension
-- each seedable extern instance's storage carrier (§3) and append one object
-- built by @build@, writing straight into the run config (as 'instantiate' did).
-- Meters are not modeled (plan §8) and are skipped. The @build@ object-builder
-- is the per-'Eval.Input.SeedMode' instance: 'seedInitial' for the defined
-- device-start seed, 'seedFresh' for the arbitrary k-induction Step seed.
populatePersistent
  :: forall mode. EvalCStep mode
  => (ExternInstance -> Carrier -> EvalI mode (StatefulObject mode))
  -> EvalI mode ()
populatePersistent build = do
  ctx <- askEvalContext @mode
  let static    = ecStatic ctx
      model     = cpiTables (ecControlPlane ctx)
      owners    = scDirectCounterOwners static
      instances = [ ei | (_, ei) <- scExternInstances static ]
  cfg0 <- get
  put cfg0 { rtPersistentState = Just (PersistentState []) }
  mapM_ (seedOne model owners) instances
  where
    -- Dimension the storage carrier, then (when modeled) build and append one
    -- object with the incremental 'get'/'put' the original used: only a bare
    -- 'StatefulObject' is bound and the whole state 'put' unmerged; threading an
    -- object /list/ through 'pure' would force the full symbolic-array
    -- 'Mergeable' bundle.
    seedOne model owners ei = do
      mStorage <- dimensioned model owners ei
      case mStorage of
        Nothing      -> pure ()                 -- not modeled (meters)
        Just storage -> do
          obj <- build ei storage
          cfg <- get
          let ps = maybe [] psStatefulObjects (rtPersistentState cfg)
          put cfg { rtPersistentState = Just (PersistentState ((cId storage, obj) : ps)) }

    -- The single carrier-dimensioning site: a register stores in its declared
    -- carrier; a counter's storage lanes/element type come from the resolved
    -- 'CounterRepr', and a direct counter's cell array is dimensioned to its
    -- owner table's entry count (§3); meters have no object ('Nothing').
    dimensioned :: CPInputModel mode
                -> AssocMap String (String, Maybe Integer)
                -> ExternInstance -> EvalI mode (Maybe Carrier)
    dimensioned model owners ei = case eiShape ei of
      MeterCell ixg _ -> case ixg of
        Indexed n -> do
          lanes <- either (interpError . ("instantiate: " ++)) pure (lanesOfType meterCellType)
          pure (Just ((eiCarrier ei) { cKeyWidth = keyWidthForSize n, cElemType = Just meterCellType, cLanes = lanes }))
        Direct    -> pure Nothing            -- direct meter cells ride the entry (Slice 3)
      RegisterCell _ _ -> pure (Just (eiCarrier ei))
      CounterCell ixg repr -> do
        let t = counterReprType repr
        lanes <- either (interpError . ("instantiate: " ++)) pure (lanesOfType t)
        width <- case ixg of
          Indexed n -> pure (keyWidthForSize n)
          Direct    -> directWidth ei model owners
        pure (Just ((eiCarrier ei) { cKeyWidth = width, cElemType = Just t, cLanes = lanes }))

    -- Dimension a direct counter's cell array from its owner table (§3): cells
    -- = number of entries in the owner table. Requires the owner be in
    -- 'CPByEntries' mode (the over-approximating 'CPByActions' has no
    -- entries to associate cells with) and have a declared size.
    directWidth :: ExternInstance -> CPInputModel mode
                -> AssocMap String (String, Maybe Integer) -> EvalI mode Integer
    directWidth ei model owners =
      let cname = eiName ei in
      case lookupMaybe owners cname of
        Nothing -> interpError ("instantiate: direct counter '" ++ cname
                                 ++ "' has no owner table")
        Just (tbl, mSize) ->
          case model of
            CPByActions _ -> interpError ("instantiate: direct counter '" ++ cname
                                 ++ "' requires CPByEntries mode for its owner table '"
                                 ++ tbl ++ "'")
            CPByEntries -> case mSize of
              Just n  -> pure (keyWidthForSize n)
              Nothing -> interpError ("instantiate: direct counter '" ++ cname
                                 ++ "' owner table '" ++ tbl ++ "' has no declared size")

-- | The 'SeedInitial' object-builder, given an instance's already-dimensioned
-- storage carrier: a register seeds at its user-supplied @initial_value@ (2-arg
-- ctor; P4-16 §sec-parameterization makes it compile-time known) or else the
-- arch's 'RegisterInitPolicy' (which MUST be present for a real register); a
-- counter starts at zero (counter-model.md). Meters never reach here
-- ('populatePersistent' skips them).
seedInitial
  :: forall mode. EvalCStep mode
  => TargetModel -> ExternInstance -> Carrier -> EvalI mode (StatefulObject mode)
seedInitial tm ei storage = case eiShape ei of
  RegisterCell _ mInit -> case mInit of
    Just v  -> seedConstant (liftConcrete @mode v)
    Nothing -> case idRegisterInit (tmImpl tm) of
      Just ZeroInit      -> elemTypeOf storage >>= defaultValueFromType @mode "" >>= seedConstant
      Just UndefinedInit -> pure (undefinedStatefulObject storage)
      Nothing            -> interpError
        "instantiate: architecture declares no register-init policy, \
        \but a register needs seeding"
  CounterCell _ _ -> elemTypeOf storage >>= defaultValueFromType @mode "" >>= seedConstant
  MeterCell _ _   -> elemTypeOf storage >>= defaultValueFromType @mode "" >>= seedConstant
  where
    seedConstant :: Value mode -> EvalI mode (StatefulObject mode)
    seedConstant v = either (interpError . ("instantiate: " ++)) pure
                            (constantStatefulObject storage v)
    elemTypeOf :: Carrier -> EvalI mode ValType
    elemTypeOf c = maybe (interpError "instantiate: stateful carrier has no element type to seed")
                         pure (cElemType c)

-- | The 'SeedFresh' object-builder: an arbitrary, fully-symbolic object on the
-- already-dimensioned storage carrier — the k-induction Step pre-state. Symbolic
-- (@'S@) only, since 'freshStatefulObject' mints uninterpreted symbolic arrays.
seedFresh :: ExternInstance -> Carrier -> EvalI 'U.S (StatefulObject 'U.S)
seedFresh _ storage = pure (freshStatefulObject storage)

-- | Drive the device pipeline for an already-instantiated, in-context run: seed
-- the arch input metadata then run the packet-management schedule to the
-- guarded-copy output set (§8.2). Shared by 'runProgram' (which instantiates
-- first) and 'stepP4' (which resets per packet first); 'drivePipeline' itself
-- neither instantiates nor resets.
drivePipeline
  :: forall x mode. (ArchDriver x, EvalCStep mode)
  => D.Program x -> EvalI mode [OutCopy mode]
drivePipeline prog = traceNodeLabeled (Just StepProgram) Nothing $ do
      stages <- scStages . ecStatic <$> askEvalContext @mode
      -- Generic bus seeding (arch-independent): every leaf stage's struct-typed
      -- apply parameter names a type-keyed "bus" variable that 'runStage'
      -- reads/writes. Bind each once in its fully-undefined initial state
      -- (headers invalid, scalars undefined); architecture-specific input
      -- seeding (e.g. v1model's @standard_metadata@) is the arch's
      -- 'adDrivePipeline' responsibility.
      mapM_ bindBus
        (dedupByName [ (tn, vt) | StageBlock _ _ ps <- leaves stages
                                , D.CParam _ (TVal vt) _ _ <- ps, tn <- busNameOf vt ])
      emitBounds <- either interpError pure (stageEmitBounds prog)
      adDrivePipeline (Proxy :: Proxy x) stages emitBounds
  where
    -- A type-keyed metadata bus is a struct OR header apply-parameter (TNA's
    -- intrinsic-metadata @ig_intr_md@/@eg_intr_md@ are headers, not structs).
    busNameOf (TStruct tn _) = [tn]
    busNameOf (THeader tn _) = [tn]
    busNameOf _              = []
    -- Flatten the resolved tree to its leaf control/parser blocks (descending
    -- through any 'StagePackage' nesting, e.g. PSA's pipeline packages).
    leaves []                       = []
    leaves (b@StageBlock{}    : r)  = b : leaves r
    leaves (StagePackage _ cs : r)  = leaves cs ++ leaves r
    leaves (StageExtern{}     : r)  = leaves r

    dedupByName = go []
      where go _    []            = []
            go seen ((n, t) : r)
              | n `elem` seen = go seen r
              | otherwise     = (n, t) : go (n : seen) r

    bindBus (tn, ty) = do
      v    <- defaultValueFromType @mode tn ty
      cell <- either interpError mrgReturn (valueToCell v)
      mrgModify' @mode (addVar tn cell)

-- | Run the device pipeline for an elaborated program (single packet): seed
-- persistent state ('instantiate'), then drive the pipeline. Context-free
-- (DD5b) — the 'EvalContext' is supplied by the caller (via 'runIWithContext')
-- and the input packet is seeded into the initial 'RuntimeState'.
runProgram
  :: forall x mode. (ArchDriver x, EvalCStep mode)
  => D.Program x -> EvalI mode [OutCopy mode]
runProgram prog = do
  instantiate
  drivePipeline prog

-- | Run ONE packet, in the monad, so a caller can sequence packets into a
-- temporal trace. Self-contained: resets the per-packet (ephemeral) state while
-- preserving switch-lifetime state ('rtPersistentState' + 'rtStepIndex'), seeds
-- the new packet, bumps the symbol namespaces by the step index per the
-- Fresh/Fixed control-plane model, then drives the pipeline (NO 'instantiate').
-- The StateT threads 'rtPersistentState' to the next 'stepP4'; collapsing to the
-- base monad is left to the caller. (B1/B2/B3.)
-- | Begin one epoch: carry the switch-lifetime state ('rtPersistentState' +
-- 'rtControlPlane' + 'rtStepIndex'), reset the per-packet (ephemeral) state, bump
-- the step index, and install the new packet. The control-plane phase (a
-- controller program under 'CPByEntries', or the abstract action-choice mint
-- under 'CPByActions') runs AFTER this and BEFORE 'stepPacket' — so it sees the
-- carried 'rtControlPlane' and the bumped index, but is not wrapped in the
-- per-step identifier namespace (control-plane symbol naming is owned by
-- 'controlPlaneSymNamespace', which encodes the 'Fixed'\/'Fresh' step model
-- itself; wrapping it per step would make even 'Fixed' tables vary per step).
stepReset :: forall mode. EvalCStep mode => PacketInput mode -> EvalI mode ()
stepReset pin = do
  cur <- get
  let i = rtStepIndex cur
  put (emptyConfig @mode)
        { rtPersistentState = rtPersistentState cur
        , rtControlPlane    = rtControlPlane cur
        , rtStepIndex       = i + 1
        , rtPacket          = piPacket pin
        }

-- | Run the packet (data-plane) phase of one epoch: wrap the per-step identifier
-- and symbol namespace by the (carried) step index, inject the read-only
-- per-packet inputs (port + metadata), and drive the pipeline. Assumes
-- 'stepReset' (and the epoch's control-plane phase) already ran.
stepPacket
  :: forall x mode. (ArchDriver x, EvalCStep mode)
  => D.Program x -> PacketInput mode -> EvalI mode [OutCopy mode]
stepPacket prog pin = do
  i <- rtStepIndex <$> get
  let step = ".step" ++ show i
  localIdentifier (\r -> withMetadata (baseIdent r) (List [Atom (T.pack "step"), NumberAtom (toInteger i)])) $
    localEvalContext @mode
      (\c -> c { ecSymbolNamespace  = ecSymbolNamespace c ++ step
                 -- T2: the per-packet read-only inputs the arch seeding consumes.
                 -- 'piPacket' is mutable working state (set by 'stepReset'); port +
                 -- metadata are immutable inputs, so they ride the read-only
                 -- 'EvalContext'.
               , ecInputPort        = Just (piPort pin)
               , ecInputMeta        = piMetadata pin
               , ecTime             = maybe (toSym (toInteger i)) id (piTime pin)
               })
      (drivePipeline prog)

-- | Run ONE packet, in the monad, so a caller can sequence packets into a
-- temporal trace. The composition of the three epoch phases with the default
-- control-plane phase (the per-packet 'piControl' controller program): used by
-- the single-packet 'runP4' and the STF replay. The verification trace builder
-- sequences 'stepReset' \/ its own control-plane phase \/ 'stepPacket' itself, to
-- realize the actions-model mint cadence. (B1\/B2\/B3.)
stepP4
  :: forall x mode. (ArchDriver x, EvalCStep mode)
  => D.Program x -> PacketInput mode -> EvalI mode [OutCopy mode]
stepP4 prog pin = stepReset pin *> evalBlock @CPExt (piControl pin) *> stepPacket prog pin

-- | Why a run could not be dispatched/elaborated, before any evaluation.
data RunP4Error
  = UnsupportedArch (Maybe P4.Architecture)  -- ^ no 'ArchDriver' for this arch (or none declared)
  | TargetWithoutArchitecture P4.Target      -- ^ a @$target@ marker requires its architecture include
  | TargetArchMismatch P4.Architecture P4.Target  -- ^ @$target@ device does not belong to the @$arch@
  | UnsupportedTarget P4.Target              -- ^ the @$arch@ is modeled but this specific device is not yet supported
  | RungBelowFloor Rung Rung                 -- ^ the caller picked a rung below the consumer's floor (picked, floor)
  | ElabError TypeError                      -- ^ elaboration failure
  | InstanceGraphError String                -- ^ §18.2 instance-graph evaluation failure (e.g. no 'main')
  deriving (Show)

-- | A dispatched, elaborated program ready to run, with the architecture
-- extension @x@ captured behind closures (DEC-A). 'p4Instantiate' seeds the
-- registers once; 'p4Step' runs one packet (sequence it for a temporal trace),
-- both under 'p4Context'.
data PreparedP4 mode = PreparedP4
  { p4Context     :: EvalContext mode
  , p4Instantiate :: EvalI mode ()
  , p4Step        :: PacketInput mode -> EvalI mode [OutCopy mode]
  , p4StepPacket  :: PacketInput mode -> EvalI mode [OutCopy mode]
    -- ^ the packet phase alone ('stepPacket'), for callers that sequence their
    -- own control-plane phase ('stepReset' \/ phase \/ 'p4StepPacket') — the
    -- verification trace builder's actions-model mint cadence.
  , p4EvalExpr    :: RuntimeState mode -> P4.Location -> P4.Expression
                  -> Either String (EvalI mode (Value mode))
    -- ^ (S3.1) elaborate + evaluate a surface expression at a trace node's
    -- 'RuntimeState'. Captures the architecture extension @x@ behind the closure
    -- (DEC-A); 'Left' on an ill-typed expression. The returned 'EvalI' action is
    -- run by the caller seeded with the same node state (so name reads hit its
    -- store) — the 'C collapse lives in the concrete debug bridge.
  }

-- | An elaborated program with its architecture extension @x@ captured
-- existentially: the surface 'P4.Architecture' is what chose @x@, so once
-- elaboration is done the choice is erased behind the 'ArchDriver' dictionary.
-- This is the single result of the architecture dispatch, reused by 'prepareP4'
-- (the run path) and by elaborate-only callers (the corpus test harness), so the
-- value→type dispatch lives in exactly one place.
data Elaborated = forall x. (ArchDriver x, ArchElab x, Data x) => Elaborated GlobalEnv (D.Program x) TargetModel [ElabWarning]

-- | The value→type architecture dispatch + elaborate (DD1/DD2): pick the arch
-- extension @x@ from the surface program's 'P4.Architecture', inject the arch
-- prelude (DD2 — the program never declares 'standard_metadata_t'), and
-- elaborate. Only 'V1Model' has the instances wired today; every other
-- architecture fails loud with 'UnsupportedArch'. The single dispatch point;
-- 'prepareP4' consumes its result.
elaborateP4 :: P4.Program -> Either RunP4Error Elaborated
elaborateP4 = elaborateP4With []

-- | 'elaborateP4' with verification @forall@ binders (keyed by snapshot name)
-- threaded into the elaborator so a binder 'Core.ESnap' type-checks
-- (@geSnapSeeds@ -> @ctxSnap@). 'elaborateP4' is the empty-binder alias.
elaborateP4With :: [(P4.Name, P4.TypeRef)] -> P4.Program -> Either RunP4Error Elaborated
elaborateP4With = elaborateP4At AtArchitecture

-- | 'elaborateP4With' at a caller-chosen realization rung. The program's parsed
-- @$arch@ fixes the architecture (hence the extension @x@); the 'RungChoice'
-- supplies the realization level, combined into a 'P4.TargetChoice' by
-- 'resolveRung'. The @$target@ marker is no longer consulted for selection
-- (parsed-but-unread; its removal is a follow-up slice).
elaborateP4At :: RungChoice -> [(P4.Name, P4.TypeRef)] -> P4.Program -> Either RunP4Error Elaborated
elaborateP4At rc binders prog0 =
  let P4.Program arch _tgt _ = prog0
      wrap :: (ArchDriver x, ArchElab x, Data x) => TargetModel -> (Either TypeError (GlobalEnv, D.Program x), [ElabWarning]) -> Either RunP4Error Elaborated
      wrap _  (Left e, _)             = Left (ElabError e)
      wrap tm (Right (ge, cprog), ws) = Right (Elaborated ge cprog tm ws)
  in case resolveRung rc arch of
       Left err     -> Left err
       Right choice ->
         let tm = targetFor choice
         in case architectureOf choice of
              P4.Core    -> wrap tm (runElabBase (elabProgram @Void tm binders prog0))
              P4.V1Model -> wrap tm (runElabBase (elabProgram @V1Ext  tm binders prog0))
              P4.PSA     -> wrap tm (runElabBase (elabProgram @PsaExt  tm binders prog0))
              P4.PNA     -> case choice of
                P4.Concrete P4.PnaBmv2 -> wrap tm (runElabBase (elabProgram @PnaBmv2Ext tm binders prog0))
                P4.Concrete P4.PnaTc   -> wrap tm (runElabBase (elabProgram @PnaTcExt   tm binders prog0))
                P4.Concrete dev        -> Left (UnsupportedTarget dev)  -- pna_dpdk: a separate dialect (deferred B3c)
                P4.SpecOf  _           -> wrap tm (runElabBase (elabProgram @PnaBmv2Ext tm binders prog0))  -- abstract PNA → the canonical bmv2 dialect
              P4.EBPF    -> wrap tm (runElabBase (elabProgram @EbpfExt tm binders prog0))
              P4.UBPF    -> wrap tm (runElabBase (elabProgram @UbpfExt tm binders prog0))
              P4.XDP     -> wrap tm (runElabBase (elabProgram @XdpExt  tm binders prog0))
              -- TNA (tofino1) and T2NA (tofino2) both elaborate on the TNA cell in
              -- B4a; the T2NA-only delta (ghost thread, multi-output register
              -- actions) lands in slice B4c.
              P4.TNA     -> wrap tm (runElabBase (elabProgram @TnaExt  tm binders prog0))
              P4.T2NA    -> wrap tm (runElabBase (elabProgram @TnaExt  tm binders prog0))
              other      -> Left (UnsupportedArch (Just other))

-- | Combine a caller's 'RungChoice' (execution intent) with the program's parsed
-- architecture (a language fact) into a 'P4.TargetChoice'. This is the ONE place
-- arch↔device compatibility is checked — necessarily at runtime, since the arch
-- is parsed. 'AtLanguage' maps to @SpecOf Core@ (the lattice root); against an
-- arch program that is the deferred "abstract the externs" mode and the
-- dispatcher rejects it loud until that mode is realized.
resolveRung :: RungChoice -> Maybe P4.Architecture -> Either RunP4Error P4.TargetChoice
resolveRung AtLanguage     _        = Right (P4.SpecOf P4.Core)
resolveRung AtArchitecture (Just a) = Right (P4.SpecOf a)
resolveRung AtArchitecture Nothing  = Right (P4.SpecOf P4.Core)
resolveRung (AtDevice dev) (Just a)
  | a == archOfTarget dev           = Right (P4.Concrete dev)
  | otherwise                       = Left (TargetArchMismatch a dev)
resolveRung (AtDevice dev) Nothing  = Left (TargetWithoutArchitecture dev)

-- | Enforce a consumer's rung floor: the caller may pick any rung at or above the
-- floor (the lattice is totally ordered), else a loud 'RungBelowFloor'. STF replay
-- floors at 'Device', concrete run\/debug at 'Architecture', verification at
-- 'Language' (i.e. accepts anything).
requireRung :: Rung -> RungChoice -> Either RunP4Error RungChoice
requireRung minRung rc
  | rungOf rc >= minRung = Right rc
  | otherwise            = Left (RungBelowFloor (rungOf rc) minRung)

-- | Dispatch + elaborate ('elaborateP4'), then build the 'EvalContext' (seeding
-- the two symbol-namespace roots from 'RunConfig') and bundle the
-- instantiate/step closures (DEC-A). The architecture extension @x@ stays hidden
-- inside 'Elaborated'; everything downstream is @x@-polymorphic.
prepareP4
  :: forall mode. EvalCStep mode
  => P4.Program -> RunInput mode
  -> Either RunP4Error (PreparedP4 mode)
prepareP4 = prepareP4At AtArchitecture

-- | 'prepareP4' at a caller-chosen realization rung (see 'elaborateP4At'). The
-- consumer's floor is enforced by the consumer's own entry point (e.g. STF replay
-- floors at 'Device' before calling this), not here — this is the shared builder.
prepareP4At
  :: forall mode. EvalCStep mode
  => RungChoice -> P4.Program -> RunInput mode
  -> Either RunP4Error (PreparedP4 mode)
prepareP4At rc prog ri = case elaborateP4At rc (riBinders ri) prog of
  Left err -> Left err
  Right (Elaborated @x ge cprog tm _elabWarnings) ->
    case evalInstanceGraph cprog of
      Left err    -> Left (InstanceGraphError err)
      Right graph ->
        let mono = monomorphize (geExternInstances ge) cprog graph
            -- The driver must analyse the same FQN-specialized declarations that
            -- the evaluator invokes.  In particular, a local deparser instance
            -- @cp.apply(...)@ is rewritten to its instance FQN only by
            -- monomorphization; analysing @cprog@ leaves @cp@ unresolved and
            -- suppresses the enclosing deparser's output-buffer bound.
            mprog = case cprog of
              D.Program arch tgt _ -> D.Program arch tgt (mpDecls mono)
            runCfg = riRunConfig ri
            -- The forall-binder seeds: same source as 'ctxSnap' ('geSnapSeeds'),
            -- minted as frozen rigid symbolic values ('S only; '[]' in 'C). One
            -- source ⇒ a binder that elaborated is always also seeded.
            seeds = U.withMode @mode
                      []
                      [ kv | (n, t) <- Map.toList (geSnapSeeds ge), Right kv <- [compileBinder (n, t)] ]
        in Right PreparedP4
             { p4Context     = EvalContext
                 { ecStatic           = buildStaticContext tm ge cprog mono
                 , ecControlPlane     = riControl ri
                 , ecRunConfig        = runCfg
                 , ecSymbolNamespace  = rcSymbolNamespace runCfg
                 , ecInputPort        = Nothing
                 , ecInputMeta        = []
                 , ecDirectCounterSlot = Nothing
                 , ecTime             = toSym (0 :: Integer)
                 , ecSnapshotSeeds    = seeds
                 }
             , p4Instantiate = instantiate >> seedProgramEntries cprog
             , p4Step        = stepP4 mprog
             , p4StepPacket  = stepPacket mprog
             , p4EvalExpr    = nodeExprAction @x ge tm (mkEvalOps @x)
             }

-- | Mint a frozen rigid symbolic seed for a @forall@ binder (symbolic-only): a
-- 'VBits'/'VBool' over a free symbol named by the binder's snapshot name, so it
-- is the SAME symbolic constant at every step (universally quantified). The key
-- is the snapshot name, matching the binder 'Core.ESnap' the atom rewrite emits.
compileBinder :: (String, ValType) -> Either String (String, Value 'U.S)
compileBinder (name, t) = case t of
  TBits w -> Right (name, VBits (con True) (ssymBV (fromInteger w) (identifier (T.pack name))))
  TBool   -> Right (name, VBool (con True) (ssym (identifier (T.pack name))))
  _       -> Left ("forall binder '" ++ name ++ "' must be bool or bit<W>")

-- | Single-packet convenience (DD6 mode-polymorphic, DD8 full tuple): 'prepareP4',
-- then run @instantiate >> assume riConstraints >> step pkt@ under the prepared
-- context. Persistent (switch-lifetime) state follows 'riSeed': 'Resume' resumes
-- from a supplied state (registers already seeded — skip 'instantiate');
-- 'SeedInitial' is a fresh first run, so 'instantiate' seeds the registers;
-- 'SeedFresh' is symbolic-only and rejected here (k-induction harness only).
-- 'riConstraints' are
-- @assume@'d (path-pruning, '[]' in @'C@) before the packet runs. Collapsing the
-- base monad (e.g. 'runIdentity' for @'C@) is the caller's last step.
runP4
  :: forall mode. EvalCStep mode
  => P4.Program -> RunInput mode -> PacketInput mode
  -> Either RunP4Error
       (U.BaseMonad mode
          (Either Error (([OutCopy mode], RuntimeState mode), Warnings mode, Logs mode)))
runP4 prog ri pin = runPreparedPacket (runIWithContext @mode) prog ri pin

-- | The single single-packet run plumbing, shared by 'runP4' (trace discarded)
-- and 'stepP4Traced' (trace kept): 'prepareP4', then under the prepared context
-- run @'seedAndAssume' >> 'p4Step'@ with the persistent state seeded per 'riSeed'
-- and the symbol namespace from 'riRunConfig'. The ONLY caller-supplied
-- difference is the runner — 'runIWithContext' vs 'runIWithContextAndTrace', which
-- share an argument shape — so the two entries cannot drift in how they prepare,
-- seed, assume, or step the packet.
runPreparedPacket
  :: forall mode r. EvalCStep mode
  => ( EvalI mode [OutCopy mode]
       -> EvalContext mode
       -> RuntimeState mode
       -> Identifier
       -> r )
  -> P4.Program -> RunInput mode -> PacketInput mode
  -> Either RunP4Error r
runPreparedPacket runner prog ri pin =
  flip fmap (prepareP4 prog ri) $ \p ->
    runner
      (seedAndAssume p ri >> p4Step p pin)
      (p4Context p)
      ((emptyConfig @mode) { rtPersistentState = seedPersistentState (riSeed ri) })
      (toIdent (rcSymbolNamespace (riRunConfig ri)))

-- | Concrete-run entry returning the program's 'Step' execution-trace root for
-- one packet (the MVD debugger's input). Same input model and preamble as
-- 'runP4' (via 'runPreparedPacket') — it honours 'riSeed', 'riConstraints', and
-- 'riBinders' identically — but runs under 'runIWithContextAndTrace' and collapses
-- the captured top-level forest (a singleton 'StepProgram' tree once the evaluator
-- seams emit it) to its root via 'selectTraceRoot'. Concrete-only: the trace
-- forest is @()@ in symbolic mode, so this entry has no symbolic analogue.
-- Collapsing the base monad ('runIdentity') is the caller's last step.
stepP4Traced
  :: P4.Program -> RunInput 'U.C -> PacketInput 'U.C
  -> Either RunP4Error
       (U.BaseMonad 'U.C
          (Either Error (([OutCopy 'U.C], Step 'U.C (RuntimeState 'U.C)), Warnings 'U.C, Logs 'U.C)))
stepP4Traced prog ri pin =
  (fmap . fmap . fmap) project (runPreparedPacket (runIWithContextAndTrace @'U.C) prog ri pin)
  where
    project
      :: ((([OutCopy 'U.C], RuntimeState 'U.C), TraceForest 'U.C (RuntimeState 'U.C)), Warnings 'U.C, Logs 'U.C)
      -> (([OutCopy 'U.C], Step 'U.C (RuntimeState 'U.C)), Warnings 'U.C, Logs 'U.C)
    project (((outs, finalSt), forest), ws, logs) =
      ( ( outs
        , selectTraceRoot @'U.C @(RuntimeState 'U.C) forest
            (emptyTraceRoot @'U.C @(RuntimeState 'U.C) Nothing finalSt) )
      , ws, logs )

-- | The multi-packet, forest-keeping sibling of 'stepP4Traced' for the
-- verify→replay bridge (S2). Prepares ONCE and runs every epoch inside a SINGLE
-- 'runIWithContextAndTrace' — so switch-lifetime (register\/counter) state threads
-- across epochs exactly as the concrete @STF.Run@ replay does (@mapM (p4Step p)@,
-- seeded once) — and keeps the captured 'TraceForest' uncollapsed: in @'C@ the
-- forest is @[Step 'C cfg]@, one top-level 'StepProgram' tree per packet, in
-- execution order. Returns the prepared 'EvalContext' (the static half a debugger
-- breakpoint pairs with a node's 'RuntimeState' to evaluate an expression)
-- alongside each epoch's @(outputs, trace tree)@. @'C@-only: the trace forest is
-- @()@ in symbolic mode. The base monad is collapsed here ('runIdentity').
--
-- Seed fidelity is the caller's contract: a 'Verify.Engine' counterexample is
-- always a BASE-trace witness (seeded 'SeedInitial'), so the bridge passes a
-- 'SeedInitial' 'RunInput'. 'SeedFresh' cannot be replayed concretely — it is
-- rejected loud by 'seedAndAssume', which stays the backstop.
replayTracedPrepared
  :: P4.Program -> RunInput 'U.C -> [PacketInput 'U.C]
  -> Either String (EvalContext 'U.C, NodeExprEval, [([OutCopy 'U.C], Step 'U.C (RuntimeState 'U.C))])
replayTracedPrepared prog ri pkts =
  case prepareP4 prog ri of
    Left err -> Left ("replayTracedPrepared: prepare failed: " ++ show err)
    Right p  ->
      let ctx = p4Context p
          ident = toIdent (rcSymbolNamespace (riRunConfig ri))
          -- (S3.2) the breakpoint expression evaluator: build the elaborate+eval
          -- action at a node, then collapse the 'C interpreter run against that
          -- node's state, keeping only the value (a pure predicate read).
          nodeEval :: NodeExprEval
          nodeEval st loc e = do
            action <- p4EvalExpr p st loc e
            case runIdentity (runIWithContext @'U.C action ctx st ident) of
              Left err' -> Left ("replayTracedPrepared: breakpoint eval error: " ++ show err')
              Right ((v, _st'), _ws, _logs) -> Right v
          run = runIdentity $ runIWithContextAndTrace @'U.C
                  (seedAndAssume p ri >> mapM (p4Step p) pkts)
                  ctx
                  ((emptyConfig @'U.C) { rtPersistentState = seedPersistentState (riSeed ri) })
                  ident
      in case run of
           Left err -> Left ("replayTracedPrepared: interpreter error: " ++ show err)
           Right (((outsPerEpoch, _finalSt), forest), _ws, _logs) ->
             -- One epoch contributes exactly one 'StepProgram' root; the per-epoch
             -- control-plane program ('piControl') replayed before the packet emits
             -- its own top-level sibling trees (the same reason 'selectTraceRoot' is
             -- not a singleton head), so filter to the program roots, in order.
             let roots = filter ((== Just StepProgram) . stepLabel) forest
             in if length outsPerEpoch == length roots
                  then Right (ctx, nodeEval, zip outsPerEpoch roots)
                  else Left ("replayTracedPrepared: " ++ show (length outsPerEpoch)
                             ++ " epoch output groups but " ++ show (length roots)
                             ++ " StepProgram roots (expected one per epoch)")

-- | The shared per-run preamble, run inside 'runIWithContext' before any packet:
-- seed the persistent (switch-lifetime) state per 'riSeed' — 'Resume' keeps the
-- supplied state, 'SeedInitial' seeds the defined initial registers\/counters,
-- 'SeedFresh' havocs them (symbolic-only) — then @assume@ the input
-- preconditions ('riConstraints'). Shared by 'runP4' (one packet) and
-- 'Verify.Trace.buildTrace' (a temporal trace) so both honour 'riSeed'
-- identically. The initial-config 'rtPersistentState' ('seedPersistentState') is
-- set by the caller's 'runIWithContext', not here.
seedAndAssume
  :: forall mode. EvalCStep mode
  => PreparedP4 mode -> RunInput mode -> EvalI mode ()
seedAndAssume p ri = do
  case riSeed ri of
    Resume _    -> mrgReturn ()    -- resume: registers already present
    SeedInitial -> p4Instantiate p -- fresh run: seed the registers
    -- Symbolic-only: in 'S, seed every stateful object as fully symbolic
    -- ('seedFresh' — the inductive Step pre-state); in 'C there is no meaningful
    -- realisation, so fail loud.
    SeedFresh   -> U.withMode @mode
      (interpError
        "seedAndAssume: SeedFresh is symbolic-only; concrete mode cannot realise it")
      (populatePersistent seedFresh)
  mapM_ assumeConstraint (riConstraints ri)
  where
    -- @assume c@: a path on which @c@ is false is ill-formed input, pruned via
    -- the 'AssumptionViolated' channel (the codebase's assume idiom).
    assumeConstraint :: U.GetBool mode -> EvalI mode ()
    assumeConstraint c =
      U.mrgIf @mode c (mrgReturn ()) (throwRealError (Right AssumptionViolated))

-- | The per-stage deparser emit bound (buffer width in bits), keyed by the
-- control's type name — which, for a pipeline block, equals its §18.3 FQN
-- (@renderFQN (FQN [typeName])@), so it matches the stage names the arch driver
-- looks up. Computed transitively for every control in the monomorphized
-- program, so a deparser may delegate to a statically known sub-control.
-- Computed here in the generic driver (it has the program bodies) and handed to
-- 'adDrivePipeline'; arches with multiple deparsers (PSA) each find their own
-- entry by stage name. A missing callee, recursive apply, or unbounded emitted
-- width is an analysis error rather than a silently omitted stage bound.
stageEmitBounds :: forall x. D.Program x -> Either String [(String, Int)]
stageEmitBounds (D.Program _ _ decls) =
  traverse bound controls
  where
    controls = [ c | D.DControl c <- decls ]
    byName = Map.fromList [ (D.ctrlName c, c) | c <- controls ]

    bound c = do
      width <- deparserEmitBound (`Map.lookup` byName) c
      pure (D.ctrlName c, width)
