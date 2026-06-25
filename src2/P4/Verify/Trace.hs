{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | The symbolic temporal trace builder (S2a): one device run unrolled into a
-- sequence of epoch observations. An epoch is the 'Driver.stepP4' shape — the
-- control-plane program ('ControlPlane.CPProgram' via @piControl@) runs, then one
-- packet runs the data plane — and the interpreter's @StateT@ threads the JOINT
-- switch-lifetime state ('rtPersistentState' registers\/counters AND
-- 'rtControlPlane' table contents) from each epoch to the next.
--
-- This replaces 'Verify.KInduction.runStep''s per-step re-@runP4@ (which threaded
-- only 'PersistentState' via @Resume@ and so restarted from the static control
-- plane every step): a single 'runIWithContext' over a fold of 'p4Step' keeps the
-- symbolic branch 'Union' and carries the control plane for free. Each epoch emits
-- a 'StepObs' the atom evaluator ('Verify.Atom', S2b) and the joint-state
-- k-induction ('Verify.KInduction.stateEq', S2c) read.
module Verify.Trace
  ( StepObs(..)
  , JointState
  , buildTrace
  , buildTracePrepared
  , LazyTrace(..)
  , epochStream
  , traceWitnesses
  , witnessBuckets
  , perEpochWitnesses
  ) where

import GHC.Generics (Generic)

import Data.Function (on)
import Data.List (groupBy, sortOn)
import Data.Maybe (fromMaybe)

import Grisette (Default(..), Mergeable, Union, Identifier, mrgReturn, con)
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import Driver (PreparedP4(..), RunP4Error, prepareP4, seedAndAssume, stepReset)
import Runtime.Monad (get, runIWithContext, catchRealError)
import Runtime.Ops (toIdent)
import Runtime.Env
  ( RuntimeState(..), ControlPlaneState(..), PersistentState
  , RunConfig(..), CPInputModel(..), initialControlPlane, cpiTables
  , emptyConfig, EvalI
  , CPTables(..), ApplyWitness(..), WitnessId(..), ActionLifetime(..)
  , cpsTables )
import Runtime.Input (PacketInput(..), RunInput(..), seedPersistentState)
import Runtime.Type (Error, benignError)
import Runtime.Value (Value, OutCopy)

-- | One epoch's observation: what the property layer reads back after the
-- controller + packet of step @i@ have run. The captured snapshots and egress are
-- the atom-evaluator inputs; the persistent + control-plane state are the joint
-- inductive state the k-induction step-prover compares; @soTaken@\/@soBad@ are the
-- per-epoch transition guards the engine's BASE\/STEP\/error-gate VCs read.
data StepObs mode = StepObs
  { soSnapshots  :: AssocMapS mode          -- ^ 'rtSnapshots': the S1 @Term@\/@Hit@ captures.
  , soIngress    :: U.GetSomeWordN mode     -- ^ this epoch's ingress port (for the @PortIn@ atom); an intrinsic per-packet input, so always present.
  , soEgress     :: [OutCopy mode]          -- ^ this epoch's egress (for @Drop@\/@PortOut@ atoms).
  , soPersistent :: Maybe (PersistentState mode)  -- ^ registers\/counters after this epoch.
  , soControl    :: ControlPlaneState mode  -- ^ table contents after this epoch.
  , soTaken      :: U.GetBool mode          -- ^ this epoch committed a post-state (no real error).
  , soBad        :: U.GetBool mode          -- ^ a non-benign interpreter error fired this epoch.
  , soFault      :: Maybe Error             -- ^ the raw non-benign interpreter error (for the
                                            --   model-concretized diagnostic message), else 'Nothing'.
  }
  deriving (Generic)

-- | 'rtSnapshots' carries an @AssocMap String (Value mode)@; spell it out here to
-- avoid re-exporting the alias.
type AssocMapS mode = [(String, Value mode)]

deriving via (Default (StepObs 'S)) instance Mergeable (StepObs 'S)

-- | The joint switch-lifetime state a trace threads and the k-induction compares:
-- the persistent registers\/counters AND the control-plane table contents. (Same
-- shape as 'Verify.KInduction.JointState'; spelled out here to avoid the import.)
type JointState mode = (Maybe (PersistentState mode), ControlPlaneState mode)

-- | Build the symbolic trace from a program: 'prepareP4' once, then
-- 'buildTracePrepared'. The control-plane cadence is derived from the run's
-- 'rcControlModel' (see 'buildTracePrepared').
buildTrace
  :: P4.Program -> RunInput 'S -> [PacketInput 'S]
  -> Either RunP4Error (U.BaseMonad 'S (Either Error (JointState 'S, [StepObs 'S])))
buildTrace prog ri pins =
  flip fmap (prepareP4 prog ri) $ \p -> buildTracePrepared p ri pins

-- | Build the symbolic trace from an already-'prepareP4'd program (so the engine
-- prepares once and reuses the static context for both the BASE and STEP traces).
-- Seed the registers per @riSeed@ and the control plane per @rcControlModel@, then
-- fold the epochs over the per-epoch inputs. BASE and STEP run the IDENTICAL
-- control-plane cadence and differ ONLY in @riSeed@ (register seeding).
--
-- The control plane is configured per model (the data plane only ever /reads/
-- 'cpsTables'):
--
--   * @CPByActions@: nothing is seeded up front. Each table-apply mints its own
--     action choice and records a per-apply 'ApplyWitness'; the abstraction's
--     soundness comes from the engine's functional-consistency constraint over
--     those witnesses, and 'Fixed'\/'Fresh' is realized by that constraint's scope
--     (whole trace vs per epoch), not by any minting cadence here.
--   * @CPByEntries@ runs the @piControl@ controller per epoch (via the legacy
--     'p4Step' composition).
--
-- Each epoch runs under 'catchRealError', so a thrown interpreter 'Error' on a
-- symbolic leaf does NOT collapse the fold to 'Left': it is reified per epoch as
-- @soBad@ (non-benign) with @soTaken = False@ and the pre-state restored.
buildTracePrepared
  :: PreparedP4 'S -> RunInput 'S -> [PacketInput 'S]
  -> U.BaseMonad 'S (Either Error (JointState 'S, [StepObs 'S]))
buildTracePrepared p ri pins =
  fmap (fmap (\((res, _st), _w, _l) -> res))
    $ runIWithContext @'S
        (do seedAndAssume p ri               -- seed per riSeed + assume riConstraints
            rt0 <- get
            obs <- mapM (stepObs p) pins
            mrgReturn ((rtPersistentState rt0, rtControlPlane rt0), obs))
        (p4Context p)
        ((emptyConfig @'S) { rtPersistentState = seedPersistentState (riSeed ri)
                           , rtControlPlane    = initialControlPlane model })
        (toIdent (rcSymbolNamespace (riRunConfig ri)))
  where
    model = cpiTables (riControl ri)

    -- One epoch under 'catchRealError', built into a 'StepObs' via the shared
    -- 'stepObsFrom'. Keeps the single-'runIWithContext' fold (so the symbol
    -- namespaces this eager builder produces are unchanged for STF callers).
    stepObs :: PreparedP4 'S -> PacketInput 'S -> EvalI 'S (StepObs 'S)
    stepObs pp pin = do
      res <- catchRealError (runEpochOf pp model pin)   -- recover a thrown Error as data, keep going
      rt  <- get                                        -- post-state on success; restored pre-state on error
      mrgReturn (stepObsFrom pin res rt)

-- | One epoch's interpreter action: 'stepReset' then the packet. @CPByEntries@
-- reuses the legacy 'p4Step' (reset + piControl + packet). @CPByActions@ ignores
-- the controller program and runs reset + packet; the per-apply mint supplies the
-- abstract control plane, and 'Fixed'\/'Fresh' is realized by the engine's
-- consistency scope, not by any minting cadence here. Shared by the eager builder
-- and the lazy 'epochStream'.
runEpochOf :: PreparedP4 'S -> CPInputModel 'S -> PacketInput 'S -> EvalI 'S [OutCopy 'S]
runEpochOf pp model pin = case model of
  CPByEntries   -> p4Step pp pin
  CPByActions _ -> do stepReset pin; p4StepPacket pp pin

-- | Build the 'StepObs' for one epoch from the (recovered) epoch result and the
-- post\/restored 'RuntimeState'. @Right@ is a committed epoch (post-state
-- observed); @Left@ is a per-leaf interpreter error reified by 'catchRealError'
-- (no observation, @soTaken = False@, the restored pre-state's joint kept so the
-- carried control plane\/witnesses survive). @benignError@ partitions a modelled
-- P4-level error (benign) from a non-benign interpreter fault.
stepObsFrom :: PacketInput 'S -> Either Error [OutCopy 'S] -> RuntimeState 'S -> StepObs 'S
stepObsFrom pin res rt = case res of
  Right outs -> StepObs
    { soSnapshots  = rtSnapshots rt
    , soIngress    = piPort pin
    , soEgress     = outs
    , soPersistent = rtPersistentState rt
    , soControl    = rtControlPlane rt
    , soTaken      = con True
    , soBad        = con False
    , soFault      = Nothing
    }
  Left err -> StepObs
    { soSnapshots  = []
    , soIngress    = piPort pin
    , soEgress     = []
    , soPersistent = rtPersistentState rt
    , soControl    = rtControlPlane rt
    , soTaken      = con False
    , soBad        = con (not (benignError err))
    , soFault      = if benignError err then Nothing else Just err
    }

-- | The 'StepObs' for an epoch that escaped 'catchRealError' entirely (a real
-- interpreter bug — a 'ControlAbort' that should never reach here). No
-- post-state is available, so the joint is empty (@soPersistent = Nothing@,
-- @soControl = initialControlPlane@); @soTaken = False@ gates it out of every VC,
-- and @soBad@\/@soFault@ surface it to the engine's local error gate.
faultedObs :: CPInputModel 'S -> PacketInput 'S -> Error -> StepObs 'S
faultedObs model pin err = StepObs
  { soSnapshots  = []
  , soIngress    = piPort pin
  , soEgress     = []
  , soPersistent = Nothing
  , soControl    = initialControlPlane model
  , soTaken      = con False
  , soBad        = con (not (benignError err))
  , soFault      = if benignError err then Nothing else Just err
  }

--------------------------------------------------------------------------------
-- Lazy, resumable trace stream (S9a)
--------------------------------------------------------------------------------

-- | The deepen-driven lazy trace: @ltPrefixes !! n@ is the trace of the FIRST
-- @n@ epochs as a 'Union' of @(epoch-0 pre-state, the n epochs' observations)@
-- per path (a @Left@ leaf is one the seed's @assume@ pruned). Forcing
-- @ltPrefixes !! n@ runs exactly @n@ epochs (resuming each from the previous
-- post-state via 'Union' bind), and the list is a 'scanl', so the prefixes share
-- structure: forcing depth @n@ then @n'>n@ reuses the first @n@ epochs. This is
-- the list-INSIDE-'Union' shape the per-path consistency\/counterexample
-- machinery consumes (via 'toGuardedList'), unlike a 'Union'-inside-list which
-- would lose the cross-epoch path correlation. @ltPrefixes !! 0@ is the carried
-- seed (the epoch-0 pre-state), never a fabricated default.
newtype LazyTrace = LazyTrace
  { ltPrefixes :: [Union (Either Error (JointState 'S, [StepObs 'S]))] }

-- | One epoch resumed from a concrete-leaf 'RuntimeState', in its OWN
-- 'runIWithContext' under a per-epoch identifier prefix (so the per-call @FreshT@
-- counters cannot collide across epochs; the previous epoch's post-state symbols
-- are constants here). Faults are reified by 'catchRealError' into the 'StepObs'
-- (recorded, never collapse the branch); the returned @Maybe RuntimeState@ is the
-- resume point — @Just@ on a committed epoch, @Nothing@ on any fault (the next
-- epoch then resumes from this epoch's pre-state, as the eager fold does).
runEpochFrom
  :: PreparedP4 'S -> CPInputModel 'S -> Identifier -> PacketInput 'S
  -> RuntimeState 'S
  -> Union (StepObs 'S, Maybe (RuntimeState 'S))
runEpochFrom p model ident pin rt0 =
  fmap project (runIWithContext @'S epoch (p4Context p) rt0 ident)
  where
    epoch :: EvalI 'S (StepObs 'S, Bool)
    epoch = do
      res <- catchRealError (runEpochOf p model pin)
      rt  <- get
      mrgReturn (stepObsFrom pin res rt, either (const False) (const True) res)
    project = \case
      Right (((obs, committed), rt'), _w, _l) -> (obs, if committed then Just rt' else Nothing)
      Left err                                -> (faultedObs model pin err, Nothing)

-- | Build the lazy trace from an already-'prepareP4'd program. Seeds the
-- registers per @riSeed@ and the control plane per @rcControlModel@ ONCE (its own
-- @.seed@-namespaced run), then lazily scans the epochs, each in its own
-- @.ep<i>@-namespaced run resuming from the previous post-state. BASE and STEP
-- differ ONLY in @riSeed@.
epochStream :: PreparedP4 'S -> RunInput 'S -> [PacketInput 'S] -> LazyTrace
epochStream p ri pins = LazyTrace (map (fmap (fmap dropResume)) accs)
  where
    model  = cpiTables (riControl ri)
    nsBase = rcSymbolNamespace (riRunConfig ri)
    dropResume (j0, _rt, obs) = (j0, obs)

    seed0 :: Union (Either Error (RuntimeState 'S))
    seed0 = fmap (fmap (\((_a, st), _w, _l) -> st))
          $ runIWithContext @'S (seedAndAssume p ri >> get) (p4Context p)
              ((emptyConfig @'S) { rtPersistentState = seedPersistentState (riSeed ri)
                                 , rtControlPlane    = initialControlPlane model })
              (toIdent (nsBase ++ ".seed"))

    -- accumulator inside the Union: (epoch-0 pre-state, current resume state,
    -- observations so far). The seed joint is held constant; a Left seed leaf
    -- (assume-pruned) propagates as the whole-prefix Left.
    seedAcc :: Union (Either Error (JointState 'S, RuntimeState 'S, [StepObs 'S]))
    seedAcc = fmap (fmap (\rt -> ((rtPersistentState rt, rtControlPlane rt), rt, []))) seed0

    accs :: [Union (Either Error (JointState 'S, RuntimeState 'S, [StepObs 'S]))]
    accs = scanl step seedAcc (zip [0 :: Int ..] pins)

    step accU (i, pin) = accU >>= \case
      Left e               -> mrgReturn (Left e)
      Right (j0, rt, obsAcc) ->
        fmap (\(obs, mrt) -> Right (j0, fromMaybe rt mrt, obsAcc ++ [obs]))
             (runEpochFrom p model (toIdent (nsBase ++ ".ep" ++ show i)) pin rt)


--------------------------------------------------------------------------------
-- ByActions witness extraction (functional-consistency + Slice-2 synthesis)
--------------------------------------------------------------------------------

-- | The full cumulative set of 'ByActions' witnesses a trace minted. The control
-- plane carries forward ('stepReset' preserves it) and witnesses are
-- prepend-only (never removed), so the /last/ epoch's 'soControl' is the
-- maximal committed set — even if that epoch faulted, its restored pre-state is
-- exactly the through-last-committed-epoch set. One source of truth.
traceWitnesses :: [StepObs 'S] -> [(WitnessId, ApplyWitness 'S)]
traceWitnesses obs =
  case [ wmap | o <- obs, ByActions wmap <- [cpsTables (soControl o)] ] of
    [] -> []
    ws -> last ws

-- | Bucket the trace's witnesses into control-plane "function instances" by
-- lifetime. The functional-consistency invariant (equal key ⇒ equal entry)
-- holds /within/ a bucket, and Slice-2 synthesis lays out one entry-set per
-- bucket. 'Fixed' is a single bucket over the whole trace (epoch @0@); 'Fresh'
-- is one bucket per epoch, keyed by 'wiStep' in ascending order.
witnessBuckets :: ActionLifetime -> [StepObs 'S] -> [(Int, [ApplyWitness 'S])]
witnessBuckets lifetime obs =
  let wmap = traceWitnesses obs
  in case lifetime of
       Fixed -> [(0, map snd wmap)]
       Fresh ->
         [ (s, map snd grp)
         | grp@((WitnessId _ s, _) : _) <-
             groupBy ((==) `on` (wiStep . fst)) (sortOn (wiStep . fst) wmap)
         ]

-- | The witnesses newly minted in each epoch, indexed by 0-based epoch position
-- (aligned to the @obs@\/packet list). Derived structurally from the obs
-- sequence rather than by decoding a witness's @wiStep@: 'soControl''s witness
-- map carries forward prepend-only ('stepReset' preserves it), so epoch @i@'s new
-- witnesses are exactly those present in @obs[i]@'s map but not @obs[i-1]@'s
-- (compared by 'WitnessId'). This ties epoch membership to the same 0-based
-- position space the packet list and counterexample synthesis use — independent
-- of the @rtStepIndex@ base (which 'stepReset' pre-increments) — and a faulted
-- epoch (restored pre-state ⇒ empty delta) contributes @[]@.
perEpochWitnesses :: [StepObs 'S] -> [[ApplyWitness 'S]]
perEpochWitnesses obs = go [] (map wmapOf obs)
  where
    wmapOf o = case cpsTables (soControl o) of
      ByActions w -> w
      _           -> []
    go _    []         = []
    go prev (cur : cs) =
      let prevKeys = map fst prev
      in [ w | (k, w) <- cur, k `notElem` prevKeys ] : go cur cs
