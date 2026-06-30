{-# LANGUAGE GHC2024 #-}

-- | The portfolio's backend abstraction. A backend is a /driver/ in 'ToolM':
-- its 'backendSolve' owns the proof search and may 'resolveTool' and 'runTool'
-- as many times as it needs — one-shot for the CHC\/BTOR2 engines, a
-- multi-process strategy portfolio for nuXmv. 'runTool' stays the single-process
-- primitive; the multiplicity lives here. Pure encoders\/decoders are free
-- functions the backends compose, not class methods.
module Verify.Solver.Backend
  ( Obligation(..)
  , Budget(..)
  , SolverOutcome(..)
  , Witness(..)
  , Soundness(..)
  , SystemClass(..)
  , Fragment(..)
  , TheoryNeed(..)
  , ObClass(..)
  , classifySystem
  , theoryOf
  , Backend(..)
  , SomeBackend(..)
  , runBackend
  , runPortfolio
  , route
  , guardSound
  ) where

import Data.List (intercalate, sortOn)

import Verify.Counterexample (Counterexample)
import Verify.NuXmv.Model
  ( SymbolicStepSystem(..), analyzeSymbolicStepSystem, ssaUnboundedState
  , StepStateVar(..), StepInputVar(..), StepFrozenVar(..) )
import Verify.NuXmv.Syntax (SmvType(..))
import Verify.Temporal.Logic (LTL)
import Verify.Solver.Tool (ToolM)

-- | A verification obligation in engine-neutral form: a transition-system IR, a
-- temporal property over its latched-label names, and a resource budget. Each
-- backend re-lowers this; none re-extract it.
data Obligation = Obligation
  { obSystem :: SymbolicStepSystem
  , obSpec   :: LTL String
  , obBudget :: Budget
  }

data Budget = Budget
  { bMaxK    :: Int
  , bSeconds :: Maybe Int
  }
  deriving (Eq, Show)

data SolverOutcome
  = Holds                   -- ^ proved sound
  | Fails (Maybe Witness)   -- ^ refuted, with an optional concrete witness
  | Indeterminate String    -- ^ bounded\/unknown\/inapplicable, with a reason
  deriving Show

newtype Witness = Witness Counterexample
  deriving Show

-- | Finite-state (registers only) vs unbounded lanes (counter\/meter SMV
-- @integer@ state). Mirrors 'Verify.NuXmv.Model.ssaUnboundedState'.
data SystemClass = FiniteState | UnboundedState
  deriving (Eq, Show)

classifySystem :: SymbolicStepSystem -> SystemClass
classifySystem system
  | ssaUnboundedState (analyzeSymbolicStepSystem system) = UnboundedState
  | otherwise = FiniteState

-- | Property fragment, as a lattice @Invariant ⊑ GeneralSafety ⊑ Liveness@. It
-- gates which /encoding/ a backend can use, not just the semantics: an
-- 'Invariant' (@G p@) is a plain CHC\/BTOR2 inductive-invariant problem;
-- 'GeneralSafety' (syntactic safety: @G@\/@X@\/@R@, no positive eventuality)
-- and 'Liveness' (a positive @F@\/@U@) need the property monitor (IC3ia's VMT
-- @ltl-property@ or nuXmv's @LTLSPEC@).
data Fragment = Invariant | GeneralSafety | Liveness
  deriving (Eq, Ord, Show)

-- | Whether the obligation stays in the pure bit-vector + array theory, or
-- needs linear integer arithmetic (an @Int@-sorted lane). Bit-level engines
-- (Pono, IC3ia in @-live-klive-only@) handle only the former.
data TheoryNeed = PureBVArray | NeedsLIA
  deriving (Eq, Show)

-- | The classification of an obligation along the three routing axes. Computed
-- once (see 'Verify.Solver.Classify.classify') and threaded into the router.
data ObClass = ObClass
  { ocFragment :: Fragment
  , ocState    :: SystemClass
  , ocTheory   :: TheoryNeed
  }
  deriving (Eq, Show)

-- | 'NeedsLIA' if any state, input, or frozen lane carries an @Int@ sort
-- (@SmvInteger@ or @SmvSubrange@), else 'PureBVArray'. Array index\/element
-- sorts are inspected too, since an @Int@-indexed array is still an LIA need.
theoryOf :: SymbolicStepSystem -> TheoryNeed
theoryOf system
  | any needsLia sorts = NeedsLIA
  | otherwise          = PureBVArray
  where
    sorts =
      map ssvType (sssStateVars system)
        <> map sivType (sssInputVars system)
        <> map sfvType (sssFrozenVars system)
    needsLia = \case
      SmvInteger        -> True
      SmvSubrange _ _   -> True
      SmvRangeArray{}   -> True   -- Int-indexed array
      _                 -> False

-- | A backend's soundness profile, used to keep the portfolio sound by
-- construction: a 'Holds' is honoured only for a 'SystemClass' the backend can
-- soundly prove, and a 'Fails' only if it may soundly refute.
data Soundness = Soundness
  { sndCanProve  :: SystemClass -> Bool
  , sndCanRefute :: Bool
  }

-- | A backend owns its proof search. 'backendSolve' runs in 'ToolM' and is free
-- to resolve tools and invoke processes any number of times. Routing is split
-- into a /hard/ gate ('backendCapable': can this backend soundly encode and
-- decide this obligation class?) and a /soft/ preference ('backendCost': lower
-- runs earlier). 'backendSound' is the by-construction soundness net underneath.
class Backend b where
  backendName    :: b -> String
  backendCapable :: b -> ObClass -> Bool
  backendCost    :: b -> ObClass -> Int
  backendSound   :: b -> Soundness
  backendSolve   :: b -> Obligation -> ToolM SolverOutcome

data SomeBackend = forall b. Backend b => SomeBackend b

-- | Soundness guard around 'backendSolve' (capability filtering is the router's
-- job, see 'route'). A backend never claims 'Holds' for a class its profile
-- disallows (downgraded to 'Indeterminate' defensively), nor 'Fails' if it may
-- not refute. @cls@ is the precomputed obligation class.
runBackend :: Backend b => ObClass -> b -> Obligation -> ToolM SolverOutcome
runBackend _ b obl = guardSound b obl <$> backendSolve b obl

guardSound :: Backend b => b -> Obligation -> SolverOutcome -> SolverOutcome
guardSound b obl = \case
  Holds
    | not (sndCanProve (backendSound b) (classifySystem (obSystem obl))) ->
        Indeterminate (backendName b <> ": not sound-to-prove for this system class")
  Fails _
    | not (sndCanRefute (backendSound b)) ->
        Indeterminate (backendName b <> ": not sound-to-refute")
  outcome -> outcome

-- | Keep only the backends capable of @cls@, ordered cheapest-first. The
-- universal backstop (nuXmv) is capable everywhere with the highest cost, so it
-- always lands last.
route :: ObClass -> [SomeBackend] -> [SomeBackend]
route cls =
  sortOn (\(SomeBackend b) -> backendCost b cls)
    . filter (\(SomeBackend b) -> backendCapable b cls)

-- | Route, then run in capability order; the first definitive ('Holds'\/'Fails')
-- wins. If all are indeterminate (or none are capable), return 'Indeterminate'
-- with the joined per-backend reasons.
runPortfolio :: ObClass -> [SomeBackend] -> Obligation -> ToolM SolverOutcome
runPortfolio cls backends obl = go (route cls backends) []
  where
    go [] reasons =
      pure (Indeterminate (joinReasons reasons))
    go (SomeBackend b : rest) reasons = do
      outcome <- runBackend cls b obl
      case outcome of
        Holds            -> pure Holds
        Fails witness    -> pure (Fails witness)
        Indeterminate r  -> go rest ((backendName b <> ": " <> r) : reasons)

    joinReasons [] = "no capable backend for this obligation class"
    joinReasons rs = intercalate "; " (reverse rs)
