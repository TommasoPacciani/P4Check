{-# LANGUAGE GHC2024 #-}

-- | The portfolio LTL entry point. Extract the program + property into a single
-- 'SymbolicStepSystem' once ('Verify.NuXmv.Extract'), wrap it in an
-- engine-neutral 'Obligation', then race the CHC (Spacer\/z3), BTOR2 (Pono), and
-- nuXmv backends via 'runPortfolio' — first definitive ('Holds'\/'Fails') wins,
-- and the 'SolverOutcome' is mapped back to the shared 'Verify.Engine.Verdict'.
--
-- The signature mirrors 'Verify.NuXmv.Verify.verifyLTLNuXmv' exactly, so this is
-- a drop-in CLI backend. The new backends only attempt the safety fragment and
-- the bit-vector\/array (and, for Spacer, integer) theories they support; on any
-- gap they return 'Indeterminate' and the nuXmv catch-all keeps full-LTL
-- coverage.
module Verify.Portfolio
  ( PortfolioMember(..)
  , verifyLTLPortfolio
  ) where

import Data.Foldable (toList)
import Data.List (nub)
import qualified Data.Map.Strict as Map

import Grisette.Unified (EvalModeTag(..))
import qualified Surface.Ast as P4

import Eval.Input (PacketInput, RunInput)
import Verify.Engine (Verdict(..))
import Verify.Spec (Binder, E)
import Verify.Temporal.Logic (LTL)

import Verify.Backend.NuXmv (NuXmvBackend(..))
import Verify.Backend.Pono (PonoBackend(..))
import Verify.Backend.Spacer (SpacerBackend(..))
import Verify.Backend.Ic3ia (Ic3iaBackend(..))
import Verify.NuXmv.Extract (extractStepSystem)
import Verify.NuXmv.Runner (NuXmvConfig(..))
import qualified Verify.NuXmv.Strategy as Strat
import Verify.Solver.Backend
import Verify.Solver.Classify (classify)
import Verify.Solver.Tool (ToolEnv(..), ToolKey(NuXmv), defaultToolEnv, runToolM)

-- | Which backends the portfolio should race. Selecting a single member runs
-- just that backend (useful for benchmarking or when only one engine is
-- expected to discharge the obligation); the full @portfolio@ uses all three.
data PortfolioMember = MSpacer | MPono | MNuXmv | MIc3ia
  deriving (Eq, Show)

-- | Verify an LTL property of @prog@ over a single symbolic packet step via the
-- selected portfolio @members@. Same interface as 'verifyLTLNuXmv' otherwise;
-- @config@ is forwarded to the nuXmv member (including @--keep-model@), and
-- @budget@ becomes the engine-neutral 'Budget'.
verifyLTLPortfolio
  :: [PortfolioMember]
  -> NuXmvConfig
  -> Strat.StrategyBudget
  -> P4.Program
  -> RunInput 'S
  -> [Binder]
  -> [PacketInput 'S]
  -> LTL E
  -> IO Verdict
verifyLTLPortfolio members config budget prog baseRun binders pins formula =
  case pins of
    [] -> pure (Unknown "verifyLTLPortfolio: no packet input supplied")
    (pin : _) ->
      case extractStepSystem prog baseRun binders (nub (toList formula)) pin of
        Left err -> pure (Unknown ("portfolio extract: " ++ show err))
        Right (system, ctx, labelMap) ->
          case traverse (\a -> maybe (Left a) Right (lookup a labelMap)) formula of
            Left a -> pure (InternalError ("portfolio: formula atom has no latched label: " ++ show a))
            Right labelled -> do
              let obl =
                    Obligation
                      { obSystem = system
                      , obSpec = labelled
                      , obBudget =
                          Budget
                            { bMaxK = Strat.sbMaxK budget
                            , bSeconds = Strat.sbInvariantSeconds budget
                            }
                      }
                  portfolio =
                    concatMap memberBackend members
                  memberBackend MSpacer = [SomeBackend SpacerBackend]
                  memberBackend MPono   = [SomeBackend PonoBackend]
                  memberBackend MNuXmv  = [SomeBackend (NuXmvBackend config ctx)]
                  memberBackend MIc3ia  = [SomeBackend Ic3iaBackend]
                  cls = classify obl
              env0 <- defaultToolEnv
              let toolEnv =
                    if nuXmvExecutable config == "nuXmv"
                      then env0
                      else env0 { teOverrides = Map.insert NuXmv (nuXmvExecutable config) (teOverrides env0) }
              -- A single selected member is forced (capability filter bypassed,
              -- for benchmarking a specific engine); the full portfolio is
              -- capability-routed and cost-ordered.
              outcome <- runToolM toolEnv $ case portfolio of
                [SomeBackend b] -> runBackend cls b obl
                _               -> runPortfolio cls portfolio obl
              pure $ case outcome of
                Holds -> Proved 0 "portfolio: property holds"
                Fails Nothing ->
                  Refuted 0 Nothing "portfolio refuted the property but produced no counterexample"
                Fails (Just (Witness ce)) -> Refuted 0 (Just ce) "portfolio refuted the property"
                Indeterminate reason -> Unknown ("portfolio: " ++ reason)
