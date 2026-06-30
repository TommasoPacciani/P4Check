{-# LANGUAGE GHC2024 #-}

-- | The end-to-end LTL entry point for the nuXmv backend (S3). Ties the whole
-- path together: extract the program + property into a 'SymbolicStepSystem'
-- ('Verify.NuXmv.Extract'), synthesize the SMV module
-- ('Verify.NuXmv.Assemble'), append the LTL spec ('Verify.NuXmv.Spec'), run the
-- engine-gated strategy portfolio ('Verify.NuXmv.Strategy'), and — on
-- refutation — translate the trace back into a concrete src2 'Counterexample'
-- ('Verify.NuXmv.Translate').
--
-- The result is the shared 'Verify.Engine.Verdict', so this backend is a
-- drop-in alternative to the solver k-induction engine. The verdict is the
-- soundness-bearing result; the concrete witness on refutation is best-effort (a
-- trace may be absent or not concretizable), reported in the reason string
-- without weakening the @Refuted@ verdict.
module Verify.NuXmv.Verify
  ( verifyLTLNuXmv
  ) where

import Data.Foldable (toList)
import Data.List (nub)

import Grisette.Unified (EvalModeTag(..))
import qualified Surface.Ast as P4

import Eval.Input (RunInput, PacketInput)
import Verify.Engine (Verdict(..))
import Verify.Spec (Binder, E)
import Verify.Temporal.Logic (LTL)

import qualified Data.Map.Strict as Map

import Verify.NuXmv.Assemble (synthesizeNuXmvModule)
import Verify.NuXmv.Extract (extractStepSystem)
import Verify.NuXmv.Model
  ( SymbolicStepSystem(..), analyzeSymbolicStepSystem, ssaSoundEngines )
import Verify.NuXmv.Runner (NuXmvConfig(..))
import Verify.NuXmv.Spec (temporalSpecLtl)
import qualified Verify.NuXmv.Strategy as Strat
import Verify.NuXmv.Translate (traceToCounterexample)
import Verify.Solver.Tool (ToolEnv(..), ToolKey(NuXmv), defaultToolEnv, runToolM)

-- | Verify an LTL property of @prog@ over a single symbolic packet step via
-- nuXmv. @baseRun@ supplies the run environment (its @riControl@ must carry a
-- 'Runtime.Env.CPByActions' lifetime); @binders@ name the @forall@ value
-- binders; the head of @pins@ is the one symbolic packet input for the step
-- (mirrors 'Verify.Engine.verifyLTL'\'s interface, which consumes a trace).
verifyLTLNuXmv
  :: NuXmvConfig
  -> Strat.StrategyBudget
  -> P4.Program
  -> RunInput 'S
  -> [Binder]
  -> [PacketInput 'S]
  -> LTL E
  -> IO Verdict
verifyLTLNuXmv config budget prog baseRun binders pins formula =
  case pins of
    [] -> pure (Unknown "verifyLTLNuXmv: no packet input supplied")
    (pin : _) ->
      case extractStepSystem prog baseRun binders (nub (toList formula)) pin of
        Left err -> pure (Unknown ("nuXmv extract: " ++ show err))
        Right (system, ctx, labelMap) ->
          case traverse (\a -> maybe (Left a) Right (lookup a labelMap)) formula of
            Left a -> pure (InternalError ("nuXmv: formula atom has no latched label: " ++ show a))
            Right labelled -> do
              let system'  = system { sssSpecs = [temporalSpecLtl (sssName system) labelled] }
                  analysis = analyzeSymbolicStepSystem system'
              env0 <- defaultToolEnv
              let toolEnv =
                    if nuXmvExecutable config == "nuXmv"
                      then env0
                      else env0 { teOverrides = Map.insert NuXmv (nuXmvExecutable config) (teOverrides env0) }
              verdict <- runToolM toolEnv
                           (Strat.runStrategies config budget (ssaSoundEngines analysis)
                              (synthesizeNuXmvModule system'))
              pure $ case verdict of
                Strat.VerdictTrue          -> Proved 0 "nuXmv: property holds on all runs"
                Strat.VerdictUnknown reason -> Unknown ("nuXmv: " ++ reason)
                Strat.VerdictFalse Nothing  ->
                  Refuted 0 Nothing "nuXmv refuted the property but produced no counterexample trace"
                Strat.VerdictFalse (Just trace) ->
                  case traceToCounterexample (sssSymbolTable system') ctx trace of
                    Left e   -> Refuted 0 Nothing
                                  ("nuXmv refuted the property; counterexample not concretizable: " ++ e)
                    Right ce -> Refuted 0 (Just ce) "nuXmv refuted the property"
