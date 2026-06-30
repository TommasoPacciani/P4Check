{-# LANGUAGE GHC2024 #-}

-- | The nuXmv 'Backend' instance: a thin adapter over the existing
-- 'synthesizeNuXmvModule' + 'Strategy.runStrategies' pipeline. It accepts every
-- obligation (full LTL), reduces the neutral 'Obligation' to the SMV module the
-- strategy portfolio already consumes, and maps the strategy 'Verdict' to a
-- 'SolverOutcome'. The per-extract 'DecodeContext' rides on the backend value so
-- a refutation trace can be concretized into a 'Counterexample'.
module Verify.Backend.NuXmv
  ( NuXmvBackend(..)
  ) where

import Verify.NuXmv.Assemble (synthesizeNuXmvModule)
import Verify.NuXmv.Extract (DecodeContext)
import Verify.NuXmv.Model (SymbolicStepSystem(..), analyzeSymbolicStepSystem, ssaSoundEngines)
import Verify.NuXmv.Runner (NuXmvConfig)
import Verify.NuXmv.Spec (temporalSpecLtl)
import qualified Verify.NuXmv.Strategy as Strat
import Verify.NuXmv.Translate (traceToCounterexample)
import Verify.Solver.Backend

-- | nuXmv configured for one verification: how to find\/run the binary plus the
-- decode context produced alongside the system at extraction time.
data NuXmvBackend = NuXmvBackend
  { nbConfig  :: NuXmvConfig
  , nbContext :: DecodeContext
  }

instance Backend NuXmvBackend where
  backendName _ = "nuXmv"
  -- The universal sound backstop: full LTL, integers and BV, refutation with
  -- witnesses. Capable everywhere, ranked last so it only runs when no
  -- specialised engine could.
  backendCapable _ _ = True
  backendCost _ _ = 100

  -- nuXmv's strategy layer is sound by construction: it only concludes Proved
  -- from a complete engine sound for the system class (otherwise Unknown), and
  -- only refutes from an engine allowed to. So no class is dropped here.
  backendSound _ = Soundness (const True) True

  backendSolve b obl = do
    let system   = obSystem obl
        system'  = system { sssSpecs = [temporalSpecLtl (sssName system) (obSpec obl)] }
        analysis = analyzeSymbolicStepSystem system'
        budget   = Strat.StrategyBudget
                     { Strat.sbMaxK = bMaxK (obBudget obl)
                     , Strat.sbInvariantSeconds = bSeconds (obBudget obl)
                     }
    verdict <- Strat.runStrategies (nbConfig b) budget (ssaSoundEngines analysis)
                 (synthesizeNuXmvModule system')
    pure $ case verdict of
      Strat.VerdictTrue          -> Holds
      Strat.VerdictUnknown reason -> Indeterminate ("nuXmv: " <> reason)
      Strat.VerdictFalse Nothing  -> Fails Nothing
      Strat.VerdictFalse (Just trace) ->
        case traceToCounterexample (sssSymbolTable system') (nbContext b) trace of
          Left _  -> Fails Nothing
          Right ce -> Fails (Just (Witness ce))
