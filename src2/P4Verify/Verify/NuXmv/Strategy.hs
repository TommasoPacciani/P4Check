{-# LANGUAGE GHC2024 #-}

-- | Strategy portfolio and driver over nuXmv engines.
--
-- A strategy is a sound attempt to discharge the specifications of an
-- 'SmvModule': it returns Proved, Refuted (with a counterexample trace when
-- one is produced), Inconclusive, or Inapplicable. The driver runs a portfolio
-- in order, auto-switching on Inconclusive\/Inapplicable; the first
-- Proved\/Refuted wins, and an exhausted portfolio yields Unknown with the
-- aggregated reasons. Soundness is per strategy (Proved\/Refuted only when
-- genuinely sound), so the portfolio is sound by construction.
--
-- The driver is additionally gated by a set of sound 'NuXmvEngine's
-- (see 'Verify.NuXmv.Model.soundEngines'): a strategy whose engine is not in
-- the set is never run. This is how a system with unbounded state (counter or
-- meter SMV @integer@ lanes) is restricted to BMC; the finite-state engines
-- (IC3, BDD) are unsound for it and excluded.
--
-- Engines:
--
--   * BDD model checking (@check_ctlspec@ \/ @check_ltlspec@) — complete on a
--     finite model, for CTL and LTL; can both prove and refute.
--   * SAT bounded model checking (@check_ltlspec_bmc -k@) — LTL only; refutes
--     within the bound, never proves.
--   * SMT bounded model checking (@msat_check_ltlspec_bmc -k@) — LTL only;
--     refutes (infinite-state capable), never proves.
--   * SMT IC3 (@check_invar_ic3@) — invariant specs only; can prove and refute,
--     but is run as a budgeted first attempt so hard invariant instances fall
--     back to the original temporal specification portfolio.
module Verify.NuXmv.Strategy
  ( Verdict(..)
  , StrategyBudget(..)
  , defaultBudget
  , runStrategies
  ) where

import Data.List (intercalate)
import System.Exit (ExitCode(..))

import Verify.NuXmv.Model (NuXmvEngine(..))
import Verify.NuXmv.Runner
import Verify.NuXmv.Syntax (SmvModule(..), SmvSpec(..), SmvSpecKind(..))
import Verify.Solver.Tool (ToolM)

-- | The driver's verdict for a module's specifications.
data Verdict
  = VerdictTrue
  | VerdictFalse (Maybe NuXmvTrace)
  | VerdictUnknown String
  deriving (Eq, Show)

data StrategyBudget = StrategyBudget
  { sbMaxK :: Int  -- ^ maximum bound for bounded model checking
  , sbInvariantSeconds :: Maybe Int  -- ^ wall-clock budget for invariant IC3
  }
  deriving (Eq, Show)

defaultBudget :: StrategyBudget
defaultBudget =
  StrategyBudget
    { sbMaxK = 10
    , sbInvariantSeconds = Just 60
    }

data Outcome
  = Proved
  | Refuted (Maybe NuXmvTrace)
  | Inconclusive String
  | Inapplicable String

data Strategy = Strategy
  { stratName   :: String
  , stratEngine :: NuXmvEngine
  , stratRun    :: NuXmvConfig -> SmvModule -> ToolM Outcome
  }

-- | Run the portfolio; first definitive verdict wins, else Unknown. Only
-- strategies whose engine is in @allowed@ are run.
runStrategies :: NuXmvConfig -> StrategyBudget -> [NuXmvEngine] -> SmvModule -> ToolM Verdict
runStrategies config budget allowed modul =
  case (invariantSpecs modul, temporalSpecs modul) of
    ([], _) ->
      go (allowedStrategies (temporalPortfolio budget)) modul []
    (_, []) ->
      if Ic3Engine `elem` allowed
        then go [ic3Strategy budget] (onlyInvariantSpecs modul) []
        else go (allowedStrategies (temporalPortfolio budget)) (onlyInvariantSpecs modul)
               ["ic3-invar excluded: engine not sound for this system"]
    (_, _)
      | Ic3Engine `elem` allowed -> do
          invariantOutcome <- stratRun (ic3Strategy budget) config (onlyInvariantSpecs modul)
          case invariantOutcome of
            Proved -> go (allowedStrategies (temporalPortfolio budget)) (onlyTemporalSpecs modul) []
            Refuted trace -> pure (VerdictFalse trace)
            Inconclusive reason ->
              go (allowedStrategies (temporalPortfolio budget)) (onlyTemporalSpecs modul) ["ic3-invar: " ++ reason]
            Inapplicable reason ->
              go (allowedStrategies (temporalPortfolio budget)) (onlyTemporalSpecs modul) ["ic3-invar n/a: " ++ reason]
      | otherwise ->
          go (allowedStrategies (temporalPortfolio budget)) (onlyTemporalSpecs modul)
             ["ic3-invar excluded: engine not sound for this system"]
  where
    allowedStrategies = filter ((`elem` allowed) . stratEngine)

    go [] _ reasons = pure (VerdictUnknown (intercalate "; " (reverse reasons)))
    go (strategy : rest) activeModule reasons = do
      outcome <- stratRun strategy config activeModule
      case outcome of
        Proved -> pure VerdictTrue
        Refuted trace -> pure (VerdictFalse trace)
        Inconclusive reason -> go rest activeModule ((stratName strategy ++ ": " ++ reason) : reasons)
        Inapplicable reason -> go rest activeModule ((stratName strategy ++ " n/a: " ++ reason) : reasons)

temporalPortfolio :: StrategyBudget -> [Strategy]
temporalPortfolio budget =
  [ ltlIncCoiStrategy
  , bddStrategy
  , bmcStrategy (sbMaxK budget)
  , mathsatStrategy (sbMaxK budget)
  ]

ltlIncCoiStrategy :: Strategy
ltlIncCoiStrategy =
  Strategy "ltl-inc-coi" BmcEngine $ \config modul ->
    if hasCtl modul
      then pure (Inapplicable "incremental COI LTL checking handles LTL specs only")
      else runCheck True True config modul $ \modelPath tracePath ->
        [ readModel modelPath
        , "go_msat"
        , "check_ltlspec_inc_coi -v smt -e smt"
        , dumpTraceXmlCommand tracePath
        , "quit"
        ]

ic3Strategy :: StrategyBudget -> Strategy
ic3Strategy budget =
  Strategy "ic3-invar" Ic3Engine $ \config modul ->
    if allInvar modul
      then runCheckWithTimeout (sbInvariantSeconds budget) True (canRefuteInvariant modul) config modul $ \modelPath tracePath ->
        [ readModel modelPath
        , "go_msat"
        , "check_invar_ic3 -i"
        , dumpTraceXmlCommand tracePath
        , "quit"
        ]
      else pure (Inapplicable "IC3 handles invariant specs only")

bddStrategy :: Strategy
bddStrategy =
  Strategy "bdd" BddEngine $ \config modul ->
    runCheck True True config modul $ \modelPath tracePath ->
      [ readModel modelPath, "go", "check_ctlspec", "check_ltlspec", dumpTraceXmlCommand tracePath, "quit" ]

bmcStrategy :: Int -> Strategy
bmcStrategy k =
  Strategy "bmc" BmcEngine $ \config modul ->
    if hasCtl modul
      then pure (Inapplicable "bounded model checking handles LTL specs only")
      else runCheck False True config modul $ \modelPath tracePath ->
        [ readModel modelPath, "go_bmc", "check_ltlspec_bmc -k " ++ show k, dumpTraceXmlCommand tracePath, "quit" ]

mathsatStrategy :: Int -> Strategy
mathsatStrategy k =
  Strategy "mathsat-bmc" BmcEngine $ \config modul ->
    if hasCtl modul
      then pure (Inapplicable "SMT bounded model checking handles LTL specs only")
      else runCheck False True config modul $ \modelPath tracePath ->
        [ readModel modelPath, "go_msat", "msat_check_ltlspec_bmc -k " ++ show k, dumpTraceXmlCommand tracePath, "quit" ]

-- | Run a command script and classify the result. @canProve@ marks engines
-- that may soundly conclude True (complete ones); bounded engines never do.
runCheck :: Bool -> Bool -> NuXmvConfig -> SmvModule -> (FilePath -> FilePath -> [String]) -> ToolM Outcome
runCheck =
  runCheckWithTimeout Nothing

runCheckWithTimeout :: Maybe Int -> Bool -> Bool -> NuXmvConfig -> SmvModule -> (FilePath -> FilePath -> [String]) -> ToolM Outcome
runCheckWithTimeout timeoutSeconds canProve canRefute config modul build = do
  (code, output, trace) <- runNuXmvScriptWithTimeout timeoutSeconds config modul build
  let verdicts = confirmedVerdicts (lines output)
      expected = length (smSpecs modul)
      provedCount = length (filter (== NuXmvSpecTrue) verdicts)
  pure $ case code of
    ExitFailure 124 -> Inconclusive "timed out"
    ExitFailure _ -> Inconclusive "nuXmv exited with an error"
    ExitSuccess
      | NuXmvSpecFalse `elem` verdicts && canRefute -> Refuted trace
      | NuXmvSpecFalse `elem` verdicts -> Inconclusive "proof-only invariant produced a counterexample"
      | canProve && expected > 0 && provedCount >= expected -> Proved
      | otherwise -> Inconclusive "no definitive verdict (no counterexample found)"

readModel :: FilePath -> String
readModel path = "read_model -i " ++ quoteNuXmvPath path

hasCtl :: SmvModule -> Bool
hasCtl modul = any ((== SmvCtlSpec) . ssKind) (smSpecs modul)

allInvar :: SmvModule -> Bool
allInvar modul =
  not (null (smSpecs modul)) && all isInvarSpec (smSpecs modul)

isInvarSpec :: SmvSpec -> Bool
isInvarSpec spec = ssKind spec `elem` [SmvInvarSpec, SmvInvarProofSpec]

canRefuteInvariant :: SmvModule -> Bool
canRefuteInvariant modul =
  any ((== SmvInvarSpec) . ssKind) (smSpecs modul)

invariantSpecs :: SmvModule -> [SmvSpec]
invariantSpecs modul = filter isInvarSpec (smSpecs modul)

temporalSpecs :: SmvModule -> [SmvSpec]
temporalSpecs modul = filter (not . isInvarSpec) (smSpecs modul)

onlyInvariantSpecs :: SmvModule -> SmvModule
onlyInvariantSpecs modul = modul { smSpecs = invariantSpecs modul }

onlyTemporalSpecs :: SmvModule -> SmvModule
onlyTemporalSpecs modul = modul { smSpecs = temporalSpecs modul }
