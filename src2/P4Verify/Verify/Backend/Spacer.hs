{-# LANGUAGE GHC2024 #-}

-- | The z3\/Spacer CHC 'Backend'. It accepts safety obligations (see
-- "Verify.Solver.Safety"), lowers them to an SMT-LIB @HORN@ problem
-- ("Verify.Solver.Chc"), and runs z3 once. @sat@ (an inductive invariant exists)
-- decodes to 'Holds'; @unsat@ (none exists, the bad state is reachable) to
-- 'Fails'. z3 is resolved from PATH (>= 4.12) or provisioned from a pinned,
-- checksum-verified release archive.
module Verify.Backend.Spacer
  ( SpacerBackend(..)
  , spacerSpec
  ) where

import Data.List.NonEmpty (NonEmpty(..))
import Data.Maybe (listToMaybe)

import Verify.Solver.Backend
import Verify.Solver.Chc (encodeChc)
import Verify.Solver.Safety (safetyInvariant)
import Verify.Solver.Tool

data SpacerBackend = SpacerBackend

instance Backend SpacerBackend where
  backendName _ = "spacer"
  -- CHC/PDR over SMT, invariant fragment only. Although z3/Spacer itself decides
  -- LIA, our CHC encoder ("Verify.Solver.SmtLib") is bit-vector + array only and
  -- rejects an @SmvInteger@ lane, so capability is gated to 'PureBVArray'.
  backendCapable _ c = ocFragment c == Invariant && ocTheory c == PureBVArray
  backendCost _ _ = 20
  backendSound _ = Soundness (const True) True
  backendSolve _ obl =
    case safetyInvariant (obSpec obl) of
      Nothing -> pure (Indeterminate "spacer: property is not in the safety fragment")
      Just good ->
        case encodeChc good obl of
          Left err -> pure (Indeterminate ("spacer encode: " <> err))
          Right inv -> do
            tool <- resolveTool spacerSpec
            decodeSpacer <$> runTool tool inv

-- | @sat@ = the relation @Inv@ has a model = an inductive invariant exists =
-- property holds. @unsat@ = no invariant = bad reachable = property fails.
decodeSpacer :: RawRun -> SolverOutcome
decodeSpacer raw =
  case listToMaybe (words (rrStdout raw)) of
    Just "sat"     -> Holds
    Just "unsat"   -> Fails Nothing
    Just "unknown" -> Indeterminate "z3/spacer: unknown"
    _              -> Indeterminate ("z3/spacer: unrecognized output: " <> take 200 (rrStdout raw <> rrStderr raw))

-- | z3 >= 4.12, resolved from PATH or fetched (pinned tag + sha256) from the
-- Z3Prover GitHub release. The binary lives at @bin/z3@ inside the archive.
spacerSpec :: ToolSpec
spacerSpec =
  ToolSpec
    { tsKey = Z3
    , tsBinaries = "z3" :| []
    , tsVersionArgs = ["--version"]
    , tsParseVersion = parseFirstVersion
    , tsMinVersion = Just (Version [4, 12])
    , tsProvision =
        Just
          ( FetchArchive
              "https://github.com/Z3Prover/z3/releases/download/z3-4.16.0/z3-4.16.0-x64-glibc-2.39.zip"
              "7288c49a5bd6dbafd7b0b0d1f65956b91672da24b08f09242919af159be3418e"
              Zip
              "z3-4.16.0-x64-glibc-2.39/bin/z3"
          )
    }
