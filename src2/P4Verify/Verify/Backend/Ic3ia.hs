{-# LANGUAGE GHC2024 #-}

-- | The IC3ia 'Backend': a bit-precise BV+array /liveness/ engine. It lowers the
-- LTL obligation to VMT ("Verify.Solver.Vmt") and hands the property to IC3ia
-- /natively/ (@:ltl-property@), run in @-live-klive-only 1@ mode.
--
-- Why k-liveness only: IC3ia's default\/ranking liveness refinement is
-- rational-arithmetic (LIA\/LRA) and segfaults on bit-vector rank terms
-- (@RankRel::update_delta@). k-liveness uses no ranking refinement, so it works
-- over any MathSAT theory — bit-vectors and arrays included — and both proves
-- (@safe@) and refutes (@unsafe@, with a lasso witness). Over a finite (BV)
-- domain a ranking argument degenerates into bounding the step count, which is
-- exactly what k-liveness does; the only cost is a depth ceiling that does not
-- bite fairness\/event-driven response properties (the P4 shape). See
-- @sessions\/portfolio-solving\/findings-liveness.md@.
--
-- Soundness: @safe@ is a sound proof (a k-liveness bound plus an inductive
-- certificate) and @unsafe@ a sound refutation (a real fair lasso), for both
-- system classes; the depth ceiling is a completeness\/timeout limit only. Hence
-- 'Soundness' @(const True) True@.
module Verify.Backend.Ic3ia
  ( Ic3iaBackend(..)
  , ic3iaSpec
  , decodeIc3ia
  ) where

import Data.Char (toLower)
import Data.List.NonEmpty (NonEmpty(..))
import System.Exit (ExitCode(..))

import Verify.Solver.Backend
import Verify.Solver.Tool
import Verify.Solver.Vmt (encodeVmt)

data Ic3iaBackend = Ic3iaBackend

instance Backend Ic3iaBackend where
  backendName _ = "ic3ia"
  -- MathSAT IC3+IA (k-liveness in -live-klive-only): finite-state, pure BV+array,
  -- any fragment (full LTL via the VMT :ltl-property).
  backendCapable _ c = ocState c == FiniteState && ocTheory c == PureBVArray
  backendCost _ _ = 30
  backendSound _ = Soundness (== FiniteState) True
  backendSolve _ obl = case encodeVmt obl of
    Left err  -> pure (Indeterminate ("ic3ia encode: " <> err))
    Right vmt -> do
      tool <- resolveTool ic3iaSpec
      let inv =
            Invocation
              { invFiles    = [("obl.vmt", const vmt)]
              , invArgs     = \scratch -> ["-live-klive-only", "1", "-w", scratch "obl.vmt"]
              , invStdin    = Nothing
              , invTimeout  = bSeconds (obBudget obl)
              , invArtifact = Nothing
              }
      decodeIc3ia <$> runTool tool inv

-- | IC3ia prints @safe@ \/ @unsafe@ \/ @unknown@ as its final verdict token (with
-- @-w@ a @counterexample@ lasso block precedes @unsafe@; the @unsafe@ token is
-- still emitted). A @timeout@ exit (124) is reported as such. Scan word-by-word.
-- The witness lasso is currently not decoded ('Fails' 'Nothing'); that is still a
-- sound refutation (slice 3 will parse the @;; step@\/@;; loopback@ trace).
decodeIc3ia :: RawRun -> SolverOutcome
decodeIc3ia raw =
  case rrExit raw of
    ExitFailure 124 -> Indeterminate "ic3ia: timeout"
    _ -> scan (words (rrStdout raw <> " " <> rrStderr raw))
  where
    scan [] =
      Indeterminate ("ic3ia: unrecognized output: " <> take 200 (rrStdout raw <> rrStderr raw))
    scan (w : ws) = case map toLower w of
      "safe"    -> Holds
      "unsafe"  -> Fails Nothing
      "unknown" -> Indeterminate "ic3ia: unknown"
      _         -> scan ws

-- | IC3ia is resolved from @PATH@\/override, or provisioned by building it from
-- the pinned upstream source tarball against the pinned MathSAT release
-- ('BuildFromArchive'): the build step fetches\/verifies MathSAT, then
-- @cmake@-builds ic3ia against it. MathSAT is linked statically (the binary
-- needs only the system @libgmp@), so the result is a standalone 'Native'
-- executable — no @LD_LIBRARY_PATH@ wrapper. Absent and unprovisioned is a loud
-- failure, never a silent fallback. No version gate: IC3ia has no @--version@
-- banner.
ic3iaSpec :: ToolSpec
ic3iaSpec =
  ToolSpec
    { tsKey = Ic3ia
    , tsBinaries = "ic3ia" :| []
    , tsVersionArgs = []
    , tsParseVersion = const Nothing
    , tsMinVersion = Nothing
    , tsProvision =
        Just
          ( BuildFromArchive
              "https://es-static.fbk.eu/people/griggio/ic3ia/ic3ia-25.09.tar.gz"
              "60e43891cb78139321513550fd1b3eb1b6196cd93cf81b7b59ea2d4e4a3e0cd7"
              TarGz
              (BuildStep "sh" ["-c", buildScript] :| [])
              "src/build/ic3ia"
          )
    }
  where
    buildScript =
      unwords
        [ "set -e;"
        , "curl -fL --retry 3 -o mathsat.tar.gz"
        , "https://mathsat.fbk.eu/release/mathsat-5.6.17-linux-x86_64.tar.gz;"
        , "echo \"2929d28de740e1247fb900e273399c4b8d7726d24e01598d9b70a64a38f14b3b  mathsat.tar.gz\""
        , "| sha256sum -c -;"
        , "tar -xzf mathsat.tar.gz;"
        , "cmake -S . -B build -DMATHSAT_DIR=\"$PWD/mathsat-5.6.17-linux-x86_64\" -DCMAKE_BUILD_TYPE=Release;"
        , "cmake --build build -j"
        ]
