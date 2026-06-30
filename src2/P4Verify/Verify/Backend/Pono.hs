{-# LANGUAGE GHC2024 #-}

-- | The Pono BTOR2 'Backend'. It accepts any LTL obligation and lowers it to
-- BTOR2 ("Verify.Solver.Btor2"). A property in the safety fragment takes the
-- fast path: a single @bad@ node checked by Pono's @ic3sa@ engine (IC3 with
-- syntax-guided abstraction), where @unsat@\/@safe@ (the @bad@ node is
-- unreachable) decodes to 'Holds' and @sat@\/@unsafe@ to 'Fails'. Anything else
-- routes through the general automaton product: the negation GBA
-- ('Verify.Buchi.ltlNegationGba') is composed with the system and its
-- generalized-Büchi acceptance is checked as a @justice@ property under Pono's
-- liveness-to-safety reduction (@l2s@). There @sat@ (a fair lasso) refutes and
-- @unsat@ proves — the same decoder serves both, since a justice witness is a
-- liveness violation.
--
-- Pono is provisioned from a pinned commit and built from source with its
-- default Bitwuzla backend (BSD; no MathSAT, hence no interpolation engines —
-- @ic3sa@ proves with a single SMT solver and handles arrays, which is exactly
-- the register-bank fragment we target).
module Verify.Backend.Pono
  ( PonoBackend(..)
  , ponoSpec
  , decodePono
  ) where

import Data.Char (toLower)
import Data.List.NonEmpty (NonEmpty(..))

import Verify.Buchi (ltlNegationGba)
import Verify.Solver.Backend
import Verify.Solver.Btor2 (encodeBtor2, encodeBtor2Gba)
import Verify.Solver.Safety (safetyInvariant)
import Verify.Solver.Tool

data PonoBackend = PonoBackend

instance Backend PonoBackend where
  backendName _ = "pono"
  -- Bit-level (Bitwuzla): finite-state, pure BV+array only. Handles every
  -- fragment (safety fast-path; GBA + l2s for the rest), but the encoders
  -- return Left on an Int lane/toint anyway.
  backendCapable _ c = ocState c == FiniteState && ocTheory c == PureBVArray
  backendCost _ c = case ocFragment c of Invariant -> 10; _ -> 40
  backendSound _ = Soundness (== FiniteState) True
  backendSolve _ obl = run $ case safetyInvariant (obSpec obl) of
    Just good -> encodeBtor2 good obl
    Nothing   -> encodeBtor2Gba (ltlNegationGba (obSpec obl)) obl
    where
      run = \case
        Left err  -> pure (Indeterminate ("pono encode: " <> err))
        Right inv -> do
          tool <- resolveTool ponoSpec
          decodePono <$> runTool tool inv

-- | Pono reports the BTOR2 verdict as @unsat@\/@sat@ (and, in some builds,
-- @safe@\/@unsafe@). @bad@ unreachable ⇒ property holds. Scan word-by-word so
-- @unsat@ is matched before its @sat@ substring.
decodePono :: RawRun -> SolverOutcome
decodePono raw = scan (words (rrStdout raw <> " " <> rrStderr raw))
  where
    scan [] = Indeterminate ("pono: unrecognized output: " <> take 200 (rrStdout raw <> rrStderr raw))
    scan (w : ws) = case map toLower w of
      "unsat"   -> Holds
      "safe"    -> Holds
      "sat"     -> Fails Nothing
      "unsafe"  -> Fails Nothing
      "unknown" -> Indeterminate "pono: unknown"
      _         -> scan ws

-- | Pono, resolved from @PATH@ or, when absent, run from the maintained,
-- digest-pinned @ghcr.io\/stanford-centaur\/pono@ container image (built from
-- @main@ with its default Bitwuzla backend and a static binary). Running the
-- published image keeps the install fully automated — no source build, no host
-- prerequisites beyond @docker@ — and 'provisionContainer' fails loud if docker
-- is unusable. No version gate: Pono's @--version@ is not relied upon.
ponoSpec :: ToolSpec
ponoSpec =
  ToolSpec
    { tsKey = Pono
    , tsBinaries = "pono" :| []
    , tsVersionArgs = ["--version"]
    , tsParseVersion = parseFirstVersion
    , tsMinVersion = Nothing
    , tsProvision =
        Just
          ( ContainerImage
              "ghcr.io/stanford-centaur/pono"
              "sha256:5981a091bb2e37ae7485914c1a6964ac89421421658d700fe3205a17cd219979"
              "/usr/local/bin/pono"
          )
    }
