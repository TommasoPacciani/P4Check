{-# LANGUAGE GHC2024 #-}

-- | @e2e-real@: replay p4testgen-generated STF over the in-tree real-world
-- corpus through the @src2@ evaluator. p4testgen is the concrete oracle.
--
-- Two stage groups:
--
--   * @run-testgen@ — one test per cached @.testgen.stf@: parse the program,
--     replay the trace, and match p4testgen's expected packets. A directive we
--     do not model goes red as @run unsupported@; parse\/eval failures and
--     output mismatches are likewise red. Nothing is masked.
--   * @generate@    — one node per program that yielded no STFs: a
--     @SkipMarker@ (p4testgen genuinely has no oracle, e.g. Tofino) passes with
--     the reason in its name; a @GenFailed@ (a fresh failure this run, e.g.
--     docker missing) is red. Every gap is therefore visible.
--
-- The testgen STFs are ensured once and cached under @.cache/real-testgen@; the
-- first run generates them via docker, every later run reuses the cache.
module Main (main) where

import Data.List (intercalate)
import System.FilePath (takeFileName)
import Test.Tasty
import Test.Tasty.HUnit

import RealCorpus
  ( RealCase(..), SkipReason(..), defaultGenConfig, discover, ensureTestgen )
import qualified Surface.Parser as Parser
import STF.Parser (parseStfFilePretty)
import STF.Run (runStf, stfReplayRung, checkStf, stfUnsupported, StfVerdict(..))

main :: IO ()
main = do
  cases <- discover
  -- Ensure once, sequentially (docker is the bottleneck), collecting per-program
  -- STFs (or the reason there are none).
  prepared <- mapM (\rc -> (,) rc <$> ensureTestgen defaultGenConfig rc) cases
  defaultMain $ testGroup "real-corpus"
    [ testGroup "run-testgen"
        [ replayCase rc stf | (rc, Right stfs) <- prepared, stf <- stfs ]
    , testGroup "generate"
        [ skipCase rc reason | (rc, Left reason) <- prepared ]
    ]

-- | Parse the program, replay one testgen STF, match p4testgen's expectations.
replayCase :: RealCase -> FilePath -> TestTree
replayCase rc stf = testCase (rcId rc ++ "/" ++ takeFileName stf) $ do
  pr <- Parser.parseP4File [] (rcIncludeDirs rc) (rcEntry rc)
  case pr of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> do
      sr <- parseStfFilePretty stf
      case sr of
        Left e    -> assertFailure ("stf parse failed:\n" ++ e)
        Right s   -> case stfUnsupported s of
          rs@(_:_) -> assertFailure ("run unsupported: " ++ intercalate ", " rs)
          []       -> case stfReplayRung (Just stf) prog >>= \rch -> runStf rch prog s of
            Left runErr          -> assertFailure ("run dispatch failed: " ++ show runErr)
            Right (Left evalErr) -> assertFailure ("run eval error: " ++ show evalErr)
            Right (Right run)    -> case checkStf s run of
              StfPass      -> pure ()
              StfFail msgs -> assertFailure (unlines msgs)

-- | A program that produced no STFs. A known negative cache passes with its
-- reason visible in the name; a fresh failure is red.
skipCase :: RealCase -> SkipReason -> TestTree
skipCase rc reason = case reason of
  SkipMarker msg ->
    testCase (rcId rc ++ " [no oracle: " ++ firstLine msg ++ "]") (pure ())
  GenFailed msg ->
    testCase (rcId rc) (assertFailure ("testgen generation failed: " ++ msg))
  where
    firstLine = takeWhile (/= '\n')
