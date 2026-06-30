-- | @e2e-p4c@: run the new @src2@ pipeline over the p4c reference corpus.
--
-- Four stage groups, with directory-derived expectations (see "Corpus"):
--
--   * @parse@     — every positive program must preprocess+parse.
--   * @elaborate@ — every positive program must elaborate (non-v1model arches
--                   go red on 'Driver.UnsupportedArch'; that red is the signal).
--   * @reject@    — every @*_errors@ program must be rejected at parse or
--                   elaborate.
--   * @run@       — every positive program with a sibling @.stf@ replays it
--                   concretely and matches the expected outputs. A directive (or
--                   input) we do not yet model goes red as @run unsupported@;
--                   that red is the signal, not a masked skip.
--
-- Reds are expected and informative; nothing is masked.
module Main (main) where

import Data.List (intercalate)
import System.FilePath (dropExtension, (<.>))
import Test.Tasty
import Test.Tasty.HUnit

import Corpus (Case(..), Expect(..), ensureCorpus, discover)
import qualified Surface.Parser as Parser
import Driver (elaborateP4)
import STF.Parser (parseStfFilePretty)
import STF.Run (runStf, stfReplayRung, checkStf, stfUnsupported, StfVerdict(..))

-- | The self-contained P4 include directory copied under @src2@ (resolved
-- relative to the project root, which is @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

main :: IO ()
main = do
  testdata <- ensureCorpus
  cases <- discover testdata
  let positives = filter ((== ExpectOk) . caseExpect) cases
      negatives = filter ((== ExpectReject) . caseExpect) cases
  defaultMain $ testGroup "p4c-corpus"
    [ testGroup "parse"     (map parseCase positives)
    , testGroup "elaborate" (map elaborateCase positives)
    , testGroup "reject"    (map rejectCase negatives)
    , testGroup "run"       (map runCase (filter caseHasStf positives))
    ]

parseCase :: Case -> TestTree
parseCase c = testCase (caseName c) $ do
  r <- Parser.parseP4File [] [includeDir] (caseFile c)
  case r of
    Right _ -> pure ()
    Left e  -> assertFailure ("parse failed:\n" ++ e)

elaborateCase :: Case -> TestTree
elaborateCase c = testCase (caseName c) $ do
  r <- Parser.parseP4File [] [includeDir] (caseFile c)
  case r of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> case elaborateP4 prog of
      Right _  -> pure ()
      Left err -> assertFailure ("elaborate failed: " ++ show err)

rejectCase :: Case -> TestTree
rejectCase c = testCase (caseName c) $ do
  r <- Parser.parseP4File [] [includeDir] (caseFile c)
  case r of
    Left _     -> pure ()                 -- rejected at parse
    Right prog -> case elaborateP4 prog of
      Left _  -> pure ()                  -- rejected at elaborate
      Right _ -> assertFailure "expected rejection, but parse+elaborate succeeded"

-- | Replay a program's sibling @.stf@ concretely and match the outputs. A
-- directive or input we do not model yet is surfaced red as @run unsupported@
-- (never a silent skip); parse/elaboration/eval failures and output mismatches
-- are likewise red.
runCase :: Case -> TestTree
runCase c = testCase (caseName c) $ do
  pr <- Parser.parseP4File [] [includeDir] (caseFile c)
  case pr of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> do
      sr <- parseStfFilePretty (dropExtension (caseFile c) <.> "stf")
      case sr of
        Left e    -> assertFailure ("stf parse failed:\n" ++ e)
        Right stf -> case stfUnsupported stf of
          rs@(_:_) -> assertFailure ("run unsupported: " ++ intercalate ", " rs)
          []       -> case stfReplayRung (Just (caseFile c)) prog >>= \rc -> runStf rc prog stf of
            Left runErr          -> assertFailure ("run dispatch failed: " ++ show runErr)
            Right (Left evalErr) -> assertFailure ("run eval error: " ++ show evalErr)
            Right (Right outs)   -> case checkStf stf outs of
              StfPass      -> pure ()
              StfFail msgs -> assertFailure (unlines msgs)
