-- | @symbolic-p4c@: symbolic-inclusion ("containment") over the same dataset as
-- the @e2e-p4c@ @run@ stage (@filter caseHasStf positives@). For each program
-- the control plane is abstracted (STF table entries are NOT used) and the
-- program is run symbolically; the STF reference output must be INCLUDED in the
-- behaviours the model admits.
--
-- Each control-plane model is its OWN top-level group, so each program yields
-- two independent results:
--
--   * @symbolic-table@   — the abstract action model (any declared action, fresh data).
--   * @symbolic-entries@ — the bounded-symbolic-entries model.
--
-- @Excluded@ (the model cannot reproduce the reference output) and setup errors
-- are red; that red is the signal, not a masked skip.
module Main (main) where

import Data.List (intercalate)
import Grisette.Unified (EvalModeTag(..))
import System.FilePath (dropExtension, (<.>))
import Test.Tasty
import Test.Tasty.HUnit

import Corpus (Case(..), Expect(..), ensureCorpus, discover)
import qualified Surface.Parser as Parser
import STF.Parser (parseStfFilePretty)
import STF.Run (stfUnsupported)
import STF.SymbolicRun (checkInclusionUnder, PassResult(..), CPInputModel(..), ActionLifetime(..))

-- | The self-contained P4 include directory copied under @src2@ (resolved
-- relative to the project root, which is @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

main :: IO ()
main = do
  testdata <- ensureCorpus
  cases <- discover testdata
  let positives = filter ((== ExpectOk) . caseExpect) cases
      stfCases  = filter caseHasStf positives
  defaultMain $ testGroup "symbolic-p4c"
    [ testGroup "symbolic-table"   (map (inclusionCase (CPByActions Fixed)) stfCases)
    , testGroup "symbolic-entries" (map (inclusionCase CPByEntries) stfCases)
    ]

-- | One program under one control-plane model. Parse/stf/unsupported failures
-- are red (same plumbing as @e2e-p4c@'s @runCase@); @Excluded@ and setup errors
-- are red too.
inclusionCase :: CPInputModel 'S -> Case -> TestTree
inclusionCase model c = testCase (caseName c) $ do
  pr <- Parser.parseP4File [] [includeDir] (caseFile c)
  case pr of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> do
      sr <- parseStfFilePretty (dropExtension (caseFile c) <.> "stf")
      case sr of
        Left e    -> assertFailure ("stf parse failed:\n" ++ e)
        Right stf -> case stfUnsupported stf of
          rs@(_:_) -> assertFailure ("inclusion unsupported: " ++ intercalate ", " rs)
          []       -> do
            r <- checkInclusionUnder model prog stf
            case r of
              Included      -> pure ()
              Excluded      -> assertFailure "not included: symbolic model does not admit the STF reference output"
              PassError msg -> assertFailure ("inclusion error: " ++ msg)
