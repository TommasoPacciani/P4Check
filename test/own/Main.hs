-- | @e2e-own@: our own hand-written P4 + STF fixtures, run concretely through
-- the @src2@ pipeline. Unlike @e2e-p4c@ (which mines the p4c reference corpus),
-- this suite is fully under our control: every @.p4@ under @test/own/fixtures@
-- with a sibling @.stf@ is parsed, elaborated, and replayed, and its outputs are
-- matched against the @.stf@ expectations. It exists to cover behaviours the
-- reference corpus exercises thinly or not at all (e.g. @for@-@in@ loops).
module Main (main) where

import Control.Monad (filterM)
import Data.List (intercalate, sort)
import System.Directory (doesFileExist, getCurrentDirectory, listDirectory)
import System.FilePath ((<.>), (</>), dropExtension, takeExtension, takeFileName)
import Test.Tasty
import Test.Tasty.HUnit

import qualified Surface.Parser as Parser
import Driver (elaborateP4)
import STF.Parser (parseStfFilePretty)
import STF.Run (runStf, stfReplayRung, checkStf, stfUnsupported, StfVerdict(..))

-- | The self-contained P4 include directory (resolved relative to the project
-- root, which is @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

-- | Where our own fixtures live, relative to the project root.
fixturesDir :: FilePath
fixturesDir = "test" </> "own" </> "fixtures"

main :: IO ()
main = do
  root <- getCurrentDirectory
  let dir = root </> fixturesDir
  entries <- listDirectory dir
  let p4s = sort (filter ((== ".p4") . takeExtension) entries)
  cases <- filterM (\f -> doesFileExist (dir </> dropExtension f <.> "stf")) p4s
  defaultMain $ testGroup "p4-own"
    [ testGroup "run" (map (runCase dir) cases) ]

-- | Parse, elaborate, and replay one fixture's sibling @.stf@, matching outputs.
-- Every failure mode is surfaced red (never a silent skip), mirroring the
-- @e2e-p4c@ run stage.
runCase :: FilePath -> FilePath -> TestTree
runCase dir f = testCase (takeFileName f) $ do
  let file = dir </> f
  pr <- Parser.parseP4File [] [includeDir] file
  case pr of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> case elaborateP4 prog of
      Left err -> assertFailure ("elaborate failed: " ++ show err)
      Right _  -> do
        sr <- parseStfFilePretty (dropExtension file <.> "stf")
        case sr of
          Left e    -> assertFailure ("stf parse failed:\n" ++ e)
          Right stf -> case stfUnsupported stf of
            rs@(_:_) -> assertFailure ("run unsupported: " ++ intercalate ", " rs)
            []       -> case stfReplayRung (Just file) prog >>= \rc -> runStf rc prog stf of
              Left runErr          -> assertFailure ("run dispatch failed: " ++ show runErr)
              Right (Left evalErr) -> assertFailure ("run eval error: " ++ show evalErr)
              Right (Right outs)   -> case checkStf stf outs of
                StfPass      -> pure ()
                StfFail msgs -> assertFailure (unlines msgs)
