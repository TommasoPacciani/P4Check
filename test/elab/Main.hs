-- | @elab-tests@: elaboration-shape assertions on the production
-- (@Surface.Parser@ → @elaborateP4@) path. Unlike @preserve@ / @e2e-own@ (which
-- replay an @.stf@ end to end) this suite stops at elaboration and checks only
-- the /shape/ of the result: a program either elaborates ('ok') or is rejected
-- with a specific 'TypeError' constructor. It is the home for typing-rule and
-- instantiation-checking regressions (arity, @optional §6.8.1, …).
--
-- Each @.p4@ under @test/elab/fixtures@ has a sibling @.expected@ whose first
-- token is either @ok@ or the name of the expected 'TypeError' constructor
-- (e.g. @ArgCountMismatch@, @MissingArg@, @OptionalArgNonTrailing@).
module Main (main) where

import Control.Monad (filterM)
import Data.Char (isSpace)
import Data.List (sort)
import System.Directory (doesFileExist, getCurrentDirectory, listDirectory)
import System.FilePath ((<.>), (</>), dropExtension, takeExtension, takeFileName)
import Test.Tasty
import Test.Tasty.HUnit

import qualified Surface.Parser as Parser
import Driver (elaborateP4, RunP4Error(..))
import Elaborate (TypeError)

-- | The self-contained P4 include directory (resolved relative to the project
-- root, which is @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

fixturesDir :: FilePath
fixturesDir = "test" </> "elab" </> "fixtures"

main :: IO ()
main = do
  root <- getCurrentDirectory
  let dir = root </> fixturesDir
  entries <- listDirectory dir
  let p4s = sort (filter ((== ".p4") . takeExtension) entries)
  cases <- filterM (\f -> doesFileExist (dir </> dropExtension f <.> "expected")) p4s
  defaultMain $ testGroup "p4-elab" (map (elabCase dir) cases)

-- | Parse + elaborate one fixture and match the outcome against its sibling
-- @.expected@ tag. Every failure mode is surfaced red (never a silent skip).
elabCase :: FilePath -> FilePath -> TestTree
elabCase dir f = testCase (takeFileName f) $ do
  let file = dir </> f
  expected <- takeWhile (not . isSpace) <$> readFile (dropExtension file <.> "expected")
  -- @tna.p4@/@t2na.p4@ select their device spec on @__TARGET_TOFINO__@; defining
  -- it (tofino1) is inert for the non-Tofino fixtures, which never read it.
  pr <- Parser.parseP4File [("__TARGET_TOFINO__", Just "1")] [includeDir] file
  case pr of
    Left e     -> assertFailure ("parse failed:\n" ++ e)
    Right prog -> case elaborateP4 prog of
      Right _
        | expected == "ok" -> pure ()
        | otherwise        -> assertFailure ("elaborated, but expected error " ++ expected)
      Left (ElabError te)
        | expected == ctorOf te -> pure ()
        | otherwise -> assertFailure ("expected " ++ expected ++ ", got TypeError " ++ show te)
      Left other -> assertFailure
        ("expected " ++ expected ++ ", got non-elaboration error: " ++ show other)
  where
    -- The 'TypeError' constructor name (its 'Show' is constructor-headed).
    ctorOf :: TypeError -> String
    ctorOf = takeWhile (not . isSpace) . show
