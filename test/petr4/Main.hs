{-# LANGUAGE GHC2024 #-}

-- | @e2e-petr4@: the vendored Petr4 checker corpus, checked with the native
-- src2 parser, elaborator, and STF interpreter.
module Main (main) where

import Control.Monad (filterM)
import Data.List (intercalate, sort)
import System.Directory (doesFileExist, getCurrentDirectory, listDirectory)
import System.FilePath ((<.>), (</>), dropExtension, takeDirectory, takeExtension, takeFileName)
import Test.Tasty
import Test.Tasty.HUnit

import Driver (elaborateP4)
import qualified Surface.Parser as Parser
import STF.Parser (parseStfFilePretty)
import STF.Run (StfVerdict(..), checkStf, runStf, stfReplayRung, stfUnsupported)

includeDir :: FilePath
includeDir = "src2" </> "P4" </> "p4_include"

fixturesDir :: FilePath
fixturesDir = "test" </> "petr4" </> "fixtures"

main :: IO ()
main = do
  root <- getCurrentDirectory
  let goodDir = root </> fixturesDir </> "good"
      badDir = root </> fixturesDir </> "bad"
      discover dir = do
        entries <- listDirectory dir
        pure $ sort (filter ((== ".p4") . takeExtension) entries)
      parseCase dir f = do
        Parser.parseP4File [] [takeDirectory (dir </> f), includeDir] (dir </> f)
      assertParses dir f = testCase (takeFileName f) $ do
        parsed <- parseCase dir f
        case parsed of
          Left err -> assertFailure ("parse failed:\n" ++ err)
          Right _  -> pure ()
      assertElaborates dir f = testCase (takeFileName f) $ do
        parsed <- parseCase dir f
        case parsed of
          Left err -> assertFailure ("parse failed:\n" ++ err)
          Right program -> case elaborateP4 program of
            Left err -> assertFailure ("elaborate failed: " ++ show err)
            Right _  -> pure ()
      assertRejects f = testCase (takeFileName f) $ do
        parsed <- parseCase badDir f
        case parsed of
          Left _ -> pure ()
          Right program -> case elaborateP4 program of
            Left _  -> pure ()
            Right _ -> assertFailure "expected rejection, but parse+elaborate succeeded"
      assertRuns f = testCase (takeFileName f) $ do
        let p4File = goodDir </> f
            stfFile = dropExtension p4File <.> "stf"
        parsed <- parseCase goodDir f
        case parsed of
          Left err -> assertFailure ("parse failed:\n" ++ err)
          Right program -> do
            stfResult <- parseStfFilePretty stfFile
            case stfResult of
              Left err -> assertFailure ("stf parse failed:\n" ++ err)
              Right stf -> case stfUnsupported stf of
                unsupported@(_:_) -> assertFailure ("run unsupported: " ++ intercalate ", " unsupported)
                [] -> case stfReplayRung (Just stfFile) program >>= \rc -> runStf rc program stf of
                  Left err          -> assertFailure ("run dispatch failed: " ++ show err)
                  Right (Left err)  -> assertFailure ("run eval error: " ++ show err)
                  Right (Right out) -> case checkStf stf out of
                    StfPass      -> pure ()
                    StfFail msgs -> assertFailure (unlines msgs)
  good <- discover goodDir
  bad <- discover badDir
  runGood <- filterM (doesFileExist . (goodDir </>) . (<.> "stf") . dropExtension) good
  defaultMain $ testGroup "petr4-corpus"
    [ testGroup "parse" (map (assertParses goodDir) good)
    , testGroup "elaborate" (map (assertElaborates goodDir) good)
    , testGroup "run" (map assertRuns runGood)
    , testGroup "reject" (map assertRejects bad)
    ]
