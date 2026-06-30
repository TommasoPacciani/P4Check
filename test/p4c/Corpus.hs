{-# LANGUAGE LambdaCase #-}

-- | p4c test-corpus acquisition and classification for the @e2e-p4c@ suite.
--
-- The corpus is the p4lang/p4c reference compiler's @testdata/@, pinned to the
-- latest stable release tag and fetched once into @<root>/.cache/p4c@
-- (clone-once-reuse). Classification is purely structural: the directory a
-- program lives in IS the oracle (a program under an @*_errors@ directory must
-- be rejected; a program under a samples directory must parse and elaborate;
-- a sibling @.stf@ marks a runtime test). Nothing is hand-maintained.
module Corpus
  ( Expect(..)
  , Case(..)
  , ensureCorpus
  , discover
  ) where

import Control.Monad (unless)
import System.Directory
  ( createDirectoryIfMissing, doesDirectoryExist, doesFileExist
  , getCurrentDirectory, listDirectory, removePathForcibly )
import System.Exit (ExitCode(..))
import System.FilePath ((</>), (<.>), dropExtension, takeExtension, takeFileName)
import System.Process (CreateProcess(cwd), proc, readCreateProcessWithExitCode)

-- | Pinned p4c reference: latest stable release v1.2.5.13.
p4cRepo :: String
p4cRepo = "https://github.com/p4lang/p4c.git"

p4cTag :: String
p4cTag = "v1.2.5.13"

p4cCommit :: String
p4cCommit = "cfa6d2b4f0a4b7161008b33a8eabbfa37a2fd4f5"

-- | The only checkout we need (positives + negatives + their data all live
-- under @testdata/@).
p4cSparsePaths :: [FilePath]
p4cSparsePaths = ["testdata"]

-- | What the corpus layout says must happen to a program: a samples program
-- must parse+elaborate; an @*_errors@ program must be rejected.
data Expect = ExpectOk | ExpectReject
  deriving (Eq, Show)

-- | One discovered corpus program.
data Case = Case
  { caseFile   :: FilePath  -- ^ absolute path to the @.p4@
  , caseName   :: String    -- ^ stable test name (@<dir>/<file>@)
  , caseExpect :: Expect
  , caseHasStf :: Bool       -- ^ a sibling @.stf@ exists (runtime test; run stage is a later slice)
  }
  deriving (Show)

-- | Ensure the pinned corpus is present at @<cwd>/.cache/p4c@ and return its
-- @testdata@ directory. Clone-once-reuse: a checkout whose HEAD already matches
-- the pin is left untouched; anything else is wiped and re-fetched (sparse,
-- shallow). @cabal test@ runs with the project root as the working directory, so
-- 'getCurrentDirectory' is the root.
ensureCorpus :: IO FilePath
ensureCorpus = do
  root <- getCurrentDirectory
  let p4cDir = root </> ".cache" </> "p4c"
  valid <- validCorpus p4cDir
  unless valid (cloneCorpus p4cDir)
  pure (p4cDir </> "testdata")

-- | A checkout is valid iff its HEAD is the pinned commit and @testdata@ exists.
validCorpus :: FilePath -> IO Bool
validCorpus p4cDir = do
  exists <- doesDirectoryExist (p4cDir </> "testdata" </> "p4_16_samples")
  if not exists
    then pure False
    else (== Just p4cCommit) <$> gitHead p4cDir

cloneCorpus :: FilePath -> IO ()
cloneCorpus p4cDir = do
  removePathForcibly p4cDir
  createDirectoryIfMissing True p4cDir
  let git args = do
        (code, _out, err) <-
          readCreateProcessWithExitCode (proc "git" args) { cwd = Just p4cDir } ""
        case code of
          ExitSuccess -> pure ()
          _ -> ioError (userError ("git " ++ unwords args ++ " failed:\n" ++ err))
  git ["init", "-q"]
  git ["remote", "add", "origin", p4cRepo]
  git ["sparse-checkout", "init", "--cone"]
  git ("sparse-checkout" : "set" : p4cSparsePaths)
  git ["fetch", "-q", "--depth", "1", "origin", "refs/tags/" ++ p4cTag]
  git ["checkout", "-q", "FETCH_HEAD"]

gitHead :: FilePath -> IO (Maybe String)
gitHead dir = do
  (code, out, _) <-
    readCreateProcessWithExitCode (proc "git" ["rev-parse", "HEAD"]) { cwd = Just dir } ""
  pure $ case code of
    ExitSuccess -> Just (takeWhile (/= '\n') out)
    _           -> Nothing

-- | Directories whose programs must parse+elaborate.
positiveDirs :: [FilePath]
positiveDirs = ["p4_16_samples", "p4tc_samples", "p4tc_samples_stf"]

-- | Directories whose programs must be rejected.
negativeDirs :: [FilePath]
negativeDirs =
  [ "p4_16_errors", "p4_16_bmv_errors", "p4_16_psa_errors"
  , "p4_16_pna_errors", "p4_16_dpdk_errors", "p4_16_ebpf_errors" ]

-- | Discover every in-scope @.p4@ under @testdata@, tagged by directory-derived
-- expectation and whether it has a sibling @.stf@.
discover :: FilePath -> IO [Case]
discover testdata = do
  pos <- concat <$> mapM (casesIn ExpectOk) positiveDirs
  neg <- concat <$> mapM (casesIn ExpectReject) negativeDirs
  pure (pos ++ neg)
  where
    casesIn expect sub = do
      let dir = testdata </> sub
      present <- doesDirectoryExist dir
      if not present
        then pure []
        else do
          entries <- listDirectory dir
          let p4s = filter ((== ".p4") . takeExtension) entries
          mapM (mkCase expect dir sub) p4s
    mkCase expect dir sub f = do
      let file = dir </> f
      hasStf <- doesFileExist (dropExtension file <.> "stf")
      pure Case
        { caseFile   = file
        , caseName   = sub </> takeFileName f
        , caseExpect = expect
        , caseHasStf = hasStf
        }
