{-# LANGUAGE GHC2024 #-}

-- | Real-world corpus acquisition + classification for the @e2e-real@ suite.
--
-- Unlike "Corpus" (which git-clones p4lang/p4c), the real-world programs are
-- vendored in-tree under @experiments/collected-p4-programs/programs@. Each
-- @NNN_name/@ directory holds one entrypoint @.p4@, optional local includes,
-- and (after generation) its @<stem>_N.testgen.stf@ cache.
--
-- The testgen STFs themselves are NOT read from the in-tree corpus: they are
-- (re)generated once with p4testgen and cached under @.cache/real-testgen@
-- (gitignored, regenerable), reused on every subsequent run. p4testgen is the
-- concrete oracle for the @e2e-real@ replay; a program p4testgen cannot handle
-- leaves a loud @.testgen.skip@ marker in the cache instead of a silent gap.
module RealCorpus
  ( RealCase(..)
  , GenConfig(..)
  , defaultGenConfig
  , SkipReason(..)
  , corpusRoot
  , cacheRoot
  , discover
  , ensureTestgen
  ) where

import Control.Exception (SomeException, try)
import Control.Monad (when)
import Data.Char (isDigit)
import Data.Foldable (asum)
import Data.List (isInfixOf, isPrefixOf, sort, stripPrefix)
import System.Directory
  ( createDirectoryIfMissing, doesDirectoryExist, doesFileExist
  , getCurrentDirectory, listDirectory, removeFile, renameFile )
import System.Exit (ExitCode)
import System.FilePath
  ((</>), (<.>), makeRelative, takeExtension, takeFileName)
import System.Process (proc, readCreateProcessWithExitCode)
import System.Timeout (timeout)

-- | One discovered real-world program.
data RealCase = RealCase
  { rcId          :: String       -- ^ stable id = the @NNN_name@ directory name
  , rcEntry       :: FilePath     -- ^ absolute path to the entrypoint @.p4@
  , rcStem        :: String       -- ^ entrypoint basename without @.p4@
  , rcIncludeDirs :: [FilePath]   -- ^ include path: program dir, its @includes/@, std
  }
  deriving (Show)

-- | In-tree corpus root, relative to the project root (@cabal test@'s CWD).
corpusRoot :: FilePath
corpusRoot = "experiments" </> "collected-p4-programs" </> "programs"

-- | Where generated/cached testgen STFs live (gitignored, regenerable).
cacheRoot :: FilePath
cacheRoot = ".cache" </> "real-testgen"

-- | The self-contained P4 include directory copied under @src2@.
stdInclude :: FilePath
stdInclude = "src2" </> "P4" </> "p4_include"

--------------------------------------------------------------------------------
-- Discovery
--------------------------------------------------------------------------------

-- | Discover every program directory and resolve its entrypoint + includes.
-- A directory holding @.p4@ files whose entrypoint cannot be resolved is a loud
-- error (never a silent drop).
discover :: IO [RealCase]
discover = do
  root <- getCurrentDirectory
  let dir = root </> corpusRoot
  present <- doesDirectoryExist dir
  if not present
    then ioError (userError ("real corpus root missing: " ++ dir))
    else do
      subs <- sort . filter (not . isPrefixOf ".") <$> listDirectory dir
      concat <$> mapM (\s -> maybe [] pure <$> mkCase root dir s) subs

-- | Resolve one program's entrypoint. Rule, in priority order:
--   1. the @.p4@ whose stem is the prefix of @<stem>_N.testgen.stf@ found in the
--      cache (covers everything already generated);
--   2. the @.p4@ matching the directory name with the @NNN_@ prefix stripped;
--   3. if exactly one top-level @.p4@, that one;
--   4. else, if a @.testgen.skip@/legacy @.testgen.stf@ sibling names a stem,
--      that one.
-- A directory with @.p4@ files but no resolvable entrypoint is a loud error.
mkCase :: FilePath -> FilePath -> FilePath -> IO (Maybe RealCase)
mkCase root parent sub = do
  let dir = parent </> sub
  entries <- listDirectory dir
  let p4s     = [ f | f <- entries, takeExtension f == ".p4" ]
      p4stems = map dropP4 p4s
      legacyStems =
        dedup [ stfStem f | f <- entries, ".testgen.stf" `isSuffixOf'` f ]
      dirStem = afterNumPrefix sub
  if null p4s
    then pure Nothing            -- not a program directory (e.g. only includes)
    else do
      cacheStems <- cachedStems root sub
      let chosen = asum
            [ firstMember cacheStems p4stems
            , dirStem >>= \st -> if st `elem` p4stems then Just st else Nothing
            , case p4stems of [one] -> Just one; _ -> Nothing
            , firstMember legacyStems p4stems
            ]
      case chosen of
        Nothing -> ioError . userError $
          "real corpus: cannot resolve entrypoint in " ++ dir
            ++ " (candidates: " ++ show p4s ++ ")"
        Just stem -> do
          hasIncludes <- doesDirectoryExist (dir </> "includes")
          let incl = [dir] ++ [dir </> "includes" | hasIncludes] ++ [root </> stdInclude]
          pure (Just (RealCase sub (dir </> stem <.> "p4") stem incl))

-- | Stems already present in this program's cache (from earlier generation).
cachedStems :: FilePath -> String -> IO [String]
cachedStems root sub = do
  let outDir = root </> cacheRoot </> sub
  present <- doesDirectoryExist outDir
  if not present
    then pure []
    else do
      entries <- listDirectory outDir
      pure (dedup [ stfStem f | f <- entries, ".testgen.stf" `isSuffixOf'` f ])

--------------------------------------------------------------------------------
-- Generation (p4testgen) — cached in .cache/real-testgen/<id>/
--------------------------------------------------------------------------------

-- | p4testgen invocation knobs.
data GenConfig = GenConfig
  { gcMaxTests    :: Int     -- ^ p4testgen @--max-tests@
  , gcForce       :: Bool    -- ^ regenerate even if cached / skip-marked
  , gcBmv2Image   :: String  -- ^ docker image for bmv2 targets
  , gcTimeoutSecs :: Int     -- ^ per-program docker timeout
  }

defaultGenConfig :: GenConfig
defaultGenConfig = GenConfig
  { gcMaxTests    = 150
  , gcForce       = False
  , gcBmv2Image   = "p4lang/p4c:1.2.5.0"
  , gcTimeoutSecs = 120
  }

-- | Why a program contributes no STFs (always surfaced, never hidden).
data SkipReason
  = SkipMarker String  -- ^ an accepted negative cache (e.g. p4testgen rejected it)
  | GenFailed String   -- ^ a fresh failure this run (docker missing, timeout, ...)
  deriving (Show)

-- | Ensure the cached testgen STFs for one program. Reuse if present; else run
-- p4testgen in docker and cache the results. On failure write a @.testgen.skip@
-- marker (negative cache) and return its reason.
--
--   cache dir:  @.cache/real-testgen/\<rcId\>/@
--   stf glob:   @\<stem\>_*.testgen.stf@
ensureTestgen :: GenConfig -> RealCase -> IO (Either SkipReason [FilePath])
ensureTestgen cfg rc = do
  root <- getCurrentDirectory
  let outDir   = root </> cacheRoot </> rcId rc
      skipFile = outDir </> rcStem rc <.> "testgen" <.> "skip"
  createDirectoryIfMissing True outDir
  when (gcForce cfg) $ do
    olds <- existingStfs outDir (rcStem rc)
    mapM_ removeFile olds
    skipPresent <- doesFileExist skipFile
    when skipPresent (removeFile skipFile)
  cached <- existingStfs outDir (rcStem rc)
  skip   <- doesFileExist skipFile
  if not (null cached)
    then pure (Right cached)
    else if skip
      then Left . SkipMarker <$> readFile skipFile
      else do
        res <- runP4testgen cfg root rc outDir
        case res of
          -- Could not run the oracle at all (docker missing/timeout/invocation
          -- error): red, and NO persistent marker, so it retries next run.
          Left err -> pure (Left (GenFailed err))
          -- The oracle ran to completion. If it produced tests, use them; if it
          -- produced nothing, that is a genuine no-oracle case (e.g. p4testgen
          -- cannot compile the program) — a visible green skip, not a src2 red.
          Right out -> do
            produced <- promoteStfs outDir (rcStem rc)
            if null produced
              then do
                writeFile skipFile
                  ("p4testgen produced no tests (no oracle):\n" ++ out ++ "\n")
                pure (Left (SkipMarker "p4testgen produced no tests"))
              else pure (Right produced)

-- | The p4testgen docker plan for a program, picked from its source text the
-- same way the old python runner did: tna/Tofino first, then v1model, psa,
-- defaulting to bmv2\/v1model.
data ArchPlan = ArchPlan
  { apTarget :: String, apArch :: String
  , apImage  :: String, apBinary :: String, apExtra :: [String] }

detectArch :: GenConfig -> String -> ArchPlan
detectArch cfg content
  | any (`isInfixOf` content) ["tna.p4", "t2na.p4", "__TARGET_TOFINO__"] =
      ArchPlan "tofino" "tna" "p4c-tofino" "/p4c/build/p4testgen"
        ["-D__TARGET_TOFINO__=1", "-I/p4c/build/p4include"]
  | "v1model.p4" `isInfixOf` content = bmv2 "v1model"
  | "psa.p4"     `isInfixOf` content = bmv2 "psa"
  | otherwise                        = bmv2 "v1model"
  where
    bmv2 a = ArchPlan "bmv2" a (gcBmv2Image cfg) "p4testgen" ["-DTARGET_BMV2"]

-- | Run p4testgen in docker, writing @.stf@ into the cache dir. Project root is
-- mounted at @\/workdir@ and the cache dir at @\/output@ (matching the old
-- runner). 'Left' means we could not run the oracle (docker missing, timeout,
-- invocation error) — a red condition. 'Right' means the oracle ran to
-- completion (its combined stdout\/stderr is returned for diagnostics); whether
-- it actually produced tests is decided by the caller from the cache contents.
runP4testgen :: GenConfig -> FilePath -> RealCase -> FilePath -> IO (Either String String)
runP4testgen cfg root rc outDir = do
  content <- readFile (rcEntry rc)
  let plan = detectArch cfg content
      rel  = makeRelative root (rcEntry rc)
      cname = "p4check-real-" ++ rcId rc
      args =
        [ "run", "--rm", "--name", cname, "--init"
        , "-v", root ++ ":/workdir"
        , "-v", outDir ++ ":/output"
        , apImage plan, apBinary plan
        , "--target", apTarget plan, "--arch", apArch plan
        ] ++ apExtra plan ++
        [ "--out-dir", "/output", "--test-backend", "STF"
        , "--max-tests", show (gcMaxTests cfg)
        , "/workdir/" ++ rel
        ]
  outcome <- timeout (gcTimeoutSecs cfg * 1000000) $
    try (readCreateProcessWithExitCode (proc "docker" args) "")
  case outcome of
    Nothing -> do
      dockerRmF cname
      pure (Left ("docker p4testgen timed out after " ++ show (gcTimeoutSecs cfg) ++ "s"))
    Just (Left e) ->
      pure (Left ("docker invocation failed: " ++ show (e :: SomeException)))
    Just (Right (_code, out, err)) ->
      pure (Right (out ++ err))

dockerRmF :: String -> IO ()
dockerRmF cname = do
  _ <- (try (readCreateProcessWithExitCode (proc "docker" ["rm", "-f", cname]) "")
          :: IO (Either SomeException (ExitCode, String, String)))
  pure ()

--------------------------------------------------------------------------------
-- STF cache bookkeeping
--------------------------------------------------------------------------------

-- | Cached, promoted @<stem>_N.testgen.stf@ files (sorted, absolute).
existingStfs :: FilePath -> String -> IO [FilePath]
existingStfs = globIndexed ".testgen.stf"

-- | Raw @<stem>_N.stf@ emitted by p4testgen before promotion.
existingRawStfs :: FilePath -> String -> IO [FilePath]
existingRawStfs = globIndexed ".stf"

-- | Promote every raw @<stem>_N.stf@ to @<stem>_N.testgen.stf@, returning the
-- promoted paths (sorted, absolute).
promoteStfs :: FilePath -> String -> IO [FilePath]
promoteStfs outDir stem = do
  raws <- existingRawStfs outDir stem
  mapM_ (\f -> renameFile f (dropDotStf f <.> "testgen" <.> "stf")) raws
  existingStfs outDir stem
  where
    dropDotStf f = maybe f id (stripSuffix ".stf" f)

-- | List @\<dir\>/\<stem\>_\<digits\>\<suffix\>@ files (sorted, absolute), where
-- the suffix is matched exactly so @.stf@ does not also catch @.testgen.stf@.
globIndexed :: String -> FilePath -> String -> IO [FilePath]
globIndexed suffix dir stem = do
  present <- doesDirectoryExist dir
  if not present
    then pure []
    else do
      entries <- listDirectory dir
      pure $ sort
        [ dir </> f
        | f <- entries
        , Just mid <- [stripPrefix (stem ++ "_") f]
        , Just idx <- [stripSuffix suffix mid]
        , suffix /= ".stf" || not (".testgen.stf" `isSuffixOf'` f)
        , not (null idx) && all isDigit idx
        ]

--------------------------------------------------------------------------------
-- small pure helpers
--------------------------------------------------------------------------------

-- | @"foo_12.testgen.stf"@ → @"foo"@ (also handles the raw @"foo_12.stf"@).
stfStem :: FilePath -> String
stfStem f =
  let base = takeFileName f
      core = maybe base id (stripSuffix ".testgen.stf" base)
      core' = maybe core id (stripSuffix ".stf" core)
  in dropTrailingIndex core'
  where
    dropTrailingIndex s =
      let (ds, rest) = span isDigit (reverse s)
      in if not (null ds) && take 1 rest == "_" then reverse (drop 1 rest) else s

-- | @"007_practical-deflection_sd"@ → @Just "practical-deflection_sd"@.
afterNumPrefix :: String -> Maybe String
afterNumPrefix s =
  let (ds, rest) = span isDigit s
  in if not (null ds) && take 1 rest == "_" then Just (drop 1 rest) else Nothing

dropP4 :: FilePath -> String
dropP4 f = maybe f id (stripSuffix ".p4" (takeFileName f))

-- | First element of @candidates@ that is a member of @universe@.
firstMember :: Eq a => [a] -> [a] -> Maybe a
firstMember candidates universe = asum [ if c `elem` universe then Just c else Nothing | c <- candidates ]

stripSuffix :: String -> String -> Maybe String
stripSuffix suf s = reverse <$> stripPrefix (reverse suf) (reverse s)

isSuffixOf' :: String -> String -> Bool
isSuffixOf' suf s = maybe False (const True) (stripSuffix suf s)

dedup :: Eq a => [a] -> [a]
dedup = go []
  where go seen [] = reverse seen
        go seen (x:xs) = if x `elem` seen then go seen xs else go (x:seen) xs
