{-# LANGUAGE GHC2024 #-}

-- | The tool-provisioning and invocation monad: the one place that owns
-- locating, version-gating, installing, and running the external solvers, so no
-- caller (and no user) ever touches a binary path or a process spawn.
--
-- 'resolveTool' answers \"give me this tool\" by, in order, an explicit override,
-- a version-gated @PATH@ lookup, and finally provisioning from a pinned,
-- checksum-verified recipe ('Provision'); a tool that is absent and has no
-- recipe is a loud failure, never a silent fallback. 'runTool' answers \"run it
-- on this input\" by materialising a scratch directory of input files, building
-- the argv (optionally under @timeout@), capturing stdout\/stderr\/exit, and
-- reading back one named artifact (e.g. a dumped counterexample trace).
--
-- The provisioning interpreter shells out to ubiquitous host utilities
-- (@curl@, @sha256sum@, @tar@, @unzip@, @git@, @make@) rather than dragging in
-- an HTTP\/crypto\/archive dependency tree: the module's whole job is spawning
-- processes, so it stays within @process@ + @directory@ + @temporary@.
module Verify.Solver.Tool
  ( -- * Tool identity and version
    ToolKey(..)
  , Version(..)
  , parseFirstVersion
    -- * Specifying a tool
  , ToolSpec(..)
  , Provision(..)
  , ArchiveKind(..)
  , BuildStep(..)
  , ResolvedTool(..)
  , Vehicle(..)
    -- * Invoking a tool
  , Scratch
  , Invocation(..)
  , RawRun(..)
    -- * The monad
  , ToolEnv(..)
  , ToolM
  , runToolM
  , defaultToolEnv
  , ToolError(..)
    -- * Operations
  , resolveTool
  , runTool
  ) where

import Control.Exception (Exception, IOException, catch, evaluate, throwIO)
import Control.Monad (unless)
import Control.Monad.IO.Class (MonadIO, liftIO)
import Control.Monad.Reader (ReaderT, ask, runReaderT)
import Data.Char (isDigit, toLower)
import Data.IORef (IORef, atomicModifyIORef', newIORef, readIORef)
import Data.List.NonEmpty (NonEmpty, toList)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import System.Directory
  ( XdgDirectory(XdgCache)
  , copyFile
  , createDirectoryIfMissing
  , doesFileExist
  , findExecutable
  , getXdgDirectory
  , makeAbsolute
  )
import System.Environment (lookupEnv)
import System.Exit (ExitCode(..))
import System.FilePath ((</>), takeFileName)
import System.IO (hPutStrLn, stderr)
import System.Posix.User (getRealGroupID, getRealUserID)
import System.Process (CreateProcess(cwd), proc, readCreateProcessWithExitCode, readProcessWithExitCode)
import System.IO.Temp (withSystemTempDirectory)

-- | The fixed set of portfolio tools. Recipes for each live with the backend
-- that owns the tool; this is just a stable key for overrides and memoisation.
data ToolKey = NuXmv | Z3 | Pono | Ic3ia
  deriving (Eq, Ord, Show)

-- | A dotted version, compared componentwise (missing trailing components are
-- treated as zero by 'Ord' on the list — pad before comparing if that matters).
newtype Version = Version [Int]
  deriving (Eq, Ord, Show)

-- | Scan free text for the first @N.N[.N...]@ token and read it as a 'Version'.
-- Covers @"Z3 version 4.8.12 - 64 bit"@, @"nuXmv 2.1.0"@, etc.
parseFirstVersion :: String -> Maybe Version
parseFirstVersion = go
  where
    go [] = Nothing
    go s@(c : _)
      | isDigit c =
          let (tok, rest) = span (\x -> isDigit x || x == '.') s
          in case dotted tok of
               Just v@(Version (_ : _ : _)) -> Just v   -- require at least N.N
               _ -> go (dropWhile (\x -> isDigit x || x == '.') rest)
      | otherwise = go (drop 1 s)

    dotted tok =
      case foldr combine (Just []) (splitDots tok) of
        Just xs -> Just (Version xs)
        Nothing -> Nothing
      where combine seg acc = case (reads seg :: [(Int, String)], acc) of
              ([(n, "")], Just ns) -> Just (n : ns)
              _ -> Nothing

    splitDots s = case break (== '.') s of
      (seg, '.' : more) -> seg : splitDots more
      (seg, _) -> [seg]

-- | Everything needed to find or install one tool, in one place.
data ToolSpec = ToolSpec
  { tsKey          :: ToolKey
  , tsBinaries     :: NonEmpty String        -- ^ candidate executable names to try on @PATH@
  , tsVersionArgs  :: [String]               -- ^ args that print a version banner (e.g. @["--version"]@)
  , tsParseVersion :: String -> Maybe Version -- ^ banner -> version (often 'parseFirstVersion')
  , tsMinVersion   :: Maybe Version          -- ^ a @PATH@\/override hit below this is rejected
  , tsProvision    :: Maybe Provision        -- ^ how to install when absent (or too old)
  }

-- | A pinned, verified install recipe. All variants are idempotent: an already
-- materialised install (its binary present under the cache, or its image present
-- in the local docker store) is reused.
-- Constructors are positional to avoid partial record selectors:
--
--   * @FetchArchive url sha256 kind binPath@
--   * @BuildFromGit repo commit steps binPath@
--   * @BuildFromArchive url sha256 kind steps binPath@
--   * @ContainerImage ref digest entrypoint@
--
-- where @binPath@ is the executable's path within the extracted\/checked-out
-- tree, @sha256@ is the pinned lowercase hex digest of the archive, @steps@
-- are build commands run in the checkout directory, @ref@\/@digest@ name a
-- container image (e.g. @ghcr.io\/owner\/tool@ and @sha256:…@), and @entrypoint@
-- is the tool's absolute path inside that image (so a per-run @timeout@ can be
-- enforced in-container — a host @timeout@ around @docker run@ does not bound
-- the container). 'BuildFromArchive' is 'BuildFromGit' for a source /tarball/
-- rather than a git checkout: the archive is fetched\/verified\/extracted (top
-- directory stripped) into the @src@ tree, then @steps@ run there.
data Provision
  = FetchArchive String String ArchiveKind FilePath
  | BuildFromGit String String (NonEmpty BuildStep) FilePath
  | BuildFromArchive String String ArchiveKind (NonEmpty BuildStep) FilePath
  | ContainerImage String String FilePath
  deriving (Eq, Show)

-- | The executable path within a local recipe's install tree. Container images
-- have no in-tree path (they are run via @docker@), so this is defined only for
-- the file-installing recipes.
provisionBin :: Provision -> Maybe FilePath
provisionBin (FetchArchive _ _ _ b) = Just b
provisionBin (BuildFromGit _ _ _ b) = Just b
provisionBin (BuildFromArchive _ _ _ _ b) = Just b
provisionBin (ContainerImage _ _ _) = Nothing

data ArchiveKind = TarGz | TarXz | Zip
  deriving (Eq, Show)

data BuildStep = BuildStep { bsProg :: String, bsArgs :: [String] }
  deriving (Eq, Show)

-- | How a resolved tool is executed. A @PATH@\/override hit or a file-installing
-- recipe yields a 'Native' binary to spawn; a 'ContainerImage' recipe yields a
-- 'Containerized' image (@ref\@digest@) plus the tool's absolute path inside it,
-- run via @docker@.
data Vehicle
  = Native FilePath          -- ^ a binary spawned directly
  | Containerized String FilePath
    -- ^ @ref\@digest@ and the tool's in-container path, run via @docker run@
  deriving (Eq, Show)

data ResolvedTool = ResolvedTool
  { rtKey     :: ToolKey
  , rtVehicle :: Vehicle
  , rtVersion :: Maybe Version
  }
  deriving (Eq, Show)

-- | Resolve a scratch reference (a bare filename) to its absolute path inside
-- the per-invocation scratch directory.
type Scratch = String -> FilePath

-- | A self-contained tool run. Input files are written into a fresh scratch
-- directory; file contents and argv are built against the 'Scratch' resolver so
-- they can embed absolute scratch paths. One artifact file may be read back.
data Invocation = Invocation
  { invFiles    :: [(String, Scratch -> String)] -- ^ (filename, contents) to materialise
  , invArgs     :: Scratch -> [String]           -- ^ argv (excluding the program itself)
  , invStdin    :: Maybe String
  , invTimeout  :: Maybe Int                      -- ^ seconds; wraps the call in @timeout@
  , invArtifact :: Maybe String                   -- ^ scratch filename to read back after the run
  }

data RawRun = RawRun
  { rrExit     :: ExitCode
  , rrStdout   :: String
  , rrStderr   :: String
  , rrArtifact :: Maybe String   -- ^ contents of 'invArtifact', if it was produced
  }
  deriving (Eq, Show)

-- | Ambient configuration for the tool layer.
data ToolEnv = ToolEnv
  { teCacheRoot     :: FilePath                       -- ^ where provisioned tools are installed
  , teOverrides     :: Map ToolKey FilePath           -- ^ explicit paths (highest priority)
  , teResolved      :: IORef (Map ToolKey ResolvedTool) -- ^ memoised resolutions
  , teLog           :: String -> IO ()
  , teKeepArtifacts :: Maybe FilePath                 -- ^ if set, persist every tool invocation's
                                                      --   scratch (inputs + artifact) under this dir
  }

newtype ToolM a = ToolM (ReaderT ToolEnv IO a)
  deriving newtype (Functor, Applicative, Monad, MonadIO)

runToolM :: ToolEnv -> ToolM a -> IO a
runToolM env (ToolM m) = runReaderT m env

-- | A default environment: cache under @$XDG_CACHE_HOME\/p4check\/tools@, no
-- overrides, logging to stderr. Artifact retention is the baked-in toggle
-- @P4_KEEP_ARTIFACTS@: set it to a directory and every 'runTool' invocation
-- copies its materialised scratch (the rendered model\/VMT\/BTOR2\/CHC, the
-- command script, and any read-back artifact) there for inspection.
defaultToolEnv :: IO ToolEnv
defaultToolEnv = do
  cacheRoot <- getXdgDirectory XdgCache ("p4check" </> "tools")
  resolved <- newIORef Map.empty
  keep <- lookupEnv "P4_KEEP_ARTIFACTS"
  pure
    ToolEnv
      { teCacheRoot = cacheRoot
      , teOverrides = Map.empty
      , teResolved = resolved
      , teLog = hPutStrLn stderr . ("[tool] " ++)
      , teKeepArtifacts = keep
      }

newtype ToolError = ToolError String
  deriving (Show)

instance Exception ToolError

askEnv :: ToolM ToolEnv
askEnv = ToolM ask

io :: IO a -> ToolM a
io = liftIO

logTool :: String -> ToolM ()
logTool msg = do
  e <- askEnv
  io (teLog e msg)

failLoud :: String -> ToolM a
failLoud = io . throwIO . ToolError

-- | Find or install a tool, memoised per 'ToolKey' for the lifetime of the
-- 'ToolEnv'. Resolution order: explicit override, then version-gated @PATH@,
-- then provisioning. Absent with no recipe (or a failed recipe) is a loud error.
resolveTool :: ToolSpec -> ToolM ResolvedTool
resolveTool spec = do
  e <- askEnv
  cached <- io (readIORef (teResolved e))
  case Map.lookup (tsKey spec) cached of
    Just rt -> pure rt
    Nothing -> do
      rt <- resolve spec
      io (atomicModifyIORef' (teResolved e) (\m -> (Map.insert (tsKey spec) rt m, ())))
      pure rt

resolve :: ToolSpec -> ToolM ResolvedTool
resolve spec = do
  e <- askEnv
  case Map.lookup (tsKey spec) (teOverrides e) of
    Just path -> do
      ok <- accept spec path
      case ok of
        Just rt -> pure rt
        Nothing -> failLoud
          ("override for " ++ show (tsKey spec) ++ " at " ++ path
            ++ " is missing or below the required version")
    Nothing -> do
      onPath <- searchPath spec
      case onPath of
        Just rt -> pure rt
        Nothing ->
          case tsProvision spec of
            Just recipe -> provision spec recipe
            Nothing -> failLoud
              (show (tsKey spec) ++ " not found on PATH and no provisioning recipe is configured")

-- | First candidate binary on @PATH@ that satisfies the version gate.
searchPath :: ToolSpec -> ToolM (Maybe ResolvedTool)
searchPath spec = go (toList (tsBinaries spec))
  where
    go [] = pure Nothing
    go (name : rest) = do
      found <- io (findExecutable name)
      case found of
        Nothing -> go rest
        Just path -> do
          ok <- accept spec path
          maybe (go rest) (pure . Just) ok

-- | Accept an executable path if it exists and meets the minimum version.
accept :: ToolSpec -> FilePath -> ToolM (Maybe ResolvedTool)
accept spec path = do
  version <- probeVersion spec path
  pure $
    if meetsMin (tsMinVersion spec) version
      then Just (ResolvedTool (tsKey spec) (Native path) version)
      else Nothing
  where
    meetsMin Nothing _ = True
    meetsMin (Just _) Nothing = False
    meetsMin (Just lo) (Just v) = v >= lo

probeVersion :: ToolSpec -> FilePath -> ToolM (Maybe Version)
probeVersion spec path = do
  result <- io (tryProcess path (tsVersionArgs spec) "")
  pure $ case result of
    Just (_, out, errOut) -> tsParseVersion spec (out ++ "\n" ++ errOut)
    Nothing -> Nothing

-- | Run a process, returning 'Nothing' if it cannot be spawned at all.
tryProcess :: FilePath -> [String] -> String -> IO (Maybe (ExitCode, String, String))
tryProcess path args input =
  (Just <$> readProcessWithExitCode path args input)
    `catch` \(_ :: IOException) -> pure Nothing

--------------------------------------------------------------------------------
-- Provisioning
--------------------------------------------------------------------------------

-- | Install a tool from its pinned recipe, idempotently, and return the
-- resolved tool. A 'ContainerImage' recipe ensures the digest-pinned image is in
-- the local docker store (failing loud if docker is unusable); the file recipes
-- install into the cache, keyed by the recipe's pin (sha256 for an archive,
-- commit for a build), so a present binary is reused.
provision :: ToolSpec -> Provision -> ToolM ResolvedTool
provision spec (ContainerImage ref digest entrypoint) = provisionContainer spec ref digest entrypoint
provision spec recipe = do
  e <- askEnv
  let root = teCacheRoot e </> show (tsKey spec) </> pinTag recipe
  binRel <- case provisionBin recipe of
    Just b -> pure b
    Nothing -> failLoud ("internal: " ++ show (tsKey spec) ++ " local recipe has no binary path")
  let binPath = root </> binRel
  present <- io (doesFileExist binPath)
  unless present $ do
    logTool ("provisioning " ++ show (tsKey spec) ++ " into " ++ root)
    io (createDirectoryIfMissing True root)
    case recipe of
      FetchArchive url sha kind _ -> fetchArchive root url sha kind
      BuildFromGit repo commit steps _ -> buildFromGit root repo commit steps
      BuildFromArchive url sha kind steps _ -> buildFromArchive root url sha kind steps
      ContainerImage{} -> pure ()   -- unreachable: handled by the clause above
  ok <- io (doesFileExist binPath)
  unless ok $
    failLoud ("provisioning " ++ show (tsKey spec) ++ " did not produce " ++ binPath)
  abs' <- io (makeAbsolute binPath)
  version <- probeVersion spec abs'
  logTool ("provisioned " ++ show (tsKey spec) ++ " at " ++ abs')
  pure (ResolvedTool (tsKey spec) (Native abs') version)
  where
    pinTag (FetchArchive _ sha _ _) = take 16 sha
    pinTag (BuildFromGit _ commit _ _) = take 16 commit
    pinTag (BuildFromArchive _ sha _ _ _) = take 16 sha
    pinTag (ContainerImage _ d _) = take 16 d

-- | Ensure a digest-pinned image is present in the local docker store. Fails
-- loud if @docker@ is absent or its daemon is unreachable (no silent fallback),
-- then pulls only when the image is not already present (idempotent — the digest
-- pin makes the pull reproducible). The image is run via @docker@ in 'runTool'.
provisionContainer :: ToolSpec -> String -> String -> FilePath -> ToolM ResolvedTool
provisionContainer spec ref digest entrypoint = do
  let image = ref ++ "@" ++ digest
  docker <- io (findExecutable "docker")
  case docker of
    Nothing -> failLoud
      (show (tsKey spec) ++ " is provisioned from the container image " ++ image
        ++ " but `docker` was not found on PATH; install Docker to use this backend")
    Just _ -> pure ()
  daemon <- io (tryProcess "docker" ["info"] "")
  case daemon of
    Just (ExitSuccess, _, _) -> pure ()
    _ -> failLoud
      ("docker is installed but its daemon is not reachable (needed to run "
        ++ show (tsKey spec) ++ " from " ++ image
        ++ "); start Docker or grant access to the daemon socket")
  inspected <- io (tryProcess "docker" ["image", "inspect", image] "")
  case inspected of
    Just (ExitSuccess, _, _) -> pure ()
    _ -> do
      logTool ("pulling " ++ image)
      step Nothing "docker" ["pull", image]
  logTool ("provisioned " ++ show (tsKey spec) ++ " from " ++ image)
  pure (ResolvedTool (tsKey spec) (Containerized image entrypoint) Nothing)

fetchArchive :: FilePath -> String -> String -> ArchiveKind -> ToolM ()
fetchArchive root url sha kind = do
  let archive = root </> ("download" ++ archiveSuffix kind)
  step Nothing "curl" ["-fL", "--retry", "3", "-o", archive, url]
  verifySha256 archive sha
  case kind of
    Zip -> step Nothing "unzip" ["-q", "-o", archive, "-d", root]
    TarGz -> step Nothing "tar" ["-xzf", archive, "-C", root]
    TarXz -> step Nothing "tar" ["-xJf", archive, "-C", root]

archiveSuffix :: ArchiveKind -> String
archiveSuffix Zip = ".zip"
archiveSuffix TarGz = ".tar.gz"
archiveSuffix TarXz = ".tar.xz"

-- | Fetch + verify + extract a source archive into the @src@ tree (top
-- directory stripped, mirroring 'buildFromGit'\'s @src@ checkout), then run the
-- build steps there. Used for tools distributed as a source tarball rather than
-- a git repo.
buildFromArchive :: FilePath -> String -> String -> ArchiveKind -> NonEmpty BuildStep -> ToolM ()
buildFromArchive root url sha kind steps = do
  let srcDir = root </> "src"
      archive = root </> ("download" ++ archiveSuffix kind)
  io (createDirectoryIfMissing True srcDir)
  step Nothing "curl" ["-fL", "--retry", "3", "-o", archive, url]
  verifySha256 archive sha
  case kind of
    Zip   -> step Nothing "unzip" ["-q", "-o", archive, "-d", srcDir]
    TarGz -> step Nothing "tar" ["-xzf", archive, "-C", srcDir, "--strip-components=1"]
    TarXz -> step Nothing "tar" ["-xJf", archive, "-C", srcDir, "--strip-components=1"]
  mapM_ (\(BuildStep prog args) -> step (Just srcDir) prog args) (toList steps)

verifySha256 :: FilePath -> String -> ToolM ()
verifySha256 file expected = do
  result <- io (tryProcess "sha256sum" [file] "")
  case result of
    Just (ExitSuccess, out, _) ->
      let actual = map toLower (takeWhile (not . (`elem` " \t")) (dropWhile (`elem` " \t") out))
      in unless (actual == map toLower expected) $
           failLoud ("sha256 mismatch for " ++ file ++ ": expected " ++ expected ++ ", got " ++ actual)
    _ -> failLoud ("could not compute sha256 for " ++ file)

buildFromGit :: FilePath -> String -> String -> NonEmpty BuildStep -> ToolM ()
buildFromGit root repo commit steps = do
  let checkout = root </> "src"
  step Nothing "git" ["clone", repo, checkout]
  step (Just checkout) "git" ["checkout", commit]
  mapM_ (\(BuildStep prog args) -> step (Just checkout) prog args) (toList steps)

-- | Run one provisioning step, logging its command and failing loud on a
-- non-zero exit (no silent fallback). @mcwd@ sets the working directory.
step :: Maybe FilePath -> String -> [String] -> ToolM ()
step mcwd prog args = do
  logTool (unwords (prog : args) ++ maybe "" (" (in " ++) mcwd ++ maybe "" (const ")") mcwd)
  (code, out, errOut) <-
    io ((readCreateProcessWithExitCode (proc prog args) { cwd = mcwd } "")
          `catch` \(ex :: IOException) -> pure (ExitFailure 127, "", show ex))
  case code of
    ExitSuccess -> pure ()
    ExitFailure n ->
      failLoud (unwords (prog : args) ++ " failed (exit " ++ show n ++ ")\n" ++ out ++ errOut)

--------------------------------------------------------------------------------
-- Invocation
--------------------------------------------------------------------------------

-- | Run a resolved tool on an 'Invocation': materialise scratch files, build the
-- argv (under @timeout@ if requested), capture stdout\/stderr\/exit, and read
-- back the named artifact. The scratch directory is removed afterwards.
--
-- A 'Native' tool is spawned directly (under a host @timeout@ when budgeted). A
-- 'Containerized' tool is run via @docker run@ with the scratch directory
-- bind-mounted at its own host path (@-v dir:dir -w dir@), so the absolute
-- scratch paths embedded in the argv and artifact resolve identically inside and
-- outside the container; @--user@ keeps any container-written file host-owned so
-- scratch cleanup succeeds. A budget is enforced /inside/ the container (as the
-- @timeout@ entrypoint), since a host @timeout@ around @docker run@ does not
-- bound the container.
runTool :: ResolvedTool -> Invocation -> ToolM RawRun
runTool tool inv = do
  keep <- teKeepArtifacts <$> askEnv
  io $
    withSystemTempDirectory "p4check-tool" $ \dir -> do
      let resolveRef name = dir </> name
      mapM_ (\(name, mk) -> writeFile (resolveRef name) (mk resolveRef)) (invFiles inv)
      -- Persist inputs eagerly, so they survive even if the tool hangs or is
      -- killed mid-run; the artifact is copied after the run below.
      keepDest <- case keep of
        Nothing -> pure Nothing
        Just kdir -> do
          let dest = kdir </> takeFileName dir
          createDirectoryIfMissing True dest
          mapM_ (\(name, _) -> copyIfExists (resolveRef name) (dest </> name)) (invFiles inv)
          pure (Just dest)
      let argv = invArgs inv resolveRef
      (prog, fullArgs) <- case rtVehicle tool of
        Native path -> pure $ case invTimeout inv of
          Nothing -> (path, argv)
          Just secs -> ("timeout", (show secs ++ "s") : path : argv)
        Containerized image entrypoint -> do
          uid <- getRealUserID
          gid <- getRealGroupID
          let userArg = show (toInteger uid) ++ ":" ++ show (toInteger gid)
              mount = ["run", "--rm", "--user", userArg, "-v", dir ++ ":" ++ dir, "-w", dir]
              -- A host `timeout` around `docker run` does NOT bound the
              -- container, so when a budget is set we run `timeout` as the
              -- container entrypoint and hand it the tool path; otherwise we use
              -- the tool's own path as the entrypoint directly.
              run = case invTimeout inv of
                Nothing -> mount ++ ["--entrypoint", entrypoint, image] ++ argv
                Just secs ->
                  mount ++ ["--entrypoint", "timeout", image, show secs ++ "s", entrypoint] ++ argv
          pure ("docker", run)
      (code, out, errOut) <-
        readProcessWithExitCode prog fullArgs (fromMaybe "" (invStdin inv))
          `catch` \(ex :: IOException) -> pure (ExitFailure 1, "", show ex)
      artifact <- maybe (pure Nothing) (readArtifact . resolveRef) (invArtifact inv)
      case keepDest of
        Just dest -> maybe (pure ()) (\a -> copyIfExists (resolveRef a) (dest </> a)) (invArtifact inv)
        Nothing -> pure ()
      pure (RawRun code out errOut artifact)
  where
    copyIfExists src dst = do
      exists <- doesFileExist src
      if exists then copyFile src dst else pure ()
    readArtifact path = do
      exists <- doesFileExist path
      if not exists
        then pure Nothing
        else do
          contents <- readFile path
          _ <- evaluate (length contents)
          pure (Just contents)
