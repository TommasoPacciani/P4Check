{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE OverloadedStrings #-}
-- | P4 Preprocessor - delegates to system cpp
-- Architecture stubs in p4_include/ contain $arch markers
module Surface.Preprocessor (preprocess) where

import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import System.Exit (ExitCode(..))
import System.FilePath (takeDirectory, takeFileName, (</>))
import System.IO (hClose)
import System.IO.Temp (withSystemTempFile)
import System.Process (readProcessWithExitCode)
import Paths_p4 (getDataDir)

-- | The isolated tree keeps its own include set under @src2/P4/p4_include@,
-- mirroring the old tree's @src/P4@. The package @data-dir@ is the old tree's
-- @src/P4@, so the sibling @src2/P4@ is its directory neighbour.
getDataDir2 :: IO FilePath
getDataDir2 = do
  d <- getDataDir                 -- <root>/src/P4
  pure (takeDirectory (takeDirectory d) </> "src2" </> takeFileName d)

preprocess :: [(String, Maybe String)] -> [FilePath] -> FilePath -> IO (Either String String)
preprocess macros paths file = do
  p4Inc <- (++ "/p4_include") <$> getDataDir2
  content <- T.readFile file
  result <- runCpp file (p4Inc : paths) macros content
  pure $ either (Left . show) (Right . T.unpack) result

runCpp :: FilePath -> [FilePath] -> [(String, Maybe String)] -> Text -> IO (Either CppError Text)
runCpp src paths macros content = withSystemTempFile "pp.p4" $ \tmp h -> do
  T.hPutStr h content >> hClose h
  let macroArgs = concatMap toDefine macros
      pathArgs = concatMap (\p -> ["-I", p]) paths
      args = ["-nostdinc", "-undef", "-P", "-x", "c", "-I", takeDirectory src]
           ++ pathArgs ++ macroArgs ++ [tmp]
  (code, out, err) <- readProcessWithExitCode "cpp" args ""
  pure $ case code of
    ExitSuccess -> Right (cleanOutput $ T.pack out)
    _ -> Left $ CppError err
  where
    toDefine (k, Nothing) = ["-D", k]
    toDefine (k, Just v) = ["-D", k ++ "=" ++ v]
    cleanOutput pp = T.intercalate "\n\n" (filter (not . T.null) $ T.splitOn "\n\n\n" pp)

newtype CppError = CppError String

instance Show CppError where
  show (CppError e) = "Preprocessor error:\n" ++ e
