{-# LANGUAGE GHC2024 #-}

-- | Long-lived verify→debug frontend for the src2 ('p4-core') pipeline. Two
-- transports over the shared 'Session' core, selected by @--repl@:
--
--   * default — JSON-over-stdio ('Frontend.jsonFrontend'): one JSON command per
--     line in, one frame per line out. This is what @webapp2@'s @\/debug\/*@
--     endpoints drive.
--   * @--repl@ — an agent-facing text REPL ('Frontend.textFrontend'): line
--     commands in, plain text out, each turn terminated by a status sentinel,
--     with a @:state@ escape hatch that emits the exact JSON the webapp gets.
--
-- Both share the load path ('loadVerifyReplay' + 'mkSession') and the loop
-- ('runFrontend'); only the plugged-in 'Frontend' differs.
module Main (main) where

import Options.Applicative

import Grisette.Unified (EvalModeTag (..))

import Runtime.Env (CPInputModel)
import CLI
  ( LoadResult (..)
  , SpecFormat (..)
  , includeDirsOption
  , loadVerifyReplay
  , ltlFileArg
  , modelOption
  , p4FileArg
  , Backend (..)
  )
import Frontend (feError, jsonFrontend, runFrontend, textFrontend)
import Session (mkSession)

main :: IO ()
main = do
  (p4File, ltlFile, includeDirs, model, repl) <- execParser opts
  let fe = if repl then textFrontend else jsonFrontend
  loadVerifyReplay SolverBackend NativeLtl includeDirs p4File ltlFile model >>= \case
    Left err -> mapM_ putStrLn (feError fe err)
    Right lr -> runFrontend fe (lrVerdict lr) (mkSession p4File (lrSrc lr) (lrEpochs lr))

opts :: ParserInfo (FilePath, FilePath, [FilePath], CPInputModel 'S, Bool)
opts =
  info
    ( (,,,,)
        <$> p4FileArg
        <*> ltlFileArg
        <*> includeDirsOption
        <*> modelOption
        <*> switch (long "repl" <> help "agent-facing text REPL instead of JSON-over-stdio")
        <**> helper
    )
    (progDesc "verify→debug frontend: JSON-over-stdio (webapp2) or --repl text (agent)")
