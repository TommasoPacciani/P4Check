{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE OverloadedStrings #-}

-- | One-shot JSON verdict for the src2 ('p4-core') verify→debug pipeline — the
-- @verify-arch2@ exe behind webapp2's @/verify@. Verifies a P4-LTL property of a
-- program under the chosen control-plane model and prints a single JSON object:
-- the verdict, the depth, the reason, and (on a refutation with a
-- counterexample) the per-epoch summary. The debugger itself is driven by the
-- companion long-lived @verify-debug-frontend2@.
module Main (main) where

import qualified Data.Aeson as Aeson
import Data.Aeson ((.=))
import qualified Data.ByteString.Lazy.Char8 as BL
import Options.Applicative

import Grisette.Unified (EvalModeTag (..))

import Runtime.Env (CPInputModel)
import Verify.NuXmv.Runner (NuXmvConfig (..))
import CLI
  ( LoadResult (..)
  , VerdictView (..)
  , SpecFormat (..)
  , Backend (..)
  , includeDirsOption
  , loadVerifyReplay
  , ltlFileArg
  , modelOption
  , p4FileArg
  , specFormatOption
  , backendOption
  )
import Session (Epoch (..))

main :: IO ()
main = do
  (p4File, ltlFile, includeDirs, model, fmt, backend, keepModel) <- execParser opts
  let backend' = case (backend, keepModel) of
        (NuXmvBackend cfg, Just path) -> NuXmvBackend cfg { nuXmvKeepModel = Just path }
        _                             -> backend
  loadVerifyReplay backend' fmt includeDirs p4File ltlFile model >>= \case
    Left err -> emit (Aeson.object ["verdict" .= ("error" :: String), "reason" .= err, "epochs" .= ([] :: [Aeson.Value])])
    Right lr ->
      emit $
        Aeson.object
          [ "verdict" .= vvStatus (lrVerdict lr)
          , "depth" .= vvDepth (lrVerdict lr)
          , "reason" .= vvReason (lrVerdict lr)
          , "epochs" .= [epochObj i ep | (i, ep) <- zip [0 :: Int ..] (lrEpochs lr)]
          ]
  where
    emit = BL.putStrLn . Aeson.encode

keepModelOption :: Parser (Maybe FilePath)
keepModelOption =
  optional $
    strOption
      ( long "keep-model"
          <> metavar "FILE"
          <> help "persist the rendered nuXmv SMV module to FILE (nuxmv backend only)"
      )

opts :: ParserInfo (FilePath, FilePath, [FilePath], CPInputModel 'S, SpecFormat, Backend, Maybe FilePath)
opts =
  info
    ((,,,,,,) <$> p4FileArg <*> ltlFileArg <*> includeDirsOption <*> modelOption <*> specFormatOption <*> backendOption <*> keepModelOption <**> helper)
    (progDesc "Verify a P4-LTL property and emit a one-shot JSON verdict")

epochObj :: Int -> Epoch -> Aeson.Value
epochObj i ep =
  Aeson.object
    [ "index" .= i
    , "dropped" .= epDropped ep
    , "events" .= length (epEvents ep)
    , "summary" .= summary
    ]
  where
    summary =
      (if epDropped ep then "dropped" else "forwarded")
        ++ ", " ++ show (length (epEvents ep)) ++ " events"
