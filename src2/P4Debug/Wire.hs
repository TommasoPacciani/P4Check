{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The JSON wire codec for the src2 ('p4-core') verify→debug transports,
-- lifted out of the @verify-debug-frontend2@ exe so every transport can share
-- one encoder. @webapp2@'s @\/debug\/*@ endpoints consume 'readyFrame' \/
-- 'stateFrame' \/ 'errorFrame' (one JSON object per line); the agent REPL's
-- @:state@ escape hatch re-emits the *identical* 'stateFrame' bytes the browser
-- receives, so the two transports provably project the same 'View'.
module Wire
  ( Incoming (..)
  , readyFrame
  , stateFrame
  , errorFrame
  , doneFrame
  ) where

import qualified Data.Aeson as Aeson
import Data.Aeson ((.:), (.:?), (.=))
import Data.Aeson.Types (Pair)

import CLI (VerdictView (..))
import Session
  ( ActionView (..)
  , Command (..)
  , CurView (..)
  , EpochView (..)
  , Session
  , View (..)
  , sSrc
  , viewSession
  )

-- | One decoded command line. @Nothing@ marks @quit@.
newtype Incoming = Incoming (Maybe Command)

instance Aeson.FromJSON Incoming where
  parseJSON = Aeson.withObject "command" $ \o -> do
    cmd <- o .: "cmd"
    Incoming <$> case (cmd :: String) of
      "quit" -> pure Nothing
      "env" -> pure (Just Env)
      "step-into" -> pure (Just StepInto)
      "step-over" -> pure (Just StepOver)
      "back" -> pure (Just Back)
      "nav" -> Just . Nav <$> o .: "index"
      "jump" -> Just . JumpTo <$> o .: "index"
      "select-epoch" -> Just . SelectEpoch <$> o .: "index"
      "breakpoint" -> Just . SetBreakpoint <$> o .: "expr"
      "eval" -> Just . Eval . maybe "" id <$> o .:? "expr"
      other -> fail ("unknown command: " ++ other)

readyFrame :: VerdictView -> Session -> Aeson.Value
readyFrame vv sess =
  Aeson.object
    ( [ "type" .= ("ready" :: String)
      , "verdict" .= verdictJson vv
      , "source" .= unlines (sSrc sess)
      ]
        ++ viewPairs sess []
    )

stateFrame :: Session -> [String] -> Aeson.Value
stateFrame sess out =
  Aeson.object (("type" .= ("state" :: String)) : viewPairs sess out)

errorFrame :: String -> Aeson.Value
errorFrame msg = Aeson.object ["type" .= ("error" :: String), "message" .= msg]

doneFrame :: Aeson.Value
doneFrame = Aeson.object ["type" .= ("done" :: String)]

verdictJson :: VerdictView -> Aeson.Value
verdictJson vv =
  Aeson.object
    [ "status" .= vvStatus vv
    , "depth" .= vvDepth vv
    , "reason" .= vvReason vv
    ]

viewPairs :: Session -> [String] -> [Pair]
viewPairs sess out =
  [ "epochs" .= map epochJson (vEpochs v)
  , "current_epoch" .= vCurEpoch v
  , "current" .= fmap curJson (vCurrent v)
  , "steps" .= map actionJson (vSteps v)
  , "jumps" .= map actionJson (vJumps v)
  , "env" .= vEnv v
  , "at_end" .= vAtEnd v
  , "can_back" .= vCanBack v
  , "output" .= out
  ]
  where
    v = viewSession sess

epochJson :: EpochView -> Aeson.Value
epochJson e =
  Aeson.object
    [ "index" .= evNum e
    , "dropped" .= evDrop e
    , "active" .= evActive e
    , "events" .= evCount e
    ]

actionJson :: ActionView -> Aeson.Value
actionJson a = Aeson.object ["index" .= avIndex a, "label" .= avLabel a]

curJson :: CurView -> Aeson.Value
curJson c =
  Aeson.object
    [ "label" .= cvLabel c
    , "phase" .= cvPhase c
    , "line" .= cvLine c
    , "summary" .= cvSummary c
    ]
