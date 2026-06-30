{-# LANGUAGE GHC2024 #-}

-- | The transport seam for the verify→debug frontends. Both the JSON-over-stdio
-- transport (which @webapp2@ drives) and the agent text REPL are 'Frontend'
-- values plugged into one shared 'runFrontend' loop. No driving logic lives
-- here — a turn is @decode → (runCommand | meta) → render → end-mark@ over the
-- shared 'Session' core, so the only difference between the web and the agent is
-- which 'Frontend' is selected.
module Frontend
  ( Frontend (..)
  , FrontStep (..)
  , TurnStatus (..)
  , Turn (..)
  , stepFrontend
  , runFrontend
  , jsonFrontend
  , textFrontend
  , renderView
  ) where

import Control.Exception (IOException, catch)
import qualified Data.Aeson as Aeson
import qualified Data.ByteString.Lazy.Char8 as BL
import System.IO (BufferMode (..), hFlush, hSetBuffering, stdin, stdout)

import CLI (VerdictView (..))
import Session
  ( ActionView (..)
  , Command
  , CurView (..)
  , EpochView (..)
  , Session
  , View (..)
  , runCommand
  , viewSession
  )
import qualified ReplSyntax as R
import Wire (Incoming (..), doneFrame, errorFrame, readyFrame, stateFrame)

-- | The outcome word a turn reports to an autonomous harness via the end-mark.
data TurnStatus = TurnOk | TurnError | TurnQuit
  deriving (Eq, Show)

-- | What one decoded input line asks the loop to do.
data FrontStep
  = FRun Command                  -- ^ run a 'Command' through 'Session.runCommand'
  | FMetaState                    -- ^ emit the structured JSON frame of the current session
  | FMetaLines [String] TurnStatus  -- ^ already-rendered lines (help, parse error, blank)
  | FQuit

-- | The result of one turn: the lines to print, the status, and the next
-- session ('Nothing' = the loop ends).
data Turn = Turn
  { tLines  :: [String]
  , tStatus :: TurnStatus
  , tNext   :: Maybe Session
  }

-- | A transport: how to greet, decode, render, and frame turns.
data Frontend = Frontend
  { feReady   :: VerdictView -> Session -> [String]       -- ^ startup lines
  , feDecode  :: String -> FrontStep                      -- ^ one input line
  , feRender  :: Session -> [String] -> [String]          -- ^ after an 'FRun'
  , feState   :: Session -> [String]                      -- ^ the structured frame ('FMetaState')
  , feBye     :: [String]                                 -- ^ on 'FQuit'
  , feError   :: String -> [String]                       -- ^ a load-level error (main)
  , fePrompt  :: Maybe String                             -- ^ printed before each read (cosmetic)
  , feEndMark :: TurnStatus -> Maybe String               -- ^ per-turn framing sentinel
  }

-- | Pure single-turn step. The loop and the headless transcript test share this.
stepFrontend :: Frontend -> Session -> String -> Turn
stepFrontend fe s line = case feDecode fe line of
  FQuit -> Turn (feBye fe) TurnQuit Nothing
  FMetaState -> Turn (feState fe s) TurnOk (Just s)
  FMetaLines ls st -> Turn ls st (Just s)
  FRun c ->
    let (s', out) = runCommand c s
     in Turn (feRender fe s' out) TurnOk (Just s')

-- | The shared read/eval/render loop. Reads one line, steps, prints the lines,
-- then the end-mark (if any), and recurses on the next session.
runFrontend :: Frontend -> VerdictView -> Session -> IO ()
runFrontend fe vv s0 = do
  hSetBuffering stdout LineBuffering
  hSetBuffering stdin LineBuffering
  mapM_ putStrLn (feReady fe vv s0)
  flushMark TurnOk
  loop s0
  where
    loop s = do
      maybe (pure ()) (\p -> putStr p >> hFlush stdout) (fePrompt fe)
      readLineMaybe >>= \case
        Nothing -> pure ()
        Just line -> do
          let t = stepFrontend fe s line
          mapM_ putStrLn (tLines t)
          flushMark (tStatus t)
          maybe (pure ()) loop (tNext t)
    flushMark st = do
      maybe (pure ()) putStrLn (feEndMark fe st)
      hFlush stdout

readLineMaybe :: IO (Maybe String)
readLineMaybe = (Just <$> getLine) `catch` \(_ :: IOException) -> pure Nothing

--------------------------------------------------------------------------------
-- JSON transport (today's verify-debug-frontend2 behaviour; webapp2 drives it)
--------------------------------------------------------------------------------

jsonFrontend :: Frontend
jsonFrontend =
  Frontend
    { feReady = \vv s -> [enc (readyFrame vv s)]
    , feDecode = \line -> case Aeson.eitherDecode' (BL.pack line) of
        Left err -> FMetaLines [enc (errorFrame err)] TurnError
        Right (Incoming Nothing) -> FQuit
        Right (Incoming (Just c)) -> FRun c
    , feRender = \s out -> [enc (stateFrame s out)]
    , feState = \s -> [enc (stateFrame s [])]
    , feBye = [enc doneFrame]
    , feError = \msg -> [enc (errorFrame msg)]
    , fePrompt = Nothing
    , feEndMark = const Nothing  -- one JSON object per line IS the frame
    }
  where
    enc = BL.unpack . Aeson.encode

--------------------------------------------------------------------------------
-- Text REPL transport (the agent-facing dual; sentinel-framed)
--------------------------------------------------------------------------------

-- | The reserved end-of-turn sentinel. An agent frames turns by reading lines
-- until one equals @"<<<p4dbg " ++ word ++ ">>>"@; the status word is the turn
-- outcome. The token never appears in rendered debugger output, and the @:state@
-- JSON is a single line, so neither can collide with the marker.
textFrontend :: Frontend
textFrontend =
  Frontend
    { feReady = \vv s ->
        ["verdict: " ++ verdictLine vv, ""] ++ R.helpText ++ ["", "current state:"] ++ renderView (viewSession s)
    , feDecode = \line -> case R.parseReplLine line of
        R.RCmd c -> FRun c
        R.RQuit -> FQuit
        R.RHelp -> FMetaLines R.helpText TurnOk
        R.RState -> FMetaState
        R.RBlank -> FMetaLines [] TurnOk
        R.RBad l -> FMetaLines ["unrecognized: " ++ l, "type 'help' for commands"] TurnError
    , feRender = \s out -> renderView (viewSession s) ++ outBlock out
    , feState = \s -> [enc (stateFrame s [])]
    , feBye = ["bye"]
    , feError = \msg -> ["error: " ++ msg]
    , fePrompt = Just "p4dbg> "
    , feEndMark = \st -> Just ("<<<p4dbg " ++ statusWord st ++ ">>>")
    }
  where
    enc = BL.unpack . Aeson.encode
    statusWord = \case
      TurnOk -> "ok"
      TurnError -> "error"
      TurnQuit -> "quit"
    outBlock [] = []
    outBlock ls = "output:" : map ("  " ++) ls

verdictLine :: VerdictView -> String
verdictLine vv =
  vvStatus vv ++ maybe "" (\d -> " (k=" ++ show d ++ ")") (vvDepth vv) ++ ": " ++ vvReason vv

-- | Render the structured 'View' as compact, deterministic, greppable text —
-- the output dual of 'Wire.viewPairs'. @vEnv@\/@cvSummary@ already carry rendered
-- strings from 'Session'; this only frames them.
renderView :: View -> [String]
renderView v =
  [ "epoch " ++ show (vCurEpoch v) ++ "/" ++ show (max 0 (length (vEpochs v) - 1))
  , "epochs: " ++ unwords (map chip (vEpochs v))
  , "current: " ++ maybe "<none>" cur (vCurrent v)
  ]
    ++ ["steps:" | not (null (vSteps v))]
    ++ ["  " ++ show (avIndex a) ++ ") " ++ avLabel a | a <- vSteps v]
    ++ ["env:"]
    ++ map ("  " ++) (vEnv v)
  where
    chip e =
      (if evActive e then "[*" else "[ ")
        ++ show (evNum e)
        ++ (if evDrop e then " drop" else "")
        ++ " "
        ++ show (evCount e)
        ++ "ev]"
    cur c =
      cvLabel c
        ++ " @L"
        ++ maybe "?" show (cvLine c)
        ++ " ["
        ++ cvPhase c
        ++ "] — "
        ++ cvSummary c
