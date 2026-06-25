{-# LANGUAGE GHC2024 #-}

-- | Transport-agnostic debug-session core for the src2 ('p4-core') MVD
-- debugger. This is the single seam the brick TUI, a console REPL, and the
-- JSON-over-stdio webapp frontend all reuse: each transport only (a) maps its
-- input to a 'Command' and (b) renders the 'View'. No driving logic lives in a
-- transport.
--
-- A counterexample is a sequence of epochs (one replayed packet step each); the
-- session holds one independent navigable event stream per epoch and switches
-- between them with 'SelectEpoch'. Breakpoints and stepping are scoped to the
-- active epoch.
module Session
  ( -- * Session state
    Epoch (..)
  , Session (..)
  , mkSession
    -- * Commands and the structured view
  , Command (..)
  , View (..)
  , EpochView (..)
  , ActionView (..)
  , CurView (..)
  , runCommand
  , viewSession
  ) where

import Data.Maybe (listToMaybe)
import qualified Data.Set as Set
import qualified Text.Megaparsec.Pos as Pos

import MVD.Debugger (DebugLang (..))
import MVD.Temporal
  ( DebugAction (..)
  , DebugConfig (..)
  , STR (..)
  , TraceEntry (..)
  , maybeTraceEntryConfig
  , topReducedMultiverseDebuggerTemporalState
  , traceEntryConfig
  )

import P4 (Event (..), P4Action (..), Phase (..), p4STR)
import P4Breakpoint
  ( BPReduction (..)
  , P4Breakpoint
  , eventEnv
  , eventSummary
  , injectP4
  , parseBreakpoint
  )
import qualified P4Breakpoint as BP

type DC = DebugConfig Event P4Action
type DA = DebugAction Event P4Action
type Bridge = STR DC DA

-- | One navigable epoch: the Euler-tour events of its execution-trace tree and
-- whether the packet was dropped (no present egress copy) that epoch.
data Epoch = Epoch
  { epEvents  :: [Event]
  , epDropped :: Bool
  }

-- | The live session: all epochs, the active epoch index, and the active
-- epoch's bridge + debug config. 'sBridge'\/'sDC' are always for epoch 'sCur'.
data Session = Session
  { sEpochs  :: [Epoch]
  , sCur     :: Int
  , sBridge  :: Bridge
  , sDC      :: DC
  , sSrc     :: [String]
  , sSrcName :: FilePath
  }

-- | A command issued by any transport.
data Command
  = StepInto
  | StepOver
  | Back
  | Nav Int            -- ^ select a branch option (index into 'vSteps')
  | JumpTo Int         -- ^ history jump (index into 'vJumps')
  | SelectEpoch Int
  | SetBreakpoint String
  | Env
  | Eval String
  deriving (Eq, Show)

-- | One epoch as the UI shows it in the selector strip.
data EpochView = EpochView
  { evNum    :: Int
  , evDrop   :: Bool
  , evActive :: Bool
  , evCount  :: Int
  }

-- | A navigation action offered to the user.
data ActionView = ActionView
  { avIndex :: Int
  , avLabel :: String
  }

-- | The current cursor node, rendered.
data CurView = CurView
  { cvLabel   :: String
  , cvPhase   :: String
  , cvLine    :: Maybe Int
  , cvSummary :: String
  }

-- | The structured snapshot every transport renders.
data View = View
  { vEpochs   :: [EpochView]
  , vCurEpoch :: Int
  , vCurrent  :: Maybe CurView
  , vSteps    :: [ActionView]
  , vJumps    :: [ActionView]
  , vEnv      :: [String]
  , vCurLine  :: Maybe Int
  , vAtEnd    :: Bool   -- ^ cursor is the final event of the active epoch (no step possible)
  , vCanBack  :: Bool   -- ^ the current entry has a navigable predecessor
  }

--------------------------------------------------------------------------------
-- Construction
--------------------------------------------------------------------------------

-- | Build a session from the per-epoch event streams, starting on epoch 0.
mkSession :: FilePath -> [String] -> [Epoch] -> Session
mkSession name src epochs =
  let (br, dc) = epochBridge epochs 0
   in Session
        { sEpochs = epochs
        , sCur = 0
        , sBridge = br
        , sDC = dc
        , sSrc = src
        , sSrcName = name
        }

-- | The (navigation) bridge + settled initial config for an epoch. The
-- breakpoint baked in is a harmless placeholder ('StepInto'): navigation
-- (@Select@\/@Jump@) is breakpoint-independent and 'RunToBreakpoint' is only
-- ever executed against a freshly built bp-specific bridge in 'runTo'.
epochBridge :: [Epoch] -> Int -> (Bridge, DC)
epochBridge epochs i =
  let events = maybe [] epEvents (atIndex i epochs)
      br = mkDebugger events BP.StepInto
      dc = case Set.toList (strInitial br) of
        (x : _) -> settle br x
        []      -> DebugConfig Nothing Set.empty Nothing
   in (br, dc)

mkDebugger :: [Event] -> P4Breakpoint -> Bridge
mkDebugger events bp =
  topReducedMultiverseDebuggerTemporalState injectP4 (p4STR events) bp BPReduction

-- | Auto-commit singleton pending options so a deterministic step lands in one
-- command. Genuine branches (>1 option) are left for the user.
settle :: Bridge -> DC -> DC
settle br dc =
  case [s | s@(Select _) <- Set.toList (strActions br dc)] of
    [s] -> maybe dc (settle br) (listToMaybe (Set.toList (strExecute br s dc)))
    _   -> dc

--------------------------------------------------------------------------------
-- Commands
--------------------------------------------------------------------------------

-- | Run one command, returning the updated session and any output lines.
runCommand :: Command -> Session -> (Session, [String])
runCommand cmd s = case cmd of
  StepInto          -> runTo BP.StepInto "nothing to step into (end of trace)" s
  StepOver          -> runTo BP.StepOver "nothing to step over (end of trace)" s
  Back              -> doBack s
  Nav i             -> doNav i s
  JumpTo n          -> doJump n s
  SelectEpoch n     -> selectEpoch n s
  Env               -> (s, envLines s)
  Eval e            -> (s, evalLines s e)
  SetBreakpoint txt -> case parseBreakpoint txt of
    Left e   -> (s, [e])
    Right bp -> runTo bp "breakpoint not reached before end of trace" s

doNav :: Int -> Session -> (Session, [String])
doNav i s
  | i >= 0, i < length as =
      case Set.toList (strExecute br (as !! i) (sDC s)) of
        (dc' : _) ->
          let dc'' = settle br dc'
           in (s {sDC = dc''}, ["-> " ++ maybe "<none>" renderCur (maybeTraceEntryConfig (current dc''))])
        [] -> (s, ["no successor for that action"])
  | otherwise = (s, ["index out of range"])
  where
    as = stepActions s
    br = sBridge s

doJump :: Int -> Session -> (Session, [String])
doJump n s
  | n >= 0, n < length js =
      case Set.toList (strExecute (sBridge s) (js !! n) (sDC s)) of
        (dc' : _) -> (s {sDC = dc'}, ["jumped to history " ++ show n])
        []        -> (s, ["jump failed"])
  | otherwise = (s, ["history index out of range"])
  where
    js = jumpActions s

doBack :: Session -> (Session, [String])
doBack s = case current (sDC s) of
  Just (Child _ _ parent) ->
    case Set.toList (strExecute (sBridge s) (Jump parent) (sDC s)) of
      (dc' : _) -> (s {sDC = dc'}, ["back to " ++ maybe "<none>" renderCur (maybeTraceEntryConfig (current dc'))])
      []        -> (s, ["back failed"])
  _ -> (s, ["already at the start of history"])

-- | Run the active epoch to a breakpoint via the framework's
-- 'RunToBreakpoint': rebuild the composition for @bp@, execute it, land on the
-- result. @miss@ is shown when nothing new is reached.
runTo :: P4Breakpoint -> String -> Session -> (Session, [String])
runTo bp miss s =
  case listToMaybe (Set.toList (strExecute br RunToBreakpoint (sDC s))) of
    Just dc'
      | current dc' /= current (sDC s) ->
          (s {sBridge = br, sDC = dc'}, report dc')
    _ -> (s, [miss])
  where
    br = mkDebugger (activeEvents s) bp
    report dc' =
      maybe [] (\ev -> eventSummary ev : lines (eventEnv ev)) (maybeTraceEntryConfig (current dc'))

selectEpoch :: Int -> Session -> (Session, [String])
selectEpoch n s
  | n >= 0, n < length (sEpochs s) =
      let (br, dc) = epochBridge (sEpochs s) n
          dropTag = if maybe False epDropped (atIndex n (sEpochs s)) then " (dropped)" else ""
       in (s {sCur = n, sBridge = br, sDC = dc}, ["epoch " ++ show n ++ dropTag])
  | otherwise = (s, ["epoch index out of range"])

envLines :: Session -> [String]
envLines s = maybe ["<no current state>"] (lines . printEnv) (cursor s)

evalLines :: Session -> String -> [String]
evalLines s e = maybe ["<no current state>"] (\c -> lines (evalExpr c e)) (cursor s)

--------------------------------------------------------------------------------
-- View
--------------------------------------------------------------------------------

viewSession :: Session -> View
viewSession s =
  View
    { vEpochs =
        [ EpochView i (epDropped ep) (i == sCur s) (length (epEvents ep))
        | (i, ep) <- zip [0 ..] (sEpochs s)
        ]
    , vCurEpoch = sCur s
    , vCurrent = mkCur <$> cursor s
    , vSteps = [ActionView i (showAct a) | (i, a) <- zip [0 ..] (stepActions s)]
    , vJumps = [ActionView i (showAct a) | (i, a) <- zip [0 ..] (jumpActions s)]
    , vEnv = envLines s
    , vCurLine = curLine s
    , vAtEnd = maybe True (\ev -> evIndex ev + 1 >= length (activeEvents s)) (cursor s)
    , vCanBack = case current (sDC s) of
        Just (Child {}) -> True
        _               -> False
    }
  where
    mkCur ev =
      CurView
        { cvLabel = maybe "step" show (evLabel ev)
        , cvPhase = show (evPhase ev)
        , cvLine = lineOf ev
        , cvSummary = eventSummary ev
        }

--------------------------------------------------------------------------------
-- Internals
--------------------------------------------------------------------------------

cursor :: Session -> Maybe Event
cursor s = maybeTraceEntryConfig (current (sDC s))

curLine :: Session -> Maybe Int
curLine s = cursor s >>= lineOf

lineOf :: Event -> Maybe Int
lineOf ev = (Pos.unPos . Pos.sourceLine) <$> evLoc ev

activeEvents :: Session -> [Event]
activeEvents s = maybe [] epEvents (atIndex (sCur s) (sEpochs s))

-- | Pending branch selections only (singletons are auto-committed by 'settle').
stepActions :: Session -> [DA]
stepActions s = [a | a@(Select _) <- Set.toList (strActions (sBridge s) (sDC s))]

-- | Visited-history jump actions.
jumpActions :: Session -> [DA]
jumpActions s = [a | a@(Jump _) <- Set.toList (strActions (sBridge s) (sDC s))]

showAct :: DA -> String
showAct = \case
  Step a   -> "step " ++ showAction a
  Select c -> "enter " ++ renderCur c
  Jump e   -> "jump " ++ renderCur (traceEntryConfig e)
  _        -> ""

showAction :: P4Action -> String
showAction Advance = "next event"

renderCur :: Event -> String
renderCur ev =
  maybe "step" show (evLabel ev)
    ++ " @ L"
    ++ maybe "?" show (lineOf ev)
    ++ phase
  where
    phase = case evPhase ev of
      Enter -> " [enter]"
      Leave -> " [leave]"

atIndex :: Int -> [a] -> Maybe a
atIndex i = listToMaybe . drop i
