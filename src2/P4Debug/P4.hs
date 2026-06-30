{-# LANGUAGE GHC2024 #-}

-- | P4 subject-language instance for the MVD debugger, ported onto src2
-- ('p4-core'). The concrete execution 'Step' tree is linearized by an Euler tour
-- into a sequence of 'Event's: each node contributes an @Enter@ event (its
-- pre-state) and a @Leave@ event (its post-state). A subject configuration is one
-- such 'Event'; the single action 'Advance' moves to the next event.
--
-- Unlike the old build, expression evaluation does NOT touch the architecture
-- extension @x@ or the evaluator directly: each 'Event' carries the @x@-free
-- 'NodeExprEval' closure (built once by 'Driver.replayTracedPrepared'), which
-- reuses the real elaborator + evaluator against the event's own 'RuntimeState'.
module P4
  ( Phase (..)
  , Event (..)
  , P4Action (..)
  , eulerEvents
  , p4STR
  ) where

import Data.Maybe (listToMaybe)
import Data.Ord (comparing)
import qualified Data.Set as Set
import Text.Megaparsec (eof, errorBundlePretty)

import Grisette.Unified (EvalModeTag (..))

import MVD.Debugger (DebugLang (..))
import MVD.Temporal (STR (..))

import qualified Surface.Ast as P4
import qualified Surface.Parser as Parser
import Runtime.Env (RuntimeState)
import Runtime.Monad (Step (..), StepLabel)
import Driver.DebugExpr (NodeExprEval)

import Render (showEnvVars, showVal)

-- | Which side of a node an event observes: its pre-state or its post-state.
data Phase = Enter | Leave
  deriving (Eq, Ord, Show)

-- | The single semantic action: advance one Euler-tour event.
data P4Action = Advance
  deriving (Eq, Ord, Show)

-- | One position in the linear Euler tour. 'Eq'\/'Ord' compare the index only,
-- giving cheap set membership without comparing runtime states.
data Event = Event
  { evIndex :: Int
  , evPath  :: [Int]
  , evPhase :: Phase
  , evLabel :: Maybe StepLabel
  , evLoc   :: Maybe P4.Location
  , evState :: RuntimeState 'C
  , evEval  :: NodeExprEval
  }

instance Eq Event where
  a == b = evIndex a == evIndex b

instance Ord Event where
  compare = comparing evIndex

-- | Inspection interface: print the environment and evaluate an expression
-- against the event's runtime state (both read-only). Evaluation parses the
-- surface expression with the real parser and routes it through the event's
-- 'NodeExprEval'.
instance DebugLang Event where
  printEnv = showEnvVars . evState
  evalExpr ev src =
    case Parser.parse (Parser.sc *> Parser.expressionNoLogical <* eof) "<eval>" src of
      Left e -> "<parse error: " ++ errorBundlePretty e ++ ">"
      Right (P4.Located loc e) ->
        case evEval ev (evState ev) loc e of
          Left err -> "<error: " ++ err ++ ">"
          Right v  -> showVal v

-- | Euler tour of the execution tree: enter (pre-state) then children then leave
-- (post-state). Every concrete trace node must have recorded its pre-state;
-- failure to do so is a malformed trace, not a reason to observe its post-state.
eulerEvents :: NodeExprEval -> Step 'C (RuntimeState 'C) -> Either String [Event]
eulerEvents nodeEval root = zipWith (\i e -> e {evIndex = i}) [0 ..] <$> go [] root
  where
    go path s = do
      before <- maybe (Left ("eulerEvents: missing pre-state at path " ++ show path ++ ", label " ++ show (stepLabel s))) Right (stepBefore s)
      children <- concat <$> traverse (\(k, c) -> go (path ++ [k]) c) (zip [0 :: Int ..] (stepChildren s))
      pure $
        Event 0 path Enter (stepLabel s) (stepLoc s) before nodeEval
          : children
          ++ [Event 0 path Leave (stepLabel s) (stepLoc s) (stepAfter s) nodeEval]

-- | The subject transition relation over the linear event sequence: a single
-- 'Advance' action whose successor is the next event (a singleton set today).
p4STR :: [Event] -> STR Event P4Action
p4STR events =
  STR
    { strInitial = maybe Set.empty Set.singleton (listToMaybe events)
    , strActions = \ev -> if evIndex ev + 1 < total then Set.singleton Advance else Set.empty
    , strExecute = \Advance ev ->
        case drop (evIndex ev + 1) events of
          next : _ -> Set.singleton next
          []       -> Set.empty
    }
  where
    total = length events
