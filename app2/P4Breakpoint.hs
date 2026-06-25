{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}

-- | P4 breakpoint language for the MVD debugger, ported onto src2 ('p4-core').
--
-- A breakpoint is a 'Verify.Spec' atom @e \@ loc@ — the SAME @E@\/@Loc@ the
-- verifier parses for @.p4-ltl@ properties, so the two cannot drift. Its
-- semantics is the "until": @e@ holds until location @loc@ is reached; the
-- debugger lands on the rising-edge event where @e@ first became true. The
-- breakpoint is a genuine automaton ('breakpointISTR') composed with the P4
-- subject and searched by a DFS emptiness checker ('dfsTrace').
--
-- Atom evaluation reuses the event's 'NodeExprEval' (the real elaborator +
-- evaluator); @atLoc@ matches the event's 'StepLabel' \/ 'Phase' against the
-- spec 'Spec.Loc'.
module P4Breakpoint
  ( P4Breakpoint (..)
  , BPReduction (..)
  , injectP4
  , parseBreakpoint
  , eventSummary
  , eventEnv
  ) where

import qualified Data.Set as Set
import Text.Megaparsec.Pos (initialPos)
import qualified Text.Megaparsec.Pos as Pos

import MVD.Temporal (EmptinessChecker, ISTR (..), Reduce (..), TR (..))

import qualified Surface.Ast as P4
import qualified Surface.Parser as Parser
import qualified Verify.Spec as Spec
import Runtime.Monad (StepLabel (..))
import Runtime.Value (Value (..))

import P4 (Event (..), Phase (..))
import Render (showEnvVars)

-- | A breakpoint: the location "until" @e \@ loc@, or one of the two structural
-- navigation breakpoints. 'StepInto' lands one subject step ahead; 'StepOver'
-- lands past the current node's subtree.
data P4Breakpoint = Until P4.Expression Spec.Loc | StepInto | StepOver

-- | Parse @e \@ loc.begin|end@ (or @hit \@ action@) with the spec parser.
parseBreakpoint :: String -> Either String P4Breakpoint
parseBreakpoint src =
  case Parser.parse Spec.specification "<breakpoint>" src of
    Left _  -> Left "breakpoint parse error"
    Right e ->
      maybe (Left "unsupported breakpoint: use  e @ loc.begin|end  or  hit @ action") Right (fromSpecAtom e)
  where
    fromSpecAtom = \case
      Spec.Term expr loc -> Just (Until expr loc)
      -- @hit \@ action@ lands where the action's trace node is entered.
      Spec.Hit action -> Just (Until (P4.Literal (P4.VBool True)) (Spec.Begin (Spec.Action action)))
      _ -> Nothing

--------------------------------------------------------------------------------
-- The "until" automaton, run as an ISTR composed with the subject
--------------------------------------------------------------------------------

-- | Progress of a breakpoint automaton over the observed events. 'Candidate' and
-- 'Hit' carry the landing event so the search can truncate to it.
data BPState
  = Seeking
  | Candidate Event
  | Hit Event
  | Miss
  | Stepping Int
  | OverSeek [Int]
  | OverOut
  deriving (Eq, Ord)

data BPAction = Observe
  deriving (Eq, Ord, Show)

-- | Abstraction used for the DFS seen-set: the event index plus automaton state
-- (runtime states are never compared directly).
data BPReduction = BPReduction

instance Reduce BPReduction (Maybe Event, BPState) (Maybe Int, BPState) where
  reduceState _ (mEv, st) = (evIndex <$> mEv, st)

-- | The breakpoint language as an input-dependent transition relation that
-- observes each subject 'Event'.
breakpointISTR :: P4Breakpoint -> ISTR BPState BPAction Event
breakpointISTR bp =
  ISTR
    { istrInitial = Set.singleton Seeking
    , istrActions = \_ st -> if terminal st then Set.empty else Set.singleton Observe
    , istrExecute = \Observe obs st -> Set.singleton (advance obs st)
    }
  where
    terminal = \case
      Hit _ -> True
      Miss  -> True
      _     -> False
    advance obs st = case bp of
      Until e loc ->
        let holds = predHolds e obs
            atloc = atLoc loc obs
         in case st of
              Seeking
                | holds && atloc -> Hit obs
                | holds          -> Candidate obs
                | atloc          -> Miss
                | otherwise      -> Seeking
              Candidate c
                | atloc && holds -> Hit c
                | atloc          -> Miss
                | holds          -> Candidate c
                | otherwise      -> Seeking
              done -> done
      StepInto -> case st of
        Seeking -> Stepping (evIndex obs)
        Stepping i | evIndex obs > i -> Hit obs
        _ -> st
      StepOver -> case st of
        Seeking
          | evPhase obs == Leave -> OverOut
          | otherwise            -> OverSeek (evPath obs)
        OverSeek p
          | evPath obs == p && evPhase obs == Leave -> OverOut
          | otherwise                               -> OverSeek p
        OverOut -> Hit obs
        _ -> st

acceptingBP :: BPState -> Bool
acceptingBP = \case
  Hit _ -> True
  _     -> False

-- | Generic DFS over the composed product. On reaching an accepting state it
-- truncates the path to the rising-edge ('Candidate') event carried by 'Hit'.
dfsTrace :: EmptinessChecker (Maybe Event, BPState) (Maybe Int, BPState)
dfsTrace tr reduce = go Set.empty [(c, [c]) | c <- Set.toList (trInitial tr)]
  where
    go _ [] = []
    go seen ((c, path) : rest)
      | trAccepting tr c   = truncateHit path c
      | Set.member k seen  = go seen rest
      | otherwise          = go (Set.insert k seen) ([(c', path ++ [c']) | c' <- Set.toList (trNext tr c)] ++ rest)
      where
        k = reduce c
    truncateHit path (_, Hit ev) =
      case break (\(mEv, _) -> mEv == Just ev) path of
        (pre, x : _) -> pre ++ [x]
        (pre, [])    -> pre
    truncateHit path _ = path

-- | The breakpoint injector: the automaton, its accepting predicate, and the
-- DFS emptiness checker. The framework's
-- 'topReducedMultiverseDebuggerTemporalState' wires this against 'p4STR'.
injectP4 ::
  P4Breakpoint ->
  ( ISTR BPState BPAction Event
  , BPState -> Bool
  , EmptinessChecker (Maybe Event, BPState) (Maybe Int, BPState)
  )
injectP4 b = (breakpointISTR b, acceptingBP, dfsTrace)

--------------------------------------------------------------------------------
-- Atom evaluation
--------------------------------------------------------------------------------

predHolds :: P4.Expression -> Event -> Bool
predHolds e ev =
  case evEval ev (evState ev) bpLoc e of
    Right (VBool d b) -> d && b
    _                 -> False
  where
    bpLoc = maybe (initialPos "<bp>") id (evLoc ev)

atLoc :: Spec.Loc -> Event -> Bool
atLoc loc ev =
  phaseMatches loc (evPhase ev)
    && case (Spec.getLocName loc, labelName (evLabel ev)) of
      (Just a, Just b) -> nameEq a b
      _                -> False
  where
    phaseMatches (Spec.Begin _) Enter = True
    phaseMatches (Spec.End _) Leave   = True
    phaseMatches _ _                  = False
    -- Step labels for actions are control-qualified (e.g. @MyIngress.fwd@); a
    -- bare typed name matches the qualified label's final segment.
    nameEq a b = a == b || a == reverse (takeWhile (/= '.') (reverse b))

labelName :: Maybe StepLabel -> Maybe String
labelName = \case
  Just (StepControl n)     -> Just n
  Just (StepTable n)       -> Just n
  Just (StepAction n)      -> Just n
  Just (StepParserState n) -> Just n
  _                        -> Nothing

--------------------------------------------------------------------------------
-- Rendering (UX)
--------------------------------------------------------------------------------

-- | One-line description of where execution stopped.
eventSummary :: Event -> String
eventSummary ev =
  side ++ " " ++ lbl ++ " (L" ++ line ++ ")"
  where
    side = case evPhase ev of
      Enter -> "at begin of"
      Leave -> "at end of"
    lbl = maybe "step" showLabel (evLabel ev)
    line = maybe "?" (show . Pos.unPos . Pos.sourceLine) (evLoc ev)
    showLabel = \case
      StepProgram       -> "program"
      StepControl n     -> n
      StepAction n      -> n
      StepTable n       -> n
      StepParserState n -> "parser " ++ n
      StepStatement     -> "statement"

-- | Environment of the matched event's runtime state.
eventEnv :: Event -> String
eventEnv = showEnvVars . evState
