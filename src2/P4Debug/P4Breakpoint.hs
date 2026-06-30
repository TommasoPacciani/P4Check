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
  , EventPred (..)
  , BPReduction (..)
  , injectP4
  , parseBreakpoint
  , eventSummary
  , eventEnv
  ) where

import qualified Data.Set as Set
import Control.Applicative ((<|>))
import Control.Monad.Combinators.Expr (Operator (..), makeExprParser)
import Text.Megaparsec (choice, eof, many, try)
import Text.Megaparsec.Char (char)
import qualified Text.Megaparsec.Char.Lexer as L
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

-- | A debugger breakpoint: a matcher over the event stream with a single
-- landing anchor, compiled to an automaton ('breakpointISTR') and searched by
-- 'dfsTrace'. The structural navigators 'StepInto' \/ 'StepOver' are instances.
--
--   * @When p@     — land on the first event where @p@ holds (a watchpoint).
--   * @Until p q@  — @p@ holds until @q@ is reached; land on @p@'s rising edge
--                    (the legacy @e \@ loc@ breakpoint).
--   * @After g b@  — ignore events until @g@ first holds, then run @b@.
--   * @Before b g@ — @b@ must fire at or before @g@, else the breakpoint misses.
data P4Breakpoint
  = When EventPred
  | Until EventPred EventPred
  | After EventPred P4Breakpoint
  | Before P4Breakpoint EventPred
  | StepInto
  | StepOver

-- | A predicate on a single event: a structural test (a named node + begin \/
-- end, or a source line) or a data test (a P4 boolean expression over the
-- event's runtime state), closed under boolean combination. Structural and data
-- atoms compose with the same operators because both are just event predicates.
data EventPred
  = AtLoc Spec.Loc
  | AtLine Int
  | Data P4.Expression
  | And EventPred EventPred
  | Or EventPred EventPred
  | Not EventPred
  | PTrue

-- | Parse the breakpoint language. A data test is a P4 boolean expression; a
-- structural test is @\@\<loc\>.begin|end@ or @\@L\<n\>@. Concrete syntax:
--
-- > <expr>                       -- watchpoint: stop where the data test first holds
-- > <expr> @ <loc>.begin|end     -- legacy until-combinator (lands on rising edge)
-- > when <pred>                  -- watchpoint on any event predicate
-- > @<loc>.begin|end | @L<n>     -- reach a named node / a source line
-- > <pred> until <pred>          -- until-combinator (lands on the rising edge)
-- > hit @ <action>               -- reach an action's entry
-- > <bp> after <pred>            -- gate: only after <pred> first holds
-- > <bp> before <pred>           -- deadline: must fire at/before <pred>
--
-- A @\<pred\>@ is @(\<expr\>)@, @\@\<loc\>@, @\@L\<n\>@, @true@, or these joined
-- by @&&@ \/ @||@ \/ @!@. A bare @\<expr\>@ stands alone or before @\@@; to use a
-- data test with @after@ \/ @before@ \/ @until@ it must be parenthesized, so the
-- expression parser is always delimited (by @\@@, end-of-input, or @)@).
parseBreakpoint :: String -> Either String P4Breakpoint
parseBreakpoint src =
  case Parser.parse (Parser.sc *> breakpoint <* eof) "<breakpoint>" src of
    Left _  -> Left "breakpoint parse error"
    Right b -> Right b

breakpoint :: Parser.Parser P4Breakpoint
breakpoint = do
  core <- bpCore
  mods <- many bpMod
  pure (foldl (\b f -> f b) core mods)
  where
    bpMod =
      choice
        [ (\g b -> After g b) <$> (Parser.s "after" *> eventPred)
        , (\g b -> Before b g) <$> (Parser.s "before" *> eventPred)
        ]

bpCore :: Parser.Parser P4Breakpoint
bpCore =
  choice
    [ hitCore
    , When <$> (Parser.s "when" *> eventPred)
    , try exprCore
    , predCore
    ]
  where
    hitCore = do
      _ <- Parser.s "hit"
      _ <- Parser.s "@"
      first <- Parser.iDENTIFIER
      rest <- many (Parser.s "." *> Parser.iDENTIFIER)
      pure (When (AtLoc (Spec.Begin (Spec.Action (last (first : rest))))))
    -- A bare (unparenthesized) data expression: a watchpoint, or the legacy
    -- @e \@ loc@ form. Delimited by @\@@ or end-of-input; to compose a data test
    -- with @after@ \/ @before@ \/ @until@, parenthesize it (see 'predCore').
    exprCore = do
      e <- P4.locVal <$> Parser.expressionNoLogical
      choice
        [ Until (Data e) <$> (Parser.s "until" *> eventPred)
        , (\l -> Until (Data e) (AtLoc l)) <$> (Parser.s "@" *> Spec.loc)
        , pure (When (Data e))
        ]
    predCore = do
      p <- eventPred
      choice
        [ Until p <$> (Parser.s "until" *> eventPred)
        , (\l -> Until p (AtLoc l)) <$> (Parser.s "@" *> Spec.loc)
        , pure (When p)
        ]

eventPred :: Parser.Parser EventPred
eventPred = makeExprParser epAtom epOps
  where
    epOps =
      [ [Prefix (Not <$ Parser.s "!")]
      , [InfixL (And <$ Parser.s "&&")]
      , [InfixL (Or <$ Parser.s "||")]
      ]
    epAtom =
      choice
        [ try (Data . P4.locVal <$> (Parser.s "(" *> Parser.expressionNoLogical <* Parser.s ")"))
        , Parser.s "(" *> eventPred <* Parser.s ")"
        , atPred
        , PTrue <$ Parser.s "true"
        ]

-- | @\@L\<n\>@ (a source line) or @\@\<loc\>.begin|end@ (a named node).
atPred :: Parser.Parser EventPred
atPred =
  Parser.s "@"
    *> ( try (AtLine <$> (char 'L' *> Parser.lexeme L.decimal))
           <|> (AtLoc <$> Spec.loc)
       )

--------------------------------------------------------------------------------
-- The "until" automaton, run as an ISTR composed with the subject
--------------------------------------------------------------------------------

-- | Progress of a breakpoint automaton over the observed events. 'UntilCand'
-- and 'Hit' carry the landing event so the search can truncate to it; the
-- 'AfterRun' \/ 'BeforeRun' wrappers carry a composite breakpoint's sub-state.
data BPState
  = WhenSeek
  | UntilSeek
  | UntilCand Event
  | AfterGate
  | AfterRun BPState
  | BeforeRun BPState
  | Hit Event
  | Miss
  | StepSeek
  | Stepping Int
  | OverStart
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
    { istrInitial = Set.singleton (initBP bp)
    , istrActions = \_ st -> if terminal st then Set.empty else Set.singleton Observe
    , istrExecute = \Observe obs st -> Set.singleton (stepBP bp st obs)
    }
  where
    terminal = \case
      Hit _ -> True
      Miss  -> True
      _     -> False

-- | The initial automaton state for a breakpoint. A 'Before' carries its
-- sub-automaton's initial state; an 'After' gates on its predicate first.
initBP :: P4Breakpoint -> BPState
initBP = \case
  When _     -> WhenSeek
  Until _ _  -> UntilSeek
  After _ _  -> AfterGate
  Before b _ -> BeforeRun (initBP b)
  StepInto   -> StepSeek
  StepOver   -> OverStart

-- | One deterministic step of the breakpoint automaton over an observed event.
-- The subject supplies the multiverse nondeterminism; this relation is a
-- function. Composite operators bubble a sub-automaton's 'Hit' \/ 'Miss' to the
-- top via 'bubble'.
stepBP :: P4Breakpoint -> BPState -> Event -> BPState
stepBP bp st obs = case (bp, st) of
  (When p, WhenSeek) -> if predEval p obs then Hit obs else WhenSeek
  (Until p q, UntilSeek) ->
    let a = predEval p obs
        b = predEval q obs
     in if a && b then Hit obs
        else if a then UntilCand obs
        else if b then Miss
        else UntilSeek
  (Until p q, UntilCand c) ->
    let a = predEval p obs
        b = predEval q obs
     in if b && a then Hit c
        else if b then Miss
        else if a then UntilCand c
        else UntilSeek
  (After g b, AfterGate) ->
    if predEval g obs then bubble AfterRun (stepBP b (initBP b) obs) else AfterGate
  (After _ b, AfterRun inner) -> bubble AfterRun (stepBP b inner obs)
  (Before b g, BeforeRun inner) ->
    case stepBP b inner obs of
      Hit e  -> Hit e
      Miss   -> Miss
      inner' -> if predEval g obs then Miss else bubble BeforeRun inner'
  (StepInto, StepSeek)   -> Stepping (evIndex obs)
  (StepInto, Stepping i) -> if evIndex obs > i then Hit obs else Stepping i
  (StepOver, OverStart)  -> if evPhase obs == Leave then OverOut else OverSeek (evPath obs)
  (StepOver, OverSeek p) -> if evPath obs == p && evPhase obs == Leave then OverOut else OverSeek p
  (StepOver, OverOut)    -> Hit obs
  (_, other)             -> other
  where
    bubble _ (Hit e) = Hit e
    bubble _ Miss    = Miss
    bubble f s       = f s

-- | Evaluate an event predicate against one event: structural location \/ line
-- tests and data-expression tests, freely combined.
predEval :: EventPred -> Event -> Bool
predEval p ev = case p of
  AtLoc l  -> atLoc l ev
  AtLine n -> (Pos.unPos . Pos.sourceLine <$> evLoc ev) == Just n
  Data e   -> predHolds e ev
  And a b  -> predEval a ev && predEval b ev
  Or a b   -> predEval a ev || predEval b ev
  Not a    -> not (predEval a ev)
  PTrue    -> True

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
