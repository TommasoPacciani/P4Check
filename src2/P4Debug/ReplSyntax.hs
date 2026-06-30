{-# LANGUAGE GHC2024 #-}

-- | The text command grammar for the agent REPL transport — the surface dual of
-- the JSON codec in "Wire". One parsed line maps to a 'Session.Command' (or to a
-- transport meta-action the REPL loop handles). Shared so the REPL and the brick
-- TUI parse the same grammar and cannot drift.
module ReplSyntax
  ( ReplInput (..)
  , parseReplLine
  , helpText
  ) where

import Text.Read (readMaybe)

import Session (Command (..))

-- | One parsed REPL line. Only 'RCmd' reaches 'Session.runCommand'; the rest are
-- transport concerns the loop renders directly.
data ReplInput
  = RCmd Command
  | RQuit
  | RHelp
  | RState        -- ^ @:state@ — emit the webapp's exact JSON frame
  | RBlank
  | RBad String
  deriving (Eq, Show)

-- | Parse one line of REPL input. Mirrors the grammar the brick TUI's command
-- box accepts; the @[@\/@]@ epoch-cycle sugar stays TUI-local (the REPL uses
-- @epoch \<n\>@).
parseReplLine :: String -> ReplInput
parseReplLine line = case words line of
  [] -> RBlank
  ("q" : _) -> RQuit
  ("quit" : _) -> RQuit
  ("help" : _) -> RHelp
  (":state" : _) -> RState
  ("s" : _) -> RCmd StepInto
  ("o" : _) -> RCmd StepOver
  ("b" : _) -> RCmd Back
  ("env" : _) -> RCmd Env
  ("eval" : r) -> RCmd (Eval (unwords r))
  ("bp" : r) -> RCmd (SetBreakpoint (unwords r))
  ("epoch" : n : _) | Just k <- readMaybe n -> RCmd (SelectEpoch k)
  ("j" : n : _) | Just k <- readMaybe n -> RCmd (JumpTo k)
  [t] | Just i <- readMaybe t -> RCmd (Nav i)
  _ -> RBad line

-- | The self-documenting grammar, printed by @help@ and on startup.
helpText :: [String]
helpText =
  [ "commands:"
  , "  s              step into (run to next event)"
  , "  o              step over"
  , "  b              back (history)"
  , "  <n>            select branch option n (from the numbered 'steps')"
  , "  j <n>          jump to history entry n"
  , "  epoch <n>      switch to epoch n"
  , "  bp <pred>      set a breakpoint and run to it. forms:"
  , "                   <expr>                 watch: stop where the data test first holds"
  , "                   <expr> @ <loc>         until: holds until <loc>; land on the rising edge"
  , "                   @<loc>.begin|end       reach a named node;  @L<n>  reach a source line"
  , "                   <pred> until <pred>    until-combinator over event predicates"
  , "                   hit @ <action>         reach an action's entry"
  , "                   <bp> after <pred>      gate: only after <pred> first holds"
  , "                   <bp> before <pred>     deadline: must fire at/before <pred>"
  , "                 a <pred> is (<expr>) | @<loc> | @L<n> | true, joined by && || ! ;"
  , "                 parenthesize a data test to use it with after/before/until"
  , "  env            print the current node's variable environment"
  , "  eval <expr>    evaluate a P4 expression at the current node"
  , "  :state         emit the structured JSON state (same as the webapp)"
  , "  help           show this help"
  , "  q | quit       exit"
  ]
