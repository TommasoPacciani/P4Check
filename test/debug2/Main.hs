{-# LANGUAGE GHC2024 #-}

-- | Headless smoke for the src2 MVD TUI debugger port: the brick frontend is
-- interactive, but the debugger's load path, Euler-tour event linearization,
-- expression-eval bridge, and breakpoint automaton are pure and tested here
-- without a terminal. Reuses the executable's own modules (CLI/P4/P4Breakpoint/
-- Render) via a shared @hs-source-dirs@.
module Main (main) where

import qualified Data.Set as Set
import Data.List (find, isInfixOf, nub)
import Data.Maybe (listToMaybe)
import System.FilePath ((</>), (<.>))
import Test.Tasty
import Test.Tasty.HUnit

import MVD.Temporal
  ( DebugAction (..)
  , DebugConfig (..)
  , STR (..)
  , maybeTraceEntryConfig
  , topReducedMultiverseDebuggerTemporalState
  )
import Runtime.Monad (Step (..), StepLabel (..))

import CLI (loadStepTree, loadVerifyReplay, LoadResult (..), VerdictView (..), SpecFormat (..), Backend (..))
import P4 (Event (..), Phase (..), eulerEvents, p4STR)
import P4Breakpoint (BPReduction (..), P4Breakpoint, injectP4, parseBreakpoint)
import qualified P4Breakpoint as BP
import MVD.Debugger (DebugLang (..))
import Session
  ( Command (..)
  , CurView (..)
  , ActionView (..)
  , Epoch (..)
  , View (..)
  , mkSession
  , runCommand
  , viewSession
  )
import Runtime.Env (CPInputModel (..), ActionLifetime (..))
import Frontend
  ( TurnStatus (..)
  , Turn (..)
  , feEndMark
  , feState
  , jsonFrontend
  , stepFrontend
  , textFrontend
  )
import Wire (stateFrame)
import qualified Data.Aeson as Aeson
import qualified Data.ByteString.Lazy.Char8 as BL

includeDir :: FilePath
includeDir = "src2/P4/p4_include"

fixtures :: FilePath
fixtures = "test" </> "own" </> "fixtures"

main :: IO ()
main = do
  let p4 = fixtures </> "for_classic" <.> "p4"
      stf = fixtures </> "for_classic" <.> "stf"
  loaded <- loadStepTree [includeDir] p4 stf
  defaultMain $ testGroup "debug2"
    [ testCase "load + euler tour + eval bridge + StepInto breakpoint" $
        case loaded of
          Left err -> assertFailure ("loadStepTree failed: " ++ err)
          Right (root, nodeEval, _src) -> do
            case eulerEvents nodeEval root of
              Left err -> assertFailure err
              Right events -> case events of
                [] -> assertFailure "euler tour is empty"
                e0 : _ -> do
                  assertEqual "first event enters the program root" (Just StepProgram) (evLabel e0)
                  assertEqual "first event is an Enter" Enter (evPhase e0)
                  assertBool
                    "trace linearizes a control block (a StepControl node appears)"
                    (any (isControl . evLabel) events)
                  -- This event is inside the loop body, where the local @i@ is
                  -- live. Both expressions must use the event's runtime scope.
                  loopEvent <- maybe (assertFailure "no loop-body statement where i == 8w1" >> fail "unreachable") pure $
                    find (\ev -> evLabel ev == Just StepStatement && evalExpr ev "i == 8w1" == "True") events
                  assertBool "loop lookup occurs after execution has entered the trace" (evIndex loopEvent > 0)
                  assertEqual "loop-local lookup resolves i" "True" (evalExpr loopEvent "i == 8w1")
                  assertEqual "nested header-field lookup resolves h.h.n" "True" (evalExpr loopEvent "h.h.n == 8w5")
                  -- The breakpoint automaton composed with the subject: StepInto from
                  -- the program root must advance the cursor past index 0.
                  let bridge = topReducedMultiverseDebuggerTemporalState injectP4 (p4STR events) BP.StepInto BPReduction
                  case Set.toList (strInitial bridge) of
                    [] -> assertFailure "bridge has no initial configuration"
                    (raw : _) -> do
                      let settle dc = case [s | s@(Select _) <- Set.toList (strActions bridge dc)] of
                            [s] -> maybe dc settle (listToMaybe (Set.toList (strExecute bridge s dc)))
                            _   -> dc
                          dc0 = settle raw
                          startIx = maybe (-1) evIndex (maybeTraceEntryConfig (current dc0))
                      case Set.toList (strExecute bridge RunToBreakpoint dc0) of
                        (dc' : _) -> case maybeTraceEntryConfig (current dc') of
                          Just ev -> assertBool "StepInto advanced the cursor" (evIndex ev > startIx)
                          Nothing -> assertFailure "StepInto landed on no configuration"
                        [] -> assertFailure "StepInto produced no successor"
      , testCase "Euler construction rejects a trace node without its pre-state" $
          case loaded of
            Left err -> assertFailure ("loadStepTree failed: " ++ err)
            Right (root, nodeEval, _src) ->
              case eulerEvents nodeEval (root {stepBefore = Nothing}) of
                Left err -> assertBool "diagnostic identifies the missing pre-state" ("missing pre-state" `isInfixOf` err)
                Right _ -> assertFailure "expected a missing-pre-state diagnostic"
    , testCase "parseBreakpoint rejects malformed input" $
        case parseBreakpoint "@@@ not a breakpoint @@@" of
          Left _  -> pure ()
          Right _ -> assertFailure "expected a parse rejection"
    , testCase "breakpoint language: composable forms parse; bare data + keyword needs parens" $ do
        let ok s = assertBool ("should parse: " ++ s) (either (const False) (const True) (parseBreakpoint s))
            no s = assertBool ("should reject: " ++ s) (either (const True) (const False) (parseBreakpoint s))
        mapM_ ok
          [ "std.egress_spec == 9w1"                                -- watch (bare expr)
          , "std.egress_spec == 9w1 @ MyIngress.classify.begin"     -- legacy until (bare expr @ loc)
          , "when (std.egress_spec == 9w1)"                         -- when + parenthesized data
          , "@L214"                                                 -- reach a source line
          , "@MyIngress.classify.begin"                             -- reach a named node
          , "hit @ drop_it"                                         -- reach an action
          , "(std.egress_spec == 9w1) until @MyIngress.end"         -- until over event predicates
          , "@L212 until @L214"                                     -- until with structural lhs
          , "when (std.egress_spec == 9w1) after @MyIngress.begin"  -- after gate
          , "when (std.egress_spec == 9w1) before @MyIngress.end"   -- before deadline
          , "when ((std.egress_spec == 9w1) && @L212)"              -- && compose
          , "when (@L204 || @L214)"                                 -- || compose
          , "when (!(@L204))"                                       -- negation
          ]
        mapM_ no
          [ "std.egress_spec == 9w1 after @MyIngress.begin"         -- bare data + keyword: parenthesize the data test
          , "std.egress_spec == 9w1 until @L214"
          ]
    , testCase "EXPLORE latch_buggy verify->debug walk" $ do
        let lbP4    = "webapp2" </> "example" </> "latch_buggy" <.> "p4"
            lbAlarm = "webapp2" </> "example" </> "latch_buggy.alarm" <.> "p4-ltl"
        res <- loadVerifyReplay SolverBackend NativeLtl [includeDir] lbP4 lbAlarm (CPByActions Fresh)
        case res of
          Left err -> assertFailure ("load failed: " ++ err)
          Right lr -> do
            let sess0 = mkSession lbP4 (lrSrc lr) (lrEpochs lr)
                dumpView tag out s =
                  let v = viewSession s
                      cur = maybe "<none>"
                              (\c -> cvLabel c ++ "/" ++ cvPhase c
                                     ++ " L" ++ show (cvLine c)
                                     ++ " :: " ++ cvSummary c)
                              (vCurrent v)
                      steps = [show (avIndex a) ++ ":" ++ avLabel a | a <- vSteps v]
                  in tag ++ " out=" ++ show out ++ " | cur=" ++ cur ++ " | steps=" ++ show steps
                walk 0 s acc = reverse acc
                walk n s acc =
                  let (s', out) = runCommand StepInto s
                  in walk (n - 1 :: Int) s' (dumpView "StepInto" out s' : acc)
                (_, bpOut) = runCommand (SetBreakpoint "meta.alarm_state == 1 @ MyIngress.end") sess0
            writeFile "/tmp/walk.log" $ unlines $
              [ "verdict=" ++ vvStatus (lrVerdict lr)
              , "depth=" ++ show (vvDepth (lrVerdict lr))
              , "epochs=" ++ show (length (lrEpochs lr))
              , dumpView "INIT" ([] :: [String]) sess0
              ] ++ walk 80 sess0 []
                ++ [ "BREAKPOINT(meta.alarm_state==1 @ MyIngress.end) on epoch0 out=" ++ show bpOut ]
            assertBool "dumped walk" True
    , testCase "agent REPL transport: turn framing + :state == JSON View" $
        case loaded of
          Left err -> assertFailure ("loadStepTree failed: " ++ err)
          Right (root, nodeEval, src) ->
            case eulerEvents nodeEval root of
              Left err -> assertFailure err
              Right events -> do
                let sess = mkSession "for_classic.p4" src [Epoch events False]
                -- Per-turn status (what the harness reads off the sentinel).
                assertEqual "step-into is an ok turn" TurnOk (tStatus (stepFrontend textFrontend sess "s"))
                assertEqual "garbage is an error turn" TurnError (tStatus (stepFrontend textFrontend sess "zzz!!"))
                let q = stepFrontend textFrontend sess "quit"
                assertEqual "quit is a quit turn" TurnQuit (tStatus q)
                assertEqual "quit ends the loop" Nothing (fmap (const ()) (tNext q))
                -- The framing sentinels (text frames per turn; JSON does not).
                assertEqual "ok sentinel" (Just "<<<p4dbg ok>>>") (feEndMark textFrontend TurnOk)
                assertEqual "error sentinel" (Just "<<<p4dbg error>>>") (feEndMark textFrontend TurnError)
                assertEqual "quit sentinel" (Just "<<<p4dbg quit>>>") (feEndMark textFrontend TurnQuit)
                assertEqual "json has no sentinel" Nothing (feEndMark jsonFrontend TurnOk)
                -- :state emits the EXACT bytes the JSON transport's state encoder
                -- produces — the same-source-of-truth guarantee, machine-checked.
                let st = stepFrontend textFrontend sess ":state"
                assertBool ":state keeps the session alive" (maybe False (const True) (tNext st))
                assertEqual ":state bytes == JSON-transport state bytes" (feState jsonFrontend sess) (tLines st)
                case tLines st of
                  [line] ->
                    assertEqual ":state decodes to stateFrame"
                      (Just (stateFrame sess []))
                      (Aeson.decode (BL.pack line) :: Maybe Aeson.Value)
                  _ -> assertFailure ":state must be exactly one JSON line"
    , testCase "Back walks the whole history; StepOver steps out (no dead-end)" $
        case loaded of
          Left err -> assertFailure ("loadStepTree failed: " ++ err)
          Right (root, nodeEval, src) ->
            case eulerEvents nodeEval root of
              Left err -> assertFailure err
              Right events -> do
                let sess0 = mkSession "for_classic.p4" src [Epoch events False]
                    curSum s = maybe "<none>" cvSummary (vCurrent (viewSession s))
                    stepInto s = fst (runCommand StepInto s)
                    back s = fst (runCommand Back s)
                    -- Walk Back from a deep node down to the root, collecting
                    -- each landing. The old doBack jumped to a fixed history
                    -- index, so it stuck on one node; a correct Back walks the
                    -- parent chain and lands somewhere new every step.
                    walkBack s
                      | vCanBack (viewSession s) = s : walkBack (back s)
                      | otherwise                = [s]
                    deep  = iterate stepInto sess0 !! 10
                    trail = walkBack deep
                    sums  = map curSum trail
                assertBool "a deep node can step back" (vCanBack (viewSession deep))
                assertBool "Back walks several distinct nodes (not stuck)" (length sums > 2)
                assertEqual "Back lands on a new node each step" (length sums) (length (nub sums))
                assertBool "Back terminates at the program root" (not (vCanBack (viewSession (last trail))))
                assertBool "the root is the program-begin node" ("program" `isInfixOf` curSum (last trail))
                -- StepOver at the second-to-last event is a last-child: the only
                -- events after its subtree are Leaves. The old automaton waited
                -- for an Enter and dead-ended; the fixed one steps out.
                let lastChild = iterate stepInto sess0 !! (length events - 2)
                    over      = fst (runCommand StepOver lastChild)
                assertBool "the chosen node is not already at end" (not (vAtEnd (viewSession lastChild)))
                assertBool "StepOver steps out past a last-child" (curSum over /= curSum lastChild)
    ]
  where
    isControl (Just (StepControl _)) = True
    isControl _                      = False
