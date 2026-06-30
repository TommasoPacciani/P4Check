{-# LANGUAGE GHC2024 #-}

-- | End-to-end verification tests: parse a real v1model @.p4@ (through cpp) and a
-- @.p4-ltl@ temporal property, then run the k-induction engine under the
-- control-plane-independent (ByActions) models. The first target is the
-- sticky-alarm latch: its monotonicity is a genuine temporal theorem that holds
-- for every controller, so the engine should PROVE it; under the
-- control-plane-AWARE @CPByEntries@ model the S6 gate makes the same
-- property refute-only (@Unknown@).
module Main (main) where

import Test.Tasty
import Test.Tasty.HUnit

import Data.Char (isSpace)
import Data.List (isInfixOf, sort, stripPrefix)
import System.Directory (doesDirectoryExist, doesFileExist, getCurrentDirectory, listDirectory)
import System.FilePath ((</>), takeExtension, takeFileName)
import System.Exit (ExitCode(..))
import Grisette (con)
import Grisette.Unified (EvalModeTag(..))
import Text.Megaparsec (eof, errorBundlePretty, many, try)

import qualified Surface.Parser as Parser
import qualified Surface.Ast as P4

import Verify.Engine (EngineConfig(..), Verdict(..), defaultEngineConfig, verifyLTL)
import Verify.NuXmv.Extract (extractStepSystem, ExtractError)
import Verify.NuXmv.Verify (verifyLTLNuXmv)
import Verify.Solver.Tool (Version(..), parseFirstVersion, defaultToolEnv, runToolM, RawRun(..))
import Verify.Solver.Backend
import Verify.NuXmv.Runner (NuXmvConfig(..))
import Verify.NuXmv.Strategy (defaultBudget)
import Verify.NuXmv.Model
  ( SymbolicStepSystem(..), StepFrozenVar(..), StepConstraint(..), StepDomain(..)
  , StepStateVar(..), StepLabel(..), StepStateOrigin(..), p4StepErrorPolicy
  , StepSystemAnalysis(..), analyzeSymbolicStepSystem )
import Verify.NuXmv.Syntax (SmvExpr(..), SmvType(..), notE, smvIdent)
import Verify.Solver.SmtLib (renderTerm, sortOf)
import Verify.Solver.Chc (renderChcScript)
import Verify.Solver.Safety (safetyInvariant)
import Verify.Buchi (ltlNegationGba)
import Verify.Solver.Btor2 (renderBtor2, renderBtor2Gba)
import Verify.Backend.Pono (decodePono)
import Verify.Solver (SolverStatus(..), checkSat)
import Verify.Counterexample (Counterexample(..))
import Verify.Replay (ReplayEpoch(..), ReplayTrace(..), replayCounterexample)
import Verify.Spec (Binder, E, binderName, bindersToRunInput, specification, valueBinder)
import Verify.Temporal.Logic (LTL(..), ltlFormula)
import Verify.P4TVP4LTL (translate)

import qualified CoreTermTests
import qualified CoreModelTests

import Runtime.Env
  ( RunConfig(..), CPInputModel(..), ActionLifetime(..)
  , MissingInputPolicy(..), emptyControlPlaneInput, cpiTables
  , cpiReplication, ReplicationConfig(..), Replica(..), MirrorSession(..) )
import Eval.Input (RunInput(..), PacketInput(..), SeedMode(..))
import Runtime.Value (Packet(..), OutCopy(..), Value(..))
import Runtime.Monad (stepAfter)
import Runtime.Ops (mkFreshSymWordNFromIdent, toIdent)

-- | Self-contained P4 include directory, relative to the project root (which is
-- @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

fixtures :: FilePath
fixtures = "test/verify/fixtures"

main :: IO ()
main = do
  caseTree <- discoverCases
  defaultMain $ testGroup "verify" (CoreTermTests.tests : CoreModelTests.tests : handWired ++ [caseTree])

-- | The original hand-wired cases (kept verbatim; the data-driven @*.case@
-- discovery is additive, see 'discoverCases').
handWired :: [TestTree]
handWired =
  [ testGroup "p4tv-ltl translate"
      [ testCase "acceptor-style p4ltl translates (old@AtStart, Apply->Hit, CPI premise, binder)" $ do
          let p4ltl = unlines
                [ "//#LTLVariables: a:bv16"
                , "//#LTLProperty: [](AP(hdr.paxos.inst == a ==> !drop))"
                , "//#LTLFairness: [](AP(valid(hdr.paxos)))"
                , "//#CPI_SPEC: [](AP(old(hdr.paxos.msgtype) == 0 ==> Apply(acceptor_tbl_0, handle_1a)))"
                ]
          case translate (P4.Program Nothing Nothing []) p4ltl of
            Left e -> assertFailure ("translate failed: " ++ e)
            Right (binders, body) -> do
              map binderName binders @?= ["a"]
              assertBool "old(...) anchors at AtStart" ("AtStart" `isInfixOf` show body)
              assertBool "Apply(t,handle_1a) folds to Hit handle_1a"
                ("Hit \"handle_1a\"" `isInfixOf` show body)
      , testCase "apply/1 without an action is a loud Left" $
          case translate (P4.Program Nothing Nothing []) "//#LTLProperty: [](AP(apply(acceptor_tbl_0)))" of
            Left e  -> assertBool ("error names apply/1: " ++ e) ("apply/1" `isInfixOf` e)
            Right _ -> assertFailure "expected Left for apply/1"
      , testCase "p4tv register array reg_0[a] lowers to a reg.read(a) located in its declaring control" $
          case Parser.parse Parser.program "<mini>"
                 "control ig() { register<bit<16>>(1) registerRound; apply { } }" of
            Left e -> assertFailure ("parse mini-p4 failed: " ++ errorBundlePretty e)
            Right prog ->
              case translate prog "//#LTLVariables: a:bv16\n//#LTLProperty: [](AP(registerRound_0[a] >= 0))\n" of
                Left e -> assertFailure ("translate failed: " ++ e)
                Right (_, body) -> do
                  assertBool "lowers the subscript to registerRound.read(...)"
                    ("registerRound" `isInfixOf` show body && "read" `isInfixOf` show body)
                  assertBool "located at the end of the declaring control ig"
                    ("End (Id \"ig\")" `isInfixOf` show body)
      , testCase "register subscript naming no known instance fails loud" $
          case translate (P4.Program Nothing Nothing [])
                 "//#LTLVariables: a:bv16\n//#LTLProperty: [](AP(nosuchreg_0[a] >= 0))\n" of
            Left e  -> assertBool ("error names the register: " ++ e) ("nosuchreg" `isInfixOf` e)
            Right _ -> assertFailure "expected Left for unknown register"
      ]
  , testGroup "verification smoke"
      [ testCase "solver: false is UNSAT" $
          checkSat (con False) >>= \case
            SolverUnsat -> pure ()
            verdict -> assertFailure ("expected SolverUnsat, got: " ++ show verdict)
      , testCase "G(true) is proved at k=1" $ do
          eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/latch.p4")
          prog <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
          verdict <- verifyLTL (EngineConfig 1) prog (mkRunInput [] (CPByActions Fixed)) []
            (freshSymPacketInputs 64) (LTLGlobally LTLTrue)
          expectProved verdict
      , testCase "safety encoder: latch invariant is proved at k=1" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "latch.p4" "latch_invariant.p4-ltl" >>= expectProved
      , testCase "minimal forwarder: G(!drop) is proved at k=1" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "forwarder.p4" "forwarder_no_drop.p4-ltl" >>= expectProved
      , testCase "bmv2 drop-port forwarder: G(drop) is proved at k=1" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "forwarder_bmv2_drop.p4" "always_drop.p4-ltl" >>= expectProved
      ]
  , testGroup "verification boundary behavior"
      [ testCase "assumption-pruned run: G(true) is not an internal error" $ do
          eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/latch.p4")
          prog <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
          verdict <- verifyLTL (EngineConfig 1) prog
            ((mkRunInput [] (CPByActions Fixed)) { riConstraints = [con False] })
            [] (freshSymPacketInputs 64) (LTLGlobally LTLTrue)
          expectNotInternalError verdict
      , testCase "assumption-pruned run: G(false) is not refuted" $ do
          eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/latch.p4")
          prog <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
          verdict <- verifyLTL (EngineConfig 1) prog
            ((mkRunInput [] (CPByActions Fixed)) { riConstraints = [con False] })
            [] (freshSymPacketInputs 64) (LTLGlobally LTLFalse)
          expectNotRefuted verdict
      -- v1model (and its BMv2 reference implementation) do NOT drop a packet that
      -- reaches the parser @reject@ state: it continues to the next block with
      -- @standard_metadata.parser_error@ recorded (P4-16 "Parser abstract machine",
      -- architecture choice (b)). @parser_reject.p4@'s ingress unconditionally sets
      -- @egress_spec = 1@, so the rejected packet is forwarded and @G(drop)@ is refuted.
      , testCase "parser reject continues to ingress: G(drop) refuted (v1model/bmv2 do not drop on reject)" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "parser_reject.p4" "always_drop.p4-ltl" >>= expectRefuted
      , testCase "parser reject is benign: G(false) is not an internal error" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "parser_reject.p4" "always_false.p4-ltl" >>= expectNotInternalError
      , testCase "port_in evaluated against ingress port: G(port_in == 0) refuted (safety encoder)" $
          verifyPropWith (EngineConfig 1) (CPByActions Fixed) "latch.p4" "port_in_safety.p4-ltl"
            >>= expectRefuted
      , testCase "safety counterexample truncated to the violating prefix, not the full horizon — CPByActions Fresh" $
          verifyPropWith (EngineConfig 8) (CPByActions Fresh) "latch.p4" "port_in_safety.p4-ltl"
            >>= expectRefutedCexMinimal
      , testCase "port_in evaluated under X: G(port_in==0 -> X port_in==0) refuted (automaton)" $
          verifyPropWith (EngineConfig 3) (CPByActions Fixed) "latch.p4" "port_in_automaton.p4-ltl"
            >>= expectRefuted
      , testCase "multi-egress port_out atom fails loud" $ do
          eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/clone_i2e.p4")
          prog <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
          (_, formula) <- either (assertFailure . ("parse .p4-ltl failed: " ++)) pure
            (parseProperty "G(port_out)")
          let runInput = (mkRunInput [] (CPByActions Fixed))
                { riControl = (riControl (mkRunInput [] (CPByActions Fixed)))
                    { cpiReplication = ReplicationConfig
                        { replMcastGroups = []
                        , replMirrorSessions = [(5, MirrorSession [Replica 0 2 0 Nothing Nothing] Nothing False)]
                        , replMirrorMcGroups = []
                        }
                    }
                }
          verifyLTL (EngineConfig 1) prog runInput [] (freshSymPacketInputs 64) formula
            >>= expectInternalErrorContaining "PortOut"
      , testCase "direct table consistency: Fixed keeps same-key action stable" $
          verifyPropWith (EngineConfig 2) (CPByActions Fixed) "direct_table_choice.p4" "direct_table_same_key_action_stable.p4-ltl"
            >>= expectProved
      , testCase "direct table consistency: Fresh permits same-key action change" $
          verifyPropWith (EngineConfig 2) (CPByActions Fresh) "direct_table_choice.p4" "direct_table_same_key_action_stable.p4-ltl"
            >>= expectRefuted
      ]
  , testGroup "latch / ByActions (control-plane-independent)"
      [ testCase "G(drop -> X drop) proved — CPByActions Fixed" $
          verifyProp (CPByActions Fixed) "latch.p4" "latch_drop.p4-ltl" >>= expectProved
      , testCase "G(drop -> X drop) proved — CPByActions Fresh" $
          verifyProp (CPByActions Fresh) "latch.p4" "latch_drop.p4-ltl" >>= expectProved
      , testCase "G(alarm==1 -> X alarm==1) proved — CPByActions Fixed" $
          verifyProp (CPByActions Fixed) "latch.p4" "latch_alarm.p4-ltl" >>= expectProved
      , testCase "S6 gate: G(drop -> X drop) Unknown — CPByEntries" $
          verifyProp CPByEntries "latch.p4" "latch_drop.p4-ltl" >>= expectUnknown
      ]
  , testGroup "latch (buggy: non-sticky) / ByActions"
      [ testCase "G(drop -> X drop) refuted (+counterexample) — CPByActions Fresh" $
          verifyProp (CPByActions Fresh) "latch_buggy.p4" "latch_drop.p4-ltl" >>= expectRefutedWithCex
      , testCase "G(alarm==1 -> X alarm==1) refuted (+counterexample) — CPByActions Fresh" $
          verifyProp (CPByActions Fresh) "latch_buggy.p4" "latch_alarm.p4-ltl" >>= expectRefutedWithCex
      , testCase "contrast: bug invisible (not refuted) — CPByActions Fixed" $
          verifyProp (CPByActions Fixed) "latch_buggy.p4" "latch_drop.p4-ltl" >>= expectNotRefuted
      , testCase "replay re-exhibits the drop-latch violation — CPByActions Fresh" $
          expectReplayReexhibitsDrop (CPByActions Fresh) "latch_buggy.p4" "latch_drop.p4-ltl"
      , testCase "replay re-exhibits a single-table classifier drop — CPByActions Fresh" $
          expectReplayDropsViaTable (CPByActions Fresh) "classify_buggy.p4" "classify_drop.p4-ltl"
      , testCase "rtEvalExpr elaborates+evaluates an expr at a replayed node — CPByActions Fresh" $
          expectNodeExprEval (CPByActions Fresh) "latch_buggy.p4" "latch_drop.p4-ltl"
      ]
  -- Port knocking is the anti-latch: its safety is CONTROL-PLANE-DEPENDENT, true
  -- only for the legitimate knock entries. Under the action abstraction
  -- (ByActions, Fresh) an adversarial controller is admitted (advance() with a
  -- fresh next-state, a (OPEN,*)->reset row), so both safety properties are
  -- refuted by a counterexample. (Proving the properties additionally needs the
  -- control plane pinned to the real entries -- S8 / ByEntries; Style B and the
  -- *_timed variants need the reactive-controller and monotone-time slices.)
  , testGroup "port-knock A / ByActions (CP-dependent safety -> refuted)"
      [ testCase "no-shortcut (closed-/>open in one packet) refuted — CPByActions Fresh" $
          verifyProp (CPByActions Fresh) "portknock_a.p4" "portknock_noshortcut.p4-ltl" >>= expectRefuted
      , testCase "open-absorbing refuted — CPByActions Fresh" $
          verifyProp (CPByActions Fresh) "portknock_a.p4" "portknock_absorbing.p4-ltl" >>= expectRefuted
      ]
  -- SMT array-theory probe. The register carrier is a genuine SymArray; the only
  -- difference between latch.p4 and latch_symidx.p4 is constant-index vs
  -- symbolic-index access. The STEP query is quantifier-free, the z3 logic is not
  -- pinned to QF_BV, and there is no timeout -- so any Unknown here is z3 giving
  -- up on QF array reasoning (symbolic-index store + whole-array extensional
  -- equality in the simple-path s_i /= s_j constraint), isolated from the FSM.
  , testGroup "SMT array probe (constant- vs symbolic-index register)"
      [ testCase "baseline: invariant proved at constant index — latch.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch.p4" "latch_invariant.p4-ltl" >>= expectProved
      , testCase "probe: single-epoch invariant proved at symbolic index — latch_symidx.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch_symidx.p4" "latch_invariant.p4-ltl" >>= expectProved
      , testCase "probe: cross-slot latch refuted at symbolic index — latch_symidx.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch_symidx.p4" "latch_drop.p4-ltl" >>= expectRefuted
      , testCase "confirm: no-shortcut refuted at CONSTANT index — portknock_a_global.p4 / Fresh" $
          verifyProp (CPByActions Fresh) "portknock_a_global.p4" "portknock_noshortcut.p4-ltl" >>= expectRefuted
      , testCase "diagnostic: never-open (pure invariant) refuted — portknock_a_global.p4 / Fresh" $
          verifyProp (CPByActions Fresh) "portknock_a_global.p4" "portknock_neveropen.p4-ltl" >>= expectRefuted
      -- WALL PROBE: does array extensional equality in the lasso-closure STEP stop
      -- a genuinely-provable proof? Same provable absorbing property and model as
      -- the latch.p4 baseline (which proves it), but the program carries an extra
      -- symbolic-index register(16) sidecar in its persistent state, so the
      -- closure stateEq must discharge extensional equality over a symbolic-index
      -- SymArray. Proved => not a wall; Unknown => a real wall.
      , testCase "WALL PROBE: provable absorbing latch + symbolic-index sidecar — latch_symsidecar.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch_symsidecar.p4" "latch_alarm.p4-ltl" >>= expectProved
      -- COI backward-closure (soundness / no over-prune): identical property and
      -- property-register (`alarm`) as the WALL PROBE, the ONLY difference being
      -- that here `alarm` latches FROM the symbolic-index `side` sidecar
      -- (a = a | side[idx]), so `alarm` genuinely depends on `side`. A correct
      -- behavioural cone must therefore KEEP `side` (backward closure alarm<-side)
      -- — which reinstates the 16-slot diameter wall, so the sound verdict flips to
      -- Unknown. The WALL-PROBE/this pair is the sharp test of the cone: the prune
      -- decision (and hence Proved vs Unknown) turns precisely on whether the
      -- property's register depends on the sidecar. A cone that wrongly pruned the
      -- relevant `side` here would unsoundly report Proved.
      , testCase "COI probe: transitive-dependent sidecar is NOT pruned (wall returns) — latch_chainsidecar.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch_chainsidecar.p4" "latch_alarm.p4-ltl" >>= expectUnknown
      -- COI multi-prune: two independent symbolic-index sidecars, neither read nor
      -- feeding `alarm`. A correct cone prunes BOTH; without pruning the two 16-slot
      -- lanes blow the diameter past k. Sound verdict Proved iff both are excluded.
      , testCase "COI probe: two irrelevant sidecars both pruned — latch_twosidecar.p4 / Fixed" $
          verifyProp (CPByActions Fixed) "latch_twosidecar.p4" "latch_alarm.p4-ltl" >>= expectProved
      ]
  , nuxmvExtractTests
  , nuxmvVerifyTests
  , toolVersionTests
  , backendPortfolioTests
  , chcEncodingTests
  , btor2EncodingTests
  ]

-- | S2 single-epoch extraction: the instrumented evaluator is run once to reify
-- the transition system; these assert the shape of the result without invoking
-- nuXmv (registers -> finite state vars; counters -> loud out-of-scope; Fresh ->
-- a consistency INVAR; Fixed -> frozen function-of-key arrays).
nuxmvExtractTests :: TestTree
nuxmvExtractTests = testGroup "nuXmv extract (S2)"
  [ testCase "register program extracts to a finite step system (latch.p4 / Fresh)" $ do
      sys <- extractFixture (CPByActions Fresh) "latch.p4"
      assertBool "has >=1 register state var" (not (null (sssStateVars sys)))
      let an = analyzeSymbolicStepSystem sys
      ssaUnboundedState an @?= False
      length (ssaSoundEngines an) @?= 3
  , testCase "saturating bit<8> register extracts to a finite system (counter8.p4 / Fresh)" $ do
      sys <- extractFixture (CPByActions Fresh) "counter8.p4"
      assertBool "has >=1 register state var" (not (null (sssStateVars sys)))
      ssaUnboundedState (analyzeSymbolicStepSystem sys) @?= False
  , testCase "Fresh table apply emits a consistency INVAR (direct_table_choice.p4)" $ do
      sys <- extractFixture (CPByActions Fresh) "direct_table_choice.p4"
      let names = map scName (sdConstraints (sssDomain sys))
      assertBool ("a control.consistency constraint exists: " ++ show names)
        (any ("control.consistency" `isInfixOf`) names)
  , testCase "Fixed table apply emits frozen function-of-key arrays (direct_table_choice.p4)" $ do
      sys <- extractFixture (CPByActions Fixed) "direct_table_choice.p4"
      let frozen = map sfvName (sssFrozenVars sys)
      assertBool ("a __p4check_fixed_ frozen array exists: " ++ show frozen)
        (any ("__p4check_fixed_" `isInfixOf`) frozen)
  ]

-- | A scripted backend for testing the portfolio driver in isolation: it never
-- touches a tool, just returns a fixed outcome. Lets us assert ordering,
-- acceptance, and the soundness guard without any external solver or a
-- constructed transition system.
data StubBackend = StubBackend
  { sbName'   :: String
  , sbAccept  :: Bool
  , sbRefute  :: Bool
  , sbOutcome :: SolverOutcome
  }

instance Backend StubBackend where
  backendName = sbName'
  backendAccepts s _ = sbAccept s
  backendSound s = Soundness (const True) (sbRefute s)
  backendSolve s _ = pure (sbOutcome s)

-- | The portfolio driver's pure logic: first-definitive-wins ordering, the
-- acceptance gate, and the soundness guard. @obSystem@ is never forced by these
-- cases (the guard is lazy when the backend is sound), so a bottom system is
-- safe here.
backendPortfolioTests :: TestTree
backendPortfolioTests = testGroup "backend portfolio driver" $
  let obl = Obligation
        { obSystem = error "obSystem: not evaluated in portfolio-driver tests"
        , obSpec   = LTLTrue
        , obBudget = Budget 1 Nothing
        }
      stub name out = StubBackend name True True out
      run portfolio = do
        env <- defaultToolEnv
        runToolM env (runPortfolio portfolio obl)
      isHolds = \case Holds -> True; _ -> False
      isFails = \case Fails _ -> True; _ -> False
      indetReason = \case Indeterminate r -> Just r; _ -> Nothing
  in
  [ testCase "first definitive (Holds) wins, earlier Indeterminate skipped" $ do
      out <- run [ SomeBackend (stub "a" (Indeterminate "n/a"))
                 , SomeBackend (stub "b" Holds)
                 , SomeBackend (stub "c" (Fails Nothing)) ]
      assertBool ("expected Holds, got " ++ show out) (isHolds out)
  , testCase "first definitive (Fails) wins" $ do
      out <- run [ SomeBackend (stub "a" (Indeterminate "n/a"))
                 , SomeBackend (stub "b" (Fails Nothing)) ]
      assertBool ("expected Fails, got " ++ show out) (isFails out)
  , testCase "all indeterminate joins reasons" $ do
      out <- run [ SomeBackend (stub "a" (Indeterminate "x"))
                 , SomeBackend (stub "b" (Indeterminate "y")) ]
      case indetReason out of
        Just r | "a: x" `isInfixOf` r && "b: y" `isInfixOf` r -> pure ()
        _ -> assertFailure ("expected joined reasons, got " ++ show out)
  , testCase "rejected backend is skipped (does not accept)" $ do
      out <- run [ SomeBackend (StubBackend "rej" False True Holds) ]
      case indetReason out of
        Just r | "rej" `isInfixOf` r -> pure ()
        _ -> assertFailure ("expected Indeterminate from rejection, got " ++ show out)
  , testCase "soundness guard downgrades Fails when refute is unsound" $ do
      out <- run [ SomeBackend (StubBackend "norefute" True False (Fails Nothing)) ]
      case indetReason out of
        Just r | "not sound-to-refute" `isInfixOf` r -> pure ()
        _ -> assertFailure ("expected Fails downgraded to Indeterminate, got " ++ show out)
  ]

-- | The CHC route's pure encoders: type-directed SMT-LIB rendering (operator
-- choice follows the operand sort), the safety-fragment extractor, and the Horn
-- script's structural landmarks.
chcEncodingTests :: TestTree
chcEncodingTests = testGroup "chc encoding"
  [ testCase "sortOf maps registers to bit-vectors, counters to Int" $ do
      sortOf SmvInteger @?= "Int"
      sortOf (SmvUnsignedWord 8) @?= "(_ BitVec 8)"
      sortOf SmvBoolean @?= "Bool"
  , testCase "renderTerm picks Int + for Int operands" $
      renderTerm intEnv (SmvAdd (SmvVar "c") (SmvInt 1))
        @?= Right ("(+ " ++ smvIdent "c" ++ " 1)", SmvInteger)
  , testCase "renderTerm picks bvadd / bvult for word operands" $ do
      renderTerm wordEnv (SmvAdd (SmvVar "r") (SmvUnsignedWordConst 8 1))
        @?= Right ("(bvadd " ++ smvIdent "r" ++ " (_ bv1 8))", SmvUnsignedWord 8)
      renderTerm wordEnv (SmvLt (SmvVar "r") (SmvUnsignedWordConst 8 5))
        @?= Right ("(bvult " ++ smvIdent "r" ++ " (_ bv5 8))", SmvBoolean)
  , testCase "renderTerm primes the post-state reference" $
      renderTerm intEnv (SmvNext "c") @?= Right (smvIdent "c" ++ "!", SmvInteger)
  , testCase "renderTerm fails loud on an unbound variable" $
      case renderTerm (const Nothing) (SmvVar "nope") of
        Left _  -> pure ()
        Right r -> assertFailure ("expected Left, got " ++ show r)
  , testCase "safetyInvariant accepts G p and X G p, rejects real temporal p" $ do
      safetyInvariant (LTLGlobally (LTLAtom "ap_0")) @?= Just (SmvVar "ap_0")
      safetyInvariant (LTLNext (LTLGlobally (LTLNot (LTLAtom "bad"))))
        @?= Just (notE (SmvVar "bad"))
      safetyInvariant (LTLFinally (LTLAtom "ap_0")) @?= Nothing
      safetyInvariant (LTLGlobally (LTLNext (LTLAtom "ap_0"))) @?= Nothing
  , testCase "renderChcScript emits a well-formed HORN problem" $
      case renderChcScript (SmvVar "ap_0") counterSystem of
        Left e -> assertFailure ("encode failed: " ++ e)
        Right script -> do
          assertBool "set-logic HORN" ("(set-logic HORN)" `isInfixOf` script)
          assertBool "declares Inv with 2 columns (state + label)"
            (("(declare-fun Inv (Int Bool) Bool)") `isInfixOf` script)
          assertBool "check-sat" ("(check-sat)" `isInfixOf` script)
          assertBool "Int increment, not bvadd" ("(+ " `isInfixOf` script)
          assertBool "primes the counter in the post-state"
            ((smvIdent "c" ++ "!") `isInfixOf` script)
  ]
  where
    intEnv n  = if n == "c" then Just SmvInteger else Nothing
    wordEnv n = if n == "r" then Just (SmvUnsignedWord 8) else Nothing
    counterSystem =
      SymbolicStepSystem
        { sssName = "test"
        , sssSymbolTable = []
        , sssStateVars =
            [ StepStateVar "c" SmvInteger StatefulLane (Just (SmvInt 0))
                (SmvAdd (SmvVar "c") (SmvInt 1)) ]
        , sssInputVars = []
        , sssFrozenVars = []
        , sssLabels = [ StepLabel "ap_0" False (SmvLt (SmvVar "c") (SmvInt 5)) ]
        , sssDomain = StepDomain []
        , sssErrorPolicy = p4StepErrorPolicy
        , sssSpecs = []
        }

-- | The BTOR2 route's encoder: the word-level fragment lowers to BTOR2 nodes,
-- the unbounded-Int fragment fails loud, and Pono's verdict decodes correctly.
btor2EncodingTests :: TestTree
btor2EncodingTests = testGroup "btor2 encoding"
  [ testCase "renderBtor2 lowers a word-level register system" $
      case renderBtor2 (SmvVar "ap_0") wordSystem of
        Left e -> assertFailure ("encode failed: " ++ e)
        Right t ->
          mapM_ (\m -> assertBool ("contains " ++ show m) (m `isInfixOf` t))
            [ "sort bitvec 8", "sort bitvec 1", " state ", " constd "
            , " add ", " ult ", " init ", " next ", " bad " ]
  , testCase "renderBtor2 fails loud on an unbounded-Int lane" $
      case renderBtor2 (SmvBool True) intSystem of
        Left e  -> assertBool "mentions Int" ("Int" `isInfixOf` e)
        Right _ -> assertFailure "expected Left for an Int-sorted state"
  , testCase "decodePono maps unsat->Holds, sat->Fails, unknown->Indeterminate" $ do
      case decodePono (raw "unsat\n") of { Holds -> pure (); o -> assertFailure ("unsat: " ++ show o) }
      case decodePono (raw "sat\nb0\n#0\n") of { Fails Nothing -> pure (); o -> assertFailure ("sat: " ++ show o) }
      case decodePono (raw "unknown\n") of { Indeterminate _ -> pure (); o -> assertFailure ("unknown: " ++ show o) }
  , testCase "renderBtor2Gba lowers G(F ap_0) to one generalized-Buchi justice property" $
      case renderBtor2Gba (ltlNegationGba (LTLGlobally (LTLFinally (LTLAtom "ap_0")))) wordSystem of
        Left e -> assertFailure ("gba encode failed: " ++ e)
        Right t -> do
          -- the negation-automaton product latches: a current one-hot state bank
          -- (state), a guessed-next bank (input), and the run constraints.
          mapM_ (\m -> assertBool ("contains " ++ show m) (m `isInfixOf` t))
            [ " state ", " input ", " constraint ", " next " ]
          let jlines = [ l | l <- lines t, case words l of (_ : "justice" : _) -> True; _ -> False ]
          assertEqual "exactly one justice node" 1 (length jlines)
          -- a liveness obligation has a non-trivial acceptance class, so the
          -- justice node lists at least one condition.
          case jlines of
            [l] -> case words l of
                     (_ : "justice" : k : _) -> assertBool "justice arity >= 1" (read k >= (1 :: Int))
                     _ -> assertFailure ("malformed justice line: " ++ l)
            _   -> assertFailure "expected a single justice line"
  ]
  where
    raw s = RawRun ExitSuccess s "" Nothing
    wordSystem =
      SymbolicStepSystem
        { sssName = "test"
        , sssSymbolTable = []
        , sssStateVars =
            [ StepStateVar "r" (SmvUnsignedWord 8) StatefulLane
                (Just (SmvUnsignedWordConst 8 0))
                (SmvAdd (SmvVar "r") (SmvUnsignedWordConst 8 1)) ]
        , sssInputVars = []
        , sssFrozenVars = []
        , sssLabels =
            [ StepLabel "ap_0" False (SmvLt (SmvVar "r") (SmvUnsignedWordConst 8 5)) ]
        , sssDomain = StepDomain []
        , sssErrorPolicy = p4StepErrorPolicy
        , sssSpecs = []
        }
    intSystem =
      wordSystem
        { sssStateVars =
            [ StepStateVar "c" SmvInteger StatefulLane (Just (SmvInt 0))
                (SmvAdd (SmvVar "c") (SmvInt 1)) ]
        , sssLabels = []
        }

-- | The tool layer's version-banner scanner: the one piece of non-trivial pure
-- logic in 'Verify.Solver.Tool' not exercised by the nuXmv e2e path (whose
-- version gate is off). Covers real banners, the \"lone integer is not a
-- version\" rule, and the 'Ord' used for the minimum-version gate.
toolVersionTests :: TestTree
toolVersionTests = testGroup "tool version parsing"
  [ testCase "z3 banner" $
      parseFirstVersion "Z3 version 4.8.12 - 64 bit" @?= Just (Version [4, 8, 12])
  , testCase "nuXmv banner" $
      parseFirstVersion "*** This is nuXmv 2.1.0 (compiled on 2024)" @?= Just (Version [2, 1, 0])
  , testCase "lone integer (year) is not a version" $
      parseFirstVersion "built in 2024, no dotted version" @?= Nothing
  , testCase "minimum-version gate ordering" $
      assertBool "4.13 > 4.8" (Version [4, 13] > Version [4, 8])
  ]

-- | S3 end-to-end: synthesize the SMV module, run nuXmv, and (on refutation)
-- decode the trace back into a concrete src2 'Counterexample'. A matrix of
-- proved/refuted cases mirroring the known-good engine tests, so the nuXmv
-- verdict can be diffed against the solver verdict class by class. Each case is
-- gated on the nuXmv binary being present.
nuxmvVerifyTests :: TestTree
nuxmvVerifyTests = testGroup "nuXmv verify (S3)"
  [ guarded "G(true) proved (latch.p4 / Fresh)" $
      verifyNuXmvFormula (CPByActions Fresh) "latch.p4" [] (LTLGlobally LTLTrue) >>= expectProved
  , guarded "latch monotonicity proved (latch.p4 / Fixed)" $
      verifyNuXmvProp (CPByActions Fixed) "latch.p4" "latch_invariant.p4-ltl" >>= expectProved
  , guarded "forwarder G(!drop) proved (forwarder.p4 / Fixed)" $
      verifyNuXmvProp (CPByActions Fixed) "forwarder.p4" "forwarder_no_drop.p4-ltl" >>= expectProved
  , guarded "bmv2 drop-port forwarder G(drop) proved (forwarder_bmv2_drop.p4 / Fixed)" $
      verifyNuXmvProp (CPByActions Fixed) "forwarder_bmv2_drop.p4" "always_drop.p4-ltl" >>= expectProved
  , guarded "G(port_in == 0) refuted with a concretizable counterexample (latch.p4 / Fresh)" $
      verifyNuXmvProp (CPByActions Fresh) "latch.p4" "port_in_safety.p4-ltl" >>= expectRefutedWithCex
  , guarded "parser reject G(drop) refuted (parser_reject.p4 / Fixed)" $
      verifyNuXmvProp (CPByActions Fixed) "parser_reject.p4" "always_drop.p4-ltl" >>= expectRefuted
  ]
  where
    guarded name body = testCase name $ do
      have <- doesFileExist nuxmvPath
      if have then body else assertFailure ("nuXmv not found at " ++ nuxmvPath)

-- | The nuXmv binary location for the S3 e2e checkpoint.
nuxmvPath :: FilePath
nuxmvPath = "/home/t/.local/bin/nuXmv"

nuxmvConfig :: NuXmvConfig
nuxmvConfig = NuXmvConfig { nuXmvExecutable = nuxmvPath, nuXmvKeepModel = Nothing }

-- | Parse a program + property fixture and model-check it through nuXmv.
verifyNuXmvProp :: CPInputModel 'S -> FilePath -> FilePath -> IO Verdict
verifyNuXmvProp model p4Name propName = do
  eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/" ++ p4Name)
  prog  <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
  ptxt  <- readFile (fixtures ++ "/" ++ propName)
  (binders, formula) <-
    either (assertFailure . ("parse .p4-ltl failed: " ++)) pure (parseProperty ptxt)
  verifyLTLNuXmv nuxmvConfig defaultBudget prog (mkRunInput binders model) binders
    (freshSymPacketInputs 64) formula

-- | Model-check a hand-built formula (no property fixture) through nuXmv.
verifyNuXmvFormula :: CPInputModel 'S -> FilePath -> [Binder] -> LTL E -> IO Verdict
verifyNuXmvFormula model p4Name binders formula = do
  eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/" ++ p4Name)
  prog  <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
  verifyLTLNuXmv nuxmvConfig defaultBudget prog (mkRunInput binders model) binders
    (freshSymPacketInputs 64) formula

-- | Parse a fixture and extract its step system (register-only smoke: no atoms,
-- no binders, one fresh symbolic packet).
extractEither :: CPInputModel 'S -> FilePath -> IO (Either ExtractError SymbolicStepSystem)
extractEither model p4Name = do
  eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/" ++ p4Name)
  prog  <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
  let pin = head (freshSymPacketInputs 64)
  pure (fmap (\(s, _, _) -> s) (extractStepSystem prog (mkRunInput [] model) [] [] pin))

extractFixture :: CPInputModel 'S -> FilePath -> IO SymbolicStepSystem
extractFixture model p4Name =
  extractEither model p4Name >>= either (assertFailure . ("extract failed: " ++) . show) pure

-- | Parse the program + property fixtures and verify under the given model,
-- returning the parsed program too (the verify→replay bridge needs it).
loadAndVerify :: CPInputModel 'S -> FilePath -> FilePath -> IO (P4.Program, Verdict)
loadAndVerify = loadAndVerifyWith defaultEngineConfig

loadAndVerifyWith :: EngineConfig -> CPInputModel 'S -> FilePath -> FilePath -> IO (P4.Program, Verdict)
loadAndVerifyWith config model p4Name propName = do
  eprog <- Parser.parseP4File [] [includeDir] (fixtures ++ "/" ++ p4Name)
  prog  <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
  ptxt  <- readFile (fixtures ++ "/" ++ propName)
  (binders, formula) <-
    either (assertFailure . ("parse .p4-ltl failed: " ++)) pure (parseProperty ptxt)
  v <- verifyLTL config prog (mkRunInput binders model) binders
                 (freshSymPacketInputs 64) formula
  pure (prog, v)

-- | Parse the program + property fixtures and verify under the given model.
verifyProp :: CPInputModel 'S -> FilePath -> FilePath -> IO Verdict
verifyProp model p4Name propName = snd <$> loadAndVerify model p4Name propName

verifyPropWith :: EngineConfig -> CPInputModel 'S -> FilePath -> FilePath -> IO Verdict
verifyPropWith config model p4Name propName = snd <$> loadAndVerifyWith config model p4Name propName

-- | Parse @forall@ binders followed by one LTL formula over spec atoms.
parseProperty :: String -> Either String ([Binder], LTL E)
parseProperty txt =
  case Parser.parse (Parser.sc *> binderedFormula <* eof) "<property>" txt of
    Left e  -> Left (errorBundlePretty e)
    Right r -> Right r
  where
    binderedFormula = (,) <$> many (try valueBinder) <*> ltlFormula specification

-- | The per-run environment for the actions model: no entries, fresh-seeded
-- registers, the chosen control-plane model.
mkRunInput :: [Binder] -> CPInputModel 'S -> RunInput 'S
mkRunInput binders model = RunInput
  { riControl     = emptyControlPlaneInput { cpiTables = model }
  , riSeed        = SeedInitial
  , riConstraints = []
  , riBinders     = bindersToRunInput binders
  , riRunConfig   = RunConfig
      { rcRecircBound     = 8
      , rcSymbolNamespace = "verify"
      , rcMissingPolicy   = Permissive
      }
  }

-- | A fully-symbolic packet trace: each epoch gets fresh packet bits and port,
-- empty provided metadata, and an empty controller (the actions-model cadence is
-- the harness mint, not @piControl@).
freshSymPacketInputs :: Int -> [PacketInput 'S]
freshSymPacketInputs byteCap =
  [ PacketInput
      { piPacket   = PacketCursor
          { bits    = mkFreshSymWordNFromIdent (toIdent ("pkt" ++ show i)) (8 * byteCap)
          , cursor  = con 0
          , wireLen = con (fromIntegral (8 * byteCap))
          }
      , piPort     = mkFreshSymWordNFromIdent (toIdent ("port" ++ show i)) 9
      , piMetadata = []
      , piControl  = []
      , piTime     = Nothing
      }
  | i <- [0 :: Int ..]
  ]

expectProved :: Verdict -> Assertion
expectProved = \case
  Proved{} -> pure ()
  v        -> assertFailure ("expected Proved, got: " ++ show v)

expectUnknown :: Verdict -> Assertion
expectUnknown = \case
  Unknown{} -> pure ()
  v         -> assertFailure ("expected Unknown, got: " ++ show v)

expectRefuted :: Verdict -> Assertion
expectRefuted = \case
  Refuted{} -> pure ()
  v         -> assertFailure ("expected Refuted, got: " ++ show v)

-- | Part B (Slice 1): a refutation must hand back a concrete counterexample
-- trace. Asserts the verdict is @Refuted _ (Just ce) _@ with a non-empty,
-- depth-aligned concrete packet sequence. Under the @CPByActions@ models this
-- also exercises witness→entry synthesis: had it failed loud, @mkCex@ would
-- yield 'Nothing' (and the synthesis error surfaces in the verdict reason).
expectRefutedWithCex :: Verdict -> Assertion
expectRefutedWithCex = \case
  Refuted _ (Just ce) _ -> do
    assertBool "counterexample carries no concrete packets" (not (null (cePackets ce)))
    assertEqual "ceDepth equals concretized packet count" (length (cePackets ce)) (ceDepth ce)
  Refuted _ Nothing r   -> assertFailure ("expected Refuted with a counterexample, got Nothing: " ++ r)
  v                     -> assertFailure ("expected Refuted, got: " ++ show v)

-- | A safety ('runInvariant') counterexample must be truncated to the violating
-- prefix, not padded to the full @ecMaxK + 2@ trace horizon. For an invariant the
-- refutation is minimal in @k@ (the deepening loop returns the first SAT depth),
-- so the first violating epoch is exactly @k - 1@ and the concretized prefix is
-- exactly @k@ epochs. Run at a LARGE @ecMaxK@ so the full-horizon regression
-- (ceDepth == ecMaxK + 2) is clearly distinguished from the minimal one
-- (ceDepth == k).
expectRefutedCexMinimal :: Verdict -> Assertion
expectRefutedCexMinimal = \case
  Refuted k (Just ce) _ -> do
    assertBool "counterexample carries no concrete packets" (not (null (cePackets ce)))
    assertEqual "ceDepth equals concretized packet count" (length (cePackets ce)) (ceDepth ce)
    assertEqual "safety counterexample truncated to the violating prefix (= refuting depth k)"
      k (ceDepth ce)
  Refuted _ Nothing r   -> assertFailure ("expected Refuted with a counterexample, got Nothing: " ++ r)
  v                     -> assertFailure ("expected Refuted, got: " ++ show v)
expectNotRefuted = \case
  Refuted{} -> assertFailure "expected not-Refuted (Proved/Unknown), got: Refuted"
  _         -> pure ()

expectNotInternalError :: Verdict -> Assertion
expectNotInternalError = \case
  InternalError err -> assertFailure ("expected not-InternalError, got: " ++ err)
  _                 -> pure ()

expectInternalErrorContaining :: String -> Verdict -> Assertion
expectInternalErrorContaining needle = \case
  InternalError err ->
    assertBool ("expected InternalError containing " ++ show needle ++ ", got: " ++ err)
      (needle `elem` words err || needle `isInfixOf` err)
  v -> assertFailure ("expected InternalError containing " ++ show needle ++ ", got: " ++ show v)

-- | Slice 2 (S2.4): the verify→replay bridge closes the loop on a real bug.
-- Verify @latch_buggy.p4@ against @G(drop -> X drop)@ (refuted), then replay the
-- counterexample concretely and assert (a) one trace tree per epoch
-- (@length rtEpochs == ceDepth@) and (b) the violation RE-EXHIBITS in the
-- concrete run: the buggy latch produces a "dropped" epoch (no present egress
-- copy — @mark_to_drop@) immediately followed by a "forwarded" one (a present
-- copy — @egress_spec = 1@), which is exactly @G(drop -> X drop)@ being false.
expectReplayReexhibitsDrop :: CPInputModel 'S -> FilePath -> FilePath -> Assertion
expectReplayReexhibitsDrop model p4Name propName = do
  (prog, verdict) <- loadAndVerify model p4Name propName
  case verdict of
    Refuted _ (Just ce) _ ->
      case replayCounterexample prog ce of
        Left err -> assertFailure ("replayCounterexample failed: " ++ err)
        Right rt -> do
          assertEqual "rtEpochs length equals ceDepth" (ceDepth ce) (length (rtEpochs rt))
          let dropped e = not (any ocPresent (reOutputs e))
              drops     = map dropped (rtEpochs rt)
              flips     = zipWith (\d nextD -> d && not nextD) drops (drop 1 drops)
          assertBool
            ("replay did not re-exhibit the drop->forward violation; per-epoch dropped = "
             ++ show drops)
            (or flips)
    Refuted _ Nothing r -> assertFailure ("expected a counterexample to replay, got Nothing: " ++ r)
    v                   -> assertFailure ("expected Refuted, got: " ++ show v)

-- | Regression for the per-epoch witness-synthesis off-by-one (CPByActions
-- Fresh): a single-table classifier whose drop action is the only way to refute
-- @G(!drop)@. The counterexample's chosen action ('drop_it') is recorded as a
-- per-apply witness tagged with the post-'stepReset' @rtStepIndex@ (1-based),
-- while 'synthesizeCounterexample' lays out @piControl@ by 0-based epoch
-- position; before the fix the lookup missed, no entry was synthesized, and the
-- concrete replay fell through to @default_action = NoAction@ — so the epoch did
-- NOT drop and the verdict (refuted) contradicted the replayed trace. Assert the
-- replay actually re-exhibits the drop (≥1 dropped epoch).
expectReplayDropsViaTable :: CPInputModel 'S -> FilePath -> FilePath -> Assertion
expectReplayDropsViaTable model p4Name propName = do
  (prog, verdict) <- loadAndVerify model p4Name propName
  case verdict of
    Refuted _ (Just ce) _ ->
      case replayCounterexample prog ce of
        Left err -> assertFailure ("replayCounterexample failed: " ++ err)
        Right rt -> do
          let dropped e = not (any ocPresent (reOutputs e))
              drops     = map dropped (rtEpochs rt)
          assertBool
            ("replay did not re-exhibit the table drop; per-epoch dropped = " ++ show drops)
            (or drops)
    Refuted _ Nothing r -> assertFailure ("expected a counterexample to replay, got Nothing: " ++ r)
    v                   -> assertFailure ("expected Refuted, got: " ++ show v)
-- elaborator ('synth') + evaluator ('evalExprWith'). Replay a refuted
-- @latch_buggy@ counterexample, then evaluate a surface expression at a trace
-- node via 'rtEvalExpr' and assert it elaborates and evaluates to a concrete
-- value. The expression is a literal tautology (@8w1 == 8w1@), but evaluating it
-- still forces 'ctxAtNode' to recover a type (via 'valueToType') for EVERY
-- variable in scope at the node, so a recovery failure on real replayed state
-- would surface here as a 'Left'.
expectNodeExprEval :: CPInputModel 'S -> FilePath -> FilePath -> Assertion
expectNodeExprEval model p4Name propName = do
  (prog, verdict) <- loadAndVerify model p4Name propName
  case verdict of
    Refuted _ (Just ce) _ ->
      case replayCounterexample prog ce of
        Left err -> assertFailure ("replayCounterexample failed: " ++ err)
        Right rt -> case rtEpochs rt of
          []      -> assertFailure "replay produced no epochs"
          (e : _) -> case parseExpr "8w1 == 8w1" of
            Left perr                      -> assertFailure ("expression parse failed: " ++ perr)
            Right (P4.Located loc expr) ->
              case rtEvalExpr rt (stepAfter (reTrace e)) loc expr of
                Left err              -> assertFailure ("rtEvalExpr failed: " ++ err)
                Right (VBool def val) -> assertBool "8w1 == 8w1 did not evaluate to a defined True" (def && val)
                Right _               -> assertFailure "expected a VBool from an equality expression"
    Refuted _ Nothing r -> assertFailure ("expected a counterexample to replay, got Nothing: " ++ r)
    v                   -> assertFailure ("expected Refuted, got: " ++ show v)

-- | Parse one standalone surface expression (the breakpoint-predicate parser).
parseExpr :: String -> Either String (P4.Located P4.Expression)
parseExpr txt = case Parser.parse (Parser.sc *> Parser.expressionNoLogical <* eof) "<expr>" txt of
  Left e  -> Left (errorBundlePretty e)
  Right r -> Right r

--------------------------------------------------------------------------------
-- Data-driven (*.case) discovery harness
--
-- A verify verdict is a function of (program, property, control-plane model, k),
-- so a fixture is that 4-tuple plus the expected verdict. Each @*.case@ file
-- under @test/verify/fixtures@ is one such tuple in a flat key/value format:
--
-- >  program:  latch.p4
-- >  property: latch_drop.p4-ltl      -- xor  inline: G(!drop)
-- >  model:    ByActions/Fresh        -- ByActions/Fixed | ByActions/Fresh | ByEntries
-- >  k:        1                      -- optional, default 1
-- >  expect:   Proved                 -- the verdict vocabulary below
--
-- Lines whose first non-space character is @#@ (and blank lines) are ignored.
-- The harness reuses the same loader and @expect*@ machinery as the hand-wired
-- cases; it is additive and never silently skips a malformed fixture.
--------------------------------------------------------------------------------

-- | One parsed @*.case@ fixture.
data Case = Case
  { caseProgram  :: FilePath
  , caseProperty :: Either String FilePath  -- ^ @Left@ inline LTL text, @Right@ a @.p4-ltl@ file.
  , caseModel    :: CPInputModel 'S
  , caseK        :: Int
  , caseExpect   :: Expect
  }

-- | The expected-verdict vocabulary, one constructor per @expect:@ tag.
data Expect
  = EProved
  | ERefuted
  | ERefutedWithCex
  | EUnknown
  | ENotRefuted
  | ENotInternalError
  | EInternalError String  -- ^ @InternalError:<substr>@ — the error must contain @<substr>@.

-- | Discover every @*.case@ fixture and turn it into one labelled test. An empty
-- (or absent) fixture directory yields an empty group rather than an error.
discoverCases :: IO TestTree
discoverCases = do
  root <- getCurrentDirectory
  let dir = root </> fixtures
  there <- doesDirectoryExist dir
  files <- if there then listDirectory dir else pure []
  let cases = sort (filter ((== ".case") . takeExtension) files)
  pure (testGroup "data-driven cases" (map (runCaseFile . (dir </>)) cases))

-- | Parse one @*.case@ file, load its program + property, run @verifyLTL@ under
-- the requested model\/bound, and match the verdict against the @expect:@ tag.
runCaseFile :: FilePath -> TestTree
runCaseFile path = testCase (takeFileName path) $ do
  raw <- readFile path
  c   <- either (assertFailure . (("malformed " ++ takeFileName path ++ ": ") ++)) pure
                (parseCase raw)
  eprog <- Parser.parseP4File [] [includeDir] (fixtures </> caseProgram c)
  prog  <- either (assertFailure . ("parse .p4 failed: " ++)) pure eprog
  ptxt  <- either pure (readFile . (fixtures </>)) (caseProperty c)
  (binders, formula) <-
    either (assertFailure . ("parse property failed: " ++)) pure (parseProperty ptxt)
  let cfg = EngineConfig (caseK c)
  v <- verifyLTL cfg prog (mkRunInput binders (caseModel c)) binders
                 (freshSymPacketInputs 64) formula
  case caseExpect c of
    EProved           -> expectProved v
    ERefuted          -> expectRefuted v
    ERefutedWithCex   -> expectRefutedWithCex v
    EUnknown          -> expectUnknown v
    ENotRefuted       -> expectNotRefuted v
    ENotInternalError -> expectNotInternalError v
    EInternalError s  -> expectInternalErrorContaining s v

-- | Parse the flat key/value body of a @*.case@ file. Every failure mode
-- (missing key, both\/neither property source, unknown model\/expect tag,
-- non-numeric @k@) is a loud @Left@.
parseCase :: String -> Either String Case
parseCase raw = do
  let rows =
        [ (trim key, trim (drop 1 rest))
        | l <- lines raw
        , let stripped = dropWhile isSpace l
        , not (null stripped) && take 1 stripped /= "#"
        , let (key, rest) = break (== ':') l
        , not (null rest)  -- a line with no ':' is ignored rather than fatal
        ]
      look k = lookup k rows
  program <- maybe (Left "missing key: program") Right (look "program")
  prop    <- case (look "property", look "inline") of
               (Just f , Nothing) -> Right (Right f)
               (Nothing, Just t ) -> Right (Left t)
               (Nothing, Nothing) -> Left "missing key: property (or inline)"
               (Just _ , Just _ ) -> Left "give exactly one of property / inline"
  model   <- maybe (Left "missing key: model") parseModel (look "model")
  k       <- case look "k" of
               Nothing -> Right 1
               Just s  -> case reads s of
                 [(n, "")] | n >= 1 -> Right n
                 _                  -> Left ("k must be a positive integer, got: " ++ s)
  expect  <- maybe (Left "missing key: expect") parseExpect (look "expect")
  pure (Case program prop model k expect)
  where
    trim = f . f where f = reverse . dropWhile isSpace

-- | Map the @model:@ tag to a control-plane input model.
parseModel :: String -> Either String (CPInputModel 'S)
parseModel = \case
  "ByActions/Fixed" -> Right (CPByActions Fixed)
  "ByActions/Fresh" -> Right (CPByActions Fresh)
  "ByEntries"       -> Right CPByEntries
  s                 -> Left ("unknown model: " ++ s)

-- | Map the @expect:@ tag to an 'Expect'.
parseExpect :: String -> Either String Expect
parseExpect = \case
  "Proved"           -> Right EProved
  "Refuted"          -> Right ERefuted
  "RefutedWithCex"   -> Right ERefutedWithCex
  "Unknown"          -> Right EUnknown
  "NotRefuted"       -> Right ENotRefuted
  "NotInternalError" -> Right ENotInternalError
  s | Just sub <- stripPrefix "InternalError:" s -> Right (EInternalError sub)
    | otherwise                                   -> Left ("unknown expect: " ++ s)
