-- | @preserve-tests@: behavioral unit tests for the A2 packet-management and
-- preserved-metadata semantics, one per feature, run as real P4 programs.
--
-- Each test elaborates an inline v1model/PSA program and replays an inline STF
-- trace through the concrete ('C) driver, asserting on the produced output-copy
-- set via 'checkStf'. Preserved/reset metadata is observed indirectly: a program
-- forwards a packet to a distinct egress port (or drops it) depending on whether
-- a metadata field carried its boundary value or was reset, so the STF @expect@
-- lines witness the semantics.
module Main (main) where

import System.IO (hClose, hPutStr)
import System.IO.Temp (withSystemTempFile)
import Test.Tasty
import Test.Tasty.HUnit

import qualified Surface.Parser as Parser
import STF.Parser (parseSTF)
import STF.Run (runStf, stfReplayRung, checkStf, stfUnsupported, StfVerdict(..), StfRun(..), stfRunInput, stfPacketInputs, tableSchemas, cpStmt, litExpr)
import Driver (stepP4Traced, prepareP4, prepareP4At, PreparedP4(..))
import Runtime.Monad (Step(..), StepLabel(..), runIWithContext)
import Data.Functor.Identity (runIdentity)

import ControlPlane (CPExt(..), CPProgram)
import Eval.Input (PacketInput(..), RunInput(..), SeedMode(..), seedPersistentState)
import Runtime.Env
  ( emptyConfig, rtPersistentState, RunConfig(..), MissingInputPolicy(..)
  , emptyControlPlaneInput, EvalContext(..), StaticContext, resolveStatefulSchemaId )
import Runtime.Value (OutCopy(..), packetCursorFromBytes)
import Runtime.Ops (toIdent, mkConWordN)
import Foundation.Stateful (StatefulKind(..), unStatefulSchemaId)
import Foundation.Type (VType(..))
import Grisette.Unified (EvalModeTag(..))
import Grisette (toSym)
import Data.Word (Word8)

import Runtime.Target
  ( targetFor, tmImpl, idUndefined, idRegisterInit
  , UndefStrategy(..), UndefSite(..), RegisterInitPolicy(..)
  , tmArch, asDrop, asMetaSchema, idStateful, sbMeterAlgo, MeterAlgo(..)
  , DropModel(..), MetaBus(..), MetaField(..), FieldFill(..), ConstFill(..) )
import Data.Maybe (listToMaybe, isJust, mapMaybe)
import Data.List (isInfixOf)
import qualified Surface.Ast as P4

-- | The self-contained P4 include directory (resolved relative to the project
-- root, which is @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

main :: IO ()
main = defaultMain $ testGroup "preserve"
  [ testGroup "v1model"
    [ testCase "drop"                  tDrop
    , testCase "unicast"               tUnicast
    , testCase "multicast"             tMulticast
    , testCase "clone-i2e-plain"       tCloneI2E
    , testCase "clone-e2e-faithful"    tCloneE2E
    , testCase "resubmit-field-list"   tResubmit
    , testCase "recirculate-field-list" tRecirculate
    , testCase "clone-preserving-i2e"  tClonePreserving
    , testCase "last-call-wins"        tLastCallWins
    , testCase "register-persists-recirc" tRegisterPersist
    , testCase "register-stf-seed-readback" tRegisterStf
    , testCase "exit-copy-out"           tExitCopyOut
    , testCase "step-trace-emitted"      tStepTrace
    , testCase "step-trace-shape"        tStepTraceShape
    ]
  , testGroup "psa"
    [ testCase "unicast-drop"          tPsaUnicast
    , testCase "multicast-fanout"      tPsaMulticast
    , testCase "normal-meta-crosses"   tPsaNormalMeta
    , testCase "resubmit-meta"         tPsaResubmit
    , testCase "recirculate-meta"      tPsaRecirculate
    , testCase "clone-i2e"             tPsaCloneI2E
    , testCase "clone-e2e"             tPsaCloneE2E
    ]
  , testGroup "pna"
    [ testCase "default-forward-port0" tPnaDefault
    , testCase "send-to-port"          tPnaSend
    , testCase "drop-packet"           tPnaDrop
    , testCase "is-host-port"          tPnaIsHostPort
    , testCase "select-by-direction"   tPnaSelectDir
    , testCase "mirror-packet"         tPnaMirror
    , testCase "tc-recirculate"        tPnaTcRecirc
    ]
  , testGroup "tna"
    [ testCase "unicast-forward-and-drop" tTnaForward
    , testCase "port-metadata-unpack"     tTnaPortMetaUnpack
    , testCase "register-action-rmw"      tTnaRegExec
    , testCase "checksum-incremental"     tTnaChecksum
    , testCase "checksum-residual"        tTnaChecksumResidual ]
  , testGroup "clock (slice 1)"
    [ testCase "explicit-piTime-projects-to-timestamp" tClockExplicit
    , testCase "step-index-default-clock"              tClockStepDefault
    ]
  , testGroup "meter (slice 2)"
    [ testCase "unconfigured-is-green"        tMeterUnconfigured
    , testCase "configured-green-yellow-red-refill" tMeterConfigured
    , testCase "colour-aware-downgrades"      tMeterColourAware
    ]
  , testGroup "target-model (A1b)"
    -- the abstract/concrete ImplDefined lattice: a concrete device pins its
    -- realized choices; the abstract specA keeps the over-approximation.
    [ testCase "bmv2 undefined read => Zero" $
        idUndefined (tmImpl (targetFor (P4.Concrete P4.Bmv2))) UninitVar @?= Zero
    , testCase "abstract v1model undefined read => Arbitrary" $
        idUndefined (tmImpl (targetFor (P4.SpecOf P4.V1Model))) UninitVar @?= Arbitrary
    , testCase "bmv2 register-init => ZeroInit" $
        idRegisterInit (tmImpl (targetFor (P4.Concrete P4.Bmv2))) @?= Just ZeroInit
    , testCase "abstract eBPF has no register-init policy" $
        idRegisterInit (tmImpl (targetFor (P4.SpecOf P4.EBPF))) @?= Nothing
    ]
  , testGroup "psa-target-model (B2)"
    -- The PSA arch slice: the RFC2698 (TrTCM) meter mandate is an arch-level
    -- narrowing of topImpl (the middle-rung divergence), so the abstract PSA
    -- target carries it while abstract v1model keeps the SrTCM over-approximation;
    -- a concrete psa_switch pins register-init; and the ingress-output drop
    -- initial is single-sourced with the PSA DropModel polarity.
    [ testCase "abstract PSA mandates TrTCM (middle-rung divergence)" $
        sbMeterAlgo (idStateful (tmImpl (targetFor (P4.SpecOf P4.PSA)))) @?= TrTCM
    , testCase "abstract v1model keeps SrTCM (no arch mandate)" $
        sbMeterAlgo (idStateful (tmImpl (targetFor (P4.SpecOf P4.V1Model)))) @?= SrTCM
    , testCase "psa_switch register-init => ZeroInit" $
        idRegisterInit (tmImpl (targetFor (P4.Concrete P4.PsaBmv2))) @?= Just ZeroInit
    , testCase "PSA ingress-output drop initial single-sourced with DropModel" $
        let arch = tmArch (targetFor (P4.SpecOf P4.PSA))
        in ( asDrop arch
           , lookupFill (asMetaSchema arch) "psa_ingress_output_metadata_t" "drop" )
           @?= (DropMetaFlag True, Just (InitConst (FillBool True)))
    ]
  ]

-- | The 'FieldFill' of a named field on a named intrinsic bus (schema lookup).
lookupFill :: [MetaBus] -> String -> String -> Maybe FieldFill
lookupFill buses bus fn = do
  b <- listToMaybe [ x | x <- buses, mbStruct x == bus ]
  f <- listToMaybe [ x | x <- mbFields b, mfName x == fn ]
  pure (mfFill f)

--------------------------------------------------------------------------------
-- Harness
--------------------------------------------------------------------------------

-- | Elaborate an inline P4 program, replay an inline STF trace concretely, and
-- assert the produced outputs match the STF @expect@ lines. Any failure (parse,
-- elaborate, unsupported directive, eval error, output mismatch) reds the test.
runCase :: String -> String -> Assertion
runCase p4src stfsrc =
  withSystemTempFile "preserve.p4" $ \fp h -> do
    hPutStr h p4src
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> case parseSTF stfsrc of
        Left e    -> assertFailure ("stf parse failed:\n" ++ show e)
        Right stf -> case stfUnsupported stf of
          rs@(_:_) -> assertFailure ("stf unsupported directives: " ++ show rs)
          []       -> case stfReplayRung Nothing prog >>= \rc -> runStf rc prog stf of
            Left de              -> assertFailure ("run dispatch failed: " ++ show de)
            Right (Left ee)      -> assertFailure ("run eval error: " ++ show ee)
            Right (Right outs)   -> case checkStf stf outs of
              StfPass      -> pure ()
              StfFail msgs -> assertFailure (unlines msgs)

-- | As 'runCase', but asserts the program is REJECTED at elaboration/dispatch
-- with an error whose rendering contains @needle@. Used for a program that is
-- intentionally ill-formed against its architecture dialect (e.g. calling a
-- construct that exists in one PNA variant but not another).
rejectCase :: String -> String -> String -> Assertion
rejectCase p4src stfsrc needle =
  withSystemTempFile "preserve.p4" $ \fp h -> do
    hPutStr h p4src
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> case parseSTF stfsrc of
        Left e    -> assertFailure ("stf parse failed:\n" ++ show e)
        Right stf -> case stfReplayRung Nothing prog >>= \rc -> runStf rc prog stf of
          Left de
            | needle `isInfixOf` show de -> pure ()
            | otherwise -> assertFailure
                ("expected rejection containing " ++ show needle ++ ", got: " ++ show de)
          Right _ -> assertFailure
            ("expected rejection containing " ++ show needle ++ ", but it elaborated/ran")

-- | A v1model program skeleton: a one-byte header, a metadata struct body, an
-- ingress control body, and an egress control body. @igDecls@ is placed in the
-- ingress control scope (for a register instantiation).
v1 :: String -> String -> String -> String -> String
v1 metaFields igDecls ingress egress = unlines
  [ "#include <core.p4>"
  , "#include <v1model.p4>"
  , "header data_t { bit<8> a; }"
  , "struct headers { data_t data; }"
  , "struct metadata {" ++ metaFields ++ "}"
  , "parser MyP(packet_in pk, out headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  state start { pk.extract(hdr.data); transition accept; } }"
  , "control MyVC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyIg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , igDecls
  , "  apply {" ++ ingress ++ "} }"
  , "control MyEg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  apply {" ++ egress ++ "} }"
  , "control MyCC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyDep(packet_out pk, in headers hdr) { apply { pk.emit(hdr.data); } }"
  , "V1Switch(MyP(), MyVC(), MyIg(), MyEg(), MyCC(), MyDep()) main;"
  ]

--------------------------------------------------------------------------------
-- v1model tests
--------------------------------------------------------------------------------

-- #1 drop: a dropped packet produces no output copy.
tDrop :: Assertion
tDrop = runCase
  (v1 " bit<8> x; " "" " mark_to_drop(std); " "")
  "packet 0 aa\n"

-- #2 unicast: egress_spec selects one output port.
tUnicast :: Assertion
tUnicast = runCase
  (v1 " bit<8> x; " "" " std.egress_spec = 1; " "")
  "packet 0 aa\nexpect 1 aa\n"

-- exit semantics: an action sets the forwarding port via an @inout@ parameter and
-- then @exit@s. Correct §11.4 behavior requires (a) the exit to terminate the
-- whole ingress control, so the post-call @egress_spec = 2@ never runs, and (b)
-- copy-out to STILL happen on the exit path, so the port set before the exit is
-- written back through the action and the control to the bus. The packet must
-- leave on port 1: a lost copy-out would drop it (egress_spec stays 0) and a
-- failed unwind would send it to port 2.
tExitCopyOut :: Assertion
tExitCopyOut = runCase
  (v1 " bit<8> x; "
     " action fwdThenExit(inout standard_metadata_t s) { s.egress_spec = 1; exit; } "
     " fwdThenExit(std); std.egress_spec = 2; "
     "")
  "packet 0 aa\nexpect 1 aa\n"

-- step trace (slice 1a): a concrete run emits a populated 'Step' execution-trace
-- tree. Replay the unicast program through 'Driver.stepP4Traced' and assert the
-- linearized label sequence is well-formed: a 'StepProgram' root carrying a
-- before-snapshot, with control and statement nodes beneath it. (Symbolic runs
-- keep no tree by construction — 'TraceForest' is @()@ in @'S@.)
tStepTrace :: Assertion
tStepTrace =
  withSystemTempFile "steptrace.p4" $ \fp h -> do
    hPutStr h (v1 " bit<8> x; " "" " std.egress_spec = 1; " "")
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> case parseSTF "packet 0 aa\nexpect 1 aa\n" of
        Left e    -> assertFailure ("stf parse failed:\n" ++ show e)
        Right stf -> case stfPacketInputs [] stf of
          Left err        -> assertFailure ("packet build failed: " ++ show err)
          Right []        -> assertFailure "no input packet parsed"
          Right (pin : _) -> case stepP4Traced prog (stfRunInput stf) pin of
            Left de  -> assertFailure ("run dispatch failed: " ++ show de)
            Right io -> case runIdentity io of
              Left ee                       -> assertFailure ("run eval error: " ++ show ee)
              Right ((_outs, root), _w, _l) -> do
                let labels = flattenLabels root
                assertEqual "root is the program node" (Just StepProgram) (stepLabel root)
                assertBool "root carries a before-snapshot" (isJust (stepBefore root))
                assertBool "trace is non-empty" (not (null labels))
                assertBool "a control node is emitted" (any isControl labels)
                assertBool "a statement node is emitted"
                  (any (\case StepStatement -> True; StepTable{} -> True; _ -> False) labels)
  where
    isControl = \case StepControl{} -> True; _ -> False

-- | The euler (pre-order) label sequence of a 'Step' tree: this node's label
-- (if any) followed by its children's, in order.
flattenLabels :: Step mode a -> [StepLabel]
flattenLabels s = maybe [] pure (stepLabel s) ++ concatMap flattenLabels (stepChildren s)

-- | Does this node bear a label satisfying the predicate?
labelIs :: (StepLabel -> Bool) -> Step mode a -> Bool
labelIs p = maybe False p . stepLabel

-- | First node (pre-order) bearing this exact label.
findStep :: (StepLabel -> Bool) -> Step mode a -> Maybe (Step mode a)
findStep p = findStepWhere (labelIs p)

-- | First node (pre-order) satisfying a node predicate (lets us pick a node by
-- what its subtree contains, not by its FQN-rewritten label name).
findStepWhere :: (Step mode a -> Bool) -> Step mode a -> Maybe (Step mode a)
findStepWhere p s
  | p s       = Just s
  | otherwise = listToMaybe (mapMaybe (findStepWhere p) (stepChildren s))

-- | Does the subtree rooted here contain a node with this exact label?
hasLabel :: StepLabel -> Step mode a -> Bool
hasLabel l = isJust . findStep (== l)

-- step trace — full shape (slice 1a): one complete v1model program exercised
-- down BOTH table paths (an installed control-plane entry, and the table's
-- default action on a miss), asserting the WHOLE 'Step' tree shape each time:
--
--   StepProgram (root; first in euler order; before-snapshot present)
--     ├─ StepControl  ...  (parser block)  ⊇ StepParserState "start","parse_more"
--     ├─ StepControl  ...  (ingress)        ⊇ StepStatement (the @identity(..)@ call)
--     │                                     ⊇ StepTable ... (fwd.apply())
--     │                                         └─ StepAction ... (hit OR default body)
--     └─ StepControl  ...  (deparser)       ⊇ StepStatement (the emit)
--
-- Every step KIND is exercised: program / control / parser-state / table /
-- action / statement. Control/table/action names are FQN-rewritten by
-- monomorphization, so they are matched by constructor + nesting; parser-state
-- names are local and matched exactly. The two runs are kept honest by replaying
-- their STF expectations through 'checkStf' (entry hit ⇒ port 2; miss ⇒ port 1).
tStepTraceShape :: Assertion
tStepTraceShape =
  withSystemTempFile "steptrace_shape.p4" $ \fp h -> do
    hPutStr h shapeProg
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> do
        let runTraced src = case parseSTF src of
              Left e    -> assertFailure ("stf parse failed:\n" ++ show e)
              Right stf ->
                let ri = stfRunInput stf
                in case prepareP4 prog ri of
                     Left de -> assertFailure ("dispatch failed: " ++ show de)
                     Right p -> case stfPacketInputs (tableSchemas p) stf of
                       Left err        -> assertFailure ("packet build failed: " ++ show err)
                       Right []        -> assertFailure "no input packet parsed"
                       Right (pin : _) -> case stepP4Traced prog ri pin of
                         Left de  -> assertFailure ("run dispatch failed: " ++ show de)
                         Right io -> case runIdentity io of
                           Left ee                      -> assertFailure ("run eval error: " ++ show ee)
                           Right ((outs, root), _w, _l) -> pure (root, checkStf stf (StfRun [outs] []))
        -- entry-hit path: the installed entry forwards to port 2.
        (rootHit, verdictHit) <- runTraced stfEntryHit
        assertEqual "entry-hit run output (port 2)" StfPass verdictHit
        assertTreeShape rootHit
        -- default-action path: a miss runs the table's default action (port 1).
        (rootDef, verdictDef) <- runTraced stfDefault
        assertEqual "default-action run output (port 1)" StfPass verdictDef
        assertTreeShape rootDef

-- | The structural oracle for 'shapeProg': assert the full 'Step' tree shape.
assertTreeShape :: Step mode a -> Assertion
assertTreeShape root = do
  let labels = flattenLabels root
      isCtrl = labelIs (\case StepControl{}     -> True; _ -> False)
      isTbl  = labelIs (\case StepTable{}       -> True; _ -> False)
      isAct  = labelIs (\case StepAction{}      -> True; _ -> False)
      nPS    = length (filter (\case StepParserState{} -> True; _ -> False) labels)
      nCtrl  = length (filter (\case StepControl{}     -> True; _ -> False) labels)
  -- root identity, euler order, snapshot.
  assertEqual "root is the program node"             (Just StepProgram) (stepLabel root)
  assertEqual "program node is first in euler order" StepProgram        (head labels)
  assertBool  "root carries a before-snapshot"       (isJust (stepBefore root))
  -- every step KIND is emitted.
  assertBool "control nodes emitted (>=3)"     (nCtrl >= 3)
  assertBool "parser-state nodes emitted (>=2)" (nPS >= 2)
  assertBool "table node emitted"              (any (\case StepTable{}  -> True; _ -> False) labels)
  assertBool "action node emitted"             (any (\case StepAction{} -> True; _ -> False) labels)
  assertBool "statement node emitted"          (StepStatement `elem` labels)
  -- parser block: a control owning the named parser states.
  parserNode <- maybe (assertFailure "no control owns parser state start") pure
                  (findStepWhere (\n -> isCtrl n && hasLabel (StepParserState "start") n) root)
  assertBool "parser block has state parse_more" (hasLabel (StepParserState "parse_more") parserNode)
  -- table apply runs an action nested beneath it.
  tblNode <- maybe (assertFailure "no StepTable node (table apply not traced)") pure
               (findStepWhere isTbl root)
  assertBool "table apply runs an action beneath it" (isJust (findStepWhere isAct tblNode))
  -- the table sits inside a control that also holds the function-call statement.
  igNode <- maybe (assertFailure "no control owns the table apply") pure
              (findStepWhere (\n -> isCtrl n && isJust (findStepWhere isTbl n)) root)
  assertBool "ingress control holds a statement (the function call)" (hasLabel StepStatement igNode)
  -- a deeply-nested node (the action) still carries a before-snapshot.
  actNode <- maybe (assertFailure "no StepAction node") pure (findStepWhere isAct root)
  assertBool "action node carries a before-snapshot" (isJust (stepBefore actNode))

-- | A complete v1model program: a two-state parser, a top-level generic function
-- called in ingress, a one-key table whose default action runs on a miss, and a
-- deparser. Exercises every 'StepLabel' kind under one program.
shapeProg :: String
shapeProg = unlines
  [ "#include <core.p4>"
  , "#include <v1model.p4>"
  , "header data_t { bit<8> a; bit<8> b; }"
  , "struct headers { data_t data; }"
  , "struct metadata { bit<8> scratch; }"
  , "T identity<T>(in T x) { return x; }"
  , "parser MyP(packet_in pk, out headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  state start { pk.extract(hdr.data); transition parse_more; }"
  , "  state parse_more { transition accept; } }"
  , "control MyVC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyIg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  action to_two() { std.egress_spec = 9w2; }"
  , "  action to_def() { std.egress_spec = 9w1; }"
  , "  table fwd {"
  , "    key = { hdr.data.a : exact; }"
  , "    actions = { to_two; to_def; }"
  , "    default_action = to_def(); }"
  , "  apply {"
  , "    meta.scratch = identity(hdr.data.b);"
  , "    fwd.apply(); } }"
  , "control MyEg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) { apply { } }"
  , "control MyCC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyDep(packet_out pk, in headers hdr) { apply { pk.emit(hdr.data); } }"
  , "V1Switch(MyP(), MyVC(), MyIg(), MyEg(), MyCC(), MyDep()) main;"
  ]

-- | An installed entry for table @fwd@: key @hdr.data.a == 0xAA@ runs @to_two@ (port 2).
stfEntryHit :: String
stfEntryHit = unlines
  [ "add fwd hdr.data.a:0xaa to_two()"
  , "packet 0 aabb"
  , "expect 2 aabb"
  ]

-- | No entry: @hdr.data.a == 0xCC@ misses, so the default action @to_def@ (port 1) runs.
stfDefault :: String
stfDefault = unlines
  [ "packet 0 ccbb"
  , "expect 1 ccbb"
  ]

-- #3 multicast: mcast_grp fans out to the group's replicas (CP config).
tMulticast :: Assertion
tMulticast = runCase
  (v1 " bit<8> x; " "" " std.mcast_grp = 1; " "")
  (unlines
    [ "mc_mgrp_create 1"
    , "mc_node_create 10 2"
    , "mc_node_create 20 3"
    , "mc_node_associate 1 0"
    , "mc_node_associate 1 1"
    , "packet 0 aa"
    , "expect 2 aa"
    , "expect 3 aa"
    ])

-- #4 clone I2E (plain clone): the clone preserves NO user metadata. The clone
-- (instance_type 1) drops itself if a scribbled ingress field leaked.
tCloneI2E :: Assertion
tCloneI2E = runCase
  (v1 " bit<8> scribble; " ""
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  std.egress_spec = 1;"
       , "  meta.scribble = 0xCC;"
       , "  clone(CloneType.I2E, 32w5);"
       , "}" ])
     (unlines
       [ "if (std.instance_type == 1) {"
       , "  if (meta.scribble == 0xCC) { mark_to_drop(std); }"
       , "}" ]))
  (unlines [ "mirroring_add 5 2", "packet 0 aa", "expect 1 aa", "expect 2 aa" ])

-- #5 clone E2E (faithful): the clone carries end-of-egress headers but receives
-- FRESH standard_metadata + user metadata. It drops itself if the egress scribble
-- leaked into the clone.
tCloneE2E :: Assertion
tCloneE2E = runCase
  (v1 " bit<8> scribble; " ""
     " std.egress_spec = 1; "
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  meta.scribble = 0xCC;"
       , "  clone(CloneType.E2E, 32w5);"
       , "} else if (std.instance_type == 2) {"
       , "  if (meta.scribble == 0xCC) { mark_to_drop(std); }"
       , "}" ]))
  (unlines [ "mirroring_add 5 2", "packet 0 aa", "expect 1 aa", "expect 2 aa" ])

-- #6 resubmit + @field_list: the tagged field survives the resubmit while an
-- untagged field is reset to the pre-ingress baseline.
tResubmit :: Assertion
tResubmit = runCase
  (v1 (unlines [ " @field_list(1) bit<8> kept;", " bit<8> dropped; " ]) ""
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  meta.kept = 0xAA; meta.dropped = 0xBB;"
       , "  resubmit_preserving_field_list(1);"
       , "} else {"
       , "  if (meta.kept == 0xAA && meta.dropped != 0xBB) { std.egress_spec = 1; }"
       , "  else { std.egress_spec = 2; }"
       , "}" ])
     "")
  "packet 0 aa\nexpect 1 aa\n"

-- #7 recirculate + @field_list: same preservation, on the egress-driven
-- recirculate path.
tRecirculate :: Assertion
tRecirculate = runCase
  (v1 (unlines [ " @field_list(1) bit<8> kept;", " bit<8> dropped; " ]) ""
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  meta.kept = 0xAA; meta.dropped = 0xBB; std.egress_spec = 1;"
       , "} else if (std.instance_type == 4) {"
       , "  if (meta.kept == 0xAA && meta.dropped != 0xBB) { std.egress_spec = 1; }"
       , "  else { std.egress_spec = 2; }"
       , "}" ])
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  recirculate_preserving_field_list(1);"
       , "}" ]))
  "packet 0 aa\nexpect 1 aa\n"

-- #8 clone_preserving_field_list (I2E): the clone preserves the tagged field and
-- resets the untagged one (contrast with #4's plain clone).
tClonePreserving :: Assertion
tClonePreserving = runCase
  (v1 (unlines [ " @field_list(1) bit<8> kept;", " bit<8> dropped; " ]) ""
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  std.egress_spec = 1;"
       , "  meta.kept = 0xAA; meta.dropped = 0xBB;"
       , "  clone_preserving_field_list(CloneType.I2E, 32w5, 1);"
       , "}" ])
     (unlines
       [ "if (std.instance_type == 1) {"
       , "  if (!(meta.kept == 0xAA && meta.dropped != 0xBB)) { mark_to_drop(std); }"
       , "}" ]))
  (unlines [ "mirroring_add 5 2", "packet 0 aa", "expect 1 aa", "expect 2 aa" ])

-- #9 last-call-wins: with two preserving calls naming different field lists, the
-- LAST call's list is the one preserved.
tLastCallWins :: Assertion
tLastCallWins = runCase
  (v1 (unlines [ " @field_list(1) bit<8> a1;", " @field_list(2) bit<8> a2; " ]) ""
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  meta.a1 = 0xAA; meta.a2 = 0xBB;"
       , "  resubmit_preserving_field_list(1);"
       , "  resubmit_preserving_field_list(2);"
       , "} else {"
       , "  if (meta.a2 == 0xBB && meta.a1 != 0xAA) { std.egress_spec = 1; }"
       , "  else { std.egress_spec = 2; }"
       , "}" ])
     "")
  "packet 0 aa\nexpect 1 aa\n"

-- #15 register persistence: a register write in ingress survives a recirculate
-- (persistent state is not reset by re-entry), unlike user metadata.
tRegisterPersist :: Assertion
tRegisterPersist = runCase
  (v1 " bit<8> x; " " register<bit<8>>(1) reg; "
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  reg.write(0, 0xAA); std.egress_spec = 1;"
       , "} else if (std.instance_type == 4) {"
       , "  bit<8> v; reg.read(v, 0);"
       , "  if (v == 0xAA) { std.egress_spec = 1; } else { std.egress_spec = 2; }"
       , "}" ])
     (unlines
       [ "if (std.instance_type == 0) {"
       , "  recirculate_preserving_field_list(1);"
       , "}" ]))
  "packet 0 aa\nexpect 1 aa\n"

-- Slice 0: an STF register_write seeds the register (its value steers
-- forwarding, so the expect line witnesses the seed took effect), and a
-- register_read with a p4c-style "# expect" annotation checks the post-run cell
-- the program wrote.
tRegisterStf :: Assertion
tRegisterStf = runCase
  (v1 " bit<8> x; " " register<bit<8>>(4) reg; "
     (unlines
       [ "bit<8> v; reg.read(v, 0);"
       , "if (v == 0x07) { std.egress_spec = 1; } else { std.egress_spec = 2; }"
       , "reg.write(0, 0x42);" ])
     "")
  (unlines
     [ "register_write reg 0 7"
     , "packet 0 aa"
     , "expect 1 aa"
     , "register_read reg 0"
     , "# expect 66" ])

--------------------------------------------------------------------------------
-- PSA skeleton + tests
--------------------------------------------------------------------------------

-- | A PSA program skeleton: a one-byte header, a @kept@/@dropped@ user-metadata
-- struct, and one-byte bridge structs for each of the five PSA inter-block
-- metadata buses (NM\/CI2EM\/CE2EM\/RESUBM\/RECIRCM). The six block bodies are
-- supplied as hooks (parser bodies run after @extract@; deparser bodies run
-- before @emit@).
psa :: String  -- ^ IngressParser body
    -> String  -- ^ Ingress apply body
    -> String  -- ^ IngressDeparser body
    -> String  -- ^ EgressParser body
    -> String  -- ^ Egress apply body
    -> String  -- ^ EgressDeparser body
    -> String
psa ipBody igBody idBody epBody egBody edBody = unlines
  [ "#include <core.p4>"
  , "#include <bmv2/psa.p4>"
  , "header data_t { bit<8> a; }"
  , "struct headers { data_t data; }"
  , "struct metadata { bit<8> kept; bit<8> dropped; }"
  , "struct nm_t { bit<8> b; }"
  , "struct ci2e_t { bit<8> b; }"
  , "struct ce2e_t { bit<8> b; }"
  , "struct rsb_t { bit<8> b; }"
  , "struct rcl_t { bit<8> b; }"
  , "parser IP(packet_in buffer, out headers hdr, inout metadata meta,"
  , "          in psa_ingress_parser_input_metadata_t istd,"
  , "          in rsb_t resubmit_meta, in rcl_t recirculate_meta) {"
  , "  state start { buffer.extract(hdr.data);" ++ ipBody ++ " transition accept; } }"
  , "control IG(inout headers hdr, inout metadata meta,"
  , "           in psa_ingress_input_metadata_t istd,"
  , "           inout psa_ingress_output_metadata_t ostd) {"
  , "  apply {" ++ igBody ++ "} }"
  , "control ID(packet_out buffer, out ci2e_t clone_i2e_meta, out rsb_t resubmit_meta,"
  , "           out nm_t normal_meta, inout headers hdr, in metadata meta,"
  , "           in psa_ingress_output_metadata_t istd) {"
  , "  apply {" ++ idBody ++ " buffer.emit(hdr.data); } }"
  , "parser EP(packet_in buffer, out headers hdr, inout metadata meta,"
  , "          in psa_egress_parser_input_metadata_t istd,"
  , "          in nm_t normal_meta, in ci2e_t clone_i2e_meta, in ce2e_t clone_e2e_meta) {"
  , "  state start { buffer.extract(hdr.data);" ++ epBody ++ " transition accept; } }"
  , "control EG(inout headers hdr, inout metadata meta,"
  , "           in psa_egress_input_metadata_t istd,"
  , "           inout psa_egress_output_metadata_t ostd) {"
  , "  apply {" ++ egBody ++ "} }"
  , "control ED(packet_out buffer, out ce2e_t clone_e2e_meta, out rcl_t recirculate_meta,"
  , "           inout headers hdr, in metadata meta,"
  , "           in psa_egress_output_metadata_t istd,"
  , "           in psa_egress_deparser_input_metadata_t edstd) {"
  , "  apply {" ++ edBody ++ " buffer.emit(hdr.data); } }"
  , "PSA_Switch(IngressPipeline(IP(), IG(), ID()), PacketReplicationEngine(),"
  , "           EgressPipeline(EP(), EG(), ED()), BufferingQueueingEngine()) main;"
  ]

-- #10 PSA unicast + drop: send_to_port forwards; the default drop (ostd.drop is
-- initially true) drops a packet for which no action is taken.
tPsaUnicast :: Assertion
tPsaUnicast = runCase
  (psa "" " if (hdr.data.a == 0x01) { send_to_port(ostd, (PortId_t)1); } " "" "" "" "")
  "packet 0 01\nexpect 1 01\npacket 0 02\n"

-- #11 PSA multicast fan-out: multicast() replicates to the group's members.
tPsaMulticast :: Assertion
tPsaMulticast = runCase
  (psa "" " multicast(ostd, (MulticastGroup_t)1); " "" "" "" "")
  (unlines
    [ "mc_mgrp_create 1"
    , "mc_node_create 10 2"
    , "mc_node_create 20 3"
    , "mc_node_associate 1 0"
    , "mc_node_associate 1 1"
    , "packet 0 aa"
    , "expect 2 aa"
    , "expect 3 aa"
    ])

-- #12 PSA normal_meta crosses ingress->egress; egress user_meta is FRESH. The
-- packet survives only if the bridged value arrived AND the ingress user-meta
-- scribble did NOT leak into egress.
tPsaNormalMeta :: Assertion
tPsaNormalMeta = runCase
  (psa
     ""
     " meta.kept = 0xAA; meta.dropped = 0xBB; send_to_port(ostd, (PortId_t)1); "
     " if (psa_normal(istd)) { normal_meta.b = 0xAA; } "
     " meta.kept = normal_meta.b; "
     " if (!(meta.kept == 0xAA && meta.dropped != 0xBB)) { egress_drop(ostd); } "
     "")
  "packet 0 aa\nexpect 1 aa\n"

-- #13 PSA resubmit_meta carries across a resubmit (RESUBM bus), distinguished
-- by istd.packet_path.
tPsaResubmit :: Assertion
tPsaResubmit = runCase
  (psa
     " meta.kept = resubmit_meta.b; "
     (unlines
       [ "if (istd.packet_path == PSA_PacketPath_t.NORMAL) {"
       , "  meta.kept = 0xAA; ostd.drop = false; ostd.resubmit = true;"
       , "} else if (istd.packet_path == PSA_PacketPath_t.RESUBMIT) {"
       , "  if (meta.kept == 0xAA) { send_to_port(ostd, (PortId_t)1); }"
       , "}" ])
     " if (psa_resubmit(istd)) { resubmit_meta.b = meta.kept; } "
     "" "" "")
  "packet 0 aa\nexpect 1 aa\n"

-- #14 PSA recirculate_meta carries across a recirculate (RECIRCM bus): egress
-- writes the bus, the recirculated ingress reads it.
tPsaRecirculate :: Assertion
tPsaRecirculate = runCase
  (psa
     " meta.kept = recirculate_meta.b; "
     (unlines
       [ "if (istd.packet_path == PSA_PacketPath_t.NORMAL) {"
       , "  send_to_port(ostd, PSA_PORT_RECIRCULATE);"
       , "} else if (istd.packet_path == PSA_PacketPath_t.RECIRCULATE) {"
       , "  if (meta.kept == 0xAA) { send_to_port(ostd, (PortId_t)1); }"
       , "}" ])
     ""
     ""
     " meta.kept = 0xAA; "
     " if (psa_recirculate(istd, edstd)) { recirculate_meta.b = meta.kept; } ")
  "packet 0 aa\nexpect 1 aa\n"

-- #16 PSA clone i2e (CLONE_I2E): ingress sets ostd.clone + clone_session_id, so
-- the PRE copies the ingress-deparsed packet to the mirror session's port with
-- packet_path = CLONE_I2E. The original is dropped (default drop=true, no
-- send_to_port); egress drops anything that is NOT a CLONE_I2E packet, so only the
-- clone emerges — on the session port (2).
tPsaCloneI2E :: Assertion
tPsaCloneI2E = runCase
  (psa
     ""
     " ostd.clone = true; ostd.clone_session_id = (CloneSessionId_t)1; "
     ""
     ""
     " if (istd.packet_path != PSA_PacketPath_t.CLONE_I2E) { egress_drop(ostd); } "
     "")
  "mirroring_add 1 2\npacket 0 aa\nexpect 2 aa\n"

-- #17 PSA clone e2e (CLONE_E2E): ingress forwards the original to egress; on the
-- non-clone egress pass the program sets ostd.clone + clone_session_id and drops
-- the original, so only the egress clone emerges — on the session port (2) with
-- packet_path = CLONE_E2E. The clone pass guards on packet_path so it does not
-- re-clone.
tPsaCloneE2E :: Assertion
tPsaCloneE2E = runCase
  (psa
     ""
     " send_to_port(ostd, (PortId_t)1); "
     ""
     ""
     (unlines
       [ "if (istd.packet_path != PSA_PacketPath_t.CLONE_E2E) {"
       , "  ostd.clone = true; ostd.clone_session_id = (CloneSessionId_t)1; ostd.drop = true;"
       , "}" ])
     "")
  "mirroring_add 1 2\npacket 0 aa\nexpect 2 aa\n"

--------------------------------------------------------------------------------
-- PNA skeleton + tests (B3a)
--------------------------------------------------------------------------------

-- | A minimal PNA program: a one-byte header and the single-pass
-- @PNA_NIC(MainParser, MainControl, MainDeparser)@. The MainControl apply body is
-- the hook — PNA forwarding is via extern functions (@send_to_port@/@drop_packet@),
-- not output metadata.
pna :: String -> String
pna mainBody = unlines
  [ "#include <core.p4>"
  , "#include <bmv2/pna.p4>"
  , "header data_t { bit<8> a; }"
  , "struct headers { data_t data; }"
  , "struct metadata { bit<8> kept; }"
  , "parser MainParserImpl(packet_in pkt, out headers hdr, inout metadata meta,"
  , "                      in pna_main_parser_input_metadata_t istd) {"
  , "  state start { pkt.extract(hdr.data); transition accept; } }"
  , "control MainControlImpl(inout headers hdr, inout metadata meta,"
  , "                        in pna_main_input_metadata_t istd,"
  , "                        inout pna_main_output_metadata_t ostd) {"
  , "  apply {" ++ mainBody ++ "} }"
  , "control MainDeparserImpl(packet_out pkt, inout headers hdr, in metadata meta,"
  , "                         in pna_main_output_metadata_t ostd) {"
  , "  apply { pkt.emit(hdr.data); } }"
  , "PNA_NIC(MainParserImpl(), MainControlImpl(), MainDeparserImpl()) main;"
  ]

-- #18 PNA default disposition: with no forwarding function called, bmv2 pna_nic
-- implicitly forwards to port 0 (drop_var=false, output_port=0).
tPnaDefault :: Assertion
tPnaDefault = runCase (pna "") "packet 0 aa\nexpect 0 aa\n"

-- #19 PNA send_to_port: forward to the chosen port.
tPnaSend :: Assertion
tPnaSend = runCase (pna " send_to_port((PortId_t)1); ") "packet 0 aa\nexpect 1 aa\n"

-- #20 PNA drop_packet: the packet is dropped (no output).
tPnaDrop :: Assertion
tPnaDrop = runCase (pna " drop_packet(); ") "packet 0 aa\n"

-- | The tc cell skeleton (same 3-block pipeline, the @tc/pna.p4@ dialect — it
-- adds @recirculate()@ and the @recirculated@ main-input field).
pnaTc :: String -> String
pnaTc mainBody = unlines
  [ "#include <core.p4>"
  , "#include <tc/pna.p4>"
  , "header data_t { bit<8> a; }"
  , "struct headers { data_t data; }"
  , "struct metadata { bit<8> kept; }"
  , "parser MainParserImpl(packet_in pkt, out headers hdr, inout metadata meta,"
  , "                      in pna_main_parser_input_metadata_t istd) {"
  , "  state start { pkt.extract(hdr.data); transition accept; } }"
  , "control MainControlImpl(inout headers hdr, inout metadata meta,"
  , "                        in pna_main_input_metadata_t istd,"
  , "                        inout pna_main_output_metadata_t ostd) {"
  , "  apply {" ++ mainBody ++ "} }"
  , "control MainDeparserImpl(packet_out pkt, inout headers hdr, in metadata meta,"
  , "                         in pna_main_output_metadata_t ostd) {"
  , "  apply { pkt.emit(hdr.data); } }"
  , "PNA_NIC(MainParserImpl(), MainControlImpl(), MainDeparserImpl()) main;"
  ]

-- #21 PNA is_host_port: with no network ports configured (default), the input
-- port (0) is a host port, so the then-branch forwards to port 1.
tPnaIsHostPort :: Assertion
tPnaIsHostPort = runCase
  (pna " if (is_host_port(istd.input_port)) { send_to_port((PortId_t)1); } else { send_to_port((PortId_t)2); } ")
  "packet 0 aa\nexpect 1 aa\n"

-- #22 PNA SelectByDirection: is_net_port(0) is false under the default (all-host)
-- classification, so the from_host value (port 1) is selected.
tPnaSelectDir :: Assertion
tPnaSelectDir = runCase
  (pna " send_to_port(SelectByDirection(is_net_port(istd.input_port), (PortId_t)9, (PortId_t)1)); ")
  "packet 0 aa\nexpect 1 aa\n"

-- #23 PNA mirror_packet: an extra copy to the mirror session's port (2),
-- independent of the forwarding copy (port 3).
tPnaMirror :: Assertion
tPnaMirror = runCase
  (pna " mirror_packet((MirrorSlotId_t)0, (MirrorSessionId_t)1); send_to_port((PortId_t)3); ")
  "mirroring_add 1 2\npacket 0 aa\nexpect 3 aa\nexpect 2 aa\n"

-- #24 PNA tc recirculate(): in the TC (P4-TC) dialect there is NO
-- `extern void recirculate();` — upstream p4lang/p4c `p4include/tc/pna.p4`
-- declares `recirculate` only as a `bool` field of `pna_main_input_metadata_t`
-- (recirculation is requested via that metadata bool; the `recirculate()` extern
-- exists ONLY in the generic and dpdk pna.p4 variants). Our `tc/pna.p4` matches
-- upstream TC, so calling `recirculate()` here is ill-formed and is correctly
-- rejected at elaboration with `UnknownExtern "recirculate"`. (Faithful TC
-- recirculation via the metadata bool is a separate PNA-arch modeling task.)
tPnaTcRecirc :: Assertion
tPnaTcRecirc = rejectCase
  (pnaTc " if (istd.recirculated) { send_to_port((PortId_t)1); } else { recirculate(); } ")
  "packet 0 aa\nexpect 1 aa\n"
  "UnknownExtern \"recirculate\""

--------------------------------------------------------------------------------
-- TNA skeleton + tests (B4 / slice T1)
--------------------------------------------------------------------------------

-- | A minimal TNA program in the faithful provisioning shape: the arch prepends
-- @ingress_intrinsic_metadata_t@ (64b) + phase-0 (@PORT_METADATA_SIZE@ = 64b) to
-- the wire, so the ingress parser EXTRACTS the intrinsic header and ADVANCEs past
-- phase-0 (the canonical @TofinoIngressParser@ idiom); egress extracts
-- @egress_intrinsic_metadata_t@. The ingress hook is the @apply@ body.
tna :: String -> String
tna igBody = unlines
  [ "#include <core.p4>"
  , "#include <tna.p4>"
  , "header data_t { bit<8> a; }"
  , "struct header_t { data_t data; }"
  , "struct metadata_t { bit<8> unused; }"
  , "parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,"
  , "                out ingress_intrinsic_metadata_t ig_intr_md) {"
  , "  state start {"
  , "    pkt.extract(ig_intr_md);"
  , "    pkt.advance(PORT_METADATA_SIZE);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Ig(inout header_t hdr, inout metadata_t ig_md,"
  , "           in ingress_intrinsic_metadata_t ig_intr_md,"
  , "           in ingress_intrinsic_metadata_from_parser_t ig_prsr_md,"
  , "           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,"
  , "           inout ingress_intrinsic_metadata_for_tm_t ig_tm_md) {"
  , "  apply {" ++ igBody ++ "} }"
  , "control IgDeparser(packet_out pkt, inout header_t hdr, in metadata_t ig_md,"
  , "                   in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,"
  , "                out egress_intrinsic_metadata_t eg_intr_md) {"
  , "  state start {"
  , "    pkt.extract(eg_intr_md);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Eg(inout header_t hdr, inout metadata_t eg_md,"
  , "           in egress_intrinsic_metadata_t eg_intr_md,"
  , "           in egress_intrinsic_metadata_from_parser_t eg_prsr_md,"
  , "           inout egress_intrinsic_metadata_for_deparser_t eg_dprsr_md,"
  , "           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {"
  , "  apply { } }"
  , "control EgDeparser(packet_out pkt, inout header_t hdr, in metadata_t eg_md,"
  , "                   in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "Pipeline(IgParser(), Ig(), IgDeparser(), EgParser(), Eg(), EgDeparser()) pipe;"
  , "Switch(pipe) main;"
  ]

-- T1 #1: unicast forward via ucast_egress_port (= ingress_port), and a
-- data-dependent drop via drop_ctl bit 0. Packet on port 1 with a==0xaa is
-- forwarded to port 1; a==0xff sets drop_ctl ⇒ no output copy.
tTnaForward :: Assertion
tTnaForward = runCase
  (tna (unlines
     [ "ig_tm_md.ucast_egress_port = ig_intr_md.ingress_port;"
     , "if (hdr.data.a == 0xff) { ig_dprsr_md.drop_ctl = 3w1; }" ]))
  (unlines [ "packet 1 aa", "expect 1 aa", "packet 1 ff" ])

-- | As 'tna' but the parser consumes phase-0 via @port_metadata_unpack<T>@
-- (T = a 64-bit header = PORT_METADATA_SIZE) instead of @advance@. If unpack reads
-- or advances the phase-0 region wrong, the subsequent @hdr@ extract misaligns and
-- the emitted payload changes — so the round-trip payload is the oracle.
tnaUnpack :: String -> String
tnaUnpack igBody = unlines
  [ "#include <core.p4>"
  , "#include <tna.p4>"
  , "header data_t { bit<8> a; }"
  , "header port_md_t { bit<64> f; }"
  , "struct header_t { data_t data; }"
  , "struct metadata_t { bit<64> pm; }"
  , "parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,"
  , "                out ingress_intrinsic_metadata_t ig_intr_md) {"
  , "  state start {"
  , "    pkt.extract(ig_intr_md);"
  , "    port_md_t pmd = port_metadata_unpack<port_md_t>(pkt);"
  , "    ig_md.pm = pmd.f;"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Ig(inout header_t hdr, inout metadata_t ig_md,"
  , "           in ingress_intrinsic_metadata_t ig_intr_md,"
  , "           in ingress_intrinsic_metadata_from_parser_t ig_prsr_md,"
  , "           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,"
  , "           inout ingress_intrinsic_metadata_for_tm_t ig_tm_md) {"
  , "  apply {" ++ igBody ++ "} }"
  , "control IgDeparser(packet_out pkt, inout header_t hdr, in metadata_t ig_md,"
  , "                   in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,"
  , "                out egress_intrinsic_metadata_t eg_intr_md) {"
  , "  state start {"
  , "    pkt.extract(eg_intr_md);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Eg(inout header_t hdr, inout metadata_t eg_md,"
  , "           in egress_intrinsic_metadata_t eg_intr_md,"
  , "           in egress_intrinsic_metadata_from_parser_t eg_prsr_md,"
  , "           inout egress_intrinsic_metadata_for_deparser_t eg_dprsr_md,"
  , "           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {"
  , "  apply { } }"
  , "control EgDeparser(packet_out pkt, inout header_t hdr, in metadata_t eg_md,"
  , "                   in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "Pipeline(IgParser(), Ig(), IgDeparser(), EgParser(), Eg(), EgDeparser()) pipe;"
  , "Switch(pipe) main;"
  ]

-- T1 #2: the parser unpacks the phase-0 region with @port_metadata_unpack@; the
-- packet still forwards by ingress_port and the payload round-trips intact,
-- witnessing that unpack read + consumed exactly PORT_METADATA_SIZE.
tTnaPortMetaUnpack :: Assertion
tTnaPortMetaUnpack = runCase
  (tnaUnpack " ig_tm_md.ucast_egress_port = ig_intr_md.ingress_port; ")
  (unlines [ "packet 2 ab", "expect 2 ab" ])

-- | As 'tna' but with a control-local @Register@ + @RegisterAction@ whose
-- abstract @apply(inout value, out rv)@ returns the old lane value and writes
-- back @value + 1@ (the read-modify-write T3-B models). The 2-byte payload is
-- both bytes overwritten by two @execute(0)@ calls on the SAME index, so the
-- emitted payload is a pure oracle for the RMW: the first call returns the
-- initial lane (0) and stores 1; the second observes that stored 1 and stores 2.
tnaReg :: String -> String
tnaReg igBody = unlines
  [ "#include <core.p4>"
  , "#include <tna.p4>"
  , "header data_t { bit<8> a; bit<8> b; }"
  , "struct header_t { data_t data; }"
  , "struct metadata_t { bit<8> unused; }"
  , "parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,"
  , "                out ingress_intrinsic_metadata_t ig_intr_md) {"
  , "  state start {"
  , "    pkt.extract(ig_intr_md);"
  , "    pkt.advance(PORT_METADATA_SIZE);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Ig(inout header_t hdr, inout metadata_t ig_md,"
  , "           in ingress_intrinsic_metadata_t ig_intr_md,"
  , "           in ingress_intrinsic_metadata_from_parser_t ig_prsr_md,"
  , "           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,"
  , "           inout ingress_intrinsic_metadata_for_tm_t ig_tm_md) {"
  , "  Register<bit<8>, bit<8>>(2) reg;"
  , "  RegisterAction<bit<8>, bit<8>, bit<8>>(reg) ra = {"
  , "    void apply(inout bit<8> value, out bit<8> rv) {"
  , "      rv = value;"
  , "      value = value + 1;"
  , "    } };"
  , "  apply {" ++ igBody ++ "} }"
  , "control IgDeparser(packet_out pkt, inout header_t hdr, in metadata_t ig_md,"
  , "                   in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,"
  , "                out egress_intrinsic_metadata_t eg_intr_md) {"
  , "  state start {"
  , "    pkt.extract(eg_intr_md);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Eg(inout header_t hdr, inout metadata_t eg_md,"
  , "           in egress_intrinsic_metadata_t eg_intr_md,"
  , "           in egress_intrinsic_metadata_from_parser_t eg_prsr_md,"
  , "           inout egress_intrinsic_metadata_for_deparser_t eg_dprsr_md,"
  , "           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {"
  , "  apply { } }"
  , "control EgDeparser(packet_out pkt, inout header_t hdr, in metadata_t eg_md,"
  , "                   in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "Pipeline(IgParser(), Ig(), IgDeparser(), EgParser(), Eg(), EgDeparser()) pipe;"
  , "Switch(pipe) main;"
  ]

-- T3-B: a control-local @RegisterAction@ whose abstract @apply@ returns the old
-- lane and writes back @value + 1@. The lane is STF-seeded to 5 (the abstract
-- TNA target has no register zero-init policy, so an unseeded read is undefined);
-- two @execute(0)@ calls then read-modify-write the SAME lane in one packet, so
-- the emitted payload is a pure oracle: a = old 5 (lane := 6), b = old 6 (lane
-- := 7). The post-run @register_read@ witnesses the final write-back of 7.
tTnaRegExec :: Assertion
tTnaRegExec = runCase
  (tnaReg (unlines
     [ "ig_tm_md.ucast_egress_port = ig_intr_md.ingress_port;"
     , "hdr.data.a = ra.execute(0);"
     , "hdr.data.b = ra.execute(0);" ]))
  (unlines
     [ "register_write reg 0 5"
     , "packet 1 0000"
     , "expect 1 0506"
     , "register_read reg 0"
     , "# expect 7" ])

-- | As 'tna' but with a control-local @Checksum()@ and a 3-field header
-- (@a@/@b@/@csum@). The apply folds @{a, b}@ into the accumulator, subtracts
-- @{b}@ back out, and writes the complemented running sum into @csum@ — the
-- incremental RFC-1624 path (add → subtract → get).
tnaChecksum :: String -> String
tnaChecksum igBody = unlines
  [ "#include <core.p4>"
  , "#include <tna.p4>"
  , "header data_t { bit<16> a; bit<16> b; bit<16> csum; }"
  , "struct header_t { data_t data; }"
  , "struct metadata_t { bit<8> unused; }"
  , "parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,"
  , "                out ingress_intrinsic_metadata_t ig_intr_md) {"
  , "  state start {"
  , "    pkt.extract(ig_intr_md);"
  , "    pkt.advance(PORT_METADATA_SIZE);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Ig(inout header_t hdr, inout metadata_t ig_md,"
  , "           in ingress_intrinsic_metadata_t ig_intr_md,"
  , "           in ingress_intrinsic_metadata_from_parser_t ig_prsr_md,"
  , "           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,"
  , "           inout ingress_intrinsic_metadata_for_tm_t ig_tm_md) {"
  , "  Checksum() csum;"
  , "  apply {" ++ igBody ++ "} }"
  , "control IgDeparser(packet_out pkt, inout header_t hdr, in metadata_t ig_md,"
  , "                   in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,"
  , "                out egress_intrinsic_metadata_t eg_intr_md) {"
  , "  state start {"
  , "    pkt.extract(eg_intr_md);"
  , "    pkt.extract(hdr.data);"
  , "    transition accept; } }"
  , "control Eg(inout header_t hdr, inout metadata_t eg_md,"
  , "           in egress_intrinsic_metadata_t eg_intr_md,"
  , "           in egress_intrinsic_metadata_from_parser_t eg_prsr_md,"
  , "           inout egress_intrinsic_metadata_for_deparser_t eg_dprsr_md,"
  , "           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {"
  , "  apply { } }"
  , "control EgDeparser(packet_out pkt, inout header_t hdr, in metadata_t eg_md,"
  , "                   in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "Pipeline(IgParser(), Ig(), IgDeparser(), EgParser(), Eg(), EgDeparser()) pipe;"
  , "Switch(pipe) main;"
  ]

-- T4-A/B: add {a,b} then subtract {b} leaves the one's-complement sum of {a}
-- in the accumulator, so get() = ~a. For a=0x1234, b=0x5678: the end-around-carry
-- fold of (a+b) minus b folds back to a, complemented to 0xEDCB. The emitted csum
-- field is the oracle for add + subtract + get over the shared csum16 kernel.
tTnaChecksum :: Assertion
tTnaChecksum = runCase
  (tnaChecksum (unlines
     [ "ig_tm_md.ucast_egress_port = ig_intr_md.ingress_port;"
     , "csum.add({hdr.data.a, hdr.data.b});"
     , "csum.subtract({hdr.data.b});"
     , "hdr.data.csum = csum.get();" ]))
  (unlines [ "packet 1 123456780000", "expect 1 12345678edcb" ])

-- T4-C: @subtract_all_and_deposit@ in the parser. The parser adds @fa@, deposits
-- the running checksum into @ig_md.resid@ and marks the instance an auto-subtract
-- sink; the subsequent @pkt.extract(hdr.fb)@ is auto-subtracted from the running
-- sum, refreshing the deposited residual. For fa=0x1234, fb=0x0011 the residual is
-- ~(0x1234 - 0x0011) = ~0x1223 = 0xEDDC (one's-complement: end-around-carry fold of
-- 0x1234 + ~0x0011). The control copies @resid@ into the emitted @fr@ header, which
-- is the oracle for deposit + the post-extract auto-subtract coupling.
tnaChecksumResidual :: String
tnaChecksumResidual = unlines
  [ "#include <core.p4>"
  , "#include <tna.p4>"
  , "header w_t { bit<16> v; }"
  , "struct header_t { w_t fa; w_t fb; w_t fr; }"
  , "struct metadata_t { bit<16> resid; }"
  , "parser IgParser(packet_in pkt, out header_t hdr, out metadata_t ig_md,"
  , "                out ingress_intrinsic_metadata_t ig_intr_md) {"
  , "  Checksum() csum;"
  , "  state start {"
  , "    pkt.extract(ig_intr_md);"
  , "    pkt.advance(PORT_METADATA_SIZE);"
  , "    pkt.extract(hdr.fa);"
  , "    csum.add({hdr.fa.v});"
  , "    csum.subtract_all_and_deposit(ig_md.resid);"
  , "    pkt.extract(hdr.fb);"
  , "    transition accept; } }"
  , "control Ig(inout header_t hdr, inout metadata_t ig_md,"
  , "           in ingress_intrinsic_metadata_t ig_intr_md,"
  , "           in ingress_intrinsic_metadata_from_parser_t ig_prsr_md,"
  , "           inout ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md,"
  , "           inout ingress_intrinsic_metadata_for_tm_t ig_tm_md) {"
  , "  apply {"
  , "    ig_tm_md.ucast_egress_port = ig_intr_md.ingress_port;"
  , "    hdr.fr.setValid();"
  , "    hdr.fr.v = ig_md.resid; } }"
  , "control IgDeparser(packet_out pkt, inout header_t hdr, in metadata_t ig_md,"
  , "                   in ingress_intrinsic_metadata_for_deparser_t ig_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "parser EgParser(packet_in pkt, out header_t hdr, out metadata_t eg_md,"
  , "                out egress_intrinsic_metadata_t eg_intr_md) {"
  , "  state start {"
  , "    pkt.extract(eg_intr_md);"
  , "    pkt.extract(hdr.fa);"
  , "    pkt.extract(hdr.fb);"
  , "    pkt.extract(hdr.fr);"
  , "    transition accept; } }"
  , "control Eg(inout header_t hdr, inout metadata_t eg_md,"
  , "           in egress_intrinsic_metadata_t eg_intr_md,"
  , "           in egress_intrinsic_metadata_from_parser_t eg_prsr_md,"
  , "           inout egress_intrinsic_metadata_for_deparser_t eg_dprsr_md,"
  , "           inout egress_intrinsic_metadata_for_output_port_t eg_oport_md) {"
  , "  apply { } }"
  , "control EgDeparser(packet_out pkt, inout header_t hdr, in metadata_t eg_md,"
  , "                   in egress_intrinsic_metadata_for_deparser_t eg_dprsr_md) {"
  , "  apply { pkt.emit(hdr); } }"
  , "Pipeline(IgParser(), Ig(), IgDeparser(), EgParser(), Eg(), EgDeparser()) pipe;"
  , "Switch(pipe) main;"
  ]

tTnaChecksumResidual :: Assertion
tTnaChecksumResidual = runCase tnaChecksumResidual
  (unlines [ "packet 1 12340011", "expect 1 12340011eddc" ])

--------------------------------------------------------------------------------
-- Clock + meter harness (slices 1 + 2)
--------------------------------------------------------------------------------

-- | A bare per-run environment for an inline concrete replay: empty control
-- plane, fresh persistent state, permissive missing-input policy.
bareRunInput :: RunInput 'C
bareRunInput = RunInput
  { riControl     = emptyControlPlaneInput
  , riSeed        = SeedInitial
  , riRunConfig   = RunConfig { rcRecircBound = 8, rcSymbolNamespace = "test", rcMissingPolicy = Permissive }
  , riConstraints = []
  , riBinders     = []
  }

-- | Elaborate and concretely replay an inline program over hand-built one-byte
-- packets, each carrying an explicit clock instant (@Just t@) or the step-index
-- default (@Nothing@), plus a step-0 control program built from the prepared
-- static context (so a meter-config op can resolve the instance's schema name).
-- Returns the egress port chosen per packet (@Nothing@ = no output copy). Unlike
-- the STF 'runCase' path, this exposes 'piTime' and 'piControl' directly.
stepPorts :: String -> (StaticContext 'C -> CPProgram) -> [(Word8, Maybe Integer)] -> IO [Maybe Integer]
stepPorts p4src mkCp0 steps =
  withSystemTempFile "feature.p4" $ \fp h -> do
    hPutStr h p4src
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> case stfReplayRung Nothing prog of
        Left de  -> assertFailure ("dispatch failed: " ++ show de)
        Right rc -> case prepareP4At rc prog bareRunInput of
          Left de -> assertFailure ("prepare failed: " ++ show de)
          Right p ->
            let cp0  = mkCp0 (ecStatic (p4Context p))
                pins = [ PacketInput
                           { piPacket   = packetCursorFromBytes [b]
                           , piPort     = mkConWordN 16 0
                           , piMetadata = []
                           , piControl  = if i == (0 :: Int) then cp0 else []
                           , piTime     = fmap toSym mt }
                       | (i, (b, mt)) <- zip [0 ..] steps ]
                res = fmap (\((r, _st), _w, _l) -> r)
                        $ runIdentity
                        $ runIWithContext @'C
                            (do p4Instantiate p; mapM (p4Step p) pins)
                            (p4Context p)
                            ((emptyConfig @'C) { rtPersistentState = seedPersistentState (riSeed bareRunInput) })
                            (toIdent (rcSymbolNamespace (riRunConfig bareRunInput)))
            in case res of
                 Left ee    -> assertFailure ("run eval error: " ++ show ee)
                 Right outs -> pure (map firstPort outs)
  where
    firstPort ocs = listToMaybe [ toInteger pt | oc <- ocs, ocPresent oc, Just pt <- [ocPort oc] ]

-- | A step-0 control program that installs a trTCM meter config @[cir,cbs,pir,pbs]@
-- on the instance named @m@, resolving its schema id (the FQN the control plane
-- addresses) from the prepared static context.
installMeter :: [Integer] -> StaticContext 'C -> CPProgram
installMeter cfg sc = case resolveStatefulSchemaId StatefulMeter "m" sc of
  Left err  -> error ("test: could not resolve meter 'm': " ++ err)
  Right sid -> [ cpStmt (CPSetMeter (drop (length "meter:") (unStatefulSchemaId sid))
                                    (map (litExpr TInteger) cfg)) ]

-- | A v1model program that forwards each packet to @ingress_global_timestamp + 1@
-- (the @+1@ keeps a t=0 packet off the drop-prone port 0): the egress port is a
-- direct readout of this packet's clock instant.
clockProg :: String
clockProg = v1 " bit<8> x; " ""
  " std.egress_spec = ((bit<9>)(std.ingress_global_timestamp[7:0])) + 9w1; " ""

-- | The PSA meter skeleton (mirrors 'psa') with a control-local indexed
-- @Meter@ in PACKETS mode (demand = 1/packet, basis-independent); the @igInner@
-- hook is the ingress @apply@ body.
psaMeterWith :: String -> String
psaMeterWith igInner = unlines
  [ "#include <core.p4>"
  , "#include <bmv2/psa.p4>"
  , "header data_t { bit<8> a; }"
  , "struct headers { data_t data; }"
  , "struct metadata { bit<8> kept; }"
  , "struct nm_t { bit<8> b; }"
  , "struct ci2e_t { bit<8> b; }"
  , "struct ce2e_t { bit<8> b; }"
  , "struct rsb_t { bit<8> b; }"
  , "struct rcl_t { bit<8> b; }"
  , "parser IP(packet_in buffer, out headers hdr, inout metadata meta,"
  , "          in psa_ingress_parser_input_metadata_t istd,"
  , "          in rsb_t resubmit_meta, in rcl_t recirculate_meta) {"
  , "  state start { buffer.extract(hdr.data); transition accept; } }"
  , "control IG(inout headers hdr, inout metadata meta,"
  , "           in psa_ingress_input_metadata_t istd,"
  , "           inout psa_ingress_output_metadata_t ostd) {"
  , "  Meter<bit<8>>(32w4, PSA_MeterType_t.PACKETS) m;"
  , "  apply {" ++ igInner ++ "} }"
  , "control ID(packet_out buffer, out ci2e_t clone_i2e_meta, out rsb_t resubmit_meta,"
  , "           out nm_t normal_meta, inout headers hdr, in metadata meta,"
  , "           in psa_ingress_output_metadata_t istd) {"
  , "  apply { buffer.emit(hdr.data); } }"
  , "parser EP(packet_in buffer, out headers hdr, inout metadata meta,"
  , "          in psa_egress_parser_input_metadata_t istd,"
  , "          in nm_t normal_meta, in ci2e_t clone_i2e_meta, in ce2e_t clone_e2e_meta) {"
  , "  state start { buffer.extract(hdr.data); transition accept; } }"
  , "control EG(inout headers hdr, inout metadata meta,"
  , "           in psa_egress_input_metadata_t istd,"
  , "           inout psa_egress_output_metadata_t ostd) { apply { } }"
  , "control ED(packet_out buffer, out ce2e_t clone_e2e_meta, out rcl_t recirculate_meta,"
  , "           inout headers hdr, in metadata meta,"
  , "           in psa_egress_output_metadata_t istd,"
  , "           in psa_egress_deparser_input_metadata_t edstd) {"
  , "  apply { buffer.emit(hdr.data); } }"
  , "PSA_Switch(IngressPipeline(IP(), IG(), ID()), PacketReplicationEngine(),"
  , "           EgressPipeline(EP(), EG(), ED()), BufferingQueueingEngine()) main;"
  ]

-- | Forward by the resolved meter colour: GREEN ⇒ port 1, YELLOW ⇒ 2, RED ⇒ 3.
forwardByColour :: String
forwardByColour = unlines
  [ "if (c == PSA_MeterColor_t.GREEN) { send_to_port(ostd, (PortId_t)1); }"
  , "else if (c == PSA_MeterColor_t.YELLOW) { send_to_port(ostd, (PortId_t)2); }"
  , "else { send_to_port(ostd, (PortId_t)3); }" ]

-- | Colour-blind execute(index): the result colour steers the port.
colourBlindIg :: String
colourBlindIg = "PSA_MeterColor_t c = m.execute(8w0);\n" ++ forwardByColour

-- | Colour-aware execute(index, pre-colour): the pre-colour is chosen by the
-- packet's first byte (0 ⇒ GREEN, 1 ⇒ YELLOW, else RED).
colourAwareIg :: String
colourAwareIg = unlines
  [ "PSA_MeterColor_t pre;"
  , "if (hdr.data.a == 0) { pre = PSA_MeterColor_t.GREEN; }"
  , "else if (hdr.data.a == 1) { pre = PSA_MeterColor_t.YELLOW; }"
  , "else { pre = PSA_MeterColor_t.RED; }"
  , "PSA_MeterColor_t c = m.execute(8w0, pre);" ] ++ forwardByColour

-- Clock (slice 1): an explicit per-packet 'piTime' projects into the v1model
-- ingress_global_timestamp (FromClock); t=5 and t=9 forward to ports 6 and 10.
tClockExplicit :: Assertion
tClockExplicit = do
  ports <- stepPorts clockProg (const []) [(0xff, Just 5), (0xff, Just 9)]
  ports @?= [Just 6, Just 10]

-- Clock (slice 1): with no explicit instant, the clock defaults to the step
-- index (0 then 1), so the two packets forward to ports 1 and 2.
tClockStepDefault :: Assertion
tClockStepDefault = do
  ports <- stepPorts clockProg (const []) [(0xff, Nothing), (0xff, Nothing)]
  ports @?= [Just 1, Just 2]

-- Meter (slice 2): an unconfigured meter returns GREEN regardless (the
-- controller installed no rates), so every packet forwards to port 1.
tMeterUnconfigured :: Assertion
tMeterUnconfigured = do
  ports <- stepPorts (psaMeterWith colourBlindIg) (const []) [(0xaa, Just 1), (0xaa, Just 2)]
  ports @?= [Just 1, Just 1]

-- Meter (slice 2): a configured trTCM meter (cir=1,cbs=2,pir=1,pbs=3; demand
-- 1/packet) drains over a same-instant burst — GREEN, GREEN, YELLOW, RED — and
-- once the clock advances far enough (t=11) the buckets refill back to GREEN.
tMeterConfigured :: Assertion
tMeterConfigured = do
  ports <- stepPorts (psaMeterWith colourBlindIg) (installMeter [1, 2, 1, 3])
             [ (0xaa, Just 1), (0xaa, Just 1), (0xaa, Just 1), (0xaa, Just 1), (0xaa, Just 11) ]
  ports @?= [Just 1, Just 1, Just 2, Just 3, Just 1]

-- Meter (slice 2): colour-aware execute downgrades only. With buckets that never
-- limit (cbs=pbs=255), the pre-colour passed in is the result: GREEN stays
-- GREEN, YELLOW stays YELLOW, RED stays RED ⇒ ports 1, 2, 3.
tMeterColourAware :: Assertion
tMeterColourAware = do
  ports <- stepPorts (psaMeterWith colourAwareIg) (installMeter [0, 255, 0, 255])
             [ (0x00, Just 1), (0x01, Just 2), (0x02, Just 3) ]
  ports @?= [Just 1, Just 2, Just 3]
