{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}

module Main (main) where

import qualified Data.Map.Strict as Map
import Data.Functor.Identity (runIdentity)
import Data.List (isInfixOf)
import Data.Maybe (mapMaybe)
import Data.Word (Word8)
import Grisette.Unified (EvalModeTag(..))
import Test.Tasty
import Test.Tasty.HUnit
import qualified Text.Megaparsec.Pos as Pos

import qualified P4.Ast as P4
import qualified P4.Parser as P4Parser
import P4semantics.Arch.Select (PacketChunkWidth)
import P4semantics.Counterexample (Counterexample, cexPacket, extractBranchCounterexamples)
import P4semantics.Env (Config, controlPlaneKeyNameMatches, emptyTableConfig)
import P4semantics.Monad (Step(..))
import P4semantics.Interpreter (runArchPipeline)
import STF.Runner (stfBytesToPacketInput, valuesToBytes)
import Verify (runPacketSymbolic)
import P4semantics.Value (infPacketCursor, defaultPacketCapacityBytes)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup "PacketSemantics"
    [ testGroup "Concrete"
        [ testCase "extracts and deparses a header with a nested struct field"
            testConcreteNestedStructHeaderRoundTrip
        , testCase "extracts multiple nested struct headers in sequence"
            testConcreteSequentialNestedStructHeadersRoundTrip
        , testCase "deparser emits assigned nested struct fields"
            testConcreteNestedStructDeparseOnly
        , testCase "push_front shifts valid stack headers right"
            testConcreteHeaderStackPushFront
        , testCase "pop_front shifts valid stack headers left"
            testConcreteHeaderStackPopFront
        , testCase "push_front saturates when count exceeds stack size"
            testConcreteHeaderStackPushFrontSaturates
        , testCase "pop_front saturates when count exceeds stack size"
            testConcreteHeaderStackPopFrontSaturates
        , testCase "instantiates register size from const identifier"
            testConcreteRegisterInstantiationConstIdentifier
        , testCase "instantiates register size from const arithmetic"
            testConcreteRegisterInstantiationConstArithmetic
        , testCase "OOB register write is a no-op"
            testConcreteOobRegisterWriteNoop
        , testCase "OOB register read fails"
            testConcreteOobRegisterReadFails
        , testCase "OOB indirect counter update fails"
            testConcreteOobCounterUpdateFails
        , testCase "OOB meter execute fails"
            testConcreteOobMeterExecuteFails
        , testCase "matches source const table entries using normalized integer values"
            testConcreteConstTableEntriesUseNormalizedIntegers
        , testCase "matches control-plane key aliases on path components only"
            testControlPlaneKeyAliasesRespectPathComponents
        , testGroup "Step trace control aborts"
            [ testCase "records break statements"
                (assertTraceContainsSourceLine breakContinueTraceProgram "break;")
            , testCase "records continue statements"
                (assertTraceContainsSourceLine breakContinueTraceProgram "continue;")
            , testCase "records return statements"
                (assertTraceContainsSourceLine returnTraceProgram "return;")
            , testCase "records exit statements"
                (assertTraceContainsSourceLine exitTraceProgram "exit;")
            ]
        , testGroup "Step trace phases"
            [ testCase "phase 1 records loop condition and block-local declaration"
                testTracePhase1CoreStatements
            , testCase "phase 2 records parser state and transition source locations"
                testTracePhase2Parser
            , testCase "phase 2 records selected parser select case"
                testTracePhase2ParserSelectCase
            , testCase "phase 2 records selected parser default case"
                testTracePhase2ParserSelectDefault
            , testCase "phase 3 records function calls inside expressions"
                testTracePhase3FunctionExpressionCall
            , testCase "phase 4 records table key evaluation"
                testTracePhase4TableKey
            , testCase "phase 5 records basic V1 architecture path"
                testTracePhase5V1Path
            ]
        ]
    , testGroup "Symbolic"
        [ testCase "finds a witness for nested struct extraction"
            testSymbolicNestedStructHeaderWitness
        ]
    ]

testConcreteNestedStructHeaderRoundTrip :: Assertion
testConcreteNestedStructHeaderRoundTrip = do
  let input = [0xaa, 0x12, 0x34, 0x56, 0x78]
  actual <- runConcretePacket nestedQueryRoundTripProgram input
  actual @?= input

testConcreteSequentialNestedStructHeadersRoundTrip :: Assertion
testConcreteSequentialNestedStructHeadersRoundTrip = do
  let input =
        [ 0x00
        , 0x12, 0x34, 0x56, 0x78
        , 0xbe, 0xef
        , 0x00, 0x01, 0x00, 0x22
        , 0x33, 0x44, 0x55, 0x66
        , 0x77, 0x88
        ]
  actual <- runConcretePacket nestedQueryAndAnswerRoundTripProgram input
  actual @?= input

testConcreteNestedStructDeparseOnly :: Assertion
testConcreteNestedStructDeparseOnly = do
  let expected = [0x12, 0x34, 0x56, 0x78]
  actual <- runConcretePacket nestedQueryEmitOnlyProgram []
  actual @?= expected

testConcreteHeaderStackPushFront :: Assertion
testConcreteHeaderStackPushFront = do
  actual <- runConcretePacket headerStackPushFrontProgram [0x01, 0x02, 0xff]
  actual @?= [0x09, 0x01, 0x02, 0xff]

testConcreteHeaderStackPopFront :: Assertion
testConcreteHeaderStackPopFront = do
  actual <- runConcretePacket headerStackPopFrontProgram [0x01, 0x02, 0xff]
  actual @?= [0x02, 0xff]

testConcreteHeaderStackPushFrontSaturates :: Assertion
testConcreteHeaderStackPushFrontSaturates = do
  actual <- runConcretePacket headerStackPushFrontSaturatesProgram [0x01, 0x02, 0xff]
  actual @?= [0x09, 0xff]

testConcreteHeaderStackPopFrontSaturates :: Assertion
testConcreteHeaderStackPopFrontSaturates = do
  actual <- runConcretePacket headerStackPopFrontSaturatesProgram [0x01, 0x02, 0xff]
  actual @?= [0xff]

testConcreteRegisterInstantiationConstIdentifier :: Assertion
testConcreteRegisterInstantiationConstIdentifier = do
  actual <- runConcretePacket registerConstInstantiationProgram [0x42]
  actual @?= [0x42]

testConcreteRegisterInstantiationConstArithmetic :: Assertion
testConcreteRegisterInstantiationConstArithmetic = do
  actual <- runConcretePacket registerConstArithmeticInstantiationProgram [0x24]
  actual @?= [0x24]

testConcreteOobRegisterWriteNoop :: Assertion
testConcreteOobRegisterWriteNoop = do
  actual <- runConcretePacket registerOobWriteNoopProgram [0xff]
  actual @?= [0x00]

testConcreteOobRegisterReadFails :: Assertion
testConcreteOobRegisterReadFails =
  assertConcretePacketFails registerOobReadProgram [0xff] "registerRead: index out of bounds"

testConcreteOobCounterUpdateFails :: Assertion
testConcreteOobCounterUpdateFails =
  assertConcretePacketFails counterOobCountProgram [0xff] "index out of bounds"

testConcreteOobMeterExecuteFails :: Assertion
testConcreteOobMeterExecuteFails =
  assertConcretePacketFails meterOobExecuteProgram [0xff] "index out of bounds"

testConcreteConstTableEntriesUseNormalizedIntegers :: Assertion
testConcreteConstTableEntriesUseNormalizedIntegers = do
  decimalLookingHex <- runConcretePacket hexConstTableProgram [0x10, 0x00]
  decimalLookingHex @?= [0x10, 0xaa]
  alphaHex <- runConcretePacket hexConstTableProgram [0x2b, 0x00]
  alphaHex @?= [0x2b, 0x7c]

testControlPlaneKeyAliasesRespectPathComponents :: Assertion
testControlPlaneKeyAliasesRespectPathComponents = do
  controlPlaneKeyNameMatches "fabric_metadata.ip_eth_type" "ip_eth_type" @?= True
  controlPlaneKeyNameMatches "hdr.ethernet.dst_addr" "ethernet_dst_addr" @?= True
  controlPlaneKeyNameMatches "fabric_metadata.ip_eth_type" "eth_type" @?= False

testTracePhase1CoreStatements :: Assertion
testTracePhase1CoreStatements = do
  observed <- runConcreteTraceLines phase1TraceProgram []
  assertSourceLineCountAtLeast observed "for (bit<8> i = 0; i < 3; i = i + 1) {" 4
  assertSourceLinePresent observed "bit<8> local = 7;"
  assertSourceLinePresent observed "hdr.h.value = local;"

testTracePhase2Parser :: Assertion
testTracePhase2Parser = do
  observed <- runConcreteTraceLines phase2ParserTraceProgram [0x12, 0x34]
  mapM_ (assertSourceLinePresent observed)
    [ "state start {"
    , "transition parse_h;"
    , "state parse_h {"
    , "packet.extract(hdr.h);"
    , "transition accept;"
    ]

testTracePhase2ParserSelectCase :: Assertion
testTracePhase2ParserSelectCase = do
  observed <- runConcreteTraceLines phase2ParserSelectTraceProgram [0x11]
  mapM_ (assertSourceLinePresent observed)
    [ "transition select(hdr.h.kind) {"
    , "0x11: parse_hit;"
    , "state parse_hit {"
    , "transition accept;"
    ]
  assertSourceLineAbsent observed "default: parse_default;"
  assertSourceLineAbsent observed "state parse_default {"

testTracePhase2ParserSelectDefault :: Assertion
testTracePhase2ParserSelectDefault = do
  observed <- runConcreteTraceLines phase2ParserSelectTraceProgram [0x22]
  mapM_ (assertSourceLinePresent observed)
    [ "transition select(hdr.h.kind) {"
    , "default: parse_default;"
    , "state parse_default {"
    , "transition accept;"
    ]
  assertSourceLineAbsent observed "0x11: parse_hit;"
  assertSourceLineAbsent observed "state parse_hit {"

testTracePhase3FunctionExpressionCall :: Assertion
testTracePhase3FunctionExpressionCall = do
  observed <- runConcreteTraceLines phase3FunctionCallTraceProgram [0x10, 0x00]
  assertSourceLineCountAtLeast observed "hdr.h.value = add_one(hdr.h.value) + 1;" 2
  assertSourceLinePresent observed "return x + 1;"

testTracePhase4TableKey :: Assertion
testTracePhase4TableKey = do
  observed <- runConcreteTraceLines hexConstTableProgram [0x10, 0x00]
  assertSourceLinePresent observed "hdr.h.key: exact;"
  assertSourceLinePresent observed "t.apply();"
  assertSourceLinePresent observed "set_value;"

testTracePhase5V1Path :: Assertion
testTracePhase5V1Path = do
  observed <- runConcreteTraceLines phase5V1TraceProgram [0xab]
  mapM_ (assertSourceLinePresent observed)
    [ "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
    , "state start {"
    , "packet.extract(hdr.h);"
    , "standard_metadata.egress_spec = 1;"
    , "packet.emit(hdr.h);"
    ]

testSymbolicNestedStructHeaderWitness :: Assertion
testSymbolicNestedStructHeaderWitness = do
  let expected = [0xaa, 0x12, 0x34, 0x56, 0x78]
  witnesses <- runSymbolicWitnesses nestedQueryConstrainedWitnessProgram
  case filter ((== expected) . cexPacket) witnesses of
    [] ->
      assertFailure $
        "Expected symbolic witness not found. Observed packets: " ++ show (map cexPacket witnesses)
    _ -> pure ()

runConcretePacket :: String -> [Word8] -> IO [Word8]
runConcretePacket source input = do
  program@(P4.Program _ decls) <- parseInlineProgram source
  let overrides = Map.fromList
        [ ("ingress_port", 0)
        , ("ingress_global_timestamp", 0)
        , ("packet_length", fromIntegral (length input))
        ]
      result =
        let pkt = stfBytesToPacketInput input
        in
        runIdentity $
          runArchPipeline @'C
            program
            decls
            overrides
            []
            []
            emptyTableConfig
            pkt
  case result of
    Left err ->
      assertFailure ("Concrete execution failed: " ++ show err) >> pure []
    Right (_, _, outputs, _) ->
      case outputs of
        [(packetVals, _)] -> pure (valuesToBytes packetVals)
        [] -> assertFailure "Concrete execution dropped the packet" >> pure []
        _ -> assertFailure ("Expected one output packet, got " ++ show (length outputs)) >> pure []

assertConcretePacketFails :: String -> [Word8] -> String -> Assertion
assertConcretePacketFails source input expectedMessage = do
  program@(P4.Program _ decls) <- parseInlineProgram source
  let overrides = Map.fromList
        [ ("ingress_port", 0)
        , ("ingress_global_timestamp", 0)
        , ("packet_length", fromIntegral (length input))
        ]
      result =
        let pkt = stfBytesToPacketInput input
        in
        runIdentity $
          runArchPipeline @'C
            program
            decls
            overrides
            []
            []
            emptyTableConfig
            pkt
  case result of
    Left err ->
      assertBool
        ("Expected error containing " ++ show expectedMessage ++ ", got " ++ show err)
        (expectedMessage `isInfixOf` show err)
    Right _ ->
      assertFailure "Expected concrete execution to fail"

runConcreteTrace :: String -> IO (Step 'C (Config 'C PacketChunkWidth))
runConcreteTrace source =
  runConcreteTraceWithInput source []

runConcreteTraceWithInput :: String -> [Word8] -> IO (Step 'C (Config 'C PacketChunkWidth))
runConcreteTraceWithInput source input = do
  program@(P4.Program _ decls) <- parseInlineProgram source
  let overrides = Map.fromList
        [ ("ingress_port", 0)
        , ("ingress_global_timestamp", 0)
        , ("packet_length", fromIntegral (length input))
        ]
      result =
        let pkt = stfBytesToPacketInput input
        in
        runIdentity $
          runArchPipeline @'C
            program
            decls
            overrides
            []
            []
            emptyTableConfig
            pkt
  case result of
    Left err ->
      assertFailure ("Concrete execution failed: " ++ show err) >> error "unreachable"
    Right (traceRoot, _, _, _) ->
      pure traceRoot

assertTraceContainsSourceLine :: String -> String -> Assertion
assertTraceContainsSourceLine source expectedLine = do
  traceRoot <- runConcreteTrace source
  let observed = traceSourceLines source traceRoot
  assertSourceLinePresent observed expectedLine

runConcreteTraceLines :: String -> [Word8] -> IO [String]
runConcreteTraceLines source input = do
  traceRoot <- runConcreteTraceWithInput source input
  pure (traceSourceLines source traceRoot)

assertSourceLinePresent :: [String] -> String -> Assertion
assertSourceLinePresent observed expectedLine =
  assertBool
    ( "Expected trace to contain source line "
        ++ show expectedLine
        ++ ", but observed:\n"
        ++ unlines observed
    )
    (expectedLine `elem` observed)

assertSourceLineAbsent :: [String] -> String -> Assertion
assertSourceLineAbsent observed unexpectedLine =
  assertBool
    ( "Expected trace not to contain source line "
        ++ show unexpectedLine
        ++ ", but observed:\n"
        ++ unlines observed
    )
    (unexpectedLine `notElem` observed)

assertSourceLineCountAtLeast :: [String] -> String -> Int -> Assertion
assertSourceLineCountAtLeast observed expectedLine expectedCount =
  let actual = length (filter (== expectedLine) observed)
  in assertBool
      ( "Expected trace to contain source line "
          ++ show expectedLine
          ++ " at least "
          ++ show expectedCount
          ++ " times, got "
          ++ show actual
          ++ ". Observed:\n"
          ++ unlines observed
      )
      (actual >= expectedCount)

traceSourceLines :: String -> Step mode cfg -> [String]
traceSourceLines source traceRoot =
  mapMaybe (stepSourceLine sourceLines) (flattenSteps traceRoot)
  where
    sourceLines = lines source

flattenSteps :: Step mode cfg -> [Step mode cfg]
flattenSteps step@(Step _ children _ _ _) =
  step : concatMap flattenSteps children

stepSourceLine :: [String] -> Step mode cfg -> Maybe String
stepSourceLine sourceLines (Step loc _ _ _ _) =
  let lineNo = Pos.unPos (Pos.sourceLine loc)
  in if lineNo >= 1 && lineNo <= length sourceLines
       then Just (trim (sourceLines !! (lineNo - 1)))
       else Nothing

trim :: String -> String
trim = reverse . dropWhile (== ' ') . reverse . dropWhile (== ' ')

runSymbolicWitnesses :: String -> IO [Counterexample]
runSymbolicWitnesses source = do
  program <- parseInlineProgram source
  witnesses <- extractBranchCounterexamples $
    runPacketSymbolic program emptyTableConfig (infPacketCursor defaultPacketCapacityBytes)
  case sequence witnesses of
    Right cexs -> pure cexs
    Left err -> assertFailure ("Counterexample extraction failed: " ++ err) >> error "unreachable"

parseInlineProgram :: String -> IO P4.Program
parseInlineProgram source =
  case P4Parser.parse P4Parser.program "<packet-semantics-test>" source of
    Left err -> assertFailure (show err) >> error "unreachable"
    Right program -> pure program

nestedQueryRoundTripProgram :: String
nestedQueryRoundTripProgram = unlines
  [ "$arch v1model.p4"
  , "struct dns_qtype_class {"
  , "    bit<16> type;"
  , "    bit<16> class;"
  , "}"
  , "header prefix_h {"
  , "    bit<8> tag;"
  , "}"
  , "header dns_query_tc {"
  , "    dns_qtype_class tc_query;"
  , "}"
  , "struct headers {"
  , "    prefix_h prefix;"
  , "    dns_query_tc query_tc;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.prefix);"
  , "        packet.extract(hdr.query_tc);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.prefix);"
  , "        packet.emit(hdr.query_tc);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

hexConstTableProgram :: String
hexConstTableProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> key;"
  , "    bit<8> value;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    action set_value(bit<8> v) {"
  , "        hdr.h.value = v;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "    action miss() {"
  , "        hdr.h.value = 0;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "    table t {"
  , "        key = {"
  , "            hdr.h.key: exact;"
  , "        }"
  , "        actions = {"
  , "            set_value;"
  , "            miss;"
  , "        }"
  , "        const entries = {"
  , "            0x10: set_value(0xaa);"
  , "            0x2b: set_value(0x7c);"
  , "        }"
  , "        const default_action = miss();"
  , "    }"
  , "    apply {"
  , "        t.apply();"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.h);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

breakContinueTraceProgram :: String
breakContinueTraceProgram = unlines
  [ "$arch v1model.p4"
  , "struct headers { }"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "        for (bit<8> i = 0; i < 4; i = i + 1) {"
  , "            if (i == 1) {"
  , "                continue;"
  , "            }"
  , "            if (i == 3) {"
  , "                break;"
  , "            }"
  , "        }"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

returnTraceProgram :: String
returnTraceProgram = unlines
  [ "$arch v1model.p4"
  , "struct headers { }"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    action early_return() {"
  , "        return;"
  , "    }"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "        early_return();"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

exitTraceProgram :: String
exitTraceProgram = unlines
  [ "$arch v1model.p4"
  , "struct headers { }"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "        exit;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

phase1TraceProgram :: String
phase1TraceProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> value;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "        for (bit<8> i = 0; i < 3; i = i + 1) {"
  , "            {"
  , "                bit<8> local = 7;"
  , "                hdr.h.value = local;"
  , "            }"
  , "        }"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.h);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

phase2ParserTraceProgram :: String
phase2ParserTraceProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<16> value;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        transition parse_h;"
  , "    }"
  , "    state parse_h {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { standard_metadata.egress_spec = 1; } }"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

phase2ParserSelectTraceProgram :: String
phase2ParserSelectTraceProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> kind;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition select(hdr.h.kind) {"
  , "            0x11: parse_hit;"
  , "            default: parse_default;"
  , "        }"
  , "    }"
  , "    state parse_hit {"
  , "        transition accept;"
  , "    }"
  , "    state parse_default {"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { standard_metadata.egress_spec = 1; } }"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

phase3FunctionCallTraceProgram :: String
phase3FunctionCallTraceProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> key;"
  , "    bit<8> value;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "bit<8> add_one(bit<8> x) {"
  , "    return x + 1;"
  , "}"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        hdr.h.value = add_one(hdr.h.value) + 1;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

phase5V1TraceProgram :: String
phase5V1TraceProgram = unlines
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> value;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.h);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

nestedQueryAndAnswerRoundTripProgram :: String
nestedQueryAndAnswerRoundTripProgram = unlines
  [ "$arch v1model.p4"
  , "struct dns_qtype_class {"
  , "    bit<16> type;"
  , "    bit<16> class;"
  , "}"
  , "header dns_q_label {"
  , "    bit<8> label;"
  , "}"
  , "header dns_query_tc {"
  , "    dns_qtype_class tc_query;"
  , "}"
  , "header dns_a {"
  , "    bit<16> qname_pointer;"
  , "    dns_qtype_class tc_ans;"
  , "    bit<32> ttl;"
  , "    bit<16> rd_length;"
  , "}"
  , "struct headers {"
  , "    dns_q_label label;"
  , "    dns_query_tc query_tc;"
  , "    dns_a dns_answer;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.label);"
  , "        packet.extract(hdr.query_tc);"
  , "        packet.extract(hdr.dns_answer);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.label);"
  , "        packet.emit(hdr.query_tc);"
  , "        packet.emit(hdr.dns_answer);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

nestedQueryEmitOnlyProgram :: String
nestedQueryEmitOnlyProgram = unlines
  [ "$arch v1model.p4"
  , "struct dns_qtype_class {"
  , "    bit<16> type;"
  , "    bit<16> class;"
  , "}"
  , "header dns_query_tc {"
  , "    dns_qtype_class tc_query;"
  , "}"
  , "struct headers {"
  , "    dns_query_tc query_tc;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        hdr.query_tc.setValid();"
  , "        hdr.query_tc.tc_query.type = 16w4660;"
  , "        hdr.query_tc.tc_query.class = 16w22136;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.query_tc);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

nestedQueryConstrainedWitnessProgram :: String
nestedQueryConstrainedWitnessProgram = unlines
  [ "$arch v1model.p4"
  , "struct dns_qtype_class {"
  , "    bit<16> type;"
  , "    bit<16> class;"
  , "}"
  , "header prefix_h {"
  , "    bit<8> tag;"
  , "}"
  , "header dns_query_tc {"
  , "    dns_qtype_class tc_query;"
  , "}"
  , "struct headers {"
  , "    prefix_h prefix;"
  , "    dns_query_tc query_tc;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.prefix);"
  , "        transition select(hdr.prefix.tag) {"
  , "            170: parse_query_tc;"
  , "            default: reject;"
  , "        }"
  , "    }"
  , "    state parse_query_tc {"
  , "        packet.extract(hdr.query_tc);"
  , "        transition select(hdr.query_tc.tc_query.type) {"
  , "            4660: check_class;"
  , "            default: reject;"
  , "        }"
  , "    }"
  , "    state check_class {"
  , "        transition select(hdr.query_tc.tc_query.class) {"
  , "            22136: accept;"
  , "            default: reject;"
  , "        }"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.prefix);"
  , "        packet.emit(hdr.query_tc);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

headerStackMutationProgram :: [String] -> String
headerStackMutationProgram ingressLines = unlines $
  [ "$arch v1model.p4"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "header tail_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t[3] hs;"
  , "    tail_t tail;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.hs.next);"
  , "        packet.extract(hdr.hs.next);"
  , "        packet.extract(hdr.tail);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  ] ++ map ("        " ++) ingressLines ++
  [ "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.hs[0]);"
  , "        packet.emit(hdr.hs[1]);"
  , "        packet.emit(hdr.hs[2]);"
  , "        packet.emit(hdr.tail);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

headerStackPushFrontProgram :: String
headerStackPushFrontProgram = headerStackMutationProgram
  [ "hdr.hs.push_front(1);"
  , "hdr.hs[0].setValid();"
  , "hdr.hs[0].x = 8w9;"
  ]

headerStackPopFrontProgram :: String
headerStackPopFrontProgram = headerStackMutationProgram
  [ "hdr.hs.pop_front(1);"
  ]

headerStackPushFrontSaturatesProgram :: String
headerStackPushFrontSaturatesProgram = headerStackMutationProgram
  [ "hdr.hs.push_front(5);"
  , "hdr.hs[0].setValid();"
  , "hdr.hs[0].x = 8w9;"
  ]

headerStackPopFrontSaturatesProgram :: String
headerStackPopFrontSaturatesProgram = headerStackMutationProgram
  [ "hdr.hs.pop_front(5);"
  ]

registerConstPipelineProgram :: String -> String
registerConstPipelineProgram sizeExpr = unlines
  [ "$arch v1model.p4"
  , "const bit<32> HASH_TABLE_SIZE = 1024;"
  , "register<bit<32>>(" ++ sizeExpr ++ ") hashtable1;"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.h);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

registerConstInstantiationProgram :: String
registerConstInstantiationProgram = registerConstPipelineProgram "HASH_TABLE_SIZE"

registerConstArithmeticInstantiationProgram :: String
registerConstArithmeticInstantiationProgram = registerConstPipelineProgram "HASH_TABLE_SIZE + 1"

registerOobWriteNoopProgram :: String
registerOobWriteNoopProgram = unlines
  [ "$arch v1model.p4"
  , "register<bit<8>>(1) cells;"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        bit<8> v;"
  , "        cells.write(1, 8w170);"
  , "        cells.read(v, 0);"
  , "        hdr.h.x = v;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

registerOobReadProgram :: String
registerOobReadProgram = unlines
  [ "$arch v1model.p4"
  , "register<bit<8>>(1) cells;"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        bit<8> v;"
  , "        cells.read(v, 1);"
  , "        hdr.h.x = v;"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

counterOobCountProgram :: String
counterOobCountProgram = unlines
  [ "$arch v1model.p4"
  , "counter(1, CounterType.packets) packets;"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        packets.count(1);"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

meterOobExecuteProgram :: String
meterOobExecuteProgram = unlines
  [ "$arch v1model.p4"
  , "meter(1, MeterType.packets) packet_meter;"
  , "header h_t {"
  , "    bit<8> x;"
  , "}"
  , "struct headers {"
  , "    h_t h;"
  , "}"
  , "struct metadata {"
  , "    bit<2> color;"
  , "}"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    apply {"
  , "        packet_meter.execute_meter(1, meta.color);"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) { apply { packet.emit(hdr.h); } }"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]
