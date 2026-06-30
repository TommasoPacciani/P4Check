module Main (main) where

import qualified Data.Map.Strict as Map
import Test.Tasty
import Test.Tasty.HUnit

import qualified P4.Ast as P4
import qualified P4.Parser as P4Parser
import qualified STF.Ast as STF
import qualified STF.Parser as STFParser
import qualified TestParserArith1 as Arith1
import qualified TestParserP4cSignatureFailures as P4cSignatureFailures

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup "Parser"
    [ testGroup "Table Range Entries"
        [ testCase "parses const entries with scalar range keyset"
            testParsesScalarRangeEntry
        , testCase "parses const entries with tuple range keyset"
            testParsesTupleRangeEntry
        ]
    , testGroup "STF Parser"
        [ testCase "extracts ingress_global_timestamp from p4testgen trace comments"
            testParsesIngressGlobalTimestampTrace
        , testCase "parses bare expect port without payload"
            testParsesBareExpect
        , testCase "parses register commands and comment expectations"
            testParsesRegisterCommands
        , testCase "parses meter control commands"
            testParsesMeterCommands
        , testCase "parses PSA clone fixture with multicast commands"
            testParsesPsaI2eCloningFixture
        , testCase "parses ternary fixture with wait and dollar identifiers"
            testParsesTernaryFixture
        , testCase "parses p4c positional key.fieldN table keys"
            testParsesPositionalStfKey
        , testCase "parses decimal slash suffixes as LPM prefix lengths"
            testParsesLpmPrefixLength
        ]
    , testGroup "Real P4 Files (with preprocessing)"
        [ testCase "parses mincount.p4" testParsesMincount
        , testCase "parses scrambler.p4" testParsesScrambler
        ]
    , testGroup "Expression constructs"
        [ testCase "parses ~ (bitwise NOT) unary operator" testParsesBitwiseNot
        , testCase "parses string literal in expression" testParsesStringLiteral
        , testCase "parses bit-slice assignment lvalue [hi:lo]=" testParsesSliceLvalue
        ]
    , testGroup "Control block constructs"
        [ testCase "parses multiple control blocks in one program" testParsesMultipleControls
        , testCase "parses control with ~ operator in action body" testParsesControlWithBitwiseNot
        , testCase "parses control with log_msg string argument" testParsesControlWithLogMsg
        ]
    , testGroup "Parser regressions"
        [ testCase "rejects reserved keywords as identifiers" testRejectsReservedKeywordsAsIdentifiers
        , testCase "parses multiple struct declarations when a field type starts with in" testParsesMultipleStructDeclarationsWithInPrefixType
        , testCase "does not infer a direction from an in-prefixed type name" testDoesNotInferDirectionFromInPrefixedTypeName
        ]
    , Arith1.tests
    , P4cSignatureFailures.tests
    ]

testParsesScalarRangeEntry :: Assertion
testParsesScalarRangeEntry =
  assertProgramParses scalarRangeEntryProgram

testParsesTupleRangeEntry :: Assertion
testParsesTupleRangeEntry =
  assertProgramParses tupleRangeEntryProgram

assertProgramParses :: String -> Assertion
assertProgramParses source =
  case P4Parser.parse P4Parser.program "<parser-test>" source of
    Left err ->
      assertFailure ("Expected parser success, but got:\n" ++ show err)
    Right _ ->
      pure ()

parseProgramOrFail :: String -> IO P4.Program
parseProgramOrFail source =
  case P4Parser.parse P4Parser.program "<parser-test>" source of
    Left err ->
      assertFailure ("Expected parser success, but got:\n" ++ show err)
    Right program ->
      pure program

assertIdentifierIsRejected :: String -> Assertion
assertIdentifierIsRejected ident =
  case P4Parser.parse P4Parser.iDENTIFIER "<parser-test>" ident of
    Left _ ->
      pure ()
    Right parsed ->
      assertFailure ("Expected keyword rejection, but parsed identifier:\n" ++ show parsed)

testParsesIngressGlobalTimestampTrace :: Assertion
testParsesIngressGlobalTimestampTrace =
  case STFParser.parseSTF stfWithIngressGlobalTimestampTrace of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      STF.stfInputOverrides stf
        @?= Map.fromList [("ingress_global_timestamp", 42)]

testParsesBareExpect :: Assertion
testParsesBareExpect =
  case STFParser.parseSTF stfWithBareExpect of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      STF.stfPackets stf @?=
        [ STF.PacketIn 0 [Right 0x00]
        , STF.PacketExpect 2 Nothing False
        , STF.PacketExpect 0 (Just [Right 0x00]) True
        ]

testParsesRegisterCommands :: Assertion
testParsesRegisterCommands =
  case STFParser.parseSTF stfWithRegisterCommands of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      STF.stfRegisterCmds stf @?=
        [ STF.RegisterRead "cIngress.regfile" 1 (Just 3)
        , STF.RegisterRead "cIngress.regfile" 5 (Just 0)
        , STF.RegisterWrite "cIngress.regfile" 5 100
        , STF.RegisterRead "cIngress.regfile" 5 (Just 100)
        , STF.RegisterReset "cIngress.regfile"
        ]

testParsesMeterCommands :: Assertion
testParsesMeterCommands =
  case STFParser.parseSTF stfWithMeterCommands of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      STF.stfMeterCmds stf @?=
        [ STF.MeterSetRates "cIngress.meter0" 2 (STF.MeterRate "0.000005" 4) (STF.MeterRate "0.00002" 5)
        , STF.MeterGetRates "cIngress.meter0" 2
        , STF.MeterArraySetRates "cIngress.meter0" (STF.MeterRate "0.000006" 7) (STF.MeterRate "0.00008" 9)
        , STF.MeterGetRates "cIngress.meter0" 1
        ]

testParsesPsaI2eCloningFixture :: Assertion
testParsesPsaI2eCloningFixture = do
  stfText <- readFile "test/stf/parser_failures/psa-i2e-cloning-basic-bmv2.stf"
  case STFParser.parseSTF stfText of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf -> do
      STF.stfMirrorMcCmds stf @?= [STF.MirrorMcEntry 8 3]
      STF.stfMirrorGets stf @?= [STF.MirrorGet 8]
      length (STF.stfMulticastCmds stf) @?= 7
      length (STF.stfPackets stf) @?= 9

testParsesTernaryFixture :: Assertion
testParsesTernaryFixture = do
  stfText <- readFile "test/stf/parser_failures/ternary2-bmv2.stf"
  case STFParser.parseSTF stfText of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf -> do
      assertBool "expected wait statement" (STF.StmtWait `elem` STF.stfStatements stf)
      case STF.stfTableEntries stf of
        firstEntry : _ -> STF.teTableName firstEntry @?= "test1"
        [] -> assertFailure "Expected ternary fixture to contain table entries"
      case drop 2 (STF.stfTableEntries stf) of
        thirdEntry : _ ->
          case STF.teKeys thirdEntry of
            firstKey : _ -> STF.mkFieldName firstKey @?= "extra$0.h"
            [] -> assertFailure "Expected third ternary table entry to contain a key"
        [] -> assertFailure "Expected at least three table entries in ternary fixture"

testParsesPositionalStfKey :: Assertion
testParsesPositionalStfKey =
  case STFParser.parseSTF "add pipe_Check_src_ip 0 key.field0:0x0a019846 pipe_Reject()\n" of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      case STF.stfTableEntries stf of
        entry : _ ->
          case STF.teKeys entry of
            key : _ -> do
              STF.mkKeyRef key @?= STF.MatchKeyPosition 0
              STF.mkFieldName key @?= "key.field0"
            [] -> assertFailure "Expected positional-key STF entry to contain a key"
        [] -> assertFailure "Expected positional-key STF to contain a table entry"

testParsesLpmPrefixLength :: Assertion
testParsesLpmPrefixLength =
  case STFParser.parseSTF "add pipe_Check_src_ip 0 key.field0:0x010a/16 pipe_Reject()\n" of
    Left err ->
      assertFailure ("Expected STF parser success, but got:\n" ++ show err)
    Right stf ->
      case STF.stfTableEntries stf of
        entry : _ ->
          case STF.teKeys entry of
            key : _ ->
              STF.mkValue key @?= STF.MatchPrefix 0x010a 16 (Just 2)
            [] -> assertFailure "Expected LPM-prefix STF entry to contain a key"
        [] -> assertFailure "Expected LPM-prefix STF to contain a table entry"

scalarRangeEntryProgram :: String
scalarRangeEntryProgram = unlines
  [ "$arch v1model.p4"
  , "header headers_t {"
  , "    bit<16> len;"
  , "}"
  , "struct headers {"
  , "    headers_t h;"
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
  , "    action hit() {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "    table t {"
  , "        key = {"
  , "            hdr.h.len: range;"
  , "        }"
  , "        actions = {"
  , "            hit;"
  , "        }"
  , "        const default_action = hit();"
  , "        const entries = {"
  , "            81..1600: hit();"
  , "        }"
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

tupleRangeEntryProgram :: String
tupleRangeEntryProgram = unlines
  [ "$arch v1model.p4"
  , "header headers_t {"
  , "    bit<1> valid_flag;"
  , "    bit<16> len;"
  , "}"
  , "struct headers {"
  , "    headers_t h;"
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
  , "    action hit() {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "    table t {"
  , "        key = {"
  , "            hdr.h.valid_flag: exact;"
  , "            hdr.h.len: range;"
  , "        }"
  , "        actions = {"
  , "            hit;"
  , "        }"
  , "        const default_action = hit();"
  , "        const entries = {"
  , "            (true, 81..1600): hit();"
  , "        }"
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

stfWithIngressGlobalTimestampTrace :: String
stfWithIngressGlobalTimestampTrace = unlines
  [ "# [AssignmentStatement]: bit<48> current_time = standard_metadata.ingress_global_timestamp;| Computed: current_time_0/current_time = 42;"
  , "packet 0 00"
  , "expect 0 00$"
  ]

stfWithBareExpect :: String
stfWithBareExpect = unlines
  [ "packet 0 00"
  , "expect 2"
  , "expect 0 00$"
  ]

stfWithRegisterCommands :: String
stfWithRegisterCommands = unlines
  [ "register_read cIngress.regfile 1"
  , "# expect 3"
  , "register_read cIngress.regfile 5"
  , "# expect 0"
  , "register_write cIngress.regfile 5 100"
  , "register_read cIngress.regfile 5"
  , "# expect 100"
  , "register_reset cIngress.regfile"
  ]

stfWithMeterCommands :: String
stfWithMeterCommands = unlines
  [ "meter_set_rates cIngress.meter0 2 0.000005:4 0.00002:5"
  , "meter_get_rates cIngress.meter0 2"
  , "meter_array_set_rates cIngress.meter0 0.000006:7 0.00008:9"
  , "meter_get_rates cIngress.meter0 1"
  ]

-- Real P4 file tests (require preprocessing)

testParsesMincount :: Assertion
testParsesMincount = do
  result <- P4Parser.parseP4File [] [] "test/p4/parser_failures/mincount.p4"
  case result of
    Left err -> assertFailure ("Expected parser success for mincount.p4, but got:\n" ++ err)
    Right _ -> pure ()

testParsesScrambler :: Assertion
testParsesScrambler = do
  result <- P4Parser.parseP4File [] [] "test/p4/parser_failures/scrambler.p4"
  case result of
    Left err -> assertFailure ("Expected parser success for scrambler.p4, but got:\n" ++ err)
    Right _ -> pure ()

-- ──────────────────────────────────────────────────────────────────────────────
-- Targeted regression tests (each isolates one missing parser feature)
-- ──────────────────────────────────────────────────────────────────────────────

-- | ~ is bitwise complement in P4 (e.g. scrambler.p4 uses ~hdr.ethernet.srcAddr)
testParsesBitwiseNot :: Assertion
testParsesBitwiseNot = assertProgramParses $ unlines
  [ "control C() {"
  , "  action a() { bit<8> x = 8w0; bit<8> y = ~x; }"
  , "  apply { }"
  , "}"
  ]

-- | String literals appear in log_msg calls (mincount.p4)
testParsesStringLiteral :: Assertion
testParsesStringLiteral = assertProgramParses $ unlines
  [ "control C() {"
  , "  apply { log_msg(\"hello {}\", {meta.x}); }"
  , "}"
  ]

-- | Bit-slice as lvalue: meta.field[31:0] = expr; (mincount.p4)
testParsesSliceLvalue :: Assertion
testParsesSliceLvalue = assertProgramParses $ unlines
  [ "control C(inout bit<128> meta)() {"
  , "  action a() { meta[31:0] = 32w0; }"
  , "  apply { }"
  , "}"
  ]

-- | Two control blocks after each other
testParsesMultipleControls :: Assertion
testParsesMultipleControls = assertProgramParses $ unlines
  [ "control A() { apply { } }"
  , "control B() { apply { } }"
  ]

-- | Control whose action uses ~ operator (simplified scrambler)
testParsesControlWithBitwiseNot :: Assertion
testParsesControlWithBitwiseNot = assertProgramParses $ unlines
  [ "control MyIngress(inout bit<48> addr)() {"
  , "  action scramble() { addr = ~addr; }"
  , "  apply { scramble(); }"
  , "}"
  ]

-- | Control with log_msg(string, tuple) in apply block (simplified mincount)
testParsesControlWithLogMsg :: Assertion
testParsesControlWithLogMsg = assertProgramParses $ unlines
  [ "control MyEgress() {"
  , "  apply { log_msg(\"cnt={}\", {meta.count}); }"
  , "}"
  ]

testRejectsReservedKeywordsAsIdentifiers :: Assertion
testRejectsReservedKeywordsAsIdentifiers =
  mapM_ assertIdentifierIsRejected ["struct", "control", "parser"]

testParsesMultipleStructDeclarationsWithInPrefixType :: Assertion
testParsesMultipleStructDeclarationsWithInPrefixType = assertProgramParses $ unlines
  [ "struct intrinsic_metadata {"
  , "  bit<1> f;"
  , "}"
  , "struct s1 {"
  , "  intrinsic_metadata f;"
  , "}"
  ]

testDoesNotInferDirectionFromInPrefixedTypeName :: Assertion
testDoesNotInferDirectionFromInPrefixedTypeName = do
  program <- parseProgramOrFail $ unlines
    [ "control C(intrinsic_metadata_t x) {"
    , "  apply { }"
    , "}"
    ]
  case program of
    P4.Program Nothing
      [P4.ControlDeclaration
        (P4.ControlTypeDeclaration [] "C" []
          [P4.Parameter [] Nothing (P4.TypeName "intrinsic_metadata_t") "x" Nothing])
        [] [] (P4.BlockStatement [] [])] ->
          pure ()
    _ ->
      assertFailure ("Parsed unexpected AST:\n" ++ show program)
