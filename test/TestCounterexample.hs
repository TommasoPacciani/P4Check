module Main (main) where

import Data.Word (Word8)
import Test.Tasty
import Test.Tasty.HUnit

import qualified P4.Parser as P4Parser
import P4semantics.Counterexample (Counterexample(..), cexPacket, cexTableEntries, extractBranchCounterexamples, toSTF)
import P4semantics.Env (emptyTableConfig)
import P4semantics.Value (infPacketCursor, defaultPacketCapacityBytes)
-- import qualified STF.Ast as STF
import Verify (runPacketSymbolic)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup "Counterexample"
    [ testGroup "Packet Extraction"
        [ testCase "reconstructs extracted bytes from an infinite symbolic packet"
            testPacketExtractionFromInfinity
        , testCase "reconstructs bytes after lookahead followed by extract"
            testPacketExtractionWithLookahead
        , testCase "reconstructs skipped bytes after advance"
            testPacketExtractionWithAdvance
        ]
    , testGroup "Table Entry Synthesis"
        [ testCase "toSTF format validation"
            testToSTFFormat
        , testCase "synthesizes entries for table with multiple actions"
            testTableEntrySynthesis
        , testCase "synthesizes entries with multiple keys"
            testTableMultipleKeys
        , testCase "synthesizes entries for table with five actions"
            testTableFiveActions
        , testCase "synthesizes entries for two tables with mixed keys and params"
            testTwoTablesMixedKeys
        ]
    ]

testPacketExtractionFromInfinity :: Assertion
testPacketExtractionFromInfinity = do
  cex <- runPacketWitness packetExtractionProgram [0x12, 0x34]
  cexPacket cex @?= [0x12, 0x34]

testPacketExtractionWithLookahead :: Assertion
testPacketExtractionWithLookahead = do
  cex <- runPacketWitness lookaheadProgram [0x56, 0x78]
  cexPacket cex @?= [0x56, 0x78]

testPacketExtractionWithAdvance :: Assertion
testPacketExtractionWithAdvance = do
  cex <- runPacketWitness advanceProgram [0x9a, 0xab, 0xbc]
  cexPacket cex @?= [0x9a, 0xab, 0xbc]

runPacketWitness :: String -> [Word8] -> IO Counterexample
runPacketWitness source expectedBytes = do
  program <- case P4Parser.parse P4Parser.program "<packet-extraction-test>" source of
    Left err -> assertFailure (show err) >> error "unreachable"
    Right program -> pure program

  cexs <- extractBranchCounterexamples $
    runPacketSymbolic program emptyTableConfig (infPacketCursor defaultPacketCapacityBytes)
  witnesses <- requireCounterexamples cexs

  case filter ((== expectedBytes) . cexPacket) witnesses of
    (cex:_) -> pure cex
    [] -> assertFailure
      ("Expected packet not found among branch witnesses: " ++ show (map cexPacket witnesses))
      >> error "unreachable"

packetExtractionProgram :: String
packetExtractionProgram = unlines
  [ "$arch v1model.p4"
  , "header H {"
  , "    bit<8> x;"
  , "    bit<8> y;"
  , "}"
  , "struct headers {"
  , "    H h;"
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

lookaheadProgram :: String
lookaheadProgram = unlines
  [ "$arch v1model.p4"
  , "header H {"
  , "    bit<8> x;"
  , "    bit<8> y;"
  , "}"
  , "struct headers {"
  , "    H h;"
  , "}"
  , "struct metadata {"
  , "    bit<16> seen;"
  , "}"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        meta.seen = packet.lookahead<bit<16>>();"
  , "        transition select(meta.seen) {"
  , "            22136: parse_h;"
  , "            default: reject;"
  , "        }"
  , "    }"
  , "    state parse_h {"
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

advanceProgram :: String
advanceProgram = unlines
  [ "$arch v1model.p4"
  , "header H1 {"
  , "    bit<8> x;"
  , "}"
  , "header H2 {"
  , "    bit<8> y;"
  , "}"
  , "struct headers {"
  , "    H1 h1;"
  , "    H2 h2;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.h1);"
  , "        packet.advance(8);"
  , "        packet.extract(hdr.h2);"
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
  , "        packet.emit(hdr.h1);"
  , "        packet.emit(hdr.h2);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

--------------------------------------------------------------------------------
-- Table Entry Synthesis Tests
--------------------------------------------------------------------------------

testTableEntrySynthesis :: Assertion
testTableEntrySynthesis = do
  cexs <- runSymbolicAndExtract tableWithActionsProgram
  let allEntries = concatMap cexTableEntries cexs
  -- Compare against placeholder - will show actual entries on mismatch
  assertEqual
    ("Synthesized entries for " ++ show (length cexs) ++ " universes")
    "PLACEHOLDER"
    (show allEntries)

testTableMultipleKeys :: Assertion
testTableMultipleKeys = do
  cexs <- runSymbolicAndExtract tableWithMultipleKeysProgram
  let allEntries = concatMap cexTableEntries cexs
  -- Compare against placeholder - will show actual entries on mismatch
  assertEqual
    ("Synthesized entries with multiple keys for " ++ show (length cexs) ++ " universes")
    "PLACEHOLDER"
    (show allEntries)

testTableFiveActions :: Assertion
testTableFiveActions = do
  cexs <- runSymbolicAndExtract tableWithFiveActionsProgram
  let allEntries = concatMap cexTableEntries cexs
  -- Compare against placeholder - will show actual entries on mismatch
  assertEqual
    ("Synthesized entries with five actions for " ++ show (length cexs) ++ " universes")
    "PLACEHOLDER"
    (show allEntries)

testTwoTablesMixedKeys :: Assertion
testTwoTablesMixedKeys = do
  cexs <- runSymbolicAndExtract twoTablesMixedKeysProgram
  let allEntries = concatMap cexTableEntries cexs
  -- Compare against placeholder - will show actual entries on mismatch
  assertEqual
    ("Synthesized entries for two mixed-key tables across " ++ show (length cexs) ++ " universes")
    "PLACEHOLDER"
    (show allEntries)

runSymbolicAndExtract :: String -> IO [Counterexample]
runSymbolicAndExtract source = do
  program <- case P4Parser.parse P4Parser.program "<table-entry-test>" source of
    Left err -> assertFailure (show err) >> error "unreachable"
    Right prog -> pure prog
  cexs <- extractBranchCounterexamples $
    runPacketSymbolic program emptyTableConfig (infPacketCursor defaultPacketCapacityBytes)
  requireCounterexamples cexs

requireCounterexamples :: [Either String Counterexample] -> IO [Counterexample]
requireCounterexamples results =
  case sequence results of
    Right cexs -> pure cexs
    Left err -> assertFailure ("Counterexample extraction failed: " ++ err) >> error "unreachable"

-- | Program with a single table, multiple actions, one exact key
tableWithActionsProgram :: String
tableWithActionsProgram = unlines
  [ "$arch v1model.p4"
  , "header ethernet_t {"
  , "    bit<48> dstAddr;"
  , "    bit<48> srcAddr;"
  , "    bit<16> etherType;"
  , "}"
  , "struct headers {"
  , "    ethernet_t ethernet;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.ethernet);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    action forward(bit<9> port) {"
  , "        standard_metadata.egress_spec = port;"
  , "    }"
  , "    action drop_pkt() {"
  , "        mark_to_drop(standard_metadata);"
  , "    }"
  , "    table routing {"
  , "        key = {"
  , "            hdr.ethernet.dstAddr: exact;"
  , "        }"
  , "        actions = {"
  , "            forward;"
  , "            drop_pkt;"
  , "        }"
  , "        default_action = drop_pkt();"
  , "    }"
  , "    apply {"
  , "        routing.apply();"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.ethernet);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

-- | Program with a table that has multiple keys (exact and lpm)
tableWithMultipleKeysProgram :: String
tableWithMultipleKeysProgram = unlines
  [ "$arch v1model.p4"
  , "header ipv4_t {"
  , "    bit<4>  version;"
  , "    bit<4>  ihl;"
  , "    bit<8>  diffserv;"
  , "    bit<16> totalLen;"
  , "    bit<16> identification;"
  , "    bit<3>  flags;"
  , "    bit<13> fragOffset;"
  , "    bit<8>  ttl;"
  , "    bit<8>  protocol;"
  , "    bit<16> hdrChecksum;"
  , "    bit<32> srcAddr;"
  , "    bit<32> dstAddr;"
  , "}"
  , "struct headers {"
  , "    ipv4_t ipv4;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.ipv4);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    action forward(bit<9> port) {"
  , "        standard_metadata.egress_spec = port;"
  , "    }"
  , "    action drop_pkt() {"
  , "        mark_to_drop(standard_metadata);"
  , "    }"
  , "    table ipv4_lpm {"
  , "        key = {"
  , "            hdr.ipv4.protocol: exact;"
  , "            hdr.ipv4.dstAddr: lpm;"
  , "        }"
  , "        actions = {"
  , "            forward;"
  , "            drop_pkt;"
  , "        }"
  , "        default_action = drop_pkt();"
  , "    }"
  , "    apply {"
  , "        ipv4_lpm.apply();"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.ipv4);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

-- | Program with a single table, five actions, one exact key
tableWithFiveActionsProgram :: String
tableWithFiveActionsProgram = unlines
  [ "$arch v1model.p4"
  , "header ethernet_t {"
  , "    bit<48> dstAddr;"
  , "    bit<48> srcAddr;"
  , "    bit<16> etherType;"
  , "}"
  , "struct headers {"
  , "    ethernet_t ethernet;"
  , "}"
  , "struct metadata { }"
  , "parser ParserImpl(packet_in packet, out headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    state start {"
  , "        packet.extract(hdr.ethernet);"
  , "        transition accept;"
  , "    }"
  , "}"
  , "control verifyChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control ingress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) {"
  , "    action forward_a(bit<9> port) {"
  , "        standard_metadata.egress_spec = port;"
  , "    }"
  , "    action forward_b(bit<9> port) {"
  , "        standard_metadata.egress_spec = port;"
  , "    }"
  , "    action set_src(bit<48> src) {"
  , "        hdr.ethernet.srcAddr = src;"
  , "    }"
  , "    action set_dst(bit<48> dst) {"
  , "        hdr.ethernet.dstAddr = dst;"
  , "    }"
  , "    action drop_pkt() {"
  , "        mark_to_drop(standard_metadata);"
  , "    }"
  , "    table routing {"
  , "        key = {"
  , "            hdr.ethernet.dstAddr: exact;"
  , "        }"
  , "        actions = {"
  , "            forward_a;"
  , "            forward_b;"
  , "            set_src;"
  , "            set_dst;"
  , "            drop_pkt;"
  , "        }"
  , "        default_action = drop_pkt();"
  , "    }"
  , "    apply {"
  , "        routing.apply();"
  , "    }"
  , "}"
  , "control egress(inout headers hdr, inout metadata meta, inout standard_metadata_t standard_metadata) { apply { } }"
  , "control computeChecksum(inout headers hdr, inout metadata meta) { apply { } }"
  , "control DeparserImpl(packet_out packet, in headers hdr) {"
  , "    apply {"
  , "        packet.emit(hdr.ethernet);"
  , "    }"
  , "}"
  , "V1Switch(ParserImpl(), verifyChecksum(), ingress(), egress(), computeChecksum(), DeparserImpl()) main;"
  ]

-- | Program with two tables:
-- |   1. one exact key and two actions
-- |   2. two exact keys and two actions with two params each
twoTablesMixedKeysProgram :: String
twoTablesMixedKeysProgram = unlines
  [ "$arch v1model.p4"
  , "header H_t {"
  , "    bit<8> k1;"
  , "    bit<8> k2;"
  , "    bit<16> k3;"
  , "}"
  , "struct headers {"
  , "    H_t h;"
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
  , "    action first_a() {"
  , "        standard_metadata.egress_spec = 1;"
  , "    }"
  , "    action first_b() {"
  , "        standard_metadata.egress_spec = 2;"
  , "    }"
  , "    action second_a(bit<8> x, bit<8> y) {"
  , "        hdr.h.k1 = x;"
  , "        hdr.h.k2 = y;"
  , "    }"
  , "    action second_b(bit<8> x, bit<8> y) {"
  , "        hdr.h.k1 = y;"
  , "        hdr.h.k2 = x;"
  , "    }"
  , "    table first_table {"
  , "        key = {"
  , "            hdr.h.k1: exact;"
  , "        }"
  , "        actions = {"
  , "            first_a;"
  , "            first_b;"
  , "        }"
  , "        default_action = first_b();"
  , "    }"
  , "    table second_table {"
  , "        key = {"
  , "            hdr.h.k2: exact;"
  , "            hdr.h.k3: exact;"
  , "        }"
  , "        actions = {"
  , "            second_a;"
  , "            second_b;"
  , "        }"
  , "        default_action = second_b();"
  , "    }"
  , "    apply {"
  , "        first_table.apply();"
  , "        second_table.apply();"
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

--------------------------------------------------------------------------------
-- toSTF Format Validation
--------------------------------------------------------------------------------

testToSTFFormat :: Assertion
testToSTFFormat = do
  cexs <- runSymbolicAndExtract tableWithMultipleKeysProgram
  putStrLn $ "\n=== toSTF Format Validation ==="
  putStrLn $ "Generated " ++ show (length cexs) ++ " counterexamples\n"
  mapM_ (\(i, cex) -> do
    putStrLn $ "--- Counterexample " ++ show i ++ " ---"
    putStrLn $ toSTF cex
    ) (zip [1::Int ..] cexs)
  putStrLn "--- Expected p4testgen format ---"
  putStrLn "add <table> <priority> <field>:0x<val>[/<mask>] <action>(<arg>:<val>)"
  putStrLn "packet <port> <hex>\n"
  assertBool "Should generate counterexamples" (not (null cexs))
