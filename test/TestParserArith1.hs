module TestParserArith1 (tests) where

import Test.Tasty
import Test.Tasty.HUnit
import Text.Megaparsec (SourcePos(..), eof)
import qualified Text.Megaparsec.Pos as Pos

import qualified P4.Ast as P4
import qualified P4.Parser as P4Parser

tests :: TestTree
tests =
  testGroup "arith1-bmv2 complete-program regression"
    [ testGroup "action body line"
        [ testCase "parses from top-level program entrypoint" $
            assertProgramParses "arith1-action-body-line-program" actionBodyLineMinimalProgram
        , testCase "parses blockStatement to the expected AST" $
            testParsesActionBodyLineBlockAst
        ]
    , testCase "parses complete expanded arith1-bmv2.p4" $
        assertProgramParses "arith1-bmv2-complete" arith1Bmv2CompleteProgram
    , testGroup "complete-program variants with emptied control blocks"
        [ testCase "parses with ingress emptied" $
            assertProgramParses "arith1-bmv2-empty-ingress" arith1Bmv2EmptyIngressProgram
        , testCase "parses with ingress and deparser emptied" $
            assertProgramParses "arith1-bmv2-empty-ingress-deparser" arith1Bmv2EmptyIngressDeparserProgram
        , testCase "parses with ingress, deparser, and egress emptied" $
            assertProgramParses "arith1-bmv2-empty-ingress-deparser-egress" arith1Bmv2EmptyIngressDeparserEgressProgram
        , testCase "parses with ingress, deparser, egress, and update emptied" $
            assertProgramParses "arith1-bmv2-empty-ingress-deparser-egress-update" arith1Bmv2EmptyIngressDeparserEgressUpdateProgram
        , testCase "parses with all control blocks emptied" $
            assertProgramParses "arith1-bmv2-empty-all-controls" arith1Bmv2EmptyAllControlsProgram
        ]
    ]

assertProgramParses :: String -> String -> Assertion
assertProgramParses sourceName source =
  case P4Parser.parse P4Parser.program sourceName source of
    Left err ->
      assertFailure ("Expected parser success, but got:\n" ++ show err)
    Right _ ->
      pure ()

testParsesActionBodyLineBlockAst :: Assertion
testParsesActionBodyLineBlockAst =
  case P4Parser.parse (P4Parser.blockStatement <* eof) actionBodyLineBlockSourceName actionBodyLineBlock of
    Left err ->
      assertFailure ("Expected blockStatement parser success, but got:\n" ++ show err)
    Right block ->
      block @?= expectedActionBodyLineBlock

actionBodyLineMinimalProgram :: String
actionBodyLineMinimalProgram =
  unlines
    [ "control C() {"
    , "    action compare()"
    , "    " ++ actionBodyLineBlock
    , "    apply { }"
    , "}"
    ]

actionBodyLineBlockSourceName :: String
actionBodyLineBlockSourceName = "arith1-action-body-line-block"

actionBodyLineBlock :: String
actionBodyLineBlock =
  "{ h.h.c = (bit<8>)(bit<1>)(h.h.a < h.h.b); sm.egress_spec = 0; }"

expectedActionBodyLineBlock :: P4.BlockStatement
expectedActionBodyLineBlock =
  P4.BlockStatement []
    [ P4.LiftStatement $
        P4.Located (sourcePos 1 3) $
          P4.Assign
            (member (member (P4.NameUsage "h") "h") "c")
            (P4.Located (sourcePos 1 11) castComparisonExpression)
    , P4.LiftStatement $
        P4.Located (sourcePos 1 44) $
          P4.Assign
            (member (P4.NameUsage "sm") "egress_spec")
            (P4.Located (sourcePos 1 61) (p4Int 0))
    ]

castComparisonExpression :: P4.Expression
castComparisonExpression =
  P4.Cast (bitType 8) $
    P4.Cast (bitType 1) $
      P4.BinaryOperation
        P4.LE
        (member (member (P4.NameUsage "h") "h") "a")
        (member (member (P4.NameUsage "h") "h") "b")

member :: P4.Expression -> P4.Name -> P4.Expression
member lhs rhs =
  P4.BinaryOperation P4.Member lhs (P4.NameUsage rhs)

bitType :: Integer -> P4.TypeRef
bitType width =
  P4.BaseType (P4.Bit (p4Int width))

p4Int :: Integer -> P4.Expression
p4Int =
  P4.p4IntLiteral

sourcePos :: Int -> Int -> SourcePos
sourcePos line column =
  SourcePos actionBodyLineBlockSourceName (Pos.mkPos line) (Pos.mkPos column)

arith1Bmv2CompleteProgram :: String
arith1Bmv2CompleteProgram =
  arith1Bmv2Program
    fullVrfyControl
    fullUpdateControl
    fullEgressControl
    fullDeparserControl
    fullIngressControl

arith1Bmv2EmptyIngressProgram :: String
arith1Bmv2EmptyIngressProgram =
  arith1Bmv2Program
    fullVrfyControl
    fullUpdateControl
    fullEgressControl
    fullDeparserControl
    emptyIngressControl

arith1Bmv2EmptyIngressDeparserProgram :: String
arith1Bmv2EmptyIngressDeparserProgram =
  arith1Bmv2Program
    fullVrfyControl
    fullUpdateControl
    fullEgressControl
    emptyDeparserControl
    emptyIngressControl

arith1Bmv2EmptyIngressDeparserEgressProgram :: String
arith1Bmv2EmptyIngressDeparserEgressProgram =
  arith1Bmv2Program
    fullVrfyControl
    fullUpdateControl
    emptyEgressControl
    emptyDeparserControl
    emptyIngressControl

arith1Bmv2EmptyIngressDeparserEgressUpdateProgram :: String
arith1Bmv2EmptyIngressDeparserEgressUpdateProgram =
  arith1Bmv2Program
    fullVrfyControl
    emptyUpdateControl
    emptyEgressControl
    emptyDeparserControl
    emptyIngressControl

arith1Bmv2EmptyAllControlsProgram :: String
arith1Bmv2EmptyAllControlsProgram =
  arith1Bmv2Program
    emptyVrfyControl
    emptyUpdateControl
    emptyEgressControl
    emptyDeparserControl
    emptyIngressControl

arith1Bmv2Program :: String -> String -> String -> String -> String -> String
arith1Bmv2Program vrfyControl updateControl egressControl deparserControl ingressControl =
  unlines $
    [ "$arch v1model.p4"
    , ""
    , "header hdr {"
    , "    int<32> a;"
    , "    int<32> b;"
    , "    bit<8> c;"
    , "}"
    , ""
    , "struct Headers {"
    , "    hdr h;"
    , "}"
    , ""
    , "struct Meta {}"
    , ""
    , "parser p(packet_in b, out Headers h, inout Meta m, inout standard_metadata_t sm) {"
    , "    state start {"
    , "        b.extract(h.h);"
    , "        transition accept;"
    , "    }"
    , "}"
    , ""
    ]
      ++ lines vrfyControl
      ++ [""]
      ++ lines updateControl
      ++ [""]
      ++ lines egressControl
      ++ [""]
      ++ lines deparserControl
      ++ [""]
      ++ lines ingressControl
      ++
        [ ""
        , "V1Switch(p(), vrfy(), ingress(), egress(), update(), deparser()) main;"
        ]

fullVrfyControl :: String
fullVrfyControl =
  unlines
    [ "control vrfy(inout Headers h, inout Meta m) {"
    , "    apply {}"
    , "}"
    ]

emptyVrfyControl :: String
emptyVrfyControl =
  unlines
    [ "control vrfy(inout Headers h, inout Meta m) {"
    , "    apply { }"
    , "}"
    ]

fullUpdateControl :: String
fullUpdateControl =
  unlines
    [ "control update(inout Headers h, inout Meta m) {"
    , "    apply {}"
    , "}"
    ]

emptyUpdateControl :: String
emptyUpdateControl =
  unlines
    [ "control update(inout Headers h, inout Meta m) {"
    , "    apply { }"
    , "}"
    ]

fullEgressControl :: String
fullEgressControl =
  unlines
    [ "control egress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {"
    , "    apply {}"
    , "}"
    ]

emptyEgressControl :: String
emptyEgressControl =
  unlines
    [ "control egress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {"
    , "    apply { }"
    , "}"
    ]

fullDeparserControl :: String
fullDeparserControl =
  unlines
    [ "control deparser(packet_out b, in Headers h) {"
    , "    apply {"
    , "        b.emit(h.h);"
    , "    }"
    , "}"
    ]

emptyDeparserControl :: String
emptyDeparserControl =
  unlines
    [ "control deparser(packet_out b, in Headers h) {"
    , "    apply { }"
    , "}"
    ]

fullIngressControl :: String
fullIngressControl =
  unlines
    [ "control ingress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {"
    , "    action compare()"
    , "    { h.h.c = (bit<8>)(bit<1>)(h.h.a < h.h.b); sm.egress_spec = 0; }"
    , "    table t {"
    , "        actions = { compare; }"
    , "        const default_action = compare;"
    , "    }"
    , "    apply { t.apply(); }"
    , "}"
    ]

emptyIngressControl :: String
emptyIngressControl =
  unlines
    [ "control ingress(inout Headers h, inout Meta m, inout standard_metadata_t sm) {"
    , "    apply { }"
    , "}"
    ]
