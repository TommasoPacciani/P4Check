module Main (main) where

import Data.List (isInfixOf, nub)
import Test.Tasty
import Test.Tasty.HUnit
import Text.Megaparsec (errorBundlePretty, parse)

import qualified P4.Ast as P4
import qualified P4.Parser as P4Parser
import Temporal.Logic
import Verify.NuXmv.Compile (nuXmvTlFile)
import Verify.NuXmv.Runner (decodeNuXmvOutput)
import Verify.NuXmv.Syntax

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "nuXmv backend"
    [ testGroup
        "Temporal parser"
        [ testCase "parses explicit CTL wrappers" testParsesCtlWrapper
        , testCase "parses explicit LTL wrappers with release" testParsesLtlWrapper
        , testCase "parses typed forall value binders" testParsesForallBinder
        , testCase "parses forall binders in nuXmv TL files" testParsesNuXmvForallBinder
        , testCase "parses unwrapped LTL after CTL-prefix backtracking" testParsesUnwrappedLtl
        , testCase "parses unwrapped legacy CTL" testParsesLegacyCtl
        ]
    , testGroup
        "SMV syntax"
        [ testCase "identifier encoding is reversible and collision-resistant" testIdentifierEncoding
        , testCase "renders array init/read/write and temporal specs" testRenderModule
        ]
    , testCase "decodes encoded nuXmv trace identifiers" testDecodeNuXmvOutput
    ]

testParsesCtlWrapper :: Assertion
testParsesCtlWrapper =
  parseTemporal "p: CTL(AG(a -> AF(b)))"
    @?= [ NamedTemporalProperty
            "p"
            []
            ( TemporalCTL
                ( CTLAG
                    ( CTLOr
                        (CTLNot (CTLAtom "a"))
                        (CTLAF (CTLAtom "b"))
                    )
                )
            )
        ]

testParsesLtlWrapper :: Assertion
testParsesLtlWrapper =
  parseTemporal "p: LTL(G(a -> X(b R c)))"
    @?= [ NamedTemporalProperty
            "p"
            []
            ( TemporalLTL
                ( LTLGlobally
                    ( LTLOr
                        (LTLNot (LTLAtom "a"))
                        (LTLNext (LTLRelease (LTLAtom "b") (LTLAtom "c")))
                    )
                )
            )
        ]

testParsesForallBinder :: Assertion
testParsesForallBinder =
  parseTemporal "p: forall k : bit<8>. LTL(G(a))"
    @?= [ NamedTemporalProperty
            "p"
            [ValueBinder ForallValue "k" (P4.BaseType (P4.Bit (P4.p4IntLiteral 8)))]
            (TemporalLTL (LTLGlobally (LTLAtom "a")))
        ]

testParsesNuXmvForallBinder :: Assertion
testParsesNuXmvForallBinder =
  case parse nuXmvTlFile "<nuXmv-tl-test>" source of
    Left err -> assertFailure (errorBundlePretty err)
    Right _ -> pure ()
  where
    source =
      unlines
        [ "p:"
        , "  forall k : bit<8>."
        , "  LTL(G({a[k] @ ingress.end == b[k] @ ingress.end}))"
        ]

testParsesLegacyCtl :: Assertion
testParsesLegacyCtl =
  parseTemporal "legacy: AG(a -> EF(b))"
    @?= [ NamedTemporalProperty
            "legacy"
            []
            ( TemporalCTL
                ( CTLAG
                    ( CTLOr
                        (CTLNot (CTLAtom "a"))
                        (CTLEF (CTLAtom "b"))
                    )
                )
            )
        ]

testParsesUnwrappedLtl :: Assertion
testParsesUnwrappedLtl =
  parseTemporal "ltl_until: a U b"
    @?= [ NamedTemporalProperty
            "ltl_until"
            []
            (TemporalLTL (LTLUntil (LTLAtom "a") (LTLAtom "b")))
        ]

parseTemporal :: String -> [NamedTemporalProperty String]
parseTemporal source =
  case parse (temporalFile P4Parser.iDENTIFIER) "<temporal-test>" source of
    Left err -> error (errorBundlePretty err)
    Right result -> result

testIdentifierEncoding :: Assertion
testIdentifierEncoding = do
  let names =
        [ "started"
        , "reg_register:counter_reg_value"
        , "packet.field[0]"
        , "v_c97"
        ]
      encoded = map smvIdent names
  mapM_ (\name -> unsmvIdent (smvIdent name) @?= Just name) names
  length encoded @?= length (nub encoded)
  smvIdent "a" == "a" @?= False

testRenderModule :: Assertion
testRenderModule = do
  let arrayTy = SmvRangeArray 0 3 (SmvUnsignedWord 8)
      modul =
        SmvModule
          { smName = "main"
          , smVars =
              [ SmvVarDecl SmvStateVar "r" arrayTy
              , SmvVarDecl SmvInputVar "idx" (SmvSubrange 0 3)
              ]
          , smDefines =
              [ SmvDefine
                  "r.next"
                  (writeArray (var "r") (var "idx") (word 8 7))
              ]
          , smInitAssigns =
              [SmvAssign "r" (constArray arrayTy (word 8 0))]
          , smTrans =
              eq
                (next "r")
                (var "r.next")
          , smSpecs =
              [ SmvSpec "ctl" SmvCtlSpec ("AG (" ++ renderExpr (eq (readArray (var "r") (int 0)) (word 8 0)) ++ ")")
              , SmvSpec "ltl" SmvLtlSpec "G TRUE"
              ]
          }
      rendered = renderModule modul
  assertContains rendered "MODULE main"
  assertContains rendered "VAR"
  assertContains rendered "IVAR"
  assertContains rendered "DEFINE"
  assertContains rendered "array 0..3 of unsigned word[8]"
  assertContains rendered "CONSTARRAY(array 0..3 of unsigned word[8], 0ud8_0)"
  assertContains rendered "WRITE("
  assertContains rendered "READ("
  assertContains rendered "CTLSPEC AG"
  assertContains rendered "LTLSPEC G TRUE"

testDecodeNuXmvOutput :: Assertion
testDecodeNuXmvOutput =
  decodeNuXmvOutput raw
    @?= "  reg_register:counter_reg_value[0] = 0ud8_1\n"
  where
    raw =
      "  "
        ++ smvIdent "reg_register:counter_reg_value"
        ++ "[0] = 0ud8_1\n"

assertContains :: String -> String -> Assertion
assertContains haystack needle =
  assertBool ("expected rendered text to contain: " ++ needle) (needle `isInfixOf` haystack)
