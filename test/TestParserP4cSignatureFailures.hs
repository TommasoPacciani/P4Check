module TestParserP4cSignatureFailures (tests) where

import Data.Char (isSpace)
import Data.List (elemIndex, isPrefixOf)
import Test.Tasty
import Test.Tasty.HUnit
import Text.Megaparsec (eof, errorBundlePretty)

import qualified P4.Parser as P4Parser
import qualified P4.Preprocessor as P4Preprocessor

tests :: TestTree
tests =
  testGroup "P4C parser regressions (control/parser signatures)"
    [ isolationTests
    , testGroup "full and partial fixture programs"
        [ fixtureTests fixture
        | fixture <- p4cSignatureFailureFixtures
        ]
    ]

data Fixture = Fixture
  { fixtureFileName :: FilePath
  , fixturePartialCount :: Int
  }

data BodyKind = ParserBody | ControlBody
  deriving (Eq, Show)

data BodySpan = BodySpan
  { spanKind :: BodyKind
  , spanStartLine :: Int
  , spanBodyStartLine :: Int
  , spanBodyOpenColumn :: Int
  , spanBodyEndLine :: Int
  , spanBodyCloseColumn :: Int
  }
  deriving (Eq, Show)

data IsolationCase =
  IsolationCase String (String -> Either String ()) String

isolationTests :: TestTree
isolationTests =
  testGroup "isolated failing lines"
    [ testCase isolationName' $
        assertIsolationParses isolationName' parser source
    | IsolationCase isolationName' parser source <- isolationCases
    ]

assertIsolationParses :: String -> (String -> Either String ()) -> String -> Assertion
assertIsolationParses sourceName parser source =
  case parser source of
    Left err ->
      assertFailure ("Expected parser success for " ++ sourceName ++ ", but got:\n" ++ err)
    Right () ->
      pure ()

parseProgramUnit :: String -> Either String ()
parseProgramUnit source =
  case P4Parser.parse (P4Parser.program <* eof) "isolated-program" source of
    Left err -> Left (errorBundlePretty err)
    Right _ -> Right ()

parseStatementUnit :: String -> Either String ()
parseStatementUnit source =
  case P4Parser.parse (P4Parser.statement <* eof) "isolated-statement" source of
    Left err -> Left (errorBundlePretty err)
    Right _ -> Right ()

parseParserLocalElementUnit :: String -> Either String ()
parseParserLocalElementUnit source =
  case P4Parser.parse (P4Parser.parserLocalElement <* eof) "isolated-parser-local" source of
    Left err -> Left (errorBundlePretty err)
    Right _ -> Right ()

isolationCases :: [IsolationCase]
isolationCases =
  [ IsolationCase
      "forloop-bmv2.p4: for statement in action body"
      parseStatementUnit
      ( unlines
          [ "for (bit<8> i = 1; i <= h.h.count; i = i + 1) {"
          , "    h.h.sum = h.h.sum + (bit<32>)i;"
          , "}"
          ]
      )
  , IsolationCase
      "forloop-bmv2.p4: break statement"
      parseStatementUnit
      "break;"
  , IsolationCase
      "forloop-bmv2.p4: continue statement"
      parseStatementUnit
      "continue;"
  , IsolationCase
      "internet_checksum1-bmv2.p4: parser-local extern instantiation"
      parseParserLocalElementUnit
      "InternetChecksum() ck;"
  , IsolationCase
      "issue1566-bmv2.p4: bodyless control type signature"
      parseProgramUnit
      "control my_control_type(inout bit<16> x);\n"
  , IsolationCase
      "issue1879-bmv2.p4: parser-local subparser instantiation"
      parseParserLocalElementUnit
      "SubParser() subParser;"
  , IsolationCase
      "opassign1-bmv2.p4: compound assignment statement"
      parseStatementUnit
      "hdr.data.h1 += hdr.data.h2;"
  , IsolationCase
      "psa-bool-ternary-const-entry-bmv2.p4: parser-local common parser instantiation"
      parseParserLocalElementUnit
      "CommonParser() p;"
  , IsolationCase
      "psa-fwd-bmv2.p4: parser-local common parser instantiation"
      parseParserLocalElementUnit
      "CommonParser() p;"
  , IsolationCase
      "psa-metadata-bmv2.p4: parser-local common parser instantiation"
      parseParserLocalElementUnit
      "CommonParser() p;"
  , IsolationCase
      "subparser-with-header-stack-bmv2.p4: parser-local subparser instantiation"
      parseParserLocalElementUnit
      "subParserImpl() subp;"
  ]

fixtureTests :: Fixture -> TestTree
fixtureTests fixture =
  testGroup (fixtureFileName fixture)
    ( testCase "parses full program" (assertFullProgramParses fixture)
    : [ testCase ("parses partial program with last " ++ show n ++ " parser/control bodies emptied")
          (assertPartialProgramParses fixture n)
      | n <- [1 .. fixturePartialCount fixture]
      ]
    )

assertFullProgramParses :: Fixture -> Assertion
assertFullProgramParses fixture = do
  result <- P4Parser.parseP4File [] [] (fixturePath fixture)
  case result of
    Left err ->
      assertFailure ("Expected parser success for " ++ fixtureFileName fixture ++ ", but got:\n" ++ err)
    Right _ ->
      pure ()

assertPartialProgramParses :: Fixture -> Int -> Assertion
assertPartialProgramParses fixture n = do
  source <- preprocessFixture fixture
  let variants = partialProgramVariants source
      expectedCount = fixturePartialCount fixture
      actualCount = length variants
  actualCount @?= expectedCount
  case drop (n - 1) variants of
    variant : _ ->
      case P4Parser.parse P4Parser.program (fixtureFileName fixture ++ ":partial-last-" ++ show n) variant of
        Left err ->
          assertFailure
            ( "Expected parser success for "
                ++ fixtureFileName fixture
                ++ " partial variant "
                ++ show n
                ++ ", but got:\n"
                ++ errorBundlePretty err
            )
        Right _ ->
          pure ()
    [] ->
      assertFailure ("Missing partial variant " ++ show n ++ " for " ++ fixtureFileName fixture)

preprocessFixture :: Fixture -> IO String
preprocessFixture fixture = do
  result <- P4Preprocessor.preprocess [] [] (fixturePath fixture)
  case result of
    Left err ->
      assertFailure ("Preprocessor failed for " ++ fixtureFileName fixture ++ ":\n" ++ err)
    Right source ->
      pure source

partialProgramVariants :: String -> [String]
partialProgramVariants source =
  [ unlines (emptyLastBodies sourceLines spans n)
  | n <- [1 .. length spans]
  ]
  where
    sourceLines = lines source
    spans = topLevelParserControlBodySpans sourceLines

emptyLastBodies :: [String] -> [BodySpan] -> Int -> [String]
emptyLastBodies sourceLines spans n =
  foldl replaceBody sourceLines (reverse targets)
  where
    targets = drop (length spans - n) spans

replaceBody :: [String] -> BodySpan -> [String]
replaceBody sourceLines bodySpan =
  prefixLines ++ replacement ++ suffixLines
  where
    prefixLines = take (spanStartLine bodySpan) sourceLines
    suffixLines = drop (spanBodyEndLine bodySpan + 1) sourceLines
    replacement = emptyBodyReplacement sourceLines bodySpan

emptyBodyReplacement :: [String] -> BodySpan -> [String]
emptyBodyReplacement sourceLines bodySpan =
  headerLines ++ [bodyOpeningLine] ++ bodyLines ++ [bodyClosingLine]
  where
    headerLines =
      take (spanBodyStartLine bodySpan - spanStartLine bodySpan) $
        drop (spanStartLine bodySpan) sourceLines
    bodyOpeningLine =
      take (spanBodyOpenColumn bodySpan + 1) (sourceLines !! spanBodyStartLine bodySpan)
    bodyClosingLine =
      if closingLineHasSemicolon sourceLines bodySpan then "};" else "}"
    bodyLines =
      case spanKind bodySpan of
        ParserBody ->
          [ "    state start {"
          , "        transition accept;"
          , "    }"
          ]
        ControlBody ->
          [ "    apply { }"
          ]

closingLineHasSemicolon :: [String] -> BodySpan -> Bool
closingLineHasSemicolon sourceLines bodySpan =
  ';' `elem` drop (spanBodyCloseColumn bodySpan + 1) (sourceLines !! spanBodyEndLine bodySpan)

topLevelParserControlBodySpans :: [String] -> [BodySpan]
topLevelParserControlBodySpans sourceLines =
  go 0 0 []
  where
    go lineNo depth acc
      | lineNo >= length sourceLines = reverse acc
      | depth == 0
      , Just kind <- declarationKind (sourceLines !! lineNo) =
          case findBodySpan sourceLines lineNo kind of
            Just bodySpan ->
              go (spanBodyEndLine bodySpan + 1) 0 (bodySpan : acc)
            Nothing ->
              go (lineNo + 1) (lineDepthAfter depth (sourceLines !! lineNo)) acc
      | otherwise =
          go (lineNo + 1) (lineDepthAfter depth (sourceLines !! lineNo)) acc

declarationKind :: String -> Maybe BodyKind
declarationKind line
  | "parser " `isPrefixOf` trimmed = Just ParserBody
  | "control " `isPrefixOf` trimmed = Just ControlBody
  | otherwise = Nothing
  where
    trimmed = dropWhile isSpace line

findBodySpan :: [String] -> Int -> BodyKind -> Maybe BodySpan
findBodySpan sourceLines startLine kind =
  findBodyStart startLine
  where
    findBodyStart lineNo
      | lineNo >= length sourceLines = Nothing
      | semicolonBeforeOpen line = Nothing
      | otherwise =
          case elemIndex '{' line of
            Just openColumn -> do
              (endLine, closeColumn) <- findMatchingClose sourceLines lineNo openColumn
              Just
                BodySpan
                  { spanKind = kind
                  , spanStartLine = startLine
                  , spanBodyStartLine = lineNo
                  , spanBodyOpenColumn = openColumn
                  , spanBodyEndLine = endLine
                  , spanBodyCloseColumn = closeColumn
                  }
            Nothing ->
              findBodyStart (lineNo + 1)
      where
        line = sourceLines !! lineNo

semicolonBeforeOpen :: String -> Bool
semicolonBeforeOpen line =
  case (elemIndex ';' line, elemIndex '{' line) of
    (Just semiColumn, Just openColumn) -> semiColumn < openColumn
    (Just _, Nothing) -> True
    _ -> False

findMatchingClose :: [String] -> Int -> Int -> Maybe (Int, Int)
findMatchingClose sourceLines startLine openColumn =
  scanLines startLine openColumn 0
  where
    scanLines :: Int -> Int -> Int -> Maybe (Int, Int)
    scanLines lineNo startColumn depth
      | lineNo >= length sourceLines = Nothing
      | otherwise =
          case scanChars lineNo startColumn depth (drop startColumn line) of
            Left depthAfterLine ->
              scanLines (lineNo + 1) 0 depthAfterLine
            Right location ->
              Just location
      where
        line = sourceLines !! lineNo

    scanChars :: Int -> Int -> Int -> String -> Either Int (Int, Int)
    scanChars _ _ depth [] = Left depth
    scanChars lineNo column depth (c : rest)
      | c == '{' =
          scanChars lineNo (column + 1) (depth + 1) rest
      | c == '}' =
          let depth' = depth - 1
          in if depth' == 0
                then Right (lineNo, column)
                else scanChars lineNo (column + 1) depth' rest
      | otherwise =
          scanChars lineNo (column + 1) depth rest

lineDepthAfter :: Int -> String -> Int
lineDepthAfter =
  foldl updateDepth
  where
    updateDepth depth '{' = depth + 1
    updateDepth depth '}' = max 0 (depth - 1)
    updateDepth depth _ = depth

fixturePath :: Fixture -> FilePath
fixturePath fixture = fixtureDir ++ "/" ++ fixtureFileName fixture

fixtureDir :: FilePath
fixtureDir = "test/p4/parser_failures/p4c_signature"

p4cSignatureFailureFixtures :: [Fixture]
p4cSignatureFailureFixtures =
  [ Fixture "forloop-bmv2.p4" 6
  , Fixture "internet_checksum1-bmv2.p4" 6
  , Fixture "issue1566-bmv2.p4" 10
  , Fixture "issue1879-bmv2.p4" 7
  , Fixture "opassign1-bmv2.p4" 6
  , Fixture "psa-bool-ternary-const-entry-bmv2.p4" 8
  , Fixture "psa-fwd-bmv2.p4" 8
  , Fixture "psa-metadata-bmv2.p4" 8
  , Fixture "subparser-with-header-stack-bmv2.p4" 7
  ]
