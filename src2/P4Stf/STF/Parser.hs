{-# LANGUAGE GHC2021 #-}
module STF.Parser where

import Text.Megaparsec hiding (State, Token, label, (<?>))
import Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer as L
import Data.Bits ((.&.))
import Data.Word (Word8)
import Data.Char (digitToInt, isDigit)
import Data.List (stripPrefix)
import Data.Maybe (mapMaybe)
import Data.Void (Void)
import Control.Monad (void)
import qualified Data.Map.Strict as Map

import STF.Ast
import Surface.Parser (Parser, ErrorWithLabel, (<?>))

data MatchSuffix
  = ExplicitMask Integer
  | PrefixLength Int
  deriving (Show, Eq)

-- | Space consumer for STF - comments start with #
stfSc :: Parser ()
stfSc = L.space space1 (L.skipLineComment "#") empty

-- | Lexeme wrapper using STF space consumer
stfLexeme :: Parser a -> Parser a
stfLexeme = L.lexeme stfSc

-- | Symbol wrapper using STF space consumer
stfSymbol :: String -> Parser String
stfSymbol = L.symbol stfSc

hexDigitsValue :: Num a => String -> a
hexDigitsValue = foldl step 0
  where
    step acc digit = acc * 16 + fromIntegral (digitToInt digit)

-- | Parse a complete STF file
stfFile :: Parser STFFile
stfFile = do
  stfSc  -- consume leading whitespace/comments
  statements <- many stfStatement
  eof
  return $ mkSTFFile statements

-- | Parse a single STF statement
stfStatement :: Parser StfStmt
stfStatement = choice
  [ StmtTableAdd <$> tableAdd
  , StmtSetDefault <$> tableSetDefault
  , StmtMirrorAddMc <$> mirroringAddMc
  , StmtMirrorAdd <$> mirroringAdd
  , StmtMirrorGet <$> mirroringGetCmd
  , StmtMulticast <$> mcMgrpCreate
  , StmtMulticast <$> mcNodeCreate
  , StmtMulticast <$> mcNodeAssociate
  , StmtRegister <$> registerReadCmd
  , StmtRegister <$> registerWriteCmd
  , StmtRegister <$> registerResetCmd
  , StmtMeter <$> meterSetRatesCmd
  , StmtMeter <$> meterArraySetRatesCmd
  , StmtMeter <$> meterGetRatesCmd
  , StmtWait <$ waitCmd
  , StmtPacket <$> packetIn
  , StmtPacket <$> packetExpect
  ] <?> "STF statement"

-- | Parse mirroring_add: mirroring_add <session_id> <egress_port>
mirroringAdd :: Parser MirroringEntry
mirroringAdd = do
  void $ stfSymbol "mirroring_add"
  session <- stfLexeme L.decimal
  port    <- stfLexeme L.decimal
  return $ MirroringEntry session port
  <?> "mirroring_add"

mirroringAddMc :: Parser MirrorMcEntry
mirroringAddMc = do
  void $ stfSymbol "mirroring_add_mc"
  session <- stfLexeme L.decimal
  groupId <- stfLexeme L.decimal
  return $ MirrorMcEntry session groupId
  <?> "mirroring_add_mc"

mirroringGetCmd :: Parser MirrorGet
mirroringGetCmd = do
  void $ stfSymbol "mirroring_get"
  MirrorGet <$> stfLexeme L.decimal
  <?> "mirroring_get"

mcMgrpCreate :: Parser MulticastCmd
mcMgrpCreate = do
  void $ stfSymbol "mc_mgrp_create"
  McMgrpCreate <$> stfLexeme L.decimal
  <?> "mc_mgrp_create"

mcNodeCreate :: Parser MulticastCmd
mcNodeCreate = do
  void $ stfSymbol "mc_node_create"
  handle <- stfLexeme L.decimal
  ports <- some (stfLexeme L.decimal)
  return $ McNodeCreate handle ports
  <?> "mc_node_create"

mcNodeAssociate :: Parser MulticastCmd
mcNodeAssociate = do
  void $ stfSymbol "mc_node_associate"
  groupId <- stfLexeme L.decimal
  handle <- stfLexeme L.decimal
  return $ McNodeAssociate groupId handle
  <?> "mc_node_associate"

registerReadCmd :: Parser RegisterCmd
registerReadCmd = do
  void $ stfSymbol "register_read"
  regName <- name
  idx <- L.decimal
  mexp <- optional (try expectAnnotation)
  stfSc
  return $ RegisterRead regName idx mexp
  <?> "register_read"

-- | A p4c-style @# expect \<int\>@ annotation that may follow a @register_read@
-- (same line or the next), giving the expected read-back value. Captured into
-- the read's expected value so the runner can check it; any other comment is
-- left for the generic skipper. Backtracks (consumes nothing) when absent.
expectAnnotation :: Parser Integer
expectAnnotation = do
  space
  void $ char '#'
  space
  void $ string "expect"
  space1
  L.decimal

registerWriteCmd :: Parser RegisterCmd
registerWriteCmd = do
  void $ stfSymbol "register_write"
  regName <- name
  idx <- stfLexeme L.decimal
  value <- stfLexeme integerLiteral
  return $ RegisterWrite regName idx value
  <?> "register_write"

registerResetCmd :: Parser RegisterCmd
registerResetCmd = do
  void $ stfSymbol "register_reset"
  RegisterReset <$> name
  <?> "register_reset"

meterRate :: Parser MeterRate
meterRate = do
  rate <- some (digitChar <|> char '.')
  void $ char ':'
  burst <- L.decimal
  return $ MeterRate rate burst

meterSetRatesCmd :: Parser MeterCmd
meterSetRatesCmd = do
  void $ stfSymbol "meter_set_rates"
  meterName <- name
  idx <- stfLexeme L.decimal
  committed <- stfLexeme meterRate
  peak <- stfLexeme meterRate
  return $ MeterSetRates meterName idx committed peak
  <?> "meter_set_rates"

meterArraySetRatesCmd :: Parser MeterCmd
meterArraySetRatesCmd = do
  void $ stfSymbol "meter_array_set_rates"
  meterName <- name
  committed <- stfLexeme meterRate
  peak <- stfLexeme meterRate
  return $ MeterArraySetRates meterName committed peak
  <?> "meter_array_set_rates"

meterGetRatesCmd :: Parser MeterCmd
meterGetRatesCmd = do
  void $ stfSymbol "meter_get_rates"
  meterName <- name
  idx <- stfLexeme L.decimal
  return $ MeterGetRates meterName idx
  <?> "meter_get_rates"

waitCmd :: Parser ()
waitCmd = void (stfSymbol "wait") <?> "wait"

-- | Parse table add: add "TableName" priority "key":value ... "action"(args)
tableAdd :: Parser TableEntry
tableAdd = do
  void $ stfSymbol "add"
  tableName <- name
  priority <- option 0 (try (stfLexeme L.decimal))
  keys <- many (try matchKey)
  actionName <- name
  args <- actionArgs
  return $ TableEntry tableName priority keys actionName args
  <?> "table add"

-- | Parse setdefault: setdefault "TableName" "action"(args)
tableSetDefault :: Parser DefaultAction
tableSetDefault = do
  void $ stfSymbol "setdefault"
  tableName <- name
  actionName <- name
  args <- actionArgs
  return $ DefaultAction tableName actionName args
  <?> "table setdefault"

-- | Parse a quoted string
quotedString :: Parser String
quotedString = stfLexeme $ char '"' *> manyTill anySingle (char '"')

-- | Parse a name: either "quoted" or bare.identifier.
bareName :: Parser String
bareName = stfLexeme $ some (alphaNumChar <|> oneOf "_.$")

-- | Parse either a quoted or bare name
name :: Parser String
name = quotedString <|> bareName

-- | Parse a match key: "field":value
matchKey :: Parser MatchKey
matchKey = do
  fieldName <- name
  void $ char ':'
  value <- matchValue
  stfSc
  return $ MatchKey (parseMatchKeyRef fieldName) value
  <?> "match key"

parseMatchKeyRef :: String -> MatchKeyRef
parseMatchKeyRef fieldName =
  case stripPrefix "key.field" fieldName of
    Just digits | not (null digits) && all isDigit digits ->
      MatchKeyPosition (read digits)
    _ ->
      MatchKeyName fieldName

-- | Parse a match value (binary, hex, or decimal)
matchValue :: Parser MatchValue
matchValue = choice
  [ try binaryValue
  , try hexValue
  , decimalValue
  ] <?> "match value"

-- | Parse binary value: 0b... (supports * wildcards)
binaryValue :: Parser MatchValue
binaryValue = do
  void $ string "0b"
  digits <- some (oneOf "01*")
  let value = foldl (\acc d -> acc * 2 + if d == '*' then 0 else toInteger (digitToInt d)) 0 digits
      mask  = foldl (\acc d -> acc * 2 + if d == '*' then 0 else 1) 0 digits
  return $ if any (== '*') digits
    then MatchValue value (Just mask)
    else MatchValue value Nothing

-- | Parse an optional slash suffix.
--
-- p4c STFs use /DECIMAL for LPM prefix length and /0xHEX for an explicit mask.
matchSuffix :: Parser MatchSuffix
matchSuffix = char '/' *> choice [try explicitMask, PrefixLength <$> L.decimal]
  where
    explicitMask = ExplicitMask <$> hexLiteral

    hexLiteral = do
      void $ string "0x" <|> string "0X"
      digits <- some hexDigitChar
      return $ hexDigitsValue digits

-- | Parse hex value: 0x... with optional /mask suffix
hexValue :: Parser MatchValue
hexValue = do
  void $ string "0x" <|> string "0X"
  digits <- some (hexDigitChar <|> char '*')
  let (n, wildcardMask) = foldl step (0, 0) digits
      hasWildcard = any (== '*') digits
  suffix <- optional (try matchSuffix)
  case suffix of
    Just (PrefixLength prefixLen) ->
      return $ MatchPrefix n prefixLen (Just ((length digits + 1) `div` 2))
    _ -> do
      let explicitMask = case suffix of
            Just (ExplicitMask mask) -> Just mask
            _ -> Nothing
          combinedMask =
            case (if hasWildcard then Just wildcardMask else Nothing, explicitMask) of
              (Nothing, Nothing) -> Nothing
              (Just implicitMask, Nothing) -> Just implicitMask
              (Nothing, Just explicit) -> Just explicit
              (Just implicitMask, Just explicit) -> Just (implicitMask `minMask` explicit)
      return $ MatchValue n combinedMask
  where
    step (value, mask) digit =
      let (nibbleValue, nibbleMask) = case digit of
            '*' -> (0, 0)
            _ -> (toInteger (digitToInt digit), 15)
      in (value * 16 + nibbleValue, mask * 16 + nibbleMask)

    minMask a b = a .&. b

-- | Parse decimal value with optional /mask suffix
decimalValue :: Parser MatchValue
decimalValue = do
  n    <- L.decimal
  suffix <- optional (try matchSuffix)
  return $ case suffix of
    Just (ExplicitMask mask) -> MatchValue n (Just mask)
    Just (PrefixLength prefixLen) -> MatchPrefix n prefixLen Nothing
    Nothing -> MatchValue n Nothing

-- | Parse action arguments: ("name":0xvalue, ...)
actionArgs :: Parser [ActionArg]
actionArgs = do
  void $ stfSymbol "("
  args <- sepBy actionArg (stfSymbol ",")
  void $ stfSymbol ")"
  return args

-- | Parse a single action argument: "name":value
actionArg :: Parser ActionArg
actionArg = do
  argName <- name
  void $ char ':'
  value <- argValue
  stfSc
  return $ ActionArg argName value
  <?> "action argument"

-- | Parse an argument value (hex or decimal)
argValue :: Parser Integer
argValue = choice
  [ integerLiteral
  ] <?> "argument value"

integerLiteral :: Parser Integer
integerLiteral = choice
  [ try $ do
      void $ string "0x" <|> string "0X"
      digits <- some hexDigitChar
      return $ hexDigitsValue digits
  , L.decimal
  ]

-- | A nibble is either a hex digit or a wildcard '*'
data Nibble = HexNibble Char | WildNibble deriving (Show)

-- | Parse hex data that may contain spaces and wildcards ('*') between chunks
hexDataWithSpaces :: Parser [Nibble]
hexDataWithSpaces = do
  chunks <- some $ do
    nibbleChunk <- some (WildNibble <$ char '*' <|> HexNibble <$> hexDigitChar)
    -- consume horizontal whitespace (spaces/tabs) but not newlines
    void $ many (char ' ' <|> char '\t')
    return nibbleChunk
  return $ concat chunks

horizontalSpace :: Parser ()
horizontalSpace = void $ many (char ' ' <|> char '\t')

horizontalSpace1 :: Parser ()
horizontalSpace1 = void $ some (char ' ' <|> char '\t')

packetDataStart :: Parser Char
packetDataStart = char '*' <|> hexDigitChar

-- | Parse packet input: packet <port> <hex>
-- Hex data can have spaces between chunks for readability
packetIn :: Parser PacketIO
packetIn = do
  void $ stfSymbol "packet"
  port <- L.decimal
  horizontalSpace1
  nibbles <- hexDataWithSpaces
  stfSc  -- consume trailing whitespace/comments
  return $ PacketIn port (nibblesToBytes nibbles)
  <?> "packet"

-- | Parse expected output: expect <port> <hex>[$]
-- Hex data can have spaces between chunks for readability
-- Supports '*' wildcards as don't-care nibbles
packetExpect :: Parser PacketIO
packetExpect = do
  void $ stfSymbol "expect"
  port <- L.decimal
  payload <- optional . try $ do
    horizontalSpace1
    _ <- lookAhead packetDataStart
    nibbles <- hexDataWithSpaces
    exact <- option False (True <$ char '$')
    return (nibblesToBytes nibbles, exact)
  let (expectedBytes, exact) = case payload of
        Just (bytes, isExact) -> (Just bytes, isExact)
        Nothing -> (Nothing, False)
  stfSc
  return $ PacketExpect port expectedBytes exact
  <?> "expect"

-- | Convert nibbles to bytes with wildcard support
nibblesToBytes :: [Nibble] -> [Either DontCare Word8]
nibblesToBytes [] = []
nibblesToBytes [HexNibble c] = [Right $ fromIntegral $ digitToInt c]
nibblesToBytes [WildNibble] = [Left DontCare]
nibblesToBytes (WildNibble : WildNibble : rest) = Left DontCare : nibblesToBytes rest
nibblesToBytes (HexNibble hi : HexNibble lo : rest) =
  Right (hexDigitsValue [hi, lo]) : nibblesToBytes rest
nibblesToBytes (_ : _ : rest) = Left DontCare : nibblesToBytes rest

-- | Parse an STF file from a string
parseSTF :: String -> Either (ParseErrorBundle String ErrorWithLabel) STFFile
parseSTF input =
  (\stf ->
      let statements = attachRegisterReadExpectations input (stfStatements stf)
          rebuilt = mkSTFFile statements
          traceActionCalls = extractTraceActionCalls input
      in rebuilt
           { stfTraceActions = extractTraceActions input
           , stfTraceActionCalls = traceActionCalls
           , stfInputOverrides = extractTraceInputOverrides input
           }
  ) <$> parse stfFile "<stf>" input

-- | Parse an STF file from a file path
parseSTFFile :: FilePath -> IO (Either (ParseErrorBundle String ErrorWithLabel) STFFile)
parseSTFFile path = parseSTF <$> readFile path

-- | Parse an STF file, rendering a parse failure as a human-readable string (the
-- entry the run harness uses, so callers need not depend on megaparsec).
parseStfFilePretty :: FilePath -> IO (Either String STFFile)
parseStfFilePretty path = either (Left . errorBundlePretty) Right <$> parseSTFFile path

type TraceParser = Parsec Void String

extractTraceInputOverrides :: String -> Map.Map String Integer
extractTraceInputOverrides =
  Map.fromList . mapMaybe (parseMaybe ingressGlobalTimestampOverride) . lines

extractTraceActions :: String -> [String]
extractTraceActions =
  mapMaybe (parseMaybe traceActionComment) . lines

extractTraceActionCalls :: String -> [TraceActionCall]
extractTraceActionCalls = go . lines
  where
    go (branchLine : callLine : rest)
      | Just (tableName, actionName) <- parseMaybe traceActionBranch branchLine
      , Just actionArgs' <- parseMaybe traceActionMethodCall callLine =
          TraceActionCall
            { tacTableName = tableName
            , tacActionName = actionName
            , tacActionArgs = actionArgs'
            } : go rest
    go (_ : rest) = go rest
    go [] = []

traceActionBranch :: TraceParser (String, String)
traceActionBranch = do
  _ <- many (char ' ' <|> char '\t')
  _ <- string "# [Table Branch: "
  tableName <- manyTill anySingle (lookAhead branchSeparator)
  separator <- branchSeparator
  case separator of
    0 ->
      void $ manyTill anySingle (try (string "| Chosen action: "))
    _ ->
      pure ()
  action <- manyTill anySingle (lookAhead (try (string ";]") <|> string "]"))
  _ <- try (string ";]") <|> string "]"
  _ <- optional (char '\r')
  eof
  pure (trim tableName, trim action)
  where
    branchSeparator :: TraceParser Integer
    branchSeparator =
      choice
        [ 0 <$ try (string " | Key(s): ")
        , 1 <$ try (string " Choosing default action: ")
        , 2 <$ try (string " Overriding default action: ")
        , 3 <$ try (string " Chosen action: ")
        ]

traceActionComment :: TraceParser String
traceActionComment = snd <$> traceActionBranch

traceActionMethodCall :: TraceParser [String]
traceActionMethodCall = do
  _ <- many (char ' ' <|> char '\t')
  _ <- string "# [MethodCall]: "
  _ <- manyTill anySingle (char '(')
  args <- manyTill anySingle (string ");")
  _ <- optional (char '\r')
  eof
  pure (splitTraceArgs args)
  where
    splitTraceArgs rawArgs
      | null trimmedArgs = []
      | otherwise = reverse (finish current parts)
      where
        trimmedArgs = trim rawArgs
        (current, parts, _, _, _, _, _) =
          foldl step ("", [], 0 :: Int, 0 :: Int, 0 :: Int, 0 :: Int, False) trimmedArgs

        finish "" acc = acc
        finish currentArg acc = trim currentArg : acc

        step (currentArg, acc, parenDepth, bracketDepth, braceDepth, angleDepth, inBars) ch =
          case ch of
            ',' | topLevel ->
              ("", finish currentArg acc, parenDepth, bracketDepth, braceDepth, angleDepth, inBars)
            '(' ->
              (currentArg ++ [ch], acc, parenDepth + 1, bracketDepth, braceDepth, angleDepth, inBars)
            ')' ->
              (currentArg ++ [ch], acc, parenDepth - 1, bracketDepth, braceDepth, angleDepth, inBars)
            '[' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth + 1, braceDepth, angleDepth, inBars)
            ']' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth - 1, braceDepth, angleDepth, inBars)
            '{' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth + 1, angleDepth, inBars)
            '}' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth - 1, angleDepth, inBars)
            '<' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth, angleDepth + 1, inBars)
            '>' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth, angleDepth - 1, inBars)
            '|' ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth, angleDepth, not inBars)
            _ ->
              (currentArg ++ [ch], acc, parenDepth, bracketDepth, braceDepth, angleDepth, inBars)
          where
            topLevel =
              parenDepth == 0
                && bracketDepth == 0
                && braceDepth == 0
                && angleDepth == 0
                && not inBars

ingressGlobalTimestampOverride :: TraceParser (String, Integer)
ingressGlobalTimestampOverride = do
  _ <- many (char ' ' <|> char '\t')
  _ <- char '#'
  _ <- manyTill anySingle
       (try (string "= standard_metadata.ingress_global_timestamp;"))
  _ <- manyTill anySingle (try (string "| Computed:"))
  _ <- manyTill anySingle (char '=')
  _ <- many (char ' ' <|> char '\t')
  value <- traceInteger
  _ <- char ';'
  _ <- optional (char '\r')
  eof
  pure ("ingress_global_timestamp", value)

traceInteger :: TraceParser Integer
traceInteger = try hexInteger <|> L.decimal
  where
    hexInteger = do
      _ <- string "0x" <|> string "0X"
      digits <- some hexDigitChar
      pure $ hexDigitsValue digits

mkSTFFile :: [StfStmt] -> STFFile
mkSTFFile statements =
  STFFile
    { stfStatements = statements
    , stfTableEntries = [t | StmtTableAdd t <- statements]
    , stfDefaultActions = [d | StmtSetDefault d <- statements]
    , stfMirroringEntries = [m | StmtMirrorAdd m <- statements]
    , stfPackets = [p | StmtPacket p <- statements]
    , stfMulticastCmds = [m | StmtMulticast m <- statements]
    , stfMirrorMcCmds = [m | StmtMirrorAddMc m <- statements]
    , stfMirrorGets = [m | StmtMirrorGet m <- statements]
    , stfRegisterCmds = [r | StmtRegister r <- statements]
    , stfMeterCmds = [m | StmtMeter m <- statements]
    , stfTraceActions = []
    , stfTraceActionCalls = []
    , stfInputOverrides = Map.empty
    }

attachRegisterReadExpectations :: String -> [StfStmt] -> [StfStmt]
attachRegisterReadExpectations input = go (extractRegisterReadExpectations input)
  where
    go _ [] = []
    go expects (stmt : rest) = case stmt of
      StmtRegister (RegisterRead regName idx _) ->
        let (expectedValue, remaining) = case expects of
              value : xs -> (value, xs)
              [] -> (Nothing, [])
        in StmtRegister (RegisterRead regName idx expectedValue) : go remaining rest
      _ -> stmt : go expects rest

extractRegisterReadExpectations :: String -> [Maybe Integer]
extractRegisterReadExpectations =
  go . lines
  where
    go [] = []
    go (line : rest)
      | isRegisterReadLine line = registerReadExpectation rest : go rest
      | otherwise = go rest

    isRegisterReadLine line =
      case words (trim line) of
        "register_read" : _ -> True
        _ -> False

registerReadExpectation :: [String] -> Maybe Integer
registerReadExpectation [] = Nothing
registerReadExpectation (line : rest)
  | null stripped = registerReadExpectation rest
  | Just value <- parseRegisterExpectComment stripped = Just value
  | "#" `isCommentPrefixOf` stripped = registerReadExpectation rest
  | otherwise = Nothing
  where
    stripped = trim line

parseRegisterExpectComment :: String -> Maybe Integer
parseRegisterExpectComment line = do
  comment <- stripPrefix "#" line
  expectText <- stripPrefix "expect " (trim comment)
  case reads expectText of
    [(value, "")] -> Just value
    _ -> Nothing

isCommentPrefixOf :: String -> String -> Bool
isCommentPrefixOf prefix text = take (length prefix) text == prefix

trim :: String -> String
trim = reverse . dropWhile (`elem` [' ', '\t', '\r']) . reverse . dropWhile (`elem` [' ', '\t', '\r'])
