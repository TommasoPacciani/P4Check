{-# LANGUAGE GHC2021 #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Use camelCase" #-}
-- | DRAFT: parser updated to produce the pervasively-Located surface AST.
-- Every node of the primary sorts is wrapped via 'located'; declarations are
-- wrapped at their collection sites; the expression operator tables thread
-- 'Located Expression' (via 'lift2').
module Surface.Parser (
  -- Main entry point
  parseP4File,
  -- Pure parser (for already-preprocessed text)
  program, parse,
  -- Re-exports
  Parser, ErrorWithLabel(..),
  -- Lexer utilities
  s, sc, lexeme, iDENTIFIER, iNTEGER, (<?>),
  -- Expression parser
  expressionNoLogical, typeRef,
  -- Internal parsers for targeted parser regression tests
  blockStatement, statement, parserLocalElement
) where

import Control.Monad.Combinators.Expr
import Data.Char (digitToInt, isAlphaNum)
import Data.List (nub)
import Data.Maybe (catMaybes, isNothing)
import Numeric (readHex, readOct)
import Text.Read (readMaybe)
import Data.Either (lefts, rights)
import qualified Data.Set as Set
import Text.Megaparsec hiding (State, Token, label, (<?>), parse)
import qualified Text.Megaparsec as P
import Text.Megaparsec.Char
import qualified Text.Megaparsec.Char.Lexer as L
import Text.Megaparsec.Internal (ParsecT(..))
import Surface.Ast
import Surface.Preprocessor (preprocess)


data ErrorWithLabel = ErrorWithLabel String (ParseError String ErrorWithLabel)
  deriving (Eq, Ord)


instance ShowErrorComponent ErrorWithLabel where
  showErrorComponent (ErrorWithLabel l e) =
    "while parsing " <> l <> ",\n" <> parseErrorTextPretty e

instance Show ErrorWithLabel where
  show (ErrorWithLabel l e) = "while parsing " <> l <> ",\n" <> parseErrorPretty e

deriving instance Ord (ParseError String ErrorWithLabel)

type Parser = Parsec ErrorWithLabel String

label :: String -> Parser p -> Parser p
label l p = ParsecT $ \parserState cok cerr eeok eerr ->
  let addLabel e = FancyError (errorOffset e) .
        Set.singleton . ErrorCustom $ ErrorWithLabel l e
  in unParser (P.label l p) parserState cok (cerr . addLabel) eeok eerr

infix 0 <?>
(<?>) :: Parser p -> String -> Parser p
(<?>) = flip label

-- | Main entry point: preprocess then parse
parseP4File :: [(String, Maybe String)] -> [FilePath] -> FilePath -> IO (Either String Program)
parseP4File predefinedMacros includePaths filePath = do
  ppResult <- preprocess predefinedMacros includePaths filePath
  case ppResult of
    Left err -> return $ Left err
    Right preprocessed -> case P.parse program filePath preprocessed of
      Left err -> return $ Left $ errorBundlePretty err
      Right prog -> return $ Right prog

-- | Wrapper for Text.Megaparsec.parse
parse :: Parser a -> String -> String -> Either (ParseErrorBundle String ErrorWithLabel) a
parse = P.parse

--------------------------------------------------------------------------------
-- Pure P4 Parser
--------------------------------------------------------------------------------

sc :: Parser ()
sc = L.space space1 (L.skipLineComment  "//") (L.skipBlockComment ( "/*") ( "*/"))

lexeme :: Parser a -> Parser a
lexeme = L.lexeme sc

symbol :: String -> Parser String
symbol tok = lexeme . try $ string tok <* tokenBoundary tok

s' :: String -> Parser (a -> a)
s' str = symbol str *> pure id

s :: String -> Parser String
s = symbol

-- | Capture the source position before parsing @p@ and wrap the result.
located :: Parser a -> Parser (Located a)
located p = Located <$> getSourcePos <*> p

-- | Lift a binary node constructor (taking already-located operands) to operate
-- on 'Located Expression', attaching the left operand's position to the result.
lift2 :: (Located Expression -> Located Expression -> Expression)
      -> Located Expression -> Located Expression -> Located Expression
lift2 f l r = Located (locPos l) (f l r)


program :: Parser Program
program = sc *> (many declOrSemi >>= buildProgram) <* eof <?> "p4program"
  where
    buildProgram items =
      let ms      = catMaybes items
          markers = lefts ms
          unique lbl xs = case nub xs of
            []  -> pure Nothing
            [x] -> pure (Just x)
            xs' -> fail ("conflicting " ++ lbl ++ " markers: " ++ show xs')
      in Program <$> unique "$arch"   (lefts markers)
                 <*> unique "$target" (rights markers)
                 <*> pure (rights ms)
    declOrSemi = (Just <$> try declarationL) <|> (Nothing <$ symbol ";")
    declarationL = do
      pos <- getSourcePos
      e <- declaration
      pure (fmap (Located pos) e)

declaration :: Parser (Either (Either Architecture Target) Declaration)
declaration =
  (choice [
    try $ archMarker
    , try $ targetMarker
    , try $ Right <$> constantDeclaration
    , try $ Right <$> actionDeclaration
    , try $ Right <$> (ControlDeclaration <$> controlTypeDeclaration <*> optConstructorParameters <*> (s "{" *> controlLocalDeclarations) <*> (s "apply" *> (controlBody <* s "}")))
    , try $ Right <$> ((ParserDeclaration
            <$> parserTypeDeclaration
            <*> optConstructorParameters <* symbol "{"
            <*> many parserLocalElement
            <*> parserStates <* symbol "}") <?> "pParserDeclaration")
    , try $ Right <$> (Declaration_TypeDeclaration <$> typeDeclaration)
    , try $ Right <$> instantiation
    , Right <$> (ErrorDeclaration <$> (s "error" *> s "{" *> sepBy name (s ",") <* s "}"))
    , Right <$> (MatchKindDeclaration <$> (s "match_kind" *> s "{" *> sepEndBy name (s ",") <* s "}"))
    , try $ Right <$> externDeclaration
    , try $ Right <$> functionDeclaration
    ]
    ) <?> "declaration"
  where
    archMarker = symbol "$arch" *> choice
      [ Left (Left V1Model) <$ symbol "v1model.p4"
      , Left (Left PSA) <$ symbol "psa.p4"
      , Left (Left PNA) <$ symbol "pna.p4"
      , Left (Left UBPF) <$ symbol "ubpf_model.p4"
      , Left (Left EBPF) <$ symbol "ebpf_model.p4"
      , Left (Left XDP) <$ symbol "xdp_model.p4"
      , Left (Left TNA) <$ symbol "tna.p4"
      , Left (Left T2NA) <$ symbol "t2na.p4"
      ]
    targetMarker = symbol "$target" *> choice
      [ Left (Right Bmv2) <$ symbol "bmv2"
      , Left (Right PsaBmv2) <$ symbol "psa_bmv2"
      , Left (Right PsaDpdk) <$ symbol "psa_dpdk"
      , Left (Right PnaBmv2) <$ symbol "pna_bmv2"
      , Left (Right PnaDpdk) <$ symbol "pna_dpdk"
      , Left (Right PnaTc) <$ symbol "pna_tc"
      , Left (Right EbpfKernel) <$ symbol "ebpf_kernel"
      , Left (Right Ubpf) <$ symbol "ubpf"
      , Left (Right Xdp) <$ symbol "xdp"
      ]

controlBody :: Parser BlockStatement
controlBody = blockStatement

controlLocalDeclarations :: Parser ControlLocalDeclarations
controlLocalDeclarations = many (located controlLocalDeclaration)


name :: Parser Name
name = iDENTIFIER <?> "name"

nonTableKwName :: Parser Name
nonTableKwName = name

optAnnotations :: Parser Annotations
optAnnotations = many annotation <?> "optAnnotations"

controlTypeDeclaration :: Parser ControlTypeDeclaration
controlTypeDeclaration = ControlTypeDeclaration
  <$> optAnnotations <*> (symbol "control" *> name)
  <*> (optTypeParameters <* symbol "(") <*> (parameterList <* symbol ")")
  <?> "controlTypeDeclaration"

packageTypeDeclaration :: Parser TypeDeclaration
packageTypeDeclaration = PackageTypeDeclaration
  <$> optAnnotations <*> (symbol "package" *> name)
  <*> (optTypeParameters <* symbol "(") <*> (parameterList <* symbol ")")
  <?> "packageTypeDeclaration"

controlLocalDeclaration :: Parser Declaration
controlLocalDeclaration =
  choice [
    try $ instantiation
    , try $ constantDeclaration
    , try $ actionDeclaration
    , try $ tableDeclaration
    , variableDeclaration
    ] <?> "controlLocalDeclaration"

annotation :: Parser Annotation
annotation = symbol "@" *> (annWithLine >>= uncurry body) <?> "annotation"
  where
    annWithLine = do
      annLine <- unPos . sourceLine <$> getSourcePos
      n <- name
      pure (annLine, n)
    -- A known annotation: once its name is read we COMMIT to its typed body, so a
    -- malformed body of a known annotation is a parse error (no fall-through).
    -- Any other name is the inert passthrough 'AnnOther' (unmodeled standard
    -- annotations like @noWarn/@deprecated, and target pragmas).
    body annLine n = case n of
      "optional"      -> pure AnnOptional
      "hidden"        -> pure AnnHidden
      "pure"          -> pure AnnPure
      "noSideEffects" -> pure AnnNoSideEffects
      "atomic"        -> pure AnnAtomic
      "tableonly"     -> pure AnnTableOnly
      "defaultonly"   -> pure AnnDefaultOnly
      "name"          -> AnnName        <$> parenString
      "globalname"    -> AnnGlobalName  <$> parenString
      "priority"      -> AnnPriority    <$> parens expression
      "weight"        -> AnnWeight      <$> parens expression
      "field_list"    -> AnnFieldList   <$> parens expressionList
      "synchronous"   -> AnnSynchronous <$> parens expressionList
      "match"         -> AnnMatch       <$> parens name
      _               -> AnnOther n     <$> otherBody annLine n
    parens p    = symbol "(" *> p <* symbol ")"
    parenString = parens stringLiteral
    -- An unmodeled annotation's body captured as raw tokens: a parenthesized
    -- group, or a line-terminated token sequence (for @pragma forms), or nothing.
    otherBody annLine annName = choice
      [ symbol "(" *> annotationBody <* symbol ")"
      , symbol "[" *> manyTill annotationToken (symbol "]")   -- structured: @x[ exprList | kvList ]
      , unparenBody ]
      where
        unparenBody
          | annName /= "pragma" = pure []
          | otherwise = do
              curLine <- unPos . sourceLine <$> getSourcePos
              if curLine /= annLine
                then pure []
                else do
                  rest <- takeWhileP Nothing (/= '\n')
                  sc
                  let trimmed = dropWhile (\c -> c == ' ' || c == '\t') rest
                  pure $ if null trimmed then [] else [ATKeyword trimmed]

-- Parse annotation body - a sequence of tokens including nested parentheses
annotationBody :: Parser [AnnotationToken]
annotationBody = many annotationToken

annotationToken :: Parser AnnotationToken
annotationToken = choice
    [ ATParen <$> (symbol "(" *> annotationBody <* symbol ")")
    , ATInteger <$> iNTEGER
    , ATString <$> stringLiteral
    , ATOperator <$> annotationOperator
    , ATKeyword <$> iDENTIFIER
    , ATKeyword . (:[]) <$> lexeme (satisfy (\c -> c /= '(' && c /= ')'))
    ] <?> "annotationToken"
  where
    annotationOperator = choice $ map symbol
        [ "&&&", "..", "<<", "&&", "||", "==", "!=", ">=", "<="
        , "++", "+", "|+|", "-", "|-|", "*", "/", "%", "|", "&"
        , "^", "~", "[", "]", "{", "}", "<", ">", "!", ":", ","
        , "?", ".", "=", ";", "@"
        ]

parameter :: Parser Parameter
parameter =
    choice [
    try $ Parameter <$> optAnnotations <*> direction <*> locatedTypeRef <*> name <* symbol "=" <*> (Just <$> expression)
    , Parameter <$> optAnnotations <*> direction <*> locatedTypeRef <*> name <*> pure Nothing
    ] <?> "parameter"
parameterList :: Parser ParameterList
parameterList = parseCommaList (located parameter)

direction :: Parser (Maybe Direction)
direction = optional ( choice [
            try $ s'"inout" <*> pure InOut
            , s'"in" <*> pure In
            , s'"out" <*> pure Out
            ] ) <?> "direction"

instantiation :: Parser Declaration
instantiation = Instantiation <$> optAnnotations <*> locatedTypeRef <*> (s"(" *> argumentList <* s")") <*> name <*> optional (s "=" *> objInitializer) <* s ";" <?> "instantiation"

objInitializer :: Parser ObjectInitializer
objInitializer = between (symbol "{") (symbol "}") (many (located objDeclaration)) <?> "objectInitializer"

-- objDeclaration = functionDeclaration | instantiation
objDeclaration :: Parser Declaration
objDeclaration = choice [
    try functionDeclaration
    , instantiation
    ] <?> "objDeclaration"

-- functionDeclaration = [annotations] functionPrototype blockStatement
-- functionPrototype = typeOrVoid name optTypeParameters "(" parameterList ")"
functionDeclaration :: Parser Declaration
functionDeclaration = FunctionDeclaration
    <$> optAnnotations <*> locatedTypeOrVoid <*> name
    <*> optTypeParameters <*> (symbol "(" *> parameterList <* symbol ")")
    <*> blockStatement
    <?> "functionDeclaration"

-- typeOrVoid = typeRef | VOID
typeOrVoid :: Parser TypeRef
typeOrVoid = (BaseType VoidType <$ symbol "void") <|> typeRef <?> "typeOrVoid"

optConstructorParameters :: Parser OptConstructorParameters
optConstructorParameters =
    try (symbol "(" *> parameterList <* symbol ")") <|> pure [] <?> "optConstructorParameters"
{- /**************************** PARSER ******************************/ -}
parserLocalElement :: Parser ParserLocalElement
parserLocalElement = located (
  (choice [
        try $ constantDeclaration
    , try $ valueSetDeclaration
    , try $ instantiation
    , try $ variableDeclaration

    ]
    ) <?> "parserLocalElement")

parserTypeDeclaration :: Parser ParserTypeDeclaration
parserTypeDeclaration =
  (
   ParserTypeDeclaration <$> optAnnotations <*> ((symbol "parser" ) *> name) <*> (optTypeParameters <* (symbol "(" )) <*> (parameterList <* (symbol ")" ))
    ) <?> "parserTypeDeclaration"

parserStates :: Parser ParserStates
parserStates = (some (ParserState
  <$> optAnnotations <*> getSourcePos <*> (s "state" *> name) <* s "{"
  <*> parserStatements <*> (option EmptyTransition transitionStatement <* s "}")
  <?> "parserState")) <?> "parserStates"

parserStatements :: Parser ParserStatements
parserStatements = catMaybes <$> many (Nothing <$ symbol ";" <|> Just <$> parserStatement) <?> "parserStatements"

parserStatement :: Parser ParserStatement
parserStatement = choice [
    try $ ParserStatement <$> (Located <$> getSourcePos <*> conditionalStatement)
    , try $ ParserStatement <$> (Located <$> getSourcePos <*> assignmentOrMethodCallStatement)
    , try $ ParserStatement <$> located (Block <$> blockStatement)
    , try $ DeclarationInsideParser <$> located variableDeclaration
    , DeclarationInsideParser <$> located constantDeclaration
    ] <?> "parserStatement"

assignmentOrMethodCallStatement :: Parser Statement
assignmentOrMethodCallStatement =
  assignmentOrMethodCallStatementWithoutSemicolon <* s ";"
    <?> "assignmentOrMethodCallStatement"

assignmentOrMethodCallStatementWithoutSemicolon :: Parser Statement
assignmentOrMethodCallStatementWithoutSemicolon =
    choice
      [ try genericDirectApply
      , try $ Assign <$> postfixExpression <*> (s "=" *> expression)
      , try $ LiftExpression <$> assignWithOperation
      , LiftExpression <$> expression
      ]
    <?> "assignmentOrMethodCallStatementWithoutSemicolon"

-- | A generic direct type invocation @T<targs>.apply(args)@ (§sec-direct-invocation,
-- grammar @directApplication@ second production). A specialized type name is not
-- a general expression, so the ordinary postfix parser cannot produce it; it is
-- recognized here and carried as a 'SpecializedName' receiver, which
-- 'desugarDirectInvocations' rewrites into a synthetic specialized instantiation.
-- The exact @name "<" typeArgumentList ">" "." apply "("@ shape (at least one
-- type argument, the @apply@ member, an open paren) is required, so the @try@
-- never shadows a relational expression such as @a < b@.
genericDirectApply :: Parser Statement
genericDirectApply = do
  pos   <- getSourcePos
  ident <- prefixedNonTypeName
  targs <- between (symbol "<") (symbol ">") (locatedTypeArgument `sepBy1` symbol ",")
  _     <- memberAccessDot
  mpos  <- getSourcePos
  _     <- s "apply"
  args  <- between (symbol "(") (symbol ")") (argument `sepBy` symbol ",")
  let recv   = Located pos (SpecializedName ident targs)
      member = Located mpos (NameUsage (NameRef False "apply"))
      callee = Located pos (BinaryOperation Member recv member)
  pure (LiftExpression (Located pos (Call callee [] args)))

transitionStatement :: Parser TransitionStatement
transitionStatement = (choice [
    try $ SelectTransition <$> getSourcePos <* symbol "transition" <* symbol "select" <* symbol "(" <*> expressionList <* symbol ")" <* symbol "{" <*> many selectCase <* symbol "}"
    , SingleTransition <$> getSourcePos <* symbol "transition" <*> name <* symbol ";"

    -- , EmptyTransition
    ]) <?> "transitionStatement"

selectCase :: Parser ParserSelectCase
selectCase = do
  loc <- getSourcePos
  (matchExprs, targetState) <- choice
    [ try $ (,) <$> (symbol "(" *> simpleExpressionList <* symbol ")" <* symbol ":") <*> name <* symbol ";"
    , (,) <$> ((:[]) <$> (simpleKeysetExpression <* symbol ":")) <*> name <* symbol ";"
    -- (,) <$> pure [] <*> name
    ] <?> "selectCase"
  return (loc, matchExprs, targetState)

-- | simpleKeysetExpression handles expression with optional &&& or .. suffix
simpleKeysetExpression :: Parser (Located Expression)
simpleKeysetExpression = choice [
    try $ located $ do
      e1 <- expression
      _ <- symbol "&&&"
      e2 <- expression
      return $ Mask e1 e2
    , try $ located $ do
      e1 <- expression
      _ <- symbol ".."
      e2 <- expression
      return $ Range e1 e2
    , located (Default <$ symbol "default")
    , located (DontCare <$ symbol "_")
    , expression
    ] <?> "simpleKeysetExpression"

-- | simpleExpressionList parses comma-separated simpleKeysetExpressions
simpleExpressionList :: Parser [Located Expression]
simpleExpressionList = simpleKeysetExpression `sepBy1` symbol ","
valueSetDeclaration :: Parser Declaration
valueSetDeclaration = ValueSetDeclaration
  <$> optAnnotations
  <*> (s"value_set" *> s"<" *> locatedTypeRef <* s">")
  <*> between (s"(") (s")") expression
  <*> name <* s";"
  <?> "valueSetDeclaration"


{- /**************************** CONTROL ******************************/ -}
{- /**************************** EXTERN ******************************/ -}

-- externDeclaration
--   : optAnnotations EXTERN nonTypeName optTypeParameters '{' methodPrototypes '}'
--   | optAnnotations EXTERN functionPrototype ';'
--   | optAnnotations EXTERN name ';'
externDeclaration :: Parser Declaration
externDeclaration = do
    anns <- optAnnotations
    _    <- symbol "extern"
    choice
      [ try (ExternFunctionDeclaration anns <$> (functionPrototype <* symbol ";"))
      , try (ExternObjectDeclaration anns
               <$> name <*> optTypeParameters
               <*> (symbol "{" *> many (located methodPrototype) <* symbol "}"))
      , ExternForwardDeclaration anns <$> (name <* symbol ";")
      ] <?> "externDeclaration"

-- functionPrototype = typeOrVoid name optTypeParameters '(' parameterList ')'
functionPrototype :: Parser FunctionPrototype
functionPrototype = FunctionPrototype
    <$> locatedTypeOrVoid <*> name <*> optTypeParameters
    <*> (symbol "(" *> parameterList <* symbol ")")
    <?> "functionPrototype"

-- methodPrototype
--   : optAnnotations functionPrototype ';'                       -- method
--   | optAnnotations ABSTRACT functionPrototype ';'              -- abstract method
--   | optAnnotations TYPE_IDENTIFIER '(' parameterList ')' ';'   -- constructor
-- A constructor is the prototype that has no return type (name directly followed
-- by '('); a method has a return type before its name. They are told apart
-- structurally here (the lexer has no TYPE_IDENTIFIER feedback).
methodPrototype :: Parser MethodPrototype
methodPrototype = do
    anns <- optAnnotations
    choice
      [ AbstractMethod anns <$> (symbol "abstract" *> functionPrototype <* symbol ";")
      , try (Method anns <$> (functionPrototype <* symbol ";"))
      , Constructor anns <$> name <*> (symbol "(" *> parameterList <* symbol ")") <* symbol ";"
      ] <?> "methodPrototype"

{- /**************************** TYPES ******************************/ -}
argumentList :: Parser [Argument]
argumentList = parseCommaList argument

typeRef :: Parser TypeRef
typeRef = do
    pos <- getSourcePos
    baseTypeRef <- choice [
        P4ListType <$> (s"list" *> s"<" *> locatedTypeRef <* s">") <?> "p4ListType"
        , TupleType <$> (s"tuple" *> s"<" *> (locatedTypeRef `sepBy` symbol ",") <* s">") <?> "tupleType"
        , BaseType <$> baseType
        , do
            ident <- prefixedNonTypeName
            mArgs <- optional $ between (symbol "<") (symbol ">") (locatedTypeArgument `sepBy` symbol ",")
            pure $ maybe (TypeName ident) (SpecializedType ident) mArgs
        ] <?> "typeRef_base"

    -- Apply postfix operations (like array indexing)
    -- TODO FIX overkill
    suffixes <- many (try $ symbol "[" *> expression <* symbol "]")
    return (foldl (\acc idx -> HeaderStack (Located pos acc) idx) baseTypeRef suffixes)
    <?> "typeRef"

-- | Located variants used at every type-occurrence site.
locatedTypeRef :: Parser (Located TypeRef)
locatedTypeRef = located typeRef

locatedTypeArgument :: Parser (Located TypeArgument)
locatedTypeArgument = located typeArgument

locatedTypeOrVoid :: Parser (Located TypeRef)
locatedTypeOrVoid = located typeOrVoid

typeArgument :: Parser TypeRef
typeArgument = typeRef

-- | A type-size (bit/int/varbit width) expression. It excludes relational
-- operators so the closing @>@ of @bit< ... >@ is never consumed as a
-- comparison; arithmetic, shift and bitwise width expressions (@bit<2+2>@,
-- @bit<b^3>@) are supported.
typeSizeExpression :: Parser (Located Expression)
typeSizeExpression = makeExprParser prefixExpression ops
  where
    b = BinaryOperation
    ops =
      [ [ binary "*" (b Times), binary "/" (b Div), binary "%" (b Mod) ]
      , [ binary "|+|" (b SatPlus), binary "|-|" (b SatMinus)
        , additiveOp '+' "+:" (b Plus), additiveOp '-' ":" (b Minus) ]
      , [ binary "<<" (b ShiftLeft) ]
      , [ singleCharOp '&' '&' (b BAnd) ]
      , [ binary "^" (b BXor) ]
      , [ singleCharOp '|' '|' (b BOr) ]
      ]

baseType :: Parser BaseType
baseType =
  (choice [
     try $ Varbit <$> (((symbol "varbit" ) *> (symbol "<" )) *> typeSizeExpression) <* ((symbol ">" ))
    , try $ Int <$> (((symbol "int" ) *> (symbol "<" )) *> typeSizeExpression) <* ((symbol ">" ))
    , try $ Bit <$> (((symbol "bit" ) *> (symbol "<" )) *> typeSizeExpression) <* ((symbol ">" ))
    -- bit without width defaults to bit<1>
    , try $ (\pos -> Bit (Located pos (p4IntLiteral 1))) <$> getSourcePos <* symbol "bit"
    -- int without width is arbitrary-precision compile-time integer
    , InfInt <$ symbol "int"
    , BoolType <$ symbol "bool"
    ]
    ) <?> "baseType"



typeDeclaration :: Parser TypeDeclaration
typeDeclaration =
  (choice [
     try $ derivedTypeDeclaration
    , try $ TypeDeclaration_ControlTypeDeclaration <$> controlTypeDeclaration <* symbol ";"
    , try $ TypeDeclaration_ParserTypeDeclaration <$> parserTypeDeclaration <* symbol ";"
    , try $ packageTypeDeclaration <* symbol ";"
    , try $ TypedefDeclaration <$> (optAnnotations <* (symbol "typedef" <|> symbol "type")) <*> locatedTypeRef <*> name <* (symbol ";" )
    , TypedefDeclaration_nested_derivedTypeDeclaration
        <$> (optAnnotations *> (symbol "typedef" <|> symbol "type") *> derivedTypeDeclaration)
        <*> name <* (symbol ";" )
    ]
    ) <?> "typeDeclaration"

derivedTypeDeclaration :: Parser TypeDeclaration
derivedTypeDeclaration = choice
    [ try $ declWithBody "header_union" HeaderUnionDeclaration
    , try $ declWithBody "header" HeaderTypeDeclaration
    , declWithBody "struct" StructTypeDeclaration
    , enumDeclaration
    ] <?> "derivedTypeDeclaration"
  where
    declWithBody kw ctor = ctor
      <$> optAnnotations <*> (symbol kw *> name)
      <*> (optTypeParameters <* symbol "{") <*> (structFieldList <* symbol "}")

-- | Parse enum declaration: enum [baseType] name { member [= value], ... }
-- Handles both plain enums (enum Name { A, B }) and serializable enums
-- (enum bit<16> Name { A = 0x0800, B = 0x0806 }).
enumDeclaration :: Parser TypeDeclaration
enumDeclaration = do
  annots  <- optAnnotations
  _       <- symbol "enum"
  mType   <- optional (try (located typeRef <* lookAhead name))
  eName   <- name
  members <- symbol "{" *> (enumMember `sepEndBy1` symbol ",") <* symbol "}"
  return $ EnumDeclaration annots mType eName members
  <?> "enumDeclaration"

enumMember :: Parser (Name, Maybe (Located Expression))
enumMember = (,) <$> name <*> optional (symbol "=" *> expression)

structFieldList :: Parser StructFieldList
structFieldList = many (located structField) <?> "structFieldList"
structField :: Parser StructField
structField =
  (StructField <$> optAnnotations <*> locatedTypeRef <*> name <* symbol ";") <?> "structField"


optTypeParameters :: Parser OptTypeParameters
optTypeParameters =
  option [] (symbol "<" *> (name `sepBy1` symbol ",") <* symbol ">")
  <?> "optTypeParameters"
{- /**************************** Variables ******************************/ -}
variableDeclaration :: Parser Declaration
variableDeclaration =
    (
     try $ VariableDeclaration <$> optAnnotations <*> locatedTypeRef <*> name <*> (optInitializer <* (symbol ";" ))
    ) <?> "variableDeclaration"

variableDeclarationWithoutSemicolon :: Parser ForInitStatement
variableDeclarationWithoutSemicolon =
  ForInitVar <$> optAnnotations <*> locatedTypeRef <*> name <*> optInitializer
  <?> "variableDeclarationWithoutSemicolon"

constantDeclaration :: Parser Declaration
constantDeclaration =
  ( ConstantDeclaration <$> optAnnotations <*> ((symbol "const" ) *> locatedTypeRef) <*> (name <* (symbol "=" )) <*> (initializer <* (symbol ";" ))
    ) <?> "constantDeclaration"

optInitializer :: Parser OptInitializer
optInitializer = optional (symbol "=" *> expression) <?> "optInitializer"

initializer :: Parser (Located Expression)
initializer =  expression <?> "initializer"


tableDeclaration :: Parser Declaration
tableDeclaration = do
  annots <- optAnnotations
  _ <- symbol "table"
  tableName <- name
  _ <- symbol "{"
  (keys, actions, entries, inits) <- tablePropertyList
  _ <- symbol "}"
  return $ TableDeclaration annots tableName keys actions entries inits
tablePropertyList :: Parser ([KeyElement], [ActionRef], EntriesList, [TableInitializer])
tablePropertyList = parseProperties ([], [], EntriesList [] False [], []) where
  parseProperties acc@(keys, actions, entries, inits) = choice [
    do {
      _ <- s"key" <* s"=" <* s"{";
      ks  <-  many $ KeyElement <$> (expression <* s ":") <*> name  <*> (optAnnotations <* s ";");
      _ <- s"}";
      -- k <- KeyElement <$> (expression <* s ":") <*> name <*> (optAnnotations <* s ";")
      parseProperties (keys ++ ks, actions, entries, inits)
    },
      --  parseProperties (keys ++ [k], actions, entries, inits),
    do {
      _ <- s"actions" <* s"=" <* s"{";
      as <- many (actionRef <* s";");
      _ <- s"}";

      -- a <- actionRef
      --  parseProperties (keys, actions ++ [a], entries, inits),
      parseProperties (keys, actions ++ as, entries, inits)
    },
    do { try $  do
        a <- optAnnotations
        isConst <- optCONST
        _ <- s"entries" <* s"=" <* s"{";
        es <- many (entry isConst);
        _ <- s"}";
        let entriesList = EntriesList a isConst es
        parseProperties (keys, actions, entriesList, inits) <?> "entries"

        -- parseProperties (keys, actions, entries ++ es, inits) <?> "entries"
    },
      -- e <- entry
      --  parseProperties (keys, actions, entries ++ [e], inits),
    do {
      i <- tableInitializer;
      parseProperties (keys, actions, entries, inits ++ [i])
    },
    return acc
    ] <?> "parseProperties"

actionRef :: Parser ActionRef
actionRef = do
  pos <- getSourcePos
  ActionRef
    <$> optAnnotations
    <*> prefixedNonTypeName
    <*> option [] (between (symbol "(") (symbol ")") argumentList)
    <*> pure pos
    <?> "actionRef"

tableInitializer :: Parser TableInitializer
tableInitializer = TableInitializer <$> optAnnotations <*> optCONST <*> (nonTableKwName <* s"=") <*> (expression <* s";")

-- -- This bool is needed for when the whole list of entries is declared as const
entry :: Bool -> Parser Entry
entry b = Entry
  <$> (optCONST' b)
  <*> (optional entryPriority)
  <*> (keysetExpression <* s":")
  <*> actionRef
  <*> (optAnnotations <* s";")
  <?> "entry"

-- | keysetExpression handles both simple expressions and tuples: (e1, e2, e3)
-- In P4 grammar, tuple keyset expressions use parentheses, different from
-- general tuple expressions which use braces {e1, e2}.
-- Also supports mask (&&&) and range (..) operators.
keysetExpression :: Parser (Located Expression)
keysetExpression = try tupleKeysetExpression <|> simpleKeysetExpression
  where
    tupleKeysetExpression = do
      pos <- getSourcePos
      _ <- symbol "("
      exprs <- sepBy1 simpleKeysetExpression (symbol ",")
      _ <- symbol ")"
      case exprs of
        [e] -> return e  -- Single element, just return the expression
        es -> return $ Located pos (Tuple es)  -- Multiple elements, wrap in Tuple
optCONST' :: Bool -> Parser IsConstant
optCONST' b = (symbol "const" *> pure True) <|> pure b <?> "optCONST"

optCONST :: Parser IsConstant
optCONST = (symbol "const" *> pure True) <|> pure False <?> "optCONST"

entryPriority :: Parser (Located EntryPriority)
entryPriority = (s "priority" *> s"=" *> expression <* s ":") <?> "entryPriority"

prefixedNonTypeName :: Parser NameRef
prefixedNonTypeName =
  choice
    [ try $ NameRef True <$> (memberAccessDot *> name)
    , NameRef False <$> name
    ] <?> "prefixedNonTypeName"

actionDeclaration :: Parser Declaration
actionDeclaration = ActionDeclaration <$> optAnnotations <*> ((s "action" ) *> name) <*> (s "(" *> (parameterList <* s ")")) <*> blockStatement <?> "actionDeclaration"

blockStatement :: Parser BlockStatement
blockStatement = BlockStatement <$> optAnnotations  <*>
  (s "{" *> statOrDeclList <* s "}") <?> "blockStatement"

statOrDeclList :: Parser [Located Declaration]
statOrDeclList = catMaybes <$> many (choice [
    Just <$> try (located variableDeclaration)
    , Just <$> try (located constantDeclaration)
    , Just <$> located (LiftStatement <$> locatedStatement)
    , Nothing <$ symbol ";"  -- empty statement
  ]) <?> "statOrDeclList"

-- | Parse a statement with source location
locatedStatement :: Parser (Located Statement)
locatedStatement = do
  pos <- getSourcePos
  stmt <- statement
  return $ Located pos stmt
statement :: Parser Statement
statement = choice [
  try forStatement
  , s "exit" *> s ";" *> pure Exit
  , s "break" *> s ";" *> pure Break
  , s "continue" *> s ";" *> pure Continue
  , s "return" *> (Return <$> optional (try expression)) <* s ";"
  , try assignmentOrMethodCallStatement
  , conditionalStatement
  , Switch
      <$> (s "switch" *> s "(" *> expression <* s ")")
      <*> (s "{" *> many (SwitchCase <$> (expression <* s ":") <*> optional blockStatement) <* s "}")
  , Block <$> blockStatement
  ] <?> "statement"

conditionalStatement :: Parser Statement
conditionalStatement = If
  <$> (s "if" *> s "(" *> expression <* s ")")
  <*> locatedStatement
  <*> optional (s "else" *> locatedStatement)
  <?> "conditionalStatement"

forStatement :: Parser Statement
forStatement = For <$> choice
  [ try classicForStatement
  , try annotatedForInStatement
  , forInStatement
  ] <?> "forStatement"
  where
    classicForStatement = do
      annots <- optAnnotations
      _ <- s "for"
      _ <- s "("
      initStmts <- forInitStatements
      _ <- s ";"
      cond <- expression
      _ <- s ";"
      updateStmts <- forUpdateStatements
      _ <- s ")"
      body <- locatedStatement
      return $ ForStatement annots initStmts cond updateStmts body

    forInStatement = do
      annots <- optAnnotations
      _ <- s "for"
      _ <- s "("
      iterType <- locatedTypeRef
      iterName <- name
      _ <- s "in"
      collection <- forCollectionExpr
      _ <- s ")"
      body <- locatedStatement
      return $ ForInStatement annots [] iterType iterName collection body

    annotatedForInStatement = do
      annots <- optAnnotations
      _ <- s "for"
      _ <- s "("
      iterAnnots <- some annotation
      iterType <- locatedTypeRef
      iterName <- name
      _ <- s "in"
      collection <- forCollectionExpr
      _ <- s ")"
      body <- locatedStatement
      return $ ForInStatement annots iterAnnots iterType iterName collection body

forInitStatements :: Parser ForInitStatements
forInitStatements = forInitStatement `sepBy` s "," <?> "forInitStatements"

forInitStatement :: Parser ForInitStatement
forInitStatement = choice
  [ try variableDeclarationWithoutSemicolon
  , ForInitStmt <$> located assignmentOrMethodCallStatementWithoutSemicolon
  ] <?> "forInitStatement"

forUpdateStatements :: Parser ForUpdateStatements
forUpdateStatements = forUpdateStatement `sepBy` s "," <?> "forUpdateStatements"

forUpdateStatement :: Parser ForUpdateStatement
forUpdateStatement =
  ForUpdateStmt <$> located assignmentOrMethodCallStatementWithoutSemicolon
  <?> "forUpdateStatement"

forCollectionExpr :: Parser ForCollectionExpr
forCollectionExpr = choice
  [ try $ ForCollectionRange <$> expression <* s ".." <*> expression
  , ForCollectionExpr <$> expression
  ] <?> "forCollectionExpr"

{- /**************************** Expressions ******************************/ -}

expressionList :: Parser ExpressionList
expressionList = parseCommaList expression

parseCommaList :: Parser a -> Parser [a]
parseCommaList f =
  choice
      [
      try $ do
          expr <- f
          rest <- many ((symbol ",") *> f)
          return (expr : rest)
      , try $  (:[]) <$> f
      , pure []
      ]

expression :: Parser (Located Expression)
expression = do
  cond <- binaryExpression
  option cond $ do
    _ <- symbol "?"
    thenExpr <- binaryExpression
    _ <- symbol ":"
    falseExpr <- expression  -- Right-associative recursion
    return $ Located (locPos cond) (Ternary cond thenExpr falseExpr)
  where
    binaryExpression = makeExprParser prefixExpression binaryOperators

assignWithOperation :: Parser (Located Expression)
assignWithOperation = do
  lhs <- postfixExpression
  op <- assignmentOperator
  rhs <- expression
  return $ Located (locPos lhs) (AssignWithOperation op lhs rhs)

assignmentOperator :: Parser BinaryOperation
assignmentOperator = choice
  [ ShiftLeft <$ symbol "<<="
  , ShiftRight <$ symbol ">>="
  , SatPlus <$ symbol "|+|="
  , SatMinus <$ symbol "|-|="
  , Plus <$ symbol "+="
  , Minus <$ symbol "-="
  , Times <$ symbol "*="
  , Div <$ symbol "/="
  , Mod <$ symbol "%="
  , BAnd <$ symbol "&="
  , BXor <$ symbol "^="
  , BOr <$ symbol "|="
  ] <?> "assignmentOperator"

binary :: String -> (Located Expression -> Located Expression -> Expression) -> Control.Monad.Combinators.Expr.Operator Parser (Located Expression)
binary  operatorName f = Control.Monad.Combinators.Expr.InfixL  (lift2 f <$ symbol ( operatorName))

binaryOperators :: [[Control.Monad.Combinators.Expr.Operator Parser (Located Expression)]]
binaryOperators =
  [ [ binary "*"  (b Times)                       -- Multiplicative
    , binary "/"  (b Div )
    , binary "%"  (b Mod ) ]
  , [ binary "|+|" (b SatPlus)                    -- Saturating additive (must be before + and -)
    , binary "|-|" (b SatMinus)
    , additiveOp '+' "+:" (b Plus)               -- Additive (not ++ and not the +: slice op)
    , additiveOp '-' ":"  (b Minus) ]            -- Additive (not the -: slice op)
  , [ binary "++" (b Concat) ]                    -- Concatenation
  , [ binary "<<" (b ShiftLeft)                   -- Shifts
    , binary ">>" (b ShiftRight) ]
  , [ singleCharOp '&' '&' (b BAnd) ]             -- Bitwise AND (not &&)
  , [ binary "^"  (b BXor) ]                      -- Bitwise XOR
  , [ singleCharOp '|' '|' (b BOr ) ]             -- Bitwise OR (not ||)
  , [ binary ">=" (b GEQ )          -- Comparisons
    , binary "<=" (b LEQ )
    , binary ">" (b GE )
    , binary "<" (b LE )]
  , [ binary "==" (b Eq )           -- Equality
    , binary "!=" (b NEQ) ]
  , [ Control.Monad.Combinators.Expr.InfixL (lift2 (b And) <$ try (lexeme (string "&&" <* notFollowedBy (char '&')))) ]  -- Logical AND (not &&&)
  , [ binary "||" (b Or ) ]                       -- Logical OR (lowest)
  ] where b = BinaryOperation

-- | Operators without logical && and || for use in spec expressions.
-- When parsing specs like "x@loc == 9w511 || y@loc", the || should be spec-level,
-- not P4-level. So expressionNoLogical stops before && and ||.
binaryOperatorsNoLogical :: [[Control.Monad.Combinators.Expr.Operator Parser (Located Expression)]]
binaryOperatorsNoLogical =
  [ [ binary "*"  (b Times), binary "/"  (b Div ), binary "%"  (b Mod ) ]
  , [ binary "|+|" (b SatPlus), binary "|-|" (b SatMinus)
    , additiveOp '+' "+:" (b Plus), additiveOp '-' ":" (b Minus) ]
  , [ binary "++" (b Concat) ]
  , [ binary "<<" (b ShiftLeft), binary ">>" (b ShiftRight) ]
  , [ singleCharOp '&' '&' (b BAnd) ]
  , [ binary "^"  (b BXor) ]
  , [ singleCharOp '|' '|' (b BOr ) ]
  , [ binary ">=" (b GEQ ), binary "<=" (b LEQ )
    , binary ">" (b GE ), binary "<" (b LE )]
  , [ binary "==" (b Eq ), binary "!=" (b NEQ) ]
  -- NO && and || here - those are spec-level operators
  ] where b = BinaryOperation

-- | Expression parser without logical && and ||.
-- Used by spec parser where these are CTL/spec-level operators.
expressionNoLogical :: Parser (Located Expression)
expressionNoLogical = do
  cond <- binaryExpression
  option cond $ do
    _ <- symbol "?"
    thenExpr <- binaryExpression
    _ <- symbol ":"
    falseExpr <- expressionNoLogical  -- Right-associative recursion
    return $ Located (locPos cond) (Ternary cond thenExpr falseExpr)
  where
    binaryExpression = makeExprParser prefixExpression binaryOperatorsNoLogical

prefixExpression :: Parser (Located Expression)
prefixExpression = choice
  [ located (UnaryOperation Not <$ symbol "!" <*> prefixExpression)
  , located (UnaryOperation BNot <$ symbol "~" <*> prefixExpression)
  , located (UnaryOperation Uminus <$ symbol "-" <*> prefixExpression)
  , located (UnaryOperation Uplus <$ singlePlus <*> prefixExpression)
  , located (try $ do
      t <- s "(" *> locatedTypeRef <* symbol ")"
      Cast t <$> prefixExpression)
  , postfixExpression
  ] <?> "prefixExpression"

postfixExpression :: Parser (Located Expression)
postfixExpression =
  makeExprParser term [[postfixOps]]

singlePlus :: Parser String
singlePlus =
  lexeme (string "+" <* notFollowedBy (char '+'))

-- Helper for single char operators that shouldn't match double char versions
-- e.g., '&' shouldn't match '&&', '|' shouldn't match '||'
singleCharOp :: Char -> Char -> (Located Expression -> Located Expression -> Expression) -> Control.Monad.Combinators.Expr.Operator Parser (Located Expression)
singleCharOp c1 c2 f = Control.Monad.Combinators.Expr.InfixL (lift2 f <$ try (lexeme (char c1 <* notFollowedBy (char c2))))

-- | An additive operator that must not be the prefix of a bit-slice operator
-- (@+:@ / @-:@) nor a doubled operator (@++@): match @c@ only when it is not
-- immediately followed by one of @excl@.
additiveOp :: Char -> [Char] -> (Located Expression -> Located Expression -> Expression) -> Control.Monad.Combinators.Expr.Operator Parser (Located Expression)
additiveOp c excl f = Control.Monad.Combinators.Expr.InfixL (lift2 f <$ try (lexeme (char c <* notFollowedBy (oneOf excl))))

-- Combined chainable postfix operator for member access, function call, and array index
postfixOps :: Control.Monad.Combinators.Expr.Operator Parser (Located Expression)
postfixOps = Control.Monad.Combinators.Expr.Postfix $ foldr1 (flip (.)) <$> some postfixOp
  where
    postfixOp = choice
      [ -- Member access: .name
        do
          _ <- memberAccessDot
          member <- located (NameUsage . NameRef False <$> memberName)
          return $ \expr -> Located (locPos expr) (BinaryOperation Member expr member)
      , -- Function call with optional type arguments: <t1,t2>(args) or (args)
        do
          typeArgs <- option [] (try $ between (symbol "<") (symbol ">") (locatedTypeArgument `sepBy` symbol ","))
          args <- between (symbol "(") (symbol ")") (argument `sepBy` symbol ",")
          return $ \func -> Located (locPos func) (Call func typeArgs args)
      , -- Array indexing or slicing: [expr] or [start:end]
        between (symbol "[") (symbol "]") $ choice
          [ try $ do
              base <- expression
              _ <- symbol "+:"
              w <- expression
              return $ \expr -> Located (locPos expr) (SlicePlus expr base w)
          , try $ do
              base <- expression
              _ <- symbol "-:"
              w <- expression
              return $ \expr -> Located (locPos expr) (SliceMinus expr base w)
          , try $ do
              start <- expression
              _ <- symbol ":"
              end <- expression
              return $ \expr -> Located (locPos expr) (Slice expr start end)
          , do
              index <- expression
              return $ \expr -> Located (locPos expr) (Index expr index)
          ]
      ]

literal :: Parser (Located Expression)
literal = choice [
    located (try $ Literal . VInt <$> iNTEGER)
    , located (Literal . VString <$> stringLiteral)
    , located (Literal (VBool True) <$ symbol "true")
    , located (Literal (VBool False) <$ symbol "false")
    , located (Default <$ symbol "default")
    , located (DontCare <$ symbol "_")
    , located (Dots <$ symbol "...")
    , located structuredValued
    -- Cast is handled as a prefix operator in the operators table for correct precedence
    , try $ between (symbol "(") (symbol ")") expression
    , located (NameUsage <$> prefixedNonTypeName)
    ] <?> "literal"

-- | A structure-valued expression (P4-16 spec sec-structure-valued-exprs):
-- a brace-enclosed keyed initializer @{ f = e, ... }@, positional list
-- @{ e, e, ... }@, the all-default @{ ... }@, or the invalid-header literal
-- @{#}@. A trailing @...@ records that the remaining fields take their default.
-- A plain positional list with no trailing dots stays a 'Tuple' so existing
-- list-initializer handling is unchanged.
structuredValued :: Parser Expression
structuredValued = between (symbol "{") (symbol "}") body <?> "structuredValuedExpression"
  where
    body     = choice [ InvalidHeader <$ symbol "#", try keyedSVE, listSVE ]
    item p   = (Nothing <$ symbol "...") <|> (Just <$> p)
    keyVal   = (,) <$> (name <* symbol "=") <*> expression
    keyedSVE = do
      its <- item keyVal `sepEndBy1` symbol ","
      pure (StructExpr (catMaybes its) (any isNothing its))
    listSVE  = do
      its <- item expression `sepEndBy` symbol ","
      let es = catMaybes its
      pure (if any isNothing its then ListExpr es True else Tuple es)

stringLiteral :: Parser String
stringLiteral = lexeme $ char '"' *> manyTill L.charLiteral (char '"')


term :: Parser (Located Expression)
term = do
    expr <- literal
    suffixes <- many (try suffix)
    return $ foldl (\acc suffixFn -> suffixFn acc) expr suffixes

suffix :: Parser (Located Expression -> Located Expression)
suffix = choice [
    try callSuffix,   -- Regular function call: ()
    fieldAccessSuffix         -- Field access: .field
    ]

callSuffix :: Parser (Located Expression -> Located Expression)
callSuffix = do
    typeArgs <- option [] $ try $ between (symbol "<") (symbol ">") (locatedTypeArgument `sepBy` symbol ",")
    args <- between (symbol "(") (symbol ")") (argument `sepBy` symbol ",")
    return $ \func -> Located (locPos func) (Call func typeArgs args)

fieldAccessSuffix :: Parser (Located Expression -> Located Expression)
fieldAccessSuffix = do
    _ <- memberAccessDot
    member <- located (NameUsage . NameRef False <$> memberName)
    return $ \obj -> Located (locPos obj) (BinaryOperation Member obj member)

memberAccessDot :: Parser Char
memberAccessDot = try (lexeme (char '.' <* notFollowedBy (char '.')))

argument :: Parser Argument
argument = choice [
    try $ NamedArgument <$> getSourcePos <*> name <* assignmentEq <*> expression
      , Argument <$> getSourcePos <*> expression
    ] <?> "argument"
    where assignmentEq = try $ do
            _ <- symbol "="
            notFollowedBy (oneOf "=>")  -- Don't match if followed by = or >
            return ()

-- utils
iDENTIFIER :: Parser String
iDENTIFIER = identifierLikeWith keywordChecked <?> "identifier"

memberName :: Parser String
memberName = identifierLikeWith keywordUnchecked <?> "memberName"

data KeywordPolicy = KeywordChecked | KeywordUnchecked

keywordChecked, keywordUnchecked :: KeywordPolicy
keywordChecked = KeywordChecked
keywordUnchecked = KeywordUnchecked

identifierLikeWith :: KeywordPolicy -> Parser String
identifierLikeWith keywordPolicy = lexeme $ try $ do
  ident <- do
    first <- letterChar <|> char '_'
    rest <- many (letterChar <|> char '_' <|> numberChar)
    return (first : rest)
  if shouldRejectKeyword keywordPolicy ident
    then fail "Keyword found"
    else return ident
  where
    shouldRejectKeyword KeywordChecked ident = ident `elem` reservedIdentifiers
    shouldRejectKeyword KeywordUnchecked _ = False

isIdentifierChar :: Char -> Bool
isIdentifierChar c = isAlphaNum c || c == '_'

needsTokenBoundary :: String -> Bool
needsTokenBoundary [] = False
needsTokenBoundary tok = isIdentifierChar (last tok)

tokenBoundary :: String -> Parser ()
tokenBoundary tok
  | needsTokenBoundary tok = notFollowedBy (satisfy isIdentifierChar)
  | otherwise = pure ()

reservedIdentifiers :: [String]
reservedIdentifiers =
  [ "transition"
  , "struct"
  , "control"
  , "parser"
  , "bit"
  , "return"
  , "break"
  , "continue"
  , "for"
  ]

-- hexD
num :: Parser Integer
num = lexeme $ L.decimal

num_to_string :: Parser String
num_to_string = lexeme $ do
  digits <- some (numberChar <|> oneOf "abcdefABCDEF_")
  notFollowedBy (alphaNumChar <|> char '_')
  return $ filter (/= '_') digits
-- hexD
iNTEGER :: Parser P4Integer
iNTEGER = do
  prefix <- optional integer_prefix
  base <- optional base_prefix
  case base of
    Nothing -> do
      digits <- lexeme $ some (numberChar <|> char '_')
      notFollowedBy (alphaNumChar <|> char '_')
      let normalized = filter (/= '_') digits
      integerValue <- parseP4IntegerValue Decimal normalized
      return $ mkP4Integer prefix Decimal integerValue normalized
    (Just b) -> do
      normalized <- num_to_string
      integerValue <- parseP4IntegerValue b normalized
      return $ mkP4Integer prefix b integerValue normalized

parseP4IntegerValue :: Base -> String -> Parser Integer
parseP4IntegerValue base digits =
  case parseDigits base digits of
    Just value -> return value
    Nothing -> fail $
      "invalid " ++ show base ++ " integer literal digits: " ++ show digits

parseDigits :: Base -> String -> Maybe Integer
parseDigits base digits = case base of
  Decimal     -> readMaybe digits
  Hexadecimal -> readBase readHex digits
  Octal       -> readBase readOct digits
  Binary      -> readBinary digits
  where
    readBase reader ds =
      case reader ds of
        [(value, "")] -> Just value
        _             -> Nothing

    readBinary [] = Nothing
    readBinary ds
      | all (`elem` "01") ds =
          Just $ foldl' (\acc c -> acc * 2 + toInteger (digitToInt c)) 0 ds
      | otherwise = Nothing


base_prefix :: Parser Base
base_prefix = try$ choice
  [ Hexadecimal <$ (string' "0x" <|> string "0X")
  , Octal <$ (string' "0o" <|> string "0O")
  , Decimal <$ (string' "0d" <|> string "0D")
  , Binary <$ (string' "0b" <|> string "0B")
  ]

integer_prefix :: Parser Width
integer_prefix =try $  do
  width <- num
  sign <- char 'w' <|> char 's'
  case sign of
        'w' -> return $ Unsigned width
        's' -> return $ Signed width
        x -> error $ "Invalid integer prefix: " ++ [x]
