{-# LANGUAGE GHC2024 #-}

-- | P4TV's P4LTL property language: a self-contained parser (faithful to the
-- p4tv cup grammar) plus a translator into the src2 spec IR
-- (@'Verify.Spec.E'@ atoms under @'Verify.Temporal.Logic.LTL'@). The single
-- entry point 'translate' turns the text of a @.p4ltl@ file into the
-- @([Binder], LTL E)@ pair the verify pipeline already consumes, so P4TV and
-- p4check2 can be driven from one source-of-truth property file.
--
-- Three layers mirror the cup non-terminals: temporal 'Formula' over boolean
-- 'Pred' (the @AP(...)@ body) over arithmetic 'Term'. The @\/\/#@ directive
-- family (@LTLProperty@ \/ @LTLFairness@ \/ @LTLVariables@ \/ @CPI_*@) is folded
-- by 'parseSpec'.
--
-- Semantics (verified against the P4TV translator source):
--
--   * Fairness is a formula-level implication @fair ==> property@ — exactly
--     P4TV's @Or(Not fair, spec)@ merge.
--   * CPI is folded as an LTL premise @G(guard -> Hit a) -> phi@. P4TV instead
--     emits CPI as a model-level @assume@ at the table apply site; the premise
--     encoding is a /verdict-equivalent/ reformulation, sound when the table
--     applies at most once per packet (true for the benchmark programs).
--   * @old(e)@ anchors at @'AtStart'@, a bare atom at @'AtEnd'@, @Apply(t,a)@
--     becomes @'Hit' a@ — matching P4TV's pre-state snapshot, post-pipeline
--     evaluation, and @action_run == a@ respectively.
--
-- Anything the translator cannot map faithfully (@apply\/1@ without an action,
-- @ipmask@, @\/\/#register_write@, an unstructured @\/\/#CPI@ \/ @\/\/#CPI_MODEL@)
-- is a loud 'Left' — never a silently weaker property.
module Verify.P4TVP4LTL
  ( Spec(..)
  , Formula(..)
  , Pred(..)
  , Term(..)
  , Cmp(..)
  , VType(..)
  , Cpi(..)
  , CpiKind(..)
  , RegWrite(..)
  , parseSpec
  , translate
  ) where

import Control.Monad (unless)
import Control.Monad.Combinators.Expr (Operator(..), makeExprParser)
import Data.Char (isAlpha, isAlphaNum, isDigit, isSpace)
import Data.Generics (listify)
import Data.List (dropWhileEnd, intercalate, isPrefixOf, stripPrefix)
import Data.Void (Void)
import Text.Megaparsec
import Text.Megaparsec.Char (char, space1, string)
import qualified Text.Megaparsec.Char.Lexer as L

import Verify.Spec (Binder(..), E(..), Loc(..))
import Verify.Temporal.Logic (LTL(..), ltlImplies)
import qualified Surface.Ast as P4
import qualified Surface.Parser as SP

--------------------------------------------------------------------------------
-- AST  (1:1 with the cup non-terminals texpr / predicate / term)
--------------------------------------------------------------------------------

-- | Term layer.
data Term
  = TName String                 -- ^ name
  | TInt Integer                 -- ^ INT (decimal | 0x..)
  | TBool Bool                   -- ^ true | false
  | TOld Term                    -- ^ old(term)
  | TKey String String           -- ^ Key(table, key)
  | TIndex String Term           -- ^ name[term]  (single index)
  | TAdd Term Term
  | TSub Term Term
  | TMul Term Term
  | TDiv Term Term
  | TMod Term Term
  deriving (Show, Eq)

data Cmp = Eq | Neq | Lt | Leq | Gt | Geq
  deriving (Show, Eq)

-- | Predicate layer (the @AP@ body).
data Pred
  = PDrop                          -- ^ drop
  | PFwd (Either String Integer)   -- ^ fwd(NAME) | fwd(INT)
  | PValid String                  -- ^ valid(NAME)
  | PApply String (Maybe String)   -- ^ apply(table) | apply(table, action)
  | PIpMask String String Integer  -- ^ ipmask(NAME, IP, INT)  (IP kept as text)
  | PCmp Cmp Term Term             -- ^ term <cmp> term
  | PAnd Pred Pred
  | POr Pred Pred
  | PImplies Pred Pred
  | PNot Pred
  deriving (Show, Eq)

-- | Temporal layer (texpr).
data Formula
  = FAp Pred                       -- ^ AP(predicate)
  | FNot Formula
  | FNext Formula                  -- ^ X(texpr)
  | FAlways Formula                -- ^ [](texpr)
  | FEventually Formula            -- ^ <>(texpr)
  | FAnd Formula Formula
  | FOr Formula Formula
  | FImplies Formula Formula
  | FUntil Formula Formula
  | FWeakUntil Formula Formula
  | FRelease Formula Formula
  deriving (Show, Eq)

-- | Free-variable type (the @LTLVariables@ declaration).
data VType = VBv Int | VInt
  deriving (Show, Eq)

-- | A @\/\/#register_write \<reg\> \<idx\> \<val\>@ directive.
data RegWrite = RegWrite String Integer Integer
  deriving (Show, Eq)

data CpiKind = Cpi | CpiModel
  deriving (Show, Eq)

-- | Parsed CPI directives. @CPI_SIMP@ is the shorthand
-- @Key(t,kf) \<cmp\> v ; Apply(t,a)@; @CPI_SPEC@ is a texpr whose atoms are
-- @Apply(table,action)@. Unstructured @CPI@ \/ @CPI_MODEL@ have no corpus
-- grammar and are kept raw (and rejected by 'translate').
data Cpi
  = CpiSimp String String Cmp Integer String   -- ^ table keyField cmp value action
  | CpiSpec Formula
  | CpiOther CpiKind String
  deriving (Show, Eq)

-- | A whole @.p4ltl@ file: the directive families, folded.
data Spec = Spec
  { specVars      :: [(String, VType)]
  , specProperty  :: [Formula]
  , specFairness  :: [Formula]
  , specRegWrites :: [RegWrite]
  , specCpi       :: [Cpi]
  } deriving (Show, Eq)

--------------------------------------------------------------------------------
-- Lexer (self-contained: P4LTL token rules differ from Surface.Parser's)
--------------------------------------------------------------------------------

type Parser = Parsec Void String

sc :: Parser ()
sc = L.space space1 empty empty

lexeme :: Parser a -> Parser a
lexeme = L.lexeme sc

symbol :: String -> Parser String
symbol = L.symbol sc

parens :: Parser a -> Parser a
parens = between (symbol "(") (symbol ")")

comma :: Parser String
comma = symbol ","

-- | Reserved only in the predicate/term lexer state (U \/ W \/ R \/ X \/ AP are
-- not reserved here, so they may name P4 fields inside terms).
keywords :: [String]
keywords = ["drop", "fwd", "valid", "apply", "ipmask", "old", "Key", "true", "false"]

idChar :: Char -> Bool
idChar c = isAlphaNum c || c `elem` "_~#."

identifier :: Parser String
identifier = lexeme . try $ do
  c <- satisfy (\x -> isAlpha x || x == '_' || x == '~')
  cs <- many (satisfy idChar)
  let n = c : cs
  if n `elem` keywords then fail ("keyword " ++ n) else pure n

kw :: String -> Parser ()
kw w = lexeme . try $ string w *> notFollowedBy (satisfy idChar)

integer :: Parser Integer
integer = lexeme (try (string "0x" *> L.hexadecimal) <|> L.decimal)

ipLit :: Parser String
ipLit = lexeme . try $ do
  octs <- (L.decimal :: Parser Integer) `sepBy1` char '.'
  pure (intercalate "." (map show octs))

--------------------------------------------------------------------------------
-- Term / Predicate / Formula parsers
--------------------------------------------------------------------------------

term :: Parser Term
term = makeExprParser termAtom
  [ [InfixL (TMul <$ symbol "*"), InfixL (TDiv <$ symbol "/"), InfixL (TMod <$ symbol "%")]
  , [InfixL (TAdd <$ symbol "+"), InfixL (TSub <$ symbol "-")]
  ]
  where
    termAtom = choice
      [ TOld <$> (kw "old" *> parens term)
      , TKey <$> (kw "Key" *> symbol "(" *> identifier <* comma) <*> (identifier <* symbol ")")
      , TBool True <$ kw "true"
      , TBool False <$ kw "false"
      , TInt <$> integer
      , (\n -> maybe (TName n) (TIndex n)) <$> identifier <*> optional (between (symbol "[") (symbol "]") term)
      , parens term
      ]

cmpOp :: Parser Cmp
cmpOp = choice
  [ Neq <$ try (symbol "!=")
  , Leq <$ try (symbol "<=")
  , Geq <$ try (symbol ">=")
  , Eq  <$ try (lexeme (string "==" <* notFollowedBy (char '>')))
  , Lt  <$ symbol "<"
  , Gt  <$ symbol ">"
  ]

predicate :: Parser Pred
predicate = makeExprParser predAtom
  [ [Prefix (PNot <$ symbol "!")]
  , [InfixL (PAnd <$ symbol "&&")]
  , [InfixL (POr <$ symbol "||")]
  , [InfixR (PImplies <$ symbol "==>")]
  ]
  where
    predAtom = choice
      [ PDrop <$ kw "drop"
      , PFwd <$> (kw "fwd" *> parens ((Left <$> identifier) <|> (Right <$> integer)))
      , PValid <$> (kw "valid" *> parens identifier)
      , PApply <$> ((kw "apply" <|> kw "Apply") *> symbol "(" *> identifier) <*> (optional (comma *> identifier) <* symbol ")")
      , PIpMask <$> (kw "ipmask" *> symbol "(" *> identifier <* comma) <*> (ipLit <* comma) <*> (integer <* symbol ")")
      , try (parens predicate)
      , do { l <- term; op <- cmpOp; r <- term; pure (PCmp op l r) }
      ]

formula :: Parser Formula
formula = makeExprParser fAtom
  [ [Prefix (FNot <$ (symbol "!" <|> symbol "~"))]
  , [InfixL (FUntil <$ kw "U"), InfixL (FWeakUntil <$ kw "W"), InfixL (FRelease <$ kw "R")]
  , [InfixL (FAnd <$ symbol "&&")]
  , [InfixL (FOr <$ symbol "||")]
  , [InfixR (FImplies <$ symbol "==>")]
  ]
  where
    fAtom = choice
      [ FAlways <$> (symbol "[]" *> parens formula)
      , FEventually <$> (symbol "<>" *> parens formula)
      , FNext <$> (kw "X" *> parens formula)
      , FAp <$> (kw "AP" *> parens predicate)
      , parens formula
      ]

--------------------------------------------------------------------------------
-- File / directive parser
--------------------------------------------------------------------------------

run :: Parser a -> String -> Either String a
run p payload = case parse (sc *> p <* eof) "<p4ltl>" payload of
  Left e  -> Left (errorBundlePretty e)
  Right x -> Right x

varsP :: Parser [(String, VType)]
varsP = varDecl `sepBy` comma
  where
    varDecl = (,) <$> (identifier <* symbol ":") <*> vtype
    vtype = (VBv . fromInteger <$> (string "bv" *> lexeme L.decimal)) <|> (VInt <$ kw "int")

regWriteP :: Parser RegWrite
regWriteP = RegWrite <$> identifier <*> signed <*> signed
  where signed = lexeme (L.signed (pure ()) L.decimal)

-- | @CPI_SIMP@ shorthand: @Key(table, keyField) \<cmp\> value ; Apply(table, action)@.
cpiSimpP :: Parser Cpi
cpiSimpP = do
  _   <- kw "Key" *> symbol "("
  _t  <- identifier <* comma
  kf  <- identifier <* symbol ")"
  op  <- cmpOp
  v   <- integer <* symbol ";"
  tbl <- kw "Apply" *> symbol "(" *> identifier <* comma
  act <- identifier <* symbol ")"
  pure (CpiSimp tbl kf op v act)

-- | Fold a @.p4ltl@ file's @\/\/#@ directives into a 'Spec'. Unknown @\/\/#@
-- directives are a loud 'Left'; ordinary P4 source lines are ignored.
parseSpec :: String -> Either String Spec
parseSpec = foldl step (Right (Spec [] [] [] [] [])) . lines
  where
    strip = dropWhileEnd isSpace . dropWhile isSpace
    step acc line = do
      sp <- acc
      let t = dropWhile isSpace line
          dir k = stripPrefix k t
      case () of
        _ | Just p <- dir "//#LTLVariables:" -> (\v -> sp{specVars = specVars sp ++ v}) <$> run varsP p
          | Just p <- dir "//#LTLProperty:"  -> (\f -> sp{specProperty = specProperty sp ++ [f]}) <$> run formula p
          | Just p <- dir "//#LTLFairness:"  -> (\f -> sp{specFairness = specFairness sp ++ [f]}) <$> run formula p
          | Just p <- dir "//#CPI_MODEL:"    -> Right sp{specCpi = specCpi sp ++ [CpiOther CpiModel (strip p)]}
          | Just p <- dir "//#CPI_SPEC:"     -> (\f -> sp{specCpi = specCpi sp ++ [CpiSpec f]}) <$> run formula p
          | Just p <- dir "//#CPI_SIMP:"     -> (\c -> sp{specCpi = specCpi sp ++ [c]}) <$> run cpiSimpP p
          | Just p <- dir "//#CPI:"          -> Right sp{specCpi = specCpi sp ++ [CpiOther Cpi (strip p)]}
          | Just p <- dir "//#register_write"-> (\r -> sp{specRegWrites = specRegWrites sp ++ [r]}) <$> run regWriteP p
          | "//#" `isPrefixOf` t             -> Left ("unknown directive: " ++ t)
          | otherwise                        -> Right sp

--------------------------------------------------------------------------------
-- Translation: P4LTL Spec -> ([Binder], LTL E)
--------------------------------------------------------------------------------

-- | Translate one @.p4ltl@ file's text to the verify-pipeline property seam.
-- The property under its fairness \/ CPI assumptions is
-- @(/\\ assumptions) ==> (/\\ property)@.
--
-- p4tv erases P4's block scoping: it models a control-local register as a flat
-- global array and addresses it as @\<reg\>_k[idx]@. We re-derive the scope
-- from the program — mapping each control-local instance to its declaring
-- control — and lower every such reference to a properly-located
-- @\<reg\>.read(idx)@ read in its owning control (see 'transTermAt'). A
-- register subscript naming no such instance fails loud.
translate :: P4.Program -> String -> Either String ([Binder], LTL E)
translate prog txt = do
  spec <- parseSpec txt
  unless (null (specRegWrites spec)) $
    Left "unsupported: //#register_write directive"
  let regs =
        [ (inst, ctrl)
        | P4.ControlDeclaration (P4.ControlTypeDeclaration _ ctrl _ _) _ locals _ <-
            listify (const True :: P4.Declaration -> Bool) prog
        , P4.Located _ (P4.Instantiation _ _ _ inst _) <- locals
        ]
  props <- traverse (transFormula regs) (specProperty spec)
  body0 <- case props of
    []     -> Left "translate: no //#LTLProperty"
    (p:ps) -> Right (foldl LTLAnd p ps)
  fairs <- traverse (transFormula regs) (specFairness spec)
  cpis  <- concat <$> traverse (transCpi regs) (specCpi spec)
  let assumptions = fairs ++ cpis
      body = case assumptions of
        []     -> body0
        (a:as) -> ltlImplies (foldl LTLAnd a as) body0
  pure (map transBinder (specVars spec), body)

-- | A CPI directive as LTL assumption(s) folded into the property antecedent.
-- @CPI_SIMP "Key(t,kf) cmp v ; Apply(t,a)"@ becomes @G((kf cmp v) -> Hit a)@;
-- @CPI_SPEC@ is translated as an ordinary formula (its @Apply@ atoms become
-- 'Hit'). Unstructured @CPI@ \/ @CPI_MODEL@ are rejected loudly.
transCpi :: [(String, String)] -> Cpi -> Either String [LTL E]
transCpi regs = \case
  CpiSimp _tbl kf op v act -> do
    kt <- termE kf AtEnd
    pure [LTLGlobally (LTLAtom (Binop P4.Or (Not (Binop (cmpBin op) kt (intLit v))) (Hit act)))]
  CpiSpec f  -> (:[]) <$> transFormula regs f
  CpiOther{} -> Left "unsupported: unstructured //#CPI / //#CPI_MODEL directive"

transFormula :: [(String, String)] -> Formula -> Either String (LTL E)
transFormula regs = \case
  FAp p          -> LTLAtom <$> transPred regs p
  FNot a         -> LTLNot <$> transFormula regs a
  FNext a        -> LTLNext <$> transFormula regs a
  FAlways a      -> LTLGlobally <$> transFormula regs a
  FEventually a  -> LTLFinally <$> transFormula regs a
  FAnd a b       -> LTLAnd <$> transFormula regs a <*> transFormula regs b
  FOr a b        -> LTLOr <$> transFormula regs a <*> transFormula regs b
  FImplies a b   -> ltlImplies <$> transFormula regs a <*> transFormula regs b
  FUntil a b     -> LTLUntil <$> transFormula regs a <*> transFormula regs b
  FRelease a b   -> LTLRelease <$> transFormula regs a <*> transFormula regs b
  FWeakUntil a b -> (\x y -> LTLOr (LTLUntil x y) (LTLGlobally x)) <$> transFormula regs a <*> transFormula regs b

transPred :: [(String, String)] -> Pred -> Either String E
transPred regs = \case
  PDrop             -> Right Drop
  PFwd (Right n)    -> Right (Binop P4.Eq PortOut (intLit n))
  PFwd (Left nm)    -> (\e -> Binop P4.Eq PortOut e) <$> termE nm AtEnd
  PValid h          -> (\e -> Term e AtEnd) <$> p4expr (h ++ ".isValid()")
  PApply _ (Just a) -> Right (Hit a)
  PApply _ Nothing  -> Left "unsupported: apply/1 (no action)"
  PIpMask{}         -> Left "unsupported: ipmask"
  PCmp c a b        -> Binop (cmpBin c) <$> transTerm regs a <*> transTerm regs b
  PAnd a b          -> Binop P4.And <$> transPred regs a <*> transPred regs b
  POr a b           -> Binop P4.Or <$> transPred regs a <*> transPred regs b
  PImplies a b      -> (\x y -> Binop P4.Or (Not x) y) <$> transPred regs a <*> transPred regs b
  PNot a            -> Not <$> transPred regs a

transTerm :: [(String, String)] -> Term -> Either String E
transTerm regs = transTermAt regs AtEnd

-- | Translate a term; 'loc' is the snapshot location for leaf reads (@'AtEnd'@
-- normally, @'AtStart'@ under @old@).
transTermAt :: [(String, String)] -> Loc -> Term -> Either String E
transTermAt regs loc = \case
  TAdd a b   -> Binop P4.Plus  <$> transTermAt regs loc a <*> transTermAt regs loc b
  TSub a b   -> Binop P4.Minus <$> transTermAt regs loc a <*> transTermAt regs loc b
  TMul a b   -> Binop P4.Times <$> transTermAt regs loc a <*> transTermAt regs loc b
  TDiv a b   -> Binop P4.Div   <$> transTermAt regs loc a <*> transTermAt regs loc b
  TMod a b   -> Binop P4.Mod   <$> transTermAt regs loc a <*> transTermAt regs loc b
  TInt i     -> Right (intLit i)
  TBool b    -> Right (Constant (P4.VBool b))
  TOld inner -> transTermAt regs AtStart inner
  t@TName{}  -> termE (renderTerm t) loc
  -- p4tv models a control-local register as a flat global array and addresses
  -- it as @\<reg\>_k[idx]@ (the @_k@ is p4tv's per-register array-name
  -- artifact). Our spec language reads a register cell with the value-form
  -- method @\<reg\>.read(idx)@ (elaborates to @SRegisterRead@). p4tv erased the
  -- block scope, so we restore it: strip the trailing @_\<digits\>@ to recover
  -- the P4 instance name, then locate the read in its declaring control (begin
  -- under @old@, end otherwise) so the register name is in scope. An unknown
  -- register fails loud — no silent fallback.
  TIndex name idx ->
    let reg = stripRegSuffix name
    in case lookup reg regs of
         Nothing   -> Left ("register read: " ++ show name
                            ++ " is not a register declared in any control")
         Just ctrl ->
           let at = case loc of AtStart -> Begin (Id ctrl); _ -> End (Id ctrl)
           in termE (reg ++ ".read(" ++ renderTerm idx ++ ")") at
  TKey{}     -> Left "unsupported: Key outside CPI"
  where
    stripRegSuffix s = case span isDigit (reverse s) of
      (_ : _, '_' : rest) -> reverse rest
      _                   -> s

-- | Parse a term's rendered textual form as a P4 expression at a location.
termE :: String -> Loc -> Either String E
termE src loc = (\e -> Term e loc) <$> p4expr src

p4expr :: String -> Either String P4.Expression
p4expr src = case SP.parse SP.expressionNoLogical "<p4ltl-term>" src of
  Left e  -> Left (errorBundlePretty e)
  Right x -> Right (P4.locVal x)

renderTerm :: Term -> String
renderTerm = \case
  TName n    -> n
  TOld inner -> "old(" ++ renderTerm inner ++ ")"
  TKey tb k  -> tb ++ "." ++ k
  TInt i     -> show i
  TBool b    -> if b then "true" else "false"
  TIndex n i -> n ++ "[" ++ renderTerm i ++ "]"
  TAdd a b   -> renderTerm a ++ " + " ++ renderTerm b
  TSub a b   -> renderTerm a ++ " - " ++ renderTerm b
  TMul a b   -> renderTerm a ++ " * " ++ renderTerm b
  TDiv a b   -> renderTerm a ++ " / " ++ renderTerm b
  TMod a b   -> renderTerm a ++ " % " ++ renderTerm b

intLit :: Integer -> E
intLit = Constant . P4.p4IntegerValue

cmpBin :: Cmp -> P4.BinaryOperation
cmpBin = \case
  Eq -> P4.Eq; Neq -> P4.NEQ; Lt -> P4.LE; Leq -> P4.LEQ; Gt -> P4.GE; Geq -> P4.GEQ

transBinder :: (String, VType) -> Binder
transBinder (n, vt) = Binder n ty
  where
    ty = case vt of
      VBv w -> P4.BaseType (P4.Bit (litW w))
      VInt  -> P4.BaseType P4.InfInt
    litW w = P4.Located (initialPos "<p4ltl>") (P4.Literal (P4.p4IntegerValue (fromIntegral w)))
