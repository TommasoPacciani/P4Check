{-# LANGUAGE GHC2024 #-}

-- | The P4 specification atom language for the src2 verification pipeline:
-- atomic propositions ('E') anchored at program locations ('Loc'), the
-- snapshot-capture plan they induce ('Atom' \/ 'collectAtoms' \/ 'genSnapName'),
-- and the concrete-syntax parser. Atom-evaluation and the instrumentation pass
-- that captures each 'Term' as a named snapshot live in separate modules; this
-- one is the shared vocabulary they both build on.
module Verify.Spec
  ( -- * Atomic propositions
    E(..)
  , Loc(..)
  , Atom
    -- * Snapshot plan
  , collectAtoms
  , collectHits
  , genSnapName
  , genHitName
    -- * Location helpers
  , getLocName
    -- * Parser
  , specification
  , loc
    -- * forall binders (free variables)
  , Binder(..)
  , binderSnapName
  , bindersToRunInput
  , rewriteBinders
  , rewriteBindersE
  , valueBinder
  ) where

import Control.Monad.Combinators.Expr (Operator(..), makeExprParser)
import Data.Generics (everywhere, mkT)
import Data.List (nub)
import Data.Ord (comparing)
import Text.Megaparsec (choice, many, notFollowedBy, optional, try, (<|>))
import Text.Megaparsec.Char (char)

import qualified Surface.Ast as P4
import Surface.Ast (BinaryOperation(..), Expression, Value(..), locVal)
import Surface.Parser (Parser, iDENTIFIER, iNTEGER, expressionNoLogical, lexeme, s, typeRef, (<?>))

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

-- | A location in the P4 program at which a 'Term' value is captured.
data Loc
  = Begin Loc
  | End Loc
  | ControlBlock String
  | Table String
  | Action String
  | Program String
  | Seq Loc Loc
  | Id String
  | AtStart                     -- ^ bare @start (transaction boundary; resolved by the instrumenter)
  | AtEnd                       -- ^ bare @end   (transaction boundary; resolved by the instrumenter)
  deriving (Show, Eq, Ord)

-- | An atomic proposition: a boolean combination of captured program values
-- ('Term'), table-hit observations ('Hit'), packet outcomes ('Drop' \/
-- 'PortIn' \/ 'PortOut') and constants. 'Term' carries the (unlocated) surface
-- expression to capture and the 'Loc' to capture it at; equality is therefore
-- source-position-insensitive (two syntactically identical atoms are equal).
data E
  = If E E (Maybe E)
  | Not E
  | Binop BinaryOperation E E
  | Term Expression Loc
  | Constant Value
  | Hit String
  | Drop                        -- ^ packet-drop atom
  | PortIn                      -- ^ ingress port value
  | PortOut                     -- ^ egress port value
  deriving (Show, Eq)

-- | A total order on atoms, required by 'Verify.Buchi.ltlNegationGba' (which
-- sorts\/dedups closure subformulae). 'Surface.Ast.Expression' has no 'Ord', so
-- rather than cascade one through the surface AST we project structurally through
-- 'Show' — consistent with the derived 'Eq' (structurally-equal atoms render
-- identically) and used only as a dedup key in the automaton construction.
instance Ord E where
  compare = comparing show

-- | One capture obligation: @(local id, expression, location)@. The local id is
-- assigned left-to-right by 'collectAtoms'; the verifier offsets it into a
-- global id whose 'genSnapName' is the instrumentation snapshot name.
type Atom = (Int, Expression, Loc)

--------------------------------------------------------------------------------
-- Snapshot plan
--------------------------------------------------------------------------------

-- | Collect every 'Term' capture in left-to-right order, numbering them from 0.
collectAtoms :: E -> [Atom]
collectAtoms = snd . go 0
  where
    go :: Int -> E -> (Int, [Atom])
    go n = \case
      Term e termLoc -> (n + 1, [(n, e, termLoc)])
      Not e -> go n e
      Binop _ e1 e2 ->
        let (n', atoms1) = go n e1
            (n'', atoms2) = go n' e2
        in (n'', atoms1 ++ atoms2)
      If c t mf ->
        let (n', atomsC) = go n c
            (n'', atomsT) = go n' t
            (n''', atomsF) = maybe (n'', []) (go n'') mf
        in (n''', atomsC ++ atomsT ++ atomsF)
      Constant _ -> (n, [])
      Hit _ -> (n, [])
      Drop -> (n, [])
      PortIn -> (n, [])
      PortOut -> (n, [])

-- | The instrumentation snapshot name for a global atom id.
genSnapName :: Int -> String
genSnapName n = "_snap" ++ show n

-- | Collect every 'Hit' reachability target, deduplicated, in source order. The
-- instrumenter turns each into a begin-of-body (control\/action\/function) or
-- apply-site (table) sentinel snapshot named by 'genHitName'.
collectHits :: E -> [String]
collectHits = nub . go
  where
    go = \case
      Hit name -> [name]
      Not e -> go e
      Binop _ e1 e2 -> go e1 ++ go e2
      If c t mf -> go c ++ go t ++ maybe [] go mf
      Term{} -> []
      Constant{} -> []
      Drop -> []
      PortIn -> []
      PortOut -> []

-- | The sentinel snapshot name for a hit target. Must agree with the
-- instrumenter and the atom evaluator that reads it back.
genHitName :: String -> String
genHitName name = "_hit_" ++ name

--------------------------------------------------------------------------------
-- Location helpers
--------------------------------------------------------------------------------

-- | The innermost named scope of a location, if any.
getLocName :: Loc -> Maybe String
getLocName = \case
  Begin inner -> getLocName inner
  End inner -> getLocName inner
  Id name -> Just name
  Seq _ inner -> getLocName inner
  ControlBlock name -> Just name
  Table name -> Just name
  Action name -> Just name
  Program name -> Just name
  AtStart -> Nothing
  AtEnd -> Nothing

--------------------------------------------------------------------------------
-- Parser
--------------------------------------------------------------------------------

locId :: Parser Loc
locId = Id <$> iDENTIFIER

loc :: Parser Loc
loc = try locPath <|> (AtStart <$ s "start") <|> (AtEnd <$ s "end")
  where
    locPath = do
      first <- locId
      rest <- many (s "." *> locPart)
      case rest of
        [] -> fail "Location must end with .begin or .end"
        _ ->
          let (initParts, lastPart) = (init rest, last rest)
          in case lastPart of
               Left terminator ->
                 let combined = foldl Seq first [l | Right l <- initParts]
                 in pure (terminator combined)
               Right _ -> fail "Location must end with .begin or .end"
    locPart :: Parser (Either (Loc -> Loc) Loc)
    locPart =
      choice
        [ Left Begin <$ (s "begin" <|> s "b")
        , Left End <$ (s "end" <|> s "e")
        , Right . Id <$> iDENTIFIER
        ]

hitTerm :: Parser E
hitTerm = do
  _ <- s "hit"
  _ <- s "@"
  location <- hitLoc
  case extractActionName location of
    Just actionName -> pure (Hit actionName)
    Nothing -> fail "hit: cannot extract action name from location"
  where
    hitLoc :: Parser Loc
    hitLoc = do
      first <- locId
      rest <- many (s "." *> locId)
      pure (foldl Seq first rest)
    extractActionName :: Loc -> Maybe String
    extractActionName = \case
      Id name -> Just name
      Seq _ inner -> extractActionName inner
      _ -> Nothing

specTerm :: Parser E
specTerm = do
  expr <- expressionNoLogical
  _ <- s "@"
  location <- loc
  pure (Term (locVal expr) location)

-- | The nullary packet-outcome atoms, recognised as reserved keywords. Unlike
-- 'Term'\/'Hit' these are not location-anchored: they observe the per-step
-- packet outcome (drop status, ingress\/egress port), so the temporal operators
-- supply the step indexing. 's' already enforces a token boundary, so e.g.
-- @drop@ does not match a prefix of a longer identifier.
outcomeAtom :: Parser E
outcomeAtom =
  choice
    [ Drop <$ s "drop"
    , PortIn <$ s "port_in"
    , PortOut <$ s "port_out"
    ]

specBinary :: String -> BinaryOperation -> Operator Parser E
specBinary name op = InfixL (Binop op <$ s name)

specSingleCharOp :: Char -> Char -> BinaryOperation -> Operator Parser E
specSingleCharOp c1 c2 op =
  InfixL (Binop op <$ try (lexeme (char c1 <* notFollowedBy (char c2))))

specOperators :: [[Operator Parser E]]
specOperators =
  [ [specBinary "*" Times, specBinary "/" Div, specBinary "%" Mod]
  , [specBinary "+" Plus, specSingleCharOp '-' '>' Minus]
  , [specBinary "<<" ShiftLeft, specBinary ">>" ShiftRight]
  , [specSingleCharOp '&' '&' BAnd]
  , [specBinary "^" BXor]
  , [specSingleCharOp '|' '|' BOr]
  , [ specBinary ">=" GEQ
    , specBinary "<=" LEQ
    , specBinary ">" GE
    , specBinary "<" LE
    , specBinary "==" Eq
    , specBinary "!=" NEQ
    ]
  , [specBinary "&&" And]
  , [specBinary "||" Or]
  ]

ifExpr :: Parser E
ifExpr =
  If
    <$> (s "if" *> specification)
    <*> (s "then" *> specification)
    <*> optional (s "else" *> specification)

notExpr :: Parser E
notExpr = Not <$> (s "!" *> s "(" *> specification <* s ")")

-- | Parse a specification atom. Concrete syntax mirrors the reference engine:
-- @if/then/else@, @!(...)@, parenthesised subformulae, @hit\@loc@, @expr\@loc@,
-- and integer\/boolean constants, combined with the C-style arithmetic,
-- bitwise, comparison and logical operators.
specification :: Parser E
specification = makeExprParser specAtom specOperators <?> "specification"
  where
    specAtom =
      choice
        [ try ifExpr
        , try notExpr
        , try (s "(" *> specification <* s ")")
        , try outcomeAtom
        , try hitTerm
        , try specTerm
        , Constant <$> pValue
        ]
    pValue =
      choice
        [ VInt <$> iNTEGER
        , VBool True <$ s "true"
        , VBool False <$ s "false"
        ]


--------------------------------------------------------------------------------
-- forall binders (free variables)
--------------------------------------------------------------------------------

-- | A universally-quantified spec variable: @forall a : bit<W>.@ The binder is a
-- read-only, rigid, per-run symbolic input — see the driver seam ('ctxSnap' +
-- 'ecSnapshotSeeds'). Only @bool@\/@bit<W>@ types are realised.
data Binder = Binder
  { binderName :: String
  , binderType :: P4.TypeRef
  }
  deriving (Eq, Show)

-- | The instrumentation snapshot name for a binder. The single place the naming
-- convention lives: 'rewriteBinders' emits a 'P4.ESnap' of this name, and
-- 'bindersToRunInput' keys the run-level seeds by it (so the elaborator's
-- 'ctxSnap' and the runtime's 'ecSnapshotSeeds' agree).
binderSnapName :: String -> String
binderSnapName name = "__p4check_spec_" ++ name

-- | Bridge binders to the @riBinders@ field of @Eval.Input.RunInput@:
-- snapshot-name-keyed surface types, the single source the driver fans out to
-- both elaboration and the runtime seeds.
bindersToRunInput :: [Binder] -> [(String, P4.TypeRef)]
bindersToRunInput = map (\b -> (binderSnapName (binderName b), binderType b))

-- | Rewrite free references to the given binder names into pre-seeded snapshot
-- reads ('P4.ESnap'): @a@ ↦ @ESnap (binderSnapName a)@. So a binder resolves at
-- elaboration (via 'ctxSnap') and at runtime (via 'ecSnapshotSeeds'). Applied to
-- every 'Term' expression by 'rewriteBindersE'.
rewriteBinders :: [String] -> Expression -> Expression
rewriteBinders []    = id
rewriteBinders names = everywhere (mkT rename)
  where
    rename :: Expression -> Expression
    rename (P4.NameUsage (P4.NameRef _ a))
      | a `elem` names = P4.ESnap (binderSnapName a)
    rename e = e

-- | Lift 'rewriteBinders' over a spec atom: rename binder occurrences inside
-- every captured 'Term' expression.
rewriteBindersE :: [String] -> E -> E
rewriteBindersE names = go
  where
    go = \case
      Term e termLoc -> Term (rewriteBinders names e) termLoc
      Not e          -> Not (go e)
      Binop op a b   -> Binop op (go a) (go b)
      If c t mf      -> If (go c) (go t) (fmap go mf)
      other          -> other

-- | Parse one binder clause: @forall <id> : <typeRef> .@
valueBinder :: Parser Binder
valueBinder = do
  _ <- s "forall"
  n <- iDENTIFIER
  _ <- s ":"
  t <- typeRef
  _ <- s "."
  pure (Binder n t)
