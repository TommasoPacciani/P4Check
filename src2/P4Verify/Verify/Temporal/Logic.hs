-- | Linear temporal logic syntax and parser for the @src2@ verification
-- pipeline.
--
-- The formula type is /atom-polymorphic/: the caller supplies the atom parser,
-- so this module has no dependency on the (deferred) specification/atom layer.
-- The k-induction \/ BMC engines instantiate @a@ with the spec atom type once
-- that layer lands. Concrete syntax mirrors the reference engine: prefix @!@,
-- the unary temporal operators @X@ \/ @F@ \/ @G@ (with @<>@ and @[]@ aliases for
-- @F@ \/ @G@), the binary @U@ \/ @R@, the boolean connectives @&&@ \/ @||@ \/
-- @->@, parenthesised subformulae, and the @true@ \/ @false@ constants.
module Verify.Temporal.Logic
  ( LTL(..)
  , ltlImplies
  , ltlFormula
  ) where

import Control.Monad.Combinators.Expr (Operator(..), makeExprParser)
import Text.Megaparsec (choice, try)

import Surface.Parser (Parser, s, (<?>))

-- | LTL path formula over an abstract atom @a@.
data LTL a
  = LTLTrue
  | LTLFalse
  | LTLAtom a
  | LTLNot (LTL a)
  | LTLAnd (LTL a) (LTL a)
  | LTLOr (LTL a) (LTL a)
  | LTLNext (LTL a)
  | LTLFinally (LTL a)
  | LTLGlobally (LTL a)
  | LTLUntil (LTL a) (LTL a)
  | LTLRelease (LTL a) (LTL a)
  deriving stock (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Material implication, derived as @!lhs || rhs@.
ltlImplies :: LTL a -> LTL a -> LTL a
ltlImplies lhs rhs =
  LTLOr (LTLNot lhs) rhs

-- | Parse an LTL formula, taking the atom parser as a parameter. Operator
-- precedence (tightest first): unary @!@, then @U@ \/ @R@ (right), then @&&@,
-- then @||@, then @->@ (right).
ltlFormula :: Parser a -> Parser (LTL a)
ltlFormula atomParser =
  makeExprParser ltlAtom ltlOperators <?> "LTL formula"
  where
    ltlOperators =
      [ [Prefix (LTLNot <$ s "!")]
      , [InfixR (LTLUntil <$ s "U"), InfixR (LTLRelease <$ s "R")]
      , [InfixL (LTLAnd <$ s "&&")]
      , [InfixL (LTLOr <$ s "||")]
      , [InfixR (ltlImplies <$ s "->")]
      ]

    ltlAtom =
      choice
        [ try $ LTLTrue <$ s "true"
        , try $ LTLFalse <$ s "false"
        , try $ unary "X" LTLNext
        , try $ unary "F" LTLFinally
        , try $ unary "G" LTLGlobally
        , try $ unary "[]" LTLGlobally
        , try $ unary "<>" LTLFinally
        , try $ s "(" *> ltlFormula atomParser <* s ")"
        , LTLAtom <$> atomParser
        ]

    unary keyword constructor =
      s keyword *> s "(" *> (constructor <$> ltlFormula atomParser) <* s ")"
