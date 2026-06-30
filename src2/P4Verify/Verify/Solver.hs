-- | Grisette @solve@ wrapper for the @src2@ verification pipeline:
-- satisfiability, entailment, equivalence, and symbol-set quantification
-- helpers, all over the z3 backend.
--
-- 'SolverStatus' and 'VerificationError' are defined here for now. The
-- reference engine keeps them in @Verify.Types@; when that module is ported
-- (with the specification/atom layer) they migrate there and this module
-- re-imports them.
module Verify.Solver
  ( SolverStatus(..)
  , VerificationError(..)
  , EntailmentResult(..)
  , EquivalenceResult(..)
  , QuantificationFailure(..)
  , LocalSymbols(..)
  , checkSat
  , checkEntails
  , checkEquivalent
  , localSymbolsFromAny
  , differenceLocalSymbols
  , existsOverLocal
  , existsOver
  , forallOver
  , quantificationError
  , isQuantificationLimitation
  , failureMessage
  ) where

import qualified Data.HashSet as HS
import qualified Data.Text as T
import Grisette
import Grisette.Internal.SymPrim.Prim.Model (SymbolSet(..))
import Grisette.Internal.SymPrim.Prim.Term (castSomeTypedSymbol)

-- | The outcome of a single satisfiability query.
data SolverStatus
  = SolverUnsat
  | SolverSat (Maybe Model)
  | SolverUnknown
  deriving (Show)

-- | A verifier-facing error with a context label and a human message.
data VerificationError = VerificationError
  { veContext :: String
  , veMessage :: String
  }
  deriving (Eq, Show)

data EntailmentResult
  = Entails
  | DoesNotEntail (Maybe Model)
  | EntailmentUnknown String
  deriving (Show)

data EquivalenceResult
  = Equivalent
  | NotEquivalent (Maybe Model)
  | EquivalenceUnknown String
  deriving (Show)

data QuantificationFailure
  = UnsupportedFunctionQuantification String
  deriving (Eq, Show)

newtype LocalSymbols = LocalSymbols
  { unLocalSymbols :: ConstantSymbolSet
  }
  deriving (Eq, Show)

instance Semigroup LocalSymbols where
  LocalSymbols lhs <> LocalSymbols rhs =
    LocalSymbols (unionSet lhs rhs)

instance Monoid LocalSymbols where
  mempty = LocalSymbols emptySet

differenceLocalSymbols :: LocalSymbols -> LocalSymbols -> LocalSymbols
differenceLocalSymbols (LocalSymbols lhs) (LocalSymbols rhs) =
  LocalSymbols (differenceSet lhs rhs)

checkSat :: SymBool -> IO SolverStatus
checkSat formula = do
  result <- solve z3 formula
  pure $ case result of
    Left Unsat -> SolverUnsat
    Left failure
      | isModelParseFailure failure -> SolverSat Nothing
    Left _ -> SolverUnknown
    Right model -> SolverSat (Just model)

checkEntails :: SymBool -> SymBool -> IO EntailmentResult
checkEntails premise conclusion = do
  result <- solve z3 (premise .&& symNot conclusion)
  pure $ case result of
    Left Unsat -> Entails
    Left failure
      | isModelParseFailure failure -> DoesNotEntail Nothing
    Left failure -> EntailmentUnknown (failureMessage failure)
    Right model -> DoesNotEntail (Just model)

checkEquivalent :: SymBool -> SymBool -> IO EquivalenceResult
checkEquivalent lhs rhs = do
  result <- solve z3 ((lhs .&& symNot rhs) .|| (rhs .&& symNot lhs))
  pure $ case result of
    Left Unsat -> Equivalent
    Left failure
      | isModelParseFailure failure -> NotEquivalent Nothing
    Left failure -> EquivalenceUnknown (failureMessage failure)
    Right model -> NotEquivalent (Just model)

-- | Extract the non-function constants from a deliberately chosen local-symbol
-- carrier. This must not be used as a general formula-free-variable inference
-- helper: dropping function symbols is sound only because boundary state is
-- handled separately from packet/table locals.
localSymbolsFromAny :: ExtractSym a => String -> a -> Either QuantificationFailure LocalSymbols
localSymbolsFromAny context value =
  case extractSymMaybe value :: Maybe AnySymbolSet of
    Just anySymbols ->
      Right (LocalSymbols (constantOnly anySymbols))
    Nothing ->
      Left $
        UnsupportedFunctionQuantification $
          context ++ ": Grisette could not extract transition-local symbols"
  where
    constantOnly :: AnySymbolSet -> ConstantSymbolSet
    constantOnly (SymbolSet symbols) =
      SymbolSet $
        HS.fromList
          [ constantSymbol
          | anySymbol <- HS.toList symbols
          , Just constantSymbol <- [castSomeTypedSymbol anySymbol]
          ]

existsOverLocal :: LocalSymbols -> SymBool -> SymBool
existsOverLocal (LocalSymbols symbols) =
  existsSet symbols

existsOver :: ExtractSym a => String -> a -> SymBool -> Either QuantificationFailure SymBool
existsOver context symbols formula =
  case extractSymMaybe symbols of
    Just symbolSet -> Right (existsSet symbolSet formula)
    Nothing ->
      Left $
        UnsupportedFunctionQuantification $
          context ++ ": Grisette cannot existentially quantify function-valued state symbols"

forallOver :: ExtractSym a => String -> a -> SymBool -> Either QuantificationFailure SymBool
forallOver context symbols formula =
  case extractSymMaybe symbols of
    Just symbolSet -> Right (forallSet symbolSet formula)
    Nothing ->
      Left $
        UnsupportedFunctionQuantification $
          context ++ ": Grisette cannot universally quantify function-valued state symbols"

quantificationError :: String -> QuantificationFailure -> VerificationError
quantificationError context = \case
  UnsupportedFunctionQuantification reason ->
    VerificationError
      { veContext = "quantification"
      , veMessage = context ++ ": " ++ reason
      }

isQuantificationLimitation :: VerificationError -> Bool
isQuantificationLimitation err =
  veContext err == "quantification"

failureMessage :: SolvingFailure -> String
failureMessage Unsat =
  "unsat"
failureMessage Unk =
  "unknown"
failureMessage ResultNumLimitReached =
  "model enumeration limit reached"
failureMessage (SolvingError message) =
  "solver error: " ++ T.unpack message
failureMessage Terminated =
  "solver terminated"

isModelParseFailure :: SolvingFailure -> Bool
isModelParseFailure = \case
  SolvingError message ->
    T.pack "Failed to parse model" `T.isInfixOf` message
  _ ->
    False
