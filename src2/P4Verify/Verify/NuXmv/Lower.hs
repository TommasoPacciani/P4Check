{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Generic, P4-agnostic lowering of Grisette terms to SMV expressions.
--
-- Lowering also records a 'SymBinding' for every Grisette symbol it emits, so
-- the resulting 'SymbolTable' can later decode an nuXmv trace back into a
-- Grisette 'Model' (each binding retains the real symbol, captured here via
-- 'castTypedSymbol' to 'TypedAnySymbol', and binds the decoded value with
-- 'insertValue'). Array symbols are reconstructed cell-by-cell into a general
-- function with 'buildGeneralFun'.
--
-- Unsupported or unbounded terms fail loudly with a 'LowerError'; nothing is
-- silently approximated, concretized, or bounded.
module Verify.NuXmv.Lower
  ( LowerError(..)
  , LowerState(..)
  , LowerM
  , runLower
  , lowerBool
  , lowerWord
  , lowerInt
  , lowerInteger
  , lowerIntegerRange
  , lowerBoolFunction
  , lowerWordFunction
  , lowerIntFunction
  , lowerBoolArray
  , lowerWordArray
  , lowerIntArray
  ) where

import Control.Monad (foldM)
import Control.Monad.State.Strict (StateT, get, lift, modify', runStateT)
import Data.Char (isSpace)
import Data.Hashable (Hashable)
import Data.List (stripPrefix)
import qualified Data.HashMap.Strict as HM
import qualified Data.HashSet as HashSet
import qualified Data.List.NonEmpty as NE
import qualified Data.Map.Strict as Map
import Data.Proxy (Proxy(..))
import GHC.TypeNats (KnownNat, natVal, type (<=))
import qualified Type.Reflection as R

import Grisette (Model)
import Grisette.Internal.Core.Data.Class.ModelOps (insertValue)
import Grisette.Internal.SymPrim.BV (IntN, WordN)
import Grisette.Internal.SymPrim.GeneralFun (buildGeneralFun, freshArgSymbol, type (-->) (GeneralFun))
import Grisette.Internal.SymPrim.SymGeneralFun (type (-~>) (SymGeneralFun))
import Grisette.Internal.SymPrim.Prim.Internal.Term
  ( SupportedNonFuncPrim
  , SupportedPrim(..)
  , SomeTypedAnySymbol
  , Term
  , TypedAnySymbol
  , TypedConstantSymbol
  , TypedSymbol
  , castTypedSymbol
  , conTerm
  , pevalEqTerm
  , pevalITETerm
  , showUntyped
  , someTypedSymbol
  , symTerm
  , pattern AddNumTerm
  , pattern AndBitsTerm
  , pattern AndTerm
  , pattern ApplyTerm
  , pattern BitCastTerm
  , pattern BVConcatTerm
  , pattern BVExtendTerm
  , pattern BVSelectTerm
  , pattern ComplementBitsTerm
  , pattern ConTerm
  , pattern ConstArrayTerm
  , pattern DistinctTerm
  , pattern DivIntegralTerm
  , pattern EqTerm
  , pattern FromIntegralTerm
  , pattern ITETerm
  , pattern LeOrdTerm
  , pattern LtOrdTerm
  , pattern ModIntegralTerm
  , pattern MulNumTerm
  , pattern NegNumTerm
  , pattern NotTerm
  , pattern OrBitsTerm
  , pattern OrTerm
  , pattern QuotIntegralTerm
  , pattern RemIntegralTerm
  , pattern SelectTerm
  , pattern ShiftLeftTerm
  , pattern ShiftRightTerm
  , pattern StoreTerm
  , pattern SymTerm
  , pattern XorBitsTerm
  )
import Grisette.Internal.SymPrim.Prim.TermUtils (extractTerm)
import Grisette.Internal.SymPrim.Array (Array(..))
import qualified Grisette.Internal.SymPrim.Array as Arr
import Grisette.Internal.SymPrim.SymArray (SymArray(..))
import Grisette.Internal.SymPrim.SymBV (SymIntN(..), SymWordN(..))
import Grisette.Internal.SymPrim.SymBool (SymBool(..))
import Grisette.Internal.SymPrim.SymInteger (SymInteger(..))

import Verify.NuXmv.Model (SymBinding(..), SymbolTable)
import Verify.NuXmv.Syntax

newtype LowerError = LowerError String
  deriving (Eq, Ord, Show)

-- | Lowering accumulates symbol bindings (keyed by SMV name), side constraints
-- (e.g. array index bounds), the active constraint guards (so a bounds
-- constraint introduced under a conditional only applies on that branch),
-- declared function index ranges (supplied by the adapter for registers and the
-- packet), and a role classifier (state / input / frozen).
data LowerState = LowerState
  { lsBindings        :: Map.Map String SymBinding
  , lsFunctions       :: Map.Map String (Integer, Integer)
  , lsConstraints     :: [SmvExpr]
  , lsConstraintGuards :: [SmvExpr]
  , lsRole            :: String -> SmvVarClass
  }

type LowerM = StateT LowerState (Either LowerError)

-- | Run a lowering action. 'roleOf' classifies symbol names; 'functions' gives
-- the declared finite index range of each function symbol (registers, packet).
runLower
  :: (String -> SmvVarClass)
  -> Map.Map String (Integer, Integer)
  -> LowerM a
  -> Either LowerError (a, SymbolTable, [SmvExpr])
runLower roleOf functions action = do
  (result, finalState) <-
    runStateT action (LowerState Map.empty functions [] [] roleOf)
  pure (result, Map.elems (lsBindings finalState), reverse (lsConstraints finalState))

throwLower :: String -> LowerM a
throwLower = lift . Left . LowerError

--------------------------------------------------------------------------------
-- Scalar entry points
--------------------------------------------------------------------------------

lowerBool :: SymBool -> LowerM SmvExpr
lowerBool (SymBool term) = lowerBoolTerm term

lowerWord :: forall n. (KnownNat n, 1 <= n) => SymWordN n -> LowerM SmvExpr
lowerWord (SymWordN term) = lowerWordTerm @n term

lowerInt :: forall n. (KnownNat n, 1 <= n) => SymIntN n -> LowerM SmvExpr
lowerInt (SymIntN term) = lowerIntTerm @n term

-- | Lower an integer term known to lie in @[low, high]@.
lowerIntegerRange :: Integer -> Integer -> SymInteger -> LowerM SmvExpr
lowerIntegerRange low high (SymInteger term) = lowerIntegerRangeTerm low high term

-- | Lower an integer term only when a finite bound can be derived statically.
lowerInteger :: SymInteger -> LowerM SmvExpr
lowerInteger (SymInteger term) =
  case integerTermBounds term of
    Just (low, high) -> lowerIntegerRangeTerm low high term
    Nothing -> throwLower ("integer term has no static finite bound for nuXmv: " ++ show term)

--------------------------------------------------------------------------------
-- Function (register / packet) entry points
--------------------------------------------------------------------------------

lowerBoolFunction
  :: forall w. (KnownNat w, 1 <= w) => Integer -> Integer -> (SymWordN w -~> SymBool) -> LowerM SmvExpr
lowerBoolFunction _low high (SymGeneralFun term) =
  lowerFunctionAssign @w SmvBoolean high parseBool False term

lowerWordFunction
  :: forall w n. (KnownNat w, 1 <= w, KnownNat n, 1 <= n) => Integer -> Integer -> (SymWordN w -~> SymWordN n) -> LowerM SmvExpr
lowerWordFunction _low high (SymGeneralFun term) =
  lowerFunctionAssign @w (SmvUnsignedWord (widthOf @n)) high (fmap fromInteger . parseWordLiteral) (0 :: WordN n) term

lowerIntFunction
  :: forall w n. (KnownNat w, 1 <= w, KnownNat n, 1 <= n) => Integer -> Integer -> (SymWordN w -~> SymIntN n) -> LowerM SmvExpr
lowerIntFunction _low high (SymGeneralFun term) =
  lowerFunctionAssign @w (SmvSignedWord (widthOf @n)) high (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) term

--------------------------------------------------------------------------------
-- Symbolic-array (register lane) entry points
--
-- src2 register lanes are 'SymArray' (the M2 swap), not the @-~>@ general
-- functions above. The underlying term is @Term (Array (WordN w) value)@, lowered
-- to SMV @array word[w] of <elem>@ via READ\/WRITE\/CONSTARRAY. Unlike the
-- register-function lowering, an array is total over its @WordN w@ key, so no
-- index in-bounds constraint is emitted.
--------------------------------------------------------------------------------

lowerBoolArray
  :: forall w. (KnownNat w, 1 <= w) => SymArray (SymWordN w) SymBool -> LowerM SmvExpr
lowerBoolArray (SymArray term) =
  lowerArrayBase @w SmvBoolean parseBool False term

lowerWordArray
  :: forall w n. (KnownNat w, 1 <= w, KnownNat n, 1 <= n) => SymArray (SymWordN w) (SymWordN n) -> LowerM SmvExpr
lowerWordArray (SymArray term) =
  lowerArrayBase @w (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) (0 :: WordN n) term

lowerIntArray
  :: forall w n. (KnownNat w, 1 <= w, KnownNat n, 1 <= n) => SymArray (SymWordN w) (SymIntN n) -> LowerM SmvExpr
lowerIntArray (SymArray term) =
  lowerArrayBase @w (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) term

-- | Lower an array-valued term (key @WordN w@, element type @elemTy@) into an
-- SMV array expression: a symbol becomes a bound array variable, a constant
-- array a CONSTARRAY, a store a WRITE, and a conditional a guarded case.
lowerArrayBase
  :: forall w value
   . (KnownNat w, 1 <= w, Eq value, Hashable value, SupportedNonFuncPrim value, SupportedPrim (Array (WordN w) value))
  => SmvType
  -> (String -> Either String value)
  -> value
  -> Term (Array (WordN w) value)
  -> LowerM SmvExpr
lowerArrayBase elemTy parseElem def = \case
  SymTerm typedSym -> bindSymArray @w elemTy parseElem def typedSym
  ConstArrayTerm _ valueTerm ->
    constArray (SmvWordArray (widthOf @w) elemTy) <$> lowerAnyTerm valueTerm
  ConTerm (Array overrides defValue) -> do
    defExpr <- lowerAnyTerm (conTerm defValue)
    let base = constArray (SmvWordArray (widthOf @w) elemTy) defExpr
    foldM
      (\acc (k, v) ->
         writeArray acc <$> lowerWordTerm @w (conTerm k) <*> lowerAnyTerm (conTerm v))
      base
      (HM.toList overrides)
  StoreTerm arrayTerm indexTerm valueTerm -> do
    case (castTerm @(Array (WordN w) value) arrayTerm, castTerm @(WordN w) indexTerm) of
      (Just arr, Just k) ->
        writeArray
          <$> lowerArrayBase @w elemTy parseElem def arr
          <*> lowerWordTerm @w k
          <*> lowerAnyTerm valueTerm
      _ -> unsupported "array store with mismatched key/element" arrayTerm
  ITETerm c t f -> do
    conditionExpr <- lowerBoolTerm c
    thenExpr <- withGuard conditionExpr (lowerArrayBase @w elemTy parseElem def t)
    elseExpr <- withGuard (notE conditionExpr) (lowerArrayBase @w elemTy parseElem def f)
    pure (ite conditionExpr thenExpr elseExpr)
  other -> unsupported "array" other

-- | Register an array symbol and return its SMV reference. The decode binding
-- reconstructs the concrete 'Array' from the per-cell trace assignments.
bindSymArray
  :: forall w knd value
   . (KnownNat w, 1 <= w, Eq value, Hashable value, SupportedNonFuncPrim value, SupportedPrim (Array (WordN w) value))
  => SmvType
  -> (String -> Either String value)
  -> value
  -> TypedSymbol knd (Array (WordN w) value)
  -> LowerM SmvExpr
bindSymArray elemTy parseElem def typedSym = do
  let name = showUntyped typedSym
  case castTypedSymbol typedSym :: Maybe (TypedAnySymbol (Array (WordN w) value)) of
    Nothing -> throwLower ("array symbol cannot be viewed as a model symbol: " ++ name)
    Just anySym -> do
      state <- get
      let binding =
            SymBinding
              { sbName = name
              , sbType = SmvWordArray (widthOf @w) elemTy
              , sbRole = lsRole state name
              , sbBind = symArrayBind @w name parseElem def anySym
              }
      modify' (\s -> s { lsBindings = Map.insert name binding (lsBindings s) })
      pure (var name)

symArrayBind
  :: forall w value
   . (KnownNat w, 1 <= w, Eq value, Hashable value, SupportedPrim (Array (WordN w) value))
  => String
  -> (String -> Either String value)
  -> value
  -> TypedAnySymbol (Array (WordN w) value)
  -> [(Maybe Integer, String)]
  -> Model
  -> Either String Model
symArrayBind name parseElem def anySym assignments model =
  case assignments of
    [(Nothing, valueText)]
      | Just elemText <- constArrayValue valueText -> do
          value <- labelErr name (parseElem elemText)
          pure (insertValue anySym (Arr.const value) model)
    _ -> do
      cells <- traverse cellOf assignments
      let array = foldl (\acc (idx, value) -> Arr.store acc (fromInteger idx) value) (Arr.const def) cells
      pure (insertValue anySym array model)
  where
    cellOf (Just idx, valueText) = (,) idx <$> labelErr name (parseElem valueText)
    cellOf (Nothing, _) = Left ("array symbol " ++ name ++ " received a non-indexed trace assignment")

--------------------------------------------------------------------------------
-- Symbol binding
--------------------------------------------------------------------------------

-- | Register the scalar symbol behind a 'SymTerm' and return its SMV reference.
bindSymbol
  :: forall knd t
   . SupportedPrim t
  => SmvType
  -> (String -> Either String t)
  -> TypedSymbol knd t
  -> LowerM SmvExpr
bindSymbol ty parse typedSym = do
  let name = showUntyped typedSym
  case castTypedSymbol typedSym :: Maybe (TypedAnySymbol t) of
    Nothing -> throwLower ("symbol cannot be viewed as a model symbol: " ++ name)
    Just anySym -> do
      state <- get
      let binding =
            SymBinding
              { sbName = name
              , sbType = ty
              , sbRole = lsRole state name
              , sbBind = \assignments model ->
                  case assignments of
                    [(Nothing, valueText)] ->
                      (\value -> insertValue anySym value model) <$> labelErr name (parse valueText)
                    _ ->
                      Left ("scalar symbol " ++ name ++ " received non-scalar trace assignments")
              }
      modify' (\s -> s { lsBindings = Map.insert name binding (lsBindings s) })
      pure (var name)

-- | Register an array (function) symbol and return its SMV reference. The
-- binding reconstructs a Grisette general function from the per-cell trace
-- assignments.
bindArray
  :: forall w knd value
   . (KnownNat w, 1 <= w, SupportedNonFuncPrim value, SupportedPrim (WordN w --> value))
  => SmvType
  -> (String -> Either String value)
  -> value
  -> TypedSymbol knd (WordN w --> value)
  -> LowerM SmvExpr
bindArray elemTy parseElem def typedSym = do
  let name = showUntyped typedSym
  case castTypedSymbol typedSym :: Maybe (TypedAnySymbol (WordN w --> value)) of
    Nothing -> throwLower ("function symbol cannot be viewed as a model symbol: " ++ name)
    Just anySym -> do
      state <- get
      let binding =
            SymBinding
              { sbName = name
              , sbType = SmvWordArray (widthOf @w) elemTy
              , sbRole = lsRole state name
              , sbBind = arrayBind @w name parseElem def anySym
              }
      modify' (\s -> s { lsBindings = Map.insert name binding (lsBindings s) })
      pure (var name)

arrayBind
  :: forall w value
   . (KnownNat w, 1 <= w, SupportedPrim value)
  => String
  -> (String -> Either String value)
  -> value
  -> TypedAnySymbol (WordN w --> value)
  -> [(Maybe Integer, String)]
  -> Model
  -> Either String Model
arrayBind name parseElem def anySym assignments model =
  case assignments of
    [(Nothing, valueText)]
      | Just elemText <- constArrayValue valueText -> do
          value <- labelErr name (parseElem elemText)
          let arg = freshArgSymbol [] :: TypedConstantSymbol (WordN w)
          pure (insertValue anySym (buildGeneralFun arg (conTerm value)) model)
    _ -> do
      cells <- traverse cellOf assignments
      let arg = freshArgSymbol [] :: TypedConstantSymbol (WordN w)
          argTerm = symTerm arg :: Term (WordN w)
          body =
            foldr
              (\(idx, value) acc -> pevalITETerm (pevalEqTerm argTerm (conTerm (fromInteger idx))) (conTerm value) acc)
              (conTerm def)
              cells
      pure (insertValue anySym (buildGeneralFun arg body) model)
  where
    cellOf (Just idx, valueText) = (,) idx <$> labelErr name (parseElem valueText)
    cellOf (Nothing, _) = Left ("array symbol " ++ name ++ " received a non-indexed trace assignment")

-- | nuXmv prints a whole word-array value (default array theory, no
-- @expand_wordarrays@) as a single @CONSTARRAY(typeof(v), <elem>)@ rather than
-- per-cell, when every cell holds the same value. Extract that uniform element
-- text (the last top-level argument), so an array binding can fill every cell
-- with it. Returns 'Nothing' for any other value shape (then the per-cell path
-- applies).
constArrayValue :: String -> Maybe String
constArrayValue raw = do
  afterName <- stripPrefix "CONSTARRAY" (dropWhile isSpace raw)
  args <- outerArgs (dropWhile isSpace afterName)
  case args of
    [] -> Nothing
    _ -> Just (trimSpace (last args))
  where
    trimSpace = f . f where f = reverse . dropWhile isSpace
    -- Comma-separated arguments at the top paren level of a leading "(...)".
    outerArgs ('(' : rest) = go (0 :: Int) "" [] rest
      where
        go _ _ _ [] = Nothing
        go depth cur acc (c : cs) =
          case c of
            ')' | depth == 0 -> Just (reverse (reverse cur : acc))
                | otherwise  -> go (depth - 1) (c : cur) acc cs
            '(' -> go (depth + 1) (c : cur) acc cs
            ',' | depth == 0 -> go depth "" (reverse cur : acc) cs
            _ -> go depth (c : cur) acc cs
    outerArgs _ = Nothing

-- | Prefix a trace-value parse error with the failing symbol's name, so a
-- type/representation mismatch points at the exact binding.
labelErr :: String -> Either String a -> Either String a
labelErr name = either (\e -> Left (name ++ ": " ++ e)) Right

-- | Register an internal finite integer-indexed array, such as packet.input.
bindIntegerArray
  :: forall knd value
   . (SupportedNonFuncPrim value, SupportedPrim (Integer --> value))
  => SmvType
  -> Integer
  -> Integer
  -> (String -> Either String value)
  -> value
  -> TypedSymbol knd (Integer --> value)
  -> LowerM SmvExpr
bindIntegerArray elemTy low high parseElem def typedSym = do
  let name = showUntyped typedSym
  case castTypedSymbol typedSym :: Maybe (TypedAnySymbol (Integer --> value)) of
    Nothing -> throwLower ("function symbol cannot be viewed as a model symbol: " ++ name)
    Just anySym -> do
      state <- get
      let binding =
            SymBinding
              { sbName = name
              , sbType = SmvRangeArray low high elemTy
              , sbRole = lsRole state name
              , sbBind = integerArrayBind name parseElem def anySym
              }
      modify' (\s -> s { lsBindings = Map.insert name binding (lsBindings s) })
      pure (var name)

integerArrayBind
  :: forall value
   . SupportedPrim value
  => String
  -> (String -> Either String value)
  -> value
  -> TypedAnySymbol (Integer --> value)
  -> [(Maybe Integer, String)]
  -> Model
  -> Either String Model
integerArrayBind name parseElem def anySym assignments model =
  case assignments of
    [(Nothing, valueText)]
      | Just elemText <- constArrayValue valueText -> do
          value <- labelErr name (parseElem elemText)
          let arg = freshArgSymbol [] :: TypedConstantSymbol Integer
          pure (insertValue anySym (buildGeneralFun arg (conTerm value)) model)
    _ -> do
      cells <- traverse cellOf assignments
      let arg = freshArgSymbol [] :: TypedConstantSymbol Integer
          argTerm = symTerm arg :: Term Integer
          body =
            foldr
              (\(idx, value) acc -> pevalITETerm (pevalEqTerm argTerm (conTerm idx)) (conTerm value) acc)
              (conTerm def)
              cells
      pure (insertValue anySym (buildGeneralFun arg body) model)
  where
    cellOf (Just idx, valueText) = (,) idx <$> labelErr name (parseElem valueText)
    cellOf (Nothing, _) = Left ("array symbol " ++ name ++ " received a non-indexed trace assignment")

--------------------------------------------------------------------------------
-- Scalar lowering
--------------------------------------------------------------------------------

lowerBoolTerm :: Term Bool -> LowerM SmvExpr
lowerBoolTerm = \case
  ConTerm value -> pure (bool value)
  SymTerm typedSym -> bindSymbol SmvBoolean parseBool typedSym
  NotTerm child -> notE <$> lowerBoolTerm child
  AndTerm lhs rhs -> andE <$> traverse lowerBoolTerm [lhs, rhs]
  OrTerm lhs rhs -> orE <$> traverse lowerBoolTerm [lhs, rhs]
  EqTerm lhs rhs -> eq <$> lowerAnyTerm lhs <*> lowerAnyTerm rhs
  DistinctTerm terms -> distinctE <$> traverse lowerAnyTerm (NE.toList terms)
  ITETerm c t f -> lowerIte lowerBoolTerm c t f
  LtOrdTerm lhs rhs -> SmvLt <$> lowerAnyTerm lhs <*> lowerAnyTerm rhs
  LeOrdTerm lhs rhs -> SmvLe <$> lowerAnyTerm lhs <*> lowerAnyTerm rhs
  BitCastTerm child -> SmvBoolCast <$> lowerAnyTerm child
  FromIntegralTerm child -> SmvBoolCast <$> lowerAnyTerm child
  SelectTerm (arrayTerm :: Term (Array kk Bool)) indexTerm ->
    withPrim @(Array kk Bool) $
      case bvTermView indexTerm of
        Just (WordView (k :: Term (WordN w))) ->
          case castTerm @(Array (WordN w) Bool) arrayTerm of
            Just arr -> do
              arrayExpr <- lowerArrayBase @w SmvBoolean parseBool False arr
              indexExpr <- lowerWordTerm @w k
              pure (readArray arrayExpr indexExpr)
            Nothing -> unsupported "boolean array select base" arrayTerm
        _ -> unsupported "non-word-indexed boolean array select" indexTerm
  ApplyTerm functionTerm indexTerm ->
    case bvTermView indexTerm of
      Just (WordView (i :: Term (WordN w))) ->
        case castTerm @(WordN w --> Bool) functionTerm of
          Just f -> lowerFunctionRead @w SmvBoolean parseBool False f i
          Nothing ->
            case (castTerm @(Integer --> Bool) functionTerm, castTerm @Integer indexTerm) of
              (Just f, Just i) -> lowerIntegerFunctionRead SmvBoolean parseBool False f i
              _ -> unsupported "non-finite-indexed boolean function application" functionTerm
      _ ->
        case (castTerm @(Integer --> Bool) functionTerm, castTerm @Integer indexTerm) of
          (Just f, Just i) -> lowerIntegerFunctionRead SmvBoolean parseBool False f i
          _ -> unsupported "non-finite-indexed boolean function application" functionTerm
  other -> unsupported "boolean" other

lowerWordTerm :: forall n. (KnownNat n, 1 <= n) => Term (WordN n) -> LowerM SmvExpr
lowerWordTerm = \case
  ConTerm value -> pure (word (widthOf @n) (toInteger value))
  SymTerm typedSym ->
    bindSymbol (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) typedSym
  ITETerm c t f -> lowerIte (lowerWordTerm @n) c t f
  AddNumTerm lhs rhs -> SmvAdd <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  NegNumTerm child -> SmvSub (word (widthOf @n) 0) <$> lowerWordTerm @n child
  MulNumTerm lhs rhs -> SmvMul <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  AndBitsTerm lhs rhs -> SmvBvAnd <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  OrBitsTerm lhs rhs -> SmvBvOr <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  XorBitsTerm lhs rhs -> SmvBvXor <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  ComplementBitsTerm child -> SmvBvNot <$> lowerWordTerm @n child
  ShiftLeftTerm lhs rhs ->
    dynamicWordShift (widthOf @n) (word (widthOf @n)) (word (widthOf @n) 0) SmvShiftLeft
      <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  ShiftRightTerm lhs rhs ->
    dynamicWordShift (widthOf @n) (word (widthOf @n)) (word (widthOf @n) 0) SmvShiftRight
      <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  BitCastTerm child -> SmvUnsigned <$> lowerAnyTerm child
  BVConcatTerm lhs rhs -> SmvConcat <$> lowerAnyTerm lhs <*> lowerAnyTerm rhs
  BVSelectTerm (ix :: Proxy ix) (selected :: Proxy selected) child -> do
    childExpr <- lowerAnyTerm child
    let lowBit = fromInteger (toInteger (natVal ix))
        highBit = lowBit + fromInteger (toInteger (natVal selected)) - 1
    pure (SmvSelect childExpr highBit lowBit)
  BVExtendTerm _ (target :: Proxy target) child ->
    SmvResize <$> lowerAnyTerm child <*> pure (fromInteger (toInteger (natVal target)))
  DivIntegralTerm lhs rhs -> SmvDiv <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  ModIntegralTerm lhs rhs -> SmvMod <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  QuotIntegralTerm lhs rhs -> SmvDiv <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  RemIntegralTerm lhs rhs -> SmvMod <$> lowerWordTerm @n lhs <*> lowerWordTerm @n rhs
  FromIntegralTerm child -> SmvUnsignedWordCast (widthOf @n) <$> lowerAnyTerm child
  SelectTerm (arrayTerm :: Term (Array kk (WordN n))) indexTerm ->
    withPrim @(Array kk (WordN n)) $
      case bvTermView indexTerm of
        Just (WordView (k :: Term (WordN w))) ->
          case castTerm @(Array (WordN w) (WordN n)) arrayTerm of
            Just arr -> do
              arrayExpr <- lowerArrayBase @w (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) (0 :: WordN n) arr
              indexExpr <- lowerWordTerm @w k
              pure (readArray arrayExpr indexExpr)
            Nothing -> unsupported "unsigned-word array select base" arrayTerm
        _ -> unsupported "non-word-indexed unsigned-word array select" indexTerm
  ApplyTerm functionTerm indexTerm ->
    case bvTermView indexTerm of
      Just (WordView (i :: Term (WordN w))) ->
        case castTerm @(WordN w --> WordN n) functionTerm of
          Just f ->
            lowerFunctionRead @w (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) (0 :: WordN n) f i
          Nothing ->
            case (castTerm @(Integer --> WordN n) functionTerm, castTerm @Integer indexTerm) of
              (Just f, Just i) ->
                lowerIntegerFunctionRead (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) (0 :: WordN n) f i
              _ -> unsupported "non-finite-indexed unsigned-word function application" functionTerm
      _ ->
        case (castTerm @(Integer --> WordN n) functionTerm, castTerm @Integer indexTerm) of
          (Just f, Just i) ->
            lowerIntegerFunctionRead (SmvUnsignedWord (widthOf @n)) (fmap fromInteger . parseWordLiteral) (0 :: WordN n) f i
          _ -> unsupported "non-finite-indexed unsigned-word function application" functionTerm
  other -> unsupported "unsigned word" other

lowerIntTerm :: forall n. (KnownNat n, 1 <= n) => Term (IntN n) -> LowerM SmvExpr
lowerIntTerm = \case
  ConTerm value -> pure (signedWord (widthOf @n) (toInteger value))
  SymTerm typedSym ->
    bindSymbol (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) typedSym
  ITETerm c t f -> lowerIte (lowerIntTerm @n) c t f
  AddNumTerm lhs rhs -> SmvAdd <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  NegNumTerm child -> SmvNeg <$> lowerIntTerm @n child
  MulNumTerm lhs rhs -> SmvMul <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  AndBitsTerm lhs rhs -> SmvBvAnd <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  OrBitsTerm lhs rhs -> SmvBvOr <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  XorBitsTerm lhs rhs -> SmvBvXor <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  ComplementBitsTerm child -> SmvBvNot <$> lowerIntTerm @n child
  ShiftLeftTerm lhs rhs ->
    dynamicWordShift (widthOf @n) (signedWord (widthOf @n)) (signedWord (widthOf @n) 0) SmvShiftLeft
      <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  ShiftRightTerm lhs rhs -> do
    lhsExpr <- lowerIntTerm @n lhs
    rhsExpr <- lowerIntTerm @n rhs
    pure
      ( dynamicWordShift (widthOf @n) (signedWord (widthOf @n))
          (signedRightShiftOutOfRange (widthOf @n) lhsExpr) SmvShiftRight lhsExpr rhsExpr
      )
  BitCastTerm child -> SmvSigned <$> lowerAnyTerm child
  BVConcatTerm lhs rhs -> SmvSigned <$> (SmvConcat <$> lowerAnyTerm lhs <*> lowerAnyTerm rhs)
  BVSelectTerm (ix :: Proxy ix) (selected :: Proxy selected) child -> do
    childExpr <- lowerAnyTerm child
    let lowBit = fromInteger (toInteger (natVal ix))
        highBit = lowBit + fromInteger (toInteger (natVal selected)) - 1
    pure (SmvSigned (SmvSelect childExpr highBit lowBit))
  BVExtendTerm _ (target :: Proxy target) child ->
    SmvResize <$> lowerAnyTerm child <*> pure (fromInteger (toInteger (natVal target)))
  DivIntegralTerm lhs rhs -> SmvDiv <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  ModIntegralTerm lhs rhs -> SmvMod <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  QuotIntegralTerm lhs rhs -> SmvDiv <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  RemIntegralTerm lhs rhs -> SmvMod <$> lowerIntTerm @n lhs <*> lowerIntTerm @n rhs
  FromIntegralTerm child -> SmvSignedWordCast (widthOf @n) <$> lowerAnyTerm child
  SelectTerm (arrayTerm :: Term (Array kk (IntN n))) indexTerm ->
    withPrim @(Array kk (IntN n)) $
      case bvTermView indexTerm of
        Just (WordView (k :: Term (WordN w))) ->
          case castTerm @(Array (WordN w) (IntN n)) arrayTerm of
            Just arr -> do
              arrayExpr <- lowerArrayBase @w (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) arr
              indexExpr <- lowerWordTerm @w k
              pure (readArray arrayExpr indexExpr)
            Nothing -> unsupported "signed-word array select base" arrayTerm
        _ -> unsupported "non-word-indexed signed-word array select" indexTerm
  ApplyTerm functionTerm indexTerm ->
    case bvTermView indexTerm of
      Just (WordView (i :: Term (WordN w))) ->
        case castTerm @(WordN w --> IntN n) functionTerm of
          Just f ->
            lowerFunctionRead @w (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) f i
          Nothing ->
            case (castTerm @(Integer --> IntN n) functionTerm, castTerm @Integer indexTerm) of
              (Just f, Just i) ->
                lowerIntegerFunctionRead (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) f i
              _ -> unsupported "non-finite-indexed signed-word function application" functionTerm
      _ ->
        case (castTerm @(Integer --> IntN n) functionTerm, castTerm @Integer indexTerm) of
          (Just f, Just i) ->
            lowerIntegerFunctionRead (SmvSignedWord (widthOf @n)) (fmap fromInteger . parseSignedLiteral) (0 :: IntN n) f i
          _ -> unsupported "non-finite-indexed signed-word function application" functionTerm
  other -> unsupported "signed word" other

lowerIntegerRangeTerm :: Integer -> Integer -> Term Integer -> LowerM SmvExpr
lowerIntegerRangeTerm low high = \case
  ConTerm value -> pure (int value)
  SymTerm typedSym -> bindSymbol (SmvSubrange low high) parseInteger typedSym
  ITETerm c t f -> lowerIte (lowerIntegerRangeTerm low high) c t f
  AddNumTerm lhs rhs -> SmvAdd <$> rec lhs <*> rec rhs
  NegNumTerm child -> SmvNeg <$> rec child
  MulNumTerm lhs rhs -> SmvMul <$> rec lhs <*> rec rhs
  DivIntegralTerm lhs rhs -> haskellDiv (int 0) (int 1) <$> rec lhs <*> rec rhs
  ModIntegralTerm lhs rhs -> haskellMod (int 0) (int 1) <$> rec lhs <*> rec rhs
  QuotIntegralTerm lhs rhs -> SmvDiv <$> rec lhs <*> rec rhs
  RemIntegralTerm lhs rhs -> SmvMod <$> rec lhs <*> rec rhs
  FromIntegralTerm child -> toInt <$> lowerAnyTerm child
  ApplyTerm functionTerm indexTerm ->
    case (castTerm @(Integer --> Integer) functionTerm, castTerm @Integer indexTerm) of
      (Just f, Just i) -> lowerIntegerFunctionRead (SmvSubrange low high) parseInteger 0 f i
      _ -> unsupported "non-finite-indexed integer function application" functionTerm
  other -> unsupported "ranged integer" other
  where
    rec = lowerIntegerRangeTerm low high

-- | Lower a conditional, guarding each branch so any bounds constraint emitted
-- inside it only fires on that branch.
lowerIte :: (Term t -> LowerM SmvExpr) -> Term Bool -> Term t -> Term t -> LowerM SmvExpr
lowerIte lowerChild condition thenTerm elseTerm = do
  conditionExpr <- lowerBoolTerm condition
  case conditionExpr of
    SmvBool True -> lowerChild thenTerm
    SmvBool False -> lowerChild elseTerm
    _ ->
      ite conditionExpr
        <$> withGuard conditionExpr (lowerChild thenTerm)
        <*> withGuard (notE conditionExpr) (lowerChild elseTerm)

-- | Dispatch a term of statically unknown scalar type.
lowerAnyTerm :: forall t. SupportedPrim t => Term t -> LowerM SmvExpr
lowerAnyTerm term
  | Just boolTerm <- castTerm @Bool term = lowerBoolTerm boolTerm
  | Just integerTerm <- castTerm @Integer term = lowerInteger (SymInteger integerTerm)
  | otherwise =
      case bvTermView term of
        Just (WordView (wordTerm :: Term (WordN n))) -> lowerWordTerm @n wordTerm
        Just (IntView (intTerm :: Term (IntN n))) -> lowerIntTerm @n intTerm
        Nothing -> unsupported "scalar" term

--------------------------------------------------------------------------------
-- Function lowering
--------------------------------------------------------------------------------

-- | Lower a function-valued term being assigned to a register lane (key domain
-- @WordN w@, element type @elemTy@), to an SMV word-array expression. The lane
-- size is @high + 1@; index reads emit an explicit @k <= high@ bound whenever
-- @high@ is below the full word range.
lowerFunctionAssign
  :: forall w value
   . (KnownNat w, 1 <= w, SupportedNonFuncPrim value, SupportedPrim (WordN w --> value))
  => SmvType
  -> Integer
  -> (String -> Either String value)
  -> value
  -> Term (WordN w --> value)
  -> LowerM SmvExpr
lowerFunctionAssign elemTy high parseElem def = \case
  SymTerm typedSym -> bindArray @w elemTy parseElem def typedSym
  ITETerm c t f -> do
    conditionExpr <- lowerBoolTerm c
    thenExpr <- withGuard conditionExpr (lowerFunctionAssign @w elemTy high parseElem def t)
    elseExpr <- withGuard (notE conditionExpr) (lowerFunctionAssign @w elemTy high parseElem def f)
    pure (ite conditionExpr thenExpr elseExpr)
  ConTerm (GeneralFun arg body) -> lowerFunctionBody @w elemTy high parseElem def arg body
  other -> unsupported "function assignment" other

-- | Lower the body of a general function (one bound argument) into array reads,
-- writes and constant arrays.
lowerFunctionBody
  :: forall w value
   . (KnownNat w, 1 <= w, SupportedNonFuncPrim value, SupportedPrim (WordN w --> value))
  => SmvType
  -> Integer
  -> (String -> Either String value)
  -> value
  -> TypedConstantSymbol (WordN w)
  -> Term value
  -> LowerM SmvExpr
lowerFunctionBody elemTy high parseElem def arg = \case
  ApplyTerm functionTerm indexTerm
    | Just f <- castTerm @(WordN w --> value) functionTerm
    , Just i <- castTerm @(WordN w) indexTerm
    , i == symTerm arg ->
        lowerFunctionAssign @w elemTy high parseElem def f
  ITETerm cond thenTerm elseTerm
    | Just writeIndex <- writeConditionIndex arg cond -> do
        baseExpr <- lowerFunctionBody @w elemTy high parseElem def arg elseTerm
        indexExpr <- lowerIndex @w high writeIndex
        valueExpr <- lowerAnyTerm thenTerm
        pure (writeArray baseExpr indexExpr valueExpr)
  ITETerm cond thenTerm elseTerm
    | not (termMentionsArg arg cond) -> do
        conditionExpr <- lowerBoolTerm cond
        thenExpr <- withGuard conditionExpr (lowerFunctionBody @w elemTy high parseElem def arg thenTerm)
        elseExpr <- withGuard (notE conditionExpr) (lowerFunctionBody @w elemTy high parseElem def arg elseTerm)
        pure (ite conditionExpr thenExpr elseExpr)
    | otherwise -> unsupported "index-dependent function condition" cond
  body
    | not (termMentionsArg arg body) -> do
        valueExpr <- lowerAnyTerm body
        pure (constArray (SmvWordArray (widthOf @w) elemTy) valueExpr)
    | otherwise -> unsupported "index-dependent function body" body

-- | Lower a function read @f # i@.
lowerFunctionRead
  :: forall w value
   . (KnownNat w, 1 <= w, SupportedNonFuncPrim value, SupportedPrim (WordN w --> value))
  => SmvType
  -> (String -> Either String value)
  -> value
  -> Term (WordN w --> value)
  -> Term (WordN w)
  -> LowerM SmvExpr
lowerFunctionRead elemTy parseElem def functionTerm indexTerm =
  case functionTerm of
    SymTerm typedSym -> do
      let name = showUntyped typedSym
      high <- functionHigh name
      arrayExpr <- bindArray @w elemTy parseElem def typedSym
      indexExpr <- lowerIndex @w high indexTerm
      pure (readArray arrayExpr indexExpr)
    ITETerm c t f -> do
      conditionExpr <- lowerBoolTerm c
      thenExpr <- withGuard conditionExpr (lowerFunctionRead @w elemTy parseElem def t indexTerm)
      elseExpr <- withGuard (notE conditionExpr) (lowerFunctionRead @w elemTy parseElem def f indexTerm)
      pure (ite conditionExpr thenExpr elseExpr)
    other -> unsupported "function read base" other

-- | The declared upper index bound (size - 1) of a register/packet symbol.
functionHigh :: String -> LowerM Integer
functionHigh name = do
  state <- get
  case Map.lookup name (lsFunctions state) of
    Just (_low, high) -> pure high
    Nothing -> throwLower ("function symbol used without a declared finite index range: " ++ name)

functionRange :: String -> LowerM (Integer, Integer)
functionRange name = do
  state <- get
  case Map.lookup name (lsFunctions state) of
    Just range -> pure range
    Nothing -> throwLower ("function symbol used without a declared finite index range: " ++ name)

-- | Lower a word index, emitting a @k <= high@ in-bounds constraint unless the
-- declared size already fills the word range.
lowerIndex :: forall w. (KnownNat w, 1 <= w) => Integer -> Term (WordN w) -> LowerM SmvExpr
lowerIndex high indexTerm = do
  indexExpr <- lowerWordTerm @w indexTerm
  if high >= 2 ^ widthOf @w - 1
    then pure ()
    else addConstraint (SmvLe indexExpr (word (widthOf @w) high))
  pure indexExpr

writeConditionIndex
  :: forall w. (KnownNat w, 1 <= w) => TypedConstantSymbol (WordN w) -> Term Bool -> Maybe (Term (WordN w))
writeConditionIndex arg = \case
  EqTerm lhs rhs
    | Just lhsW <- castTerm @(WordN w) lhs
    , Just rhsW <- castTerm @(WordN w) rhs
    , lhsW == argTerm -> Just rhsW
    | Just lhsW <- castTerm @(WordN w) lhs
    , Just rhsW <- castTerm @(WordN w) rhs
    , rhsW == argTerm -> Just lhsW
  _ -> Nothing
  where
    argTerm = symTerm arg

termMentionsArg
  :: forall w t. (KnownNat w, 1 <= w, SupportedNonFuncPrim t) => TypedConstantSymbol (WordN w) -> Term t -> Bool
termMentionsArg arg term =
  case ( extractTerm mempty term :: Maybe (HashSet.HashSet SomeTypedAnySymbol)
       , castTypedSymbol arg :: Maybe (TypedAnySymbol (WordN w))
       ) of
    (Just symbols, Just anyArg) -> HashSet.member (someTypedSymbol anyArg) symbols
    _ -> True

-- | Lower a read from an internal finite integer-indexed array.
lowerIntegerFunctionRead
  :: forall value
   . (SupportedNonFuncPrim value, SupportedPrim (Integer --> value))
  => SmvType
  -> (String -> Either String value)
  -> value
  -> Term (Integer --> value)
  -> Term Integer
  -> LowerM SmvExpr
lowerIntegerFunctionRead elemTy parseElem def functionTerm indexTerm =
  case functionTerm of
    SymTerm typedSym -> do
      let name = showUntyped typedSym
      (low, high) <- functionRange name
      arrayExpr <- bindIntegerArray elemTy low high parseElem def typedSym
      indexExpr <- lowerIntegerIndex low high indexTerm
      pure (readArray arrayExpr indexExpr)
    ITETerm c t f -> do
      conditionExpr <- lowerBoolTerm c
      thenExpr <- withGuard conditionExpr (lowerIntegerFunctionRead elemTy parseElem def t indexTerm)
      elseExpr <- withGuard (notE conditionExpr) (lowerIntegerFunctionRead elemTy parseElem def f indexTerm)
      pure (ite conditionExpr thenExpr elseExpr)
    other -> unsupported "integer-indexed function read base" other

lowerIntegerIndex :: Integer -> Integer -> Term Integer -> LowerM SmvExpr
lowerIntegerIndex low high indexTerm = do
  indexExpr <- lowerIntegerRangeTerm low high indexTerm
  if integerTermAlwaysInBounds low high indexTerm
    then pure ()
    else addConstraint (indexInBounds low high indexExpr)
  pure indexExpr

--------------------------------------------------------------------------------
-- Constraints
--------------------------------------------------------------------------------

addConstraint :: SmvExpr -> LowerM ()
addConstraint constraint =
  modify' $ \state ->
    let guard = andE (reverse (lsConstraintGuards state))
        guarded =
          case guard of
            SmvBool True -> constraint
            _ -> orE [notE guard, constraint]
    in state { lsConstraints = guarded : lsConstraints state }

withGuard :: SmvExpr -> LowerM a -> LowerM a
withGuard guard action = do
  modify' (\state -> state { lsConstraintGuards = guard : lsConstraintGuards state })
  result <- action
  modify' (\state -> state { lsConstraintGuards = drop 1 (lsConstraintGuards state) })
  pure result

indexInBounds :: Integer -> Integer -> SmvExpr -> SmvExpr
indexInBounds low high indexExpr =
  andE [SmvLe (int low) indexExpr, SmvLe indexExpr (int high)]

--------------------------------------------------------------------------------
-- Bound inference
--------------------------------------------------------------------------------

-- | Sound finite interval for an integer term, when derivable.
integerTermBounds :: Term Integer -> Maybe (Integer, Integer)
integerTermBounds = \case
  ConTerm value -> Just (value, value)
  FromIntegralTerm child -> bvTermBounds child
  AddNumTerm lhs rhs -> do
    (ll, lh) <- integerTermBounds lhs
    (rl, rh) <- integerTermBounds rhs
    Just (ll + rl, lh + rh)
  NegNumTerm child -> do
    (low, high) <- integerTermBounds child
    Just (negate high, negate low)
  MulNumTerm lhs rhs -> do
    (ll, lh) <- integerTermBounds lhs
    (rl, rh) <- integerTermBounds rhs
    let corners = [ll * rl, ll * rh, lh * rl, lh * rh]
    Just (minimum corners, maximum corners)
  ITETerm _ thenTerm elseTerm -> do
    (tl, th) <- integerTermBounds thenTerm
    (fl, fh) <- integerTermBounds elseTerm
    Just (min tl fl, max th fh)
  _ -> Nothing

integerTermAlwaysInBounds :: Integer -> Integer -> Term Integer -> Bool
integerTermAlwaysInBounds low high term =
  case integerTermBounds term of
    Just (termLow, termHigh) -> low <= termLow && termHigh <= high
    Nothing -> False

bvTermBounds :: SupportedPrim t => Term t -> Maybe (Integer, Integer)
bvTermBounds term =
  case bvTermView term of
    Just (WordView (_ :: Term (WordN n))) -> Just (0, 2 ^ widthOf @n - 1)
    Just (IntView (_ :: Term (IntN n))) ->
      let w = widthOf @n in Just (negate (2 ^ (w - 1)), 2 ^ (w - 1) - 1)
    Nothing -> Nothing

--------------------------------------------------------------------------------
-- Pure SMV helpers
--------------------------------------------------------------------------------

distinctE :: [SmvExpr] -> SmvExpr
distinctE expressions =
  andE [neq lhs rhs | (idx, lhs) <- indexed, rhs <- drop (idx + 1) expressions]
  where
    indexed = zip [0 :: Int ..] expressions

dynamicWordShift
  :: Int
  -> (Integer -> SmvExpr)
  -> SmvExpr
  -> (SmvExpr -> SmvExpr -> SmvExpr)
  -> SmvExpr
  -> SmvExpr
  -> SmvExpr
dynamicWordShift valueWidth amountConst outOfRange shiftOp lhs rhs =
  foldr shiftCase outOfRange [0 .. valueWidth - 1]
  where
    shiftCase amount fallback =
      ite (eq rhs (amountConst (toInteger amount))) (shiftOp lhs (int (toInteger amount))) fallback

signedRightShiftOutOfRange :: Int -> SmvExpr -> SmvExpr
signedRightShiftOutOfRange valueWidth lhs =
  ite
    (eq (SmvSelect lhs (valueWidth - 1) (valueWidth - 1)) (word 1 1))
    (signedWord valueWidth (-1))
    (signedWord valueWidth 0)

haskellDiv :: SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr
haskellDiv zero one lhs rhs =
  ite needsFloorAdjustment (SmvSub quotient one) quotient
  where
    quotient = SmvDiv lhs rhs
    remainder = SmvMod lhs rhs
    needsFloorAdjustment =
      andE [neq remainder zero, neq (SmvLt remainder zero) (SmvLt rhs zero)]

haskellMod :: SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr
haskellMod zero one lhs rhs =
  SmvSub lhs (SmvMul (haskellDiv zero one lhs rhs) rhs)

--------------------------------------------------------------------------------
-- Reflection helpers
--------------------------------------------------------------------------------

castTerm :: forall b a. (R.Typeable a, R.Typeable b) => Term a -> Maybe (Term b)
castTerm term =
  case R.eqTypeRep (R.typeRep @a) (R.typeRep @b) of
    Just R.HRefl -> Just term
    Nothing -> Nothing

data BVView where
  WordView :: (KnownNat n, 1 <= n) => Term (WordN n) -> BVView
  IntView :: (KnownNat n, 1 <= n) => Term (IntN n) -> BVView

bvTermView :: forall a. SupportedPrim a => Term a -> Maybe BVView
bvTermView term =
  case R.typeRep @a of
    R.App base _ ->
      case (R.eqTypeRep base (R.typeRep @WordN), R.eqTypeRep base (R.typeRep @IntN)) of
        (Just R.HRefl, _) -> withPrim @a (Just (WordView term))
        (_, Just R.HRefl) -> withPrim @a (Just (IntView term))
        _ -> Nothing
    _ -> Nothing

unsupported :: Show a => String -> a -> LowerM b
unsupported context term =
  throwLower ("unsupported " ++ context ++ " term for nuXmv: " ++ show term)

widthOf :: forall n. KnownNat n => Int
widthOf = fromInteger (toInteger (natVal (Proxy @n)))

--------------------------------------------------------------------------------
-- Trace value parsing (SMV literal forms -> concrete values)
--------------------------------------------------------------------------------

parseBool :: String -> Either String Bool
parseBool = \case
  "TRUE" -> Right True
  "FALSE" -> Right False
  other -> Left ("expected boolean trace value, got " ++ show other)

parseInteger :: String -> Either String Integer
parseInteger text =
  case reads text of
    [(value, "")] -> Right value
    _ -> Left ("expected integer trace value, got " ++ show text)

-- | Parse an unsigned word literal @0ud<width>_<value>@ or a plain decimal.
-- nuXmv prints @unsigned word[1]@ constants in boolean notation (notably inside
-- @CONSTARRAY@): @FALSE@ = @0ub1 0@ and @TRUE@ = @0ub1 1@, so accept those too.
parseWordLiteral :: String -> Either String Integer
parseWordLiteral text =
  case text of
    "FALSE" -> Right 0
    "TRUE" -> Right 1
    _ ->
      case break (== '_') text of
        (prefix, '_' : valueText)
          | take 3 prefix == "0ud" -> parseInteger valueText
        _ -> parseInteger text

-- | Parse a signed word literal @[-]0sd<width>_<value>@ or a plain decimal.
parseSignedLiteral :: String -> Either String Integer
parseSignedLiteral text =
  case text of
    '-' : rest -> negate <$> magnitude rest
    _ -> magnitude text
  where
    magnitude t =
      case break (== '_') t of
        (prefix, '_' : valueText)
          | take 3 prefix == "0sd" -> parseInteger valueText
        _ -> parseInteger t
