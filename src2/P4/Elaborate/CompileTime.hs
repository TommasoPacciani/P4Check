{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | §18.2 compile-time evaluation: ONE structural walk ('foldExpr') over the
-- surface expression grammar, parameterized over a leaf-resolver record
-- ('LeafEnv') so the SAME walk and the SAME 'Runtime.ValueOps' operator
-- semantics serve both the expression-level fold (backed by a full 'Ctx', wired
-- in 'Elaborate') and (§18 Step 5) width/size folding inside 'resolveType'
-- (backed by a 'TypeScope'). The engine is 'Ctx'-free and 'MonadError'-poly so
-- it runs during declaration collection (before any 'Ctx' exists) as well as in
-- 'Elab'. The result is the binding-time tier and, where determinable in the
-- current environment, the compile-time 'Value' at mode @'C@.
module Elaborate.CompileTime
  ( CT
  , LeafEnv(..)
  , foldExpr
  , ctThrow
  , ctkIntWith
  , enumValueCT
  , integerOfValue
  , litValue
  , sizeMethod
  ) where

import           Control.Monad.Except (MonadError, throwError, liftEither)
import           Data.Functor.Identity (Identity(..))
import           Data.Maybe (fromMaybe)
import           Grisette (bv, unarySomeBV)
import           Grisette.Unified (EvalModeTag(..))
import qualified Surface.Ast as P4
import           Foundation.Type (VType(..), ValType, P4ErrorName(..))
import           Runtime.Value (Value(..))
import           Runtime.Value.Conversion (valueToType)
import qualified Runtime.ValueOps as VO
import           Runtime.ValueOps (KThrow(..), SizeBound(..))
import           Elaborate.Base
  ( BindingTime(..), TypeError(..), ResolvedTy, requireVal, ensureGround )

-- | A compile-time fold result (§18.1): the binding-time tier, and the concrete
-- value when it is determinable in the current environment.
type CT = (BindingTime, Maybe (Value 'C))

-- | The environment-dependent half of the fold. 'leResolve' recognizes and
-- resolves the forms that need an environment (names, enum/error members,
-- header-stack @.size@, the @minSizeInBits@ family); returning 'Nothing' falls
-- through to the structural cases. It is handed the recursive fold ('go') for
-- the few forms that recurse. 'leTypeRef' resolves a cast's target type.
data LeafEnv m = LeafEnv
  { leResolve :: (P4.Expression -> m CT) -> P4.Expression -> Maybe (m CT)
  , leTypeRef :: P4.TypeRef -> m ResolvedTy
  }

-- | The kernel error raiser for compile-time evaluation: an
-- ill-formed-but-CTK operation (e.g. @1/0@) becomes a 'CompileTimeEvalError'.
ctThrow :: KThrow (Either TypeError)
ctThrow = KThrow (Left . CompileTimeEvalError)

-- | The single structural walk: try the env-dependent resolver first, else the
-- env-independent structural cases.
foldExpr :: MonadError TypeError m => LeafEnv m -> P4.Expression -> m CT
foldExpr env = go
  where
    go e = fromMaybe (structural env go e) (leResolve env go e)

--------------------------------------------------------------------------------
-- Structural (environment-independent) cases
--------------------------------------------------------------------------------

-- | Binding time of an operator result is the join (least-known, '<=' lattice =
-- 'max') of its operands; the value is 'Just' iff every operand has a value and
-- the kernel op succeeds (a CTK failure throws via 'ctThrow').
structural :: MonadError TypeError m
           => LeafEnv m -> (P4.Expression -> m CT) -> P4.Expression -> m CT
structural env go = \case
  P4.Literal v -> pure (LocalCtk, Just (litValue v))

  P4.UnaryOperation op a -> do
    (bt, mv) <- go (P4.locVal a)
    mv' <- liftEither (traverse (VO.unOp ctThrow op) mv)
    pure (bt, mv')

  -- field access (struct/header/union); enum/error/size members are caught by
  -- the leaf resolver before control reaches here.
  P4.BinaryOperation P4.Member b (P4.Located _ (P4.NameUsage (P4.NameRef False f))) -> do
    (bt, mv) <- go (P4.locVal b)
    mv' <- liftEither (traverse (\v -> VO.projectField ctThrow v f) mv)
    pure (bt, mv')

  P4.BinaryOperation op l r -> do
    (bl, ml) <- go (P4.locVal l)
    (br, mr) <- go (P4.locVal r)
    -- P4 spec sec-implicit-casts: a binary operation (EXCEPT shifts and
    -- concatenation) combining an arbitrary-precision `int` operand with a
    -- fixed-width operand implicitly casts the `int` to the fixed-width peer's
    -- type. The `int` adopts the sibling's type, never the reverse, matching
    -- p4c's binaryArith.
    let reconcile a b
          | op == P4.Concat = Right (a, b)
          | otherwise = case (a, b) of
              (VInteger{}, VBits{})    -> (,) <$> VO.castValue ctThrow a (valueToType b) <*> pure b
              (VInteger{}, VInt{})     -> (,) <$> VO.castValue ctThrow a (valueToType b) <*> pure b
              (VBits{},    VInteger{}) -> (,) a <$> VO.castValue ctThrow b (valueToType a)
              (VInt{},     VInteger{}) -> (,) a <$> VO.castValue ctThrow b (valueToType a)
              _                        -> Right (a, b)
    mv <- liftEither $ case (ml, mr) of
            (Just lv, Just rv)
              -- §8.9.2 shifts: when both operands fold, the amount is a known
              -- non-negative integer; shift via the checked known-amount kernel
              -- ('shiftByKnownInteger'), never the generic 'binOp' (which has no
              -- arbitrary-precision shift and must not admit a runtime int-amount
              -- shift). A non-CTK amount never reaches here — 'mr' is 'Nothing'.
              | op `elem` [P4.ShiftLeft, P4.ShiftRight] ->
                  case integerOfValue rv of
                    Just k  -> Just <$> VO.shiftByKnownInteger ctThrow op lv k
                    Nothing -> Left (CompileTimeEvalError
                                 "compile-time shift amount is not a known integer")
              | otherwise -> do (lv', rv') <- reconcile lv rv
                                Just <$> VO.binOp ctThrow op lv' rv'
            _                  -> pure Nothing
    pure (max bl br, mv)

  P4.Cast tr a -> do
    (bt, mv) <- go (P4.locVal a)
    rt       <- leTypeRef env (P4.locVal tr)
    t        <- ensureGround (P4.locPos tr) =<< requireVal (P4.locPos tr) rt
    mv'      <- liftEither (traverse (\v -> VO.castValue ctThrow v t) mv)
    pure (bt, mv')

  P4.Ternary c te ee -> do
    (bc, mc) <- go (P4.locVal c)
    (bt, mt) <- go (P4.locVal te)
    (be, me) <- go (P4.locVal ee)
    mv <- liftEither $ case (mc, mt, me) of
            (Just cv, Just tv, Just ev) -> Just <$> VO.ternary ctThrow cv tv ev
            _                           -> pure Nothing
    pure (maximum [bc, bt, be], mv)

  P4.Slice b hiE loE -> do
    (bb, mb) <- go (P4.locVal b)
    (bh, mh) <- go (P4.locVal hiE)
    (blo, ml) <- go (P4.locVal loE)
    mv <- liftEither $ case (mb, mh >>= integerOfValue, ml >>= integerOfValue) of
            (Just bvv, Just hi, Just lo) -> Just <$> VO.slice ctThrow bvv (fromInteger hi) (fromInteger lo)
            _                            -> pure Nothing
    pure (maximum [bb, bh, blo], mv)

  P4.Tuple es -> do
    rs <- mapM (go . P4.locVal) es
    pure (foldr max LocalCtk (map fst rs), VTuple <$> traverse snd rs)

  -- only tuple indexing is compile-time; header-stack contents are runtime.
  P4.Index b i -> do
    (bb, mb) <- go (P4.locVal b)
    (bi, mi) <- go (P4.locVal i)
    mv <- liftEither $ case (mb, mi >>= integerOfValue) of
            (Just aggv, Just k) -> Just <$> VO.indexTuple ctThrow aggv k
            _                   -> pure Nothing
    pure (max bb bi, mv)

  -- default, _, dots, range, mask, snapshot, hit, non-size calls,
  -- assign-with-operation: not a §18.1 compile-time value form.
  _ -> pure (Dynamic, Nothing)

--------------------------------------------------------------------------------
-- Leaf helpers
--------------------------------------------------------------------------------

-- | A surface literal to its mode-@'C@ value.
litValue :: P4.Value -> Value 'C
litValue = \case
  P4.VBool b   -> VBool True b
  P4.VString s -> VString True (Identity s)
  P4.VInt il   -> case P4.p4IntWidth il of
    Just (P4.Unsigned w) -> VBits True (bv (fromInteger w) (P4.p4IntValue il))
    Just (P4.Signed w)   -> VInt True w (P4.p4IntValue il)
    Nothing              -> VInteger True (P4.p4IntValue il)

-- | The integer carried by a numeric compile-time value, if any.
integerOfValue :: Value 'C -> Maybe Integer
integerOfValue = \case
  VInteger _ i -> Just i
  VInt _ _ i   -> Just i
  VBits _ b    -> Just (unarySomeBV toInteger (const 0) b)
  _            -> Nothing

-- | A serializable enum member's underlying value (plain enums carry no bit
-- value, but are still local-CTK).
enumValueCT :: Integer -> VType v -> Maybe (Value 'C)
enumValueCT val = \case
  TEnum _ _ (Just (TBits w)) -> Just (VBits True (bv (fromInteger w) val))
  TEnum _ _ (Just (TInt w))  -> Just (VInt True w val)
  _                          -> Nothing

-- | The @minSizeInBits@-family selector: which bound, and whether bytes.
sizeMethod :: String -> Maybe (SizeBound, Bool)
sizeMethod = \case
  "minSizeInBits"  -> Just (SizeMin, False)
  "minSizeInBytes" -> Just (SizeMin, True)
  "maxSizeInBits"  -> Just (SizeMax, False)
  "maxSizeInBytes" -> Just (SizeMax, True)
  _                -> Nothing

--------------------------------------------------------------------------------
-- Consumer entry point
--------------------------------------------------------------------------------

-- | Require an expression to fold to a LOCAL compile-time-known integer against
-- an arbitrary leaf environment (widths/header-stack size with a 'TypeScope'
-- resolver; slice bounds/shift amount/array index/table size with a 'Ctx' one).
ctkIntWith :: MonadError TypeError m => LeafEnv m -> P4.Expression -> m Integer
ctkIntWith env e = do
  (bt, mv) <- foldExpr env e
  case mv of
    Just v | bt <= LocalCtk, Just i <- integerOfValue v -> pure i
    _ -> throwError (CompileTimeEvalError ("expected a local compile-time-known integer: " ++ show e))
