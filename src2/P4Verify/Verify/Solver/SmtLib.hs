{-# LANGUAGE GHC2024 #-}

-- | SMV → SMT-LIB lowering. 'SmvType' maps to an SMT sort and 'SmvExpr' to an
-- SMT-LIB term. Unlike SMV's overloaded operators, SMT-LIB is sorted: @+@ vs
-- @bvadd@, @<@ vs @bvult@\/@bvslt@ are chosen by the inferred operand sort. The
-- renderer is therefore type-directed — it returns the term together with its
-- sort — and fails loud ('Left') on an ill-sorted or unsupported node, so the
-- CHC encoder can degrade to the nuXmv fallback rather than emit unsound SMT.
module Verify.Solver.SmtLib
  ( VarSorts
  , sortOf
  , renderTerm
  ) where

import Verify.NuXmv.Syntax

-- | Sorts of the free SMV variables, by raw (pre-'smvIdent') name.
type VarSorts = String -> Maybe SmvType

-- | The SMT sort for an SMV type. Counter\/meter lanes are unbounded 'Int';
-- registers are bit-vectors; register banks are arrays.
sortOf :: SmvType -> String
sortOf = \case
  SmvBoolean          -> "Bool"
  SmvInteger          -> "Int"
  SmvSubrange _ _     -> "Int"
  SmvUnsignedWord w   -> bvSort w
  SmvSignedWord w     -> bvSort w
  SmvRangeArray _ _ e -> "(Array Int " <> sortOf e <> ")"
  SmvWordArray iw e   -> "(Array " <> bvSort iw <> " " <> sortOf e <> ")"
  where
    bvSort w = "(_ BitVec " <> show w <> ")"

-- | Render an SMV expression as an SMT-LIB term plus its inferred sort. The
-- current-state reference @SmvVar n@ becomes @smvIdent n@; the post-state
-- reference @SmvNext n@ becomes the primed @smvIdent n ++ "!"@.
renderTerm :: VarSorts -> SmvExpr -> Either String (String, SmvType)
renderTerm env = go
  where
    go :: SmvExpr -> Either String (String, SmvType)
    go = \case
      SmvVar n  -> (\t -> (smvIdent n, t)) <$> look n
      SmvNext n -> (\t -> (smvIdent n <> "!", t)) <$> look n
      SmvBool b -> Right (if b then "true" else "false", SmvBoolean)
      SmvInt v  -> Right (intLit v, SmvInteger)
      SmvUnsignedWordConst w v -> Right (bvLit w v, SmvUnsignedWord w)
      SmvSignedWordConst w v   -> Right (bvLit w v, SmvSignedWord w)

      SmvNot e -> do
        s <- expectBool "not" =<< go e
        Right (app1 "not" s, SmvBoolean)
      SmvAnd es -> nary "and" es
      SmvOr es  -> nary "or" es

      SmvEq a b -> do
        (sa, ta) <- go a
        (sb, _)  <- sameSorted "=" ta =<< go b
        Right (app2 "=" sa sb, SmvBoolean)
      SmvNeq a b -> do
        (sa, ta) <- go a
        (sb, _)  <- sameSorted "!=" ta =<< go b
        Right (app1 "not" (app2 "=" sa sb), SmvBoolean)

      SmvLt a b -> ordCmp "<" "bvult" "bvslt" a b
      SmvLe a b -> ordCmp "<=" "bvule" "bvsle" a b

      SmvAdd a b -> arith "+" "bvadd" a b
      SmvSub a b -> arith "-" "bvsub" a b
      SmvMul a b -> arith "*" "bvmul" a b
      SmvDiv a b -> arithSigned "div" "bvudiv" "bvsdiv" a b
      SmvMod a b -> arithSigned "mod" "bvurem" "bvsrem" a b
      SmvNeg e -> do
        (s, t) <- go e
        case t of
          SmvInteger -> Right (app1 "-" s, t)
          _ | isBv t -> Right (app1 "bvneg" s, t)
          _          -> Left "neg: operand is neither Int nor bit-vector"

      SmvShiftLeft a b  -> bvBin "bvshl" a b
      SmvShiftRight a b -> do
        (sa, ta) <- requireBv "shift" =<< go a
        (sb, _)  <- sameSorted ">>" ta =<< go b
        Right (app2 (if isSigned ta then "bvashr" else "bvlshr") sa sb, ta)
      SmvBvAnd a b -> bvBin "bvand" a b
      SmvBvOr a b  -> bvBin "bvor" a b
      SmvBvXor a b -> bvBin "bvxor" a b
      SmvBvNot e -> do
        (s, t) <- requireBv "bvnot" =<< go e
        Right (app1 "bvnot" s, t)

      SmvConcat a b -> do
        (sa, ta) <- go a
        (sb, tb) <- go b
        wa <- bvWidth ta
        wb <- bvWidth tb
        Right (app2 "concat" sa sb, SmvUnsignedWord (wa + wb))
      SmvSelect e hi lo -> do
        (s, t) <- go e
        _ <- bvWidth t
        Right (extract hi lo s, SmvUnsignedWord (hi - lo + 1))
      SmvResize e w -> do
        (s, t) <- go e
        cw <- bvWidth t
        Right (resize (isSigned t) cw w s, withWidth t w)
      SmvSigned e -> do
        (s, t) <- go e
        w <- bvWidth t
        Right (s, SmvSignedWord w)
      SmvUnsigned e -> do
        (s, t) <- go e
        w <- bvWidth t
        Right (s, SmvUnsignedWord w)
      SmvSignedWordCast w e -> do
        (s, t) <- go e
        cw <- bvWidth t
        Right (resize (isSigned t) cw w s, SmvSignedWord w)
      SmvUnsignedWordCast w e -> do
        (s, t) <- go e
        cw <- bvWidth t
        Right (resize (isSigned t) cw w s, SmvUnsignedWord w)

      SmvToInt e -> do
        (s, t) <- go e
        case t of
          SmvInteger        -> Right (s, SmvInteger)
          SmvUnsignedWord _ -> Right (app1 "bv2nat" s, SmvInteger)
          _                 -> Left "toint: only Int or unsigned word supported"
      SmvBoolCast e -> do
        (s, t) <- go e
        case t of
          SmvBoolean        -> Right (s, SmvBoolean)
          SmvUnsignedWord 1 -> Right (app2 "=" s (bvLit 1 1), SmvBoolean)
          SmvSignedWord 1   -> Right (app2 "=" s (bvLit 1 1), SmvBoolean)
          _                 -> Left "bool(): operand is not a 1-bit word"
      SmvWord1 e -> do
        s <- expectBool "word1" =<< go e
        Right (ite3 s (bvLit 1 1) (bvLit 1 0), SmvUnsignedWord 1)

      SmvIte c t f -> do
        sc <- expectBool "ite" =<< go c
        (st, tt) <- go t
        (sf, _)  <- sameSorted "ite" tt =<< go f
        Right (ite3 sc st sf, tt)

      SmvRead arr idx -> do
        (sa, ta) <- go arr
        (si, ti) <- go idx
        (elemTy, idxTy) <- arrayParts ta
        _ <- sameSorted "select-index" idxTy (si, ti)
        Right (app2 "select" sa si, elemTy)
      SmvWrite arr idx v -> do
        (sa, ta) <- go arr
        (si, ti) <- go idx
        (sv, tv) <- go v
        (elemTy, idxTy) <- arrayParts ta
        _ <- sameSorted "store-index" idxTy (si, ti)
        _ <- sameSorted "store-value" elemTy (sv, tv)
        Right (app3 "store" sa si sv, ta)
      SmvConstArray ty v -> do
        (sv, tv) <- go v
        (elemTy, _) <- arrayParts ty
        _ <- sameSorted "const-array" elemTy (sv, tv)
        Right ("((as const " <> sortOf ty <> ") " <> sv <> ")", ty)

    look n = maybe (Left ("unbound SMV variable: " <> n)) Right (env n)

    -- combinators
    app1 op a = "(" <> op <> " " <> a <> ")"
    app2 op a b = "(" <> op <> " " <> a <> " " <> b <> ")"
    app3 op a b c = "(" <> op <> " " <> a <> " " <> b <> " " <> c <> ")"
    ite3 c t f = "(ite " <> c <> " " <> t <> " " <> f <> ")"
    extract hi lo s = "((_ extract " <> show hi <> " " <> show lo <> ") " <> s <> ")"
    intLit :: Integer -> String
    intLit v
      | v < 0     = "(- " <> show (abs v) <> ")"
      | otherwise = show v
    bvLit :: Int -> Integer -> String
    bvLit w v = "(_ bv" <> show (v `mod` (2 ^ w)) <> " " <> show w <> ")"

    resize signed cw w s
      | w == cw   = s
      | w < cw    = "((_ extract " <> show (w - 1) <> " 0) " <> s <> ")"
      | signed    = "((_ sign_extend " <> show (w - cw) <> ") " <> s <> ")"
      | otherwise = "((_ zero_extend " <> show (w - cw) <> ") " <> s <> ")"
    withWidth t w = if isSigned t then SmvSignedWord w else SmvUnsignedWord w

    -- sort predicates
    isBv = \case SmvUnsignedWord _ -> True; SmvSignedWord _ -> True; _ -> False
    isSigned = \case SmvSignedWord _ -> True; _ -> False
    bvWidth = \case
      SmvUnsignedWord w -> Right w
      SmvSignedWord w   -> Right w
      t                 -> Left ("expected bit-vector, got " <> show t)
    arrayParts = \case
      SmvRangeArray _ _ e -> Right (e, SmvInteger)
      SmvWordArray iw e   -> Right (e, SmvUnsignedWord iw)
      t                   -> Left ("expected array, got " <> show t)

    -- typed builders
    expectBool what (s, t) = case t of
      SmvBoolean -> Right s
      _          -> Left (what <> ": expected Bool, got " <> show t)
    requireBv what (s, t)
      | isBv t    = Right (s, t)
      | otherwise = Left (what <> ": expected bit-vector, got " <> show t)
    sameSorted what t (s, t')
      | t == t'   = Right (s, t')
      | otherwise = Left (what <> ": sort mismatch " <> show t <> " vs " <> show t')
    sameWidthBv what ta tb = do
      wa <- bvWidth ta
      wb <- bvWidth tb
      if wa == wb then Right () else Left (what <> ": bit-width mismatch")

    nary op es = do
      rendered <- traverse (\e -> expectBool op =<< go e) es
      Right ("(" <> op <> " " <> unwords rendered <> ")", SmvBoolean)

    ordCmp intOp uOp sOp a b = do
      (sa, ta) <- go a
      (sb, _)  <- sameSorted "ord" ta =<< go b
      op <- case ta of
        SmvInteger        -> Right intOp
        SmvUnsignedWord _ -> Right uOp
        SmvSignedWord _   -> Right sOp
        _                 -> Left ("comparison on unsupported sort " <> show ta)
      Right (app2 op sa sb, SmvBoolean)

    arith intOp bvOp a b = do
      (sa, ta) <- go a
      (sb, _)  <- sameSorted "arith" ta =<< go b
      op <- case ta of
        SmvInteger -> Right intOp
        _ | isBv ta -> Right bvOp
        _ -> Left ("arithmetic on unsupported sort " <> show ta)
      Right (app2 op sa sb, ta)

    arithSigned intOp uOp sOp a b = do
      (sa, ta) <- go a
      (sb, _)  <- sameSorted "arith" ta =<< go b
      op <- case ta of
        SmvInteger        -> Right intOp
        SmvUnsignedWord _ -> Right uOp
        SmvSignedWord _   -> Right sOp
        _                 -> Left ("arithmetic on unsupported sort " <> show ta)
      Right (app2 op sa sb, ta)

    bvBin op a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      sameWidthBv op ta tb
      _ <- bvWidth ta
      Right (app2 op sa sb, ta)
