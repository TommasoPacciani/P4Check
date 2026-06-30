{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Fresh symbolic value creation for P4 interpreter.
-- Used for lookahead, table action parameters, etc.
module Runtime.Fresh
  ( evalConstExprSimple
  , valueToCompileTimeInteger
  , getTypeWidth
  , resolveType
  , createDefaultValue
  , defaultValueFromType
  , freshUndefinedValueFromType
  , freshDefinedValueFromType
  , undefinedRead
  , realizeLeafRead
  ) where

import Grisette hiding ((.==), (./=))
import Grisette.Unified

import Data.Functor.Identity (Identity(..))

import Runtime.Value
import Runtime.Monad
import Runtime.Env
import Foundation.Type
import Runtime.Context (lookupStaticTypeDecl, currentStaticEnv)
import Runtime.Target (UndefSite(..), UndefStrategy(..), idUndefined, tmImpl)
import Runtime.Ops (mkConWordN, mkFreshSymWordNFromIdent, mkSymWordN, toIdent, someBVWidth)

import qualified Surface.Ast as P4

--------------------------------------------------------------------------------
-- Constant Expression Evaluation
--------------------------------------------------------------------------------

-- | Evaluate compile-time constant expressions to Integer.
-- P4 requires certain values (bit widths, slice indices, array sizes) to be
-- "local compile-time known values". We evaluate using the full expression
-- evaluator and extract the concrete result.
--
-- In concrete mode: directly extract the Integer
-- In symbolic mode: use toCon to get concrete value, error if truly symbolic
evalConstExprSimple :: forall mode. (EvalConfig mode,
                                     ToSym Integer (GetInteger mode))
                    => P4.Expression -> EvalI mode Integer
evalConstExprSimple expr = evalConstExpr expr >>= valueToCompileTimeInteger
  where
    -- Evaluate expression without importing Expression module (avoid circular import)
    -- Just handle the constant cases we need
    evalConstExpr :: P4.Expression -> EvalI mode (Value mode)
    evalConstExpr e = case e of
      P4.Literal (P4.VInt intLit) ->
        mrgReturn $ VInteger (toSym True) (toSym (P4.p4IntValue intLit))

      P4.NameUsage (P4.NameRef _ name) ->
        do
          context <- askEvalContext @mode
          case lookupMaybe (scCompileTimeValues (ecStatic context)) name of
            Just value -> mrgReturn value
            Nothing -> interpError $ "lookupCompileTimeValue: not found: " ++ name

      P4.BinaryOperation op left right -> do
        lv <- evalConstExpr (P4.locVal left)
        rv <- evalConstExpr (P4.locVal right)
        evalConstBinOp op lv rv

      P4.Cast typeRef inner -> do
        value <- evalConstExpr (P4.locVal inner) >>= valueToCompileTimeInteger
        castCompileTimeInteger (P4.locVal typeRef) value

      _ -> interpError $ "evalConstExprSimple: not a constant expression: " ++ show e

    castCompileTimeInteger :: P4.TypeRef -> Integer -> EvalI mode (Value mode)
    castCompileTimeInteger typeRef value = case typeRef of
      P4.BaseType (P4.Bit widthExpr) -> do
        bitWidth <- evalConstExprSimple @mode (P4.locVal widthExpr)
        mrgReturn $ VInteger (toSym True) (toSym (truncateUnsigned bitWidth value))
      P4.BaseType (P4.Int widthExpr) -> do
        bitWidth <- evalConstExprSimple @mode (P4.locVal widthExpr)
        mrgReturn $ VInteger (toSym True) (toSym (truncateSigned bitWidth value))
      P4.BaseType P4.InfInt -> mrgReturn $ VInteger (toSym True) (toSym value)
      _ -> interpError $ "evalConstExprSimple: unsupported constant cast target: " ++ show typeRef

    evalConstBinOp :: P4.BinaryOperation -> Value mode -> Value mode -> EvalI mode (Value mode)
    evalConstBinOp op lv rv = do
      l <- valueToCompileTimeInteger lv
      r <- valueToCompileTimeInteger rv
      case op of
        P4.Plus  -> mrgReturn $ VInteger (toSym True) (toSym (l + r))
        P4.Minus -> mrgReturn $ VInteger (toSym True) (toSym (l - r))
        P4.Times -> mrgReturn $ VInteger (toSym True) (toSym (l * r))
        _ -> interpError $ "evalConstExprSimple: unsupported operation: " ++ show op

    truncateUnsigned :: Integer -> Integer -> Integer
    truncateUnsigned bitWidth value
      | bitWidth <= 0 = 0
      | otherwise = value `mod` (2 ^ bitWidth)

    truncateSigned :: Integer -> Integer -> Integer
    truncateSigned bitWidth value
      | bitWidth <= 0 = 0
      | unsigned >= signBit = unsigned - modulus
      | otherwise = unsigned
      where
        modulus = 2 ^ bitWidth
        signBit = 2 ^ (bitWidth - 1)
        unsigned = value `mod` modulus

--------------------------------------------------------------------------------
-- Compile-time integer extraction
--------------------------------------------------------------------------------

-- | Extract a compile-time-known 'Integer' from an evaluated value, failing loud
-- if the value is genuinely symbolic (not a compile-time-known constant).
valueToCompileTimeInteger :: forall mode. EvalConfig mode => Value mode -> EvalI mode Integer
valueToCompileTimeInteger v = withMode @mode (extractConcreteInteger v) (extractSymbolicInteger v)
  where
    extractConcreteInteger :: Value 'C -> EvalI 'C Integer
    extractConcreteInteger (VInteger _ i)   = mrgReturn i
    extractConcreteInteger (VInt _ _ i)     = mrgReturn i
    extractConcreteInteger (VBits _ bitVec) =
      unarySomeBV (mrgReturn . toInteger)
                  (const (interpError "valueToCompileTimeInteger: VBits holds a width-less SomeBVLit"))
                  bitVec
    extractConcreteInteger _                = interpError "valueToCompileTimeInteger: expected integer value"

    extractSymbolicInteger :: Value 'S -> EvalI 'S Integer
    extractSymbolicInteger (VInteger _ s)   = maybe symErr mrgReturn (toCon s)
    extractSymbolicInteger (VInt _ _ s)     = maybe symErr mrgReturn (toCon s)
    extractSymbolicInteger (VBits _ bitVec) =
      unarySomeBV (\w -> maybe symErr mrgReturn (toCon (toInteger w)))
                  (const (interpError "valueToCompileTimeInteger: VBits holds a width-less SomeBVLit"))
                  bitVec
    extractSymbolicInteger _                = interpError "valueToCompileTimeInteger: expected integer value"

    symErr :: EvalI 'S Integer
    symErr = interpError "valueToCompileTimeInteger: value is symbolic, not compile-time known"

--------------------------------------------------------------------------------
-- Type Width Calculation
--------------------------------------------------------------------------------

-- | Calculate the total bit width of a P4 type.
-- Used for lookahead to know how many bits to generate.
getTypeWidth :: forall mode. (EvalConfig mode,
                              ToSym Integer (GetInteger mode))
             => P4.TypeRef -> EvalI mode Int
getTypeWidth typeRef = case typeRef of
  P4.BaseType (P4.Bit widthExpr) -> do
    w <- evalConstExprSimple (P4.locVal widthExpr)
    mrgReturn (fromIntegral w)

  P4.BaseType P4.BoolType ->
    mrgReturn 1

  P4.BaseType (P4.Int widthExpr) -> do
    w <- evalConstExprSimple (P4.locVal widthExpr)
    mrgReturn (fromIntegral w)

  P4.TypeName (P4.NameRef _ typeName) -> do
    mTypeDecl <- lookupTypeDeclaration typeName
    case mTypeDecl of
      Just (P4.HeaderTypeDeclaration _ _ _ fields) ->
        getFieldsWidth (map P4.locVal fields)
      Just (P4.StructTypeDeclaration _ _ _ fields) ->
        getFieldsWidth (map P4.locVal fields)
      Just (P4.TypedefDeclaration _ innerTypeRef _) ->
        getTypeWidth (P4.locVal innerTypeRef)
      _ -> interpError $ "getTypeWidth: unknown type: " ++ typeName

  _ -> interpError $ "getTypeWidth: unsupported type: " ++ show typeRef

-- | Calculate total width of a list of struct fields.
getFieldsWidth :: forall mode. (EvalConfig mode,
                                ToSym Integer (GetInteger mode))
               => [P4.StructField] -> EvalI mode Int
getFieldsWidth fields = do
  widths <- mapM (\(P4.StructField _ tr _) -> getTypeWidth @mode (P4.locVal tr)) fields
  mrgReturn (sum widths)


lookupTypeDeclaration :: forall mode.
     EvalConfig mode
  => String -> EvalI mode (Maybe P4.TypeDeclaration)
lookupTypeDeclaration typeName = do
  context <- askEvalContext @mode
  return (lookupMaybe (scTypes (ecStatic context)) typeName)


--------------------------------------------------------------------------------
-- Type Resolution
--------------------------------------------------------------------------------

-- | Resolve a P4 TypeRef to a runtime Type.
resolveType :: forall mode. EvalConfig mode
            => P4.TypeRef -> EvalI mode ValType
resolveType typeRef = case typeRef of
  P4.BaseType bt -> resolveBaseType bt
  P4.TypeName (P4.NameRef _ name) -> lookupTypeName name
  P4.SpecializedType (P4.NameRef _ name) _ -> lookupTypeName name
  P4.HeaderStack innerType sizeExpr -> do
    inner <- resolveType @mode (P4.locVal innerType)
    size <- evalConstExprSimple (P4.locVal sizeExpr)
    return $ THeaderStack inner size
  P4.P4ListType innerType -> do
    inner <- resolveType @mode (P4.locVal innerType)
    return $ TList inner
  P4.TupleType ts -> do
    resolved <- mapM (resolveType @mode . P4.locVal) ts
    return $ TTuple resolved
  where
    resolveBaseType :: P4.BaseType -> EvalI mode ValType
    resolveBaseType P4.BoolType = return TBool
    resolveBaseType P4.VoidType = interpError "resolveType: void is not a value type"
    resolveBaseType P4.StringType = return TString
    resolveBaseType (P4.Bit widthExpr) = do
      w <- evalConstExprSimple (P4.locVal widthExpr)
      return $ TBits w
    resolveBaseType (P4.Int widthExpr) = do
      w <- evalConstExprSimple (P4.locVal widthExpr)
      return $ TInt w
    resolveBaseType P4.InfInt = return TInteger
    resolveBaseType (P4.Varbit widthExpr) = do
      w <- evalConstExprSimple (P4.locVal widthExpr)
      return $ TVarbit w

    lookupTypeName :: String -> EvalI mode ValType
    lookupTypeName "error" = return TError
    lookupTypeName typeName = do
      mTypeDecl <- lookupStaticTypeDecl @mode typeName
      case mTypeDecl of
        Just (P4.HeaderTypeDeclaration _ _ _ _) ->
          return $ THeader typeName []
        Just (P4.HeaderUnionDeclaration _ _ _ _) ->
          return $ THeaderUnion typeName []
        Just (P4.StructTypeDeclaration _ _ _ _) ->
          return $ TStruct typeName []
        Just (P4.TypedefDeclaration _ underlyingType _) ->
          resolveType @mode (P4.locVal underlyingType)
        Just (P4.EnumDeclaration _ (Just enumTypeRef) _ _) ->
          resolveType @mode (P4.locVal enumTypeRef)
        Just (P4.EnumDeclaration _ Nothing _ _) ->
          -- Plain enum: no underlying type. Its width is target-specific (P4-16
          -- spec), so do not fabricate one — model it as an unbounded integer,
          -- consistent with how 'Eval' values a plain-enum literal ('VInteger').
          return TInteger
        Just _ -> interpError $ "lookupTypeName: unsupported type declaration: " ++ typeName
        Nothing -> interpError $ "lookupTypeName: type not found: " ++ typeName

--------------------------------------------------------------------------------
-- Default Value Creation
--------------------------------------------------------------------------------

-- | Create a default value with the runtime shape for a TypeRef.
-- Primitive values are created with definedness=False; headers/structs are
-- built recursively (headers start invalid).
createDefaultValue :: forall mode. EvalConfig mode
                   => String -> P4.TypeRef -> EvalI mode (Value mode)
createDefaultValue name typeRef = do
  resolvedType <- resolveType @mode typeRef
  defaultValueFromType @mode name resolvedType

-- | Create a default (undefined) value from an already-resolved Type.
-- Definedness is False for primitives; composites are built recursively.
defaultValueFromType :: forall mode. EvalConfig mode
                     => String -> ValType -> EvalI mode (Value mode)
defaultValueFromType name resolvedType = case resolvedType of
  TBits w -> withMode @mode
    (mrgReturn $ VBits False (mkConWordN (fromIntegral w) 0))
    (mrgReturn $ VBits (con False) (mkSymWordN (fromIntegral w) 0))
  TBool -> withMode @mode
    (mrgReturn $ VBool False False)
    (mrgReturn $ VBool (con False) (con False))
  TError -> withMode @mode
    (mrgReturn $ VError False (Identity (P4ErrorName "NoError")))
    (mrgReturn $ VError (con False) (mrgSingle (P4ErrorName "NoError")))
  TInt w -> withMode @mode
    (mrgReturn $ VInt False w 0)
    (mrgReturn $ VInt (con False) w (con 0))
  TInteger -> withMode @mode
    (mrgReturn $ VInteger False 0)
    (mrgReturn $ VInteger (con False) (con 0))
  TVarbit w -> withMode @mode
    (mrgReturn $ VVarbit False w (mkConWordN (fromIntegral w) 0) 0)
    (mrgReturn $ VVarbit (con False) w (mkSymWordN (fromIntegral w) 0) (con 0))
  -- A plain enum has no spec-defined width (it is target-specific, P4-16 spec),
  -- so it is modeled as an unbounded integer, matching how 'Eval' values a
  -- plain-enum literal ('EEnum' -> 'VInteger'); a serializable enum defers to
  -- its declared underlying type.
  TEnum _ _ mu -> defaultValueFromType @mode name (maybe TInteger id mu)
  THeader typeName fields -> headerFrom name typeName fields
  THeaderUnion typeName fields -> unionFrom name typeName fields
  TStruct _ fields -> structFrom name fields
  THeaderStack elemType stackSize -> case elemType of
    THeader typeName fields ->
      VHeaderStack stackSize (toSym (0 :: Integer)) elemType
        <$> mapM (\i -> headerFrom (name ++ "[" ++ show i ++ "]") typeName fields) [0 .. stackSize - 1]
    THeaderUnion typeName fields ->
      VHeaderStack stackSize (toSym (0 :: Integer)) elemType
        <$> mapM (\i -> unionFrom (name ++ "[" ++ show i ++ "]") typeName fields) [0 .. stackSize - 1]
    _ -> interpError $ "defaultValueFromType: header stack element must be a header or header_union type"
  _ -> interpError $ "defaultValueFromType: not implemented for type: " ++ show resolvedType
  where
    -- Build a composite value from the elaborated Core fields the type already
    -- carries: the elaborator fully expands struct/header/union field types, so
    -- the resolved 'Type' is the single source of truth for shape (no surface
    -- type-declaration lookup is needed). A field-less type yields an empty
    -- composite (e.g. @struct empty_t {}@ -> @VStruct []@).
    structFrom nm flds =
      VStruct <$> mapM (\(fn, ft) -> (,) fn <$> defaultValueFromType @mode (nm ++ "." ++ fn) ft) flds
    headerFrom nm hn flds = do
      fvs <- mapM (\(fn, ft) -> (,) fn <$> defaultValueFromType @mode (nm ++ "." ++ fn) ft) flds
      mrgReturn $ VHeader $ Header { hdrName = hn, hdrValid = toSym False, hdrFields = fvs }
    unionFrom nm hn flds = do
      memberVals <- mapM (\(fn, ft) -> (,) fn <$> defaultValueFromType @mode (nm ++ "." ++ fn) ft) flds
      case traverse (\case (fn, VHeader h) -> Just (fn, h); _ -> Nothing) memberVals of
        Just members -> mrgReturn $ VHeaderUnion hn members
        Nothing -> interpError ("defaultValueFromType: header_union member is not a header in " ++ hn)

-- | Like 'defaultValueFromType', but the value's content is unconstrained
-- (concrete: 0; symbolic: a fresh symbol) while definedness stays False. This
-- models the P4 "undefined value" produced by out-of-bounds register reads
-- (PSA register semantics) and out-of-bounds header-stack indexing (P4-16
-- spec): the read does not fail, it yields an arbitrary, undefined value.
freshUndefinedValueFromType :: forall mode. EvalConfig mode
                            => String -> ValType -> EvalI mode (Value mode)
freshUndefinedValueFromType name resolvedType = case resolvedType of
  TBits w -> withMode @mode
    (mrgReturn $ VBits False (mkConWordN (fromIntegral w) 0))
    (do ident <- toIdent <$> freshString name
        mrgReturn $ VBits (con False) (mkFreshSymWordNFromIdent ident (fromIntegral w)))
  TBool -> withMode @mode
    (mrgReturn $ VBool False False)
    (do ident <- toIdent <$> freshString name
        mrgReturn $ VBool (con False) (ssym ident))
  TInt w -> withMode @mode
    (mrgReturn $ VInt False w 0)
    (do ident <- toIdent <$> freshString name
        mrgReturn $ VInt (con False) w (ssym ident))
  TInteger -> withMode @mode
    (mrgReturn $ VInteger False 0)
    (do ident <- toIdent <$> freshString name
        mrgReturn $ VInteger (con False) (ssym ident))
  TVarbit w -> withMode @mode
    (mrgReturn $ VVarbit False w (mkConWordN (fromIntegral w) 0) 0)
    (do ident <- toIdent <$> freshString name
        mrgReturn $ VVarbit (con False) w (mkFreshSymWordNFromIdent ident (fromIntegral w)) (con w))
  THeader typeName fields -> do
    fieldVals <- freshFields fields
    mrgReturn $ VHeader $ Header { hdrName = typeName, hdrValid = toSym False, hdrFields = fieldVals }
  TStruct _ fields -> VStruct <$> freshFields fields
  THeaderUnion typeName fields -> do
    memberVals <- freshFields fields
    case traverse (\case (fn, VHeader h) -> Just (fn, h); _ -> Nothing) memberVals of
      Just members -> mrgReturn $ VHeaderUnion typeName members
      Nothing -> interpError $ "freshUndefinedValueFromType: non-header member in " ++ typeName
  -- An uninitialized enum read is unconstrained over its underlying representation
  -- and may be a NON-member: a fresh value of the underlying type (serializable
  -- enum) or a fresh unbounded integer (plain enum) — not pinned to member 0 the
  -- way the 'Zero' default is. (error has a name-based representation with no width
  -- or member set at the 'Type', so a non-member error is not representable here;
  -- it falls to the default below — see Slice A8 residual note.)
  TEnum _ _ mu -> freshUndefinedValueFromType @mode name (maybe TInteger id mu)
  _ -> defaultValueFromType @mode name resolvedType
  where
    freshFields = mapM $ \(fieldName, ft) -> do
      val <- freshUndefinedValueFromType @mode (name ++ "." ++ fieldName) ft
      mrgReturn (fieldName, val)

-- | The single realize-at-read seam for P4 undefined values (spec §"Reading
-- uninitialized values and writing fields of invalid headers"): given the ambient
-- target's per-site verdict ('idUndefined' . 'tmImpl'), produce the value an
-- undefined read yields.
--
--   * 'Arbitrary' mints a fresh, unconstrained value PER call — the spec's "this
--     unspecified value could differ from one such read to another", so reads of
--     the same slot are deliberately NOT memoized. It has no meaning in concrete
--     mode (there is no arbitrary concrete value to pick), so it 'interpError's.
--   * 'Zero' is the stable-memory verdict (bmv2): it returns the slot's STORED
--     content (@'Just' stored@ — 0 at alloc, the written value if written, stale
--     bytes after re-validate). A storage-less site (OOB stack\/register element)
--     passes @'Nothing'@ and gets the type's zero default. So for a Concrete
--     'Zero' device the gate is a no-op: a flagged read returns what is stored.
--   * 'Poison' traps: the target forbids the undefined read outright.
undefinedRead :: forall mode. EvalConfig mode
              => UndefSite -> String -> ValType -> Maybe (Value mode) -> EvalI mode (Value mode)
undefinedRead site name ty stored = do
  tm <- scTarget <$> currentStaticEnv @mode
  case idUndefined (tmImpl tm) site of
    Zero      -> maybe (defaultValueFromType @mode name ty) mrgReturn stored
    Arbitrary -> withMode @mode
      (interpError $ "undefinedRead: 'Arbitrary' undefined-value verdict is not "
                  ++ "representable in concrete mode (site " ++ show site
                  ++ ", " ++ name ++ ")")
      (freshUndefinedValueFromType @mode name ty)
    Poison    -> interpError $ "undefinedRead: target traps ('Poison') on undefined "
                            ++ "read at " ++ show site ++ " (" ++ name ++ ")"

-- | The realize-at-read leaf gate (spec §"Reading uninitialized values…"): a
-- scalar leaf whose definedness is (known) False is realized through the target
-- verdict via 'undefinedRead' (threading its stored content); a defined leaf or a
-- composite passes through untouched — a composite's own leaves realize when they
-- are themselves read. The single gate shared by the variable read ('readVarCell')
-- and the field read ('evalFieldAccess') so both honor the verdict identically.
realizeLeafRead :: forall mode. EvalConfig mode
                => UndefSite -> String -> Value mode -> EvalI mode (Value mode)
realizeLeafRead site name v =
  let knownFalse d = withMode @mode (not d) (toCon d == Just False)
  in case v of
       VBits    d w     | knownFalse d -> undefinedRead site name (TBits (toInteger (someBVWidth w))) (Just v)
       VBool    d _     | knownFalse d -> undefinedRead site name TBool (Just v)
       VInt     d w _   | knownFalse d -> undefinedRead site name (TInt w) (Just v)
       VInteger d _     | knownFalse d -> undefinedRead site name TInteger (Just v)
       VVarbit  d w _ _ | knownFalse d -> undefinedRead site name (TVarbit w) (Just v)
       VError   d _     | knownFalse d -> undefinedRead site name TError (Just v)
       _                               -> mrgReturn v

-- | Like 'freshUndefinedValueFromType', but the value is **defined**
-- (definedness 'True') with fresh symbolic content. This is the control-plane
-- data of a symbolic table model: an action argument / entry pattern the control
-- plane supplies is a genuine, defined value chosen by the (symbolic) controller.
-- In concrete mode there is no freshness, so it degrades to a defined-zero value.
-- The first argument is the leaf-naming strategy producing each leaf's structured
-- 'Identifier': a deterministic structured root for namespace-pinned control-plane
-- symbols (cat B), or @toIdent '<$>' freshString@ for per-step ephemerals (cat A).
freshDefinedValueFromType :: forall mode. EvalConfig mode
                          => (String -> EvalI mode Identifier) -> String -> ValType -> EvalI mode (Value mode)
freshDefinedValueFromType nameOf name resolvedType = case resolvedType of
  TBits w -> withMode @mode
    (mrgReturn $ VBits True (mkConWordN (fromIntegral w) 0))
    (do ident <- nameOf name
        mrgReturn $ VBits (con True) (mkFreshSymWordNFromIdent ident (fromIntegral w)))
  TBool -> withMode @mode
    (mrgReturn $ VBool True False)
    (do ident <- nameOf name
        mrgReturn $ VBool (con True) (ssym ident))
  TInt w -> withMode @mode
    (mrgReturn $ VInt True w 0)
    (do ident <- nameOf name
        mrgReturn $ VInt (con True) w (ssym ident))
  TInteger -> withMode @mode
    (mrgReturn $ VInteger True 0)
    (do ident <- nameOf name
        mrgReturn $ VInteger (con True) (ssym ident))
  TVarbit w -> withMode @mode
    (mrgReturn $ VVarbit True w (mkConWordN (fromIntegral w) 0) 0)
    (do ident <- nameOf name
        mrgReturn $ VVarbit (con True) w (mkFreshSymWordNFromIdent ident (fromIntegral w)) (con w))
  TStruct _ fields -> VStruct <$> freshFields fields
  THeader typeName fields -> do
    fieldVals <- freshFields fields
    mrgReturn $ VHeader $ Header { hdrName = typeName, hdrValid = toSym True, hdrFields = fieldVals }
  TTuple ts -> VTuple <$> mapM (\(i, t) -> freshDefinedValueFromType @mode nameOf (name ++ "." ++ show (i :: Int)) t) (zip [0 ..] ts)
  _ -> interpError $ "freshDefinedValueFromType: not implemented for type: " ++ show resolvedType
  where
    freshFields = mapM $ \(fieldName, ft) -> do
      val <- freshDefinedValueFromType @mode nameOf (name ++ "." ++ fieldName) ft
      mrgReturn (fieldName, val)

