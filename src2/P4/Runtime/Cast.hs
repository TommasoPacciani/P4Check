{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module Runtime.Cast
  ( castValue
  , coerceToType
  , literalToValue
  ) where

import Grisette hiding ((.==), (./=), width)
import Grisette.Unified
import Data.Functor.Identity (Identity(..))
import Foundation.Type
import Runtime.Value
import Runtime.Env
import qualified Runtime.ValueOps as VO
import qualified Surface.Ast as P4

--------------------------------------------------------------------------------
-- Type Conversion
--------------------------------------------------------------------------------

-- | Cast a 'Value' to a target 'Type'. Thin runtime shell over the mode-
-- agnostic kernel 'Runtime.ValueOps.castValue', passing the interpreter's
-- 'interpError' as the error handler; the cast semantics live in the kernel so
-- the runtime and the compile-time fold cannot drift.
castValue :: forall mode. EvalConfig mode
          => Value mode -> ValType -> EvalI mode (Value mode)
castValue val targetType = VO.castValue (VO.KThrow interpError) val targetType

-- | Coerce a value to the target type.
-- Handles implicit conversions like VInteger -> VBits for bit<N> types.
coerceToType :: forall mode. EvalCStep mode
             => ValType -> Value mode -> EvalI mode (Value mode)
coerceToType targetType val = case (targetType, val) of
  -- VInteger to VBits: convert unbounded integer to fixed-width bitvector
  (TBits w, VInteger d symInt) ->
    case toCon symInt of
      Just intVal -> mrgReturn $ VBits d (bv (fromInteger w) (intVal :: Integer))
      Nothing -> interpError "coerceToType: cannot convert symbolic integer to bitvector"

  -- VInteger to VInt: convert unbounded integer to signed bitvector
  (TInt w, VInteger d symInt) ->
    mrgReturn $ VInt d w symInt

  -- Already the right type, no conversion needed
  (TBits _, VBits _ _) -> mrgReturn val
  (TInt _, VInt _ _ _) -> mrgReturn val
  (TInteger, VInteger _ _) -> mrgReturn val
  (TBool, VBool _ _) -> mrgReturn val
  (TString, VString _ _) -> mrgReturn val
  (TError, VError _ _) -> mrgReturn val
  (TStruct _ _, VStruct _) -> mrgReturn val
  (THeader typeName _, VHeader hdr)
    | hdrName hdr == typeName -> mrgReturn val
  (THeaderUnion typeName _, VHeaderUnion name _)
    | name == typeName -> mrgReturn val
  (THeaderStack elemType stackSize, VHeaderStack actualSize _ actualElemType _)
    | stackSize == actualSize && elemType == actualElemType -> mrgReturn val
  (TTuple _, VTuple _) -> mrgReturn val
  (TList _, VList _) -> mrgReturn val

  -- VTuple to VHeader: struct literal {v1, v2, ...} assigned to header-typed variable
  (THeader typeName fields, VTuple vals)
    | length fields == length vals -> do
        coercedFields <- mapM (\((n, ft), v) -> do
          cv <- coerceToType @mode ft v
          return (n, cv)) (zip fields vals)
        mrgReturn $ VHeader $ Header
          { hdrName = typeName
          , hdrValid = toSym True
          , hdrFields = coercedFields
          }
    | otherwise -> interpError $ "coerceToType: tuple has " ++ show (length vals)
                    ++ " elements but header " ++ typeName
                    ++ " has " ++ show (length fields) ++ " fields"

  -- VTuple to VStruct: struct literal {v1, v2, ...} assigned to struct-typed variable
  (TStruct typeName fields, VTuple vals)
    | length fields == length vals -> do
        coercedFields <- mapM (\((n, ft), v) -> do
          cv <- coerceToType @mode ft v
          return (n, cv)) (zip fields vals)
        mrgReturn $ VStruct coercedFields
    | otherwise -> interpError $ "coerceToType: tuple has " ++ show (length vals)
                    ++ " elements but struct " ++ typeName
                    ++ " has " ++ show (length fields) ++ " fields"

  -- Default to scalar cast behavior.
  _ -> castValue @mode val targetType

--------------------------------------------------------------------------------
-- Literal Conversion
--------------------------------------------------------------------------------

-- | Convert a P4 literal value to a Value with optional expected type.
-- When the literal has no explicit width annotation but an expected type is provided,
-- the expected type is used for type-directed conversion.
-- Uses the unified BV typeclass to create bitvectors in a mode-polymorphic way.
literalToValue :: forall mode. EvalConfig mode
               => Maybe ValType -> P4.Value -> EvalI mode (Value mode)
literalToValue expectedType val = case val of
  P4.VBool b -> mrgReturn $ VBool (toSym True) (toSym b)
  P4.VInt intLit ->
    case P4.p4IntWidth intLit of
      -- Explicit width in literal always takes precedence
      Just (P4.Unsigned w) -> mrgReturn $ VBits (toSym True) (bv (fromInteger w) intVal)
      Just (P4.Signed w) -> mrgReturn $ VInt (toSym True) w (toSym intVal)
      -- No explicit width: use expected type if available
      Nothing -> case expectedType of
        Just (TBits w) -> mrgReturn $ VBits (toSym True) (bv (fromInteger w) intVal)
        Just (TInt w)  -> mrgReturn $ VInt (toSym True) w (toSym intVal)
        Just TBool     -> mrgReturn $ VBool (toSym True) (toSym (intVal /= 0))
        _              -> mrgReturn $ VInteger (toSym True) (toSym intVal)  -- Fallback: unbounded
    where
      intVal = P4.p4IntValue intLit
  P4.VString s -> mrgReturn $ withMode @mode
    (VString True (Identity s))
    (VString (con True) (mrgSingle s))
