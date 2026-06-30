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

-- | The value-level l-value subset shared with the Core evaluator: header/
-- struct field update, header-stack index read/update, and bit-slice update.
--
-- The old @P4semantics.LValue@ also carried the AST interpreter's call-argument
-- binding and @assignExpr@/@resolveLValue@ machinery, which is coupled to the
-- untyped @Expression.expression@ evaluator (via a @{-# SOURCE #-}@ import) and
-- has no place in the typed Core pipeline — the Core 'Eval' resolves l-values
-- structurally on 'Core.Expr'. That machinery is intentionally not ported here;
-- it returns (if ever) alongside typed user-call binding.
module Runtime.LValue
  ( updateSliceInValue
  , updateFieldInValue
  ) where

import Grisette hiding ((.==), (./=), width)
import Grisette.Unified

import Foundation.Type
import Runtime.Value
import Runtime.Monad
import Runtime.Env
import Runtime.Cast (castValue)
import Runtime.HeaderStack
  ( invalidateHeader
  , concreteParserStackNextWrite, symParserStackNextWrite
  , updateSlice
  )

-- | Write @newVal@ into the slice [hi:lo] of a bitvector base value, returning
-- the updated base value. Shared by 'resolveLValue''s slice write callback and
-- the Core evaluator's slice l-value write (which stores the result back via its
-- own recursive l-value resolver).
updateSliceInValue :: forall mode. EvalCStep mode
                   => Value mode -> Integer -> Integer -> Integer -> Value mode
                   -> EvalI mode (Value mode)
updateSliceInValue baseVal hi lo sliceWidth newVal = case baseVal of
  VBits baseDefined baseBits -> do
    coercedVal <- castValue @mode newVal (TBits sliceWidth)
    case coercedVal of
      VBits sliceDefined newBits -> do
        updatedBits <- updateSlice @mode baseBits (fromIntegral hi) (fromIntegral lo) newBits
        mrgReturn $ VBits (baseDefined .&& sliceDefined) updatedBits
      _ -> interpError "Slice assignment: value must be coercible to a bitvector"
  _ -> interpError "Slice assignment: base must be a bitvector"

-- | Update a field within a struct or header value.
updateFieldInValue :: forall mode. EvalConfig mode
                   => Value mode -> String -> Value mode -> EvalI mode (Value mode)
updateFieldInValue baseVal fieldName newVal = case baseVal of
  VStruct fields ->
    mrgReturn $ VStruct [(n, if n == fieldName then newVal else v) | (n, v) <- fields]

  VHeader hdr ->
    mrgReturn $ VHeader $ hdr
      { hdrFields = [(n, if n == fieldName then newVal else v) | (n, v) <- hdrFields hdr] }

  VHeaderUnion unionName members ->
    case newVal of
      VHeader newHdr ->
        mrgReturn $ VHeaderUnion unionName (updateHeaderUnionMember @mode fieldName newHdr members)
      _ -> interpError "updateFieldInValue: header_union members must be headers"

  -- Header stack .next write: update element at nextIndex, then increment nextIndex
  VHeaderStack size nextIdx elemType headers -> case fieldName of
    "next" -> case newVal of
      VHeader _ -> withMode @mode
        (concreteParserStackNextWrite size nextIdx elemType headers newVal)
        (symParserStackNextWrite size nextIdx elemType headers newVal)
      VHeaderUnion _ _ -> withMode @mode
        (concreteParserStackNextWrite size nextIdx elemType headers newVal)
        (symParserStackNextWrite size nextIdx elemType headers newVal)
      _ -> interpError "updateFieldInValue: .next assignment expects a header value"
    "last" -> interpError "updateFieldInValue: .last is read-only"
    "size" -> interpError "updateFieldInValue: .size is read-only"
    "lastIndex" -> interpError "updateFieldInValue: .lastIndex is read-only"
    _ -> interpError $ "updateFieldInValue: unknown header stack field: " ++ fieldName

  _ -> interpError "updateFieldInValue: expected struct or header"
  where
    updateHeaderUnionMember :: forall localMode. (EvalModeFull localMode)
                            => String -> Header localMode -> [(String, Header localMode)] -> [(String, Header localMode)]
    updateHeaderUnionMember target newHdr members =
      let activate = hdrValid newHdr
      in [ if n == target
             then (n, newHdr)
             else (n, h { hdrValid = hdrValid h .&& symNot activate })
         | (n, h) <- members
         ]
