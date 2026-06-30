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

module Runtime.FieldAccess (evalFieldAccess) where

import Grisette hiding ((.==), (./=), width)
import qualified Grisette as G
import Grisette.Unified
import qualified Grisette.Unified as U
import Foundation.Type
import Runtime.Value
import Runtime.Monad
import Runtime.Env
import Runtime.Target (UndefSite(..))
import Runtime.Fresh (realizeLeafRead)
import qualified Surface.Ast as P4
import Runtime.HeaderStack (concreteHeaderStackRead, symHeaderStackRead)

-- | Evaluate a field access, checking header validity if accessing a header field.
-- Records warnings when accessing potentially invalid headers.
evalFieldAccess :: forall mode. EvalConfig mode
                => Maybe P4.Location -> Value mode -> String -> EvalI mode (Value mode)
evalFieldAccess loc baseVal fieldName = case baseVal of
  VStruct fields ->
    case lookupMaybe fields fieldName of
      Just val -> realizeLeafRead UninitVar fieldName val
      Nothing -> interpError $ "evalFieldAccess: field not found in struct: " ++ fieldName

  VHeader hdr -> do
    case lookupMaybe (hdrFields hdr) fieldName of
      Just val ->
        -- A header field read is undefined when the field's own def-bit is False
        -- (uninitialized field of a valid header) OR the header is invalid. The
        -- valid branch gates on the field's def-bit ('UninitVar'); the invalid
        -- branch warns and forces the realize-at-read gate ('InvalidHeaderRead')
        -- regardless of any stale field bits, by clearing the leaf definedness.
        U.mrgIf @mode (hdrValid hdr)
          (realizeLeafRead UninitVar qn val)
          (do emitUndefinedBehavior @mode @(EvalContext mode) @(RuntimeState mode) qn loc (symNot (hdrValid hdr))
              realizeLeafRead InvalidHeaderRead qn (conjoinLeafDef (toSym False) val))
        where qn = hdrName hdr ++ "." ++ fieldName
      Nothing -> interpError $ "evalFieldAccess: field not found in header: " ++ fieldName

  VHeaderUnion _ members ->
    case lookupMaybe members fieldName of
      Just hdr -> mrgReturn $ VHeader hdr
      Nothing -> interpError $ "evalFieldAccess: field not found in header_union: " ++ fieldName

  VHeaderStack _size nextIdx _elemType headers -> case fieldName of
    "next" -> withMode @mode
      (concreteParserStackNextRead headers nextIdx)
      (symParserStackNextRead headers nextIdx)
    "last" -> withMode @mode
      (concreteParserStackLastRead headers nextIdx)
      (symParserStackLastRead headers nextIdx)
    "size" -> mrgReturn $ VInteger (toSym True) (toSym (toInteger (length headers)))
    "lastIndex" -> mrgReturn $ VInteger (toSym True) (nextIdx - 1)
    _ -> interpError $ "evalFieldAccess: unknown header stack field: " ++ fieldName

  _ -> interpError $ "evalFieldAccess: expected struct or header, got value"
  where
    -- | Concrete parser-only read for `hs.next`.
    concreteParserStackNextRead :: [Value 'C] -> Integer -> EvalI 'C (Value 'C)
    concreteParserStackNextRead headers nextIdx
      | nextIdx >= 0 && nextIdx < toInteger (length headers) =
          concreteHeaderStackRead headers nextIdx
      | otherwise = throwControl @'C (AbortReject StackOutOfBounds)

    -- | Symbolic parser-only read for `hs.next`.
    symParserStackNextRead :: [Value 'S] -> SymInteger -> EvalI 'S (Value 'S)
    symParserStackNextRead headers nextIdx =
      let upperBound = fromInteger (toInteger (length headers))
          outOfBounds = (nextIdx G..< 0) G..|| (nextIdx G..>= upperBound)
      in G.mrgIf outOfBounds
           (throwControl @'S (AbortReject StackOutOfBounds))
           (symHeaderStackRead headers nextIdx)

    -- | Concrete parser-only read for `hs.last`.
    concreteParserStackLastRead :: [Value 'C] -> Integer -> EvalI 'C (Value 'C)
    concreteParserStackLastRead headers nextIdx
      | nextIdx >= 1 && nextIdx <= toInteger (length headers) =
          concreteHeaderStackRead headers (nextIdx - 1)
      | otherwise = throwControl @'C (AbortReject StackOutOfBounds)

    -- | Symbolic parser-only read for `hs.last`.
    symParserStackLastRead :: [Value 'S] -> SymInteger -> EvalI 'S (Value 'S)
    symParserStackLastRead headers nextIdx =
      let upperBound = fromInteger (toInteger (length headers))
          outOfBounds = (nextIdx G..< 1) G..|| (nextIdx G..> upperBound)
      in G.mrgIf outOfBounds
           (throwControl @'S (AbortReject StackOutOfBounds))
           (symHeaderStackRead headers (nextIdx - 1))
