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

module Runtime.HeaderStack
  ( concreteHeaderStackRead
  , symHeaderStackRead
  , invalidStackHeaderValue
  , headerStackMethodCount
  , invalidateHeader
  , invalidateStackValue
  , pushFrontHeaders
  , popFrontHeaders
  , headerStackPushFront
  , headerStackPopFront
  , concreteHeaderStackUpdateV
  , symHeaderStackUpdateV
  , concreteParserStackNextWrite
  , symParserStackNextWrite
  , updateSlice
  ) where

import Data.Bits (complement, (.&.), (.|.), shiftL)
import Data.Proxy ()
import GHC.TypeNats (KnownNat, type (<=))
import Grisette hiding ((.==), (./=), width)
import qualified Grisette as G
import Grisette.Unified
import qualified Grisette.Unified as U
import Foundation.Type
import Runtime.Value
import Runtime.Value.Conversion (someBVToInteger)
import Runtime.Monad
import Runtime.Env
import Runtime.Ops ()

-- | Concrete mode: read from header stack at a given index.
concreteHeaderStackRead :: [Value 'C] -> Integer -> EvalI 'C (Value 'C)
concreteHeaderStackRead headers idx
  | idx >= 0 && idx < toInteger (length headers) =
      mrgReturn $ headers !! fromInteger idx
  | otherwise = interpError $ "Header stack index out of bounds: " ++ show idx
                           ++ " (size: " ++ show (length headers) ++ ")"

-- | Symbolic mode: read from header stack with symbolic index.
-- Uses an ITE chain: ite(idx==0, h0, ite(idx==1, h1, ...)). Callers gate this
-- with an in-bounds check (see 'FieldAccess'), so the index is always within
-- [0, size); a symbolic index matching no slot is an invariant break and fails
-- loud rather than aliasing the last element.
symHeaderStackRead :: EvalConfig 'S
                   => [Value 'S] -> SymInteger -> EvalI 'S (Value 'S)
symHeaderStackRead [] _symIdx = interpError "symHeaderStackRead: empty header stack"
symHeaderStackRead values symIdx =
  case traverse asHeader values of
    Just headers ->
      foldr checkIdx
            (interpError "symHeaderStackRead: symbolic index out of bounds (caller must gate with an in-bounds check)")
            (zip [0..] headers)
    Nothing ->
      interpError "symHeaderStackRead: symbolic non-header stack read is NoStrategy"
  where
    asHeader (VHeader hdr) = Just hdr
    asHeader _ = Nothing
    checkIdx (i, hdr) acc =
      G.mrgIf (symIdx G..== fromInteger i) (mrgReturn $ VHeader hdr) acc

-- | Create a placeholder invalid header after a parser reject.
-- The parser stops immediately after rejection, so this value should not become observable.
invalidStackHeaderValue :: forall mode. EvalConfig mode
                        => [Value mode] -> EvalI mode (Value mode)
invalidStackHeaderValue (val : _) = return $ invalidateStackValue val
invalidStackHeaderValue [] = interpError "invalidStackHeaderValue: empty header stack"

-- | Extract a concrete non-negative shift amount for header stack methods.
-- P4 requires push_front/pop_front counts to be compile-time known integers.
headerStackMethodCount :: forall mode. EvalCStep mode
                       => String -> Value mode -> EvalI mode Integer
headerStackMethodCount methodName val = do
  count <- case val of
    VInteger _ i -> withMode @mode
      (mrgReturn i)
      (case toCon i of
         Just n -> mrgReturn n
         Nothing -> interpError $ methodName ++ ": count must be compile-time known")
    VInt _ _ i -> withMode @mode
      (mrgReturn i)
      (case toCon i of
         Just n -> mrgReturn n
         Nothing -> interpError $ methodName ++ ": count must be compile-time known")
    VBits _ bits -> withMode @mode
      (mrgReturn $ someBVToInteger @mode bits)
      (case toCon (someBVToInteger @mode bits) of
         Just n -> mrgReturn n
         Nothing -> interpError $ methodName ++ ": count must be compile-time known")
    _ -> interpError $ methodName ++ ": count must be an integer"
  if count < 0
    then interpError $ methodName ++ ": count must be non-negative"
    else mrgReturn count

-- | setInvalid() only changes validity; field values remain untouched.
invalidateHeader :: forall mode. ToSym Bool (GetBool mode) => Header mode -> Header mode
invalidateHeader hdr = hdr { hdrValid = toSym False }

invalidateStackValue :: forall mode. ToSym Bool (GetBool mode) => Value mode -> Value mode
invalidateStackValue (VHeader hdr) = VHeader (invalidateHeader hdr)
invalidateStackValue (VHeaderUnion name members) =
  VHeaderUnion name [(n, invalidateHeader h) | (n, h) <- members]
invalidateStackValue val = val

clampHeaderStackShift :: [Value mode] -> Integer -> Int
clampHeaderStackShift headers count =
  min (length headers) (fromInteger count)

pushFrontHeaders :: forall mode. ToSym Bool (GetBool mode)
                 => [Value mode] -> Integer -> [Value mode]
pushFrontHeaders headers count =
  let amt = clampHeaderStackShift headers count
  in [ if i < amt
         then invalidateStackValue (headers !! i)
         else headers !! (i - amt)
     | i <- [0 .. length headers - 1]
     ]

popFrontHeaders :: forall mode. ToSym Bool (GetBool mode)
                => [Value mode] -> Integer -> [Value mode]
popFrontHeaders headers count =
  let amt = clampHeaderStackShift headers count
      size = length headers
  in [ if i + amt < size
         then headers !! (i + amt)
         else invalidateStackValue (headers !! i)
     | i <- [0 .. size - 1]
     ]

-- | @push_front(count)@: prepend @count@ invalid headers, advancing nextIndex
-- (clamped to the stack size). Returns the updated stack value (the caller
-- writes it back to the receiver l-value). Mode-polymorphic via 'withMode': the
-- concrete branch clamps with 'min'; the symbolic branch with a 'G.symIte'.
headerStackPushFront :: forall mode. EvalCStep mode
                     => Integer -> GetInteger mode -> ValType -> [Value mode] -> Integer
                     -> EvalI mode (Value mode)
headerStackPushFront size nextIdx elemType headers count = withMode @mode
  (let shiftedHeaders = pushFrontHeaders headers count
       nextIdx' = min size (nextIdx + count)
   in mrgReturn $ VHeaderStack size nextIdx' elemType shiftedHeaders)
  (let shiftedHeaders = pushFrontHeaders headers count
       rawNextIdx = nextIdx + fromInteger count
       nextIdx' = G.symIte (rawNextIdx G..> fromInteger size) (fromInteger size) rawNextIdx
   in mrgReturn $ VHeaderStack size nextIdx' elemType shiftedHeaders)

-- | @pop_front(count)@: drop @count@ headers from the front, decreasing
-- nextIndex (clamped at 0). Returns the updated stack value.
headerStackPopFront :: forall mode. EvalCStep mode
                    => Integer -> GetInteger mode -> ValType -> [Value mode] -> Integer
                    -> EvalI mode (Value mode)
headerStackPopFront size nextIdx elemType headers count = withMode @mode
  (let shiftedHeaders = popFrontHeaders headers count
       nextIdx' = max 0 (nextIdx - count)
   in mrgReturn $ VHeaderStack size nextIdx' elemType shiftedHeaders)
  (let shiftedHeaders = popFrontHeaders headers count
       nextIdx' = G.symIte (nextIdx G..>= fromInteger count) (nextIdx - fromInteger count) 0
   in mrgReturn $ VHeaderStack size nextIdx' elemType shiftedHeaders)

-- | Concrete mode: update header stack at a given index (takes Value, extracts Header).
concreteHeaderStackUpdateV :: [Value 'C] -> Integer -> Value 'C
                           -> EvalI 'C [Value 'C]
concreteHeaderStackUpdateV headers idx val
  | idx >= 0 && idx < toInteger (length headers) =
      case splitAt (fromInteger idx) headers of
        (before, _ : after) -> mrgReturn $ before ++ [val] ++ after
        _ -> interpError $ "Header stack update index out of bounds: " ++ show idx
  | otherwise = interpError $ "Header stack update index out of bounds: " ++ show idx

-- | Symbolic mode: update header stack with symbolic index (takes Value, extracts Header).
-- Each element becomes: ite(idx==i, newHdr, oldHdr)
symHeaderStackUpdateV :: EvalConfig 'S
                      => [Value 'S] -> SymInteger -> Value 'S
                      -> EvalI 'S [Value 'S]
symHeaderStackUpdateV values symIdx val =
  case (val, traverse asHeader values) of
    (VHeader newHdr, Just headers) ->
      mapM updateAt (zip [0..] headers)
      where
        updateAt (i, oldHdr) =
          U.mrgIf @'S (symIdx G..== fromInteger i) (mrgReturn (VHeader newHdr)) (mrgReturn (VHeader oldHdr))
    _ -> interpError "symHeaderStackUpdateV: symbolic non-header stack update is NoStrategy"
  where
    asHeader (VHeader hdr) = Just hdr
    asHeader _ = Nothing

-- | Concrete parser-only write for `hs.next = hdr`.
concreteParserStackNextWrite :: Integer -> Integer -> ValType -> [Value 'C] -> Value 'C
                             -> EvalI 'C (Value 'C)
concreteParserStackNextWrite size nextIdx elemType headers newVal
  | nextIdx >= 0 && nextIdx < toInteger (length headers) = do
      updatedHeaders <- concreteHeaderStackUpdateV headers nextIdx newVal
      mrgReturn $ VHeaderStack size (nextIdx + 1) elemType updatedHeaders
  | otherwise = throwControl @'C (AbortReject StackOutOfBounds)

-- | Symbolic parser-only write for `hs.next = hdr`.
symParserStackNextWrite :: EvalConfig 'S
                        => Integer -> SymInteger -> ValType -> [Value 'S] -> Value 'S
                        -> EvalI 'S (Value 'S)
symParserStackNextWrite size nextIdx elemType headers newVal =
  let upperBound = fromInteger (toInteger (length headers))
      outOfBounds = (nextIdx G..< 0) G..|| (nextIdx G..>= upperBound)
  in G.mrgIf outOfBounds
       (throwControl @'S (AbortReject StackOutOfBounds))
       (do
           updatedHeaders <- symHeaderStackUpdateV headers nextIdx newVal
           mrgReturn $ VHeaderStack size (nextIdx + 1) elemType updatedHeaders)

--------------------------------------------------------------------------------
-- Slice Assignment Helper
--------------------------------------------------------------------------------

-- | Update a slice of a bitvector: base[hi:lo] = newSlice
-- Returns a new bitvector with bits [hi:lo] replaced by newSlice.
-- Uses mask-based approach: (base AND NOT mask) OR (newSlice << lo)
updateSlice :: forall mode. EvalConfig mode
            => GetSomeWordN mode -> Int -> Int -> GetSomeWordN mode
            -> EvalI mode (GetSomeWordN mode)
updateSlice baseBV hi lo newSliceBV = withMode @mode
  (updateSliceConcrete baseBV hi lo newSliceBV)
  (updateSliceSymbolic baseBV hi lo newSliceBV)
  where
    -- | Concrete mode slice update
    updateSliceConcrete :: SomeWordN -> Int -> Int -> SomeWordN -> EvalI 'C SomeWordN
    updateSliceConcrete (SomeBV (base :: WordN n)) hi' lo' (SomeBV (newSlice :: WordN m)) = do
      let sliceWidth = hi' - lo' + 1
          -- Create mask with 1s in positions [hi:lo]
          mask :: Integer
          mask = ((1 `shiftL` sliceWidth) - 1) `shiftL` lo'
          -- Clear the slice bits in base
          baseInt = toInteger base
          clearedBase = baseInt .&. complement mask
          -- Extend newSlice to base width and shift to position
          newSliceInt = toInteger newSlice
          shiftedNew = (newSliceInt .&. ((1 `shiftL` sliceWidth) - 1)) `shiftL` lo'
          -- Combine
          result = clearedBase .|. shiftedNew
      mrgReturn $ SomeBV (fromInteger result :: WordN n)
    updateSliceConcrete _ _ _ _ =
      interpError "updateSliceConcrete: SomeBVLit is not supported"

    -- | Symbolic mode slice update
    updateSliceSymbolic :: SomeSymWordN -> Int -> Int -> SomeSymWordN -> EvalI 'S SomeSymWordN
    updateSliceSymbolic (SomeBV (base :: SymWordN baseWidthNat)) hi' lo' (SomeBV (newSlice :: SymWordN sliceWidthNat)) = do
      let sliceWidth = hi' - lo' + 1
          -- Create mask with 1s in positions [hi:lo]
          mask :: SymWordN baseWidthNat
          mask = fromInteger (((1 `shiftL` sliceWidth) - 1) `shiftL` lo')
          -- Clear the slice bits in base
          clearedBase = base .&. complement mask
          -- We need to extend newSlice to width n and shift
          -- Since we can't easily change widths symbolically, use concrete mask approach
          -- Extend by zero-extending the slice value interpreted as integer
          -- For symbolic, we use the mask approach with the original bitvector
          -- newSlice needs to be zero-extended to the base width.
          extendedNew = extendSliceToWidth @baseWidthNat @sliceWidthNat newSlice
          shiftedNew = extendedNew `shiftL` lo'
          maskedNew = shiftedNew .&. mask
          result = clearedBase .|. maskedNew
      mrgReturn $ SomeBV result
      where
        -- | Extend a symbolic bitvector to a larger width (zero-extend)
        extendSliceToWidth :: forall target source. (KnownNat target, 1 <= target, KnownNat source, 1 <= source)
                           => SymWordN source -> SymWordN target
        extendSliceToWidth slice =
          -- Convert slice to integer then back to target width
          -- This works because we're zero-extending
          let sliceAsInt = G.symFromIntegral slice :: SymInteger
          in G.symFromIntegral sliceAsInt
    updateSliceSymbolic _ _ _ _ =
      interpError "updateSliceSymbolic: SomeBVLit is not supported"
