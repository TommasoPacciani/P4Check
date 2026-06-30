{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

module Runtime.Value.Conversion
  ( vBitsToSymInteger
  , valueToType
  , defaultValueForType
  , toBoolCondition
  , someBVToInteger
  , someBVEqInt
  , requireConcreteInteger
  , requireConcreteInteger'
  , createZeroValue
  , mkZeroBV
  , signedToUnsigned
  , intToSomeBV
  , boolToSomeBV
  , serializeValueBits
  , serializeValuesBits
  , serializeValueBitsWithError
  , serializeValuesBitsWithError
  , serializeValueBV
  , appendSerializedBits
  , serializedBitsToBytes
  , splitInto16BitWords
  ) where

import Control.Monad (foldM)
import Data.Bits (shiftL, shiftR, (.&.), (.|.))
import Data.Functor.Identity (Identity(..))
import Grisette hiding ((.==), (./=), width)
import qualified Grisette as G
import qualified Grisette.Internal.Core.Data.Class.SymFromIntegral as SFI
import Grisette.Unified
import qualified Grisette.Unified as U

import Runtime.Context ()
import Runtime.Env (EvalConfig, EvalI, interpError)
import Runtime.Fresh ()
import Runtime.Monad
import Runtime.Ops (mkConWordN, mkSymWordN, someBVWidth)
import Foundation.Type
import Runtime.Value

import Surface.Ast ()

vBitsToSymInteger :: forall mode. EvalMode mode
                  => Value mode -> EvalI mode (GetInteger mode)
vBitsToSymInteger val = case val of
  VInteger _ symInt -> return symInt
  VInt _ _ symInt -> return symInt
  VBits _ someBV -> someBVToIntegerI @mode someBV
  _ -> interpError $ "vBitsToSymInteger: expected numeric value, got " ++ valueType val
  where
    valueType (VBool _ _) = "VBool"
    valueType (VBits _ _) = "VBits"
    valueType (VInteger _ _) = "VInteger"
    valueType (VInt _ _ _) = "VInt"
    valueType VVoid = "VVoid"
    valueType _ = "other"

    someBVToIntegerI :: forall mode'. EvalMode mode' => GetSomeWordN mode' -> EvalI mode' (GetInteger mode')
    someBVToIntegerI someBV = withMode @mode'
      (unarySomeBV
        (\(wordBits :: WordN n) -> return (Prelude.toInteger wordBits))
        (\_ -> interpError "vBitsToSymInteger: SomeBVLit is not supported in concrete mode")
        someBV)
      (unarySomeBV
        (\(symBits :: SymWordN n) -> return (SFI.symFromIntegral symBits :: SymInteger))
        (\_ -> interpError "vBitsToSymInteger: SomeBVLit is not supported in symbolic mode")
        someBV)

valueToType :: forall mode. EvalModeFull mode => Value mode -> ValType
valueToType (VBool _ _) = TBool
valueToType (VBits _ bits) = TBits (fromIntegral (someBVWidth bits))
valueToType (VInt _ w _) = TInt w
valueToType (VInteger _ _) = TInteger
valueToType (VStruct fields) = TStruct "" [ (n, valueToType @mode v) | (n, v) <- fields ]
valueToType (VHeader hdr) = THeader (hdrName hdr) [ (n, valueToType @mode v) | (n, v) <- hdrFields hdr ]
valueToType (VHeaderUnion name members) = THeaderUnion name [ (n, valueToType @mode (VHeader h)) | (n, h) <- members ]
valueToType (VHeaderStack size _ elemType _) = THeaderStack elemType size
valueToType (VTuple vs) = TTuple [ valueToType @mode v | v <- vs ]
valueToType (VRange lo _) = TList (valueToType @mode lo)
valueToType (VList (v:_)) = TList (valueToType @mode v)
valueToType (VString _ _) = TString
valueToType (VError _ _) = TError
valueToType (VVarbit _ maxW _ _) = TVarbit maxW
-- A strict-mode missing-input sentinel carries its own declared value type.
valueToType (VMissingInput t _) = t
-- The remaining carriers are not values (void return, select wildcard, packet
-- I/O sentinels, an element-less empty list): they have no value type. They never
-- reach a real caller of 'valueToType'; reaching one is a bug, so fail loud
-- rather than fabricate a type (no silent fallback).
valueToType v = error ("valueToType: non-value carrier has no value type: " ++ nonValueTag v)
  where
    nonValueTag VVoid          = "VVoid"
    nonValueTag VDontCare      = "VDontCare"
    nonValueTag VInf           = "VInf"
    nonValueTag (VPacketTail _) = "VPacketTail"
    nonValueTag (VList [])     = "VList []"
    nonValueTag _              = "?"

mkErrorValue :: forall mode. EvalModeFull mode => String -> Value mode
mkErrorValue name = withMode @mode
  (VError True (Identity (P4ErrorName name)))
  (VError (con True) (mrgSingle (P4ErrorName name)))

defaultValueForType :: forall mode. EvalConfig mode
                    => ValType -> EvalI mode (Value mode)
defaultValueForType t = case t of
  TBits w   -> mrgReturn $ VBits (toSym True) (bv (fromInteger w) (0 :: Integer))
  TInt w    -> mrgReturn $ VInt (toSym True) w (toSym (0 :: Integer))
  TInteger  -> mrgReturn $ VInteger (toSym True) (toSym (0 :: Integer))
  TBool     -> mrgReturn $ VBool (toSym True) (toSym False)
  TError    -> mrgReturn $ mkErrorValue @mode "NoError"
  TStruct _ fields -> do
    fieldVals <- mapM
      (\(fn, ft) -> do
          v <- defaultValueForType @mode ft
          return (fn, v))
      fields
    mrgReturn $ VStruct fieldVals
  _         -> interpError $ "defaultValueForType: unsupported type: " ++ show t

toBoolCondition :: forall mode. EvalConfig mode
                => Value mode -> EvalI mode (GetBool mode)
toBoolCondition val = case val of
  VBool _defined b -> mrgReturn b
  VBits _ bits -> mrgReturn $ withMode @mode
    (unarySomeBV (\word -> word /= 0) (error "toBoolCondition: SomeBVLit is not supported") bits)
    (unarySomeBV (\word -> symNot (word G..== 0)) (error "toBoolCondition: SomeBVLit is not supported") bits)

  _ -> interpError $ "toBoolCondition: cannot convert to boolean: " ++ valueType val
  where
    valueType :: Value mode -> String
    valueType (VBool _ _) = "VBool"
    valueType (VBits _ _) = "VBits"
    valueType (VInteger _ _) = "VInteger"
    valueType (VInt _ _ _) = "VInt"
    valueType (VError _ _) = "VError"
    valueType (VStruct _) = "VStruct"
    valueType (VHeader _) = "VHeader"
    valueType VVoid = "VVoid"
    valueType _ = "other"

-- | Equality of a bit-vector against a constant, decided in the bit-vector
-- domain: the constant is materialised at the operand's own width and compared
-- with a native bit-vector @==@ (no widening to 'Integer', so the lowered SMV
-- stays in the bit-vector fragment — BTOR2-representable). A constant that does
-- not fit the width can never equal a value of that width, so it folds to
-- 'False' (this preserves the semantics the old Integer comparison gave for
-- free).
someBVEqInt :: forall mode. EvalModeFull mode => GetSomeWordN mode -> Integer -> GetBool mode
someBVEqInt sbv i =
  let w = someBVWidth sbv
  in if i < 0 || i >= shiftL (1 :: Integer) w
       then toSym False
       else sbv U..== withMode @mode (mkConWordN w i) (mkSymWordN w i)

someBVToInteger :: forall mode. EvalModeFull mode => GetSomeWordN mode -> GetInteger mode
someBVToInteger sbv = withMode @mode
  (unarySomeBV
    (\(wordBits :: WordN n) -> Prelude.toInteger wordBits)
    (\_ -> error "someBVToInteger: SomeBVLit not supported")
    sbv)
  (unarySomeBV
    (\(symBits :: SymWordN n) -> SFI.symFromIntegral symBits :: SymInteger)
    (\_ -> error "someBVToInteger: SomeBVLit not supported")
    sbv)

requireConcreteInteger :: forall mode. EvalConfig mode
                       => String -> Value mode -> EvalI mode Integer
requireConcreteInteger ctx val = case val of
  VInteger _ i -> requireConcreteInteger' @mode ctx i
  VInt _ _ i -> requireConcreteInteger' @mode ctx i
  VBits _ bits -> requireConcreteInteger' @mode ctx (someBVToInteger @mode bits)
  _ -> interpError $ ctx ++ " must be an integer"

requireConcreteInteger' :: forall mode. EvalConfig mode
                        => String -> GetInteger mode -> EvalI mode Integer
requireConcreteInteger' ctx i = withMode @mode
  (mrgReturn i)
  (case toCon i of
     Just concrete -> mrgReturn concrete
     Nothing -> interpError $ ctx ++ " must be concrete in symbolic mode")

createZeroValue :: forall mode. (EvalMode mode, ToSym Integer (GetInteger mode))
                => ValType -> Value mode
createZeroValue elemType = case elemType of
  TBits w -> VBits (toSym True) (mkZeroBV @mode (fromIntegral w))
  TInt w -> VInt (toSym True) w (toSym (0 :: Integer))
  TBool -> VBool (toSym True) (toSym False)
  _ -> error $ "createZeroValue: unsupported element type: " ++ show elemType

mkZeroBV :: forall mode. EvalMode mode => Int -> GetSomeWordN mode
mkZeroBV zeroWidth = withMode @mode
  (mkConWordN zeroWidth 0)
  (mkSymWordN zeroWidth 0)

-- | Convert a signed integer to its unsigned representation for a given bit width.
signedToUnsigned :: Integer -> Integer -> Integer
signedToUnsigned w v = if v < 0 then v + 2^w else v

-- | Convert a signed integer value to a bitvector (mode-polymorphic).
intToSomeBV :: forall mode. EvalMode mode => Integer -> GetInteger mode -> GetSomeWordN mode
intToSomeBV w intVal = withMode @mode
  (mkConWordN (fromIntegral w) (signedToUnsigned w intVal))
  (case conView intVal of
    Just i -> mkSymWordN (fromIntegral w) (signedToUnsigned w i)
    Nothing -> unsafeSomeBV (fromIntegral w) (\(_ :: proxy n) -> SFI.symFromIntegral intVal :: SymWordN n))

-- | Convert a boolean to a 1-bit bitvector (mode-polymorphic).
boolToSomeBV :: forall mode. EvalMode mode => GetBool mode -> GetSomeWordN mode
boolToSomeBV b = withMode @mode
  (if b then bv 1 (1 :: Integer) else bv 1 (0 :: Integer))
  (SomeSymWordN (U.symIte b (con 1 :: SymWordN 1) (con 0)))

serializeValueBits
  :: forall.
     Value 'C
  -> EvalI 'C (Integer, Int)
serializeValueBits =
  serializeValueBitsWithError
    "serializeValueBits: unexpected unbounded integer in serialized data"

serializeValuesBits
  :: forall.
     [Value 'C]
  -> EvalI 'C (Integer, Int)
serializeValuesBits =
  serializeValuesBitsWithError
    "serializeValueBits: unexpected unbounded integer in serialized data"

serializeValueBitsWithError
  :: forall.
     String
  -> Value 'C
  -> EvalI 'C (Integer, Int)
serializeValueBitsWithError integerError value = case value of
  VTuple values -> serializeValuesBitsWithError integerError values
  VStruct fields -> serializeValuesBitsWithError integerError (map snd fields)
  VHeader header ->
    if hdrValid header
      then serializeValuesBitsWithError integerError (map snd (hdrFields header))
      else mrgReturn (0, 0)
  VHeaderUnion _ members ->
    serializeValuesBitsWithError integerError (map (VHeader . snd) members)
  VHeaderStack _ _ _ headers ->
    serializeValuesBitsWithError integerError headers
  VBool _ boolValue ->
    mrgReturn (if boolValue then 1 else 0, 1)
  VInt _ width intValue ->
    let intWidth = fromIntegral width
        mask = if intWidth <= 0 then 0 else (1 `shiftL` intWidth) - 1
    in mrgReturn (intValue .&. mask, intWidth)
  VVarbit _ _ someBv len ->
    let bitWidth = min (fromIntegral len) (someBVWidth someBv)
        mask = if bitWidth <= 0 then 0 else (1 `shiftL` bitWidth) - 1
    in mrgReturn (toInteger someBv .&. mask, bitWidth)
  VBits _ someBv ->
    mrgReturn (toInteger someBv, someBVWidth someBv)
  VInteger _ _ ->
    interpError integerError
  _ ->
    interpError "serializeValueBitsWithError: non-serializable value (string/error/void/dontcare/range/list/ref/object/packet-tail/missing-input) reached packet/checksum serialization"

serializeValuesBitsWithError
  :: forall.
     String
  -> [Value 'C]
  -> EvalI 'C (Integer, Int)
serializeValuesBitsWithError integerError values = foldM appendValue (0, 0) values
  where
    appendValue acc value = do
      bits <- serializeValueBitsWithError integerError value
      mrgReturn (appendSerializedBits acc bits)

appendSerializedBits :: (Integer, Int) -> (Integer, Int) -> (Integer, Int)
appendSerializedBits (accValue, accWidth) (newValue, newWidth) =
  ((accValue `shiftL` newWidth) .|. newValue, accWidth + newWidth)

serializedBitsToBytes :: (Integer, Int) -> [Integer]
serializedBitsToBytes (_, 0) = []
serializedBitsToBytes (bits, bitWidth) =
  -- Byte-align by zero-padding the HIGH end (the value keeps its low-bit
  -- position), matching bmv2's hash byte serialization of sub-byte fields: a
  -- bit<12> @0x456@ serializes as the bytes @[0x04, 0x56]@, not @[0x45, 0x60]@.
  let paddedWidth = ((bitWidth + 7) `div` 8) * 8
  in splitIntoBytes bits paddedWidth
  where
    splitIntoBytes _ 0 = []
    splitIntoBytes value width =
      let highByte = (value `shiftR` (width - 8)) .&. 0xFF
      in highByte : splitIntoBytes value (width - 8)

splitInto16BitWords :: Integer -> Int -> [Integer]
splitInto16BitWords _ 0 = []
splitInto16BitWords value bitWidth
  | bitWidth <= 16 = [value .&. 0xFFFF]
  | otherwise =
      let highWord = (value `shiftR` (bitWidth - 16)) .&. 0xFFFF
      in highWord : splitInto16BitWords value (bitWidth - 16)

-- | Serialize a value into a single mode-polymorphic bit-vector, gating header
-- fields by validity (invalid headers contribute zeros). Returns 'Nothing' for
-- empty data, since a bit-vector cannot have zero width. The symbolic analogue
-- of 'serializeValueBitsWithError', for hash/checksum inputs.
serializeValueBV
  :: forall mode. EvalConfig mode
  => Value mode -> EvalI mode (Maybe (GetSomeWordN mode))
serializeValueBV value = case value of
  VTuple values -> foldM appendValue Nothing values
  VStruct fields -> foldM appendValue Nothing (map snd fields)
  VHeader header -> do
    inner <- foldM appendValue Nothing (map snd (hdrFields header))
    mrgReturn $ fmap
      (\bits -> U.symIte @mode (hdrValid header) bits (mkZeroBV @mode (someBVWidth bits)))
      inner
  VHeaderUnion _ members -> foldM appendValue Nothing (map (VHeader . snd) members)
  VHeaderStack _ _ _ headers -> foldM appendValue Nothing headers
  VBool _ b -> mrgReturn $ Just (boolToSomeBV @mode b)
  VInt _ width intValue -> mrgReturn $ Just (intToSomeBV @mode width intValue)
  VVarbit _ _ someBv _ -> mrgReturn $ Just someBv
  VBits _ someBv -> mrgReturn $ Just someBv
  VInteger _ _ ->
    interpError "serializeValueBV: unexpected unbounded integer in hash/checksum data"
  _ -> interpError "serializeValueBV: non-serializable value reached hash/checksum serialization"
  where
    appendValue
      :: Maybe (GetSomeWordN mode) -> Value mode -> EvalI mode (Maybe (GetSomeWordN mode))
    appendValue acc v = do
      bits <- serializeValueBV v
      mrgReturn $ case (acc, bits) of
        (Nothing, r) -> r
        (l, Nothing) -> l
        (Just l, Just r) -> Just (bvConcat l r)
