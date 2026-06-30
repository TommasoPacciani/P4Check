{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

-- | The shared, value-level checksum/hash kernel: the one's-complement 16-bit
-- arithmetic, the CRC byte hashers, the hash-range arithmetic, and the
-- incremental 'ChecksumObject' operations. Consumed by the v1model free-function
-- externs ('Arch.V1Model') and the Tofino @Checksum@ object ('Arch.Tofino').
--
-- Inputs arrive as evaluated 'Value's; serialization to bits goes through
-- 'serializeValueBV' (mode-poly, header-validity-gated) / 'serializeValueBitsWithError'
-- (concrete) rather than any AST-coupled path.
module Runtime.Checksum
  ( -- * Pure mode-poly 16-bit kernel
    computeCsum16
  , computeXor16
  , checksumReplace
  , words16
  , foldWords16
    -- * Concrete CRC byte hashers
  , crc32Hash
  , crc16Hash
    -- * Hash range arithmetic
  , applyHashRange
  , hashBitsByAlgo
    -- * Incremental checksum object
  , checksumZero
  , checksumAdd
  , checksumSubtract
  , checksumGet
  , checksumResult
  , checksumSetState
  , checksumClear
  , checksumVerify
  , checksumUpdate
  , getChecksumObject
  , putChecksumObject
  ) where

import Data.Bits (complement, shiftL, shiftR, xor, (.&.))
import Data.Proxy (Proxy(..))
import GHC.TypeNats (KnownNat, natVal, type (<=))
import Grisette
  ( bv, bvConcat, bvSelect, bvZext, mrgReturn, toSym
  , SomeBV(..), SymWordN, SymInteger, ssym, (#), type (-~>) )
import Grisette.Unified (GetSomeWordN)
import qualified Grisette.Unified as U

import Runtime.Env
  ( ChecksumObject(..), EvalConfig, EvalI, interpError
  , LocalExternObject(..), LocalExternState(..), rtLocalExternState )
import Runtime.Monad (EvalModeFull, get, mrgModify')
import Runtime.Object (ObjectId)
import Runtime.Ops (mkConWordN, mkSymWordN, someBVWidth, toIdent)
import Runtime.Value (Value(..))
import Runtime.Value.Conversion
  ( intToSomeBV, serializeValueBV, serializeValueBitsWithError
  , serializedBitsToBytes
  , someBVEqInt, someBVToInteger, splitInto16BitWords )

--------------------------------------------------------------------------------
-- Pure mode-poly 16-bit kernel (over GetSomeWordN mode)
--------------------------------------------------------------------------------

-- | One's-complement 16-bit checksum over a serialized bit-vector. Pads to a
-- multiple of 16 bits (zero-extend on the right), folds the 16-bit words with
-- end-around carry, then complements.
computeCsum16 :: forall mode. EvalModeFull mode
              => GetSomeWordN mode -> GetSomeWordN mode
computeCsum16 dataBits = complement (foldWords16 @mode (words16 @mode dataBits))

-- | 16-bit XOR fold over a serialized bit-vector. Pads to a multiple of 16 bits,
-- then XOR-folds the words (no end-around carry).
computeXor16 :: forall mode. EvalModeFull mode
             => GetSomeWordN mode -> GetSomeWordN mode
computeXor16 dataBits =
  foldl xor (bv 16 (0 :: Integer) :: GetSomeWordN mode) (words16 @mode dataBits)

-- | RFC 1624 incremental checksum replacement:
-- @HC' = ~(~HC + ~old + new)@. The old/new field width is part of the extern
-- signature (@csum_replace2@ = 16, @csum_replace4@ = 32); reaching a mismatched
-- value is an invariant error, not a place to coerce silently.
checksumReplace :: forall mode. EvalConfig mode
                => Int -> Value mode -> Value mode -> Value mode -> EvalI mode (Value mode)
checksumReplace oldWidth csumVal oldVal newVal = do
  csumBits <- exactBits "checksum" 16 csumVal
  oldBits  <- exactBits "old value" oldWidth oldVal
  newBits  <- exactBits "new value" oldWidth newVal
  let folded = foldWords16 @mode
        (complement csumBits : map complement (words16 @mode oldBits) ++ words16 @mode newBits)
  mrgReturn (VBits (toSym True) (complement folded))
  where
    exactBits :: String -> Int -> Value mode -> EvalI mode (GetSomeWordN mode)
    exactBits label expected = \case
      VBits _ b
        | someBVWidth b == expected -> mrgReturn b
        | otherwise -> interpError
            ("checksumReplace: " ++ label ++ " must be bit<" ++ show expected
             ++ ">, got bit<" ++ show (someBVWidth b) ++ ">")
      _ -> interpError ("checksumReplace: " ++ label ++ " is not bit<>")

-- | Split a bit-vector into its 16-bit words (MSB-first), zero-padding the tail.
words16 :: forall mode. EvalModeFull mode
        => GetSomeWordN mode -> [GetSomeWordN mode]
words16 dataBits =
  let w = someBVWidth dataBits
      paddedWidth = ((w + 15) `div` 16) * 16
      padded = if paddedWidth > w
               then bvConcat dataBits (bv (paddedWidth - w) (0 :: Integer) :: GetSomeWordN mode)
               else dataBits
      numWords = paddedWidth `div` 16
  in [bvSelect (paddedWidth - (i + 1) * 16) 16 padded | i <- [0 .. numWords - 1]]

-- | One's-complement 16-bit sum of a list of 16-bit words (end-around carry).
foldWords16 :: forall mode. EvalModeFull mode
            => [GetSomeWordN mode] -> GetSomeWordN mode
foldWords16 ws =
  let rawSum = foldl (\acc w -> acc + bvZext 32 w) (bv 32 (0 :: Integer) :: GetSomeWordN mode) ws
      fold1 = bvZext 32 (bvSelect 0 16 rawSum) + bvZext 32 (bvSelect 16 16 rawSum)
      fold2 = bvSelect 0 16 fold1 + bvSelect 16 16 fold1
  in bvSelect 0 16 (bvZext 32 fold2)

--------------------------------------------------------------------------------
-- Concrete CRC byte hashers (reproduce the reference algorithms)
--------------------------------------------------------------------------------

-- | CRC-32 (reflected, poly 0xEDB88320) over a byte list.
crc32Hash :: [Integer] -> Integer
crc32Hash bytes = complement (foldl crc32Step 0xFFFFFFFF bytes) .&. 0xFFFFFFFF
  where
    crc32Step :: Integer -> Integer -> Integer
    crc32Step crc byte =
      let crc' = crc `xor` byte
      in foldl (\c _ -> if c .&. 1 /= 0
                        then (c `shiftR` 1) `xor` 0xEDB88320
                        else c `shiftR` 1) crc' [0 .. 7 :: Int]

-- | CRC-16 (reflected, poly 0xA001) over a byte list.
crc16Hash :: [Integer] -> Integer
crc16Hash bytes = foldl crc16Step 0 bytes .&. 0xFFFF
  where
    crc16Step :: Integer -> Integer -> Integer
    crc16Step crc byte =
      let crc' = crc `xor` byte
      in foldl (\c _ -> if c .&. 1 /= 0
                        then ((c `shiftR` 1) `xor` 0xA001) .&. 0xFFFF
                        else (c `shiftR` 1) .&. 0xFFFF) crc' [0 .. 7 :: Int]

--------------------------------------------------------------------------------
-- Hash range arithmetic
--------------------------------------------------------------------------------

-- | Apply the hash range: @result = base + (hash `mod` max)@, or @base@ when
-- @max == 0@. Mode-poly; the result carries the out-parameter's bit-width
-- (@O@ in @hash<O,T,D,M>@), which is independent of @base@'s width @T@.
applyHashRange :: forall mode. EvalConfig mode
               => Integer -> GetSomeWordN mode -> Value mode -> Value mode -> EvalI mode (Value mode)
applyHashRange resultWidth hashBV baseVal maxVal = case (baseVal, maxVal) of
  (VBits _ baseB, VBits _ maxB) ->
    let hashInt = someBVToInteger @mode hashBV
        baseInt = someBVToInteger @mode baseB
        maxInt  = someBVToInteger @mode maxB
        isZeroMax = maxInt U..== toSym (0 :: Integer)
        mkResult i = VBits (toSym True) (intToSomeBV @mode (fromIntegral resultWidth) i)
        modded = U.withMode @mode (hashInt `mod` maxInt) (hashInt `mod` maxInt)
    in U.mrgIf @mode isZeroMax
         (mrgReturn (mkResult baseInt))
         (mrgReturn (mkResult (baseInt + modded)))
  _ -> interpError "applyHashRange: hash base and max must be bit<W> values"

-- | Raw per-algorithm hash/checksum bits over a data value (no range
-- arithmetic), at the algorithm's natural width. Shared by the v1model hash /
-- checksum free-function externs and PSA's @Hash@ / @Checksum@ objects; the
-- algorithm name is the kernel-canonical lowercase form (callers translate
-- their arch's @HashAlgorithm@ enum members to it). Fails loud on an unmodeled
-- algorithm or data that serializes to no bits.
hashBitsByAlgo :: forall mode. EvalConfig mode
               => String -> Value mode -> EvalI mode (GetSomeWordN mode)
hashBitsByAlgo algo dataVal = case algo of
  "identity"     -> serializeData >>= \case
                      Just b  -> mrgReturn b
                      Nothing -> noBits
  "csum16"       -> foldBits (computeCsum16 @mode)
  "xor16"        -> foldBits (computeXor16 @mode)
  "crc32"        -> crcBits (Proxy @32) "crc32" crc32Hash
  "crc16"        -> crcBits (Proxy @16) "crc16" crc16Hash
  "crc32_custom" -> opaqueBits (Proxy @32) "crc32_custom"
                      "crc32_custom: concrete custom-polynomial CRC is not modeled"
  "crc16_custom" -> opaqueBits (Proxy @16) "crc16_custom"
                      "crc16_custom: concrete custom-polynomial CRC is not modeled"
  "lookup3"      -> opaqueBits (Proxy @32) "lookup3"
                      "lookup3: host-defined uBPF VM hash (ubpf_hash helper); no canonical concrete value"
  "random"       -> interpError "hash: HashAlgorithm.random is not yet implemented"
  other          -> interpError ("hash: unsupported algorithm " ++ other)
  where
    serializeData :: EvalI mode (Maybe (GetSomeWordN mode))
    serializeData = serializeValueBV dataVal

    noBits :: EvalI mode a
    noBits = interpError "hash/checksum: data serializes to no bits"

    foldBits :: (GetSomeWordN mode -> GetSomeWordN mode) -> EvalI mode (GetSomeWordN mode)
    foldBits f = serializeData >>= \case
      Just b  -> mrgReturn (f b)
      Nothing -> noBits

    -- Concrete reference CRC over the serialized bytes; symbolic exec models the
    -- hash as an uninterpreted function of the data bits (one symbol per algo +
    -- data width), the sound over-approximation of a CRC's value.
    crcBits :: forall w. (KnownNat w, 1 <= w)
            => Proxy w -> String -> ([Integer] -> Integer) -> EvalI mode (GetSomeWordN mode)
    crcBits _ algoName hashFn = U.withMode @mode
      (do bw <- serializeValueBitsWithError "hash: unbounded integer in data" dataVal
          mrgReturn (bv (fromIntegral (natVal (Proxy @w))) (hashFn (serializedBitsToBytes bw))
                       :: GetSomeWordN mode))
      (serializeData >>= \case
         Just dataBits ->
           let symName = "p4.hash." ++ algoName ++ ".w" ++ show (someBVWidth dataBits)
               rawHash = (ssym (toIdent symName) :: SymInteger -~> SymWordN w)
                           # someBVToInteger @mode dataBits
           in mrgReturn (SomeBV rawHash)
         Nothing -> noBits)

    opaqueBits :: forall w. (KnownNat w, 1 <= w)
               => Proxy w -> String -> String -> EvalI mode (GetSomeWordN mode)
    opaqueBits _ algoName cmsg = U.withMode @mode
      (interpError cmsg)
      (serializeData >>= \case
         Just dataBits ->
           let symName = "p4.hash." ++ algoName ++ ".w" ++ show (someBVWidth dataBits)
               rawHash = (ssym (toIdent symName) :: SymInteger -~> SymWordN w)
                           # someBVToInteger @mode dataBits
           in mrgReturn (SomeBV rawHash)
         Nothing -> noBits)

--------------------------------------------------------------------------------
-- Incremental checksum object
--------------------------------------------------------------------------------

-- | A freshly-cleared checksum accumulator (16-bit zero, no deposit target).
checksumZero :: forall mode. EvalModeFull mode => ChecksumObject mode
checksumZero = ChecksumObject
  { csumAccum   = VBits (toSym True) (U.withMode @mode (mkConWordN 16 0) (mkSymWordN 16 0))
  , csumDeposit = Nothing
  }

-- | The current 16-bit accumulator value (the raw, uncomplemented one's-
-- complement sum). This is the internal state read by @get_state@.
checksumGet :: ChecksumObject mode -> Value mode
checksumGet = csumAccum

-- | The finished checksum: the one's-complement of the accumulator (the value
-- @get@ returns and what a packet carries). The accumulator holds the raw
-- running sum, so the result is its complement (RFC 1624).
checksumResult :: forall mode. EvalModeFull mode => ChecksumObject mode -> Value mode
checksumResult obj = VBits (toSym True) (complement (checksumAccumBits @mode obj))

-- | Restore the accumulator to a previously-saved raw state (@set_state@). The
-- value is the uncomplemented internal sum, as returned by @get_state@.
checksumSetState :: Value mode -> ChecksumObject mode
checksumSetState v = ChecksumObject { csumAccum = v, csumDeposit = Nothing }

-- | Clear the accumulator (@= checksumZero@).
checksumClear :: forall mode. EvalModeFull mode => ChecksumObject mode
checksumClear = checksumZero @mode

-- | Add a value's serialized 16-bit words into the accumulator.
checksumAdd :: forall mode. EvalConfig mode
            => Value mode -> ChecksumObject mode -> EvalI mode (ChecksumObject mode)
checksumAdd value obj = U.withMode @mode
  (do (bits, width) <- serializeChecksumValueBits value
      let accum' = foldSum (checksumAccumInteger obj + foldSum (sum (collectWords16 bits width)))
      pure obj { csumAccum = checksumValue accum' })
  (do mbits <- serializeValueBV value
      let accum' = foldWords16 @mode
                     (checksumAccumBits @mode obj : maybe [] (words16 @mode) mbits)
      pure obj { csumAccum = VBits (toSym True) accum' })

-- | Subtract a value's serialized 16-bit words from the accumulator (add the
-- one's-complement of each word).
checksumSubtract :: forall mode. EvalConfig mode
                 => Value mode -> ChecksumObject mode -> EvalI mode (ChecksumObject mode)
checksumSubtract value obj = U.withMode @mode
  (do (bits, width) <- serializeChecksumValueBits value
      let subtrahend = foldSum (sum [0xFFFF - w | w <- collectWords16 bits width])
          accum' = foldSum (checksumAccumInteger obj + subtrahend)
      pure obj { csumAccum = checksumValue accum' })
  (do mbits <- serializeValueBV value
      let accum' = foldWords16 @mode
                     (checksumAccumBits @mode obj
                        : maybe [] (map complement . words16 @mode) mbits)
      pure obj { csumAccum = VBits (toSym True) accum' })

-- | @verify@: true iff the accumulator is all-ones (the one's-complement sum
-- of a correctly-checksummed payload folds to @0xFFFF@).
checksumVerify :: forall mode. EvalConfig mode
               => ChecksumObject mode -> EvalI mode (Value mode)
checksumVerify obj =
  mrgReturn (VBool (toSym True) (someBVEqInt @mode (complement (checksumAccumBits @mode obj)) 0))

-- | @update(data, zeros_as_ones)@: fold @data@ into the accumulator and return
-- the complemented 16-bit checksum. With @zeros_as_ones@, a zero result is
-- reported as @0xFFFF@.
checksumUpdate :: forall mode. EvalConfig mode
               => Value mode -> Bool -> ChecksumObject mode -> EvalI mode (Value mode)
checksumUpdate value zerosAsOnes obj = U.withMode @mode
  (do (bits, width) <- serializeChecksumValueBits value
      let addend   = foldSum (sum (collectWords16 bits width))
          checksum = complement (foldSum (checksumAccumInteger obj + addend)) .&. 0xFFFF
          checksum' = if zerosAsOnes && checksum == 0 then 0xFFFF else checksum
      mrgReturn (checksumValue checksum'))
  (do mbits <- serializeValueBV value
      let folded   = foldWords16 @mode
                       (checksumAccumBits @mode obj : maybe [] (words16 @mode) mbits)
          zeros16  = bv 16 (0 :: Integer) :: GetSomeWordN mode
          checksum = complement folded
          result | zerosAsOnes = U.symIte @mode (someBVEqInt @mode checksum 0)
                                    (complement zeros16) checksum
                 | otherwise   = checksum
      mrgReturn (VBits (toSym True) result))

-- | Read a checksum object from the per-packet local extern store (a cleared
-- accumulator if it has no entry yet).
getChecksumObject :: forall mode. EvalConfig mode
                  => ObjectId -> EvalI mode (ChecksumObject mode)
getChecksumObject oid = do
  cfg <- get
  case lookup oid (unLocalExternState (rtLocalExternState cfg)) of
    Just (LocalChecksum obj) -> pure obj
    Nothing                  -> pure (checksumZero @mode)

-- | Write a checksum object back into the per-packet local extern store.
putChecksumObject :: forall mode. EvalConfig mode
                  => ObjectId -> ChecksumObject mode -> EvalI mode ()
putChecksumObject oid obj =
  mrgModify' @mode $ \cfg ->
    let st = rtLocalExternState cfg
        go [] = [(oid, LocalChecksum obj)]
        go ((oid', v') : rest)
          | oid == oid' = (oid, LocalChecksum obj) : rest
          | otherwise   = (oid', v') : go rest
    in cfg { rtLocalExternState = st { unLocalExternState = go (unLocalExternState st) } }

--------------------------------------------------------------------------------
-- Internal helpers (shared across the object arms)
--------------------------------------------------------------------------------

-- Concrete serialization, with a checksum-specific error message.
serializeChecksumValueBits :: Value 'U.C -> EvalI 'U.C (Integer, Int)
serializeChecksumValueBits =
  serializeValueBitsWithError
    "Runtime.Checksum: unexpected unbounded integer in checksum data"

-- The 16-bit accumulator as a symbolic bit-vector.
checksumAccumBits :: forall mode. ChecksumObject mode -> GetSomeWordN mode
checksumAccumBits obj = case csumAccum obj of
  VBits _ b -> b
  _         -> error "checksumAccumBits: checksum accumulator is not a bitvector"

-- The 16-bit accumulator as a concrete integer.
checksumAccumInteger :: ChecksumObject 'U.C -> Integer
checksumAccumInteger obj = case csumAccum obj of
  VBits _ b -> toInteger b .&. 0xFFFF
  _         -> error "checksumAccumInteger: checksum accumulator is not a bitvector"

-- A concrete 16-bit accumulator value.
checksumValue :: Integer -> Value 'U.C
checksumValue v = VBits True (bv 16 (v .&. 0xFFFF))

-- Concrete 16-bit words of a (bits, width) pair (MSB-first, zero-padded).
collectWords16 :: Integer -> Int -> [Integer]
collectWords16 _ 0 = []
collectWords16 bits width =
  let paddedWidth = ((width + 15) `div` 16) * 16
      paddedBits = bits `shiftL` (paddedWidth - width)
  in splitInto16BitWords paddedBits paddedWidth

-- One's-complement carry fold of a concrete integer sum.
foldSum :: Integer -> Integer
foldSum s
  | s > 0xFFFF = foldSum ((s .&. 0xFFFF) + (s `shiftR` 16))
  | otherwise  = s .&. 0xFFFF
