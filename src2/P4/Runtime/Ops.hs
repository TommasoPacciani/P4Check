{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Unified operations for bitvectors, integers, and symbolic values.
-- This module provides operations that work in both concrete (C) and symbolic (S) modes.
module Runtime.Ops
  ( -- * Bitvector Utilities
    integerToBV
  , boolToSymWordN1
  , getWidth
  , someBVWidth
    -- * Bitvector Concatenation and Slicing
  , concatBits
  , sliceTopBitsSymWordN
  , sliceTopBits
  , sliceBottomBitsSymWordN
    -- * Fresh Symbolic Creation
  , mkSymWordN
  , mkFreshSymWordN
  , mkFreshSymWordNFromIdent
    -- * Concrete BV Creation
  , mkConWordN
    -- * Identifier Conversion
  , toIdent
  ) where

import Data.Proxy (Proxy(..))
import Data.String (fromString)
import GHC.TypeNats (natVal)
import Grisette
import qualified Grisette.Unified as U

--------------------------------------------------------------------------------
-- Bitvector Utilities
--------------------------------------------------------------------------------

-- | Convert SymInteger to SomeSymWordN (truncating to width).
integerToBV :: Int -> SymInteger -> SomeSymWordN
integerToBV bitWidth symInt
  | bitWidth < 1 = error "integerToBV: Width must be at least 1"
  | otherwise =
      case bv bitWidth (0 :: Integer) :: SomeSymWordN of
        SomeSymWordN (_ :: SymWordN n) ->
          SomeSymWordN (symFromIntegral symInt :: SymWordN n)
        _ -> error "integerToBV: unexpected SomeBV variant"

-- | Convert a symbolic bool to a 1-bit symbolic bitvector.
-- true -> 1, false -> 0
boolToSymWordN1 :: SymBool -> SomeSymWordN
boolToSymWordN1 b = SomeSymWordN (U.symIte b (con 1) (con 0) :: SymWordN 1)

-- | Get the width of a SomeSymWordN.
getWidth :: SomeSymWordN -> Int
getWidth (SomeSymWordN (_bitVec :: SymWordN n)) =
  fromIntegral (natVal (Proxy @n))
getWidth _ = error "getWidth: SomeBVLit is not supported"

-- | Get the width of any SomeBV (mode-polymorphic version).
-- Works with both SomeWordN (concrete) and SomeSymWordN (symbolic).
someBVWidth :: SomeBV bv -> Int
someBVWidth (SomeBV (_ :: bv n)) = fromIntegral (natVal (Proxy @n))
someBVWidth (SomeBVLit _) = error "someBVWidth: literal has undetermined width"

--------------------------------------------------------------------------------
-- Bitvector Concatenation and Slicing
--------------------------------------------------------------------------------

-- | Concatenate two bitvectors (mode-polymorphic): high bits ++ low bits.
concatBits :: forall mode. BV (U.GetSomeWordN mode) => U.GetSomeWordN mode -> U.GetSomeWordN mode -> U.GetSomeWordN mode
concatBits = bvConcat

sliceTopBits :: forall mode. BV (U.GetSomeWordN mode) => Int -> U.GetSomeWordN mode -> U.GetSomeWordN mode
sliceTopBits n bits =
  let totalWidth = someBVWidth bits
  in if n <= 0 then error "sliceTopBits: n must be positive"
     else if n > totalWidth then error "sliceTopBits: n > width"
     else bvSelect (totalWidth - n) n bits

-- | Extract the top N bits from a SomeSymWordN.
-- Returns the topmost 'n' bits as a new SomeSymWordN of width n.
sliceTopBitsSymWordN :: Int -> SomeSymWordN -> SomeSymWordN
sliceTopBitsSymWordN n bits =
  let totalWidth = someBVWidth bits
  in if n <= 0 then error "sliceTopBitsSymWordN: n must be positive"
     else if n > totalWidth then error "sliceTopBitsSymWordN: n > width"
     else bvSelect (totalWidth - n) n bits

-- | Extract the bottom N bits from a SomeSymWordN.
-- Returns the least significant 'n' bits as a new SomeSymWordN of width n.
sliceBottomBitsSymWordN :: Int -> SomeSymWordN -> SomeSymWordN
sliceBottomBitsSymWordN n bits =
  let totalWidth = someBVWidth bits
  in if n <= 0 then error "sliceBottomBitsSymWordN: n must be positive"
     else if n > totalWidth then error "sliceBottomBitsSymWordN: n > width"
     else bvSelect 0 n bits

--------------------------------------------------------------------------------
-- Fresh Symbolic Creation
--------------------------------------------------------------------------------

-- | Create a concrete symbolic bitvector with a runtime-determined width.
mkSymWordN :: Int -> Integer -> SomeSymWordN
mkSymWordN bitWidth val
  | bitWidth < 1 = error "Width must be at least 1"
  | otherwise = bv bitWidth val

-- | Create a fresh symbolic variable with dynamic width.
mkFreshSymWordN :: String -> Int -> SomeSymWordN
mkFreshSymWordN name bitWidth
  | bitWidth < 1 = error "Width must be at least 1"
  | otherwise = ssymBV @WordN @SymWordN bitWidth (fromString name)

-- | Like 'mkFreshSymWordN', but seeded from a structured 'Identifier' rather than
-- a flat string name (used by the structured-naming leaf builders).
mkFreshSymWordNFromIdent :: Identifier -> Int -> SomeSymWordN
mkFreshSymWordNFromIdent ident bitWidth
  | bitWidth < 1 = error "Width must be at least 1"
  | otherwise = ssymBV @WordN @SymWordN bitWidth ident

-- | Create a concrete bitvector with a runtime-determined width (for concrete mode).
mkConWordN :: Int -> Integer -> SomeWordN
mkConWordN bitWidth val
  | bitWidth < 1 = error "mkConWordN: Width must be at least 1"
  | otherwise = bv bitWidth val

--------------------------------------------------------------------------------
-- Identifier Conversion
--------------------------------------------------------------------------------

-- | Convert String to Identifier for ssym.
toIdent :: String -> Identifier
toIdent = fromString
