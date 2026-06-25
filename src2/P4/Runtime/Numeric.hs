{-# LANGUAGE FlexibleContexts #-}

-- | Pure numeric helper shared by the value-operation kernel.
--
-- 'widenToMatch' performs the P4 implicit zero-extension of the narrower
-- operand. The bit-vector arithmetic / comparison / shift / signed-wrap
-- semantics themselves are mode-agnostic in 'Runtime.ValueOps' (via Grisette
-- Unified) and no longer need a concrete\/symbolic split here.
module Runtime.Numeric
  ( widenToMatch
  ) where

import Grisette hiding ((.==), (./=), width)
import Runtime.Ops (someBVWidth)

-- | Zero-extend the narrower bitvector to match the wider one's width (P4 implicit cast).
-- If widths already match, returns them unchanged.
widenToMatch :: (SizedBV bv) => SomeBV bv -> SomeBV bv -> (SomeBV bv, SomeBV bv)
widenToMatch a b =
  let wa = someBVWidth a
      wb = someBVWidth b
  in if wa == wb then (a, b)
     else if wa < wb then (bvZext wb a, b)
     else (a, bvZext wa b)
