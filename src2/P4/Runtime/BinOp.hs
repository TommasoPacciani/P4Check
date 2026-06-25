{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Runtime binary-operation entry point.
--
-- The value semantics live in the mode-agnostic kernel 'Runtime.ValueOps.binOp'
-- (shared with the elaboration-time compile-time fold so the two phases cannot
-- drift). This module is the thin runtime shell: it pins the kernel to the
-- interpreter monad 'EvalI' and supplies 'interpError' as the kernel's error
-- handler.
module Runtime.BinOp
  ( evalBinOp
  ) where

import Runtime.Value
import Runtime.Env
import qualified Runtime.ValueOps as VO
import qualified Surface.Ast as P4

-- | Evaluate a binary operation (runtime shell over 'Runtime.ValueOps.binOp').
evalBinOp :: forall mode. EvalConfig mode
          => P4.BinaryOperation -> Value mode -> Value mode -> EvalI mode (Value mode)
evalBinOp op left right = VO.binOp (VO.KThrow interpError) op left right
