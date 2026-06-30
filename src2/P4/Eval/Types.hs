{-# LANGUAGE GHC2024 #-}

module Eval.Types
  ( EvalArchExt(..)
  , LRef(..)
  , LStep(..)
  , EvalOps(..)
  ) where

import Data.Void (Void, absurd)

import qualified Core as C
import qualified Grisette.Unified as U
import qualified Surface.Ast as CA
import Runtime.Env (Callable, EvalCStep, EvalI, Loc)
import Runtime.Value (Value, Bound)

-- | Evaluate this architecture's extern grammar (the @x@ filling 'Core.EArch').
-- The eval-side mirror of 'Elaborate.ArchElab'. An instance evaluates its
-- node's already-elaborated 'Core.Expr' children with 'evalExpr' and performs
-- the extern's effect in the real runtime monad.
class EvalArchExt x where
  evalArchExt :: forall mode. EvalCStep mode
              => CA.Location -> x -> EvalI mode (Value mode)

-- | The eBPF family has no architecture externs, so 'Core.EArch' can never
-- occur in its language: 'Void' is uninhabited.
instance EvalArchExt Void where
  evalArchExt _ = absurd

-- | A resolved l-value reference: the root variable's store 'Loc' (looked up
-- once, so the address is fixed even if the name is later rebound) plus a frozen
-- access path into the value at that cell. This is the address-with-path idiom
-- already used by 'ChecksumDepositTarget' (@(Loc, [String])@), extended with
-- frozen indices and slices. 'LDiscard' is the don't-care target @_@.
data LRef mode
  = LRef Loc [LStep mode]
  | LDiscard

-- | One step of a resolved access path, from the root cell outward.
data LStep mode
  = LField CA.Location String   -- ^ struct/header field or header-stack pseudo-field
  | LIndex (U.GetInteger mode) CA.Location String
    -- ^ header-stack index (value frozen at resolve time), carrying the index
    -- expression's source location and the stack's access-path name for
    -- out-of-bounds diagnostics.
  | LSlice Integer Integer      -- ^ bit-slice [hi:lo] (the terminal step)

data EvalOps x mode = EvalOps
  { eoExpr :: C.Expr x -> EvalI mode (Value mode)
  , eoDemand :: Value mode -> EvalI mode (Value mode)
  , eoNotYetEval :: forall a. String -> CA.Location -> EvalI mode a
  , eoStmt :: C.Stmt x -> EvalI mode ()
  , eoBlock :: C.Block x -> EvalI mode ()
  , eoAssign :: C.Expr x -> Value mode -> EvalI mode ()
  , eoResolveLValue :: C.Expr x -> EvalI mode (LRef mode)
  , eoReadLRef :: LRef mode -> EvalI mode (Value mode)
  , eoWriteLRef :: LRef mode -> Value mode -> EvalI mode ()
  , eoResolveArg :: C.Expr x -> EvalI mode (Either (Bound mode) (LRef mode))
  , eoCallWithArgs :: Callable mode -> [Either (Bound mode) (LRef mode)]
                   -> EvalI mode (Value mode)
  }
