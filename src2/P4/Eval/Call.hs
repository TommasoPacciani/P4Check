{-# LANGUAGE GHC2024 #-}

module Eval.Call
  ( invokeCallableWith
  , invokeAbstractWith
  , resolveArgWith
  , callWithArgsWith
  ) where

import qualified Core as C
import qualified Surface.Ast as CA
import Grisette (mrgReturn)

import Eval.Types (EvalOps(..), LRef(..))
import Runtime.Context (currentStaticEnv)
import Runtime.Env
  ( Callable, CallExit(..), EvalCStep, EvalI, interpError
  , scObjectInits, odMethods, scCallables )
import Runtime.Monad (ControlAbort(..), throwControl)
import Runtime.Object (ObjectId)
import Runtime.Value (Value, Bound(..), Handle(..))

-- | Resolve a callable by name in the current static environment and apply the
-- copy-in/copy-out calling convention: resolve each argument's storage once,
-- run the callee, then write each @out@/@inout@ result back to the same resolved
-- reference. The convention is uniform across actions, functions and control
-- applies (§6.8); the per-argument copy-out values are reported by the callee
-- closure.
--
-- §6.8 requires an @out@/@inout@ argument's storage location to be computed once
-- at the call. 'resolveLValue' captures the root variable's 'Loc' and freezes any
-- side-effecting index selector (e.g. @a[f()]@) to a value up front, so the
-- copy-in read and the copy-out write share one evaluation of the selector.
invokeCallableWith :: forall x mode. EvalCStep mode
                   => EvalOps x mode -> CA.Location -> CA.Name -> [C.Expr x]
                   -> EvalI mode (Value mode)
invokeCallableWith ops loc name argEs = do
  sc <- currentStaticEnv @mode
  case lookup name (scCallables sc) of
    Nothing     -> interpError ("Eval: unresolved callable '" ++ name ++ "' @ " ++ show loc)
    Just callee -> do args <- mapM (eoResolveArg ops) argEs
                      eoCallWithArgs ops callee args

-- | Invoke an instance's abstract-method implementation (from its object
-- initializer) by 'ObjectId' and method name, under the ordinary §6.8
-- copy-in/copy-out convention: the caller supplies already-resolved arguments
-- (l-value-once), and 'callWithArgs' applies the @out@/@inout@ writebacks.
-- Returns the method's result value. Bodies are bound by 'bindAbstractMethods'.
invokeAbstractWith :: forall mode. EvalCStep mode
                   => (Callable mode -> [Either (Bound mode) (LRef mode)] -> EvalI mode (Value mode))
                   -> ObjectId -> CA.Name
                   -> [Either (Bound mode) (LRef mode)]
                   -> EvalI mode (Value mode)
invokeAbstractWith runCall oid method args = do
  sc <- currentStaticEnv @mode
  case lookup oid (scObjectInits sc) >>= lookup method . odMethods of
    Nothing     -> interpError ("Eval: no abstract method '" ++ method
                                  ++ "' on object " ++ show oid)
    Just callee -> runCall callee args

-- | Resolve a call argument (§6.8): an l-value argument is resolved to its
-- storage reference exactly once (so a side-effecting selector runs once, shared
-- by copy-in and copy-out); any other (in) argument is a plain value computed
-- once. An argument is an assignable l-value iff it bottoms out at a mutable
-- variable (or the don't-care @_@).
resolveArgWith :: forall x mode. EvalCStep mode
               => EvalOps x mode -> C.Expr x -> EvalI mode (Either (Bound mode) (LRef mode))
resolveArgWith ops ae@(C.Expr _ node)
  | C.EPacket role <- node = pure (Left (BHandle (HPacket role)))  -- a packet handle, never a value
  | lvalueRooted ae        = Right <$> eoResolveLValue ops ae
  | otherwise              = Left . BVal <$> eoExpr ops ae
  where
    lvalueRooted (C.Expr _ n) = case n of
      C.EName (C.BVar _) -> True
      C.EDontCare        -> True
      C.EField b _       -> lvalueRooted b
      C.EStackField _ b  -> lvalueRooted b
      C.EIndex b _       -> lvalueRooted b
      C.ESlice b _ _     -> lvalueRooted b
      C.ECoerce e        -> lvalueRooted e
      _                  -> False

-- | Copy-in/copy-out application of an already-resolved argument list (§6.8):
-- copy each argument in, run the callee, then copy back the writebacks the callee
-- reports (one 'Maybe' per parameter; 'Just' for @out@/@inout@). Shared by
-- 'invokeCallable' (ordinary calls) and a table action reference; they differ
-- only in how their arguments are resolved.
callWithArgsWith :: forall mode. EvalCStep mode
                 => (LRef mode -> EvalI mode (Value mode))
                 -> (LRef mode -> Value mode -> EvalI mode ())
                 -> Callable mode
                 -> [Either (Bound mode) (LRef mode)] -> EvalI mode (Value mode)
callWithArgsWith readRef writeRef callee args = do
  argVals     <- mapM copyIn args
  (exit, wbs) <- callee argVals
  sequence_ [ copyOut a v | (a, Just v) <- zip args wbs ]
  case exit of
    Returned v -> mrgReturn v
    Exited     -> throwControl AbortExit
    Rejected e -> throwControl (AbortReject e)
  where
    copyIn :: Either (Bound mode) (LRef mode) -> EvalI mode (Bound mode)
    copyIn  = either mrgReturn (fmap BVal . readRef)
    copyOut :: Either (Bound mode) (LRef mode) -> Value mode -> EvalI mode ()
    copyOut (Right r) v = writeRef r v
    copyOut (Left _)  _ = interpError "Eval: copy-out to a non-l-value argument"
