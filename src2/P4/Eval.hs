{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/Eval.hs.
--
-- The typed **Core evaluator** — the typed successor of the untyped AST
-- interpreter's @P4semantics.Expression.expression@ / @Statement.statement@.
-- It interprets the typed Core IR ('Core.Expr' / 'Core.Stmt') in the *same*
-- real grisette-backed runtime: the same @EvalI mode@ monad, the same
-- mode-polymorphic 'Value', the same 'P4semantics.Env' state. Because the
-- elaborator already resolved names, inferred types (now in 'Core.Ann'),
-- desugared method/extern forms into dedicated constructors and made implicit
-- conversions explicit ('Core.ECoerce'), this traversal is *simpler* than the
-- AST interpreter: no name resolution, no width inference, no string dispatch.
--
-- It reuses the AST-independent value-level operations directly
-- (@BinOp.evalBinOp@, @Cast.castValue@/@coerceToType@, @FieldAccess@), so the
-- arithmetic/cast/field semantics are exactly the existing ones.
--
-- == Architecture extension dispatch
--
-- 'EvalArchExt' is the typed successor of 'ArchModel''s @amExternCall@ /
-- @amExternMethodCall@ *string* dispatch: instead of matching extern name
-- strings and re-evaluating raw @[P4.Argument]@, it dispatches on a typed,
-- resolved 'Core.EArch' node whose children are already-elaborated 'Core.Expr'.
-- Each architecture provides one instance (eval-side mirror of 'ArchElab').
-- eBPF\/XDP\/uBPF have no externs, so 'Void' has a trivial instance.
--
-- == Status (greppable: \"not yet evaluated\")
--
-- The pure / structural / control-flow core is implemented: literals, resolved
-- names, enum\/error constants, binary\/unary(\@!\@,\@+\@) ops, casts, coercions,
-- ternary, tuples, field reads, ranges, snapshots, and statement control flow
-- (if\/block\/return\/exit\/break\/continue, var-decl-with-init, assignment to a
-- variable, snapshot store). The deep env-\/effect-dependent nodes (packet
-- methods, header\/stack methods, header-stack index, table apply, register\/
-- counter\/meter 'Core.EState', user calls, l-value field\/index assignment,
-- loops, switch, log) fail loudly via 'notYetEval' — the eval-side analogue of
-- the elaborator's @NotYetImplemented@ no-fabrication policy. They mirror
-- @Expression.hs@ / @Statement.hs@ / @Control.hs@ and land next.
module Eval
  ( EvalArchExt(..)
  , evalExpr
  , evalStmt
  , evalBlock
  , assignLValue
  , bindProgram
  , mkEvalOps
  , invokeCallable
  , invokeCallableWith
  , invokeAbstract
  , bindAbstractMethods
  , allocScratchCell
  , readLRef
  , resolveLValue
  , writeLRef
  , runParserStateMachine
  , readVarCell
  , notYetEval
  , controlPlaneSymNamespace
  , prefixMask
  , clampInt
  ) where

import qualified Data.Text as T
import Grisette (Identifier, SExpr(Atom, List, NumberAtom), bv, mrgReturn, toSym, withMetadata)
import qualified Grisette.Unified as U

import qualified Core as C
import qualified Core as D
import qualified Core as S
import qualified Surface.Ast as CA
import Eval.Bind (BindOps(..), BoundScope(..), installScope)
import qualified Eval.Bind as Bind
import qualified Eval.Call as Call
import qualified Eval.Expr as Expr
import Eval.Expr (ctVT, demand, readVarCell)
import qualified Eval.LValue as LValue
import Eval.LValue (liftCell)
import qualified Eval.Parser as Parser
import qualified Eval.Stmt as Stmt
import qualified Eval.Table as Table
import Eval.Types (EvalArchExt(..), EvalOps(..), LRef(..))

import Runtime.Object (ObjectId)
import Runtime.BinOp (evalBinOp)
import Runtime.Cast (coerceToType)
import Runtime.Cell (valueToCell)
import Runtime.Env
  ( CallExit(..), Callable, EvalCStep, EvalI, addVar, interpError
  , popScope, pushScope, rtStepIndex
  , Loc, allocValue, rtStore
  , ObjectDenotation(..) )
import Foundation.Stateful (StatefulSchemaId)
import Runtime.Fresh (defaultValueFromType)
import Runtime.Monad (ControlAbort(..), catchControl, get, localEvalContext, mrgModify', throwControl)
import Runtime.Packet (shiftBitsUp)
import Foundation.Type (ExprTy(..))
import Runtime.Value (Value(..), Bound(..))

--------------------------------------------------------------------------------
-- Deferred-but-planned nodes (no fabrication)
--------------------------------------------------------------------------------

-- | A Core node whose real semantics are not yet ported from the AST
-- interpreter. Fails loudly (never returns a fabricated value), exactly like the
-- elaborator's @NotYetImplemented@.
notYetEval :: forall mode a. EvalCStep mode
           => String -> CA.Location -> EvalI mode a
notYetEval what loc =
  interpError ("Eval: not yet evaluated: " ++ what ++ " @ " ++ show loc)

--------------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------------

evalExpr :: forall x mode. (EvalArchExt x, EvalCStep mode)
         => C.Expr x -> EvalI mode (Value mode)
evalExpr = Expr.evalExprWith mkEvalOps

--------------------------------------------------------------------------------
-- Statements
--------------------------------------------------------------------------------

evalBlock :: forall x mode. (EvalArchExt x, EvalCStep mode)
          => S.Block x -> EvalI mode ()
evalBlock = Stmt.evalBlockWith mkEvalOps

evalStmt :: forall x mode. (EvalArchExt x, EvalCStep mode)
         => S.Stmt x -> EvalI mode ()
evalStmt = Stmt.evalStmtWith mkEvalOps

evalRuntimeLocals :: forall x mode. (EvalArchExt x, EvalCStep mode)
                  => [D.Decl x] -> EvalI mode ()
evalRuntimeLocals = Stmt.evalRuntimeLocalsWith mkEvalOps

assignLValue :: forall x mode. (EvalArchExt x, EvalCStep mode)
             => C.Expr x -> Value mode -> EvalI mode ()
assignLValue = LValue.assignLValueWith mkEvalOps

resolveLValue :: forall x mode. (EvalArchExt x, EvalCStep mode)
              => C.Expr x -> EvalI mode (LRef mode)
resolveLValue = LValue.resolveLValueWith mkEvalOps

readLRef :: forall mode. EvalCStep mode
         => LRef mode -> EvalI mode (Value mode)
readLRef = LValue.readLRef

writeLRef :: forall mode. EvalCStep mode
          => LRef mode -> Value mode -> EvalI mode ()
writeLRef = LValue.writeLRefWith demand

--------------------------------------------------------------------------------
-- Calling convention (P4 §6.8 copy-in/copy-out) and the phase-1 binding pass
--------------------------------------------------------------------------------

invokeCallable :: forall x mode. (EvalArchExt x, EvalCStep mode)
               => CA.Location -> CA.Name -> [C.Expr x] -> EvalI mode (Value mode)
invokeCallable = Call.invokeCallableWith mkEvalOps

invokeCallableWith :: forall x mode. EvalCStep mode
                   => EvalOps x mode -> CA.Location -> CA.Name -> [C.Expr x]
                   -> EvalI mode (Value mode)
invokeCallableWith = Call.invokeCallableWith

invokeAbstract :: forall mode. EvalCStep mode
               => ObjectId -> CA.Name -> [Either (Bound mode) (LRef mode)]
               -> EvalI mode (Value mode)
invokeAbstract = Call.invokeAbstractWith callWithArgs

-- | Bind each instance's abstract-method implementations into callable
-- denotations, reusing the ordinary callable binder ('mkCallee') so they obey
-- the §6.8 copy-in/copy-out convention. The bodies see @defScope@ (the global
-- denotations) when run. Keyed by 'ObjectId' then method name; consumed by
-- 'invokeAbstract'.
bindAbstractMethods :: forall x mode. (EvalArchExt x, EvalCStep mode)
                    => BoundScope mode -> [(ObjectId, ([D.Decl x], Maybe StatefulSchemaId))]
                    -> [(ObjectId, ObjectDenotation mode)]
bindAbstractMethods defScope = map (fmap bindOne)
  where
    bindOne (ds, mReg) = ObjectDenotation
      { odMethods = [ (D.fnName f, mkCallee defScope (D.fnReturn f) (D.fnParams f) [] (D.fnBody f))
                    | D.DFunction f <- ds ]
      , odBoundRegister = mReg }

callWithArgs :: forall mode. EvalCStep mode
             => Callable mode -> [Either (Bound mode) (LRef mode)] -> EvalI mode (Value mode)
callWithArgs = Call.callWithArgsWith readLRef writeLRef

mkEvalOps :: forall x mode. (EvalArchExt x, EvalCStep mode) => EvalOps x mode
mkEvalOps = ops
  where
    ops :: EvalOps x mode
    ops =
      EvalOps
        { eoExpr = evalExpr @x @mode
        , eoDemand = demand @mode
        , eoNotYetEval = notYetEval @mode
        , eoStmt = evalStmt @x @mode
        , eoBlock = evalBlock @x @mode
        , eoAssign = assignLValue @x @mode
        , eoResolveLValue = resolveLValue @x @mode
        , eoReadLRef = readLRef
        , eoWriteLRef = writeLRef
        , eoResolveArg = Call.resolveArgWith ops
        , eoCallWithArgs = Call.callWithArgsWith readLRef writeLRef
        }

bindProgram :: forall x mode. (EvalArchExt x, EvalCStep mode)
            => D.Program x -> BoundScope mode
bindProgram =
  Bind.bindProgram BindOps
    { boCallee = mkCallee
    , boParserCallee = mkParserCallee
    , boApplyTable = applyTable
    }

-- | Build a callee closure: bind parameters (copy-in / @out@-default) in a fresh
-- value scope, run the body with @defMap@ reinstated as the visible callables
-- (static scoping), catch a function's @return@, and report the @out@/@inout@
-- parameters' final values for the caller to copy out. @exit@/@break@/@continue@
-- propagate after the scope is popped (as 'withScope' does).
mkCallee :: forall x mode. (EvalArchExt x, EvalCStep mode)
         => BoundScope mode -> ExprTy -> [D.CParam] -> [D.Decl x] -> S.Block x
         -> Callable mode
mkCallee defScope returnTy params locals body argVals = do
  pushScope @mode
  bindParams @mode params argVals
  outcome <- (Right <$> localEvalContext (installScope defScope) (do
                 evalRuntimeLocals locals
                 evalBlock body))
               `catchControl` (mrgReturn . Left)
  case outcome of
    Right ()              -> finishReturn Nothing
    Left (AbortReturn mv) -> finishReturn mv
    Left AbortExit        -> finish Exited
    Left (AbortReject e)  -> finish (Rejected e)
    Left ab               -> popScope @mode >> throwControl ab
  where
    finishReturn mv = do
      returned <- case (returnTy, mv) of
        (TVoid, Nothing) -> mrgReturn VVoid
        (TVal ty, Just v) -> coerceToType @mode ty v
        (TVoid, Just _) ->
          interpError "Eval: void callable returned a value"
        (TVal _, Nothing) ->
          interpError "Eval: value-returning function returned no value"
        (TBlock _, _) ->
          interpError "Eval: callable has a non-value, non-void return type"
      finish (Returned returned)
    finish tag = do
      wbs <- readWritebacks @mode params
      popScope @mode
      mrgReturn (tag, wbs)

-- | Bind parameters into the (already pushed) callee scope: @in@/@inout@/
-- directionless take the caller-evaluated (already coerced) argument value;
-- @out@ starts at the parameter type's default value (§6.8).
bindParams :: forall mode. EvalCStep mode
           => [D.CParam] -> [Bound mode] -> EvalI mode ()
bindParams params bounds =
  sequence_ $ zipWith
    (\(D.CParam nm ty dir _) b -> case b of
        BHandle _ -> mrgReturn ()   -- packet/instance handle: no store cell; refs are role/instance literals
        BVal v    -> case dir of
          Just CA.Out -> do d    <- defaultValueFromType @mode nm (ctVT ty)
                            cell <- liftCell (valueToCell d)
                            mrgModify' @mode (addVar nm cell)
          _           -> do cell <- liftCell (valueToCell v)
                            mrgModify' @mode (addVar nm cell))
    params bounds

-- | Allocate a fresh anonymous store cell holding @v@ and return its 'Loc' (an
-- l-value root with no variable name). Used to stage @inout@/@out@ scratch
-- operands for an abstract-method invocation — the TNA RegisterAction RMW
-- (T3-B) reads the register lane into a scratch cell, hands its 'LRef' to
-- 'invokeAbstract', then reads the mutated value back.
allocScratchCell :: forall mode. EvalCStep mode => Value mode -> EvalI mode Loc
allocScratchCell v = do
  cell <- liftCell (valueToCell v)
  cfg  <- get
  let (loc, store') = allocValue cell (rtStore cfg)
  mrgModify' @mode (\c -> c { rtStore = store' })
  mrgReturn loc

-- | After the body runs, read each @out@/@inout@ parameter's final value (to be
-- copied back to the caller l-value); @in@/directionless contribute 'Nothing'.
readWritebacks :: forall mode. EvalCStep mode
               => [D.CParam] -> EvalI mode [Maybe (Value mode)]
readWritebacks =
  mapM $ \(D.CParam nm _ dir _) -> case dir of
    Just CA.Out   -> Just <$> readVarCell nm
    Just CA.InOut -> Just <$> readVarCell nm
    _             -> mrgReturn Nothing

--------------------------------------------------------------------------------
-- Parser state machine (P2)
--------------------------------------------------------------------------------

mkParserCallee :: forall x mode. (EvalArchExt x, EvalCStep mode)
               => BoundScope mode             -- ^ defining scope to reinstate
               -> [(String, D.Decl x)]                  -- ^ decls by name (locals ++ top-level)
               -> [D.CParam]                            -- ^ apply parameters
               -> D.ParserDef x
               -> Callable mode
mkParserCallee =
  Parser.mkParserCalleeWith mkEvalOps bindParams evalRuntimeLocals readWritebacks

runParserStateMachine :: forall x mode. (EvalArchExt x, EvalCStep mode)
                      => (CA.Name -> Maybe (D.ParserDef x))
                      -> D.ParserDef x
                      -> EvalI mode ()
runParserStateMachine = Parser.runParserStateMachineWith mkEvalOps

--------------------------------------------------------------------------------
-- Tables (P3)
--------------------------------------------------------------------------------

-- | The control-plane symbol namespace for a named control-plane object (a table
-- or a @value_set@), keyed by the object name with @nm@ carried as a metadata
-- atom (so distinct tags never alias via string concatenation) and stamped with
-- the current step index. Every control-plane mint is therefore unique per step
-- by construction; the 'Fixed' vs 'Fresh' lifetime is realized by the havoc
-- CADENCE (mint-once-and-carry vs re-mint-per-epoch), not by this naming. Used by
-- the havoc mint and by value_set membership.
controlPlaneSymNamespace :: forall mode. EvalCStep mode => String -> String -> EvalI mode Identifier
controlPlaneSymNamespace obj nm = do
  i <- rtStepIndex <$> get
  let stepAtoms = [Atom (T.pack "step"), NumberAtom (toInteger i)]
  pure (withMetadata (T.pack obj) (List (Atom (T.pack "cp") : stepAtoms ++ [Atom (T.pack nm)])))

applyTable :: forall x mode. (EvalArchExt x, EvalCStep mode)
           => [(String, D.Decl x)] -> D.Table x -> String
           -> EvalI mode (Value mode)
applyTable = Table.applyTableWith mkEvalOps

-- | Clamp a symbolic prefix length @p@ into @[0, wd]@, keeping mask and priority
-- well-formed without an SMT assumption. Lifted from 'applyTable' so the
-- control-plane mint can build lpm patterns straight from the table shape.
clampInt :: forall mode. EvalCStep mode => Value mode -> Int -> EvalI mode (Value mode)
clampInt p wd = do
  ge0 <- evalBinOp CA.LEQ (iv 0) p      >>= asB
  lew <- evalBinOp CA.LEQ p      (iv wd) >>= asB
  hiC <- U.mrgIf @mode lew (mrgReturn p) (mrgReturn (iv wd))
  U.mrgIf @mode ge0 (mrgReturn hiC) (mrgReturn (iv 0))
  where iv :: Int -> Value mode
        iv n = VInteger (toSym True) (toSym (fromIntegral n :: Integer))
        asB :: Value mode -> EvalI mode (U.GetBool mode)
        asB = \case VBool _ b -> mrgReturn b
                    _          -> interpError "clampInt: comparison did not yield a boolean"

-- | The width-@wd@ prefix mask for the (clamped) symbolic length @p@: the top
-- @p@ bits set, built as all-ones shifted up by @wd - p@ with a single symbolic
-- shift. Lifted from 'applyTable' for the control-plane mint.
prefixMask :: forall mode. EvalCStep mode => Int -> Value mode -> EvalI mode (Value mode)
prefixMask wd p = do
  amt <- evalBinOp CA.Minus (VInteger (toSym True) (toSym (fromIntegral wd :: Integer))) p
  case amt of
    VInteger _ amtInt ->
      mrgReturn (VBits (toSym True) (shiftBitsUp amtInt (bv wd ((2 :: Integer) ^ wd - 1))))
    _ -> interpError "prefixMask: lpm prefix length is not an integer"
