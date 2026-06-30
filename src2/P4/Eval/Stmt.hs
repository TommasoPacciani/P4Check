{-# LANGUAGE GHC2024 #-}

module Eval.Stmt
  ( evalBlockWith
  , evalStmtWith
  , bindValueDeclWith
  , evalRuntimeLocalsWith
  ) where

import Grisette (mrgReturn, toCon, toSym)
import qualified Grisette.Unified as U

import qualified Core as C
import qualified Core as D
import qualified Core as S
import qualified Surface.Ast as CA
import Eval.Call (invokeCallableWith)
import Eval.Expr (demand)
import Eval.LValue (liftCell, readLRef, resolveLValueWith, writeLRefWith)
import Eval.Types (EvalOps(..))
import Runtime.BinOp (evalBinOp)
import Runtime.Cast (coerceToType)
import Runtime.Cell (valueToCell)
import Runtime.Env
  ( EvalCStep, EvalI, addVar, interpError, storeSnapshot, withScope )
import Runtime.Fresh (defaultValueFromType)
import Runtime.Monad (ControlAbort(..), StepLabel(..), catchControl, mrgModify', throwControl, traceNodeLabeled)
import Foundation.Type (ExprTy(..), ValType)
import Runtime.Value (Value(..))
import Runtime.Value.Conversion (requireConcreteInteger)

-- | Evaluate a block of statements in source order. Scope management for a
-- nested block is done by the 'S.SBlock' case via 'withScope'.
evalBlockWith :: forall x mode. EvalCStep mode
              => EvalOps x mode -> S.Block x -> EvalI mode ()
evalBlockWith ops = mapM_ (evalStmtWith ops)

evalStmtWith :: forall x mode. EvalCStep mode
             => EvalOps x mode -> S.Stmt x -> EvalI mode ()
evalStmtWith ops (S.Stmt loc node) =
  traceNodeLabeled (statementLabel node) (Just loc) $ case node of
  S.SVarDecl n t initE ->
    bindValueDeclWith ops n t initE

  -- Assignment (§13.1): first evaluate the left sub-expression to an l-value
  -- (resolving index/slice side effects exactly once), then evaluate the right
  -- sub-expression, then write. RHS is already coerced to the l-value type by the
  -- elaborator.
  S.SAssign lhs rhs -> do
    ref <- resolveLValueWith ops lhs
    rv  <- evalExpr rhs
    writeLRefWith (eoDemand ops) ref rv

  -- Compound assignment resolves the destination once, then reads and writes
  -- that same reference. This preserves side effects in indexed l-values.
  S.SAssignOp op lhs rhs -> do
    ref <- resolveLValueWith ops lhs
    lv  <- readLRef ref >>= demand
    rv  <- evalExpr rhs >>= demand
    res <- evalBinOp op lv rv
    case C.exprType lhs of
      TVal t -> coerceToType t res >>= writeLRefWith (eoDemand ops) ref
      _      -> interpError "Eval: compound assignment target is not a value type"

  -- Effectful expression (emit/extract/write/table-apply/extern/...).
  S.SExpr e -> do _ <- evalExpr e; mrgReturn ()

  S.SIf c t mElse -> do
    cv <- evalExpr c >>= demand
    case cv of
      VBool _ b -> U.mrgIf @mode b (evalStmt t) (maybe (mrgReturn ()) evalStmt mElse)
      _         -> interpError "Eval: if condition is not boolean"

  S.SBlock blk -> withScope @mode (evalBlock blk)

  -- Structured control flow uses the runtime's ControlAbort layer (preserves
  -- state), exactly as the AST interpreter does.
  S.SReturn mE -> do mv <- traverse evalExpr mE; throwControl (AbortReturn mv)
  S.SExit      -> throwControl AbortExit
  S.SBreak     -> throwControl AbortBreak
  S.SContinue  -> throwControl AbortContinue

  -- Instrumentation snapshot capture.
  S.SStore n e -> do v <- evalExpr e; mrgModify' @mode (storeSnapshot n v)

  -- Control/parser instance apply (copy-in/out of the apply parameters); a
  -- parser instance runs its state machine via its parser callee.
  S.SControlApply nm args -> do _ <- invokeCallableWith ops loc (S.refName nm) args; mrgReturn ()
  -- switch (§12.7 / §13.6 / §14.2.2): evaluate the selector once, then take the
  -- first matching label's effective block. A label whose case has no block
  -- falls through to the next case's block; @default@ matches unconditionally
  -- (and the elaborator places it last). Matching is by '==', so a symbolic
  -- selector (e.g. a table's @action_run@) produces an 'mrgIf' cascade.
  S.SSwitch selE cases -> do
    selV <- evalExpr selE
    let labelCond S.SLDefault  = mrgReturn (toSym True)
        labelCond (S.SLExpr e) = do
          ev  <- evalExpr e
          eqv <- evalBinOp CA.Eq selV ev
          case eqv of
            VBool _ b -> mrgReturn b
            _         -> interpError "Eval: switch label comparison did not yield a boolean"
        -- Fallthrough: the block to run when a case matches is the first
        -- block at or after it (a case with no block shares the next one).
        effectiveBlock cs = case [ blk | S.SwitchCase _ (Just blk) <- cs ] of
                              (blk : _) -> Just blk
                              []        -> Nothing
        go [] = mrgReturn ()
        go (c@(S.SwitchCase lbl _) : rest) = do
          cond <- labelCond lbl
          U.mrgIf @mode cond
            (maybe (mrgReturn ()) (withScope @mode . evalBlock) (effectiveBlock (c : rest)))
            (go rest)
    go cases
  -- C-style for (§12.5): run the init clauses, then iterate while the condition
  -- holds — executing the body (a @break@ exits the loop, a @continue@ skips to
  -- the update), then the update clauses, before re-checking. The whole
  -- statement, init declarations included, is a single scope (spec: "the scope
  -- of any declaration in a for statement is limited to the for statement and
  -- its body"). The trip count must be compile-time determinable: the condition
  -- is reduced to a concrete bool each iteration, so a data-dependent (symbolic)
  -- bound fails loud rather than being unrolled against a count that would
  -- differ per symbolic branch (the iteration count cannot be 'mrgIf'-merged).
  S.SFor inits cond updates body -> withScope @mode $ do
    evalBlock inits
    let runUpdates = evalBlock updates
        condMsg = "Eval: for-loop condition is not compile-time known "
                  ++ "(data-dependent / possibly-unbounded loops are unsupported)"
        concreteCond = do
          cv <- evalExpr cond >>= demand
          case cv of
            VBool _ b -> U.withMode @mode
              (mrgReturn b)
              (maybe (interpError condMsg) mrgReturn (toCon b))
            _ -> interpError "Eval: for condition is not boolean"
        step = do
          go <- concreteCond
          if not go
            then mrgReturn ()
            else do
              broke <- (evalStmt body >> mrgReturn False) `catchControl` \case
                         AbortBreak    -> mrgReturn True
                         AbortContinue -> mrgReturn False
                         other         -> throwControl other
              if broke then mrgReturn () else runUpdates >> step
    step
  -- for-in (§12.5): evaluate the collection once (all its side effects happen
  -- before the first iteration), then run the body once per element with the
  -- iterator bound to that element (coerced to its declared type). break/continue
  -- behave as in the C-style loop. A range materializes to its inclusive
  -- endpoints, which must be compile-time known (concrete) — a symbolic range is
  -- a data-dependent trip count and fails loud, as with 'SFor'.
  S.SForIn n t collExpr body -> do
    coll  <- evalExpr collExpr >>= demand
    elems <- case coll of
      VList vs              -> mrgReturn vs
      VHeaderStack _ _ _ es -> mrgReturn es
      VRange lo hi          -> do
        loI <- requireConcreteInteger "for-in range lower bound" lo
        hiI <- requireConcreteInteger "for-in range upper bound" hi
        mrgReturn [VInteger (toSym True) (toSym k) | k <- [loI .. hiI]]
      _ -> interpError ("Eval: for-in collection must be a range, list, or "
                        ++ "header stack")
    let loop [] = mrgReturn ()
        loop (v : vs) = do
          broke <- runIter v `catchControl` \case
                     AbortBreak    -> mrgReturn True
                     AbortContinue -> mrgReturn False
                     other         -> throwControl other
          if broke then mrgReturn () else loop vs
        runIter v = withScope @mode $ do
          coerced <- coerceToType @mode t v
          cell    <- liftCell (valueToCell coerced)
          mrgModify' @mode (addVar n cell)
          evalStmt body
          mrgReturn False
    loop elems
  S.SLog _ _           -> eoNotYetEval ops "log_msg" loc
  where
    evalExpr = eoExpr ops
    evalStmt = eoStmt ops
    evalBlock = eoBlock ops
    -- A bare table-apply statement bears the table label directly (no redundant
    -- StepStatement wrap); every other statement is StepStatement. A control
    -- apply (SControlApply) stays StepStatement: its StepControl body nests
    -- beneath via the bound callable.
    statementLabel = \case
      S.SExpr (S.Expr _ (S.ETableApply _ t)) -> Just (StepTable (S.refName t))
      _                                      -> Just StepStatement

bindValueDeclWith :: forall x mode. EvalCStep mode
                  => EvalOps x mode -> CA.Name -> ValType -> Maybe (C.Expr x)
                  -> EvalI mode ()
bindValueDeclWith ops n ty = \case
  Just initE -> do
    v    <- eoExpr ops initE
    cell <- liftCell (valueToCell v)
    mrgModify' @mode (addVar n cell)
  Nothing -> do
    v    <- defaultValueFromType @mode n ty
    cell <- liftCell (valueToCell v)
    mrgModify' @mode (addVar n cell)

evalRuntimeLocalsWith :: forall x mode. EvalCStep mode
                      => EvalOps x mode -> [D.Decl x] -> EvalI mode ()
evalRuntimeLocalsWith ops = mapM_ $ \case
  D.DVar _ n ty initE ->
    bindValueDeclWith ops n ty initE
  D.DConst _ n ty initE ->
    bindValueDeclWith ops n ty (Just initE)
  _ ->
    interpError "Eval: non-value declaration survived monomorphization in a control/parser local scope"
