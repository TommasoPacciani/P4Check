{-# LANGUAGE GHC2024 #-}

-- | The debugger's expression bridge (Slice 3, S3.1): evaluate a surface P4
-- expression at a trace node by REUSING the real elaborator ('synth') and
-- evaluator ('evalExprWith') — no second expression front-end.
--
-- The one new pure pass synthesizes 'synth''s typing 'Ctx' var-scope from the
-- node's own self-describing runtime values ('Runtime.Value.Conversion.valueToType'),
-- so a node's 'RuntimeState' plus the program-global 'GlobalEnv' are sufficient
-- to type and evaluate an expression there. Field access in 'synth' is
-- structural, so a bare struct's missing nominal name is harmless; the one true
-- gap is enum identity (a runtime enum value is its underlying bits), which a
-- @field == Enum.Member@ predicate surfaces as a LOUD 'synth' type error rather
-- than a wrong value.
module Driver.DebugExpr
  ( NodeExprEval
  , ctxAtNode
  , nodeExprAction
  ) where

import Data.List (nub)
import Data.Void (vacuous)
import qualified Grisette.Unified as U

import qualified Surface.Ast as P4
import qualified Core as C
import Elaborate (synth)
import Elaborate.Base (ArchElab, Ctx, BindingTime(..), bindVarInCurrentScope, runElab)
import Elaborate.Decl (GlobalEnv, ctxOfEnv)
import Elaborate.Stmt (pushScope)
import Eval (EvalArchExt)
import Eval.Expr (evalExprWith)
import Eval.Types (EvalOps)
import Runtime.Cell (cellToValue)
import Runtime.Env
  ( EvalI, EvalCStep, RuntimeState(..), Env(..), Lookup(..), varValues )
import Runtime.Target (TargetModel)
import Foundation.Type (ResolvedTy(..), ValType)
import Runtime.Value (Value)
import Runtime.Value.Conversion (valueToType)

-- | Evaluate a surface expression at a (concrete) trace node's runtime state to
-- a concrete value, or fail loud (ill-typed expression / interpreter error).
type NodeExprEval = RuntimeState 'U.C -> P4.Location -> P4.Expression -> Either String (Value 'U.C)

-- | The in-scope variables at a node, typed by 'valueToType' over their runtime
-- values. Names are taken (with innermost-wins shadowing) from the runtime
-- lexical scope; each resolves through the same store the evaluator reads.
varTypes :: forall mode. EvalCStep mode => RuntimeState mode -> Either String [(P4.Name, ValType)]
varTypes st = traverse resolve names
  where
    names = nub (concatMap (map fst) (envVarScopes (rtEnv st)))
    resolve n = do
      cell <- maybe (Left ("ctxAtNode: variable not in store scope: " ++ n)) Right
                (lookupMaybe (varValues st) n)
      v <- cellToValue cell
      pure (n, valueToType @mode v)

-- | Build 'synth''s typing context at a node: the program-global scope
-- ('ctxOfEnv': top-level consts, enum members, error constants) extended with a
-- pushed innermost scope of the node's in-scope locals, each typed from its
-- runtime value.
ctxAtNode :: forall mode. EvalCStep mode => GlobalEnv -> TargetModel -> RuntimeState mode -> Either String Ctx
ctxAtNode ge tm st = do
  vts <- varTypes st
  pure (foldr bind1 (pushScope (ctxOfEnv ge tm)) vts)
  where
    bind1 (n, t) = bindVarInCurrentScope n (C.BVar n) (RVal (vacuous t)) Dynamic

-- | Elaborate a surface expression against the node's context and return the
-- evaluator action that yields its value. The action is run by the caller in
-- 'EvalI mode' seeded with the same node 'RuntimeState' (so name reads hit the
-- node's store). Pure up to the 'synth'/typing result; the run/collapse is the
-- caller's (e.g. the 'C 'replayTracedPrepared' bridge).
nodeExprAction
  :: forall x mode. (ArchElab x, EvalArchExt x, EvalCStep mode)
  => GlobalEnv -> TargetModel -> EvalOps x mode
  -> RuntimeState mode -> P4.Location -> P4.Expression
  -> Either String (EvalI mode (Value mode))
nodeExprAction ge tm ops st loc e = do
  ctx  <- ctxAtNode ge tm st
  core <- case runElab ctx (synth @x (P4.Located loc e)) of
            (Left err, _) -> Left ("breakpoint expression ill-typed: " ++ show err)
            (Right c, _)  -> Right c
  pure (evalExprWith ops core)
