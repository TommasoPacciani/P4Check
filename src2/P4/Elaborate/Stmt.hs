{-# LANGUAGE LambdaCase #-}

-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/ElaborateStmt.hs.
--
-- The **statement elaborator**, completing the expression elaborator. It threads
-- the typing environment Γ through a block (each 'SVarDecl' extends it for later
-- statements), checks assignment RHS against the l-value type (so coercion is
-- baked in — and validated — not done at eval time), and desugars the shared
-- out-param extern forms into plain assignments over the value-returning State
-- nodes:
--
--   register.read(dest, idx)         ==>  dest := SRegisterRead schema idx
--   meter.execute_meter(idx, result) ==>  result := SMeterExecute schema (Just idx) Nothing
--   direct_meter.read(result)        ==>  result := SDirectMeterRead schema
--
-- (Arch out-param externs like v1model @hash(out,…)@ keep their dest inside the
-- arch node and stay effectful, so they need no statement-level special case.)
--
-- The surface AST is pervasively located, so this pass reads each statement's
-- 'Ast.locPos' off its 'Ast.Located' wrapper instead of receiving a @loc@
-- argument. The old @constLoc = error@ placeholder (const/var decls used to lack
-- a location) is gone: their position now comes from the enclosing
-- 'Ast.Located Declaration'.
module Elaborate.Stmt
  ( elabStmt
  , elabBlock
  , elabBlockCtx
  , bindVar
  , pushScope
  ) where

import Control.Monad (zipWithM)
import qualified Data.Map.Strict as Map
import Data.Void (absurd)
import qualified Surface.Ast as P4
import Foundation.Type (VType(..), ValType, OpenVType, ResolvedTy(..), ExprTy(..))
import Foundation.Stateful (StatefulKind(..))
import qualified Core as C
import qualified Core as St
import qualified Core as S
import Elaborate
  ( Ctx(..), GlobalEnv(..), Param(..), TypeError(..), BindingTime(..), Elab, ArchElab
  , synth, check, checkParam, resolveArgs, requireNumeric, coercible
  , resolveApply, resolveStateful
  , widenExprTy, requireVal, ensureGround, groundExprTy, bindVarInCurrentScope )
import Elaborate.Decl (resolveType, ctxScope)
import Control.Monad.Reader (local)
import Control.Monad.Except (throwError)

-- | Run an 'ask'-based elaborator action (synth/check) under an explicitly
-- threaded 'Ctx' (Stmt extends Γ flow-sensitively, so it passes the current
-- context rather than relying on the reader env).
inCtx :: Ctx -> Elab a -> Elab a
inCtx c = local (const c)

-- | Push a fresh innermost variable scope (block / for-loop locals).
pushScope :: Ctx -> Ctx
pushScope ctx = ctx { ctxVarScopes = Map.empty : ctxVarScopes ctx }

--------------------------------------------------------------------------------
-- Γ extension
--------------------------------------------------------------------------------

-- | Extend Γ with a freshly-declared local (shadowing).
bindVar :: Ctx -> P4.Name -> C.Binding -> ResolvedTy -> BindingTime -> Ctx
bindVar ctx n b t bt = bindVarInCurrentScope n b t bt ctx

-- | Record an instrumentation snapshot's captured type (from 'SStore'), so a
-- later 'P4.ESnap' that reads it can be given that type. Flow-sensitive: like
-- 'bindVar', it only extends Γ for statements that follow the capture.
bindSnap :: Ctx -> P4.Name -> ResolvedTy -> Ctx
bindSnap ctx n t = ctx { ctxSnaps = Map.insert n t (ctxSnaps ctx) }

-- | An l-value (assignable destination): a runtime variable/parameter, or a
-- field / stack pseudo-field / index / slice selection rooted at one. Constants,
-- literals, calls, and operators are not assignable.
isLValue :: C.Expr x -> Bool
isLValue e = case C.eNode e of
  C.EName (C.BVar _)   -> True
  C.EName (C.BConst _) -> False
  C.EField b _         -> isLValue b
  C.EStackField _ b    -> isLValue b
  C.EIndex b _         -> isLValue b
  C.ESlice b _ _       -> isLValue b
  _                    -> False

requireLValue :: P4.Location -> C.Expr x -> Elab ()
requireLValue loc e
  | isLValue e = pure ()
  | otherwise  = throwError (NotAnLValue loc)

--------------------------------------------------------------------------------
-- Blocks (thread Γ left-to-right)
--------------------------------------------------------------------------------

-- | Elaborate a block of (located) declarations into Core statements, threading
-- Γ. Only body-relevant declarations are handled here; instantiations / nested
-- actions+tables belong to the declaration elaborator and are skipped (with
-- their names assumed already in Γ).
elabBlock :: ArchElab x => Ctx -> [P4.Located P4.Declaration] -> Elab (S.Block x)
elabBlock ctx ds = snd <$> elabBlockCtx (pushScope ctx) ds

-- | Like 'elabBlock', but also returns the environment Γ extended by the block's
-- local declarations. Parser states need this: a state's transition/@select@
-- expressions are elaborated under the bindings introduced by the state's body.
elabBlockCtx :: ArchElab x => Ctx -> [P4.Located P4.Declaration] -> Elab (Ctx, S.Block x)
elabBlockCtx ctx []                    = pure (ctx, [])
elabBlockCtx ctx (P4.Located dloc d : ds) = case d of
  P4.VariableDeclaration _ tr n mInit -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt <- ensureGround dloc =<< requireVal dloc rt
    mi <- traverse (inCtx ctx . check (TVal vt)) mInit
    let ctx' = bindVar ctx n (C.BVar n) rt Dynamic
    (ctx'', rest) <- elabBlockCtx ctx' ds
    pure (ctx'', S.Stmt dloc (S.SVarDecl n vt mi) : rest)
  P4.ConstantDeclaration _ tr n initE -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt <- ensureGround dloc =<< requireVal dloc rt
    e  <- inCtx ctx (check (TVal vt) initE)   -- declared type drives the initializer
    let ctx' = bindVar ctx n (C.BConst n) rt LocalCtk
    (ctx'', rest) <- elabBlockCtx ctx' ds
    pure (ctx'', S.Stmt dloc (S.SVarDecl n vt (Just e)) : rest)
  P4.LiftStatement ls -> do
    s'           <- elabStmt ctx ls
    -- A snapshot capture extends Γ (flow-sensitively) so later ESnaps type-check.
    let ctx' = case S.sNode s' of
                 S.SStore n e' -> bindSnap ctx n (widenExprTy (C.exprType e'))
                 _             -> ctx
    (ctx'', rest) <- elabBlockCtx ctx' ds
    pure (ctx'', s' : rest)
  _ -> elabBlockCtx ctx ds                  -- non-body decl: handled elsewhere

--------------------------------------------------------------------------------
-- Statements
--------------------------------------------------------------------------------

elabStmt :: ArchElab x => Ctx -> P4.Located P4.Statement -> Elab (S.Stmt x)
elabStmt ctx (P4.Located loc st) = S.Stmt loc <$> case st of
  P4.Assign lhs rhs -> do
    lhs' <- inCtx ctx (synth lhs)
    _    <- requireLValue loc lhs'
    rhs' <- inCtx ctx (check (C.exprType lhs') rhs)
    pure (S.SAssign lhs' rhs')

  P4.If cond t mElse -> do
    cond' <- inCtx ctx (check (TVal TBool) cond)
    t'    <- elabStmt ctx t
    mE'   <- traverse (elabStmt ctx) mElse
    pure (S.SIf cond' t' mE')

  P4.Block (P4.BlockStatement _ decls) -> S.SBlock <$> elabBlock ctx decls

  P4.Return mE -> S.SReturn <$> traverse (inCtx ctx . synth) mE
  P4.Exit      -> pure S.SExit
  P4.Break     -> pure S.SBreak
  P4.Continue  -> pure S.SContinue

  P4.Switch e cases -> do
    e'     <- inCtx ctx (synth e)
    st'    <- valTyE loc e'
    cases' <- mapM (elabCase ctx st') cases
    pure (S.SSwitch e' cases')

  P4.Store n e -> S.SStore n <$> inCtx ctx (synth e)
  P4.Log m mE  -> S.SLog m   <$> traverse (inCtx ctx . synth) mE

  P4.LiftExpression (P4.Located bloc (P4.AssignWithOperation op lhs rhs)) -> do
    lhs' <- inCtx ctx (synth lhs)
    _    <- requireLValue loc lhs'
    typedOp <- inCtx ctx (check (C.exprType lhs') (P4.Located bloc (P4.BinaryOperation op lhs rhs)))
    rhs' <- case C.eNode typedOp of
      C.EBin _ _ rhsCore -> pure rhsCore
      C.ECoerce inner
        | C.EBin _ _ rhsCore <- C.eNode inner -> pure rhsCore
      _ -> throwError (Unsupported "compound assignment did not elaborate to a binary operation")
    pure (S.SAssignOp op lhs' rhs')

  P4.LiftExpression call -> liftExpr ctx loc call

  P4.For fr -> elabFor ctx fr

-- | The value type of a switch scrutinee (must be a value).
valTyE :: P4.Location -> C.Expr x -> Elab ValType
valTyE loc e = case C.exprType e of
  TVal vt -> pure vt
  _       -> throwError (Unsupported "switch on a non-value expression")

-- | Elaborate one switch case against the scrutinee's type.
elabCase :: ArchElab x => Ctx -> ValType -> P4.SwitchCase -> Elab (S.SwitchCase x)
elabCase ctx scrutT (P4.SwitchCase lbl mBlk) = do
  lbl' <- case (P4.locVal lbl, scrutT) of
    (P4.Default, _) -> pure S.SLDefault
    (P4.NameUsage (P4.NameRef False mem), TEnum tn members mu) ->
      case lookup mem members of
        Just val -> pure (S.SLExpr (C.Expr (C.Ann (TVal (TEnum tn members mu)) (P4.locPos lbl))
                                            (C.EEnum tn mem val)))
        Nothing  -> throwError (BadSwitchLabel mem (P4.locPos lbl))
    _ -> S.SLExpr <$> inCtx ctx (check (TVal scrutT) lbl)
  mBlk' <- traverse (\(P4.BlockStatement _ ds) -> elabBlock ctx ds) mBlk
  pure (S.SwitchCase lbl' mBlk')

--------------------------------------------------------------------------------
-- For statements
--------------------------------------------------------------------------------

elabFor :: ArchElab x => Ctx -> P4.ForStatement -> Elab (S.StmtF x)
elabFor ctx0 = \case
  P4.ForStatement _ inits cond updates body -> do
    let ctx = pushScope ctx0
    (ctx'', inits') <- elabForInits ctx inits
    cond'    <- inCtx ctx'' (check (TVal TBool) cond)
    updates' <- mapM (elabForUpdate ctx'') updates
    body'    <- elabStmt ctx'' body
    pure (S.SFor inits' cond' updates' body')
  P4.ForInStatement _ _ tr n collection body -> do
    let ctx = pushScope ctx0
    rt    <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt    <- ensureGround (P4.locPos tr) =<< requireVal (P4.locPos tr) rt
    coll' <- elabForCollectionAs ctx (P4.locPos tr) vt collection
    let ctx'' = bindVar ctx n (C.BVar n) rt Dynamic
    body' <- elabStmt ctx'' body
    pure (S.SForIn n vt coll' body')

-- | Thread Γ through the for-init clause, returning the extended context and the
-- elaborated init statements.
elabForInits :: ArchElab x => Ctx -> [P4.ForInitStatement] -> Elab (Ctx, S.Block x)
elabForInits ctx []       = pure (ctx, [])
elabForInits ctx (i : is) = do
  (ctx', s)   <- elabForInit ctx i
  (ctx'', ss) <- elabForInits ctx' is
  pure (ctx'', s : ss)

elabForInit :: ArchElab x => Ctx -> P4.ForInitStatement -> Elab (Ctx, S.Stmt x)
elabForInit ctx = \case
  P4.ForInitVar _ tr n mInit -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt <- ensureGround (P4.locPos tr) =<< requireVal (P4.locPos tr) rt
    mi <- traverse (inCtx ctx . check (TVal vt)) mInit
    let ctx' = bindVar ctx n (C.BVar n) rt Dynamic
    pure (ctx', S.Stmt (P4.locPos tr) (S.SVarDecl n vt mi))   -- init var loc: its type's position
  P4.ForInitStmt ls -> do
    s <- elabStmt ctx ls
    pure (ctx, s)

elabForUpdate :: ArchElab x => Ctx -> P4.ForUpdateStatement -> Elab (S.Stmt x)
elabForUpdate ctx (P4.ForUpdateStmt ls) = elabStmt ctx ls

-- | Elaborate a for-in collection, checking it against the iterator type @t@.
elabForCollectionAs :: ArchElab x => Ctx -> P4.Location -> ValType -> P4.ForCollectionExpr
                    -> Elab (C.Expr x)
elabForCollectionAs ctx loc t = \case
  P4.ForCollectionRange lo hi -> do
    _   <- requireNumeric loc t
    lo' <- inCtx ctx (check (TVal t) lo)
    hi' <- inCtx ctx (check (TVal t) hi)
    pure (C.Expr (C.Ann (TVal (TList t)) (C.exprLoc lo')) (C.ERange lo' hi'))
  P4.ForCollectionExpr e -> do
    e' <- inCtx ctx (synth e)
    case C.exprType e' of
      TVal vt | Just et <- elemType vt, et == t || coercible et t -> pure e'
              | Just et <- elemType vt -> throwError (TypeMismatch (vacuousV t) (vacuousV et) (C.exprLoc e'))
              | otherwise -> throwError (NotIterable (vacuousV vt) (C.exprLoc e'))
      _ -> throwError (NotIterable (errV (C.exprType e')) (C.exprLoc e'))
  where
    vacuousV = fmap absurd
    errV = \case TVal v -> fmap absurd v; _ -> TError

-- | Element type of an iterable (list or header stack).
elemType :: ValType -> Maybe ValType
elemType (TList t)          = Just t
elemType (THeaderStack t _) = Just t
elemType _                  = Nothing

--------------------------------------------------------------------------------
-- Lifted expression statements: out-param desugaring, control apply, effects
--------------------------------------------------------------------------------

liftExpr :: ArchElab x => Ctx -> P4.Location -> P4.Located P4.Expression -> Elab (S.StmtF x)
liftExpr ctx loc lcall = case P4.locVal lcall of
  P4.Call callee _ args
    | P4.BinaryOperation P4.Member instE mE <- P4.locVal callee
    , P4.NameUsage (P4.NameRef False inst)    <- P4.locVal instE
    , P4.NameUsage (P4.NameRef False "apply") <- P4.locVal mE
    , Just (target, params) <- applyTarget inst -> do
        ordered <- resolveArgs (S.refName target) params args
        args'   <- zipWithM (\p a -> inCtx ctx (checkParam p a)) params ordered
        pure (S.SControlApply target args')

  -- shared out-param reads -> assignment over a value-returning State node
  P4.Call callee _ args
    | P4.BinaryOperation P4.Member recv mE <- P4.locVal callee
    , P4.NameUsage (P4.NameRef False "read") <- P4.locVal mE
    , Just (sid, k, elemT) <- stateOf ctx recv -> case (k, args) of
        (StatefulRegister, [da, ia]) -> case elemT of
          Just t -> do dst' <- synthArg ctx da
                       _    <- requireLValue loc dst'
                       idx' <- synthArg ctx ia
                       pure (S.SAssign dst' (val (TVal t) (C.EState (St.SRegisterRead sid idx'))))
          Nothing -> S.SExpr <$> inCtx ctx (synth lcall)   -- register lacked an element type; fail downstream
        (StatefulMeter, [ra]) -> do
          result' <- synthArg ctx ra
          _       <- requireLValue loc result'
          pure (S.SAssign result' (val (C.exprType result') (C.EState (St.SDirectMeterRead sid))))
        _ -> S.SExpr <$> inCtx ctx (synth lcall)

  P4.Call callee _ args
    | P4.BinaryOperation P4.Member recv mE <- P4.locVal callee
    , P4.NameUsage (P4.NameRef False "execute_meter") <- P4.locVal mE
    , Just (sid, _, _) <- stateOf ctx recv
    , [ia, ra] <- args -> do
        idx'    <- synthArg ctx ia
        result' <- synthArg ctx ra
        _       <- requireLValue loc result'
        pure (S.SAssign result' (val (C.exprType result') (C.EState (St.SMeterExecute sid (Just idx') Nothing))))

  -- everything else is an effectful expression (emit/extract/write/count/table apply/extern/action)
  _ -> S.SExpr <$> inCtx ctx (synth lcall)
  where
    applyTarget inst = resolveApply ctx inst
    val t = C.Expr (C.Ann t loc)
    stateOf c le = case pathName (P4.locVal le) of "" -> Nothing; p -> resolveStateful c p
    pathName (P4.NameUsage (P4.NameRef False n)) = n
    pathName (P4.BinaryOperation P4.Member b r) = case P4.locVal r of
      P4.NameUsage (P4.NameRef False f) -> case pathName (P4.locVal b) of "" -> ""; p -> p ++ "." ++ f
      _              -> ""
    pathName _ = ""
    synthArg c (P4.Argument _ e)        = inCtx c (synth e)
    synthArg c (P4.NamedArgument _ _ e) = inCtx c (synth e)
