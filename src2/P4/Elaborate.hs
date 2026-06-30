{-# LANGUAGE LambdaCase #-}

-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/Elaborate.hs.
--
-- The **elaborator**: the bidirectional type-inference / resolution / desugaring
-- pass @Ast.Located Ast.Expression -> Core.Expr x@. It subsumes today's
-- expression/expressionWithLoc/expressionWithType threading.
--
-- The surface AST is pervasively located, so the elaborator reads each node's
-- 'Ast.locPos' directly instead of threading a @loc@. Expected types flow
-- top-down only into literals ('check'); everything else synthesizes bottom-up
-- ('synth'). Output is fully annotated (type+loc on every node), names/types are
-- resolved, and implicit conversions are made explicit *and validated*.
--
-- TYPING RULES: this module is checked against
-- @.plans/active/types/typing-rules.md@ (P4₁₆ spec v1.2.5). Key invariants:
--   * binary ops (except shift/concat) require *identical* operand types — no
--     width/sign equalizing (§8.6/§8.7); the only equalizers are the two
--     implicit casts below;
--   * shifts are asymmetric (RHS independent of result) (§8.9.2);
--   * concat needs fixed-width operands, result takes the left's signedness
--     (§8.9.1);
--   * slice yields unsigned @bit<H-L+1>@ with statically-checked bounds (§8.6/7);
--   * the only implicit casts are @int -> bit/int<W>@ and
--     @serializable-enum -> underlying@, both one-directional (§8.11.2).
--
-- TOTALITY WITHOUT FABRICATION: 'synth'/'check' never return a guessed type or
-- value. Deferred-but-planned features are 'NotYetImplemented' (greppable);
-- ill-typed programs get a precise error.
--
-- GENERICS are resolved here at elaboration time (the shared 'Type' stays
-- ground): a declaration's type parameters appear as 'TTypeName' placeholders,
-- explicit @<…>@ arguments resolve through 'ctxTypeRef', and omitted ones are
-- inferred by structurally matching parameter against argument types.
module Elaborate
  ( module Elaborate.Base
  , ArchElab(..)
  , resolveExtern
  , isLValue
  , requireLValue
  , synth
  , synthType
  , checkType
  , checkBlockType
  , check
  , checkParam
  , CtorParam(..)
  , checkCtorArg
  , selectExternCtor
  , elabCtorArgs
  , groundTArg
  , mangleFun
  , widenExprTy
  , keyMatchType
  , coerceTo
  , coercible
  , requireNumeric
  , resolveArgs
  , ctkInt
  , requireCtk
  , foldCT
  , gateChecksumData
  ) where

import Control.Monad (foldM, zipWithM)
import Control.Monad.Except (throwError, catchError, liftEither)
import Control.Monad.Reader (ask, asks, local)
import Data.List (intercalate, sort)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Maybe (isJust)
import Data.Void (Void, vacuous, absurd)
import Data.Functor.Identity (Identity(..))
import qualified Surface.Ast as P4
import Foundation.Type
  ( VType(..), BType(..), PacketRole(..), TArg(..), ValType, OpenVType, OpenBType
  , ExprTy(..), ResolvedTy(..), TyVar(..), substVar, unify, UnifyErr(..), tyVars
  , P4ErrorName(..) )
import Runtime.Value (Value(..), Bound(..))
import Grisette.Unified (EvalModeTag(..))
import Runtime.Env (ExternMethod(..), ExternParam(..), ExternType(..))
import Foundation.Stateful (StatefulKind(..))
import Runtime.Stateful.Instance (ExternInstance)
import Runtime.Object (ObjectId)
import qualified Core as C
import qualified Core as St
import Core (MatchKind(..))
import Elaborate.Base
import Elaborate.CompileTime
  ( CT, LeafEnv(..), foldExpr, ctThrow, ctkIntWith, enumValueCT
  , integerOfValue, sizeMethod )
import Elaborate.Decl (resolveType, ctxScope)
import qualified Runtime.ValueOps as VO

-- | Elaboration-time warnings, the elaboration monad, binding-time tiers, scope
-- entries, the 'Ctx' record, 'TypeError', and the 'ArchElab' class now live in
-- 'Elaborate.Base' (so they can sit below 'Elaborate.CompileTime'); they are
-- re-exported above.

--------------------------------------------------------------------------------
-- Compile-time fold, wired to a full 'Ctx' (the leaf resolver needs synthType,
-- which is unavailable to the 'Ctx'-free engine in 'Elaborate.CompileTime').
--------------------------------------------------------------------------------

-- | The 'Ctx' leaf environment: resolve §18.1 environment-dependent forms
-- (names, error/enum members, header-stack @.size@, the @minSizeInBits@ family)
-- against the full context; cast targets resolve via 'resolveType'.
ctxLeafEnv :: Ctx -> LeafEnv Elab
ctxLeafEnv ctx = LeafEnv
  { leResolve = \_go -> ctxLeaf ctx
  , leTypeRef = resolveType (ctxScope ctx)
  }

-- | Compile-time fold of a surface expression in a full typing context.
foldCT :: Ctx -> P4.Expression -> Elab CT
foldCT ctx = foldExpr (ctxLeafEnv ctx)

-- | The 'Ctx' specialization of 'ctkIntWith' (slice bounds, shift amount, array
-- index, table size).
ctkInt :: Ctx -> P4.Expression -> Elab Integer
ctkInt ctx = ctkIntWith (ctxLeafEnv ctx)

-- | Ensure an expression is at most local compile-time-known; yield its value.
requireLocalCtk :: Ctx -> P4.Expression -> Elab (Maybe (Value 'C))
requireLocalCtk ctx e = do
  (bt, mv) <- foldCT ctx e
  if bt <= LocalCtk
    then pure mv
    else throwError (CompileTimeEvalError ("expression is not local compile-time known: " ++ show e))

-- | Ensure an expression is at most compile-time-known (§18.2 ctor arguments);
-- yield its value.
requireCtk :: Ctx -> P4.Expression -> Elab (Maybe (Value 'C))
requireCtk ctx e = do
  (bt, mv) <- foldCT ctx e
  if bt <= Ctk
    then pure mv
    else throwError (CompileTimeEvalError ("expression is not compile-time known: " ++ show e))

-- | Arch-free expression type synthesis: the OPEN 'ResolvedTy' of an expression,
-- WITHOUT building a Core node and WITHOUT the architecture extension. This is
-- the type oracle (S4a): the §18.1 compile-time fold's leaf resolver uses it,
-- and the §8.24 generic-body checker ('checkBlockType') uses it to type-check a
-- body whose type parameters are still open ('TVar'). It shares the nontrivial
-- type rules with the Core-building 'synth' ('reconcileNum'/'reconcileSame'/
-- 'concatTy'/'castValid'/'resolveField'/'tupleAt') and the call-resolution
-- helpers ('resolveArgs'/'selectExternOverload'/'bindMethodTypeParams'/
-- 'inferSubst'), so the two never drift. Genuinely-unhandled forms are
-- 'NotYetImplemented' (never a guessed type).
synthType :: Ctx -> P4.Located P4.Expression -> Elab ResolvedTy
synthType ctx = go
  where
    ge = ctxEnv ctx

    rval :: OpenVType -> Elab ResolvedTy
    rval = pure . RVal

    valOf :: P4.Located P4.Expression -> Elab OpenVType
    valOf e = requireVal (P4.locPos e) =<< go e

    go :: P4.Located P4.Expression -> Elab ResolvedTy
    go (P4.Located loc e) = case e of
      P4.Literal v -> case v of
        P4.VBool _   -> rval TBool
        P4.VString _ -> rval TString
        P4.VInt il   -> rval $ case P4.p4IntWidth il of
          Just (P4.Unsigned w) -> TBits w
          Just (P4.Signed w)   -> TInt w
          Nothing              -> TInteger

      P4.NameUsage nr@(P4.NameRef _ n) ->
        case lookupNameRef ctx nr of
          Just se -> pure (seType se)
          Nothing
            | not (P4.nameRefAbsolute nr), Just (_, oi) <- resolveObject ctx n ->
                pure (RBlk (openBlockHead (odHead oi) (odTypeArgs oi)))
            | otherwise -> throwError (NotInScope n)

      P4.BinaryOperation P4.Member l r -> case (P4.locVal l, P4.locVal r) of
        (P4.NameUsage (P4.NameRef False "error"), P4.NameUsage (P4.NameRef False en))
          | Set.member en (geErrors ge) -> rval TError
        (P4.NameUsage (P4.NameRef False tn), P4.NameUsage (P4.NameRef False mem))
          | Just (_, t) <- Map.lookup (tn, mem) (geEnumMem ge) -> rval t
        (_, P4.NameUsage (P4.NameRef False f)) -> do
          vt <- valOf l
          case deEnumT vt of
            THeaderStack elemT _ | Just sf <- stackField f -> rval (stackFieldType elemT sf)
            _ -> case resolveField vt f of
                   Just ft -> rval ft
                   Nothing -> throwError (NoField vt f)
        _ -> throwError (BadMember (P4.locVal r))

      P4.BinaryOperation op l r
        | op `elem` [P4.And, P4.Or] -> do
            requireBoolT loc =<< valOf l; requireBoolT loc =<< valOf r; rval TBool
        | op `elem` [P4.Eq, P4.NEQ] -> do
            a <- valOf l; b <- valOf r
            maybe (throwError (TypeMismatch a b loc)) (const (rval TBool)) (reconcileSame a b)
        | op `elem` [P4.LE, P4.LEQ, P4.GE, P4.GEQ] -> do
            a <- valOf l; b <- valOf r
            maybe (throwError (TypeMismatch a b loc)) (const (rval TBool)) (reconcileNum a b)
        | op `elem` [P4.ShiftLeft, P4.ShiftRight] -> do
            lt <- deEnumT <$> valOf l
            if numericTy lt then rval lt else throwError (NonNumeric lt loc)
        | op == P4.Concat -> do
            a <- deEnumT <$> valOf l; b <- deEnumT <$> valOf r
            maybe (throwError (BadConcat a b loc)) rval (concatTy a b)
        | otherwise -> do
            a <- valOf l; b <- valOf r
            case reconcileNum a b of
              Just ty | op `elem` [P4.BAnd, P4.BOr, P4.BXor] && ty == TInteger -> throwError (BitwiseOnInteger loc)
                      | otherwise -> rval ty
              Nothing -> throwError (TypeMismatch a b loc)

      P4.UnaryOperation op e' -> do
        vt <- deEnumT <$> valOf e'
        case op of
          P4.Not    -> requireBoolT loc vt >> rval TBool
          P4.BNot   -> requireFixedT loc vt >> rval vt
          P4.Uminus -> if numericTy vt then rval vt else throwError (NonNumeric vt loc)
          P4.Uplus  -> if numericTy vt then rval vt else throwError (NonNumeric vt loc)

      P4.Cast tr e' -> do
        t  <- requireVal loc =<< resolveType (ctxScope ctx) (P4.locVal tr)
        vf <- valOf e'
        if castValid vf t then rval t else throwError (BadCast vf t loc)

      P4.Ternary _ te ee -> do
        a <- valOf te; b <- valOf ee
        maybe (throwError (TypeMismatch a b loc)) rval (reconcileSame a b)

      P4.Slice b hiE loE -> do
        vt <- deEnumT <$> valOf b
        case sliceWidth vt of
          Nothing -> throwError (SliceNonBits vt loc)
          Just mw -> do
            hi <- ctkInt ctx (P4.locVal hiE)
            lo <- ctkInt ctx (P4.locVal loE)
            checkSliceBounds loc mw hi lo
            rval (TBits (hi - lo + 1))

      P4.Tuple es -> RVal . TTuple <$> mapM valOf es

      P4.Index b i -> do
        vt <- valOf b
        case deEnumT vt of
          THeaderStack elemT _ -> rval elemT
          TTuple ts -> do
            k <- ctkInt ctx (P4.locVal i)
            maybe (throwError (TupleIndexOOB loc)) rval (tupleAt ts k)
          _ -> throwError (NotIndexable vt)

      P4.Mask v m -> do
        a <- valOf v; b <- valOf m
        maybe (throwError (TypeMismatch a b loc)) rval (reconcileNum a b)

      P4.Range lo hi -> do
        a <- valOf lo; b <- valOf hi
        maybe (throwError (TypeMismatch a b loc)) (rval . TList) (reconcileNum a b)

      P4.DontCare -> pure RVoid
      P4.Default  -> pure RVoid
      P4.EHit _   -> rval TBool
      P4.ESnap n  -> case Map.lookup n (ctxSnaps ctx) of
        Just rt -> pure rt
        Nothing -> throwError (SnapNotFound n loc)

      P4.Call callee targs args -> do
        tys <- resolveTargs targs
        case P4.locVal callee of
          P4.BinaryOperation P4.Member recv r | P4.NameUsage (P4.NameRef False m) <- P4.locVal r ->
            methodRet loc recv m tys args
          P4.NameUsage (P4.NameRef False t) | Set.member t (geConstructable ge) ->
            pure (widenExprTy (blockTypeOf ge t []))
          P4.NameUsage (P4.NameRef False f) -> funRet loc f tys args
          _ -> throwError (BadCall (P4.locVal callee))

      _ -> throwError (NotYetImplemented "synthType: unsupported expression form" loc)

    -- The OPEN block type of an instantiated object's handle: its declared block
    -- sort (parser/control/package; else opaque extern) applied to the instance's
    -- (possibly still-open) type args.
    openBlockHead :: P4.Name -> [OpenVType] -> OpenBType
    openBlockHead hd targVts = case Map.lookup hd (geTypes ge) of
      Just (RBlk (BParser  _ _)) -> BParser  hd (map TAVal targVts)
      Just (RBlk (BControl _ _)) -> BControl hd (map TAVal targVts)
      Just (RBlk (BPackage _ _)) -> BPackage hd (map TAVal targVts)
      _                          -> BExtern  hd (map TAVal targVts)

    requireBoolT :: P4.Location -> OpenVType -> Elab ()
    requireBoolT _   TBool = pure ()
    requireBoolT loc t     = throwError (NonBool t loc)

    requireFixedT :: P4.Location -> OpenVType -> Elab OpenVType
    requireFixedT _   t@(TBits _) = pure t
    requireFixedT _   t@(TInt _)  = pure t
    requireFixedT loc t           = throwError (NotFixedWidth t loc)

    -- User function / builtin free-call return type (open).
    funRet :: P4.Location -> P4.Name -> [ResolvedTy] -> [P4.Argument] -> Elab ResolvedTy
    funRet loc f tys args = case f of
      "NoAction" -> pure RVoid
      "verify"   -> pure RVoid
      _ -> case resolveCallable ctx f of
        Just (_, (tparams, params, rty))
          | null tparams -> pure rty
          | otherwise    -> do
              ordered  <- resolveArgs f params args
              argVts   <- mapM valOf ordered
              paramVts <- mapM (requireVal loc . pType) params
              sub      <- inferSubst loc tparams paramVts argVts tys
              pure (substVar sub rty)
        Nothing -> case Map.lookup f (geExternFns ge) of
          Just ms -> do
            (em, ordered) <- selectExternOverload loc f ms args
            argVts <- mapM valOf ordered
            paramTys <- mapM (requireVal loc . epType) (emParams em)
            sub <- bindMethodTypeParams loc f (emTypeParams em) paramTys argVts tys
            pure (substVar sub (emReturn em))
          Nothing -> throwError (UnknownExtern f)

    -- Method-call return type (open): header/stack builtins, then extern methods
    -- resolved from the receiver object's 'ExternType' signature.
    methodRet :: P4.Location -> P4.Located P4.Expression -> P4.Name -> [ResolvedTy] -> [P4.Argument] -> Elab ResolvedTy
    methodRet loc recv m tys args = case P4.locVal recv of
      P4.NameUsage (P4.NameRef False obj)
        | Just (_, oi) <- resolveObject ctx obj
        , let hd = odHead oi; instTs = odTypeArgs oi ->
            case Map.lookup hd (geExternTypes ge) of
              Nothing -> throwError (UnknownExtern m)
              Just et -> do
                let extSub = Map.fromList (zip (map TyVar (etTypeParams et)) instTs)
                    cands  = [ em | em <- etMethods et, emName em == m ]
                (em, ordered) <- selectExternOverload loc m cands args
                argVts <- mapM valOf ordered
                paramTys <- mapM (requireVal loc . substVar extSub . epType) (emParams em)
                mSub <- bindMethodTypeParams loc m (emTypeParams em) paramTys argVts tys
                pure (substVar (Map.union mSub extSub) (emReturn em))
      _ -> do
        vt <- valOf recv
        case (deEnumT vt, m) of
          (THeader _ _,      "isValid")    -> rval TBool
          (THeader _ _,      "setValid")   -> pure RVoid
          (THeader _ _,      "setInvalid") -> pure RVoid
          (THeaderUnion _ _, "isValid")    -> rval TBool
          (THeaderStack _ _, _) | m `elem` ["push_front", "pop_front"] -> pure RVoid
          _ -> throwError (NotYetImplemented ("synthType: method " ++ m ++ " on " ++ show vt) loc)

-- | Push-down type check (open, no Core): an untyped @int@ literal adapts to a
-- numeric expected type; otherwise synthesize and require coercibility. Block /
-- void targets match by sort (a structural block-type match is item 7's pivot).
-- Shares 'coercible' with the Core-building 'check'.
checkType :: Ctx -> ResolvedTy -> P4.Located P4.Expression -> Elab ()
checkType ctx expected le@(P4.Located loc e)
  | Just _ <- untypedLit e, RVal vt <- expected, numericTy vt = pure ()
  -- §8.13 named struct/header initializer (open mirror of 'check'): match the
  -- field names and check each field expression against its (open) field type.
  | P4.StructExpr fields False <- e
  , RVal vt <- expected
  , Just fs <- structOrHeaderFields vt =
      case orderStructInit loc vt fields fs of
        Left err      -> throwError err
        Right ordered -> mapM_ (\(ft, ex) -> checkType ctx (RVal ft) ex) ordered
  | otherwise = do
      actual <- synthType ctx le
      case (actual, expected) of
        (RVal a, RVal t) | a == t || coercible a t -> pure ()
                         | otherwise -> throwError (BadCoercion a t loc)
        (RVoid,  RVoid)  -> pure ()
        (RBlk _, RBlk _) -> pure ()
        _                -> throwError (NotAValue actual loc)

-- | §8.24 abstract well-formedness check of a generic function body: type-check
-- a block with the function's type parameters bound OPEN ('TVar'), emitting no
-- Core, so a body that is never instantiated is still checked. Threads Γ
-- left-to-right (a local extends it for later statements) like
-- 'Elaborate.Stmt.elabBlock', but in the open currency. Unsupported forms fail
-- loud ('NotYetImplemented'), never silently accepted.
checkBlockType :: Ctx -> [P4.Located P4.Declaration] -> Elab ()
checkBlockType _   []                       = pure ()
checkBlockType ctx (P4.Located _ d : ds)    = case d of
  P4.VariableDeclaration _ tr n mInit -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    mapM_ (checkType ctx rt) mInit
    checkBlockType (bindVarInCurrentScope n (C.BVar n) rt Dynamic ctx) ds
  P4.ConstantDeclaration _ tr n initE -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    checkType ctx rt initE
    checkBlockType (bindVarInCurrentScope n (C.BConst n) rt LocalCtk ctx) ds
  P4.LiftStatement ls -> checkStmtType ctx ls >> checkBlockType ctx ds
  _                   -> checkBlockType ctx ds   -- non-body decl: handled elsewhere

-- | Type-check one statement in the open currency (no Core), recursing into
-- nested blocks. Companion to 'checkBlockType'.
checkStmtType :: Ctx -> P4.Located P4.Statement -> Elab ()
checkStmtType ctx (P4.Located _ st) = case st of
  P4.Assign lhs rhs -> do lt <- synthType ctx lhs; checkType ctx lt rhs
  P4.If cond t mE   -> do checkType ctx (RVal TBool) cond; checkStmtType ctx t; mapM_ (checkStmtType ctx) mE
  P4.Block (P4.BlockStatement _ ds) -> checkBlockType ctx ds
  P4.Return mE      -> mapM_ (fmap (const ()) . synthType ctx) mE
  P4.Exit           -> pure ()
  P4.Break          -> pure ()
  P4.Continue       -> pure ()
  P4.Switch e cases -> do
    _ <- synthType ctx e
    mapM_ (\(P4.SwitchCase _ mBlk) -> mapM_ (\(P4.BlockStatement _ ds) -> checkBlockType ctx ds) mBlk) cases
  P4.Store _ e      -> () <$ synthType ctx e
  P4.Log _ mE       -> mapM_ (fmap (const ()) . synthType ctx) mE
  P4.LiftExpression (P4.Located bloc (P4.AssignWithOperation op lhs rhs)) -> do
    lt <- synthType ctx lhs
    checkType ctx lt (P4.Located bloc (P4.BinaryOperation op lhs rhs))
  P4.LiftExpression call -> () <$ synthType ctx call
  P4.For fr         -> checkForType ctx fr

-- | Open type-check of a @for@ statement body (companion to 'checkStmtType').
checkForType :: Ctx -> P4.ForStatement -> Elab ()
checkForType ctx0 = \case
  P4.ForStatement _ inits cond updates body -> do
    ctx' <- threadForInits ctx0 inits
    checkType ctx' (RVal TBool) cond
    mapM_ (\(P4.ForUpdateStmt ls) -> checkStmtType ctx' ls) updates
    checkStmtType ctx' body
  P4.ForInStatement _ _ tr n collection body -> do
    rt <- resolveType (ctxScope ctx0) (P4.locVal tr)
    case collection of
      P4.ForCollectionRange lo hi -> checkType ctx0 rt lo >> checkType ctx0 rt hi
      P4.ForCollectionExpr e      -> () <$ synthType ctx0 e
    checkStmtType (bindVarInCurrentScope n (C.BVar n) rt Dynamic ctx0) body
  where
    threadForInits ctx []       = pure ctx
    threadForInits ctx (i : is) = case i of
      P4.ForInitVar _ tr n mInit -> do
        rt <- resolveType (ctxScope ctx) (P4.locVal tr)
        mapM_ (checkType ctx rt) mInit
        threadForInits (bindVarInCurrentScope n (C.BVar n) rt Dynamic ctx) is
      P4.ForInitStmt ls -> checkStmtType ctx ls >> threadForInits ctx is


-- | Resolve the environment-dependent §18.1 forms against a full 'Ctx'.
ctxLeaf :: Ctx -> P4.Expression -> Maybe (Elab CT)
ctxLeaf ctx = \case
  P4.NameUsage nr@(P4.NameRef _ n) -> Just $
    case lookupNameRef ctx nr of
      Just se -> pure (seBindingTime se, boundValue (seValue se))
      Nothing
        | isJust (resolveObject ctx n) -> pure (LocalCtk, Nothing)
        | isJust (resolveCallable ctx n) || isJust (resolveTable ctx n)
          || isJust (resolveApply ctx n) || isJust (Map.lookup n (geCtor ge))
                    -> pure (LocalCtk, Nothing)
        | otherwise -> pure (Dynamic, Nothing)

  P4.BinaryOperation P4.Member (P4.Located _ (P4.NameUsage (P4.NameRef False "error")))
                               (P4.Located _ (P4.NameUsage (P4.NameRef False en)))
    | Set.member en (geErrors ge) -> Just (pure (LocalCtk, Just (VError True (Identity (P4ErrorName en)))))

  P4.BinaryOperation P4.Member (P4.Located _ (P4.NameUsage (P4.NameRef False tn)))
                               (P4.Located _ (P4.NameUsage (P4.NameRef False mem)))
    | Just (val, t) <- Map.lookup (tn, mem) (geEnumMem ge) -> Just (pure (LocalCtk, enumValueCT val t))

  P4.BinaryOperation P4.Member b (P4.Located _ (P4.NameUsage (P4.NameRef False "size"))) -> Just $ do
    t <- synthType ctx b
    case t of
      RVal (THeaderStack _ n) -> pure (LocalCtk, Just (VInteger True n))
      _                       -> do
        (bt, mv) <- foldCT ctx (P4.locVal b)
        mv' <- liftEither (traverse (\v -> VO.projectField ctThrow v "size") mv)
        pure (bt, mv')

  P4.Call (P4.Located _ (P4.BinaryOperation P4.Member b
              (P4.Located _ (P4.NameUsage (P4.NameRef False method))))) _ args
    | Just (bound, inBytes) <- sizeMethod method, null args -> Just $ do
        rt <- synthType ctx b
        case rt of
          RVal vt
            | not (null (tyVars vt)) -> pure (Ctk, Nothing)   -- generic type: value only at instantiation
            | otherwise -> do
                gt <- ensureGround (P4.locPos b) vt
                n  <- liftEither (VO.sizeInBitsOfType ctThrow bound gt)
                pure (LocalCtk, Just (VInteger True (if inBytes then (n + 7) `div` 8 else n)))
          _ -> throwError (CompileTimeEvalError ("minSizeInBits on a non-value type: " ++ show (P4.locVal b)))

  _ -> Nothing
  where
    ge = ctxEnv ctx
    boundValue = \case
      Just (BVal v) -> Just v
      _             -> Nothing   -- a handle is not a foldable value here

--------------------------------------------------------------------------------
-- Implicit conversions (§8.11.2) — exactly two, one-directional
--------------------------------------------------------------------------------

mk :: P4.Location -> ExprTy -> C.ExprF x -> C.Expr x
mk loc t n = C.Expr (C.Ann t loc) n

-- | Push an expected type into a (located) expression. Only untyped integer
-- literals are genuinely type-directed; everything else synthesizes and is
-- coerced — with validation — if its synthesized type differs from @t@.
check :: ArchElab x => ExprTy -> P4.Located P4.Expression -> Elab (C.Expr x)
check t le@(P4.Located loc e)
  -- §8.13 named struct/header initializer: reorder the named fields into the
  -- target's field order, check each against its field type, and build a tuple
  -- literal that the existing 'coerceTo' path turns into the aggregate (setting
  -- header validity). Push-down only — a 'StructExpr' has no synthesizable type.
  | P4.StructExpr fields False <- e
  , TVal vt <- t
  , Just fs <- structOrHeaderFields vt =
      case orderStructInit loc (vacuous vt) fields fs of
        Left err      -> throwError err
        Right ordered -> do
          elems <- mapM (\(ft, ex) -> check (TVal ft) ex) ordered
          coerceTo t (mk loc (TVal (TTuple (map snd fs))) (C.ETuple elems))
  -- Contextual numeric typing: when a fixed-width numeric context is already
  -- known, push it through compound numeric operands before synthesis would
  -- classify untyped integer literals as arbitrary-precision int. This keeps
  -- expressions like `(1 | 2) |+| 48w0` from treating the inner bitwise op as
  -- illegal `int | int`, while still rejecting unconstrained `1 | 2`.
  | P4.BinaryOperation op l r <- e
  , TVal vt <- t
  , numericTy vt
  , op `elem` [ P4.Plus, P4.Minus, P4.Times, P4.Div, P4.Mod
              , P4.SatPlus, P4.SatMinus, P4.BAnd, P4.BOr, P4.BXor ] =
      if op `elem` [P4.BAnd, P4.BOr, P4.BXor] && vt == TInteger
        then throwError (BitwiseOnInteger loc)
        else do
          l' <- check (TVal vt) l
          r' <- check (TVal vt) r
          pure (mk loc t (C.EBin op l' r'))
  | Just n <- untypedLit e, TVal vt <- t, numericTy vt = pure (mk loc t (C.ELit (C.LInt n)))
  | otherwise                                          = synth le >>= coerceTo t

-- | Coerce a synthesized expression to an expected type, inserting an explicit
-- 'ECoerce' only for P4's real implicit conversions and rejecting anything else.
coerceTo :: ExprTy -> C.Expr x -> Elab (C.Expr x)
coerceTo target e
  | C.exprType e == target = pure e
coerceTo target@(TVal vt) e = case C.exprType e of
  TVal vf | coercible vf vt -> pure (C.Expr (C.Ann target (C.exprLoc e)) (C.ECoerce e))
          | otherwise        -> throwError (BadCoercion (vacuous vf) (vacuous vt) (C.exprLoc e))
  et                         -> throwError (NotAValue (widenExprTy et) (C.exprLoc e))
coerceTo target e = throwError (BadCoercion (errVal (C.exprType e)) (errVal target) (C.exprLoc e))
  where errVal = \case TVal v -> vacuous v; _ -> TError

-- | The value type of a synthesized expression, or a loud "not a value" error
-- (the operand is void\/block-typed where a value was required).
valTy :: P4.Location -> C.Expr x -> Elab ValType
valTy loc e = case C.exprType e of
  TVal vt -> pure vt
  et      -> throwError (NotAValue (widenExprTy et) loc)

-- | Widen a ground node type to the open 'ResolvedTy' (for error payloads).
widenExprTy :: ExprTy -> ResolvedTy
widenExprTy = \case
  TVal vt  -> RVal (vacuous vt)
  TVoid    -> RVoid
  TBlock b -> RBlk (vacuous b)

-- | The honest block type of a constructable head applied to its ground type
-- arguments: a parser/control/package carries its args; an extern object is
-- opaque (§7.2.1, 'BExtern'). Used to type an instance-handle Core node
-- ('EInstance'/'EConstruct') so it carries its real block type instead of a
-- 'TVoid' placeholder.
blockTypeOf :: GlobalEnv -> P4.Name -> [TArg Void] -> ExprTy
blockTypeOf ge headN targs = TBlock $ case Map.lookup headN (geTypes ge) of
  Just (RBlk (BParser  _ _)) -> BParser  headN targs
  Just (RBlk (BControl _ _)) -> BControl headN targs
  Just (RBlk (BPackage _ _)) -> BPackage headN targs
  _                          -> BExtern  headN targs

-- | Ground a resolved type argument into a closed 'TArg Void' for the IR.
groundTArg :: P4.Location -> ResolvedTy -> Elab (TArg Void)
groundTArg loc = \case
  RVal vt -> TAVal <$> ensureGround loc vt
  RBlk b  -> TABlk <$> ensureGround loc b
  RVoid   -> throwError (UnresolvedTypeVar loc)

-- | The §18.2 mangled name of a generic function specialized at ground type
-- arguments: a stable, injective key shared by the call site ('fun') and the
-- emitted specialized 'Core.Function', so eval resolves the call by name.
mangleFun :: P4.Name -> [ValType] -> P4.Name
mangleFun f [] = f
mangleFun f ts = f ++ "<" ++ intercalate "," (map show ts) ++ ">"

-- | P4's only implicit conversions (§8.11.2): an untyped compile-time integer
-- to a fixed width, and a serializable enum to its underlying type. Both are
-- one-directional — the underlying type does /not/ implicitly become the enum.
coercible :: Eq v => VType v -> VType v -> Bool
coercible from to
  | from == to = True
coercible TInteger (TBits _)     = True
coercible TInteger (TInt _)      = True
coercible (TEnum _ _ (Just u)) t = u == t   -- serializable enum -> underlying
-- Structure-valued expression (§8.13): a list literal {e1,..,en} (synthesized
-- to a 'TTuple') positionally initializes a struct/header, each element being
-- (recursively) coercible to the matching field type. The runtime
-- 'coerceToType' (Runtime/Cast.hs) builds the aggregate and sets header
-- validity; this clause only unblocks the elaborator's implicit path to match.
coercible (TTuple ss) (TStruct _ fs) =
  length ss == length fs && and (zipWith coercible ss (map snd fs))
coercible (TTuple ss) (THeader _ fs) =
  length ss == length fs && and (zipWith coercible ss (map snd fs))
coercible _ _                    = False

-- | The fields of a struct or header type, in declaration order (the only two
-- targets of a §8.13 named struct/header initializer). 'VType v'-polymorphic, so
-- it serves both the ground 'check' and the open 'checkType'.
structOrHeaderFields :: VType v -> Maybe [(String, VType v)]
structOrHeaderFields = \case
  TStruct _ fs -> Just fs
  THeader _ fs -> Just fs
  _            -> Nothing

-- | §8.13 named struct/header initializer @{ f1 = e1, .., fn = en }@: the source
-- field names must match the target type's field names exactly (a set equality —
-- no duplicates, none missing, none extra; the dotted @...@ form is handled
-- separately). Reorders the source field expressions into the target's declared
-- field order and pairs each with its (target) field type. The 'OpenVType' is
-- the widened target, carried only for the diagnostic; 'fs' drives the ordering.
-- Shared by the Core-building 'check' and the open 'checkType'.
orderStructInit :: P4.Location -> OpenVType -> [(P4.Name, e)] -> [(P4.Name, VType v)]
                -> Either TypeError [(VType v, e)]
orderStructInit loc vtErr src fs
  | Just _ <- firstDuplicate srcNames     = mismatch
  | sort srcNames /= sort (map fst fs)    = mismatch
  | otherwise = Right [ (ft, e) | (fn, ft) <- fs, Just e <- [lookup fn src] ]
  where
    srcNames = map fst src
    mismatch = Left (StructInitMismatch vtErr (map fst fs) srcNames loc)

-- | The match type of a key column for keyset elaboration (§13.6 select /
-- §13.2.1.3 entries). A serializable-enum column matches at its /underlying/
-- type. Every other type is its own match type.
keyMatchType :: VType v -> VType v
keyMatchType (TEnum _ _ (Just u)) = u
keyMatchType t                    = t

-- | Reduce a serializable-enum operand to its underlying type before a numeric
-- operation (§8.11.2). A non-enum operand is unchanged.
deEnum :: C.Expr x -> Elab (C.Expr x)
deEnum e = case C.exprType e of
  TVal (TEnum _ _ (Just u)) -> coerceTo (TVal u) e
  _                         -> pure e

-- | Legal *explicit* casts (§8.11.1), a closed list. Numeric/bool/enum cases are
-- validated strictly; the only structural casts are a tuple/list expression to a
-- tuple, struct, or header of matching field types. Anything else is rejected.
castValid :: Eq v => VType v -> VType v -> Bool
castValid s t
  | s == t = True
castValid TBool     (TBits 1)  = True            -- bit<1> <-> bool
castValid (TBits 1) TBool      = True
castValid TInteger  TBool      = True            -- int -> bool (runtime-checked 0/1)
castValid (TInt w)  (TBits w') = w == w'         -- sign change only (same width)
castValid (TBits w) (TInt w')  = w == w'
castValid (TBits _) (TBits _)  = True            -- width change only (same sign)
castValid (TInt _)  (TInt _)   = True
castValid (TBits _) TInteger   = True
castValid (TInt _)  TInteger   = True
castValid TInteger  (TBits _)  = True
castValid TInteger  (TInt _)   = True
castValid (TEnum _ _ (Just u)) t = u == t        -- serializable enum <-> underlying
castValid s (TEnum _ _ (Just u)) = s == u
castValid (TTuple ss) (TTuple ts)    = length ss == length ts && and (zipWith castValid ss ts)
castValid (TTuple ss) (TStruct _ fs) = length ss == length fs && and (zipWith castValid ss (map snd fs))
castValid (TTuple ss) (THeader _ fs) = length ss == length fs && and (zipWith castValid ss (map snd fs))
castValid _ _ = False                              -- §8.11.1 is a closed list: no other casts are legal

--------------------------------------------------------------------------------
-- Type predicates
--------------------------------------------------------------------------------

numericTy :: VType v -> Bool
numericTy (TBits _) = True
numericTy (TInt _)  = True
numericTy TInteger  = True
numericTy _         = False

-- | Reduce a serializable enum to its underlying type (the §8.11.2 numeric/
-- equality reduction), at the type level. Shared by the ground operand
-- reconciliation ('deEnum') and the open oracle ('synthType').
deEnumT :: VType v -> VType v
deEnumT (TEnum _ _ (Just u)) = u
deEnumT t                    = t

-- | The result type of a numeric binary operation (§8.6/§8.7), purely at the
-- type level: enums reduced, an untyped @int@ literal ('TInteger') adapting to
-- the other operand, else the two must be the same numeric type. 'Nothing' = not
-- reconcilable (the caller raises its own typed error). Shared by 'numOperands'
-- (ground) and 'synthType' (open).
reconcileNum :: Eq v => VType v -> VType v -> Maybe (VType v)
reconcileNum a0 b0 =
  let a = deEnumT a0; b = deEnumT b0
  in case (a, b) of
       _ | a == b, numericTy a       -> Just a
       (TInteger, _) | numericTy b   -> Just b
       (_, TInteger) | numericTy a   -> Just a
       _                             -> Nothing

-- | The shared type of two operands that must agree but need not be numeric
-- (equality, ternary): identical types, or an untyped @int@ literal adapting to
-- the other (after enum reduction). 'Nothing' = incompatible.
reconcileSame :: Eq v => VType v -> VType v -> Maybe (VType v)
reconcileSame a0 b0
  | a0 == b0 = Just a0
  | otherwise =
      let a = deEnumT a0; b = deEnumT b0
      in if a == b then Just a
         else if a == TInteger && numericTy b then Just b
         else if b == TInteger && numericTy a then Just a
         else Nothing

requireNumeric :: P4.Location -> ValType -> Elab ValType
requireNumeric loc t
  | numericTy t = pure t
  | otherwise   = throwError (NonNumeric (vacuous t) loc)

requireBool :: P4.Location -> ValType -> Elab ()
requireBool _   TBool = pure ()
requireBool loc t     = throwError (NonBool (vacuous t) loc)

-- | Fixed-width (bit<W>/int<W>): the kinds bitwise complement and concatenation
-- accept (arbitrary-precision @int@ has no bitwise ops / no width).
requireFixed :: P4.Location -> ValType -> Elab ValType
requireFixed _   t@(TBits _) = pure t
requireFixed _   t@(TInt _)  = pure t
requireFixed loc t           = throwError (NotFixedWidth (vacuous t) loc)

--------------------------------------------------------------------------------
-- Bidirectional core
--------------------------------------------------------------------------------

-- | Synthesize the type of a (located) expression and build its Core node.
synth :: forall x. ArchElab x => P4.Located P4.Expression -> Elab (C.Expr x)
synth (P4.Located loc e0) = do
 ctx <- ask
 let ge = ctxEnv ctx
 case e0 of
  P4.Literal v -> case v of
    P4.VBool b   -> pure (mk loc (TVal TBool)   (C.ELit (C.LBool b)))
    P4.VString s -> pure (mk loc (TVal TString) (C.ELit (C.LString s)))
    P4.VInt il   -> pure $ case P4.p4IntWidth il of
      Just (P4.Unsigned w) -> mk loc (TVal (TBits w)) (C.ELit (C.LInt (P4.p4IntValue il)))
      Just (P4.Signed w)   -> mk loc (TVal (TInt w))  (C.ELit (C.LInt (P4.p4IntValue il)))
      Nothing              -> mk loc (TVal TInteger)  (C.ELit (C.LInt (P4.p4IntValue il)))

  P4.NameUsage nr@(P4.NameRef _ n) -> case lookupNameRef ctx nr of
    Just se -> do gt <- groundExprTy loc (seType se)
                  case gt of
                    TBlock (BPacket role) -> pure (mk loc gt (C.EPacket role))  -- a packet reference is its role literal
                    _                     -> pure (mk loc gt (C.EName (seBinding se)))
    Nothing | not (P4.nameRefAbsolute nr), Just (_, oi) <- resolveObject ctx n
            , let hd = odHead oi; targVts = odTypeArgs oi -> do
      -- A name denoting an instantiated object, used in instantiation-arg
      -- position: a compile-time object handle, not a runtime value, so it
      -- carries its honest block type (§7.2.1) — the §18.2 instance-graph
      -- resolves it by name. The instance's resolved type args ground onto it.
      gtargs <- mapM (\vt -> TAVal <$> ensureGround loc vt) targVts
      pure (mk loc (blockTypeOf ge hd gtargs) (C.EInstance n))
    Nothing -> throwError (NotInScope n)

  -- Member access: error.X / Enum.X / field / header-stack pseudo-field
  P4.BinaryOperation P4.Member l r -> case (P4.locVal l, P4.locVal r) of
    (P4.NameUsage (P4.NameRef False "error"), P4.NameUsage (P4.NameRef False en)) | Set.member en (geErrors ge) ->
      pure (mk loc (TVal TError) (C.EError en))
    (P4.NameUsage (P4.NameRef False tn), P4.NameUsage (P4.NameRef False mem)) | Just (val, t) <- Map.lookup (tn, mem) (geEnumMem ge) -> do
      gt <- ensureGround loc t
      pure (mk loc (TVal gt) (C.EEnum tn mem val))
    (_, P4.NameUsage (P4.NameRef False f)) -> do
      base <- synth l
      memberAccess loc base f
    _ -> throwError (BadMember (P4.locVal r))

  P4.BinaryOperation op l r
    | op `elem` [P4.And, P4.Or] -> do
        l' <- check (TVal TBool) l
        r' <- check (TVal TBool) r
        pure (mk loc (TVal TBool) (C.EBin op l' r'))
    | op `elem` [P4.Eq, P4.NEQ] -> do          -- equality: operands the same type
        (l', r') <- sameTypeOperands loc l r
        pure (mk loc (TVal TBool) (C.EBin op l' r'))
    | op `elem` [P4.LE, P4.LEQ, P4.GE, P4.GEQ] -> do  -- ordered: same numeric type
        (l', r', _) <- numOperands loc l r
        pure (mk loc (TVal TBool) (C.EBin op l' r'))
    | op `elem` [P4.ShiftLeft, P4.ShiftRight] -> shiftOp loc op l r
    | op == P4.Concat -> do
        l' <- synth l >>= deEnum
        r' <- synth r >>= deEnum
        vl <- valTy loc l'; vr <- valTy loc r'
        t  <- concatType loc vl vr
        pure (mk loc (TVal t) (C.EBin op l' r'))
    | otherwise -> do          -- Plus Minus Times Div Mod SatPlus SatMinus BAnd BOr BXor
        (l', r', ty) <- numOperands loc l r
        if op `elem` [P4.BAnd, P4.BOr, P4.BXor] && ty == TInteger
          then throwError (BitwiseOnInteger loc)
          else pure (mk loc (TVal ty) (C.EBin op l' r'))

  P4.UnaryOperation op e -> do
    e0' <- synth e
    case op of
      P4.Not    -> do valTy loc e0' >>= requireBool loc; pure (mk loc (TVal TBool) (C.EUn op e0'))
      P4.BNot   -> do e' <- deEnum e0'; t <- valTy loc e' >>= requireFixed loc
                      pure (mk loc (TVal t) (C.EUn op e'))
      P4.Uminus -> do e' <- deEnum e0'; t <- valTy loc e' >>= requireNumeric loc
                      pure (mk loc (TVal t) (C.EUn op e'))
      P4.Uplus  -> do e' <- deEnum e0'; t <- valTy loc e' >>= requireNumeric loc
                      pure (mk loc (TVal t) (C.EUn op e'))

  P4.Cast tr e -> do
    t   <- requireVal loc =<< resolveType (ctxScope ctx) (P4.locVal tr)
    gt  <- ensureGround loc t
    e'  <- synth e
    vf  <- valTy loc e'
    if castValid vf gt
      then pure (mk loc (TVal gt) (C.ECast e'))
      else throwError (BadCast (vacuous vf) (vacuous gt) loc)

  P4.Ternary c te ee -> do
    c'         <- check (TVal TBool) c
    (te', ee') <- sameTypeOperands loc te ee
    pure (mk loc (C.exprType te') (C.ETernary c' te' ee'))

  P4.Slice b hiE loE -> do
    b' <- synth b >>= deEnum
    vt <- valTy loc b'
    mw <- sliceBase loc vt
    hi <- ctkInt ctx (P4.locVal hiE)
    lo <- ctkInt ctx (P4.locVal loE)
    checkSliceBounds loc mw hi lo
    pure (mk loc (TVal (TBits (hi - lo + 1))) (C.ESlice b' (fromInteger hi) (fromInteger lo)))

  P4.Tuple es -> do
    es' <- mapM synth es
    tys <- mapM (valTy loc) es'
    pure (mk loc (TVal (TTuple tys)) (C.ETuple es'))

  -- Index is legal only on header stacks and tuples (§6.7, §8.12, §8.18).
  P4.Index b i -> do
    b' <- synth b
    vt <- valTy loc b'
    case vt of
      THeaderStack elemT _ -> do
        i' <- synth i >>= deEnum
        _  <- valTy loc i' >>= requireNumeric loc   -- index must be numeric (§8.18)
        pure (mk loc (TVal elemT) (C.EIndex b' i'))
      TTuple ts -> do
        k <- ctkInt ctx (P4.locVal i)
        case tupleAt ts k of
          Just t  -> do i' <- synth i; pure (mk loc (TVal t) (C.EIndex b' i'))
          Nothing -> throwError (TupleIndexOOB loc)
      t -> throwError (NotIndexable (vacuous t))

  P4.Mask v m -> do                  -- v &&& m : both the same numeric type (§8.15.3)
    (v', m', t) <- numOperands loc v m
    pure (mk loc (TVal t) (C.EMask v' m'))

  P4.Range lo hi -> do               -- lo .. hi : both the same numeric type (§8.15.4)
    (lo', hi', t) <- numOperands loc lo hi
    pure (mk loc (TVal (TList t)) (C.ERange lo' hi'))

  P4.DontCare -> pure (mk loc TVoid C.EDontCare)
  P4.Default  -> pure (mk loc TVoid C.EDefault)
  P4.ESnap n  -> case Map.lookup n (ctxSnaps ctx) of
    Just rt -> do gt <- groundExprTy loc rt; pure (mk loc gt (C.ESnap n))
    Nothing -> throwError (SnapNotFound n loc)
  P4.EHit n   -> pure (mk loc (TVal TBool) (C.EHit n))

  P4.Call callee targs args ->
    case P4.locVal callee of
      P4.BinaryOperation P4.Member recv r | P4.NameUsage (P4.NameRef False m) <- P4.locVal r -> do
        tys <- resolveTargs targs
        method loc recv m tys args
      P4.NameUsage (P4.NameRef False t) | Set.member t (geConstructable ge) -> do
        -- An application whose head is a constructable type is an inline
        -- instantiation (§18.2), not a call: elaborate its arguments against the
        -- constructor signature (§sec-target-instantiation) and carry the honest
        -- block type so the node can itself serve as a block constructor argument.
        tys              <- resolveTargs targs
        explicitVts      <- mapM (requireVal loc) tys
        (targs', args')  <- elabCtorArgs loc t explicitVts args
        pure (mk loc (blockTypeOf ge t targs') (C.EConstruct t targs' args'))
      P4.NameUsage (P4.NameRef False f) -> do
        tys <- resolveTargs targs
        fun loc f tys args
      _ -> throwError (BadCall (P4.locVal callee))

  e -> throwError (Unsupported (show e))

--------------------------------------------------------------------------------
-- Binary-operand reconciliation
--------------------------------------------------------------------------------

-- | Numeric binary operands: reduce serializable enums to their underlying
-- type, push an untyped int literal into the other operand's type, then require
-- the two types to be identical (§8.6/§8.7). Returns operands + common type.
numOperands :: ArchElab x => P4.Location
            -> P4.Located P4.Expression -> P4.Located P4.Expression
            -> Elab (C.Expr x, C.Expr x, ValType)
numOperands loc a b =
  do a0 <- synth a >>= deEnum
     b0 <- synth b >>= deEnum
     ta <- valTy loc a0
     tb <- valTy loc b0
     case reconcileNum ta tb of
       Nothing ->
         throwError (TypeMismatch (vacuous ta) (vacuous tb) loc)
       Just ty -> do
         a' <- coerceTo (TVal ty) a0
         b' <- coerceTo (TVal ty) b0
         pure (a', b', ty)

-- | Operands that must share a type but need not be numeric (equality, ternary
-- branches). An untyped int literal adapts to the other operand; a serializable
-- enum reconciles with its underlying type.
sameTypeOperands :: ArchElab x => P4.Location
                 -> P4.Located P4.Expression -> P4.Located P4.Expression
                 -> Elab (C.Expr x, C.Expr x)
sameTypeOperands loc a b =
  do a0 <- synth a
     b0 <- synth b
     ta <- valTy loc a0
     tb <- valTy loc b0
     case reconcileSame ta tb of
       Nothing ->
         throwError (TypeMismatch (vacuous ta) (vacuous tb) loc)
       Just ty -> do
         a' <- coerceTo (TVal ty) a0
         b' <- coerceTo (TVal ty) b0
         pure (a', b')

-- | Shift typing (§8.9.2): LHS numeric, RHS an unsigned @bit<S>@ or a
-- compile-time @int@; result type = LHS type. Signed RHS and @int << runtime@
-- are illegal.
shiftOp :: ArchElab x => P4.Location -> P4.BinaryOperation
        -> P4.Located P4.Expression -> P4.Located P4.Expression -> Elab (C.Expr x)
shiftOp loc op l r = do
  ctx <- ask
  l' <- synth l >>= deEnum
  r' <- synth r >>= deEnum
  lt <- valTy loc l' >>= requireNumeric loc
  rvt <- valTy loc r'
  case rvt of
    TBits _ | lt == TInteger -> throwError (BadShift loc)   -- int LHS needs a compile-time amount
            | otherwise      -> pure (mk loc (TVal lt) (C.EBin op l' r'))
    TInteger -> do                                         -- an int amount must be compile-time-known ...
      mAmt <- (Just <$> ctkInt ctx (P4.locVal r)) `catchError` \_ -> pure Nothing
      case mAmt of
        Just k | k >= 0    -> pure (mk loc (TVal lt) (C.EShiftInt op l' k))
               | otherwise -> throwError (BadShiftAmount (vacuous rvt) loc)  -- ... and non-negative
        Nothing            -> throwError (BadShift loc)                       -- not compile-time-known
    rt                       -> throwError (BadShiftAmount (vacuous rt) loc)

-- | Concatenation (§8.9.1): both fixed-width; result signedness from the left,
-- width the sum.
concatType :: P4.Location -> ValType -> ValType -> Elab ValType
concatType _   (TBits a) (TBits b) = pure (TBits (a + b))
concatType _   (TBits a) (TInt b)  = pure (TBits (a + b))
concatType _   (TInt a)  (TBits b) = pure (TInt (a + b))
concatType _   (TInt a)  (TInt b)  = pure (TInt (a + b))
concatType loc lt        rt        = throwError (BadConcat (vacuous lt) (vacuous rt) loc)

-- | Concatenation result type (§8.9.1), purely: both fixed-width, signedness
-- from the left, width the sum. 'Nothing' = an operand is not fixed-width.
-- Shared by 'concatType' (ground) and 'synthType' (open).
concatTy :: VType v -> VType v -> Maybe (VType v)
concatTy (TBits a) (TBits b) = Just (TBits (a + b))
concatTy (TBits a) (TInt b)  = Just (TBits (a + b))
concatTy (TInt a)  (TBits b) = Just (TInt (a + b))
concatTy (TInt a)  (TInt b)  = Just (TInt (a + b))
concatTy _         _         = Nothing

-- | Slice base width: @Just W@ for a fixed-width base, @Nothing@ for an
-- arbitrary-precision @int@ base (no upper bound).
sliceBase :: P4.Location -> ValType -> Elab (Maybe Integer)
sliceBase _   (TBits w) = pure (Just w)
sliceBase _   (TInt w)  = pure (Just w)
sliceBase _   TInteger  = pure Nothing
sliceBase loc t         = throwError (SliceNonBits (vacuous t) loc)

-- | Pure slice-base classification (open): @Just mw@ = sliceable with optional
-- upper-bound width (@Nothing@ inner = arbitrary-precision @int@), outer
-- @Nothing@ = not a sliceable type. Shared by 'synthType'.
sliceWidth :: VType v -> Maybe (Maybe Integer)
sliceWidth (TBits w) = Just (Just w)
sliceWidth (TInt w)  = Just (Just w)
sliceWidth TInteger  = Just Nothing
sliceWidth _         = Nothing

checkSliceBounds :: P4.Location -> Maybe Integer -> Integer -> Integer -> Elab ()
checkSliceBounds loc mw hi lo
  | lo < 0                  = throwError (SliceBounds loc)
  | hi < lo                 = throwError (SliceBounds loc)
  | Just w <- mw, hi >= w   = throwError (SliceBounds loc)
  | otherwise               = pure ()

tupleAt :: [VType v] -> Integer -> Maybe (VType v)
tupleAt ts k
  | k >= 0 && k < fromIntegral (length ts) = Just (ts !! fromInteger k)
  | otherwise                              = Nothing

--------------------------------------------------------------------------------
-- Member / call desugaring
--------------------------------------------------------------------------------

-- | Check an argument against a (possibly open) parameter type, grounded.
checkParam :: ArchElab x => Param -> P4.Located P4.Expression -> Elab (C.Expr x)
checkParam p a = do gt <- groundExprTy (P4.locPos a) (pType p); check gt a

-- | The elaborator-side (OPEN) view of a constructor parameter: name, resolved
-- type (value or block, possibly carrying type variables), @optional flag.
-- Distinct from Core's ground 'C.CParam' (closed 'ExprTy'); here the type
-- variables are what §sec-target-instantiation unification solves. Adapts both a
-- value/block 'Param' (control/parser/package) and an 'ExternParam'.
data CtorParam = CtorParam { cpaName :: P4.Name, cpaType :: ResolvedTy, cpaOpt :: Bool }

-- | §sec-target-instantiation: elaborate ONE constructor argument against its
-- parameter, threading the Hindley-Milner substitution. A value parameter is
-- push-down 'check'ed (its type grounded through the current substitution) or,
-- if it still bears type variables, synthesized and unified (an untyped @int@
-- literal adapts and does not pin the variable). A block parameter requires an
-- instance argument whose block type conforms: parser/control match
-- STRUCTURALLY (apply-signature kind + arity + per-parameter direction + value
-- unification, §6.8); package/extern match NOMINALLY (head + type-argument
-- unification). Every match extends the substitution, so an argument
-- contradicting an earlier binding fails loud.
checkCtorArg :: ArchElab x
             => Map TyVar OpenVType -> CtorParam -> P4.Located P4.Expression
             -> Elab (Map TyVar OpenVType, C.Expr x)
checkCtorArg s p a = do
  ge <- asks ctxEnv
  let loc = P4.locPos a
      pn  = cpaName p
      unifyInto l s' expected actual = case unify (substVar s' expected) actual of
        Right u              -> pure (Map.union u s')
        Left (UMismatch x y) -> throwError (TypeMismatch x y l)
        Left (UOccurs _ t)   -> throwError (Unsupported ("infinite type in constructor argument: " ++ show t))
      tArgVal l = \case TAVal vt -> pure vt; TABlk _ -> throwError (CtorArgKindMismatch pn l)
      applyIface h = case Map.lookup h (geApplyTypes ge) of
        Just sig -> pure sig
        Nothing  -> throwError (UnknownType h)
      unifyTArgs l s' et at = do
        evs <- mapM (tArgVal l) et
        avs <- mapM (tArgVal l) at
        -- The argument instance carries only the type arguments recorded on it
        -- (explicit ones; inferred ones are not propagated to 'geObjectTypes').
        -- Unify the known prefix; an argument with MORE type arguments than the
        -- parameter type is a genuine kind mismatch.
        if length avs > length evs
          then throwError (CtorArgKindMismatch pn l)
          else foldM (\s2 (e, a2) -> unifyInto l s2 e a2) s' (zip evs avs)
      conformResolved l s' e0 a0 = case (e0, a0) of
        (RVal x, RVal y) -> unifyInto l s' x y
        (RVoid,  RVoid)  -> pure s'
        (RBlk x, RBlk y) -> conformBlock l s' x y
        _                -> throwError (CtorArgKindMismatch pn l)
      structuralApply l s' eHead eTargs aHead aTargs = do
        (eTps, eParams) <- applyIface eHead
        (aTps, aParams) <- applyIface aHead
        -- the argument IMPLEMENTS the parameter's interface: it may omit trailing
        -- @optional interface parameters (§6.8.1) but must cover all required ones
        -- and introduce no extra parameter.
        if length aParams > length eParams || not (all pOptional (drop (length aParams) eParams))
          then throwError (ArgCountMismatch pn (length (filter (not . pOptional) eParams)) (length aParams))
          else do
            eVals <- mapM (tArgVal l) eTargs
            aVals <- mapM (tArgVal l) aTargs
            let eSub = Map.fromList (zip (map TyVar eTps) eVals)
                aSub = Map.fromList (zip (map TyVar aTps) aVals)
            foldM (\s2 (ep, ap) -> do
                      if pDir ep /= pDir ap
                        then throwError (CtorArgDirMismatch pn l)
                        else conformResolved l s2 (substVar eSub (pType ep)) (substVar aSub (pType ap)))
                  s' (zip eParams aParams)
      conformBlock l s' eb ab = case (eb, ab) of
        (BParser  eh et, BParser  ah at) -> structuralApply l s' eh et ah at
        (BControl eh et, BControl ah at) -> structuralApply l s' eh et ah at
        (BPackage eh et, BPackage ah at) | eh == ah -> unifyTArgs l s' et at
        (BExtern  eh et, BExtern  ah at) | eh == ah -> unifyTArgs l s' et at
        (BPacket  r1,     BPacket  r2)    | r1 == r2 -> pure s'
        (BSet x,         BSet y)                    -> unifyInto l s' x y
        _                                           -> throwError (CtorArgKindMismatch pn l)
  case substVar s (cpaType p) of
    RVoid -> throwError (NotAValue RVoid loc)
    RVal vt
      | null (tyVars vt) -> do gt <- ensureGround loc vt
                               e' <- check (TVal gt) a
                               pure (s, e')
      | otherwise        -> do e' <- synth a
                               case C.exprType e' of
                                 TVal TInteger -> pure (s, e')          -- untyped literal adapts; do not pin the var
                                 TVal at       -> do s' <- unifyInto loc s vt (vacuous at)
                                                     pure (s', e')
                                 et            -> throwError (NotAValue (widenExprTy et) loc)
    RBlk expBt -> do
      e' <- synth a
      case C.exprType e' of
        TBlock actBt -> do s' <- conformBlock loc s expBt (vacuous actBt)
                           pure (s', e')
        _            -> throwError (CtorArgNotInstance pn loc)

-- | Select the extern constructor overload whose arity admits the supplied
-- arguments, reordering named arguments against the overloads' parameter names
-- (the constructor analogue of 'selectExternOverload').
selectExternCtor :: P4.Location -> P4.Name -> [[ExternParam]] -> [P4.Argument]
                 -> Elab ([ExternParam], [P4.Located P4.Expression])
selectExternCtor loc callee ctors rawArgs = do
  ordered <- reorderNamedArgs callee [ [ (epName p, epOptional p) | p <- ps ] | ps <- ctors ] rawArgs
  let n      = length ordered
      fits ps = n >= length (filter (not . epOptional) ps) && n <= length ps
  case filter fits ctors of
    (ps : _) -> pure (ps, ordered)
    []       -> throwError (ArityError callee loc)

-- | §sec-target-instantiation driver shared by both instantiation sites (a
-- named top-level instance and an inline @T(...)@): select the constructor
-- signature by TYPE head, reorder the arguments, seed the Hindley-Milner
-- substitution with the explicit type arguments (all-or-nothing), fold
-- 'checkCtorArg' through to elaborate + type-check every argument, and ground
-- each type parameter through the inferred mgu. Returns the recorded ground type
-- arguments and the checked argument expressions.
elabCtorArgs :: ArchElab x
             => P4.Location -> P4.Name -> [OpenVType] -> [P4.Argument]
             -> Elab ([TArg Void], [C.Expr x])
elabCtorArgs loc headN explicitVts args = do
  ge <- asks ctxEnv
  let tps     = Map.findWithDefault [] headN (geTypeParams ge)
      toCP  p = CtorParam (pName p) (pType p) (pOptional p)
      toECP p = CtorParam (epName p) (epType p) (epOptional p)
  seed <- case explicitVts of
            [] -> pure Map.empty
            vs | length vs == length tps -> pure (Map.fromList (zip (map TyVar tps) vs))
               | otherwise -> throwError (ArgCountMismatch headN (length tps) (length vs))
  let foldArgs cps ord =
        foldM (\(s, acc) (cp, a) -> do (s', e') <- checkCtorArg s cp a; pure (s', acc ++ [e']))
              (seed, []) (zip cps ord)
  (finalSub, args') <- case Map.lookup headN (geCtorSig ge) of
    Just ps -> resolveArgs headN ps args >>= foldArgs (map toCP ps)
    Nothing -> case Map.lookup headN (gePackageSig ge) of
      Just ps -> resolveArgs headN ps args >>= foldArgs (map toCP ps)
      Nothing -> case Map.lookup headN (geExternTypes ge) of
        Just et | not (null (etCtors et)) -> do
                    (eps, ord) <- selectExternCtor loc headN (etCtors et) args
                    foldArgs (map toECP eps) ord
        _ | Set.member headN (geConstructable ge) ->
              (,) seed <$> (argExprs args >>= mapM synth)   -- constructable with no explicit ctor signature (an extern object)
          | otherwise -> throwError (NotConstructable headN loc)  -- a control/parser TYPE prototype (no body) or an undefined head: nothing to instantiate
  -- Record the inferred type arguments when every type parameter is determined
  -- by the substitution; otherwise (e.g. a package whose @optional block params
  -- are omitted, leaving their type parameters unconstrained) record the
  -- explicitly-written type arguments. ('instTypeArgs' must be fully ground.)
  let inferred = if null tps then Nothing else sequence [ Map.lookup (TyVar tp) finalSub | tp <- tps ]
  targs <- mapM (\vt -> TAVal <$> ensureGround loc vt) (maybe explicitVts id inferred)
  pure (targs, args')

memberAccess :: P4.Location -> C.Expr x -> P4.Name -> Elab (C.Expr x)
memberAccess loc base f = do
  vt <- valTy loc base
  case vt of
    THeaderStack elemT _ | Just sf <- stackField f ->
      pure (mk loc (TVal (stackFieldType elemT sf)) (C.EStackField sf base))
    _ -> case resolveField (vacuous vt) f of   -- struct / header / header-union field
      Just ft -> do gt <- ensureGround loc ft
                    pure (mk loc (TVal gt) (C.EField base f))
      Nothing -> throwError (NoField (vacuous vt) f)

-- | Desugar @f(args)@: core builtins, user calls (with generic resolution), else
-- the arch extern hook.
fun :: forall x. ArchElab x => P4.Location -> P4.Name -> [ResolvedTy] -> [P4.Argument]
    -> Elab (C.Expr x)
fun loc f tys rawArgs = do
 ctx <- ask
 let ge = ctxEnv ctx
 case f of
  "NoAction" -> pure (mk loc TVoid C.ENoAction)
  "verify" -> do
    args <- argExprs rawArgs
    case args of
      [cond, errArg]
        | P4.BinaryOperation P4.Member el er <- P4.locVal errArg
        , P4.NameUsage (P4.NameRef False "error") <- P4.locVal el
        , P4.NameUsage (P4.NameRef False en)      <- P4.locVal er ->
            if Set.member en (geErrors ge)            -- the error member must be declared
              then do cond' <- check (TVal TBool) cond
                      pure (mk loc TVoid (C.EVerify cond' en))
              else throwError (BadMember (P4.locVal er))
      _ -> throwError VerifyForm
  _ -> case resolveCallable ctx f of
    Just (ref, (tparams, params, rty))
      | null tparams -> do                       -- monomorphic: push each param type
          ordered <- resolveArgs f params rawArgs
          args'   <- zipWithM checkParam params ordered
          grt     <- groundExprTy loc rty
          pure (mk loc grt (C.ECall ref args'))
      | otherwise    -> do                       -- generic: infer/resolve a substitution
          ordered  <- resolveArgs f params rawArgs
          args0    <- mapM synth ordered
          paramVts <- mapM (requireVal loc . pType) params
          argVts   <- map vacuous <$> mapM (valTy loc) args0
          sub      <- inferSubst loc tparams paramVts argVts tys
          args'    <- zipWithM (\p a0 -> do gt <- groundExprTy loc (substVar sub (pType p))
                                            coerceTo gt a0) params args0
          grt      <- groundExprTy loc (substVar sub rty)   -- no unresolved type vars may leak
          -- S4c: this call demands a monomorphic specialization of @f@ at the
          -- inferred ground type arguments. Record it (the program-level worklist
          -- specializes to fixpoint) and call the mangled, ground instance.
          gtargs   <- mapM (\tp -> ensureGround loc (substVar sub (TVar (TyVar tp)))) tparams
          recordFunInst f gtargs
          pure (mk loc grt (C.ECall (C.mkSharedRef (mangleFun f gtargs)) args'))
    Nothing -> resolveExtern Nothing f tys rawArgs loc >>= runExtern

-- | Desugar @recv.method(args)@: core packet/header/stack builtins, shared
-- register/counter/meter (State), table apply, else the arch extern hook
-- ('resolveExtern' + 'archExtern'). @tys@ are resolved explicit type arguments
-- (needed by lookahead\/extract-skip); @rawArgs@ are the surface arguments
-- (the arch path reorders named args against the signature, see 'resolveExtern').
method :: forall x. ArchElab x => P4.Location -> P4.Located P4.Expression -> P4.Name
       -> [ResolvedTy] -> [P4.Argument] -> Elab (C.Expr x)
method loc recv m tys rawArgs = do
 ctx <- ask
 let ge = ctxEnv ctx
     packetMethodSig = \case
       "extract" -> [ [("hdr", False)]
                    , [("variableSizeHeader", False), ("variableFieldSizeInBits", False)] ]
       "advance" -> [ [("sizeInBits", False)] ]
       "emit"    -> [ [("hdr", False)] ]
       _         -> []
     -- Flatten the surface args for a core builtin: the packet methods accept
     -- named args (reordered against their signature); other builtins are
     -- positional ('argExprs' rejects named — unchanged from before).
     flatArgs = case packetMethodSig m of
                  ovs@(_ : _) -> reorderNamedArgs m ovs rawArgs
                  []          -> argExprs rawArgs
 case m of
  "emit"      -> requirePacketRole PacketOut >> flatArgs >>= \args -> arg1 args $ \a -> do a' <- synth a; pure (mk loc TVoid (C.EEmit a'))
  "extract"   -> requirePacketRole PacketIn >> flatArgs >>= \args -> case args of   -- extract always returns void; skip-form carries its type T
    [a]     | isDontCare a -> do t <- onlyTargVal loc m tys
                                 pure (mk loc TVoid (C.EExtractDiscard t Nothing))
            | otherwise    -> do a' <- synth a
                                 pure (mk loc TVoid (C.EExtract a' Nothing))
    [a, sz] | isDontCare a -> do t <- onlyTargVal loc m tys
                                 sz' <- check (TVal (TBits 32)) sz
                                 pure (mk loc TVoid (C.EExtractDiscard t (Just sz')))
            | otherwise    -> do a' <- synth a
                                 sz' <- check (TVal (TBits 32)) sz
                                 pure (mk loc TVoid (C.EExtract a' (Just sz')))
    _ -> throwError (ArityError m loc)
  "lookahead" -> requirePacketRole PacketIn >> flatArgs >>= \args -> noArg args $ do
                   t  <- onlyTarg loc m tys
                   gt <- groundExprTy loc t
                   pure (mk loc gt C.ELookahead)
  "advance"   -> requirePacketRole PacketIn >> flatArgs >>= \args -> arg1 args $ \a -> do a' <- check (TVal (TBits 32)) a; pure (mk loc TVoid (C.EAdvance a'))
  "length"    -> requirePacketRole PacketIn >> flatArgs >>= \args -> noArg args $ pure (mk loc (TVal (TBits 32)) C.ELength)  -- packet_in.length() : bit<32>
  "isValid"   -> flatArgs >>= \args -> noArg args $ do r' <- synth recv; _ <- requireHeaderish r'
                                                       pure (mk loc (TVal TBool) (C.EIsValid r'))
  "setValid"  -> flatArgs >>= \args -> noArg args $ do r' <- synth recv; _ <- requireHeaderish r'
                                                       pure (mk loc TVoid (C.ESetValid True r'))
  "setInvalid"-> flatArgs >>= \args -> noArg args $ do r' <- synth recv; _ <- requireHeaderish r'
                                                       pure (mk loc TVoid (C.ESetValid False r'))
  "push_front"-> flatArgs >>= \args -> arg1 args $ \c -> stackMethod C.SMPushFront c
  "pop_front" -> flatArgs >>= \args -> arg1 args $ \c -> stackMethod C.SMPopFront c
  "apply"     -> flatArgs >>= \args -> case (P4.locVal recv, args) of
    -- table.apply() returns the synthesized apply_result struct (§14.2.2). A
    -- bare name that is not a known table falls through to the arch hook.
    (P4.NameUsage (P4.NameRef False nm), []) -> case resolveTable ctx nm of
      Just (ref, rt) -> pure (mk loc (TVal rt) (C.ETableApply (applySiteId loc nm) ref))
      Nothing -> archMethod
    _ -> archMethod
  -- shared State: counter.count / register read(idx)/write — out-param forms are statements
  "count"     -> flatArgs >>= \args -> stateRecv $ \sid kind _ -> requireKind StatefulCounter kind $ case args of
    []    -> pure (mk loc TVoid (C.EState (St.SCounterCount sid Nothing)))
    [idx] -> do idx' <- synth idx; pure (mk loc TVoid (C.EState (St.SCounterCount sid (Just idx'))))
    _     -> throwError (ArityError m loc)
  "write"     -> flatArgs >>= \args -> stateRecv $ \sid kind mElem -> requireKind StatefulRegister kind $ case args of
    [idx, val] -> do idx' <- synth idx
                     -- Coerce the operand to the register element type at the write
                     -- boundary (symmetric with an l-value assignment).
                     val' <- maybe (synth val) (\t -> check (TVal t) val) mElem
                     pure (mk loc TVoid (C.EState (St.SRegisterWrite sid idx' val')))
    _ -> throwError (ArityError m loc)
  "read"      -> flatArgs >>= \args -> stateRecv $ \sid kind mElem -> case (mElem, args) of
    (Just t, [idx]) -> requireKind StatefulRegister kind $ do
                         idx' <- synth idx; pure (mk loc (TVal t) (C.EState (St.SRegisterRead sid idx')))
    (Just _, _)     -> throwError (StatementLevelMethod "read")     -- read(dest,idx) is a statement
    (Nothing, _)    -> archMethod                              -- not a register; maybe an arch object method
  "execute_meter" -> throwError (StatementLevelMethod "execute_meter")
  -- PSA/PNA value-returning meter mark: indexed Meter.execute(index) /
  -- execute(index, pre-colour). The result is the meter's colour type, resolved
  -- from the extern signature. (Direct meters are table-owned; deferred.)
  "execute"   -> flatArgs >>= \args -> stateRecv $ \sid kind _ -> requireKind StatefulMeter kind $ do
    rty <- meterColourTy
    case args of
      [idx]      -> do idx' <- synth idx
                       pure (mk loc rty (C.EState (St.SMeterExecute sid (Just idx') Nothing)))
      [idx, col] -> do idx' <- synth idx
                       col' <- synth col
                       pure (mk loc rty (C.EState (St.SMeterExecute sid (Just idx') (Just col'))))
      _          -> throwError (ArityError m loc)
  _ -> archMethod
  where
    arg1 args k  = case args of [a] -> k a; _ -> throwError (ArityError m loc)
    noArg args k = case args of []  -> k;   _ -> throwError (ArityError m loc)
    stackMethod op c = do
      r' <- synth recv
      vt <- valTy loc r'
      case vt of
        THeaderStack{} -> do c' <- synth c; pure (mk loc TVoid (C.EStackMethod op r' c'))
        rt             -> throwError (BadReceiver m (vacuous rt) loc)
    stateRecv k = do
      ctx <- ask
      case path recv >>= resolveStateful ctx of
        Just (sref, kind, mElem) -> k sref kind mElem
        Nothing                  -> archMethod
    -- The meter colour result type of @execute@, resolved from the receiver's
    -- extern signature (all @execute@ overloads return the same colour type).
    meterColourTy = do
      ctx' <- ask
      let ge' = ctxEnv ctx'
      case P4.locVal recv of
        P4.NameUsage (P4.NameRef False obj)
          | Just (_, oi) <- resolveObject ctx' obj
          , Just et <- Map.lookup (odHead oi) (geExternTypes ge') ->
              case [ emReturn em | em <- etMethods et, emName em == "execute" ] of
                (rt : _) -> groundExprTy loc
                              (substVar (Map.fromList (zip (map TyVar (etTypeParams et)) (odTypeArgs oi))) rt)
                []       -> throwError (UnknownExtern "execute")
        _ -> throwError (BadMember (P4.locVal recv))
    -- A packet method requires a receiver of the matching packet role; a
    -- wrong-role packet (extract on packet_out / emit on packet_in) or a
    -- non-packet receiver is a loud type error. The Core node stays operand-less
    -- (role implied), so the check is the only thing that consumes the receiver.
    requirePacketRole want = do
      r' <- synth recv
      case C.exprType (r' :: C.Expr x) of
        TBlock (BPacket got) | got == want -> pure ()
        et                                 -> throwError (PacketRoleMismatch want (widenExprTy et) loc)
    -- isValid/setValid/setInvalid are defined only on headers and header unions.
    requireHeaderish r' = do
      vt <- valTy loc r'
      case vt of
        THeader{}      -> pure ()
        THeaderUnion{} -> pure ()
        rt             -> throwError (BadReceiver m (vacuous rt) loc)
    -- a stateful method must match the object's kind (register/counter/meter).
    requireKind want kind body
      | kind == want = body
      | otherwise    = throwError (BadStatefulMethod m kind loc)
    -- An object-method extern: resolve the receiver to its object id + declared
    -- extern type, hand the signature-resolved call to the arch.
    archMethod = do
      ctx <- ask
      case P4.locVal recv of
        P4.NameUsage (P4.NameRef False obj)
          | Just (ref, oi) <- resolveObject ctx obj ->
              resolveExtern (Just (odHead oi, ref, odTypeArgs oi)) m tys rawArgs loc >>= runExtern
        _ -> throwError (BadMember (P4.locVal recv))

--------------------------------------------------------------------------------
-- Architecture extern resolution (the shared, signature-driven half of S3)
--------------------------------------------------------------------------------

-- | Hand a signature-resolved extern call to its architecture, building the
-- annotated 'C.EArch' node from the arch's residual elaboration. An extern no
-- arch claims is a loud 'UnknownExtern'.
runExtern :: ArchElab x => ResolvedExtern x -> Elab (C.Expr x)
runExtern re = case archExtern re of
  Just build -> do node <- build; pure (mk (reLoc re) (reReturn re) (C.EArch node))
  Nothing    -> throwError (UnknownExtern (reMethod re))

-- | The shared, signature-driven resolution of an architecture extern call
-- (object method or free function). Looks up the overload set in 'GlobalEnv'
-- ('geExternTypes' / 'geExternFns'); an extern absent from the arch's header is
-- a loud 'UnknownExtern' (no fabrication). Selects the overload by arity,
-- reorders named arguments, binds the extern + method type parameters,
-- direction-aware checks/coerces the arguments, and grounds the return type from
-- the signature.
resolveExtern :: forall x. ArchElab x
  => Maybe (P4.Name, C.Ref, [OpenVType])      -- ^ receiver: head, resolved reference, instance type args ('Nothing' = free fn)
  -> P4.Name                                  -- ^ method / function name
  -> [ResolvedTy]                             -- ^ explicit method type arguments (resolved)
  -> [P4.Argument]                            -- ^ raw surface arguments
  -> P4.Location
  -> Elab (ResolvedExtern x)
resolveExtern recv method' explicitTargs rawArgs loc = do
  ge <- asks ctxEnv
  (hd, mObj, mName, extSub, cands) <- case recv of
    Just (h, ref, instTs) -> case Map.lookup h (geExternTypes ge) of
      Just et -> pure ( h, Just ref, Just (C.refName ref)
                      , Map.fromList (zip (map TyVar (etTypeParams et)) instTs)
                      , [ em | em <- etMethods et, emName em == method' ] )
      Nothing -> throwError (UnknownExtern method')
    Nothing -> case Map.lookup method' (geExternFns ge) of
      Just ms -> pure ("", Nothing, Nothing, Map.empty, ms)
      Nothing -> throwError (UnknownExtern method')
  (em, ordered) <- selectExternOverload loc method' cands rawArgs
  args0  <- mapM synth ordered
  -- Only value parameters take part in value-type unification/coercion; a block
  -- parameter (a packet_in / packet_out handle, §7.2.1) threads its argument
  -- through untouched and contributes no method-type-variable binding.
  let valueArgs = [ (p, a) | (p, a) <- zip (emParams em) args0, isValueParam p ]
  paramTys <- mapM (requireVal loc . substVar extSub . epType . fst) valueArgs
  argTys   <- mapM (externArgType . snd) valueArgs
  mSub   <- bindMethodTypeParams loc method' (emTypeParams em) paramTys argTys explicitTargs
  let sub = Map.union mSub extSub
  args'  <- zipWithM (processExternArg loc sub) (emParams em) args0
  rt     <- groundExprTy loc (substVar sub (emReturn em))
  pure ResolvedExtern { reHead = hd, reMethod = method', reObject = mObj, reObjName = mName
                      , reArgs = args', reReturn = rt, reLoc = loc }
  where
    isValueParam p = case epType p of RVal{} -> True; _ -> False
    -- the (open) value type of an already-synthesized extern argument
    externArgType :: C.Expr x -> Elab OpenVType
    externArgType a = case C.exprType a of
      TVal vt -> pure (vacuous vt)
      et      -> throwError (NotAValue (widenExprTy et) (C.exprLoc a))

-- | Pick the extern overload whose arity admits the supplied arguments, and
-- reorder named arguments against the candidates' signatures. Most externs have
-- one overload; @mark_to_drop@ / @Checksum.update@ have arity-distinguished pairs.
selectExternOverload :: P4.Location -> P4.Name -> [ExternMethod] -> [P4.Argument]
                     -> Elab (ExternMethod, [P4.Located P4.Expression])
selectExternOverload loc callee cands rawArgs = case cands of
  [] -> throwError (UnknownExtern callee)
  _  -> do
    ordered <- reorderNamedArgs callee
                 [ [ (epName p, epOptional p) | p <- emParams em ] | em <- cands ] rawArgs
    let n      = length ordered
        fits em = let ps = emParams em
                  in n >= length (filter (not . epOptional) ps) && n <= length ps
    case filter fits cands of
      (em : _) -> pure (em, ordered)
      []       -> throwError (ArityError callee loc)

-- | Bind an extern method's own type parameters: explicit @\<…\>@ arguments
-- override; otherwise unify the variable-bearing parameter types against the
-- synthesized argument types (untyped @int@ literals adapt; concrete params are
-- validated by coercion downstream, not over-constrained here).
bindMethodTypeParams :: P4.Location -> P4.Name -> [P4.Name] -> [OpenVType] -> [OpenVType]
                     -> [ResolvedTy] -> Elab (Map TyVar OpenVType)
bindMethodTypeParams loc callee tparams paramTys argTys explicit
  | not (null explicit) =
      if length explicit == length tparams
        then do vts <- mapM (requireVal loc) explicit
                pure (Map.fromList (zip (map TyVar tparams) vts))
        else throwError (ArgCountMismatch callee (length tparams) (length explicit))
  | null tparams = pure Map.empty
  | otherwise =
      let pairs = [ (pt, at) | (pt, at) <- zip paramTys argTys
                             , not (null (tyVars pt)), at /= TInteger ]
      in case unify (TTuple (map fst pairs)) (TTuple (map snd pairs)) of
           Right s              -> pure s
           Left (UMismatch a b) -> throwError (TypeMismatch a b loc)
           Left (UOccurs _ t)   -> throwError (Unsupported ("infinite type in extern call: " ++ show t))

-- | Process one extern argument by its parameter's direction: @in@/directionless
-- args are coerced to the (substituted, ground) parameter type; @out@/@inout@
-- args are l-values required to equal it (the type variable an out-param pins is
-- already bound from this l-value's type).
processExternArg :: P4.Location -> Map TyVar OpenVType -> ExternParam -> C.Expr x -> Elab (C.Expr x)
processExternArg loc sub p a = case substVar sub (epType p) of
  -- A block parameter (packet_in / packet_out handle): the argument is a handle
  -- node (e.g. 'C.EPacket'), threaded through untouched after a role/kind check.
  RBlk bt -> requireBlockArg bt >> pure a
  rty     -> do
    pvt <- ensureGround loc =<< requireVal loc rty
    case epDir p of
      Just P4.Out   -> lvalue pvt
      Just P4.InOut -> lvalue pvt
      _             -> coerceTo (TVal pvt) a
  where
    lvalue pvt = do
      requireLValue loc a
      av <- valTy loc a
      if av == pvt then pure a
      else throwError (TypeMismatch (vacuous av) (vacuous pvt) loc)
    requireBlockArg bt = case (bt, C.exprType a) of
      (BPacket want, TBlock (BPacket got)) | want == got -> pure ()
      (BPacket want, et)                                 -> throwError (PacketRoleMismatch want (widenExprTy et) loc)
      (_,            TBlock _)                            -> pure ()   -- other block handle args accepted structurally
      (_,            et)                                 -> throwError (NotABlock (widenExprTy et) loc)

-- | An assignable l-value: a runtime variable/parameter, or a field / stack
-- pseudo-field / index / slice selection rooted at one.
isLValue :: C.Expr x -> Bool
isLValue e = case C.eNode e of
  C.EName (C.BVar _) -> True
  C.EField b _       -> isLValue b
  C.EStackField _ b  -> isLValue b
  C.EIndex b _       -> isLValue b
  C.ESlice b _ _     -> isLValue b
  _                  -> False

requireLValue :: P4.Location -> C.Expr x -> Elab ()
requireLValue loc e
  | isLValue e = pure ()
  | otherwise  = throwError (NotAnLValue loc)

--------------------------------------------------------------------------------
-- Generic type-argument resolution (elaboration-time)
--------------------------------------------------------------------------------

-- | Resolve explicit @<…>@ type arguments to (open) 'ResolvedTy's.
resolveTargs :: P4.TypeArgumentList -> Elab [ResolvedTy]
resolveTargs targs = do
  sc <- asks ctxScope
  mapM (resolveType sc . P4.locVal) targs

-- | A method requiring an explicit type argument (lookahead, extract-skip):
-- exactly one is expected (these forms have no value argument to infer from).
onlyTarg :: P4.Location -> P4.Name -> [ResolvedTy] -> Elab ResolvedTy
onlyTarg _   _  [t] = pure t
onlyTarg loc nm _   = throwError (MissingTypeArg nm loc)

-- | As 'onlyTarg', grounded to a value type (extract-skip carries a ground @T@).
onlyTargVal :: P4.Location -> P4.Name -> [ResolvedTy] -> Elab ValType
onlyTargVal loc nm tys = do t <- onlyTarg loc nm tys; ensureGround loc =<< requireVal loc t

-- | Build the type substitution for a generic call: explicit arguments override;
-- otherwise infer by unifying each parameter type against the synthesized
-- argument type, skipping untyped-int-literal arguments (they adapt to σ).
inferSubst :: P4.Location -> [P4.Name] -> [OpenVType] -> [OpenVType] -> [ResolvedTy]
           -> Elab (Map TyVar OpenVType)
inferSubst loc tparams paramTys argTys explicit
  | not (null explicit) =
      if length explicit == length tparams
        then do vts <- mapM (requireVal loc) explicit
                pure (Map.fromList (zip (map TyVar tparams) vts))
        else throwError (ArgCountMismatch "<type arguments>" (length tparams) (length explicit))
  | otherwise =
      let pairs = [ (pt, at) | (pt, at) <- zip paramTys argTys, at /= TInteger ]
      in case unify (TTuple (map fst pairs)) (TTuple (map snd pairs)) of
           Right s              -> pure s
           Left (UMismatch a b) -> throwError (TypeMismatch a b loc)
           Left (UOccurs _ t)   -> throwError (Unsupported ("infinite type in generic call: " ++ show t))

--------------------------------------------------------------------------------
-- Small helpers
--------------------------------------------------------------------------------

-- | Pull the (located) expression out of each argument, in source order.
-- Named arguments need reordering against parameters, which a method/extern
-- position cannot see, so they are rejected rather than dropped.
argExprs :: [P4.Argument] -> Elab [P4.Located P4.Expression]
argExprs = mapM $ \case
  P4.Argument _ e        -> pure e
  P4.NamedArgument _ n _ -> throwError (NamedArgUnsupported n)

-- | Reorder an extern/method call's surface arguments to positional order
-- against the callee's overload signatures (each overload: parameter name +
-- whether @optional, in declaration order). An all-positional call passes
-- through unchanged (arity is dispatched downstream); a mix of positional and
-- named is 'MixedArgs'. For an all-named call (§6.7) the overload that /covers/
-- the supplied names — every required parameter present, every supplied name a
-- parameter of that overload — is selected (an exact name-set match breaks a
-- tie); its parameters are emitted in declaration order, dropping any omitted
-- @optional parameter. Shared by the core packet methods and the
-- extern-function fallback.
reorderNamedArgs :: P4.Name -> [[(P4.Name, Bool)]] -> [P4.Argument]
                 -> Elab [P4.Located P4.Expression]
reorderNamedArgs callee overloads args
  | all isPositional args  = pure (map argExpr args)
  | not (all isNamed args) = throwError (MixedArgs callee)
  | otherwise =
      let named    = [ (n, e) | P4.NamedArgument _ n e <- args ]
          supplied = map fst named
          allNames = concatMap (map fst) overloads
          covers ps = all (`elem` map fst ps) supplied
                   && all (\(n, opt) -> opt || n `elem` supplied) ps
          exact ps  = all (`elem` supplied) (map fst ps)   -- given 'covers' ⇒ name-set equality
          reorder ps = pure [ e | (n, _) <- ps, Just e <- [lookup n named] ]
          -- No single covering overload: a supplied name that is no parameter at
          -- all is 'UnknownArgName'; otherwise a required parameter is missing.
          noMatch = case filter (`notElem` allNames) supplied of
            (u : _) -> throwError (UnknownArgName callee u)
            []      -> throwError (MissingArg callee
              (case [ n | ps <- overloads, all (`elem` map fst ps) supplied
                        , (n, opt) <- ps, not opt, n `notElem` supplied ] of
                 (n : _) -> n
                 []      -> callee))
      in case firstDuplicate supplied of
           Just d  -> throwError (DuplicateArgName callee d)
           Nothing -> case filter covers overloads of
             [ps]  -> reorder ps
             []    -> noMatch
             multi -> case filter exact multi of { [ps] -> reorder ps; _ -> noMatch }
  where
    isPositional (P4.Argument _ _)   = True
    isPositional _                   = False
    isNamed (P4.NamedArgument _ _ _) = True
    isNamed _                        = False
    argExpr (P4.Argument _ e)        = e
    argExpr (P4.NamedArgument _ _ e) = e

-- | Resolve a call's surface arguments into positional order against the
-- callee's parameters. P4 requires arguments to be either all positional or all
-- named (no mixing). Named arguments are reordered to match the parameter list;
-- omitted parameters (trailing positional, or any named) are filled from their
-- default value when one exists (§6.8), else 'MissingArg'. Shared by
-- user-function/action calls ('fun') and control/parser apply ('SControlApply').
resolveArgs :: P4.Name -> [Param] -> [P4.Argument] -> Elab [P4.Located P4.Expression]
resolveArgs callee params args
  | all isPositional args = fillPositional callee params (map argExpr args)
  | all isNamed args      = resolveNamed
  | otherwise             = throwError (MixedArgs callee)
  where
    isPositional (P4.Argument _ _)   = True
    isPositional _                   = False
    isNamed (P4.NamedArgument _ _ _) = True
    isNamed _                        = False
    named = [ (n, e) | P4.NamedArgument _ n e <- args ]
    argExpr (P4.Argument _ e)        = e
    argExpr (P4.NamedArgument _ _ e) = e
    -- Named call: every name must be unique and must match a parameter. An
    -- omitted parameter falls back to its default (§6.8); an omitted @optional
    -- parameter (§6.8.1) is dropped (the architecture supplies the elided
    -- argument). A dropped optional must be trailing — a present argument after
    -- it would need name-keyed constructor IR (deferred-but-planned, loud).
    resolveNamed =
      let names      = map fst named
          paramNames = map pName params
      in case firstDuplicate names of
           Just d  -> throwError (DuplicateArgName callee d)
           Nothing -> case filter (`notElem` paramNames) names of
             (x:_) -> throwError (UnknownArgName callee x)
             []    -> do slots <- mapM bindSlot params
                         ensureTrailingDrops slots
                         pure [ e | Just e <- slots ]
      where
        bindSlot p = case lookup (pName p) named of
          Just e                       -> pure (Just e)
          Nothing | Just d <- pDefault p -> pure (Just d)
                  | pOptional p          -> pure Nothing
                  | otherwise            -> throwError (MissingArg callee (pName p))
        ensureTrailingDrops slots = case dropWhile isPresent slots of
          (_ : rest) | any isPresent rest -> throwError (OptionalArgNonTrailing callee)
          _                               -> pure ()
        isPresent = \case Just _ -> True; Nothing -> False

-- | Positional binding: the first @n@ parameters take the supplied arguments.
-- Any remaining parameters must be omittable: a parameter with a default value
-- is filled (§6.8); a trailing run of @optional parameters (§6.8.1) is dropped
-- (the architecture supplies the elided argument). An @optional parameter that
-- is not in that trailing run (a non-optional or defaulted parameter follows it)
-- can only be omitted via named arguments per §6.8.1 — flagged loud, never
-- silently misaligned.
fillPositional :: P4.Name -> [Param] -> [P4.Located P4.Expression]
               -> Elab [P4.Located P4.Expression]
fillPositional callee params provided
  | n > k     = throwError (ArgCountMismatch callee k n)
  | otherwise = do defs <- mapM need toFill
                   pure (provided ++ defs)
  where
    n       = length provided
    k       = length params
    omitted = drop n params
    nDrop   = length (takeWhile pOptional (reverse omitted))   -- the trailing @optional run
    toFill  = take (length omitted - nDrop) omitted
    need p
      | pOptional p          = throwError (OptionalArgNonTrailing callee)
      | Just d <- pDefault p = pure d
      | otherwise            = throwError (MissingArg callee (pName p))

-- | The first element that appears more than once (left to right), if any.
firstDuplicate :: Eq a => [a] -> Maybe a
firstDuplicate = go []
  where
    go _    []                     = Nothing
    go seen (x : xs) | x `elem` seen = Just x
                     | otherwise     = go (x : seen) xs

-- | An untyped integer literal (possibly under unary +/-): its value.
untypedLit :: P4.Expression -> Maybe Integer
untypedLit (P4.Literal (P4.VInt il)) | P4.p4IntWidth il == Nothing = Just (P4.p4IntValue il)
untypedLit (P4.UnaryOperation P4.Uplus  (P4.Located _ e)) = untypedLit e
untypedLit (P4.UnaryOperation P4.Uminus (P4.Located _ e)) = negate <$> untypedLit e
untypedLit _ = Nothing

isDontCare :: P4.Located P4.Expression -> Bool
isDontCare le = case P4.locVal le of P4.DontCare -> True; _ -> False

stackField :: P4.Name -> Maybe C.StackField
stackField = \case
  "next" -> Just C.SFNext; "last" -> Just C.SFLast
  "size" -> Just C.SFSize; "lastIndex" -> Just C.SFLastIndex
  _ -> Nothing

stackFieldType :: VType v -> C.StackField -> VType v
stackFieldType elemT = \case
  C.SFNext -> elemT; C.SFLast -> elemT
  C.SFSize -> TBits 32; C.SFLastIndex -> TBits 32   -- .size / .lastIndex : bit<32> (§8.18)

-- | Dotted path of a (located) name/member chain (for stateful-object resolution).
path :: P4.Located P4.Expression -> Maybe P4.Name
path le = case P4.locVal le of
  P4.NameUsage (P4.NameRef False n) -> Just n
  P4.BinaryOperation P4.Member b r
    | P4.NameUsage (P4.NameRef False f) <- P4.locVal r -> (\p -> p ++ "." ++ f) <$> path b
  _ -> Nothing

--------------------------------------------------------------------------------
-- Checksum / hash data: explicit header-validity gating (Option B)
--------------------------------------------------------------------------------

-- | Make the header-validity gating of a checksum\/hash @data@ argument
-- explicit in the IR: each @header.field@ leaf becomes
-- @header.isValid() ? header.field : 0@. This is the elaboration-time analogue
-- of the AST interpreter's eval-time, expression-structural
-- @P4semantics.Arch.V1Model.serializeChecksumExpr@ (which gates invalid-header
-- field bits to zero). Pushing it into the IR keeps the evaluator a uniform
-- value-level serialize (no checksum-specific structural dispatch), and any
-- Core consumer inherits the gating.
--
-- It mirrors @serializeChecksumExpr@'s cases: fold into tuples, gate
-- header-member leaves, and leave struct members \/ other forms untouched (those
-- are serialized as-is). The else-branch zero takes the gated field's type — a
-- serializable enum uses its underlying bit type, since the field value is the
-- underlying bits. Field types with no scalar serialization fail loud (no
-- fabrication), matching the elaborator's @NotYetImplemented@ discipline.
--
-- Architecture-independent (header validity is a core.p4 concept), so every
-- arch's checksum\/hash elaboration can share it.
gateChecksumData :: forall x. C.Expr x -> Elab (C.Expr x)
gateChecksumData e@(C.Expr ann node) = case node of
  C.ETuple es -> C.Expr ann . C.ETuple <$> traverse gateChecksumData es
  C.EField base _ | TVal THeader{} <- C.exprType base -> do
    vt <- valTy (C.exprLoc e) e
    z  <- gateZero vt (C.exprLoc e)
    let validAnn = C.Ann (TVal TBool) (C.exprLoc e)
    pure (C.Expr ann (C.ETernary (C.Expr validAnn (C.EIsValid base)) e z))
  _ -> pure e
  where
    gateZero :: ValType -> P4.Location -> Elab (C.Expr x)
    gateZero t loc = case t of
      TBits _                      -> pure (C.Expr (C.Ann (TVal t) loc) (C.ELit (C.LInt 0)))
      TInt _                       -> pure (C.Expr (C.Ann (TVal t) loc) (C.ELit (C.LInt 0)))
      TBool                        -> pure (C.Expr (C.Ann (TVal TBool) loc) (C.ELit (C.LBool False)))
      TEnum _ _ (Just u@(TBits _)) -> pure (C.Expr (C.Ann (TVal u) loc) (C.ELit (C.LInt 0)))
      TEnum _ _ (Just u@(TInt _))  -> pure (C.Expr (C.Ann (TVal u) loc) (C.ELit (C.LInt 0)))
      _ -> throwError (NotYetImplemented ("checksum/hash data field of unsupported type " ++ show t) loc)
