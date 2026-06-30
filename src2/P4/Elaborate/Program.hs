{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/ElaborateProgram.hs.
--
-- The **program / declaration / parser elaborator**: the top of the elaboration
-- pass. It turns a surface 'Ast.Program' into a typed, resolved, desugared Core
-- 'Decl.Program', delegating expression work to "Elaborate"
-- ('synth'/'check') and statement work to "Elaborate.Stmt"
-- ('elabBlock'/'elabBlockCtx'), and reading the global typing environment Γ that
-- "Elaborate.Decl" builds ('buildEnv'/'envToCtx').
--
-- Structure of the pass:
--   * 'buildEnv' first collects all global facts (named types, function/action
--     signatures, control/parser apply params, register/counter/meter schemas,
--     instantiated-object types, errors, enum members, table apply-result
--     structs). Nested control/parser members are already flattened into Γ
--     there, so a control body can resolve its local tables/actions/instances.
--   * 'elabProgram' then walks the top-level declarations, producing one Core
--     'Decl.Decl' per runtime declaration. Pure compile-time declarations
--     (types, errors) produce nothing — they live entirely in Γ / 'Type'.
--   * Control/parser bodies thread Γ left-to-right through their local
--     declarations ('threadMembers'); locals that introduce names (consts, vars,
--     value sets) extend Γ for later members and for the apply body / states.
--
-- GENERICS: a generic function's body is checked once with its type parameters
-- bound as opaque 'TTypeName's ('withTypeParamsIf' rebinds 'ctxTypeRef' over the
-- global 'TypeScope' with those parameters in scope), per typing-rules.md.
module Elaborate.Program
  ( elabProgram
  ) where

import           Control.Monad (foldM, zipWithM, when)
import           Control.Monad.State (StateT, runStateT, get, put)
import           Data.Data (Data)
import           Data.Generics (everywhereM, mkM)
import           Data.List (find)
import           Data.Maybe (isJust, listToMaybe)
import           Data.Proxy (Proxy(..))
import           Data.Void (absurd, vacuous)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Surface.Ast as P4
import qualified Core as C
import qualified Core as D
import           Elaborate
  ( Ctx(..), GlobalEnv(..), Param(..), ScopeEntry(..), TypeError(..), ArchElab, archNativeSelectRange
  , synth, check, checkParam, keyMatchType, resolveArgs, lookupNameRef
  , resolveObject, resolveCallable, resolveValueSet
  , BindingTime(..), Elab, ElabBase, warn, ElabWarning(..)
  , checkBlockType, mangleFun, ElabOut(..), FunInst
  , elabCtorArgs
  , ctkInt, requireCtk, foldCT, requireVal, ensureGround, groundExprTy )
import           Control.Monad.Reader (local, lift, runReaderT)
import           Control.Monad.Except (throwError)
import           Control.Monad.Writer (listen)
import           Foundation.Type (VType(..), BType(..), TArg(..), ValType, OpenVType, ResolvedTy(..), ExprTy(..), TyVar(..), ObjectAnnotations(..))
import           Runtime.Env (isNoActionName)
import           Runtime.Target (TargetModel, asProfile, tmArch, tpMatchKinds)
import           Elaborate.Stmt (elabBlock, elabBlockCtx, bindVar)
import           Elaborate.Decl
  ( GlobalEnv(..), ObjectDescriptor(..), TypeScope(..), buildEnv, blockEnvFor, ctxOfEnv, resolveType, ctxScope, withParams
  , bindTypeParams, readParamOptional, readObjectAnnotations )
import           Elaborate.CompileTime (integerOfValue)

-- | Run an 'ask'-based elaborator action (synth/check) under an explicitly
-- threaded 'Ctx'.
inCtx :: Ctx -> Elab a -> Elab a
inCtx c = local (const c)

-- | Push a fresh innermost variable scope.
pushScope :: Ctx -> Ctx
pushScope ctx = ctx { ctxVarScopes = Map.empty : ctxVarScopes ctx }

-- | The value type of an elaborated key/scrutinee column (must be a value).
colTy :: C.Expr x -> Elab ValType
colTy e = case C.exprType e of
  TVal vt -> pure vt
  _       -> throwError (Unsupported "key/select column is not a value type")

--------------------------------------------------------------------------------
-- Entry point
--------------------------------------------------------------------------------

-- | Elaborate a whole surface program into the typed Core program, also
-- returning the 'GlobalEnv'. The @binders@ are the verification @forall@ binders,
-- keyed by snapshot name; their resolved types seed 'GlobalEnv.geSnapSeeds'.
elabProgram :: forall x. ArchElab x
            => TargetModel -> [(P4.Name, P4.TypeRef)] -> P4.Program -> ElabBase (GlobalEnv, D.Program x)
elabProgram tm binders prog@(P4.Program arch tgt decls) = do
  ge0   <- buildEnv @x prog
  seeds <- Map.fromList <$> traverse (resolveBinder ge0) binders
  let ge = ge0 { geSnapSeeds = seeds }
  -- The decl elaboration is 'Elab' (it threads a 'Ctx'); it builds its own
  -- context per declaration ('ctxOfEnv'), so discharge the reader with that ctx.
  -- 'listen' captures the generic-function instantiations recorded at call sites
  -- (S4c); the worklist then specializes them to a fixpoint.
  (ds, out) <- listen (runReaderT (concat <$> mapM (elabTopDecl tm ge) decls) (ctxOfEnv ge tm))
  let genMap = Map.fromList
        [ (n, ld)
        | ld@(P4.Located _ (P4.FunctionDeclaration _ _ n tps _ _)) <- decls, not (null tps) ]
  specs <- specializeFix tm ge genMap (eoInst out)
  pure (ge, D.Program arch tgt (ds ++ specs))
  where
    resolveBinder ge0 (n, tr) = do
      rt <- resolveType (baseScope ge0) tr
      case rt of
        RVal (TBits w) -> pure (n, TBits w)
        RVal TBool     -> pure (n, TBool)
        _              -> throwError (Unsupported ("forall binder '" ++ n ++ "' must be bool or bit<W>"))

-- | A top-level declaration -> zero or one Core declarations. Controls and
-- parsers are handled specially (they introduce their own scopes); everything
-- else goes through the shared member elaborator with the global Γ.
elabTopDecl :: forall x. ArchElab x => TargetModel -> GlobalEnv -> P4.Located P4.Declaration -> Elab [D.Decl x]
elabTopDecl tm ge ld@(P4.Located loc d) = case d of
  P4.ControlDeclaration ctd ctorPs locals body ->
    (\c -> [D.DControl c]) <$> elabControl tm ge loc ctd ctorPs locals body
  P4.ParserDeclaration ptd ctorPs locals states ->
    (\p -> [D.DParser p]) <$> elabParser tm ge loc ptd ctorPs locals states
  _ -> do
    (mDecl, _) <- elabMember ge (ctxOfEnv ge tm) ld
    pure (maybe [] (: []) mDecl)

--------------------------------------------------------------------------------
-- Shared member elaboration (top-level non-block decls; control/parser locals;
-- object-initializer members). Threads Γ: name-introducing members extend it.
--------------------------------------------------------------------------------

elabMember :: ArchElab x
           => GlobalEnv -> Ctx -> P4.Located P4.Declaration
           -> Elab (Maybe (D.Decl x), Ctx)
elabMember ge ctx (P4.Located loc d) = case d of
  P4.ActionDeclaration anns n ps body -> do
    a <- elabAction ctx loc (readObjectAnnotations anns) n ps body
    pure (Just (D.DAction a), ctx)

  P4.TableDeclaration anns n keys actions entriesList inits -> do
    t <- elabTable ctx loc (readObjectAnnotations anns) n keys actions entriesList inits
    pure (Just (D.DTable t), ctx)

  P4.Instantiation anns tr args n mInit -> do
    inst <- elabInstance ge ctx loc (readObjectAnnotations anns) tr args n mInit
    pure (Just (D.DInstance inst), ctx)

  P4.FunctionDeclaration _ retTr n tps ps body
    | null tps -> do
        fn <- elabFunctionWith ctx loc retTr n tps ps body
        pure (Just (D.DFunction fn), ctx)
    | otherwise -> do
        -- §8.24 abstract check: type-check the generic body once with its type
        -- parameters bound OPEN ('withTypeParamsIf' → 'TVar'), emitting no Core.
        -- The monomorphic specializations are produced per call site by the
        -- 'elabProgram' worklist (S4c); a generic function emits no 'DFunction'.
        let ctxT = withTypeParamsIf tps ctx
        _    <- resolveType (ctxScope ctxT) (P4.locVal retTr)
        ctxB <- withParams (pushScope ctxT) Ctk ps
        checkBlockType ctxB (blockDecls body)
        pure (Nothing, ctx)

  P4.ConstantDeclaration _ tr n initE -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt <- ensureGround loc =<< requireVal loc rt
    e  <- inCtx ctx (check (TVal vt) initE)
    pure (Just (D.DConst loc n vt e), bindVar ctx n (C.BConst n) rt LocalCtk)

  P4.VariableDeclaration _ tr n mInit -> do
    rt <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt <- ensureGround loc =<< requireVal loc rt
    mi <- traverse (inCtx ctx . check (TVal vt)) mInit
    pure (Just (D.DVar loc n vt mi), bindVar ctx n (C.BVar n) rt Dynamic)

  P4.ValueSetDeclaration anns tr sizeE n -> do
    rt   <- resolveType (ctxScope ctx) (P4.locVal tr)
    vt   <- ensureGround loc =<< requireVal loc rt
    sz   <- ctkInt ctx (P4.locVal sizeE)
    cols <- valueSetSchema ctx ge vt
    let cp = C.resolveCPName (readObjectAnnotations anns) n
    pure (Just (D.DValueSet loc n cp cols sz), bindVar ctx n (C.BVar n) (RBlk (BSet (fmap absurd vt))) Dynamic)

  P4.Declaration_TypeDeclaration (P4.PackageTypeDeclaration _ n tps ps) -> do
    -- A package has no runtime body; it survives into Core as a structural
    -- 'D.Package' (no @x@). A generic package's ctor params are open block types
    -- (e.g. @Pipeline<IH,IM,EH,EM>@) whose type variables are only fixed at
    -- instantiation; they cannot be grounded here. The package's instantiation
    -- signature lives in 'gePackageSig' (arity/ordering); the structural
    -- 'D.Package' is consumed by the instance graph by name only, so a generic
    -- package carries no grounded ctor params.
    cps <- if null tps then cParams (withTypeParamsIf tps ctx) ps else pure []
    pure (Just (D.DPackage (D.Package n tps cps loc)), ctx)
  P4.Declaration_TypeDeclaration _ -> pure (Nothing, ctx)  -- resolved into Γ / Type
  P4.ErrorDeclaration _            -> pure (Nothing, ctx)  -- resolved into Γ
  P4.MatchKindDeclaration _        -> pure (Nothing, ctx)  -- match-kind semantics are arch-provided
  P4.LiftStatement _               -> pure (Nothing, ctx)  -- not a declaration-level member

  -- Extern declarations have no runtime body; their signatures live in the
  -- 'GlobalEnv' (geExternTypes/geExternFns), so they produce no Core 'Decl'.
  P4.ExternObjectDeclaration{}     -> pure (Nothing, ctx)
  P4.ExternFunctionDeclaration{}   -> pure (Nothing, ctx)
  P4.ExternForwardDeclaration{}    -> pure (Nothing, ctx)

  P4.ControlDeclaration{} -> throwError (Unsupported "nested control declaration")
  P4.ParserDeclaration{}  -> throwError (Unsupported "nested parser declaration")

-- | Thread Γ through a list of members, collecting the elaborated declarations.
threadMembers :: ArchElab x
              => GlobalEnv -> Ctx -> [P4.Located P4.Declaration]
              -> Elab (Ctx, [D.Decl x])
threadMembers _  ctx []       = pure (ctx, [])
threadMembers ge ctx (m : ms) = do
  (mDecl, ctx')  <- elabMember ge ctx m
  (ctx'', rest)  <- threadMembers ge ctx' ms
  pure (ctx'', maybe rest (: rest) mDecl)

--------------------------------------------------------------------------------
-- Controls & parsers
--------------------------------------------------------------------------------

elabControl :: forall x. ArchElab x
            => TargetModel -> GlobalEnv -> P4.Location -> P4.ControlTypeDeclaration
            -> [P4.Located P4.Parameter] -> [P4.Located P4.Declaration]
            -> P4.BlockStatement -> Elab (D.Control x)
elabControl tm ge loc (P4.ControlTypeDeclaration _ name tps params) ctorPs locals body = do
  let ctx0 = pushScope (withTypeParamsIf tps (ctxOfEnv ge tm))
  ctxC               <- withParams ctx0 Ctk (ctorPs ++ params)
  ctorCps            <- cParams ctxC ctorPs
  paramCps           <- cParams ctxC params
  -- §sec-direct-invocation: rewrite each `T.apply(...)` on a control/parser TYPE
  -- head into a per-site synthetic local instance + a receiver pointing at it,
  -- before the block symbol table is built, so the synthetics are ordinary
  -- locals from here on.
  let localInsts = Set.fromList [ n | P4.Instantiation _ _ _ n _ <- map P4.locVal locals ]
  (synth, body')      <- desugarDirectInvocations ge localInsts body
  let locals'         = locals ++ synth
  -- Predeclaration prepass (faults 3/7): build the block's symbol table from its
  -- surface locals and install it as 'ctxBlock' BEFORE members/initializers are
  -- elaborated, so the scoped resolvers see block-locals as the 'Generative' tier
  -- (and forward references within the block resolve).
  blk                <- blockEnvFor ge (ctxScope ctxC) (map P4.locVal locals')
  let ctxB            = ctxC { ctxBlock = blk }
  (ctxAfter, localDs) <- threadMembers ge ctxB locals'
  apply'             <- elabBlock ctxAfter (blockDecls body')
  pure D.Control
    { D.ctrlName = name, D.ctrlTypeParams = tps
    , D.ctrlCtorParams = ctorCps, D.ctrlParams = paramCps
    , D.ctrlLocals = localDs, D.ctrlApply = apply', D.ctrlLoc = loc }

elabParser :: forall x. ArchElab x
           => TargetModel -> GlobalEnv -> P4.Location -> P4.ParserTypeDeclaration
           -> [P4.Located P4.Parameter] -> [P4.Located P4.Declaration]
           -> [P4.ParserState] -> Elab (D.ParserDef x)
elabParser tm ge loc (P4.ParserTypeDeclaration _annots name tps params) ctorPs locals states = do
  let ctx0 = pushScope (withTypeParamsIf tps (ctxOfEnv ge tm))
  ctxP               <- withParams ctx0 Ctk (ctorPs ++ params)
  ctorCps            <- cParams ctxP ctorPs
  paramCps           <- cParams ctxP params
  let localInsts = Set.fromList [ n | P4.Instantiation _ _ _ n _ <- map P4.locVal locals ]
  (synth, states0)    <- desugarDirectInvocations ge localInsts states
  let locals'         = locals ++ synth
  blk                <- blockEnvFor ge (ctxScope ctxP) (map P4.locVal locals')
  let ctxB            = ctxP { ctxBlock = blk }
  (ctxAfter, localDs) <- threadMembers ge ctxB locals'
  states'            <- mapM (elabState ctxAfter) states0
  pure D.ParserDef
    { D.prsName = name, D.prsTypeParams = tps
    , D.prsCtorParams = ctorCps, D.prsParams = paramCps
    , D.prsLocals = localDs, D.prsStates = states', D.prsLoc = loc }

-- | §sec-direct-invocation desugaring: a surface-to-surface rewrite over a
-- control/parser body that turns each @T.apply(...)@ on a control/parser TYPE
-- head into (1) a per-occurrence synthetic local instance @\@name("T") T() Tdi;@
-- and (2) a rewrite of that exact receiver to the fresh binder. Returns the
-- synthetic instances (in source order) and the rewritten body. Per the P4 spec
-- repeated direct invocation in one scope yields DISTINCT instances sharing only
-- the control name @T@, so binders are per-site fresh (a @\$@ marker no source
-- identifier can contain) and never coalesced; the illegal case (a controllable
-- @T@ invoked twice) is caught by the control-name uniqueness check after
-- monomorphization, not by collapsing instances here.
desugarDirectInvocations
  :: forall b. Data b
  => GlobalEnv -> Set.Set P4.Name -> b -> Elab ([P4.Located P4.Declaration], b)
desugarDirectInvocations ge localInsts body =
  (\(body', synth) -> (synth, body')) <$> runStateT (everywhereM (mkM rewriteSite) body) []
  where
    -- A receiver names a direct invocation iff it is a control/parser TYPE head
    -- not shadowed by an in-scope instance binding (block-local or top-level);
    -- 'resolveApply' gives those instances precedence, so a `T.apply` where an
    -- instance `T` is in scope must resolve to the instance and stay untouched.
    directApplicable :: P4.Name -> Bool
    directApplicable t =
         Map.member t (geApplyTypes ge)
      && not (t `Set.member` localInsts)
      && not (Map.member t (geApply ge))

    -- The directly-invoked type and the type ref to instantiate it by: a plain
    -- receiver gives an unspecialized 'TypeName'; a 'SpecializedName' (a generic
    -- direct invocation @T<targs>.apply@) carries its type arguments into a
    -- 'SpecializedType', so the synthetic instance has the full type identity.
    directReceiver :: P4.Expression -> Maybe (P4.Name, P4.TypeRef)
    directReceiver = \case
      P4.NameUsage (P4.NameRef False t)          -> Just (t, P4.TypeName (P4.NameRef False t))
      P4.SpecializedName (P4.NameRef False t) tas -> Just (t, P4.SpecializedType (P4.NameRef False t) tas)
      _                                          -> Nothing

    rewriteSite :: P4.Located P4.Expression
                -> StateT [P4.Located P4.Declaration] Elab (P4.Located P4.Expression)
    rewriteSite (P4.Located loc (P4.Call callee targs args))
      | P4.BinaryOperation P4.Member instE mE   <- P4.locVal callee
      , P4.NameUsage (P4.NameRef False "apply")  <- P4.locVal mE
      , Just (t, tref0)                          <- directReceiver (P4.locVal instE)
      , directApplicable t = do
          synth <- get
          let binder  = t ++ "$di" ++ show (length synth)        -- per-site, collision-proof
              tref    = P4.Located (P4.locPos instE) tref0
              inst    = P4.Located loc (P4.Instantiation [P4.AnnName t] tref [] binder Nothing)
              callee' = P4.Located (P4.locPos callee)
                          (P4.BinaryOperation P4.Member
                             (P4.Located (P4.locPos instE) (P4.NameUsage (P4.NameRef False binder)))
                             mE)
          put (synth ++ [inst])
          pure (P4.Located loc (P4.Call callee' targs args))      -- apply's own targs kept here
    rewriteSite e = pure e

-- | A parser state: elaborate its statement block (threading Γ so the
-- transition can see state-local bindings), then its terminating transition.
elabState :: ArchElab x => Ctx -> P4.ParserState -> Elab (D.PState x)
elabState ctx (P4.ParserState _ sloc name pstmts trans) = do
  (ctxAfter, block') <- elabBlockCtx (pushScope ctx) (map parserStmtToDecl pstmts)
  trans'             <- elabTransition ctxAfter trans
  pure (D.PState name block' trans' sloc)

-- | Parser statements are a mix of statements and local declarations; normalize
-- them to the located-declaration form 'elabBlockCtx' consumes.
parserStmtToDecl :: P4.ParserStatement -> P4.Located P4.Declaration
parserStmtToDecl = \case
  P4.ParserStatement ls         -> P4.Located (P4.locPos ls) (P4.LiftStatement ls)
  P4.DeclarationInsideParser ld -> ld

elabTransition :: ArchElab x => Ctx -> P4.TransitionStatement -> Elab (D.Transition x)
elabTransition _   P4.EmptyTransition            = pure D.TNone
elabTransition _   (P4.SingleTransition _ n)     = pure (D.TDirect n)
elabTransition ctx (P4.SelectTransition _ es cs) = do
  es'  <- mapM (inCtx ctx . synth) es
  cols <- mapM colTy es'
  cs'  <- mapM (elabSelectCase ctx cols) cs
  pure (D.TSelect es' cs')

elabSelectCase :: forall x. ArchElab x => Ctx -> [ValType] -> P4.ParserSelectCase -> Elab (D.SelectCase x)
elabSelectCase ctx tys (loc, keys, next) = do
  -- §18.2: a target without native runtime range/mask select matching requires
  -- the range/mask keyset sub-expressions to be compile-time known; on a native
  -- target we still /fold/ them so a statically empty range can be flagged.
  let native    = archNativeSelectRange (Proxy :: Proxy x)
      bound le  = (if native then fmap snd . foldCT ctx else requireCtk ctx) (P4.locVal le)
      ctkKeyset le = case P4.locVal le of
        P4.Range lo hi -> do
          mlo <- bound lo
          mhi <- bound hi
          case (mlo >>= integerOfValue, mhi >>= integerOfValue) of
            (Just l, Just h) | h < l -> warn (EmptyKeysetRange loc)
            _                        -> pure ()
        P4.Mask v m    -> bound v *> bound m *> pure ()
        _              -> pure ()
  mapM_ ctkKeyset keys
  -- §13.6: one keyset pattern per select column (each elaborated at that
  -- column's match type); a whole-keyset 'default'/'_' covers every column.
  keys' <- elabKeyset ctx loc tys keys
  pure (D.SelectCase keys' next)

-- | Elaborate one @simpleKeysetExpression@ (§13.6 / §13.2.1.3) against one key
-- column whose match type ('keyMatchType') is already reduced.
elabPattern :: ArchElab x => Ctx -> ValType -> P4.Located P4.Expression -> Elab (C.KeysetPattern x)
elabPattern ctx t lk@(P4.Located _ k) = case k of
  P4.Mask v m    -> C.KMask  <$> inCtx ctx (check (TVal t) v)  <*> inCtx ctx (check (TVal t) m)
  P4.Range lo hi -> C.KRange <$> inCtx ctx (check (TVal t) lo) <*> inCtx ctx (check (TVal t) hi)
  P4.Default     -> pure C.KDefault
  P4.DontCare    -> pure C.KDontCare
  -- A bare name bound at set type (a @value_set@, §13.6) is a control-plane set
  -- reference, matched by membership at runtime — not a value of the column type.
  P4.NameUsage (P4.NameRef _ vsName)
    | Just (ref, _) <- resolveValueSet ctx vsName -> pure (C.KSetRef ref)
  _              -> C.KValue <$> inCtx ctx (check (TVal t) lk)

-- | Elaborate a per-column list of simple keysets against the column types.
elabKeyset :: ArchElab x => Ctx -> P4.Location -> [ValType] -> [P4.Located P4.Expression] -> Elab [C.KeysetPattern x]
elabKeyset ctx loc tys keys
  | length keys == length tys              = zipWithM (\t -> elabPattern ctx (keyMatchType t)) tys keys
  | [k] <- keys, P4.Default  <- P4.locVal k = pure (C.KDefault  <$ tys)
  | [k] <- keys, P4.DontCare <- P4.locVal k = pure (C.KDontCare <$ tys)
  -- §13.6: a lone @value_set@ reference is the whole keyset — a single set over
  -- the column tuple, not a per-column pattern, so it is exempt from arity match.
  | [P4.Located _ (P4.NameUsage (P4.NameRef _ vsName))] <- keys
  , Just (ref, _) <- resolveValueSet ctx vsName = pure [C.KSetRef ref]
  | otherwise                              = throwError (KeysetArity loc (length tys) (length keys))

--------------------------------------------------------------------------------
-- Actions, functions
--------------------------------------------------------------------------------

elabAction :: ArchElab x
           => Ctx -> P4.Location -> ObjectAnnotations -> P4.Name -> [P4.Located P4.Parameter]
           -> P4.BlockStatement -> Elab (D.Action x)
elabAction ctx loc anns n params body = do
  let ctx0 = pushScope ctx
  ctxA  <- withParams ctx0 Dynamic params
  body' <- elabBlock ctxA (blockDecls body)
  cps   <- cParams ctx params
  pure (D.Action n (C.resolveCPName anns n) cps body' loc)

-- | Elaborate a function body. The caller is responsible for having bound the
-- function's type parameters into @ctx@ (via 'withTypeParamsIf') when generic.
elabFunctionWith :: ArchElab x
                 => Ctx -> P4.Location -> P4.Located P4.TypeRef -> P4.Name -> [P4.Name]
                 -> [P4.Located P4.Parameter] -> P4.BlockStatement
                 -> Elab (D.Function x)
elabFunctionWith ctx loc retTr n tps params body = do
  let ctx0 = pushScope ctx
  ctxF  <- withParams ctx0 Ctk params
  rt    <- groundExprTy loc =<< resolveType (ctxScope ctx) (P4.locVal retTr)
  body' <- elabBlock ctxF (blockDecls body)
  cps   <- cParams ctx params
  pure (D.Function n tps cps rt body' loc)

--------------------------------------------------------------------------------
-- Generic-function monomorphization (S4c)
--------------------------------------------------------------------------------

-- | Specialize every required generic-function instantiation to a fixpoint.
-- Each instantiation @(f, ground targs)@ re-elaborates @f@'s surface body with
-- its type parameters bound to the concrete arguments (so the existing
-- 'elabFunctionWith' grounds cleanly), naming it 'mangleFun'@ f targs@. A
-- specialization may itself demand further instantiations (transitive
-- generics), captured via 'listen' and folded into the worklist. The size cap
-- turns non-terminating (polymorphically recursive) monomorphization into a loud
-- error rather than a hang.
specializeFix :: forall x. ArchElab x
              => TargetModel -> GlobalEnv -> Map.Map P4.Name (P4.Located P4.Declaration)
              -> Set.Set FunInst -> ElabBase [D.Decl x]
specializeFix tm ge genMap = go Set.empty []
  where
    go :: Set.Set FunInst -> [D.Decl x] -> Set.Set FunInst -> ElabBase [D.Decl x]
    go done acc pending = case Set.lookupMin (pending `Set.difference` done) of
      Nothing -> pure (reverse acc)
      Just inst@(f, targs)
        | Set.size done >= 100000 ->
            throwError (Unsupported "monomorphization did not terminate (polymorphic recursion?)")
        | otherwise -> do
            (decl, out) <- listen (runReaderT (specializeOne tm ge genMap f targs) (ctxOfEnv ge tm))
            go (Set.insert inst done) (decl : acc) (pending <> eoInst out)

-- | Re-elaborate one generic function at concrete type arguments into a ground,
-- mangled 'D.DFunction'.
specializeOne :: ArchElab x
              => TargetModel -> GlobalEnv -> Map.Map P4.Name (P4.Located P4.Declaration)
              -> P4.Name -> [ValType] -> Elab (D.Decl x)
specializeOne tm ge genMap f targs = case Map.lookup f genMap of
  Just (P4.Located loc (P4.FunctionDeclaration _ retTr _ tps ps body)) ->
    D.DFunction <$> elabFunctionWith (withConcreteTypeParams (zip tps targs) (ctxOfEnv ge tm))
                                     loc retTr (mangleFun f targs) [] ps body
  _ -> throwError (Unsupported ("monomorphize: no generic-function source for '" ++ f ++ "'"))

-- | Bind type parameters to concrete ground value types (used when specializing
-- a generic function body): the body then grounds through 'elabFunctionWith'.
withConcreteTypeParams :: [(P4.Name, ValType)] -> Ctx -> Ctx
withConcreteTypeParams [] ctx = ctx
withConcreteTypeParams bs ctx =
  let ge = ctxEnv ctx
      m  = Map.fromList [ (p, RVal (vacuous t)) | (p, t) <- bs ]
  in ctx { ctxEnv = ge { geTypes = Map.union m (geTypes ge) } }

--------------------------------------------------------------------------------
-- Instantiations
--------------------------------------------------------------------------------

elabInstance :: ArchElab x
             => GlobalEnv -> Ctx -> P4.Location -> ObjectAnnotations -> P4.Located P4.TypeRef
             -> P4.ArgumentList -> P4.Name -> Maybe P4.ObjectInitializer
             -> Elab (D.Instance x)
elabInstance ge ctx loc anns tr args name mInit = do
  let geo = ctxEnv ctx
  (headN, targVts) <- case resolveObject ctx name of
                        Just (_, oi) -> pure (odHead oi, odTypeArgs oi)
                        Nothing -> pure (typeHeadOf (P4.locVal tr), [])
  -- §18.2: every constructor argument must be compile-time known. An inline
  -- instantiation (@T(...)@ on a constructable type) is a compile-time object
  -- validated by the instance graph; the remaining /value/ arguments must fold
  -- to a (local) compile-time-known tier, else 'requireCtk' raises an error.
  let argExpr (P4.Argument _ e)        = e
      argExpr (P4.NamedArgument _ _ e) = e
      ctkCtorArg le = case P4.locVal le of
        P4.Call callee _ _
          | P4.NameUsage (P4.NameRef False h) <- P4.locVal callee
          , Set.member h (geConstructable geo) -> pure ()
        e                          -> () <$ requireCtk ctx e
  mapM_ (ctkCtorArg . argExpr) args
  -- §sec-target-instantiation: elaborate + type-check every constructor argument
  -- against its parameter, inferring and recording the instance's type arguments.
  (targs, args') <- inCtx ctx (elabCtorArgs loc headN targVts args)
  initDs <- case mInit of
              Nothing    -> pure []
              Just inits -> snd <$> threadMembers ge (pushScope ctx) inits
  pure D.Instance
    { D.instName = name, D.instCPName = C.resolveCPName anns name
    , D.instTypeHead = headN, D.instTypeArgs = targs
    , D.instArgs = args', D.instInit = initDs, D.instLoc = loc }

--------------------------------------------------------------------------------
-- Tables
--------------------------------------------------------------------------------

elabTable :: ArchElab x
          => Ctx -> P4.Location -> ObjectAnnotations -> P4.Name -> [P4.KeyElement] -> [P4.ActionRef]
          -> P4.EntriesList -> [P4.TableInitializer] -> Elab (D.Table x)
elabTable ctx loc anns n keys actions (P4.EntriesList _ entriesConst entries) inits = do
  keys'    <- mapM (elabKey ctx) keys
  actions' <- mapM (elabActionListRef ctx) actions
  let actionDefaultOnly = [ P4.AnnDefaultOnly `elem` anns | P4.ActionRef anns _ _ _ <- actions ]
  props    <- foldM (tableProp ctx) emptyTableProps inits
  keyTys   <- mapM (\(D.TableKey e _ _) -> colTy e) keys'
  entries' <- mapM (elabEntry ctx keyTys) entries
  -- O2 (P4Runtime/PSA "Match kinds"): in the lpm regime — an lpm field present
  -- and no range/ternary/optional field to force a numeric-priority regime — a
  -- table must have exactly one lpm field (its prefix length is the rank; two
  -- would have no well-defined ordering). Other regimes allow several lpm fields
  -- as match-only columns. A static well-formedness property of the key, checked
  -- once here rather than per-apply.
  let valueMks       = [ mk | D.TableKey _ (D.ValueMatch mk) _ <- keys' ]
      priorityRegime = any (`elem` [D.MKRange, D.MKTernary, D.MKOptional]) valueMks
      lpmCount       = length (filter (== D.MKLpm) valueMks)
  when (not priorityRegime && lpmCount > 1) $
    throwError (Unsupported ("table '" ++ n ++ "': an lpm table must have exactly "
                  ++ "one lpm field (P4Runtime/PSA), but it has " ++ show lpmCount))
  -- §14.2.1.3: a table with no explicit default_action has the implicit default
  -- NoAction. Materialize it (as p4c does) so a miss runs NoAction and the
  -- apply-result action_run is NoAction's action-list enum value rather than the
  -- "no action ran" sentinel that would otherwise fire a switch default arm.
  -- Reuse the listed NoAction ref when present so its name aligns with the
  -- action_run enum index; otherwise synthesize a no-arg NoAction.
  let implicitDefault = case tpsDefault props of
        Just _  -> tpsDefault props
        Nothing -> Just (maybe (D.ActionRef (C.mkSharedRef "NoAction") [])
                               id
                               (find (isNoActionName . C.refName . D.arName) actions'))
  pure D.Table
    { D.tblName = n, D.tblCPName = C.resolveCPName anns n, D.tblKeys = keys', D.tblActions = actions'
    , D.tblActionDefaultOnly = actionDefaultOnly
    , D.tblDefault = implicitDefault, D.tblEntries = entries', D.tblConst = entriesConst
    , D.tblLargestPriorityWins = tpsLargestPriorityWins props
    , D.tblDefaultConst = tpsDefaultConst props
    , D.tblSize = tpsSize props
    , D.tblImplementation = tpsImpl props
    , D.tblDirectCounter = tpsCounter props
    , D.tblDirectMeter = tpsMeter props
    , D.tblTimeout = tpsTimeout props
    , D.tblLoc = loc }

elabKey :: forall x. ArchElab x => Ctx -> P4.KeyElement -> Elab (D.TableKey x)
elabKey ctx (P4.KeyElement expr matchKind anns) = do
  e'  <- inCtx ctx (synth expr)
  kmk <- elabMatchKind ctx matchKind
  pure (D.TableKey e' kmk (C.keyControlName (readObjectAnnotations anns) e'))

-- | Convert a surface match-kind name into the typed 'KeyMatchKind', validating
-- value match kinds against this architecture's enabled subset (fail-loud, no
-- fabrication). Shared by table keys (§13.2.1.1) and value_set member columns
-- (§13.6, via a struct field's @match annotation). @selector@ is a non-matching
-- column.
elabMatchKind :: Ctx -> P4.Name -> Elab D.KeyMatchKind
elabMatchKind ctx = \case
  "selector" -> pure D.SelectorKey
  "exact"    -> enabled D.MKExact
  "lpm"      -> enabled D.MKLpm
  "ternary"  -> enabled D.MKTernary
  "range"    -> enabled D.MKRange
  "optional" -> enabled D.MKOptional
  other      -> throwError (Unsupported ("unknown match kind: " ++ other))
  where
    enabled :: D.MatchKind -> Elab D.KeyMatchKind
    enabled mk
      | mk `elem` tpMatchKinds (asProfile (tmArch (ctxTarget ctx))) = pure (D.ValueMatch mk)
      | otherwise = throwError (Unsupported
          ("match kind not enabled by this architecture: " ++ show mk))

-- | The per-column match schema of a value_set (§13.6), the dual of a table's
-- key schema. A struct element decomposes one column per field, each column's
-- match kind from its @match annotation (default @exact@); a tuple is one exact
-- column per component; a scalar is a single exact column. Drives both the
-- control-plane mint (open member slots) and the @select@-membership match.
valueSetSchema :: Ctx -> GlobalEnv -> ValType -> Elab [(D.KeyMatchKind, ValType)]
valueSetSchema ctx ge = \case
  TStruct sname fields -> do
    surfFields <- case Map.lookup sname (geTypeDecls ge) of
      Just (P4.StructTypeDeclaration _ _ _ fs) ->
        pure [ (f, anns) | lf <- fs, let P4.StructField anns _ f = P4.locVal lf ]
      _ -> throwError (UnknownType sname)
    let matchOf fn = case lookup fn surfFields of
          Just anns | (mk : _) <- [ k | P4.AnnMatch k <- anns ] -> mk
          _                                                     -> "exact"
    mapM (\(fn, fty) -> (\kmk -> (kmk, fty)) <$> elabMatchKind ctx (matchOf fn)) fields
  TTuple ts -> pure [ (D.ValueMatch D.MKExact, ty) | ty <- ts ]
  t         -> pure [ (D.ValueMatch D.MKExact, t) ]

-- | A table @actions = { … }@ list reference (§13.2.1.2): bind the action's
-- *directional* (@in@/@out@/@inout@) parameters from the supplied arguments;
-- supplying a directionless argument here is illegal (rejected as an arg-count
-- mismatch). The directionless parameters are control-plane action data, reified
-- as 'C.ECPData' holes so the stored argument list stays total (one expression
-- per parameter — the runtime call convention). Directionless parameters are at
-- the end of the parameter list (§6.7), so the directional ones are a prefix. An
-- action with no recorded signature (e.g. @NoAction@) falls back to synthesis.
elabActionListRef :: ArchElab x => Ctx -> P4.ActionRef -> Elab (D.ActionRef x)
elabActionListRef ctx (P4.ActionRef _ (P4.NameRef _ aname) rawArgs loc) =
  case resolveCallable ctx aname of
    Nothing
      | isNoActionName aname -> do args' <- mapM (synthArg ctx) rawArgs
                                   pure (D.ActionRef (C.mkSharedRef aname) args')
      | otherwise            -> throwError (NotInScope aname)
    Just (ref, (_, params, _)) -> do
      let (dir, dirless) = span (isJust . pDir) params
      ordered <- resolveArgs aname dir rawArgs
      dirAs   <- zipWithM (\p a -> inCtx ctx (checkParam p a)) dir ordered
      holes   <- mapM (\p -> do gt <- groundExprTy loc (pType p)
                                pure (C.Expr (C.Ann gt loc) (C.ECPData ref (pName p)))) dirless
      pure (D.ActionRef ref (dirAs ++ holes))

-- | Pull @default_action@ and @size@ out of a table's property list. Other
-- (custom) properties are not represented in Core.
-- | The accumulated table properties of the @name = expr@ form (those that are
-- not 'key'/'actions'/'entries', which have bespoke syntax). 'default_action'
-- and 'size' were always read; 'implementation'/'counters'/'meters'/
-- 'support_timeout' are now carried too. Unknown/custom properties are ignored.
data TableProps x = TableProps
  { tpsDefault      :: Maybe (D.ActionRef x)
  , tpsDefaultConst :: Bool
  , tpsSize         :: Maybe Integer
  , tpsImpl         :: Maybe (D.TableImpl x)
  , tpsCounter      :: Maybe C.Ref
  , tpsMeter        :: Maybe C.Ref
  , tpsTimeout      :: Bool
  , tpsLargestPriorityWins :: Bool
  }

emptyTableProps :: TableProps x
emptyTableProps = TableProps Nothing False Nothing Nothing Nothing Nothing False True

-- | Classify a table @implementation@ extern by its declared type-head name into
-- the action profile / selector kind. This is the single place that knows the
-- spec spelling of these externs (add other architectures' spellings — e.g. PSA's
-- @ActionProfile@/@ActionSelector@ — here when those arches are wired). The kind
-- is the constructor, so there is no separate stringly-typed kind in the IR.
mkTableImpl :: P4.Name -> C.Ref -> Maybe (D.TableImpl x)
mkTableImpl "action_profile"  ref = Just (D.ImplActionProfile ref)
mkTableImpl "action_selector" ref = Just (D.ImplActionSelector ref)
mkTableImpl _                 _   = Nothing

tableProp :: ArchElab x
          => Ctx -> TableProps x -> P4.TableInitializer
          -> Elab (TableProps x)
tableProp ctx props (P4.TableInitializer _ isConst pname val)
  | pname == "default_action"  = do ar   <- elabActionRefExpr ctx val; pure props { tpsDefault = Just ar, tpsDefaultConst = isConst }
  | pname == "size"            = do nsz  <- ctkInt ctx (P4.locVal val);  pure props { tpsSize = Just nsz }
  | pname == "implementation"  = do impl <- elabTableImpl;             pure props { tpsImpl = Just impl }
  | pname == "counters"        = do inst <- instanceRef "counters";    pure props { tpsCounter = Just inst }
  | pname == "meters"          = do inst <- instanceRef "meters";      pure props { tpsMeter = Just inst }
  | pname == "support_timeout" = do b    <- constBool;                 pure props { tpsTimeout = b }
  | pname == "largest_priority_wins" = do b <- constBool;              pure props { tpsLargestPriorityWins = b }
  | otherwise                  = pure props
  where
    -- @implementation = ap@ — classify by the shared instance's declared extern
    -- type (semantic, hence elaboration-only). Inline @action_selector(...)@
    -- (no instance name) is not yet supported and lands with P3/P4.
    elabTableImpl = case P4.locVal val of
      P4.NameUsage (P4.NameRef False inst) -> case resolveObject ctx inst of
        Just (ref, oi) ->
          let typeHead = odHead oi in
          maybe (throwError (Unsupported ("table 'implementation' instance '" ++ inst ++ "' is a '"
                                    ++ typeHead ++ "', not an action_profile/action_selector")))
                pure (mkTableImpl typeHead ref)
        Nothing -> throwError (Unsupported ("table 'implementation' references unknown instance '" ++ inst ++ "'"))
      _ -> throwError (Unsupported "table 'implementation' must reference an action_profile/action_selector instance")
    -- @counters = c@ / @meters = m@ — reference a direct_counter/direct_meter
    -- instance. Validate the resolved instance's extern kind (fail loud on the
    -- wrong kind, e.g. an action_profile or a hash object) rather than admitting
    -- any object; the per-prop allowed type-head set mirrors 'mkTableImpl'.
    instanceRef prop = case P4.locVal val of
      P4.NameUsage (P4.NameRef False inst) -> case resolveObject ctx inst of
        Just (ref, desc)
          | odHead desc `elem` validHeads -> pure ref
          | otherwise -> throwError (Unsupported ("table '" ++ prop ++ "' instance '" ++ inst
                           ++ "' is a '" ++ odHead desc ++ "', not a " ++ expected))
        Nothing -> throwError (Unsupported ("table '" ++ prop ++ "' references unknown instance '" ++ inst ++ "'"))
      _ -> throwError (Unsupported ("table '" ++ prop ++ "' must reference a " ++ expected ++ " instance"))
      where (validHeads, expected) = case prop of
              "counters" -> (["direct_counter", "DirectCounter"], "direct_counter")
              "meters"   -> (["direct_meter", "DirectMeter"],     "direct_meter")
              _          -> ([], prop)
    -- @support_timeout = true@.
    constBool = case P4.locVal val of
      P4.Literal (P4.VBool b) -> pure b
      _ -> throwError (Unsupported "table 'support_timeout' must be a boolean literal")

-- | A @default_action@ value is an action reference written as a call
-- (@my_action(args)@) or a bare name (@NoAction@). Like a table entry, the
-- default action binds *all* of the action's parameters — directional and
-- directionless alike (§13.2.1.2).
elabActionRefExpr :: ArchElab x => Ctx -> P4.Located P4.Expression -> Elab (D.ActionRef x)
elabActionRefExpr ctx le = case P4.locVal le of
  P4.Call callee _ args | P4.NameUsage (P4.NameRef _ aname) <- P4.locVal callee ->
    elabBoundActionRef ctx aname args
  P4.NameUsage (P4.NameRef _ aname) -> elabBoundActionRef ctx aname []
  _                  -> throwError (Unsupported "table default_action must be an action reference")

-- | An action reference whose parameters are *all* bound at the reference —
-- @const entries@ and @default_action@ (§13.2.1.2): both directional and
-- directionless parameters take their arguments from the source, in parameter
-- order, so the stored list is the action's full positional argument list. An
-- action with no recorded signature (e.g. @NoAction@) falls back to synthesis.
elabBoundActionRef :: ArchElab x => Ctx -> P4.Name -> P4.ArgumentList -> Elab (D.ActionRef x)
elabBoundActionRef ctx aname rawArgs = case resolveCallable ctx aname of
  Just (ref, (_, params, _)) -> do
    ordered <- resolveArgs aname params rawArgs
    args'   <- zipWithM (\p a -> inCtx ctx (checkParam p a)) params ordered
    pure (D.ActionRef ref args')
  Nothing
    | isNoActionName aname -> do args' <- mapM (synthArg ctx) rawArgs
                                 pure (D.ActionRef (C.mkSharedRef aname) args')
    | otherwise            -> throwError (NotInScope aname)

elabEntry :: ArchElab x => Ctx -> [ValType] -> P4.Entry -> Elab (D.Entry x)
elabEntry ctx keyTys (P4.Entry isConst mPrio keyset (P4.ActionRef _ (P4.NameRef _ aname) rawArgs _) anns) = do
  -- §13.2.1.3: one keyset pattern per table-key column.
  ks'   <- case keyTys of
             [t] -> let lk = case P4.locVal keyset of
                               P4.Tuple [e] -> e
                               _            -> keyset
                    in (:[]) <$> elabPattern ctx (keyMatchType t) lk
             _   -> let cols = case P4.locVal keyset of
                                 P4.Tuple es -> es
                                 _           -> [keyset]
                    in elabKeyset ctx (P4.locPos keyset) keyTys cols
  ar'   <- elabBoundActionRef ctx aname rawArgs
  -- 'enPriority' is the spec @priority = N :@ syntax; 'enAnnPriority' is the
  -- BMv2 @\@priority(N)@ annotation (the first one on the entry). Both are synthed
  -- the same way; whether the annotation is honored is a target choice.
  prio'    <- traverse (inCtx ctx . synth) mPrio
  annPrio' <- traverse (inCtx ctx . synth) (listToMaybe [ e | P4.AnnPriority e <- anns ])
  pure (D.Entry ks' ar' prio' annPrio' isConst)

--------------------------------------------------------------------------------
-- Helpers
--------------------------------------------------------------------------------

-- | Resolve a parameter list into Core '[CParam]' (name, ground type, direction).
cParams :: Ctx -> [P4.Located P4.Parameter] -> Elab [D.CParam]
cParams ctx = mapM $ \(P4.Located _ (P4.Parameter anns dir tr pn _)) -> do
  t <- groundExprTy (P4.locPos tr) =<< resolveType (ctxScope ctx) (P4.locVal tr)
  pure (D.CParam pn t dir (readParamOptional anns))

-- | Bind a declaration's type parameters as opaque type variables ('TVar') in
-- the context's named-type map while its body is elaborated (no-op when not
-- generic), so 'resolveType' resolves them via 'ctxScope'.
withTypeParamsIf :: [P4.Name] -> Ctx -> Ctx
withTypeParamsIf []  ctx = ctx
withTypeParamsIf tps ctx =
  let ge  = ctxEnv ctx
      phs = Map.fromList [ (p, RVal (TVar (TyVar p))) | p <- tps ]
  in ctx { ctxEnv = ge { geTypes = Map.union phs (geTypes ge) } }

baseScope :: GlobalEnv -> TypeScope
baseScope ge = TypeScope (geTypes ge) (geTypeParams ge) (Map.mapMaybe snd (geConsts ge)) Map.empty

-- | Elaborate an argument's expression. Named arguments are taken in source
-- order here (constructor/action-reference reordering is a TODO).
synthArg :: ArchElab x => Ctx -> P4.Argument -> Elab (C.Expr x)
synthArg ctx = \case
  P4.Argument _ e        -> inCtx ctx (synth e)
  P4.NamedArgument _ _ e -> inCtx ctx (synth e)

typeHeadOf :: P4.TypeRef -> P4.Name
typeHeadOf = \case
  P4.TypeName (P4.NameRef _ n)          -> n
  P4.SpecializedType (P4.NameRef _ n) _ -> n
  tr -> error ("typeHeadOf: instantiation type has no named head: " ++ show tr)

blockDecls :: P4.BlockStatement -> [P4.Located P4.Declaration]
blockDecls (P4.BlockStatement _ ds) = ds
