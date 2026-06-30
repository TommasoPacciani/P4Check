{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | DRAFT (phase 1). Intended home: src/P4/P4semantics/Core/ElaborateDecl.hs.
--
-- The **declaration/program-level elaborator**: it walks a whole 'Ast.Program'
-- once and assembles the typing environment Γ that the expression/statement
-- elaborators read through. It produces a 'GlobalEnv' (the resolved global
-- facts) and projects it into the 'Ctx' record those passes consume.
--
-- GENERICS are resolved here (the shared 'Type' stays ground, per
-- @.plans/active/types/typing-rules.md§Generics@): a declaration's type
-- parameters are represented as 'TTypeName' placeholders scoped to that
-- declaration (no 'Type' ADT change). 'resolveType' carries a 'TypeScope' (the
-- named types, their type-parameter lists, and the in-scope type-argument
-- bindings); a 'SpecializedType' use substitutes its arguments into the generic
-- definition. Each instantiated object records its resolved type (head + type
-- arguments) so architecture extern elaboration can read e.g. @Hash<W>@'s width
-- (`ctxObjectType`).
--
-- TOTALITY WITHOUT FABRICATION: nothing is invented. A register's element type
-- comes from its `<T>` argument; counters/meters without a value type get
-- 'Nothing' (the register-read consumer fails loudly if used). Unknown type
-- names are 'UnknownType', not silently erased.
--
-- SCOPE: this builds Γ/'Ctx' and the resolution it needs; turning bodies into a
-- typed Core program (the Core declaration/parser IR) is the next file.
module Elaborate.Decl
  ( GlobalEnv(..)
  , ObjectDescriptor(..)
  , TypeScope(..)
  , readParamOptional
  , readObjectAnnotations
  , readPurity
  , buildEnv
  , blockEnvFor
  , buildCtx
  , ctxOfEnv
  , resolveType
  , ctxScope
  , tsLeafEnv
  , tsCtkInt
  , withParams
  , bindTypeParams
  , lanesOfType
  , keyWidthForSize
  ) where

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import           Data.Maybe (catMaybes, listToMaybe)
import           Data.Proxy (Proxy(..))
import           Data.Set (Set)
import qualified Data.Set as Set
import qualified Surface.Ast as P4
import           Foundation.Type
  ( VType(..), BType(..), PacketRole(..), TArg(..), ValType, OpenVType, OpenBType
  , TyVar(..), substVar, Purity(..), ObjectAnnotations(..) )
import           Foundation.Stateful
  ( StatefulSchemaId, StatefulKind(..), statefulSchemaId
  , Carrier(..)
  , lanesOfType, keyWidthForSize )
import           Runtime.Stateful.Instance (ExternInstance(..))
import           Runtime.Object (ObjectId(..))
import           Runtime.Target (TargetModel)
import           Runtime.Env (ExternType(..), ExternMethod(..), ExternParam(..))
import qualified Core as C
import           Elaborate.Base
  ( Ctx(..), GlobalEnv(..), ObjectDescriptor(..), Param(..), TypeError(..), BindingTime(..)
  , ScopeEntry(..), TypeScope(..), ResolvedTy(..), Elab, ElabBase
  , BlockEnv(..), emptyBlockEnv, DeclScope(..)
  , ArchElab, elabStatefulExtern, requireVal, ensureGround
  , bindVarInCurrentScope )
import           Elaborate.CompileTime (LeafEnv(..), foldExpr, ctkIntWith, enumValueCT, ctThrow)
import qualified Runtime.ValueOps as VO
import           Control.Monad.Except (MonadError, throwError, liftEither, catchError)
import           Grisette.Unified (EvalModeTag(..))
import           Runtime.Value (Value, Bound(..))
import           Data.Void (absurd)

--------------------------------------------------------------------------------
-- Global environment
--------------------------------------------------------------------------------

-- 'GlobalEnv' is defined in "Elaborate.Base" (it is embedded in 'Ctx'); this
-- module only builds it.

--------------------------------------------------------------------------------
-- Top-level entry points
--------------------------------------------------------------------------------

buildCtx :: forall x. ArchElab x => TargetModel -> P4.Program -> ElabBase Ctx
buildCtx tm prog = do
  ge <- buildEnv @x prog
  pure (ctxOfEnv ge tm)

-- | Build the typing context from an already-collected 'GlobalEnv': the const
-- scope as the initial Γ, the snapshot seeds from 'geSnapSeeds'. Pure (the
-- program-level facts are already resolved).
ctxOfEnv :: GlobalEnv -> TargetModel -> Ctx
ctxOfEnv ge tm =
  let constScope = Map.mapWithKey
        (\n (t, mv) -> ScopeEntry (C.BConst n) (RVal (fmap absurd t)) LocalCtk (BVal <$> mv))
        (geConsts ge)
  in Ctx ge [constScope] tm (Map.map (RVal . fmap absurd) (geSnapSeeds ge)) emptyBlockEnv

buildEnv :: forall x. ArchElab x => P4.Program -> ElabBase GlobalEnv
buildEnv (P4.Program _ _ decls) = do
  let tops = map P4.locVal decls       -- top-level declarations (types live here)
      flat = flatten decls             -- top-level + nested (control/parser locals, obj inits)
      topInsts = [ inst | inst@P4.Instantiation{} <- tops ]   -- top-level instantiations only
  requireUnique [ n | P4.ConstantDeclaration _ _ n _ <- tops ]
  requireUnique ([ n | P4.FunctionDeclaration _ _ n _ _ _ <- tops ]
                 ++ [ n | P4.ActionDeclaration _ n _ _ <- tops ])
  -- Control/parser/package TYPE names must be globally unique (P4₁₆ §7): the
  -- monomorphization seed key 'DeclScope = InBlock <type name>' identifies a
  -- template by this name, so a collision here would collapse two distinct
  -- templates' block-local state. Enforced loud (fault 6).
  requireUnique ([ n | P4.ControlDeclaration (P4.ControlTypeDeclaration _ n _ _) _ _ _ <- tops ]
                 ++ [ n | P4.ParserDeclaration (P4.ParserTypeDeclaration _ n _ _) _ _ _ <- tops ]
                 ++ [ n | P4.Declaration_TypeDeclaration (P4.PackageTypeDeclaration _ n _ _) <- tops ])
  -- The resolution maps below are TOP-LEVEL ONLY (the 'Shared' tier): a control/
  -- parser's local actions/tables/instances/state/value_sets are collision-prone
  -- by bare name across blocks, so they are collected per-block into 'BlockEnv'
  -- (the 'Generative' tier) by the predeclaration prepass, NOT here.
  (types, typeParams, consts) <- collectTypesAndConsts tops
  let scope = TypeScope types typeParams (Map.mapMaybe snd consts) Map.empty
  funs        <- collectFuns scope tops
  ctMap       <- collectApplyTypes scope flat
  ctorMap     <- collectCtorParams scope flat
  packageSig  <- collectPackageParams scope flat
  state       <- collectState scope tops
  (externTypes, externFns) <- collectExterns scope tops
  externInstances <- collectExternInstances @x externTypes scope tops
  objectInfo <- fmap Map.fromList $ sequence
    [ do (hd, targVts) <- objTypeOf scope (P4.locVal tr)
         pure (instN, ObjectDescriptor { odHead = hd, odTypeArgs = targVts, odCtorArgs = args })
    | P4.Instantiation _ tr args instN _ <- topInsts ]
  apply <- fmap (Map.fromList . catMaybes) $ sequence
    [ fmap ((,) instN) <$> applySigFor ctMap scope (P4.locVal tr)
    | P4.Instantiation _ tr _ instN _ <- topInsts ]
  let ctor = Map.fromList
        [ (instN, ps)
        | P4.Instantiation _ tr _ instN _ <- flat
        , Just ps <- [Map.lookup (typeHead (P4.locVal tr)) ctorMap] ]
      enumMem = Map.fromList
        [ ((en, mem), (v, te))
        | (en, RVal te@(TEnum _ membs _)) <- Map.toList types
        , (mem, v) <- membs ]
      errors  = Set.fromList (concat [ ns | P4.ErrorDeclaration ns <- tops ])
      tables  = collectTables tops
      constructable = Set.fromList (concatMap constructableHeads tops)
      typeDecls = Map.fromList
        [ (n, td) | P4.Declaration_TypeDeclaration td <- tops, Just n <- [tdName td] ]
  pure GlobalEnv
    { geTypes = types, geTypeParams = typeParams, geConsts = consts, geFuns = funs
    , geApply = apply, geApplyTypes = ctMap, geCtor = ctor, geCtorSig = ctorMap, gePackageSig = packageSig, geConstructable = constructable, geState = state, geObjectInfo = objectInfo
    , geErrors = errors, geEnumMem = enumMem, geTables = tables, geExternInstances = externInstances
    , geExternTypes = externTypes, geExternFns = externFns, geTypeDecls = typeDecls
    , geSnapSeeds = Map.empty }
  where
    -- The name a named-type declaration introduces (struct/header/enum/typedef/
    -- package); 'Nothing' for control/parser type decls (not value types, not
    -- resolved by 'Fresh.resolveType').
    tdName :: P4.TypeDeclaration -> Maybe P4.Name
    tdName td = case td of
      P4.HeaderTypeDeclaration _ n _ _  -> Just n
      P4.HeaderUnionDeclaration _ n _ _ -> Just n
      P4.StructTypeDeclaration _ n _ _  -> Just n
      P4.EnumDeclaration _ _ n _        -> Just n
      P4.TypedefDeclaration _ _ n       -> Just n
      P4.TypedefDeclaration_nested_derivedTypeDeclaration _ n -> Just n
      P4.PackageTypeDeclaration _ n _ _ -> Just n
      _                                 -> Nothing
    -- The names a top-level declaration introduces as a constructable type
    -- (parser / control DEFINITION, package, or extern) — the heads whose
    -- inline application denotes a nameless instantiation (§18.2). A bare
    -- control/parser TYPE declaration (a prototype with no body) is an interface
    -- type, usable only as a package-constructor-parameter type; it is NOT
    -- instantiable, so it is deliberately excluded.
    constructableHeads d = case d of
      P4.ParserDeclaration  (P4.ParserTypeDeclaration  _ n _ _) _ _ _ -> [n]
      P4.ControlDeclaration (P4.ControlTypeDeclaration _ n _ _) _ _ _ -> [n]
      P4.ExternObjectDeclaration _ n _ _                              -> [n]
      P4.ExternForwardDeclaration _ n                                 -> [n]
      P4.Declaration_TypeDeclaration (P4.PackageTypeDeclaration _ n _ _) -> [n]
      _ -> []

-- | Extend Γ by binding a parameter list as locals — used when entering a
-- control/action/function body before elaborating it. @dlTier@ is the
-- binding-time of *directionless* parameters (§6/1466, §18.1): @Ctk@ for
-- control/parser/function and constructor parameters, @Dynamic@ for an action's
-- (its directionless params are "action data"). Directional (in/out/inout)
-- parameters are always runtime 'Dynamic'.
withParams :: Ctx -> BindingTime -> [P4.Located P4.Parameter] -> Elab Ctx
withParams ctx _ [] = pure ctx
withParams ctx dlTier (P4.Located _ (P4.Parameter _ dir tr pn _) : ps) = do
  t <- resolveType (ctxScope ctx) (P4.locVal tr)
  let bt   = maybe dlTier (const Dynamic) dir
      ctx' = bindVarInCurrentScope pn (C.BVar pn) t bt ctx
  withParams ctx' dlTier ps

-- | The 'TypeScope' view of a 'Ctx''s global environment (named types, their
-- type-parameter lists, in-scope const values), for 'resolveType' at use sites
-- that have a full context.
ctxScope :: Ctx -> TypeScope
ctxScope ctx =
  let ge = ctxEnv ctx
  in TypeScope (geTypes ge) (geTypeParams ge) (Map.mapMaybe snd (geConsts ge)) Map.empty

--------------------------------------------------------------------------------
-- Type resolution (with generic specialization)
--------------------------------------------------------------------------------

-- | The 'TypeScope' leaf resolver for the §18 compile-time fold: enum members
-- resolve from the declared types, casts via 'resolveType'; bare names fold to
-- 'Dynamic' (top-level @const@ VALUES enter the scope in Step 6a). This is what
-- lets @resolveType@'s width/size folding reuse the one shared 'foldExpr' even
-- though type collection has no 'Ctx'/arch in hand (Option A).
tsLeafEnv :: MonadError TypeError m => TypeScope -> LeafEnv m
tsLeafEnv sc = LeafEnv
  { leResolve = \_go -> tsLeaf
  , leTypeRef = resolveType sc
  }
  where
    tsLeaf = \case
      P4.NameUsage (P4.NameRef _ n)
        | Just v <- Map.lookup n (tsConstVals sc) -> Just (pure (LocalCtk, Just v))
      P4.BinaryOperation P4.Member
        (P4.Located _ (P4.NameUsage (P4.NameRef False tn)))
        (P4.Located _ (P4.NameUsage (P4.NameRef False mem)))
        | Just (RVal t@(TEnum _ membs _)) <- Map.lookup tn (tsTypes sc)
        , Just v <- lookup mem membs -> Just (pure (LocalCtk, enumValueCT v t))
      _ -> Nothing

-- | A 'TypeScope'-resolved local compile-time integer (widths, header-stack
-- sizes, enum member initializers).
tsCtkInt :: MonadError TypeError m => TypeScope -> P4.Expression -> m Integer
tsCtkInt sc = ctkIntWith (tsLeafEnv sc)

resolveType :: MonadError TypeError m => TypeScope -> P4.TypeRef -> m ResolvedTy
resolveType sc = \case
  P4.BaseType bt -> resolveBase bt
  P4.TypeName (P4.NameRef absolute n)
    | n == "error"                        -> pure (RVal TError)    -- built-in first-class error type
    | n == "packet_in"                    -> pure (RBlk (BPacket PacketIn))  -- built-in core.p4 packet objects (§7.2.1)
    | n == "packet_out"                   -> pure (RBlk (BPacket PacketOut))
    | n == "string"                       -> pure (RVal TString)   -- built-in string type
    | n == "_"                            -> pure (RVal (TVar (TyVar "_"))) -- §7.2.8 don't-care type arg: an anonymous hole inferred at use (e.g. tna @Hash<_>@, @Register<_, _>@)
    | not absolute
    , Just t <- Map.lookup n (tsArgs sc)  -> pure t                -- in-scope type parameter
    | Just t <- Map.lookup n (tsTypes sc) -> pure t                -- declared named type
    | otherwise                           -> throwError (UnknownType n)
  P4.SpecializedType (P4.NameRef _ n) targs -> do
    args <- mapM (resolveType sc . P4.locVal) targs
    specialize sc n args
  P4.HeaderStack et sz -> do
    t <- requireVal (P4.locPos et) =<< resolveType sc (P4.locVal et)
    k <- tsCtkInt sc (P4.locVal sz)
    if not (stackElemOk t)
      then throwError (BadHeaderStack ("element must be a header or header union: " ++ show t) (P4.locPos et))
      else if k <= 0
        then throwError (BadHeaderStack ("size must be positive, got " ++ show k) (P4.locPos sz))
        else pure (RVal (THeaderStack t k))
  P4.P4ListType et -> do
    t <- requireVal (P4.locPos et) =<< resolveType sc (P4.locVal et)
    pure (RVal (TList t))
  P4.TupleType ts ->
    RVal . TTuple <$> mapM (\t -> requireVal (P4.locPos t) =<< resolveType sc (P4.locVal t)) ts
  where
    resolveBase = \case
      P4.BoolType   -> pure (RVal TBool)
      P4.VoidType   -> pure RVoid
      P4.StringType -> pure (RVal TString)
      P4.InfInt     -> pure (RVal TInteger)
      P4.Bit e      -> RVal . TBits   <$> tsCtkInt sc (P4.locVal e)
      P4.Int e      -> RVal . TInt    <$> tsCtkInt sc (P4.locVal e)
      P4.Varbit e   -> RVal . TVarbit <$> tsCtkInt sc (P4.locVal e)

-- | Whether a type is a legal header-stack element (header or header union; a
-- type variable is allowed and re-checked at specialization).
stackElemOk :: OpenVType -> Bool
stackElemOk = \case
  THeader{}      -> True
  THeaderUnion{} -> True
  TVar _         -> True
  _              -> False

-- | Specialize a generic named type: bind its type parameters to the supplied
-- (value) arguments and substitute into its stored definition. Type arguments
-- to a generic named type are value types in P4; a block-typed argument is the
-- registered @T := block@ pivot — surfaced loudly rather than mis-encoded.
specialize :: MonadError TypeError m => TypeScope -> P4.Name -> [ResolvedTy] -> m ResolvedTy
specialize sc n args = case Map.lookup n (tsTypes sc) of
  Nothing   -> throwError (UnknownType n)
  Just body ->
    let params = Map.findWithDefault [] n (tsParams sc)
    in if length params /= length args
         then throwError (ArgCountMismatch n (length params) (length args))
         else do
           vals <- mapM toVal args
           let sub = Map.fromList (zip (map TyVar params) vals)
           pure (substVar sub body)
  where
    toVal (RVal t) = pure t
    toVal _        = throwError (Unsupported
      ("generic type '" ++ n ++ "' instantiated with a non-value (block) type argument"))

-- | Fail on the first name that occurs more than once (a redefinition in a
-- single global namespace).
requireUnique :: MonadError TypeError m => [P4.Name] -> m ()
requireUnique = go Set.empty
  where
    go _    []       = pure ()
    go seen (n : ns)
      | n `Set.member` seen = throwError (DuplicateDecl n)
      | otherwise           = go (Set.insert n seen) ns

-- | Bind type-parameter names as 'TTypeName' placeholders in a scope (used while
-- resolving a generic declaration's own signature/fields).
bindTypeParams :: [P4.Name] -> TypeScope -> TypeScope
bindTypeParams tps sc =
  sc { tsArgs = Map.union (Map.fromList [ (p, RVal (TVar (TyVar p))) | p <- tps ]) (tsArgs sc) }

--------------------------------------------------------------------------------
-- Collectors
--------------------------------------------------------------------------------

-- | Named types AND top-level constants, folded together in declaration order
-- (§6/1362): each is resolved against only the symbols declared before it, so a
-- forward reference is naturally unresolved (a later type/const is not yet in
-- scope) and a width or const initializer can read an earlier const's value.
-- Struct/header/union fields bind the type's own parameters as 'TTypeName'.
collectTypesAndConsts
  :: MonadError TypeError m
  => [P4.Declaration]
  -> m (Map P4.Name ResolvedTy, Map P4.Name [P4.Name], Map P4.Name (ValType, Maybe (Value 'C)))
collectTypesAndConsts = foldl step (pure (Map.empty, Map.empty, Map.empty))
  where
    step e d = do
      acc@(tys, ps, cs) <- e
      let base = TypeScope tys ps (Map.mapMaybe snd cs) Map.empty
      case d of
        P4.Declaration_TypeDeclaration td -> do
          m <- typeDefOf base td
          case m of
            Just (n, _, _) | Map.member n tys -> throwError (DuplicateDecl n)
            Just (n, tparams, t)              -> pure (Map.insert n t tys, Map.insert n tparams ps, cs)
            Nothing                           -> pure acc
        P4.ConstantDeclaration _ tr n e0 -> do
          t        <- ensureGround (P4.locPos tr) =<< requireVal (P4.locPos tr) =<< resolveType base (P4.locVal tr)
          (bt, mv) <- foldExpr (tsLeafEnv base) (P4.locVal e0)
          -- P4 spec sec-implicit-casts: a fixed-width constant's `int`
          -- initializer is implicitly cast to the declared type at the binding,
          -- so the stored compile-time value has the declared type.
          let fixedWidth = case t of TBits{} -> True; TInt{} -> True; _ -> False
          mv'      <- if fixedWidth
                        then liftEither (traverse (\v -> VO.castValue ctThrow v t) mv)
                        else pure mv
          pure (tys, ps, Map.insert n (t, if bt <= LocalCtk then mv' else Nothing) cs)
        -- An extern object names an opaque block type (§7.2.1); its methods live
        -- in 'geExternTypes'; here it only needs to resolve as 'BExtern'.
        P4.ExternObjectDeclaration _ n tparams _ ->
          pure (Map.insert n (RBlk (BExtern n [ TAVal (TVar (TyVar p)) | p <- tparams ])) tys, Map.insert n tparams ps, cs)
        P4.ExternForwardDeclaration _ n ->
          pure (Map.insert n (RBlk (BExtern n [])) tys, ps, cs)
        -- A control/parser declaration WITH a body also introduces a (block)
        -- type of that name (§7.2.1): register it so the name resolves as a
        -- block type (instance handles, structural constructor-argument
        -- conformance) and not as an opaque extern fallback.
        P4.ControlDeclaration (P4.ControlTypeDeclaration _ n tparams _) _ _ _
          | Map.member n tys -> throwError (DuplicateDecl n)
          | otherwise        -> pure (Map.insert n (RBlk (BControl n [ TAVal (TVar (TyVar p)) | p <- tparams ])) tys, Map.insert n tparams ps, cs)
        P4.ParserDeclaration (P4.ParserTypeDeclaration _ n tparams _) _ _ _
          | Map.member n tys -> throwError (DuplicateDecl n)
          | otherwise        -> pure (Map.insert n (RBlk (BParser n [ TAVal (TVar (TyVar p)) | p <- tparams ])) tys, Map.insert n tparams ps, cs)
        _ -> pure acc

typeDefOf :: MonadError TypeError m => TypeScope -> P4.TypeDeclaration
          -> m (Maybe (P4.Name, [P4.Name], ResolvedTy))
typeDefOf base = \case
  P4.StructTypeDeclaration _ n tparams fs  -> derived n tparams (TStruct n)      fs
  P4.HeaderTypeDeclaration _ n tparams fs  -> derived n tparams (THeader n)      fs
  P4.HeaderUnionDeclaration _ n tparams fs -> derived n tparams (THeaderUnion n) fs
  P4.EnumDeclaration _ mType n membs -> do
    u  <- traverse (\tr -> requireVal (P4.locPos tr) =<< resolveType base (P4.locVal tr)) mType
    vs <- enumValues base membs
    pure (Just (n, [], RVal (TEnum n vs u)))
  P4.TypedefDeclaration _ tr n -> do
    t <- resolveType base (P4.locVal tr)
    pure (Just (n, [], t))
  P4.TypeDeclaration_ParserTypeDeclaration (P4.ParserTypeDeclaration _ n tparams _) ->
    pure (Just (n, tparams, RBlk (BParser  n (placeholders tparams))))
  P4.TypeDeclaration_ControlTypeDeclaration (P4.ControlTypeDeclaration _ n tparams _) ->
    pure (Just (n, tparams, RBlk (BControl n (placeholders tparams))))
  P4.PackageTypeDeclaration _ n tparams _ ->
    pure (Just (n, tparams, RBlk (BPackage n (placeholders tparams))))
  _ -> pure Nothing
  where
    derived n tparams con fs = do
      fts <- fieldTypes (bindTypeParams tparams base) fs
      pure (Just (n, tparams, RVal (con fts)))
    placeholders tparams = [ TAVal (TVar (TyVar p)) | p <- tparams ]

fieldTypes :: MonadError TypeError m => TypeScope -> [P4.Located P4.StructField] -> m [(P4.Name, OpenVType)]
fieldTypes sc = mapM $ \(P4.Located _ (P4.StructField _ tr fn)) ->
  (,) fn <$> (requireVal (P4.locPos tr) =<< resolveType sc (P4.locVal tr))

-- | Enum member values: explicit when given (serializable), else auto 0,1,2,…
enumValues :: MonadError TypeError m => TypeScope -> [(P4.Name, Maybe (P4.Located P4.Expression))] -> m [(P4.Name, Integer)]
enumValues sc = go 0
  where
    go _ [] = pure []
    go next ((nm, mE) : rest) = do
      v <- maybe (pure next) (tsCtkInt sc . P4.locVal) mE
      ((nm, v) :) <$> go (v + 1) rest

-- | Functions and actions, by name: type parameters, value params, return type.
collectFuns :: MonadError TypeError m => TypeScope -> [P4.Declaration]
            -> m (Map P4.Name ([P4.Name], [Param], ResolvedTy))
collectFuns sc = fmap Map.fromList . sequence . concatMap funOf
  where
    funOf = \case
      P4.FunctionDeclaration _ retTr n tparams ps _ ->
        [ do let sc' = bindTypeParams tparams sc
             psig <- paramSigs sc' ps
             rt   <- resolveType sc' (P4.locVal retTr)
             pure (n, (tparams, psig, rt)) ]
      P4.ActionDeclaration _ n ps _ ->
        [ do psig <- paramSigs sc ps; pure (n, ([], psig, RVoid)) ]
      _ -> []

-- | Apply parameters of every control/parser *type* (its type parameters bound
-- as placeholders), used to resolve instances.
collectApplyTypes :: MonadError TypeError m => TypeScope -> [P4.Declaration] -> m (Map P4.Name ([P4.Name], [Param]))
collectApplyTypes sc = fmap Map.fromList . traverse entry . concatMap ctOf
  where
    ctOf = \case
      P4.ControlDeclaration (P4.ControlTypeDeclaration _ n tps ps) _ _ _ -> [(n, tps, ps)]
      P4.ParserDeclaration  (P4.ParserTypeDeclaration _ n tps ps) _ _ _    -> [(n, tps, ps)]
      P4.Declaration_TypeDeclaration
        (P4.TypeDeclaration_ControlTypeDeclaration (P4.ControlTypeDeclaration _ n tps ps)) -> [(n, tps, ps)]
      P4.Declaration_TypeDeclaration
        (P4.TypeDeclaration_ParserTypeDeclaration (P4.ParserTypeDeclaration _ n tps ps)) -> [(n, tps, ps)]
      _ -> []
    entry (n, tps, ps) = (\sig -> (n, (tps, sig))) <$> paramSigs (bindTypeParams tps sc) ps

-- | Constructor parameters of every control/parser *declaration* (the
-- @OptConstructorParameters@ field, not the apply signature), with the type's
-- type parameters bound as placeholders. Used to check instantiation arguments.
-- Package constructor signatures live in 'collectPackageParams'; externs (whose
-- constructors may be overloaded) are not collected here.
collectCtorParams :: MonadError TypeError m => TypeScope -> [P4.Declaration] -> m (Map P4.Name [Param])
collectCtorParams sc = fmap Map.fromList . traverse entry . concatMap ctOf
  where
    ctOf = \case
      P4.ControlDeclaration (P4.ControlTypeDeclaration _ n tps _) ctorPs _ _ -> [(n, tps, ctorPs)]
      P4.ParserDeclaration  (P4.ParserTypeDeclaration _ n tps _) ctorPs _ _    -> [(n, tps, ctorPs)]
      _ -> []
    entry (n, tps, ps) = (,) n <$> paramSigs (bindTypeParams tps sc) ps

-- | Package constructor signatures, keyed by package TYPE name, for
-- instantiation arity/@optional and structural checking (§6.8.1). Block-typed
-- ctor params (a parser/control/package/extern type) now resolve honestly to a
-- 'BType' — no lenient 'TVar' placeholder — since 'BType' is parameterized over
-- the value-var.
collectPackageParams :: MonadError TypeError m => TypeScope -> [P4.Declaration] -> m (Map P4.Name [Param])
collectPackageParams sc = fmap Map.fromList . traverse entry . concatMap pkgOf
  where
    pkgOf = \case
      P4.Declaration_TypeDeclaration (P4.PackageTypeDeclaration _ n tps ps) -> [(n, tps, ps)]
      _ -> []
    entry (n, tps, ps) = (,) n <$> paramSigs (bindTypeParams tps sc) ps

-- | Register/counter/meter instances -> schema id + kind + element type
-- (registers carry their `<T>`; counters/meters without a value type get
-- 'Nothing', never a fabricated type).
collectState :: MonadError TypeError m => TypeScope -> [P4.Declaration]
             -> m (Map P4.Name (StatefulSchemaId, StatefulKind, Maybe ValType))
collectState sc = fmap Map.fromList . sequence . concatMap stOf
  where
    stOf = \case
      P4.Instantiation _ tr _ instN _
        | Just kind <- statefulKindOf (typeHead (P4.locVal tr)) ->
            [ do et <- stateElem sc kind (P4.locVal tr)
                 pure (instN, (statefulSchemaId kind instN, kind, et)) ]
      _ -> []

-- | Walk every instantiation and elaborate each architecture stateful extern
-- into an 'ExternInstance' in one signature-driven pass (§2 of the
-- extern-instance refactor). The architecture's 'elabStatefulExtern' returns
-- 'Just' to CLAIM an instantiation (it is one of the arch's stateful externs)
-- or 'Nothing' to DISCLAIM it. A disclaimed instantiation whose type head is a
-- known stateful kind ('statefulKindOf') is a loud error — the arch fails to
-- elaborate a stateful extern the front end recognises; everything else is
-- simply not a stateful extern and is skipped. Keyed by the carrier's
-- 'StatefulSchemaId' (one source of truth for the runtime lookup).
collectExternInstances
  :: forall x. ArchElab x
  => Map P4.Name ExternType -> TypeScope -> [P4.Declaration]
  -> ElabBase (Map (DeclScope, StatefulSchemaId) ExternInstance)
collectExternInstances ets sc tops =
  fmap (Map.fromList . catMaybes) . sequence $ concatMap atTop tops
  where
    -- Attribute each stateful-extern instantiation to its declaration scope:
    -- a top-level 'Instantiation' is 'TopLevel'; an instantiation among a
    -- control/parser type's locals is 'InBlock <type name>'.
    atTop d = case d of
      P4.Instantiation{} -> [ tagged TopLevel d ]
      P4.ControlDeclaration (P4.ControlTypeDeclaration _ t _ _) _ locals _ ->
        [ tagged (InBlock t) (P4.locVal ld) | ld <- locals ]
      P4.ParserDeclaration (P4.ParserTypeDeclaration _ t _ _) _ locals _ ->
        [ tagged (InBlock t) (P4.locVal ld) | ld <- locals ]
      _ -> []
    tagged scope d = case d of
      P4.Instantiation _ tr _ instN _ ->
        case elabStatefulExtern (Proxy :: Proxy x) ets sc d of
          Just elabIt -> (\ei -> Just ((scope, cId (eiCarrier ei)), ei)) <$> elabIt
          Nothing
            | Just _ <- statefulKindOf (typeHead (P4.locVal tr)) ->
                throwError (Unsupported
                    ("architecture does not implement stateful extern '"
                     ++ typeHead (P4.locVal tr) ++ "' (instance '" ++ instN ++ "')"))
            | otherwise -> pure Nothing
      _ -> pure Nothing

-- | Tables -> their synthesized @apply_result@ struct type (§14.2.2):
-- @struct { bool hit; bool miss; <action enum> action_run; }@. This is what
-- @table.apply()@ returns, so @.hit@/@.miss@/@.action_run@ type-check against
-- it. The @action_run@ enum's members are the table's action names; resolving a
-- @switch@ label against that enum is deferred (see progress notes), but the
-- struct typing itself is now sound (no more @TVoid@ stand-in).
collectTables :: [P4.Declaration] -> Map P4.Name ValType
collectTables decls = Map.fromList
  [ (n, applyResultType n acts)
  | P4.TableDeclaration _ n _ acts _ _ <- decls ]

applyResultType :: P4.Name -> [P4.ActionRef] -> ValType
applyResultType tbl acts = TStruct (tbl ++ ".apply_result")
  [ ("hit",        TBool)
  , ("miss",       TBool)
  , ("action_run", TEnum (tbl ++ ".action_list")
                         (zip (map actionRefName acts) [0 ..]) Nothing) ]

actionRefName :: P4.ActionRef -> P4.Name
actionRefName (P4.ActionRef _ (P4.NameRef _ n) _ _) = n

-- | Resolve a parameter list into '[Param]', carrying each parameter's direction
-- ('Nothing' = directionless) and its compile-time-known default value (§6.8).
paramSigs :: MonadError TypeError m => TypeScope -> [P4.Located P4.Parameter] -> m [Param]
paramSigs sc = mapM $ \(P4.Located _ (P4.Parameter anns dir tr pn mDef)) -> do
  t <- resolveType sc (P4.locVal tr)
  pure (Param pn t dir mDef (readParamOptional anns))

--------------------------------------------------------------------------------
-- Small helpers
--------------------------------------------------------------------------------

-- | The instantiated type of an object: its type-head name and resolved type
-- arguments (e.g. @Hash<bit<16>>@ -> @("Hash", [TBits 16])@).
objTypeOf :: MonadError TypeError m => TypeScope -> P4.TypeRef -> m (P4.Name, [OpenVType])
objTypeOf sc = \case
  P4.SpecializedType (P4.NameRef _ n) targs -> do
    args <- mapM (\t -> requireVal (P4.locPos t) =<< resolveType sc (P4.locVal t)) targs
    pure (n, args)
  P4.TypeName (P4.NameRef _ n)              -> pure (n, [])
  tr                         -> pure (typeHead tr, [])

-- | The @apply@ parameter signature of a control/parser instance, specialized to
-- the instance's type arguments. 'geApplyTypes' stores the signature with the
-- type's parameters as placeholders ('TVar'), so a generic instance @C<...>@
-- must substitute its resolved type arguments before the params can be
-- type-checked at an apply site. An instance whose head is not a control/parser
-- type (an extern, a package) has no apply signature -> 'Nothing'.
applySigFor :: MonadError TypeError m
            => Map P4.Name ([P4.Name], [Param]) -> TypeScope -> P4.TypeRef -> m (Maybe [Param])
applySigFor applyTypes sc tr = case Map.lookup (typeHead tr) applyTypes of
  Nothing        -> pure Nothing
  Just (tps, ps) -> do
    (_, targVts) <- objTypeOf sc tr
    let sub = Map.fromList (zip (map TyVar tps) targVts)
    pure (Just [ p { pType = substVar sub (pType p) } | p <- ps ])

-- | Element type of a stateful object: the first type argument (e.g.
-- @register<T>@ -> @Just T@); an object without a value-type argument
-- (v1model counter/meter) -> 'Nothing'.
stateElem :: MonadError TypeError m => TypeScope -> StatefulKind -> P4.TypeRef -> m (Maybe ValType)
stateElem sc kind tr = case kind of
  -- The @<T>@ element type is REGISTER-only: a register stores a value of type T,
  -- so its first type arg is the element. A counter's @<W,S>@ (value width, index)
  -- is NOT a stored element — its cell shape comes from the counter type via
  -- 'adStatefulLayout' (counter-model.md), so it stays lane-less here. Meters too.
  StatefulRegister -> case tr of
    P4.SpecializedType _ (a : _) -> do
      vt <- requireVal (P4.locPos a) =<< resolveType sc (P4.locVal a)
      Just <$> ensureGround (P4.locPos a) vt
    _                            -> pure Nothing
  _ -> pure Nothing

typeHead :: P4.TypeRef -> P4.Name
typeHead = \case
  P4.TypeName (P4.NameRef _ n)          -> n
  P4.SpecializedType (P4.NameRef _ n) _ -> n
  tr -> error ("typeHead: expected a named type, got: " ++ show tr)

statefulKindOf :: P4.Name -> Maybe StatefulKind
statefulKindOf n
  | n `elem` ["register", "Register"]                                   = Just StatefulRegister
  | n `elem` ["counter", "Counter", "direct_counter", "DirectCounter", "CounterArray"]  = Just StatefulCounter
  | n `elem` ["meter", "Meter", "direct_meter", "DirectMeter"]          = Just StatefulMeter
  | otherwise                                                           = Nothing

-- | Build the per-block ('BlockEnv') symbol table from a control/parser's local
-- declarations: the same descriptor collectors used for the top-level
-- 'GlobalEnv', applied to the block locals. Installed as 'ctxBlock' by the
-- predeclaration prepass before members are elaborated, so the scoped resolvers
-- see block-locals as the 'Generative' tier.
blockEnvFor :: forall m. MonadError TypeError m
            => GlobalEnv -> TypeScope -> [P4.Declaration] -> m BlockEnv
blockEnvFor ge scope locals = do
  state <- collectState scope locals
  funs  <- collectFuns scope locals
  objs  <- fmap Map.fromList $ sequence
             [ do (hd, tv) <- objTypeOf scope (P4.locVal tr)
                  pure (instN, ObjectDescriptor hd tv args)
             | P4.Instantiation _ tr args instN _ <- locals ]
  vsets <- fmap Map.fromList $ sequence
             [ do rt <- resolveType scope (P4.locVal tr)
                  vt <- ensureGround (P4.locPos tr) =<< requireVal (P4.locPos tr) rt
                  pure (n, RBlk (BSet (fmap absurd vt)))
             | P4.ValueSetDeclaration _ tr _ n <- locals ]
  apply <- fmap (Map.fromList . catMaybes) $ sequence
             [ fmap ((,) instN) <$> applySigFor (geApplyTypes ge) scope (P4.locVal tr)
             | P4.Instantiation _ tr _ instN _ <- locals ]
  let tables = collectTables locals
  pure BlockEnv { beState = state, beFuns = funs, beApply = apply
                , beObjects = objs, beTables = tables, beValueSets = vsets }

-- | Flatten declarations: each declaration plus those nested in control/parser
-- locals, control apply bodies, and object initializers.
flatten :: [P4.Located P4.Declaration] -> [P4.Declaration]
flatten = concatMap (go . P4.locVal)
  where
    go d = d : case d of
      P4.ControlDeclaration _ _ locals body    -> concatMap (go . P4.locVal) locals ++ blockDecls body
      P4.ParserDeclaration _ _ locals _        -> concatMap (go . P4.locVal) locals
      P4.Instantiation _ _ _ _ (Just objInit)  -> concatMap (go . P4.locVal) objInit
      _                                        -> []
    blockDecls (P4.BlockStatement _ ds) = concatMap (go . P4.locVal) ds

--------------------------------------------------------------------------------
-- Extern declarations (user-defined; parse+elaborate, no eval semantics yet)
--------------------------------------------------------------------------------

-- | Collect the user-defined extern object types and free extern functions into
-- their signature registries. Extern semantics are deferred: only the
-- signatures (types, params with @optional, purity, abstractness, ctors,
-- control-plane annotations) are recorded, for call/instantiation type-checking.
-- A forward declaration registers the type name with no methods/ctors.
collectExterns :: MonadError TypeError m => TypeScope -> [P4.Declaration]
               -> m (Map P4.Name ExternType, Map P4.Name [ExternMethod])
collectExterns sc decls = do
  -- A full extern object definition must be uniquely named (a forward decl may
  -- precede or follow it; the definition completes the forward).
  requireUnique [ n | P4.ExternObjectDeclaration _ n _ _ <- decls ]
  objs <- sequence
    [ objInfo anns n tparams methods
    | P4.ExternObjectDeclaration anns n tparams methods <- decls ]
  fns  <- foldr stepFn (pure Map.empty) decls
  let fwds = [ (n, ExternType [] [] [] (readObjectAnnotations anns))
             | P4.ExternForwardDeclaration anns n <- decls ]
      -- left-biased union: a full definition wins over a forward of the same name.
      tys  = Map.union (Map.fromList objs) (Map.fromList fwds)
  pure (tys, fns)
  where
    objInfo anns name tparams methods = do
      let sc' = bindTypeParams tparams sc
      (sigs, ctors) <- foldr (stepMethod name sc') (pure ([], [])) methods
      pure (name, ExternType tparams sigs ctors (readObjectAnnotations anns))

    stepFn d acc = case d of
      P4.ExternFunctionDeclaration anns proto@(P4.FunctionPrototype _ fname _ _) -> do
        m   <- acc
        sig <- methodSig sc False anns proto
        pure (Map.insertWith (flip (++)) fname [sig] m)
      _ -> acc

    -- A method prototype contributes either a method signature or a constructor
    -- parameter list; a constructor's name must equal the enclosing extern type.
    stepMethod ename sc' lp acc = do
      (sigs, ctors) <- acc
      case P4.locVal lp of
        P4.Method manns proto         -> do s <- methodSig sc' False manns proto
                                            pure (s : sigs, ctors)
        P4.AbstractMethod manns proto -> do s <- methodSig sc' True manns proto
                                            pure (s : sigs, ctors)
        P4.Constructor _ cname params
          | cname /= ename -> throwError (Unsupported
              ("extern '" ++ ename ++ "': constructor name '" ++ cname
               ++ "' must match the extern type name"))
          | otherwise      -> do cps <- externParams sc' params
                                 pure (sigs, cps : ctors)

-- | Build an extern method/function signature from its prototype, binding the
-- method's own type parameters as placeholders while resolving its types.
methodSig :: MonadError TypeError m => TypeScope -> Bool -> P4.OptAnnotations -> P4.FunctionPrototype
          -> m ExternMethod
methodSig sc isAbstract anns (P4.FunctionPrototype retTr mname mtps params) = do
  let sc' = bindTypeParams mtps sc
  rt <- resolveType sc' (P4.locVal retTr)
  ps <- externParams sc' params
  pure ExternMethod
    { emName = mname, emTypeParams = mtps, emReturn = rt
    , emParams = ps, emAbstract = isAbstract, emPurity = readPurity anns }

-- | Resolve an extern parameter list into '[ExternParam]', reading @optional.
externParams :: MonadError TypeError m => TypeScope -> [P4.Located P4.Parameter] -> m [ExternParam]
externParams sc = mapM $ \(P4.Located _ (P4.Parameter anns dir tr pn _)) -> do
  t <- resolveType sc (P4.locVal tr)
  pure (ExternParam pn t dir (readParamOptional anns))

--------------------------------------------------------------------------------
-- Annotation readers (typed projections of the parsed, already-validated
-- 'Annotation' set; total — malformed bodies are rejected at parse time).
--------------------------------------------------------------------------------

-- | Whether a parameter is @optional.
readParamOptional :: P4.OptAnnotations -> Bool
readParamOptional = elem P4.AnnOptional

-- | @pure / @noSideEffects classification (@pure dominates).
readPurity :: P4.OptAnnotations -> Purity
readPurity anns
  | P4.AnnPure          `elem` anns = Pure
  | P4.AnnNoSideEffects `elem` anns = NoSideEffects
  | otherwise                       = Impure

-- | @name / @hidden / @globalname control-plane addressing annotations.
readObjectAnnotations :: P4.OptAnnotations -> ObjectAnnotations
readObjectAnnotations anns = ObjectAnnotations
  { oaControlPlaneName = listToMaybe [ s | P4.AnnName s       <- anns ]
  , oaHidden           = P4.AnnHidden `elem` anns
  , oaGlobalName       = listToMaybe [ s | P4.AnnGlobalName s <- anns ] }
