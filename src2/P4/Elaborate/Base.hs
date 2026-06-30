{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE LambdaCase #-}

-- | The shared elaborator vocabulary, factored out so it can sit BELOW both the
-- expression/statement elaborator ('Elaborate') and the §18 compile-time fold
-- ('Elaborate.CompileTime') in the module graph. It holds the resolved global
-- environment ('GlobalEnv'), the typing context ('Ctx'), the elaboration monad
-- ('Elab', a @ReaderT Ctx@), binding-time tiers, scope entries, the open
-- elaboration type ('ResolvedTy') with its grounding funnels, and the
-- error/warning types — nothing that depends on @synth@/@check@. The former
-- 18-closure 'Ctx' record is gone: every accessor is now a pure resolver over
-- 'GlobalEnv'.
module Elaborate.Base
  ( -- * Monad
    Elab
  , ElabBase
  , ElabWarning(..)
  , ElabOut(..)
  , FunInst
  , runElab
  , runElabBase
  , warn
  , recordFunInst
    -- * Context & environment
  , Ctx(..)
  , BlockEnv(..)
  , emptyBlockEnv
  , GlobalEnv(..)
  , DeclScope(..)
  , ObjectDescriptor(..)
  , geObjectTypes
  , BindingTime(..)
  , ScopeEntry(..)
  , Param(..)
  , TypeScope(..)
    -- * Open elaboration types & grounding
  , ResolvedTy(..)
  , requireVal
  , requireBlk
  , ensureGround
  , groundExprTy
    -- * Scope
  , lookupNameRef
  , withVarScope
  , bindVarInCurrentScope
    -- * Scoped reference resolvers
  , resolveStateful
  , resolveCallable
  , resolveApply
  , resolveObject
  , resolveTable
  , resolveValueSet
    -- * Resolvers (trivial map/set lookups just use the geX accessors)
  , resolveField
  , applySiteId
    -- * Architecture extern elaboration
  , ArchElab(..)
  , ResolvedExtern(..)
    -- * Errors
  , TypeError(..)
  ) where

import           Control.Monad.Except (ExceptT, runExceptT, throwError, MonadError)
import           Control.Monad.Reader (ReaderT, runReaderT, local)
import           Control.Monad.Writer (Writer, runWriter, tell)
import           Data.Data (Data)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import           Data.Maybe (listToMaybe)
import           Data.Set (Set)
import qualified Data.Set as Set
import           Data.Void (Void)
import           GHC.Generics (Generic)
import           Grisette (Mergeable(..), MergingStrategy(..))
import           Grisette.Unified (EvalModeTag(..))
import qualified Surface.Ast as P4
import           Foundation.Type
  ( VType(..), TyVar(..), ValType, OpenVType, OpenBType, ExprTy(..), ResolvedTy(..), PacketRole(..) )
import           Runtime.Value (Value, Bound)
import           Runtime.Env (ExternType, ExternMethod)
import           Foundation.Stateful (StatefulSchemaId, StatefulKind)
import           Runtime.Stateful.Instance (ExternInstance)
import           Runtime.Object (ObjectId)
import           Runtime.Target (TargetModel)
import qualified Core as C

--------------------------------------------------------------------------------
-- Monad
--------------------------------------------------------------------------------

-- | Elaboration-time warnings, surfaced beside the runtime 'Warnings' channel.
data ElabWarning = EmptyKeysetRange P4.Location
  deriving (Eq, Show)

-- | The elaboration monad: the typing context as a reader, typed errors, an
-- accumulating warning channel (§18 elaboration warning channel).
type Elab = ReaderT Ctx (ExceptT TypeError (Writer ElabOut))

-- | A required generic-function instantiation discovered at a call site: the
-- function name and the ground type arguments it must be specialized at.
type FunInst = (P4.Name, [ValType])

-- | The elaborator's monoidal output: accumulated warnings plus the set of
-- generic-function instantiations to specialize (S4c monomorphization). Both
-- channels accumulate field-wise; @tell@ via 'warn' / 'recordFunInst'.
data ElabOut = ElabOut
  { eoWarn :: ![ElabWarning]
  , eoInst :: !(Set FunInst)
  }

instance Semigroup ElabOut where
  ElabOut w1 i1 <> ElabOut w2 i2 = ElabOut (w1 <> w2) (i1 <> i2)

instance Monoid ElabOut where
  mempty = ElabOut [] Set.empty

-- | Run an elaboration action against an initial context: the first error (or
-- the result) plus all warnings. (The instantiation set is consumed internally
-- by 'Elaborate.Program.elabProgram' via 'listen'; it does not escape here.)
runElab :: Ctx -> Elab a -> (Either TypeError a, [ElabWarning])
runElab ctx = fmap eoWarn . runWriter . runExceptT . flip runReaderT ctx

-- | The pre-context base monad: typed errors over the warning channel, with no
-- 'Ctx' yet. Declaration collection / type resolution run here (they BUILD the
-- 'Ctx'); they are written 'MonadError'-polymorphic so they also run inside
-- 'Elab'.
type ElabBase = ExceptT TypeError (Writer ElabOut)

runElabBase :: ElabBase a -> (Either TypeError a, [ElabWarning])
runElabBase = fmap eoWarn . runWriter . runExceptT

-- | Emit an elaboration warning.
warn :: ElabWarning -> Elab ()
warn w = tell (ElabOut [w] Set.empty)

-- | Record a generic-function instantiation @(f, ground type args)@ that must be
-- specialized (S4c). Idempotent: the set dedupes repeated call sites.
recordFunInst :: P4.Name -> [ValType] -> Elab ()
recordFunInst f ts = tell (ElabOut [] (Set.singleton (f, ts)))

--------------------------------------------------------------------------------
-- Open elaboration types & grounding
--------------------------------------------------------------------------------

-- 'ResolvedTy' (the open expression type) is defined in "Foundation.Type" and
-- re-exported here; the grounding/narrowing funnels live below.

-- | Narrow a resolved type to a value type, else 'NotAValue'.
requireVal :: MonadError TypeError m => P4.Location -> ResolvedTy -> m OpenVType
requireVal _   (RVal t) = pure t
requireVal loc rt       = throwError (NotAValue rt loc)

-- | Narrow a resolved type to a block type, else 'NotABlock'.
requireBlk :: MonadError TypeError m => P4.Location -> ResolvedTy -> m OpenBType
requireBlk _   (RBlk b) = pure b
requireBlk loc rt       = throwError (NotABlock rt loc)

-- | Ground any open type structure ('OpenVType', 'OpenBType', @'TArg' 'TyVar'@)
-- to its ground form, failing loud on a surviving type variable. One funnel for
-- both sorts via the derived 'Traversable' — the only place a type variable can
-- fail to ground.
ensureGround :: (MonadError TypeError m, Traversable t) => P4.Location -> t TyVar -> m (t Void)
ensureGround loc = traverse (\_ -> throwError (UnresolvedTypeVar loc))

-- | Materialise a Core node's ground 'ExprTy' from the open elaboration type.
groundExprTy :: MonadError TypeError m => P4.Location -> ResolvedTy -> m ExprTy
groundExprTy loc = \case
  RVal t -> TVal   <$> ensureGround loc t
  RBlk b -> TBlock <$> ensureGround loc b
  RVoid  -> pure TVoid

--------------------------------------------------------------------------------
-- Environment
--------------------------------------------------------------------------------

-- | Per-instance descriptor for every object instantiation (parser / control /
-- package / extern): its object id, the instantiated type head + resolved value
-- type args, and the retained constructor arguments. Constructor arguments are
-- compile-time-known (§sec-parameterization), so an architecture reads its own
-- externs' configuration off 'oiCtorArgs' (e.g. a @Hash@ / @Checksum@ algorithm
-- enum member) instead of re-deriving it.
data ObjectDescriptor = ObjectDescriptor
  { odHead     :: !P4.Name            -- ^ instantiated type head (e.g. @"Hash"@)
  , odTypeArgs :: ![OpenVType]        -- ^ resolved value type arguments (the @\<O\>@)
  , odCtorArgs :: !P4.ArgumentList    -- ^ retained constructor arguments (ctk config)
  }

-- | The resolved global facts of a program. Read through the pure resolvers
-- | The lexical scope a stateful-extern instance was declared in, the seed-map
-- key alongside its 'StatefulSchemaId'. 'TopLevel' instances are shared
-- (carried once); 'InBlock' instances are per-template, re-keyed under each
-- instance FQN at monomorphization. The block key is the control/parser TYPE
-- name (globally unique among top-level type declarations — 'buildEnv' enforces
-- it with 'requireUnique', so two distinct templates cannot collide).
data DeclScope = TopLevel | InBlock !P4.Name
  deriving (Eq, Ord, Show)

-- below; held in 'Ctx'.
data GlobalEnv = GlobalEnv
  { geTypes       :: Map P4.Name ResolvedTy                            -- ^ named types (generic ones carry 'TVar' placeholders)
  , geTypeParams  :: Map P4.Name [P4.Name]                             -- ^ type parameters per generic named type
  , geConsts      :: Map P4.Name (ValType, Maybe (Value 'C))           -- ^ top-level constants: declared type + folded compile-time value (§18.2)
  , geFuns        :: Map P4.Name ([P4.Name], [Param], ResolvedTy)      -- ^ functions/actions: type params, value params (with defaults), return
  , geApply       :: Map P4.Name [Param]                               -- ^ control/parser instance -> apply params (with defaults)
  , geApplyTypes  :: Map P4.Name ([P4.Name], [Param])                  -- ^ control/parser TYPE -> (type params, apply params); the interface signature for §sec-target-instantiation structural conformance of constructor arguments
  , geCtor        :: Map P4.Name [Param]                               -- ^ control/parser instance -> constructor params (derived from 'geCtorSig')
  , geCtorSig     :: Map P4.Name [Param]                               -- ^ constructable TYPE -> constructor params (control/parser; source of truth for 'geCtor')
  , gePackageSig  :: Map P4.Name [Param]                               -- ^ package TYPE -> constructor params, typed honestly (block ctor params carry 'OpenBType'), for instantiation arity/@optional and structural checking (§6.8.1)
  , geConstructable :: Set.Set P4.Name                                 -- ^ all constructable type names (parser/control/package/extern), for inline-instantiation dispatch
  , geTables      :: Map P4.Name ValType                               -- ^ table name -> synthesized apply_result struct type (§14.2.2)
  , geState       :: Map P4.Name (StatefulSchemaId, StatefulKind, Maybe ValType) -- ^ register/counter/meter (element type: register only)
  , geExternInstances :: Map (DeclScope, StatefulSchemaId) ExternInstance  -- ^ elaborated stateful-extern instances, scope-keyed (TopLevel shared; InBlock T per-template) for declaration-driven per-instance seeding
  , geObjectInfo  :: Map P4.Name ObjectDescriptor                      -- ^ per top-level object instantiation: type head + resolved value type args, and retained constructor arguments (ctk config; the arch reads its own externs' config off these, e.g. a @Hash@/@Checksum@ algorithm enum member). Identity-free: runtime 'ObjectId's come from the instance graph.
  , geErrors      :: Set.Set P4.Name                                   -- ^ declared error members
  , geEnumMem     :: Map (P4.Name, P4.Name) (Integer, OpenVType)     -- ^ (enum type, member) -> (value, enum type)
  , geExternTypes :: Map P4.Name ExternType                            -- ^ user-defined extern object types (overloaded methods, ctors, @-annotations)
  , geExternFns   :: Map P4.Name [ExternMethod]                        -- ^ user-defined free extern functions (a list ⇒ overloads)
  , geTypeDecls   :: Map P4.Name P4.TypeDeclaration                    -- ^ Surface type declarations, retained WITH field annotations
  , geSnapSeeds   :: Map P4.Name ValType                               -- ^ verification @forall@-binder snapshot types, keyed by snapshot name
  }

geObjectTypes :: GlobalEnv -> Map P4.Name (P4.Name, [OpenVType])
geObjectTypes env = Map.map (\info -> (odHead info, odTypeArgs info)) (geObjectInfo env)

-- | The typing context: the resolved global environment, the local variable
-- scopes (innermost first), and the selected device model. Pure data — the
-- former closure record collapsed into 'GlobalEnv' read through pure resolvers.
data Ctx = Ctx
  { ctxEnv       :: !GlobalEnv
  , ctxVarScopes :: ![Map P4.Name ScopeEntry]
  , ctxTarget    :: !TargetModel
  , ctxSnaps     :: !(Map P4.Name ResolvedTy)
    -- ^ snapshot-name -> type, for 'Core.ESnap': seeded from 'geSnapSeeds'
    -- (verification @forall@-binders) and extended flow-sensitively by an
    -- @SStore@ capture during statement elaboration.
  , ctxBlock     :: !BlockEnv
    -- ^ the per-block symbol table of the control/parser currently being
    -- elaborated (its local actions/tables/instances/state/objects), installed
    -- by the predeclaration prepass before members are threaded. 'emptyBlockEnv'
    -- at top level. The 'Generative' tier of the scoped resolvers below.
  }

-- | The per-block (control/parser) symbol table: the locally-declarable subset
-- of 'GlobalEnv', with the SAME descriptor shapes, so the scoped resolvers can
-- consult the block-local ('Generative') tier before the top-level ('Shared')
-- one.
data BlockEnv = BlockEnv
  { beState     :: Map P4.Name (StatefulSchemaId, StatefulKind, Maybe ValType)  -- ^ local register/counter/meter
  , beFuns      :: Map P4.Name ([P4.Name], [Param], ResolvedTy)                 -- ^ local actions (geFuns shape)
  , beApply     :: Map P4.Name [Param]                                          -- ^ local control/parser instance apply params
  , beObjects   :: Map P4.Name ObjectDescriptor                                 -- ^ local extern-object / sub-control instances (identity-free)
  , beTables    :: Map P4.Name ValType                                          -- ^ local table -> apply_result type
  , beValueSets :: Map P4.Name ResolvedTy                                       -- ^ local value_set -> set element descriptor
  }

-- | The empty block environment (top-level elaboration; no block locals).
emptyBlockEnv :: BlockEnv
emptyBlockEnv = BlockEnv Map.empty Map.empty Map.empty Map.empty Map.empty Map.empty

-- | Binding-time classification (§18.1). The 'Ord' instance is the ⊑ lattice
-- (more-known ⊑ less-known): @LocalCtk ⊑ Ctk ⊑ Dynamic@, so joining operand
-- binding-times is 'max' (least-known wins).
data BindingTime = LocalCtk | Ctk | Dynamic
  deriving (Eq, Ord, Show)

-- | A Γ scope entry: the core binding, its (open) type, its binding-time tier,
-- and — for a compile-time-known binding (a @const@ value or an instance
-- handle) — its folded compile-time value (§18.2). Runtime locals/params carry
-- 'Nothing'.
data ScopeEntry = ScopeEntry
  { seBinding     :: C.Binding
  , seType        :: ResolvedTy
  , seBindingTime :: BindingTime
  , seValue       :: Maybe (Bound 'C)
  }

-- | A callable's parameter: name, (open) type, direction, an optional
-- compile-time-known default value (§6.8), and whether @optional (§6.8.1).
data Param = Param
  { pName     :: P4.Name
  , pType     :: ResolvedTy
  , pDir      :: Maybe P4.Direction
  , pDefault  :: Maybe (P4.Located P4.Expression)
  , pOptional :: Bool
  }

-- | The scope 'resolveType' resolves a 'TypeRef' against: the declared named
-- types, their type-parameter lists (for specialization), the in-scope const
-- values (for @bit\<CONST\>@), and the in-scope type-argument bindings (a
-- generic declaration's own parameters, or a specialization's arguments). Lives
-- below 'Ctx' because the early stages (declaration collection, extern instance
-- elaboration) need it before any 'Ctx' exists.
data TypeScope = TypeScope
  { tsTypes     :: Map P4.Name ResolvedTy
  , tsParams    :: Map P4.Name [P4.Name]
  , tsConstVals :: Map P4.Name (Value 'C)
  , tsArgs      :: Map P4.Name ResolvedTy
  }

--------------------------------------------------------------------------------
-- Scope
--------------------------------------------------------------------------------

lookupNameRef :: Ctx -> P4.NameRef -> Maybe ScopeEntry
lookupNameRef ctx (P4.NameRef absolute n)
  | absolute =
      case reverse (ctxVarScopes ctx) of
        []              -> Nothing
        globalScope : _ -> Map.lookup n globalScope
  | otherwise =
      listToMaybe
        [ binding
        | scope <- ctxVarScopes ctx
        , Just binding <- [Map.lookup n scope] ]

-- | Run an action in a fresh innermost scope.
withVarScope :: Elab a -> Elab a
withVarScope = local (\ctx -> ctx { ctxVarScopes = Map.empty : ctxVarScopes ctx })

--------------------------------------------------------------------------------
-- Scoped reference resolvers (resolver-only 'Ref' construction)
--------------------------------------------------------------------------------

-- The sole elaboration-time origin of 'C.Ref'/'C.StatefulRef': each consults the
-- block-local ('Generative') tier first, then the top-level ('Shared') tier, and
-- tags the resulting ref accordingly. Because the raw ref constructors are not
-- exported (only 'C.mkSharedRef'/'C.mkGenerativeRef'/'C.mkStatefulRef'), a ref's
-- 'RefScope' can only ever be set here, from where the name actually resolved.

-- | Resolve a register/counter/meter name to a 'StatefulRef' + its kind and
-- element type. The block-local descriptor shadows a same-named top-level one.
resolveStateful :: Ctx -> P4.Name -> Maybe (C.StatefulRef, StatefulKind, Maybe ValType)
resolveStateful ctx nm
  | Just (_, k, et) <- Map.lookup nm (beState (ctxBlock ctx)) = Just (C.mkStatefulRef C.Generative k nm, k, et)
  | Just (_, k, et) <- Map.lookup nm (geState (ctxEnv ctx))   = Just (C.mkStatefulRef C.Shared     k nm, k, et)
  | otherwise                                                 = Nothing

-- | Resolve a callable name (a local action -> 'Generative'; a top-level
-- function/action -> 'Shared') to a 'Ref' + its signature descriptor.
resolveCallable :: Ctx -> P4.Name -> Maybe (C.Ref, ([P4.Name], [Param], ResolvedTy))
resolveCallable ctx nm
  | Just d <- Map.lookup nm (beFuns (ctxBlock ctx)) = Just (C.mkGenerativeRef nm, d)
  | Just d <- Map.lookup nm (geFuns (ctxEnv ctx))   = Just (C.mkSharedRef     nm, d)
  | otherwise                                       = Nothing

-- | Resolve a control/parser instance name to its @apply@ parameter signature +
-- a 'Ref'. A block-local sub-instance is 'Generative'; a top-level instance is
-- 'Shared'. Direct invocation of a type is not an apply target here: it is
-- desugared upstream (in 'elabControl'/'elabParser') into a real per-site local
-- instance, so by the time this runs the receiver always names an instance.
resolveApply :: Ctx -> P4.Name -> Maybe (C.Ref, [Param])
resolveApply ctx nm
  | Just ps <- Map.lookup nm (beApply (ctxBlock ctx))     = Just (C.mkGenerativeRef nm, ps)
  | Just ps <- Map.lookup nm (geApply (ctxEnv ctx))       = Just (C.mkSharedRef     nm, ps)
  | otherwise                                             = Nothing

-- | Resolve an extern-object / sub-control receiver name to a 'Ref' + its
-- identity-free 'ObjectDescriptor' (the per-instance 'ObjectId' is resolved at
-- the eval seam).
resolveObject :: Ctx -> P4.Name -> Maybe (C.Ref, ObjectDescriptor)
resolveObject ctx nm
  | Just d <- Map.lookup nm (beObjects (ctxBlock ctx))  = Just (C.mkGenerativeRef nm, d)
  | Just d <- Map.lookup nm (geObjectInfo (ctxEnv ctx)) = Just (C.mkSharedRef     nm, d)
  | otherwise                                           = Nothing

-- | Resolve a table name to a 'Ref' + its @apply_result@ type. Tables are always
-- block-local in P4₁₆, so this resolves through the block tier (the top-level
-- tier is kept symmetric but is empty).
resolveTable :: Ctx -> P4.Name -> Maybe (C.Ref, ValType)
resolveTable ctx nm
  | Just t <- Map.lookup nm (beTables (ctxBlock ctx)) = Just (C.mkGenerativeRef nm, t)
  | Just t <- Map.lookup nm (geTables (ctxEnv ctx))   = Just (C.mkSharedRef     nm, t)
  | otherwise                                         = Nothing

-- | Resolve a value_set name to a 'Ref' + its set element descriptor. value_sets
-- are always block-local in P4₁₆, so this resolves through the block tier (the
-- top-level tier is kept symmetric with the other resolvers but is empty). This
-- is also the detector for "is this name a value_set" at keyset construction.
resolveValueSet :: Ctx -> P4.Name -> Maybe (C.Ref, ResolvedTy)
resolveValueSet ctx nm
  | Just t <- Map.lookup nm (beValueSets (ctxBlock ctx)) = Just (C.mkGenerativeRef nm, t)
  | otherwise                                            = Nothing

-- | Bind a variable in the current (innermost) scope — a pure 'Ctx' transformer,
-- composed with 'local' at the use site.
bindVarInCurrentScope :: P4.Name -> C.Binding -> ResolvedTy -> BindingTime -> Ctx -> Ctx
bindVarInCurrentScope n b t bt ctx =
  ctx { ctxVarScopes = go (ctxVarScopes ctx) }
  where
    entry = ScopeEntry b t bt Nothing
    go []              = [Map.singleton n entry]
    go (scope : rest)  = Map.insert n entry scope : rest

--------------------------------------------------------------------------------
-- Resolvers (only those with real logic; trivial lookups use geX + Map/Set)
--------------------------------------------------------------------------------

-- | Field type within a struct/header/header-union value type.
resolveField :: OpenVType -> P4.Name -> Maybe OpenVType
resolveField t f = case t of
  TStruct _ fs      -> lookup f fs
  THeader _ fs      -> lookup f fs
  THeaderUnion _ fs -> lookup f fs
  _                 -> Nothing

-- | A table apply-site id (location-keyed, stable per call site).
applySiteId :: P4.Location -> P4.Name -> C.ApplySiteId
applySiteId loc tbl = tbl ++ "@" ++ show loc

--------------------------------------------------------------------------------
-- Architecture extern elaboration (per-arch instance)
--------------------------------------------------------------------------------

-- | A fully-resolved architecture extern call handed to 'archExtern'. The shared
-- elaborator ('Elaborate.resolveExtern') has already decided overload, arity,
-- type arguments, the per-direction argument processing (coerce @in@;
-- l-value-check @out@/@inout@), and the ground return type, so the arch hook only
-- shapes the node. The result type the eval layer needs is on the node's 'Ann'
-- ('reReturn'), not stored here (see the §S3 amendment C).
data ResolvedExtern x = ResolvedExtern
  { reHead   :: !P4.Name           -- ^ extern type head (@"Hash"@) or @""@ for a free function
  , reMethod :: !P4.Name           -- ^ method / function name
  , reObject :: !(Maybe C.Ref)   -- ^ receiver reference ('Nothing' = free function); the per-instance 'ObjectId' is resolved at the eval seam via 'objectIdOf'
  , reObjName :: !(Maybe P4.Name)  -- ^ receiver instance name (for a stateful arch extern's @geState@ lookup)
  , reArgs   :: ![C.Expr x]        -- ^ elaborated args: @in@ coerced, @out@/@inout@ l-value-checked
  , reReturn :: !ExprTy            -- ^ substituted + ground return type
  , reLoc    :: !P4.Location
  }

-- | Elaborate architecture-specific externs into the extension node @x@. Lives
-- here (below 'Decl') so 'Decl' can drive 'elabStatefulExtern' during declaration
-- collection without importing 'Elaborate'.
class ArchElab x where
  -- | The arch's residual elaboration of a resolved extern call into its
  -- extension node, or 'Nothing' = "not this arch's extern" (→ shared
  -- 'Elaborate.TypeError' @UnknownExtern@). It is in 'Elab' because the residual
  -- is genuinely effectful: arch-specific IR desugaring (v1model
  -- @gateChecksumData@) and compile-time-literal pinning (clone kind, log_msg
  -- format, funnel-shift amount, Checksum bool) validate loudly. All
  -- overload/arity/type/return decisions are SHARED, made before this hook.
  archExtern :: ResolvedExtern x -> Maybe (Elab x)
  -- | Whether this architecture natively matches parser-@select@ range (@a..b@)
  -- and mask (@v &&& m@) keysets at runtime; when 'False', such keysets must be
  -- compile-time known (§18.2).
  archNativeSelectRange :: proxy x -> Bool
  -- | Elaborate an arch stateful-extern instantiation (register/counter/meter
  -- and arch kin) into a closed 'ExternInstance'. 'Nothing' = "not mine". Runs
  -- at declaration-collection time (no 'Ctx' yet), hence 'ElabBase'.
  elabStatefulExtern
    :: proxy x
    -> Map P4.Name ExternType
    -> TypeScope
    -> P4.Declaration
    -> Maybe (ElabBase ExternInstance)
  elabStatefulExtern _ _ _ _ = Nothing

-- | The eBPF family has no architecture externs, so its extension is 'Void' and
-- 'EArch' can never occur: every hook says "not mine".
instance ArchElab Void where
  archExtern _ = Nothing
  archNativeSelectRange _ = False

--------------------------------------------------------------------------------
-- Errors
--------------------------------------------------------------------------------

data TypeError
  = NotInScope P4.Name
  | NoField OpenVType P4.Name
  | StructInitMismatch OpenVType [P4.Name] [P4.Name] P4.Location -- ^ §8.13 named struct/header initializer: target type, its field names, the given field names
  | NotIndexable OpenVType
  | TupleIndexOOB P4.Location
  | BadMember P4.Expression
  | BadCall P4.Expression
  | BadCoercion OpenVType OpenVType P4.Location   -- ^ from-type, to-type: not a legal implicit conversion
  | BadCast OpenVType OpenVType P4.Location       -- ^ from-type, to-type: not a legal explicit cast (§8.11.1)
  | TypeMismatch OpenVType OpenVType P4.Location  -- ^ operands required to be the same type
  | NonNumeric OpenVType P4.Location              -- ^ operand must be numeric (bit/int/int<W>)
  | NonBool OpenVType P4.Location                 -- ^ operand must be bool
  | NotFixedWidth OpenVType P4.Location            -- ^ operand must be bit<W>/int<W> (e.g. ~, concat)
  | BitwiseOnInteger P4.Location                  -- ^ &,|,^,~ undefined on arbitrary-precision int (§8.8)
  | BadConcat OpenVType OpenVType P4.Location      -- ^ ++ needs fixed-width operands
  | BadShift P4.Location                          -- ^ int LHS shifted by a non-compile-time amount (1 << x)
  | BadShiftAmount OpenVType P4.Location            -- ^ shift RHS must be unsigned bit<S> or compile-time int
  | SliceNonBits OpenVType P4.Location              -- ^ slice base must be bit/int/int
  | SliceBounds P4.Location                       -- ^ 0 <= L <= H (< W) violated
  | VerifyForm
  | StatementLevelMethod P4.Name                  -- ^ out-param method; must be elaborated as a statement
  | UnknownExtern P4.Name
  | UnknownType P4.Name                           -- ^ type name not in the type environment
  | NamedArgUnsupported P4.Name
  | ArgCountMismatch P4.Name Int Int              -- ^ callee, expected count, given count
  | MissingArg P4.Name P4.Name                    -- ^ callee, parameter name with no matching named argument
  | OptionalArgNonTrailing P4.Name
  | MixedArgs P4.Name                             -- ^ callee: positional and named arguments mixed
  | ArityError P4.Name P4.Location                -- ^ wrong argument count for a builtin/method
  | KeysetArity P4.Location Int Int               -- ^ keyset column count mismatch
  | BadSwitchLabel P4.Name P4.Location
  | SnapNotFound P4.Name P4.Location
  | MissingTypeArg P4.Name P4.Location
  | NotYetImplemented String P4.Location          -- ^ deferred-but-planned; never returns a value in its place
  | Unsupported String                            -- ^ genuinely-unhandled surface form
  | CompileTimeEvalError String                   -- ^ a compile-time (CTK) value evaluation failed in the shared value kernel
  | BadReceiver P4.Name OpenVType P4.Location       -- ^ core method called on a receiver of the wrong type
  | BadStatefulMethod P4.Name StatefulKind P4.Location -- ^ stateful method called on the wrong kind
  | NotAnLValue P4.Location                       -- ^ assignment / out-param destination is not an l-value
  | NotIterable OpenVType P4.Location               -- ^ for-in collection is not a list/header-stack
  | BadHeaderStack String P4.Location             -- ^ header-stack element is not a header/union, or size <= 0
  | DuplicateDecl P4.Name                         -- ^ a name is declared more than once in the same (global) namespace
  | DuplicateArgName P4.Name P4.Name              -- ^ callee, argument name given more than once
  | UnknownArgName P4.Name P4.Name                -- ^ callee, named argument matching no parameter
  | UnresolvedTypeVar P4.Location                 -- ^ a generic type parameter could not be resolved to a ground type
  | NotAValue ResolvedTy P4.Location              -- ^ a value was required but the type is a block/void
  | NotABlock ResolvedTy P4.Location              -- ^ a block (parser/control/package/extern) type was required
  | CtorArgNotInstance P4.Name P4.Location        -- ^ §sec-target-instantiation: a block-typed constructor parameter requires an instance argument
  | CtorArgKindMismatch P4.Name P4.Location       -- ^ constructor argument's block kind disagrees with the parameter (parser-vs-control, value-vs-block)
  | CtorArgDirMismatch P4.Name P4.Location        -- ^ structural apply-signature direction disagreement on a parser/control constructor argument
  | NotConstructable P4.Name P4.Location          -- ^ instantiation of a non-instantiable head: a control/parser TYPE prototype (no body) or a name with no constructor anywhere
  | PacketRoleMismatch PacketRole ResolvedTy P4.Location  -- ^ a packet method was applied to the wrong-role packet (extract on packet_out / emit on packet_in) or a non-packet receiver
  deriving (Show)

-- | Compile-time errors never merge (there is no symbolic branching at
-- elaboration), so a 'NoStrategy' instance lets the §18.2 value kernel run in
-- @'Either' 'TypeError'@.
instance Mergeable TypeError where
  rootStrategy = NoStrategy
