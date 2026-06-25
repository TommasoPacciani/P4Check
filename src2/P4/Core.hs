{-# LANGUAGE DeriveDataTypeable #-}
-- | DRAFT (phase 1, step 1). Intended home: src/P4/P4semantics/Core.hs (module Core).
--
-- The typed **Core IR**: the architecture-independent P4 language (core.p4 +
-- language builtins), desugared and name-/type-resolved by the elaborator.
--
-- This module bundles the whole Core family — expressions, the shared
-- register/counter/meter operation grammar, statements, and declarations —
-- previously split across @Core@, @Core.State@, @Core.Stmt@ and @Core.Decl@.
--
-- Each architecture is a *different language* = Core + its own extern grammar,
-- expressed via the TTG extension hole 'EArch'. The extension type 'x' is
-- threaded through every node, so e.g.
--
--   type V1Expr     = Expr V1Ext      -- v1model.p4 externs
--   type PsaExpr    = Expr PsaExt     -- psa.p4 externs
--   type TofinoExpr = Expr TofinoExt  -- tna.p4 externs
--
-- are distinct languages sharing this Core grammar. The core evaluator handles
-- every Core node and delegates 'EArch' to a per-arch instance -- TODO remove once fixed (the typed
-- successor of today's ArchModel amExternCall/amExternMethodCall string dispatch).
--
-- Design contract:
--   * Every node carries its synthesized 'Type' and source 'Location' in 'Ann'
--     (no Maybe Type / Maybe Location threading; no runtime valueToType for
--     literal widths).
--   * No string-based dispatch survives: surface method/member forms are
--     dedicated constructors; resolved handles (Binding, ApplySiteId, and — in
--     arch extensions — StatefulSchemaId / ObjectId) replace names.
--   * Implicit conversions are explicit ('ECoerce'); cast targets live in 'Ann'.
--   * Core is mode-independent syntax (no 'C'/'S'); modes appear only at eval time.
--
-- NOTE: 'EEnum' requires bringing enums into the Type ADT as
--   TEnum String [(String, Integer)] (Maybe Type)   -- name, members, underlying
-- in P4semantics.Types (folded into this work).
module Core
  ( -- * Expressions
    Ann(..)
  , Expr(..)
  , ExprF(..)
  , KeysetPattern(..)
  , Lit(..)
  , Binding(..)
  , StackField(..)
  , StackMethod(..)
  , ApplySiteId
  , exprType
  , exprValType
  , exprLoc
    -- * Register/counter/meter operation grammar
  , Stateful(..)
    -- * Resolved references (generative vs. shared tier)
  , RefScope(..)
  , Ref(refScope, refName)
  , StatefulRef(srScope, srKind, srName)
  , mkSharedRef
  , mkGenerativeRef
  , mkStatefulRef
  , schemaIdOf
  , substRefs
    -- * Statements
  , Stmt(..)
  , StmtF(..)
  , Block
  , SwitchCase(..)
  , SwitchLabel(..)
    -- * Declarations & parser IR
  , Program(..)
  , Decl(..)
  , Package(..)
  , FQN(..)
  , renderFQN
  , StageNode(..)
  , CParam(..)
  , Control(..)
  , ParserDef(..)
  , Action(..)
  , Function(..)
  , Instance(..)
  , Table(..)
  , TableImpl(..)
  , TableKey(..)
  , MatchKind(..)
  , KeyMatchKind(..)
  , ActionRef(..)
  , Entry(..)
  , PState(..)
  , Transition(..)
  , SelectCase(..)
  ) where

import Surface.Ast (Location, Name, BinaryOperation, UnaryOperation, Architecture, Target, Direction)
import Runtime.Type (ValType, ExprTy(..), TArg)
import Runtime.Stateful.Types (StatefulSchemaId, StatefulKind, statefulSchemaId)
import Data.Data (Data)
import Data.Generics (everywhere, mkT, extT)
import Data.Void (Void)
import Data.List (intercalate)

--------------------------------------------------------------------------------
-- Resolved references (generative vs. shared tier)
--------------------------------------------------------------------------------

-- | The tier of a resolved cross-declaration reference. 'Shared' names a
-- program-global declaration (top-level function / action / instance) that every
-- instantiation shares; 'Generative' names a block-local declaration (local
-- action / table / value_set / instance) that monomorphization freshens into a
-- per-instance FQN. The single discriminator the whole reference model turns on.
data RefScope = Shared | Generative
  deriving (Eq, Ord, Show, Data)

-- | A resolved reference to a named callable / instance / object / table /
-- value_set. The raw constructor is NOT exported: refs are built only through
-- 'mkSharedRef' / 'mkGenerativeRef' (the scoped resolver in 'Elaborate' is the
-- sole elaboration-time origin), so the 'RefScope' can never be set by accident.
data Ref = Ref { refScope :: !RefScope, refName :: !Name }
  deriving (Eq, Ord, Show, Data)

-- | A resolved reference to a stateful extern (register / counter / meter). It
-- carries the 'StatefulKind' so the storage seam ('schemaIdOf') forms the schema
-- id with no post-hoc name lookup. Raw ctor unexported (see 'Ref').
data StatefulRef = StatefulRef { srScope :: !RefScope, srKind :: !StatefulKind, srName :: !Name }
  deriving (Eq, Ord, Show, Data)

-- | Build a 'Shared' reference (the name resolved to a top-level declaration).
mkSharedRef :: Name -> Ref
mkSharedRef = Ref Shared

-- | Build a 'Generative' reference (the name resolved to a block-local
-- declaration; monomorphization will freshen it).
mkGenerativeRef :: Name -> Ref
mkGenerativeRef = Ref Generative

-- | Build a stateful reference at a given tier.
mkStatefulRef :: RefScope -> StatefulKind -> Name -> StatefulRef
mkStatefulRef = StatefulRef

-- | The storage seam: lower a post-monomorphization stateful reference to its
-- 'StatefulSchemaId'. A residual 'Generative' ref reaching here is an invariant
-- violation (mono failed to substitute it) and fails loud — never a default.
schemaIdOf :: StatefulRef -> StatefulSchemaId
schemaIdOf (StatefulRef Shared     k nm) = statefulSchemaId k nm
schemaIdOf (StatefulRef Generative k nm) =
  error ("schemaIdOf: unsubstituted generative stateful ref reached the storage seam: " ++ show (k, nm))

-- | Monomorphization substitution: freshen every 'Generative' reference under
-- instance FQN @f@ to its final 'Shared' FQN name; 'Shared' refs are untouched.
-- Generic over any 'Data' carrier, so it reaches refs nested inside arch
-- extension nodes, table implementations, and stateful ops uniformly.
substRefs :: forall a. Data a => FQN -> a -> a
substRefs (FQN prefix) = everywhere (mkT goRef `extT` goStateful)
  where
    fqn nm = renderFQN (FQN (prefix ++ [nm]))
    goRef :: Ref -> Ref
    goRef r = case refScope r of
      Generative -> mkSharedRef (fqn (refName r))
      Shared     -> r
    goStateful :: StatefulRef -> StatefulRef
    goStateful s = case srScope s of
      Generative -> mkStatefulRef Shared (srKind s) (fqn (srName s))
      Shared     -> s

--------------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------------

-- | Per-node annotation: the whole point of the IR — type + loc on the node.
-- The type slot is 'ExprTy' (value / void / block), so an instance-handle node
-- carries an honest block type rather than a @TVoid@ placeholder.
data Ann = Ann { aType :: !ExprTy, aLoc :: !Location }
  deriving (Eq, Show, Data)

-- | A typed Core expression: its annotation plus its shape. @x@ is the
-- architecture extension type (see 'EArch'); children carry the same @x@,
-- so type + loc are available at every subexpression uniformly.
data Expr x = Expr { eAnn :: !Ann, eNode :: !(ExprF x) }
  deriving (Eq, Show, Data)

exprType :: Expr x -> ExprTy
exprType = aType . eAnn

-- | The value type of an expression, when it has one (a value-typed node, not a
-- void/effectful or block-handle node).
exprValType :: Expr x -> Maybe ValType
exprValType e = case exprType e of TVal t -> Just t; _ -> Nothing

exprLoc :: Expr x -> Location
exprLoc = aLoc . eAnn

-- | Compile-time literal payload. Width/signedness/enum membership live in
-- 'aType', so an int literal is just its value.
data Lit = LBool Bool | LInt Integer | LString String
  deriving (Eq, Show, Data)

-- | A resolved value-producing name. Applicable entities (tables, controls,
-- actions, functions) appear in their dedicated call/apply constructors.
data Binding
  = BVar Name    -- ^ runtime variable or parameter (read from the value scope)
  | BConst Name  -- ^ compile-time constant
  deriving (Eq, Show, Data)

-- | Header-stack pseudo-fields (replaces "next"/"last"/"size"/"lastIndex").
data StackField = SFNext | SFLast | SFSize | SFLastIndex
  deriving (Eq, Show, Data)

-- | Header-stack mutating methods (replaces "push_front"/"pop_front").
data StackMethod = SMPushFront | SMPopFront
  deriving (Eq, Show, Data)

-- | Stable identity of a @table.apply()@ call site (resolved at elaboration).
type ApplySiteId = String

-- | The architecture-independent Core grammar. @x@ is the per-arch extension.
data ExprF x
  -- Pure values & resolved names ------------------------------------------------
  = ELit   !Lit                       -- ^ literal (type in Ann)
  | EName  !Binding                   -- ^ NameUsage, resolved
  | EEnum  !Name !Name !Integer       -- ^ EnumType.VALUE (enum, member, value); Ann type = TEnum
  | EError !Name                      -- ^ error.Name; Ann type = TError
  | EInstance !Name                   -- ^ reference to an instantiated object (instantiation-arg
                                      --   position only; a compile-time object handle, never a
                                      --   runtime value — consumed structurally by the driver)
  | EConstruct !Name ![TArg Void] ![Expr x] -- ^ inline (nameless) instantiation T\<targs\>(args) in ctor-arg
                                      --   position: type head, resolved type args, and elaborated ctor
                                      --   args. A compile-time object handle like 'EInstance' (never a
                                      --   runtime value); the §18.2 instance-graph evaluator turns it
                                      --   into a fresh child instance named by the enclosing ctor param.
  | ECPData !Ref !Name                -- ^ control-plane action data for a directionless action
                                      --   parameter left unbound at a table-action reference
                                      --   (§13.1): (action, parameter) identity, value type in
                                      --   Ann. Consumed structurally by 'runActionRef' (resolved
                                      --   to the control plane's chosen value — type default in
                                      --   'C, a fresh-defined symbolic value in 'S keyed by the
                                      --   table's control namespace + row tag + this identity);
                                      --   never reaches the generic expression evaluator.

  -- Operators -------------------------------------------------------------------
  | EBin     !BinaryOperation !(Expr x) !(Expr x)  -- ^ incl. Concat (++); Member is EField, not here
  | EShiftInt !BinaryOperation !(Expr x) !Integer  -- ^ << or >> with a checked compile-time int amount
  | EUn      !UnaryOperation !(Expr x)
  | ECast    !(Expr x)                      -- ^ explicit cast; target type in Ann
  | ECoerce  !(Expr x)                      -- ^ inserted implicit conversion; target type in Ann
  | ETernary !(Expr x) !(Expr x) !(Expr x)
  | ESlice   !(Expr x) !Int !Int            -- ^ e[hi:lo]; bounds are compile-time
  | ETuple   ![Expr x]                      -- ^ tuple / struct / header literal

  -- Member / field / index access ----------------------------------------------
  | EField      !(Expr x) !Name             -- ^ struct/header/union field (incl. apply-result .hit/.miss/.action_run)
  | EStackField !StackField !(Expr x)       -- ^ hs.next / .last / .size / .lastIndex
  | EIndex      !(Expr x) !(Expr x)         -- ^ header-stack index hs[i]

  -- Packet methods (core.p4 packet_in / packet_out) -----------------------------
  | EEmit           !(Expr x)               -- ^ packet.emit(hdr)
  | EExtract        !(Expr x) !(Maybe (Expr x))  -- ^ packet.extract(hdr[, varbitSize])
  | EExtractDiscard !ValType !(Maybe (Expr x)) -- ^ packet.extract<T>(_[, varbitSize]) : void; skip type T carried explicitly
  | ELookahead                              -- ^ packet.lookahead<T>(); T in Ann
  | EAdvance        !(Expr x)               -- ^ packet.advance(bits)
  | ELength                                 -- ^ packet.length(); Ann type = bit<32>

  -- Header / header-stack methods (core P4 language) ---------------------------
  | EIsValid     !(Expr x)                  -- ^ hdr.isValid()
  | ESetValid    !Bool !(Expr x)            -- ^ setValid() (True) / setInvalid() (False); also header_union
  | EStackMethod !StackMethod !(Expr x) !(Expr x)  -- ^ push_front/pop_front: op, stack, count

  -- Core callables --------------------------------------------------------------
  | ECall       !Ref ![Expr x]              -- ^ user function / action call, resolved callee ref
  | ETableApply !ApplySiteId !Ref           -- ^ table.apply()
  | EVerify     !(Expr x) !Name             -- ^ core.p4 parser verify(cond, error.Name)
  | ENoAction                               -- ^ core.p4 NoAction()

  -- Shared register/counter/meter operations (see 'Stateful') -------
  | EState !(Stateful (Expr x))             -- ^ register/counter/meter ops, identical across arches

  -- Set / match expressions (select cases, table keys, entries) -----------------
  | EMask  !(Expr x) !(Expr x)              -- ^ value &&& mask
  | ERange !(Expr x) !(Expr x)              -- ^ lo .. hi
  | EDontCare                               -- ^ _
  | EDefault                                -- ^ default

  -- Instrumentation pseudo-nodes ------------------------------------------------
  | ESnap !Name                             -- ^ read named snapshot
  | EHit  !Name                             -- ^ true if action was selected by any table

  -- Architecture extension hole -------------------------------------------------
  | EArch !x                                -- ^ this arch's extern grammar (V1Ext / PsaExt / TofinoExt / ...)
  deriving (Eq, Show, Data)

-- | A keyset pattern: one per key column of a parser @select@ (§13.6) or table
-- @entries@ (§13.2.1.3). A keyset element is a /set/ that a key value is matched
-- against (@keyset.contains(key)@) — NOT a value of the column type — so the
-- elaborator builds these structurally instead of coercing patterns to the
-- column type. Operands are elaborated at the column's match type
-- ('Elaborate.keyMatchType', which reduces a serializable-enum column to its
-- underlying type); the per-column split makes arity structural.
data KeysetPattern x
  = KValue  !(Expr x)            -- ^ singleton @{v}@: keys equal to @v@
  | KMask   !(Expr x) !(Expr x)  -- ^ @v &&& m@: keys @k@ with @k & m == v & m@
  | KRange  !(Expr x) !(Expr x)  -- ^ @lo .. hi@: keys @lo <= k <= hi@
  | KDefault                     -- ^ @default@: the universal set
  | KDontCare                    -- ^ @_@: the universal set
  | KSetRef !Ref                 -- ^ a @value_set@ reference: a control-plane-populated set
  deriving (Eq, Show, Data)

--------------------------------------------------------------------------------
-- Register/counter/meter operation grammar (was Core.State)
--------------------------------------------------------------------------------

-- | The shared register/counter/meter operation grammar. The read/write/count/
-- execute semantics are identical across every architecture (they act on the
-- 'StatefulSchemaId'-indexed storage); only the *surface* differs, and that is
-- elaboration: v1model's out-param form @register.read(out dest, idx)@ desugars
-- to @dest := SRegisterRead schema idx@, while PSA/PNA/Tofino's @read(idx)@
-- already returns. So all arches embed this one sub-grammar (via 'EState')
-- rather than repeating it. @r@ is the embedding language's expression type.
data Stateful r
  = SRegisterRead    !StatefulRef !r        -- ^ read(index) -> value
  | SRegisterWrite   !StatefulRef !r !r     -- ^ write(index, value)
  | SCounterCount    !StatefulRef !(Maybe r) -- ^ count(index) / direct count()
  | SMeterExecute    !StatefulRef !r        -- ^ execute(index) -> color
  | SDirectMeterRead !StatefulRef           -- ^ direct_meter.read() -> color
  deriving (Eq, Show, Data)

--------------------------------------------------------------------------------
-- Statements (was Core.Stmt)
--------------------------------------------------------------------------------

-- | The typed Core **statement** IR. Statements carry a 'Location' (no type).
-- Surface sugar is already gone: locals are explicit 'SVarDecl' (and extend Γ
-- during elaboration), out-param extern calls have been desugared to 'SAssign'
-- over value-returning Core/'Stateful'/arch nodes, and the assignment RHS is
-- already coerced to the l-value type (no on-the-fly coercion in the evaluator).
-- @x@ is the architecture extension (see 'EArch').
type Block x = [Stmt x]

data Stmt x = Stmt { sLoc :: !Location, sNode :: !(StmtF x) }
  deriving (Eq, Show, Data)

data StmtF x
  = SVarDecl !Name !ValType !(Maybe (Expr x))       -- ^ local var/const; init coerced to Type, extends Γ
  | SAssign  !(Expr x) !(Expr x)                 -- ^ lvalue := rhs (rhs coerced; incl. desugared out-params)
  | SAssignOp !BinaryOperation !(Expr x) !(Expr x) -- ^ lvalue op= rhs; lvalue resolved/read once
  | SExpr    !(Expr x)                           -- ^ effectful expression (emit/extract/write/extern/table apply/…)
  | SControlApply !Ref ![Expr x]                -- ^ control/parser instance .apply(args)
  | SIf      !(Expr x) !(Stmt x) !(Maybe (Stmt x))
  | SBlock   !(Block x)
  | SSwitch  !(Expr x) ![SwitchCase x]
  | SFor     !(Block x) !(Expr x) !(Block x) !(Stmt x)  -- ^ inits, cond, updates, body
  | SForIn   !Name !ValType !(Expr x) !(Stmt x)     -- ^ for (T n in collection) body
  | SReturn  !(Maybe (Expr x))
  | SExit | SBreak | SContinue
  | SStore   !Name !(Expr x)                     -- ^ instrumentation snapshot capture
  | SLog     !String !(Maybe (Expr x))
  deriving (Eq, Show, Data)

data SwitchLabel x = SLDefault | SLExpr !(Expr x)
  deriving (Eq, Show, Data)

data SwitchCase x = SwitchCase !(SwitchLabel x) !(Maybe (Block x))
  deriving (Eq, Show, Data)

--------------------------------------------------------------------------------
-- Declarations & parser IR (was Core.Decl)
--------------------------------------------------------------------------------

-- | A §18.3 fully-qualified control-plane name: the path of enclosing instance
-- local names, root-first. Packages contribute no component (they are
-- transparent); the root is a pipeline control/parser's type name. Rendered to a
-- dotted 'String' only at the string-keyed runtime boundary (see 'renderFQN').
-- Scheme verified against p4c — see @.plans/section-18-evaluation-plan.md@ §9.8.
newtype FQN = FQN [Name]
  deriving (Eq, Ord, Show, Data)

-- | Render an 'FQN' to its dotted control-plane string (e.g. @"ingress.inner1.t"@).
renderFQN :: FQN -> String
renderFQN (FQN parts) = intercalate "." parts

-- | The @main@ package instantiation resolved to an instantiation tree by the
-- §18.2 instance-graph pass. A 'StageBlock' is an invokable control/parser leaf
-- named by its 'FQN' and carrying its apply-parameter signature (so the driver
-- can build the bus and wire arguments); a 'StagePackage' is a transparent
-- package node bundling its resolved children (e.g. a PSA @IngressPipeline@) —
-- packages contribute no FQN component, so it carries none; a 'StageExtern' is a
-- non-invokable extern-instance leaf (e.g. a PSA @PacketReplicationEngine@) that
-- carries no apply but is retained so the pipeline's positional structure is
-- preserved. v1model produces a flat list of 'StageBlock's; nested arches (PSA)
-- produce 'StagePackage' nesting interleaved with 'StageExtern' leaves.
data StageNode
  = StageBlock   !Location !FQN ![CParam]
  | StagePackage !Location ![StageNode]
  | StageExtern  !Location !FQN
  deriving (Eq, Show, Data)

-- | A whole typed program: the (optional) target architecture, the (optional)
-- concrete target device, plus the runtime-relevant top-level declarations, in
-- source order.
data Program x = Program !(Maybe Architecture) !(Maybe Target) ![Decl x]
  deriving (Eq, Show, Data)

-- | A resolved callable/instance parameter: name, ground type, and direction
-- ('Nothing' = directionless, e.g. a constructor parameter). Default values are
-- resolved at call sites (see 'Elaborate.resolveArgs'), so they
-- do not appear here.
data CParam = CParam
  { cpName     :: !Name
  , cpType     :: !ExprTy              -- ^ value or block (e.g. a @packet_in@ param); never void
  , cpDir      :: !(Maybe Direction)
  , cpOptional :: !Bool                -- ^ @optional (the parameter may be omitted)
  } deriving (Eq, Show, Data)

-- | A top-level (or control/parser-local) runtime declaration.
data Decl x
  = DControl  !(Control x)             -- ^ control block
  | DParser   !(ParserDef x)           -- ^ parser block
  | DAction   !(Action x)              -- ^ action (top-level or control-local)
  | DFunction !(Function x)            -- ^ top-level function (possibly generic)
  | DTable    !(Table x)               -- ^ table (control-local)
  | DInstance !(Instance x)            -- ^ object instantiation (incl. the pipeline @main@)
  | DConst    !Location !Name !ValType !(Expr x)          -- ^ compile-time constant binding
  | DVar      !Location !Name !ValType !(Maybe (Expr x))  -- ^ control/parser-local variable
  | DValueSet !Location !Name ![(KeyMatchKind, ValType)] !Integer  -- ^ value_set: per-column match schema, control-plane capacity (§13.6)
  | DPackage  !Package                                 -- ^ package type declaration (structural; no runtime body)
  deriving (Eq, Show, Data)

-- | A control block: apply/constructor parameters, its runtime-local
-- declarations (tables, actions, instances, consts, vars — in source order, with
-- Γ threaded through them) and its @apply@ body.
data Control x = Control
  { ctrlName       :: !Name
  , ctrlTypeParams :: ![Name]          -- ^ (illegal to have a body + type params; kept for fidelity)
  , ctrlCtorParams :: ![CParam]
  , ctrlParams     :: ![CParam]        -- ^ apply parameters
  , ctrlLocals     :: ![Decl x]
  , ctrlApply      :: !(Block x)
  , ctrlLoc        :: !Location
  } deriving (Eq, Show, Data)

-- | A parser block: like a control, but its body is a set of named 'PState's
-- (each a straight-line block ending in a 'Transition') rather than an @apply@.
data ParserDef x = ParserDef
  { prsName       :: !Name
  , prsTypeParams :: ![Name]
  , prsCtorParams :: ![CParam]
  , prsParams     :: ![CParam]
  , prsLocals     :: ![Decl x]
  , prsStates     :: ![PState x]
  , prsLoc        :: !Location
  } deriving (Eq, Show, Data)

-- | An action: parameters (with directions, for copy-in/out) and its body.
data Action x = Action
  { actName   :: !Name
  , actParams :: ![CParam]
  , actBody   :: !(Block x)
  , actLoc    :: !Location
  } deriving (Eq, Show, Data)

-- | A top-level function. Generic functions keep their type parameters; their
-- body was checked once with those parameters bound as opaque types (§8.24).
data Function x = Function
  { fnName       :: !Name
  , fnTypeParams :: ![Name]
  , fnParams     :: ![CParam]
  , fnReturn     :: !ExprTy            -- ^ value or void
  , fnBody       :: !(Block x)
  , fnLoc        :: !Location
  } deriving (Eq, Show, Data)

-- | An object instantiation: the resolved extern/control/parser/package type
-- head and its (ground) type arguments, the elaborated constructor arguments,
-- and any abstract-method implementations from an object initializer.
data Instance x = Instance
  { instName     :: !Name
  , instTypeHead :: !Name
  , instTypeArgs :: ![TArg Void]
  , instArgs     :: ![Expr x]
  , instInit     :: ![Decl x]          -- ^ abstract-method impls (empty when absent)
  , instLoc      :: !Location
  } deriving (Eq, Show, Data)

-- | A package type declaration. A package has no runtime behaviour — it only
-- composes other instances structurally — so (unlike 'Control'/'ParserDef') it
-- carries no @x@ extension and no body. It survives into Core so the §18.2
-- instance-graph evaluator is a self-contained Core pass: a 'DInstance' whose
-- 'instTypeHead' is a package resolves to its 'Package' and is treated as
-- transparent (no FQN component). Constructor params are kept for completeness;
-- the verified §18.3 naming does not consume them (packages are transparent).
data Package = Package
  { pkgName       :: !Name
  , pkgTypeParams :: ![Name]
  , pkgCtorParams :: ![CParam]
  , pkgLoc        :: !Location
  } deriving (Eq, Show, Data)

-- | A match-action table.
data Table x = Table
  { tblName           :: !Name
  , tblKeys           :: ![TableKey x]
  , tblActions        :: ![ActionRef x]
  , tblActionDefaultOnly :: ![Bool]               -- ^ per-action (aligned to 'tblActions'): @\@defaultonly@ — the action may ONLY be the table's default, so a controller cannot install an entry that selects it. The control-plane action-choice index is constrained to the complement (the installable actions).
  , tblDefault        :: !(Maybe (ActionRef x))   -- ^ @default_action@; 'Nothing' when the table declares none (miss is a no-op)
  , tblDefaultConst   :: !Bool                     -- ^ whether @default_action@ was @const@ (control plane may NOT change it)
  , tblEntries        :: ![Entry x]
  , tblConst          :: !Bool                    -- ^ @const entries@
  , tblLargestPriorityWins :: !Bool               -- ^ @largest_priority_wins@ table property (default 'True'); the convention by which explicit initial-entry priorities are ordered (§14.2.1.4.1)
  , tblSize           :: !(Maybe Integer)
  , tblImplementation :: !(Maybe (TableImpl x))   -- ^ @implementation@: shared action_profile / action_selector (semantics: P3/P4)
  , tblDirectCounter  :: !(Maybe Ref)            -- ^ @counters@: direct_counter instance updated on hit (semantics: P5)
  , tblDirectMeter    :: !(Maybe Ref)            -- ^ @meters@: direct_meter instance updated on hit (semantics: P5)
  , tblTimeout        :: !Bool                    -- ^ @support_timeout@
  , tblLoc            :: !Location
  } deriving (Eq, Show, Data)

-- | A table's @implementation@ property: the shared extern instance that
-- supplies a table's actions — either an action profile (a shared member pool)
-- or an action selector (member groups + a selector hash). The 'Name' references
-- the elaborated extern instance; the matching/selection semantics land in
-- P3/P4. @x@ is the architecture extension (phantom for now, kept consistent with
-- the rest of the 'Table' family and ready to carry constructor arguments).
data TableImpl x
  = ImplActionProfile  !Ref
  | ImplActionSelector !Ref
  deriving (Eq, Show, Data)

-- | One key column: the keyed expression, its match kind, and its optional
-- control-plane name from @name("...").
data TableKey x = TableKey
  { tkExpr      :: !(Expr x)
  , tkMatchKind :: !KeyMatchKind
  , tkControlPlaneName :: !(Maybe Name)
  } deriving (Eq, Show, Data)

-- | The closed, central catalogue of P4 *value* match kinds (core.p4 +
-- arch-declared additions). Their matching semantics are universal; an
-- architecture only enables a subset (see 'Elaborate.ArchElab'.@archMatchKinds@).
data MatchKind
  = MKExact      -- ^ @exact@   — equality
  | MKLpm        -- ^ @lpm@     — longest-prefix; prefix length is the priority
  | MKTernary    -- ^ @ternary@ — masked equality
  | MKRange      -- ^ @range@   — inclusive @a..b@
  | MKOptional   -- ^ @optional@ — present-or-wildcard (matched as ternary)
  deriving (Eq, Show, Data)

-- | A key column's match kind as carried by the IR. @selector@ is **not** a
-- value match (its fields feed an action-selector hash, not entry matching), so
-- it is represented separately as 'SelectorKey' — a non-matching column — rather
-- than as a 'MatchKind'. The real selector semantics are deferred with the
-- action-selector work.
data KeyMatchKind
  = ValueMatch !MatchKind
  | SelectorKey
  deriving (Eq, Show, Data)

-- | A reference to an action with its (compile-time-bound) arguments — used in a
-- table's action list, its @default_action@, and its entries.
data ActionRef x = ActionRef
  { arName :: !Ref
  , arArgs :: ![Expr x]
  } deriving (Eq, Show, Data)

-- | A constant table entry: the key-set expression (tuple / mask / range /
-- don't-care / default), the action to run, an optional priority, and whether it
-- is @const@.
data Entry x = Entry
  { enKeySet   :: ![KeysetPattern x]
  , enAction   :: !(ActionRef x)
  , enPriority :: !(Maybe (Expr x))
  , enConst    :: !Bool
  } deriving (Eq, Show, Data)

-- | A parser state: its straight-line statement block and its terminating
-- transition.
data PState x = PState
  { psName  :: !Name
  , psStmts :: !(Block x)
  , psTrans :: !(Transition x)
  , psLoc   :: !Location
  } deriving (Eq, Show, Data)

-- | A parser state's terminating transition (§13.5–13.6).
data Transition x
  = TDirect !Name                      -- ^ @transition next@ (incl. @accept@/@reject@)
  | TSelect ![Expr x] ![SelectCase x]  -- ^ @transition select(es) { cases }@
  | TNone                              -- ^ no explicit transition in the surface state
  deriving (Eq, Show, Data)

-- | One @select@ arm: the key-set components (matched against the select tuple)
-- and the target state.
data SelectCase x = SelectCase
  { scKeys :: ![KeysetPattern x]
  , scNext :: !Name
  } deriving (Eq, Show, Data)
