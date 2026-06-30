{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Runtime types for the P4 interpreter, parameterized by evaluation mode.
-- This module defines types that work in both concrete (C) and symbolic (S) modes
-- using Grisette's unified interface.
module Foundation.Type
  ( -- * Runtime Type Representation
    VType(..)
  , TyVar(..)
  , ValType
  , OpenVType
  , BType(..)
  , PacketRole(..)
  , TArg(..)
  , BlockType
  , OpenBType
  , ExprTy(..)
  , ResolvedTy(..)
  , substVar
  , unify
  , UnifyErr(..)
  , tyVars
  , Purity(..)
  , ObjectAnnotations(..)
  , noObjectAnnotations
  , CPName(..)
  , resolveCPName
  -- , RunTime(..)
    -- * Architecture Types
  -- , ArchType(..)
  -- , ArchField(..)
  , FieldInit(..)
    -- * Error Types
  , Error
  , benignError
  , P4ErrorName(..)
  , P4Error(..)
  , parserErrorMember
  , InterpError(..)
    -- * Warning Types
  , SimpleWarning(..)
    -- * Re-exports from AST
  , P4.Declaration
  , P4.TypeDeclaration
  , P4.Location
  ) where

import GHC.Generics (Generic)
import Control.Applicative ((<|>))
import Data.Data (Data)
import Data.Void (Void)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Generics (everywhere, mkT)
import Grisette

import qualified Surface.Ast as P4

-- | Side-effect classification of an extern function/method, ordered least to
-- most constrained: @\@noSideEffects@ ⊐ (unannotated), @\@pure@ ⊐ @\@noSideEffects@.
-- 'Ord' encodes that ordering (Impure < NoSideEffects < Pure).
data Purity = Impure | NoSideEffects | Pure
  deriving (Eq, Ord, Show)

-- | The shared control-plane-addressing annotations carried by a named runtime
-- object (extern type / table / action / instance): @\@name@, @\@hidden@,
-- @\@globalname@. Static, elaboration-produced facts; defined here (the shared
-- runtime base) so both the elaboration env and the static context can carry
-- them without a Core-IR dependency.
data ObjectAnnotations = ObjectAnnotations
  { oaControlPlaneName :: !(Maybe String)   -- ^ @name("...")
  , oaHidden           :: !Bool             -- ^ @hidden
  , oaGlobalName       :: !(Maybe String)   -- ^ @globalname("...")
  } deriving (Eq, Show)

-- | No control-plane annotations (the default).
noObjectAnnotations :: ObjectAnnotations
noObjectAnnotations = ObjectAnnotations Nothing False Nothing

-- | A controllable entity's resolved control-plane name (§sec-name-annotations).
-- 'cpnAbsolute' marks an absolute @\@name@ (one starting with a dot, e.g.
-- @\@name(".foo.bar")@), which is not prefixed by the enclosing instance
-- namespace; a relative @\@name@ and the default source identifier are prefixed.
-- 'cpnHidden' (@\@hidden@) removes the entity from the exposed control-plane
-- namespace.
data CPName = CPName
  { cpnName     :: !String
  , cpnAbsolute :: !Bool
  , cpnHidden   :: !Bool
  } deriving (Eq, Show, Data)

-- | Resolve the control-plane name from an entity's annotations, defaulting to
-- its source identifier. A name starting with a dot is absolute. @\@globalname@
-- is accepted as an alias of @\@name@.
resolveCPName :: ObjectAnnotations -> String -> CPName
resolveCPName oa src =
  case oaControlPlaneName oa <|> oaGlobalName oa of
    Just ('.' : nm) -> CPName nm  True  (oaHidden oa)
    Just nm         -> CPName nm  False (oaHidden oa)
    Nothing         -> CPName src False (oaHidden oa)

--------------------------------------------------------------------------------
-- Runtime Type Representation
--------------------------------------------------------------------------------

-- | Value types: the only types a runtime 'Value' can inhabit. @v@ is the
-- type-variable representation — 'Void' post-elaboration (ground 'ValType'),
-- 'TyVar' during elaboration ('OpenVType'). Constructor names are kept identical
-- to the former flat @Type@ so existing @TBool@/@TBits w@/@TStruct n fs@ matches
-- survive; only the no-value/block types and the type variable moved out.
data VType v
  = TBool
  | TBits Integer                          -- ^ bit<W>
  | TInt Integer                           -- ^ int<W>
  | TInteger                               -- ^ int (arbitrary-precision compile-time)
  | TVarbit Integer                        -- ^ varbit<W>
  | TString
  | TStruct String [(String, VType v)]     -- ^ struct name with fields
  | THeader String [(String, VType v)]     -- ^ header name with fields
  | THeaderUnion String [(String, VType v)] -- ^ header_union name with member header types
  | THeaderStack (VType v) Integer         -- ^ header stack: element type and size
  | TTuple [VType v]                       -- ^ tuple of types
  | TList (VType v)                        -- ^ list of type
  | TEnum String [(String, Integer)] (Maybe (VType v))
                                           -- ^ enum: name, members (name -> value),
                                           --   and underlying type when serializable
                                           --   (@enum bit<W> N {..}@); Nothing for a
                                           --   plain enum. Settled at elaboration.
  | TError                                 -- ^ error type (first-class value type)
  | TVar !v                                -- ^ the type-variable hole (was TTypeName)
  deriving (Show, Eq, Ord, Generic, Data, Functor, Foldable, Traversable)
  deriving Mergeable via (Default (VType v))

-- | A generic type-parameter occurrence (the elaboration-time hole payload).
newtype TyVar = TyVar { unTyVar :: String }
  deriving (Show, Eq, Ord, Generic, Data)

-- | A ground value type: groundness (no surviving type variable) is a
-- type-level fact, since 'Void' is uninhabited. This is what a 'Value' has and
-- what a Core node's 'ExprTy' value slot carries.
type ValType = VType Void

-- | An elaboration-time value type that may still carry unsolved type variables.
-- 'Elaborate' grounds these to 'ValType' at the synthesis boundary.
type OpenVType = VType TyVar

-- | No-value / block types (§sec-default-values: "some types do not have default
-- values, e.g. extern types, parser types, control types, package types"). Never
-- the type of a runtime 'Value'; appears only in declaration/instantiation/
-- type-argument positions and on a Core instance-handle node. Parameterized by
-- the same value-type-variable representation @v@ as 'VType', so a generic block
-- type (e.g. @Parser\<H\>@ with @H@ unbound) is representable during elaboration
-- ('OpenBType') and ground afterwards ('BlockType').
data BType v
  = BParser  String [TArg v]    -- ^ parser type (§7.2.1): name + type arguments
  | BControl String [TArg v]    -- ^ control type: name + type arguments
  | BPackage String [TArg v]    -- ^ package type: name + type arguments
  | BExtern  String [TArg v]    -- ^ extern object type (§7.2.1): name + type arguments (e.g. @Register\<T, I\>@)
  | BPacket  !PacketRole        -- ^ core.p4 @packet_in@ / @packet_out@ (§7.2.1): a role-typed packet object, carried at runtime by 'Handle.HPacket'
  | BSet     (VType v)          -- ^ set over an element value type (§7.2.4): a value_set reference
  deriving (Show, Eq, Ord, Generic, Data, Functor, Foldable, Traversable)

-- | The two core.p4 packet objects, by role. A packet is a BLOCK (an extern
-- object, §7.2.1), never a value: 'BPacket' types it, 'Handle.HPacket' handles
-- it at runtime. There is exactly one buffer per role (input ⇄ @rtPacket@,
-- output ⇄ @rtOutputPacket@); every multi-buffer case (egress re-parse,
-- resubmit/recirc, mirror payload) is handled sequentially.
data PacketRole = PacketIn | PacketOut
  deriving (Show, Eq, Ord, Generic, Data)

deriving via (Default PacketRole) instance Mergeable PacketRole

-- | A type-argument position (a generic specialization argument, a package
-- argument): value or block.
data TArg v = TAVal !(VType v) | TABlk !(BType v)
  deriving (Show, Eq, Ord, Generic, Data, Functor, Foldable, Traversable)

-- | A ground block type (no surviving type variable): what a runtime instance
-- 'Handle' and a Core node's 'ExprTy' block slot carry.
type BlockType = BType Void

-- | An elaboration-time block type that may still carry unsolved value-type
-- variables (e.g. a generic package's @Parser\<H\>@ constructor-parameter type).
type OpenBType = BType TyVar

-- | The type slot of a Core node ('Core.Ann'). A genuine value carries 'TVal';
-- effectful/void nodes carry 'TVoid'; an instance-handle node ('EInstance'/
-- 'EConstruct') carries 'TBlock'. Block types never appear in a value position,
-- so the former @TVoid@-placeholder fakery for instance references is gone.
data ExprTy
  = TVal !ValType
  | TVoid
  | TBlock !BlockType
  deriving (Show, Eq, Ord, Generic, Data)

-- | The elaborator's working expression type: the OPEN sibling of the ground
-- 'ExprTy'. Synthesis/resolution operate here (a generic body carries value-type
-- variables); the ground 'ExprTy' on a Core node is materialised only at node
-- construction (see @Elaborate.Base.groundExprTy@). Lives here (not in the
-- elaborator) so the runtime extern-signature types ('Runtime.Env') can carry
-- open method/parameter types.
data ResolvedTy = RVal !OpenVType | RBlk !OpenBType | RVoid
  deriving (Show, Eq, Ord, Generic, Data)

-- | 'Void' is uninhabited (the @TVar Void@ branch is unreachable), so its
-- 'Mergeable' is derived structurally from its empty 'Generic' representation —
-- it exists only so @'Default' ('VType' 'Void')@ derives 'Mergeable' for
-- 'ValType'-carrying runtime values (e.g. a header stack's element type).
deriving via (Default Void) instance Mergeable Void

-- | Ground block/arg types are 'Mergeable' (they ride on Core nodes / runtime
-- handles); the open elaboration-time variants live in the pure 'Either'
-- elaborator and need none.
deriving via (Default BlockType)   instance Mergeable BlockType
deriving via (Default (TArg Void)) instance Mergeable (TArg Void)

--------------------------------------------------------------------------------
-- Substitution & unification (elaboration-time; the single source of truth)
--------------------------------------------------------------------------------

-- | Apply a (fully-resolved) value-type-variable substitution everywhere in any
-- elaboration-time structure that carries open value types — 'OpenVType',
-- 'OpenBType', @'TArg' 'TyVar'@, or a compound built from them. One total
-- traversal via "Data.Generics" replaces the two divergent hand-written
-- @substType@/@applySubst@; "forgot an arm" is impossible, and value-vars nested
-- inside block types are substituted for free. The substitution's range is
-- assumed already ground/final, so a single bottom-up pass suffices.
substVar :: Data a => Map TyVar OpenVType -> a -> a
substVar sub = everywhere (mkT go)
  where
    go :: OpenVType -> OpenVType
    go (TVar v) = Map.findWithDefault (TVar v) v sub
    go t        = t

-- | Why two open value types failed to unify.
data UnifyErr
  = UMismatch OpenVType OpenVType   -- ^ incompatible heads
  | UOccurs   TyVar OpenVType       -- ^ infinite type (occurs check)
  deriving (Show, Eq)

-- | Robinson unification over open value types (replaces the partial
-- @matchType@). Symmetric and complete over the value-type structure; the caller
-- (generic-call inference) handles the @TInteger@-literal adaptation before
-- calling, so untyped-int adaptation is not baked in here.
unify :: OpenVType -> OpenVType -> Either UnifyErr (Map TyVar OpenVType)
unify = go Map.empty
  where
    go s a0 b0 =
      let a = walk s a0; b = walk s b0
      in case (a, b) of
        (TVar u, TVar v) | u == v        -> Right s
        (TVar u, t)                      -> bind s u t
        (t, TVar v)                      -> bind s v t
        (TBool, TBool)                   -> Right s
        (TBits m, TBits n)     | m == n  -> Right s
        (TInt m, TInt n)       | m == n  -> Right s
        (TInteger, TInteger)             -> Right s
        (TVarbit m, TVarbit n) | m == n  -> Right s
        (TString, TString)               -> Right s
        (TError, TError)                 -> Right s
        (TStruct n1 fs1, TStruct n2 fs2)           | n1 == n2 -> goFields s fs1 fs2
        (THeader n1 fs1, THeader n2 fs2)           | n1 == n2 -> goFields s fs1 fs2
        (THeaderUnion n1 fs1, THeaderUnion n2 fs2) | n1 == n2 -> goFields s fs1 fs2
        (THeaderStack e1 k1, THeaderStack e2 k2)   | k1 == k2 -> go s e1 e2
        (TList e1, TList e2)                                  -> go s e1 e2
        (TTuple ts1, TTuple ts2) | length ts1 == length ts2  -> goList s ts1 ts2
        (TEnum n1 _ _, TEnum n2 _ _)               | n1 == n2 -> Right s
        _                                                    -> Left (UMismatch a b)
    -- resolve a type's variable head through the current substitution
    walk s (TVar v) | Just t <- Map.lookup v s = walk s t
    walk _ t                                    = t
    bind s v t
      | occurs s v t = Left (UOccurs v t)
      | otherwise    = Right (Map.insert v t s)
    occurs s v = any (\u -> u == v || maybe False (occurs s v) (Map.lookup u s)) . tyVars
    goFields s fs1 fs2
      | map fst fs1 == map fst fs2 = goList s (map snd fs1) (map snd fs2)
      | otherwise                  = Left (UMismatch (TStruct "" fs1) (TStruct "" fs2))
    goList s xs ys = foldr (\(x, y) acc -> acc >>= \s' -> go s' x y) (Right s) (zip xs ys)

-- | The free value-type variables of any open type structure (an 'OpenVType',
-- an 'OpenBType', a @'TArg' 'TyVar'@), via its derived 'Foldable'.
tyVars :: Foldable t => t TyVar -> [TyVar]
tyVars = foldr (:) []

--------------------------------------------------------------------------------
-- Architecture Types
--------------------------------------------------------------------------------

-- | Field initialization category for architecture-provided types.
data FieldInit
  = Input    -- ^ Receives input: symbolic or concrete based on mode
  | Undef    -- ^ Uninitialized (output field, set by program)
  deriving (Show, Eq)

-- | Field specification for architecture types.
data ArchField = ArchField
  { afName  :: String      -- ^ Field name
  , afType  :: ValType     -- ^ Field type (TBits n or TBool)
  , afInit  :: FieldInit   -- ^ Initialization category
  }
  deriving (Show, Eq)

-- | Architecture-provided type: bundles P4 type declaration with field info.
data ArchType = ArchType
  { atDecl   :: P4.TypeDeclaration  -- ^ P4 AST type declaration
  , atFields :: [ArchField]         -- ^ Fields with initialization info
  }
  deriving (Show, Eq)

--------------------------------------------------------------------------------
-- Execution Mode
--------------------------------------------------------------------------------

-- -- | Runtime mode for register semantics
-- data RunTime
--   = Intra  -- ^ Intra-packet: registers initialized with fresh symbolic values
--   | Inter  -- ^ Inter-packet: sparse registers with lazy 0-initialization
--   deriving (Show, Eq)

--------------------------------------------------------------------------------
-- Error Types
--------------------------------------------------------------------------------

-- | Combined error type
type Error = Either P4Error InterpError

-- | P4 source-level error member name, e.g. @error.InvalidHeaderValue@.
newtype P4ErrorName = P4ErrorName { unP4ErrorName :: String }
  deriving (Show, Eq, Ord, Generic)
  deriving (Mergeable, SymEq) via (Default P4ErrorName)

-- | P4-specific errors (packet processing)
data P4Error
  = PacketTooShort
  | StackOutOfBounds
  | AssertFailed              -- ^ v1model assert(false)
  | NamedP4Error P4ErrorName
  deriving (Show, Eq, Ord, Generic)
  deriving Mergeable via (Default P4Error)

-- | The @error.<Member>@ that a parser outcome records as
-- @ParserModel.parseError@ (P4-16 §"The Parser abstract machine"): 'Nothing' is
-- @accept@ (@error.NoError@); a reject carries its error. Inverse of the
-- 'P4Error' construction in the @verify@/@extract@/@select@ reject paths.
parserErrorMember :: Maybe P4Error -> P4ErrorName
parserErrorMember Nothing                 = P4ErrorName "NoError"
parserErrorMember (Just PacketTooShort)   = P4ErrorName "PacketTooShort"
parserErrorMember (Just StackOutOfBounds) = P4ErrorName "StackOutOfBounds"
parserErrorMember (Just (NamedP4Error n)) = n

instance EvalSym P4ErrorName where
  evalSym _ _ = id

instance ExtractSym P4ErrorName where
  extractSymMaybe _ = Just emptySet

instance SubstSym P4ErrorName where
  substSym _ _ = id

-- | Interpreter errors
data InterpError
  = LexprNotFound
  | InterpError String                -- ^ General interpreter error with message
  | ErrorContext String InterpError   -- ^ Error with context annotation
  | UndefinedBehavior String          -- ^ P4 undefined behavior detected
  | AssumptionViolated                -- ^ A 'symAssume' precondition failed (path pruned, not a bug)
  | BadInput String                   -- ^ A harness-supplied input is inconsistent with an input invariant (e.g. an egress timestamp before the arrival instant). A genuine fault, distinct from 'AssumptionViolated' — it is the inputs that are ill-formed, not a pruned path.
  deriving (Show, Generic)
  deriving Mergeable via (Default InterpError)

-- | Whether an 'Error' is a /benign/ path outcome rather than an abstraction
-- failure. P4 source-level errors ('P4Error': @PacketTooShort@,
-- @StackOutOfBounds@, named @error@ values) are defined P4 behaviour, and
-- 'AssumptionViolated' marks a path pruned by 'symAssume'. Neither is a property
-- counterexample nor a modelling fault, so the verification engine treats them as
-- safe terminations; only genuine interpreter faults are "bad".
benignError :: Error -> Bool
benignError (Left _p4Error)            = True
benignError (Right AssumptionViolated) = True
benignError (Right _interpError)       = False

-- | EvalSym for P4Error: no symbolic fields.
instance EvalSym P4Error where
  evalSym _ _ = id

-- | EvalSym for InterpError: no symbolic fields.
instance EvalSym InterpError where
  evalSym _ _ = id

-- | Route Grisette verification conditions into the interpreter error channel,
-- so the real 'symAssume' prunes ill-formed paths (e.g. the packet
-- well-formedness invariant) through the real-failure layer.
instance TransformError VerificationConditions Error where
  transformError AssumptionViolation = Right AssumptionViolated
  transformError AssertionViolation  = Right (InterpError "assertion violation")

-- | EvalSym for SimpleWarning: no symbolic fields.
instance EvalSym SimpleWarning where
  evalSym _ _ = id

--------------------------------------------------------------------------------
-- Warning Types
--------------------------------------------------------------------------------

-- | A simple warning: field path and source location.
-- The SymBool reachability condition is tracked separately during branch merging.
data SimpleWarning = SimpleWarning
  { swField    :: String            -- ^ Field path, e.g. "hdr.ipv4.srcAddr"
  , swLocation :: Maybe P4.Location -- ^ Source location of the access
  }
  deriving (Show, Eq)
