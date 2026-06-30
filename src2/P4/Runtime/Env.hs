{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Environment and scope management for the P4 interpreter.
-- This module provides the Config and Env types along with operations
-- for variable lookup, scope management, and declaration registration.
module Runtime.Env
  ( -- * Error Throwing
    interpError
  , undefinedBehavior
    -- * Environment Types
  , Env(..)
  , AssocMap
  , ScopedMap
  , Lookup(..)
  , lookup
  , lookupConfig
  , Loc(..)
  , Cell(..)
  , VarValues(..)
  , ObjectNames(..)
  , StaticBinding(..)
  , ObjectGraph(..)
  , LocalExternState(..)
  , LocalExternObject(..)
  , ChecksumObject(..)
  , ChecksumDepositTarget(..)
  , StaticContext(..)
  , ObjectDenotation(..)
  , ExternType(..)
  , ExternMethod(..)
  , ExternParam(..)
  , EvalContext(..)
  , Callable
  , CallExit(..)
  , TableDenotation(..)
  , TableShape(..)
  , TableAction(..)
  , CPInputModel(..)
  , ActionLifetime(..)
  , DirectCounterSite(..)
  , RunConfig(..)
  , CPFanoutModel(..)
  , MissingInputPolicy(..)
  , symbolNameWithNamespace
  , EvalI
  , Store(..)
  , Snapshot(..)
  , RuntimeState(..)
  , Config
  , EvalConfig
  , EvalC
  , EvalCStep
  , Step(..)
  , TableName
  , ControlPlaneInput(..)
  , ReplicationConfig(..)
  , Replica(..)
  , MirrorSession(..)
  , emptyReplicationConfig
  , ActionName
  , ParamName
  , ColPattern(..)
  , ActionChoice(..)
  , ApplyWitness(..)
  , WitnessId(..)
  , InstalledEntry(..)
  , EntryAction(..)
  , TableRules(..)
  , CPTables(..)
  , ValueSetRules(..)
  , ValueSetEntry(..)
  , ControlPlaneState(..)
  , MeterParams(..)
  , MeterConfig(..)
  , lookupMeterConfig
  , initialControlPlane
  , PersistentState(..)
    -- * Control-plane configuration
  , emptyControlPlaneInput
  , ControlPlaneNameRole(..)
  , controlPlaneNameMatches
  , controlPlaneTableNameMatches
  , controlPlaneKeyNameMatches
  , controlPlaneActionNameMatches
  , isNoActionName
    -- * Environment Construction
  , emptyEnv
  , emptyConfig
  , emptyConfigWithMaxEmits
  , emptyLocalExternState
  , defaultMaxEmits
    -- * Variable Operations
  , addVar
  , allocValue
  , addCompileTimeVar
  , addAlias
  , varValues
  , objectNames
  , scopedNameCandidates
  , lookupScopedObjectName
  , objectIdOf
  , updateVar
  , updateLoc
  , updateVarInOuterScope
  , snapshotFromConfig
    -- * Snapshot Operations (Store/ESnap)
  , storeSnapshot
    -- * Scope Management
  , pushScope
  , popScope
  , withScope
    -- * Control Context Management
  , pushControlContext
  , popControlContext
  , getQualifiedTableName
    -- * Declaration Registration
  , addTypeDecl
  , addControl
  , addParser
  , addAction
  , addTable
  , addFunction
  , lookupStatefulSchemaStatic
  , resolveStatefulSchemaId
    -- * Declaration Lookup
  , envActionDecls
  , envControlDecls
  , envTableDecls
  , envFunctionDecls
    -- * Error Declarations
  , addErrors
    -- * Persistent State (Inter-packet)
  , emptyPersistentState
  , getPersistentState
  , setPersistentState
  , lookupPersistentStatefulObject
  , updatePersistentStatefulObject
  ) where

import Prelude hiding (lookup)
import Data.Char (isDigit)
import Data.List (intercalate, isPrefixOf, isSuffixOf, nub, stripPrefix, tails)
import GHC.Generics (Generic)
import Grisette
import Grisette.Unified
import qualified Grisette.Unified as U

import Foundation.Type
import Runtime.Value
import Runtime.Object
import Runtime.Monad
import Foundation.Stateful
import Runtime.Stateful.Lane (StatefulObject)
import Runtime.Stateful.Instance (ExternInstance(..))
import Runtime.Target (DirectCounterSite(..), TargetModel)

import qualified Surface.Ast as P4
import Runtime.ArchState (ArchState(..), emptyArchState)
import Foundation.Ref (StageNode, KeyMatchKind, Ref, refScope, refName, RefScope(..))

-- | Throw an interpreter error with proper merging for symbolic mode.
interpError :: forall mode context state a. EvalMode mode
            => String -> I mode context state a
interpError msg = throwRealError (Right (InterpError msg))

undefinedBehavior :: forall mode context state a. EvalMode mode
                  => String -> I mode context state a
undefinedBehavior msg = throwRealError (Right (UndefinedBehavior msg))

--------------------------------------------------------------------------------
-- Environment Types
--------------------------------------------------------------------------------

-- | Grisette-friendly finite map represented as an association list.
-- This keeps map-shaped data mergeable by the existing list-based strategies.
type AssocMap key value = [(key, value)]

-- | Stack of association maps used for lexical scopes.
-- The head of the list is the innermost scope.
type ScopedMap key value = [AssocMap key value]

class Lookup map where
  type LookupKey map
  type LookupValue map

  lookupMaybe :: map -> LookupKey map -> Maybe (LookupValue map)

  lookupEither :: Show (LookupKey map) => map -> LookupKey map -> Either String (LookupValue map)
  lookupEither entries key =
    case lookupMaybe entries key of
      Just value -> Right value
      Nothing -> Left $ "lookup: not found: " ++ show key

lookup :: forall mode context state map. (EvalMode mode, Lookup map, Show (LookupKey map))
       => map -> LookupKey map -> I mode context state (LookupValue map)
lookup entries key =
  case lookupEither entries key of
    Right value -> return value
    Left msg -> interpError msg

lookupConfig :: forall mode context map. (EvalMode mode, Lookup map, Show (LookupKey map))
             => (RuntimeState mode -> map) -> LookupKey map -> I mode context (RuntimeState mode) (LookupValue map)
lookupConfig project key = do
  cfg <- get
  lookup (project cfg) key

instance Eq key => Lookup [(key, value)] where
  type LookupKey [(key, value)] = key
  type LookupValue [(key, value)] = value

  lookupMaybe [] _ = Nothing
  lookupMaybe ((key', value):rest) key
    | key == key' = Just value
    | otherwise = lookupMaybe rest key

instance Eq key => Lookup [[(key, value)]] where
  type LookupKey [[(key, value)]] = key
  type LookupValue [[(key, value)]] = value

  lookupMaybe [] _ = Nothing
  lookupMaybe (scope:rest) key =
    case lookupMaybe scope key of
      Just value -> Just value
      Nothing -> lookupMaybe rest key

-- | Runtime-only lexical environment.
data Env (mode :: EvalModeTag) = Env
  { envVarScopes      :: ScopedMap String Loc
  , envControlContext :: [String]
  }
  deriving (Generic)

newtype Loc = Loc Int
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default Loc)

newtype ChecksumDepositTarget = ChecksumDepositTarget
  { csumDepositTargetPath :: (Loc, [String])
  }
  deriving (Eq, Show, Generic)
  deriving Mergeable via (Default ChecksumDepositTarget)

data ChecksumObject (mode :: EvalModeTag) = ChecksumObject
  { csumAccum   :: Value mode
  , csumDeposit :: Maybe ChecksumDepositTarget
  }
  deriving (Generic)

data LocalExternObject (mode :: EvalModeTag)
  = LocalChecksum (ChecksumObject mode)
  deriving (Generic)

newtype LocalExternState (mode :: EvalModeTag) = LocalExternState
  { unLocalExternState :: [(ObjectId, LocalExternObject mode)]
  }
  deriving (Generic)

emptyLocalExternState :: LocalExternState mode
emptyLocalExternState = LocalExternState []

data StaticBinding
  = StaticFunction P4.Declaration
  | StaticAction P4.Declaration
  | StaticControl P4.Declaration
  | StaticParser P4.Declaration
  | StaticTable P4.Declaration
  | StaticValueSet P4.Declaration
  | StaticObjectName ObjectId
  deriving (Eq, Show)

data ObjectGraph = ObjectGraph
  { ogBindings :: ScopedMap String ObjectId
  }
  deriving (Eq, Show)

-- | An @x@-erased denotation of a P4 callable — a top-level function/action or
-- a control/parser instance's @apply@ — built once by the Core binding pass and
-- stored in the static context (exactly as 'scExternDispatch'/'scAfterExtract'
-- store interpreter closures). The arch extension @x@ is captured inside the
-- closure, so the type is @x@-free and the substrate stays @x@-free.
--
-- The closure takes the caller-evaluated argument values and returns how the
-- callee terminated ('CallExit') plus, per argument position, the copy-out value
-- to write back (@Just@ for @out@/@inout@ parameters, @Nothing@ otherwise). The
-- copy-in/out calling convention (P4 §6.8) is applied by the invoker on EVERY
-- termination path — including @exit@/@reject@ — driven by this list; the invoker
-- then re-raises a propagating abort ('Exited'/'Rejected') after copy-out.
type Callable (mode :: EvalModeTag) =
  [Bound mode] -> EvalI mode (CallExit mode, [Maybe (Value mode)])

-- | How a callable terminated, threaded back to the invoker so it can apply
-- copy-out (P4 §6.8) on every exit path and then re-raise a propagating abort.
-- 'Returned' is the normal/@return@ exit (carrying the result value); 'Exited' is
-- an @exit@ statement (unwinds to the enclosing top-level control); 'Rejected' is
-- a parser @reject@ (unwinds to the top-level parser). 'callWithArgs' copies out
-- the writebacks for all three, then re-raises 'Exited'/'Rejected' so the abort
-- propagates to the stage boundary rather than being swallowed at each callee.
data CallExit (mode :: EvalModeTag)
  = Returned !(Value mode)
  | Exited
  | Rejected !P4Error
  deriving (Generic)

deriving via (Default (CallExit mode))
  instance Mergeable (Value mode) => Mergeable (CallExit mode)

-- | An @x@-erased denotation of a control-local table's @apply()@: given the
-- call site's @ApplySiteId@ (carried as a 'String' so the substrate stays free
-- of the Core IR), it runs the match-action and returns the apply-result struct
-- @{hit; miss; action_run}@. Built by the Core binding pass and stored in
-- 'scTables', reinstated per static scope alongside 'scCallables'. Kept separate
-- from 'Callable' because a table apply has no copy-in/out argument writebacks —
-- it produces the result struct and records an observation slot instead.
data TableDenotation (mode :: EvalModeTag) = TableDenotation
  { tdShape :: !TableShape                            -- ^ control-plane facet (read by the configurator)
  , tdApply :: !(String -> EvalI mode (Value mode))   -- ^ data-plane facet: run the match-action at a call site
  }

-- | One action selectable by a table, pairing its two names explicitly so no
-- consumer has to guess which spelling it holds: 'taIdentity' is the
-- fully-qualified identity name (the action decl key and the installed
-- 'C.Ref'); 'taControlName' is the fully-qualified control-plane name a
-- controller addresses. They differ once @\@name@ or direct invocation is in
-- play; for ordinary actions they coincide.
data TableAction = TableAction
  { taIdentity    :: !P4.Name     -- ^ FQ identity name = action decl key / installed 'C.Ref'
  , taControlName :: !P4.Name     -- ^ FQ control-plane name the controller addresses
  , taParamTypes  :: ![ValType]   -- ^ directionless (control-plane) parameter types
  } deriving (Eq, Show, Generic)
    deriving Mergeable via (Default TableAction)

-- | The control-plane–facing shape of a table: everything a controller needs to
-- mint entries, with the program's @x@ erased. Projected from the 'Core.Table'
-- declaration at bind time; the dual of the @apply@ closure it travels with.
data TableShape = TableShape
  { tsControlName :: !P4.Name                 -- ^ FQ control-plane table name
  , tsKeys    :: ![(KeyMatchKind, ValType)]   -- ^ per key column: match kind + the column's type
  , tsKeyNames :: ![Maybe P4.Name]         -- ^ per key column: source dotted-path name (for control-plane key resolution), or 'Nothing' if not a plain field path
  , tsActions :: ![TableAction]              -- ^ per action: identity + control name + control-plane (directionless) param types
  , tsInstallable :: ![Bool]                 -- ^ per action (aligned to 'tsActions'): whether a controller may install an entry selecting it (i.e. NOT @\@defaultonly@). The abstract action-choice index ('acWhich') is constrained to these indices.
  , tsSize    :: !(Maybe Integer)          -- ^ @size@ (open-entry capacity)
  , tsLpw     :: !Bool                     -- ^ @largest_priority_wins@ (the rank convention)
  , tsImpl    :: !(Maybe (P4.Name, Int))   -- ^ @implementation@: shared action_profile/selector instance name + member-pool size
  } deriving (Eq, Show)

-- | The control-plane table model — the verification axis, carried as the spine
-- of the folded 'ControlPlaneInput'. 'CPByEntries' is the control-plane-AWARE
-- model (a real match-action rule set, mutated by the controller language);
-- usable both concretely and symbolically. 'CPByActions' is the
-- control-plane-INDEPENDENT abstraction (each table collapses to one symbolic
-- action choice), carrying its only knob, the inter-packet 'ActionLifetime'; it
-- is symbolic-only by construction (the GADT pins it to @'S@). One global model
-- for the whole plane.
data CPInputModel (mode :: EvalModeTag) where
  CPByEntries :: CPInputModel mode
  CPByActions :: !ActionLifetime -> CPInputModel 'S

deriving stock instance Show (CPInputModel mode)
deriving stock instance Eq   (CPInputModel mode)

-- | The inter-packet lifetime of the abstract control plane, meaningful ONLY in
-- the 'CPByActions' model: 'Fixed' rolls one arbitrary action choice once and
-- freezes it across the trace (a forall-static-config parameter, part of the
-- k-induction inductive state); 'Fresh' re-rolls it every packet (a per-packet
-- arbitrary input, not inductive state).
data ActionLifetime = Fixed | Fresh
  deriving (Eq, Show)

-- | How the control-plane-configured fan-out (multicast replicas, clone/mirror
-- @session -> port@) is sourced. NOT the 'C/'S execution mode: 'FanoutConcrete'
-- enumerates the GIVEN fan-out data in 'ControlPlaneInput'; 'FanoutSymbolic'
-- models an UNKNOWN control plane as fresh bounded symbolic slots (the @Int@ is
-- the hard replica bound K), symbolic-only by construction. Same axis as tables'
-- "concrete entries vs symbolic model", scoped to fan-out.
data CPFanoutModel (mode :: EvalModeTag) where
  FanoutConcrete :: CPFanoutModel mode
  FanoutSymbolic :: !Int -> CPFanoutModel 'S

deriving stock instance Show (CPFanoutModel mode)
deriving stock instance Eq   (CPFanoutModel mode)

-- | Fixed per-run execution/verification knobs (a read-only input, so it lives
-- in 'EvalContext'). The control-plane and fan-out models moved to
-- 'ControlPlaneInput'; what remains are the hard bounds, the per-step symbol
-- namespace, and the missing-input policy.
data RunConfig = RunConfig
  { rcRecircBound :: Int            -- ^ hard recirculation re-entry limit
  , rcSymbolNamespace :: String     -- ^ root namespace for per-step (packet/ephemeral) symbols
  , rcMissingPolicy   :: MissingInputPolicy
    -- ^ How a read of an UNPROVIDED architecture-input field is handled.
    -- 'Permissive' seeds a mode-dependent default in its place (verification's
    -- universally-quantified input); 'Strict' seeds a 'VMissingInput' sentinel so
    -- that *using* it (not merely leaving it unread) raises a MissingInput error.
  }
  deriving (Eq, Show)

-- | How a read of an UNPROVIDED architecture-input field (one not supplied in the
-- 'PacketInput' metadata) is treated. Enforced lazily at the use site (see
-- 'VMissingInput' + the @demand@ hook): an unprovided-but-unused field never
-- errors under either policy.
--
--   * 'Permissive' — substitute a mode-dependent default (a fresh defined-symbolic
--     value in @'S@, a defined zero in @'C@). This keeps the verification path's
--     "inputs are universally quantified" behaviour as the default.
--   * 'Strict' — seed a 'VMissingInput' sentinel; the first *use* (an operator
--     operand) raises a MissingInput error naming the field.
data MissingInputPolicy = Permissive | Strict
  deriving (Eq, Show)

-- | Runtime projection of a user-defined extern parameter (C2-opt-3): the
-- elaboration-side 'Core.Decl.CParam' re-expressed in runtime-native terms so
-- the static context can carry it without depending on the Core IR.
data RuntimeExternParam = RuntimeExternParam
  { repName     :: !String
  , repType     :: !ValType
  , repDir      :: !(Maybe P4.Direction)
  , repOptional :: !Bool
  } deriving (Eq, Show)

-- | Runtime projection of an extern method or free-function signature.
data RuntimeExternMethod = RuntimeExternMethod
  { remName       :: !String
  , remTypeParams :: ![String]
  , remReturn     :: !ValType
  , remParams     :: ![RuntimeExternParam]
  , remAbstract   :: !Bool
  , remPurity     :: !Purity
  } deriving (Eq, Show)

-- | Runtime projection of a user-defined extern object type. Control-plane
-- annotations (@name etc.) stay in the elaboration environment (a control-plane,
-- not eval, concern), so they are deliberately not carried here.
data RuntimeExternType = RuntimeExternType
  { retTypeParams :: ![String]
  , retMethods    :: ![RuntimeExternMethod]
  , retCtors      :: ![[RuntimeExternParam]]
  } deriving (Eq, Show)

-- | A user-defined extern parameter signature (name, ground type, direction,
-- @optional). The single home for extern parameters — built by the elaborator,
-- read by the static context and the call-elaboration type-checker. The type is
-- a full 'ResolvedTy' (mirroring 'Param'): an extern constructor parameter may be
-- block-typed (e.g. @Hash(CRCPolynomial poly)@, @RegisterAction(Register reg)@).
data ExternParam = ExternParam
  { epName     :: !String
  , epType     :: !ResolvedTy
  , epDir      :: !(Maybe P4.Direction)
  , epOptional :: !Bool
  } deriving (Eq, Show)

-- | A user-defined extern method or free-function signature (overloads are kept
-- as lists by the owning type / the free-function map).
data ExternMethod = ExternMethod
  { emName       :: !String
  , emTypeParams :: ![String]
  , emReturn     :: !ResolvedTy
  , emParams     :: ![ExternParam]
  , emAbstract   :: !Bool          -- ^ the @abstract@ form (body supplied at instantiation)
  , emPurity     :: !Purity        -- ^ @pure / @noSideEffects
  } deriving (Eq, Show)

-- | A user-defined extern object type: its (possibly generic) type parameters,
-- its methods (overloads as a flat list), its constructor parameter lists, and
-- its control-plane annotations. A forward declaration has empty methods/ctors.
data ExternType = ExternType
  { etTypeParams :: ![String]
  , etMethods    :: ![ExternMethod]
  , etCtors      :: ![[ExternParam]]
  , etAnns       :: !ObjectAnnotations
  } deriving (Eq, Show)

-- | The runtime denotation of one instantiated object's initializer, keyed by
-- 'ObjectId' in 'scObjectInits'. Holds the abstract-method implementations and
-- any stateful object bound at construction (e.g. the @Register@ a TNA
-- @RegisterAction@ is constructed over, T3-A). One per-instance record, so
-- per-instance facts extend it rather than spawning parallel 'ObjectId' maps.
data ObjectDenotation (mode :: EvalModeTag) = ObjectDenotation
  { odMethods       :: AssocMap String (Callable mode)  -- ^ abstract-method bodies, by method name
  , odBoundRegister :: Maybe StatefulSchemaId           -- ^ the @Register@ bound at construction ('Nothing' unless a RegisterAction)
  }

data StaticContext (mode :: EvalModeTag) = StaticContext
  { scProgram              :: Maybe P4.Program
  , scArchitecture         :: Maybe P4.Architecture
  , scBindings             :: ScopedMap String StaticBinding
  , scCompileTimeValues    :: ScopedMap String (Value mode)
  , scTypes                :: AssocMap String P4.TypeDeclaration
  , scPackageTypes         :: AssocMap String [String]
  , scExternTypes          :: AssocMap String ExternType         -- ^ user-defined extern object types
  , scExternFns            :: AssocMap String [ExternMethod]      -- ^ user-defined free extern functions (overloads)
  , scErrors               :: [String]
  , scObjectGraph          :: ObjectGraph
  , scExternInstances      :: AssocMap StatefulSchemaId ExternInstance
    -- ^ per-instance (monomorphized) elaborated stateful externs; the single
    -- source the runtime consults to seed ('Driver.instantiate') and to
    -- dispatch the SState register/counter/meter grammar (resolved by carrier
    -- id, name from 'eiName', counter repr from 'eiShape').
  , scDirectCounterOwners  :: AssocMap String (String, Maybe Integer)
    -- ^ direct counter instance FQN -> (owner table FQN, owner table declared
    -- size). Computed once from the monomorphized tables' @tblDirectCounter@ /
    -- @tblSize@; consumed by 'Driver.instantiate' to dimension a direct
    -- counter's cell array to its owner table's entry count (§3 of the
    -- extern-instance refactor).
  , scTarget               :: TargetModel
    -- ^ the selected @(architecture, target)@ device description, read as
    -- ambient context: the elaborator's static facts ('asProfile') and the
    -- evaluator's interpreted behavior (drop, register-init, direct-counter
    -- site, undefined-value verdicts, …).
  , scExternDispatch       :: Maybe (String -> [P4.Argument] -> ArchState mode
                                -> Maybe (EvalI mode (Value mode, ArchState mode)))
  , scAfterExtract         :: Maybe (Value mode -> EvalI mode ())
  , scCallables            :: AssocMap String (Callable mode)
  , scObjectInits          :: AssocMap ObjectId (ObjectDenotation mode)
    -- ^ per-instance object-initializer denotation, keyed by the instance's
    -- 'ObjectId': the abstract-method implementations and any stateful object
    -- bound at construction. The single per-instance record (rather than a
    -- parallel map per fact).
  , scTables               :: AssocMap String (TableDenotation mode)
  , scValueSets            :: AssocMap String ([(KeyMatchKind, ValType)], Integer)   -- ^ value_set name -> (per-column match schema, control-plane capacity) (§13.6)
  , scStages               :: [StageNode]                          -- ^ §18.2 resolved pipeline tree (FQN-named control/parser leaves)
  }

data EvalContext (mode :: EvalModeTag) = EvalContext
  { ecStatic       :: StaticContext mode
  , ecControlPlane :: ControlPlaneInput mode
  , ecRunConfig    :: RunConfig
  , ecSymbolNamespace :: String
  , ecInputPort :: Maybe (GetSomeWordN mode)
    -- ^ (T2) The current packet's ingress port — an immutable, read-only
    -- per-packet INPUT supplied by the harness (NOT minted by the architecture,
    -- NOT branch-varying state). Injected per step by 'Driver.stepP4' via
    -- 'localEvalContext' and consumed by the arch's input seeding
    -- (@V1Model.seedStdInput@). 'Nothing' only outside a packet step (a driver
    -- bug if read there).
  , ecInputMeta :: AssocMap String (Value mode)
    -- ^ (T2) The current packet's provided architecture-input metadata, keyed by
    -- (flat) arch field name. A field present here is "provided"; a field absent
    -- is governed by 'rcMissingPolicy' at the seed site. Also injected per step
    -- by 'Driver.stepP4'.
  , ecDirectCounterSlot :: Maybe Int
    -- ^ The currently-running table entry's slot index, pushed via
    -- 'localEvalContext' around each row's action run in 'Eval.applyRows'. A
    -- @DirectCounter.count()@ reads it to address the matched entry's cell
    -- (PSA), and the v1model apply auto-update uses the same slot. 'Nothing'
    -- outside a table-entry action (a @count()@ there is a program/driver bug).
  , ecTime :: GetInteger mode
    -- ^ (T2) The current packet's arrival instant — an immutable, read-only
    -- per-packet INPUT. Supplied by the harness ('PacketInput.piTime') or, when
    -- absent, defaulted to the step index by 'Driver.stepP4', which injects it
    -- per step via 'localEvalContext'. The single clock spine: arch timestamp
    -- metadata ('FromClock') and meter token refill both read it.
  , ecSnapshotSeeds :: AssocMap String (Value mode)
    -- ^ Read-only, per-run pre-seeded snapshots: the verification @forall@
    -- binders, each a frozen rigid symbolic value keyed by its snapshot name.
    -- An 'Core.ESnap' read falls back here when the name is absent from the
    -- per-step 'rtSnapshots' capture table, so a binder survives the per-step
    -- 'emptyConfig' reset and stays the same symbolic constant across every step
    -- (universally quantified). Empty (@[]@) on every non-verification run.
  }

symbolNameWithNamespace :: String -> String -> String
symbolNameWithNamespace "" name = name
symbolNameWithNamespace namespace name = namespace ++ "." ++ name

data Store (mode :: EvalModeTag) = Store
  { storeNextLoc :: Int
  , storeCells   :: AssocMap Loc (Cell mode)
  }
  deriving (Generic)

-- | A store cell (the P3 location model, hybrid form). Non-aggregate scalars
-- stay a plain 'Value' (0-dimensional, no field path); aggregates
-- (header / struct / header_union — and, until the stack migration lands,
-- *not* header stacks) shred into a lane 'Object' carrying its 'Carrier' so the
-- value<->lanes seam can reassemble it. A nested-field write addresses one lane
-- directly (no functional spine rebuild). Both arms are 'Mergeable' (the
-- carrier is structurally identical across branches of the same variable), so
-- 'Mergeable' derives with no hand-written strategy.
data Cell (mode :: EvalModeTag)
  = Scalar (Value mode)
  | Object Carrier (StatefulObject mode)
  | Stack Integer (GetInteger mode) Carrier (StatefulObject mode)
      -- ^ Header stack: capacity, nextIndex (not position-indexed), element
      -- carrier (cKeyWidth covers depth's address bits, cElemType = the element
      -- header), and the position-indexed lane object. A symbolic @stk[i]@ is
      -- one array select.
  | Record [(String, Cell mode)]
      -- ^ A struct/tuple that *contains* a header stack (which cannot be a flat
      -- 'Object'): a tree of sub-cells, one per field. Stack-free aggregates
      -- stay a flat 'Object'.
  deriving (Generic)

-- | Concrete mode never branches symbolically, so (like 'Value'/'Env'/'Store')
-- the concrete cell uses 'NoStrategy'; the symbolic cell derives its strategy
-- structurally via 'Default'. A mode-polymorphic @deriving via Default@ cannot
-- be discharged because the @Stack@/@Scalar@ arms carry @GetInteger mode@ /
-- @Value mode@, whose 'Mergeable' is only available under the unified-mode
-- constraint chain; splitting per mode mirrors the carrier types it wraps.
instance Mergeable (Cell 'C) where
  rootStrategy = NoStrategy

deriving via (Default (Cell 'S))
  instance Mergeable (Cell 'S)

data Snapshot (mode :: EvalModeTag) = Snapshot
  { snapEnv   :: Env mode
  , snapStore :: Store mode
  }

-- | Persistent state for inter-packet semantics.
-- Contains stateful extern objects that survive across packet processing.
data PersistentState (mode :: EvalModeTag) = PersistentState
  { psStatefulObjects :: AssocMap StatefulSchemaId (StatefulObject mode)
  }
  deriving (Generic)

newtype VarValues (mode :: EvalModeTag) = VarValues (Config mode)

newtype ObjectNames (mode :: EvalModeTag) = ObjectNames ObjectGraph

-- | Branch-merged runtime state only.
data RuntimeState (mode :: EvalModeTag) = RuntimeState
  { rtEnv               :: Env mode
  , rtStore             :: Store mode
  , rtStoreScopeMarks   :: [Int]
    -- ^ Stack of @storeNextLoc@ high-water marks, one per live scope. Pushed by
    -- 'pushScope', consumed by 'popScope' to reclaim scope-local store cells and
    -- reset @storeNextLoc@. Keeps the store branch-symmetric so table hit/miss
    -- arms merge into a single Union leaf instead of splitting by list length.
  , rtControlPlane      :: ControlPlaneState mode
    -- ^ The live control-plane table configuration: mutated between packets by a
    -- control-plane program ('ControlPlane.CPProgram'), read by the table-apply
    -- evaluator. Switch-lifetime, like 'rtPersistentState'.
  , rtPacket            :: Packet mode
  , rtOutputPacket      :: Maybe (EmittedPacket mode)
  , rtParserError       :: Maybe P4Error
    -- ^ The most recent parser outcome: @Nothing@ when the parser accepted (no
    -- error), @Just e@ when it rejected with error @e@. Seeded @Nothing@ at each
    -- parser entry. Architecture-neutral; an arch entry maps it into its own
    -- @parser_error@ metadata field and applies the target's reject disposition.
  , rtPersistentState   :: Maybe (PersistentState mode)
  , rtLocalExternState  :: LocalExternState mode
  , rtSnapshots         :: AssocMap String (Value mode)
  , rtArchState         :: ArchState mode
  , rtEgress            :: [OutCopy mode]
  , rtStepIndex         :: Int
    -- ^ Packet index within a temporal trace (switch-lifetime, like
    -- 'rtPersistentState'): 'stepP4' reads it to derive the per-step namespace,
    -- then stores @+1@; preserved across the per-packet reset.
  }
  deriving (Generic)

type Config mode = RuntimeState mode

type EvalConfig mode =
  ( EvalModeFull mode
  , U.EvalModeArray mode
  , BV (U.GetSomeWordN mode)
  , DivOr (U.GetInteger mode)
  , Mergeable (Config mode)
  , Mergeable (Cell mode)
  , Mergeable (OutCopy mode)
  )

type EvalI mode a = I mode (EvalContext mode) (RuntimeState mode) a

-- | The control-flow evaluation constraint. @EvalC@ is the plain evaluation
-- config; @EvalCStep@ additionally requires the mode-specific trace-construction
-- capability ('HasTrace'). (Successor of the old @P4semantics.Control@ synonyms;
-- the control driver itself is now the Core 'Eval'.)
type EvalC mode = EvalConfig mode

type EvalCStep mode = (EvalC mode, HasTrace mode (Config mode))
-- data Step mode = Step P4.Location [Step mode] (Env mode)

--------------------------------------------------------------------------------
-- Environment Construction
--------------------------------------------------------------------------------

-- | Create an empty environment with a single empty scope.
emptyEnv :: Env mode
emptyEnv = Env
  { envVarScopes = [[]]
  , envControlContext = []
  }

-- | Default maximum number of emit() calls allowed.
defaultMaxEmits :: Int
defaultMaxEmits = 128

-- | Create an empty configuration with the given mode.
-- Note: diagnostics are handled via WriterT in the monad stack, not stored in Config.
emptyConfig :: forall mode. EvalModeBase mode => Config mode
emptyConfig = emptyConfigWithMaxEmits defaultMaxEmits

-- | Create an empty configuration with a custom maxEmits value.
emptyConfigWithMaxEmits :: forall mode. EvalModeBase mode => Int -> Config mode
emptyConfigWithMaxEmits _maxEmits = U.withMode @mode
    (RuntimeState
      { rtEnv = emptyEnv
      , rtStore = emptyStore
      , rtStoreScopeMarks = []
      , rtControlPlane = ControlPlaneState (ByEntries [] []) [] []
      , rtPacket = emptyPacketCursor @mode
      , rtOutputPacket = Nothing
      , rtParserError = Nothing
      , rtPersistentState = Nothing
      , rtLocalExternState = emptyLocalExternState
      , rtSnapshots = []
      , rtArchState = emptyArchState
      , rtEgress = []
      , rtStepIndex = 0
      })
    (RuntimeState
      { rtEnv = emptyEnv
      , rtStore = emptyStore
      , rtStoreScopeMarks = []
      , rtControlPlane = ControlPlaneState (ByEntries [] []) [] []
      , rtPacket = emptyPacketCursor @mode
      , rtOutputPacket = Nothing
      , rtParserError = Nothing
      , rtPersistentState = Nothing
      , rtLocalExternState = emptyLocalExternState
      , rtSnapshots = []
      , rtArchState = emptyArchState
      , rtEgress = []
      , rtStepIndex = 0
      })

-- | Create an empty persistent state.
emptyPersistentState :: PersistentState mode
emptyPersistentState = PersistentState
  { psStatefulObjects = []
  }

emptyStore :: Store mode
emptyStore = Store
  { storeNextLoc = 0
  , storeCells = []
  }

snapshotFromConfig :: Config mode -> Snapshot mode
snapshotFromConfig cfg = Snapshot
  { snapEnv = rtEnv cfg
  , snapStore = rtStore cfg
  }

--------------------------------------------------------------------------------
-- Snapshot Operations (for Store/ESnap instrumentation)
--------------------------------------------------------------------------------

-- | Store a snapshot value. New values prepend to the list.
storeSnapshot :: String -> Value mode -> Config mode -> Config mode
storeSnapshot name val cfg = cfg { rtSnapshots = (name, val) : rtSnapshots cfg }

--------------------------------------------------------------------------------
-- Variable Operations
--------------------------------------------------------------------------------

-- | Add a variable to the current (innermost) scope.
-- If the variable already exists in the current scope, it is replaced.
addVar :: String -> Cell mode -> Config mode -> Config mode
addVar name val cfg =
  let (loc, store') = allocValue val (rtStore cfg)
  in cfg
      { rtEnv = (rtEnv cfg) { envVarScopes = insertScope name loc (envVarScopes (rtEnv cfg)) }
      , rtStore = store'
      }

-- | Add a compile-time-known binding to the immutable static context.
addCompileTimeVar :: String -> Value mode -> StaticContext mode -> StaticContext mode
addCompileTimeVar name val sc =
  sc { scCompileTimeValues = insertScope name val (scCompileTimeValues sc) }

addAlias :: String -> Loc -> Config mode -> Config mode
addAlias name loc cfg =
  cfg { rtEnv = (rtEnv cfg) { envVarScopes = insertScope name loc (envVarScopes (rtEnv cfg)) } }

insertScope :: Eq key => key -> value -> ScopedMap key value -> ScopedMap key value
insertScope name val [] = [[(name, val)]]
insertScope name val (scope:rest) = ((name, val) : filter ((/= name) . fst) scope) : rest

varValues :: Config mode -> VarValues mode
varValues = VarValues

objectNames :: StaticContext mode -> ObjectNames mode
objectNames = ObjectNames . scObjectGraph

scopedNameCandidates :: Config mode -> String -> [String]
scopedNameCandidates cfg name =
  if qualifiedName == name
    then [name]
    else [qualifiedName, name]
  where
    qualifiedName = getQualifiedTableName cfg name

lookupScopedObjectName :: Config mode -> StaticContext mode -> String -> Maybe ObjectId
lookupScopedObjectName cfg staticEnv objectName =
  firstObjectName (scopedNameCandidates cfg objectName)
  where
    firstObjectName [] = Nothing
    firstObjectName (candidate : rest) =
      case lookupMaybe (objectNames staticEnv) candidate of
        Just oid -> Just oid
        Nothing -> firstObjectName rest

instance Lookup (VarValues mode) where
  type LookupKey (VarValues mode) = String
  type LookupValue (VarValues mode) = Cell mode

  lookupMaybe (VarValues cfg) name = do
    loc <- lookupMaybe (envVarScopes (rtEnv cfg)) name
    lookupMaybe (storeCells (rtStore cfg)) loc

  lookupEither (VarValues cfg) name =
    case lookupMaybe (envVarScopes (rtEnv cfg)) name of
      Nothing -> Left $ "lookup: variable not found: " ++ show name
      Just loc ->
        case lookupMaybe (storeCells (rtStore cfg)) loc of
          Just cell -> Right cell
          Nothing -> Left $ "lookup: dangling variable location for " ++ show name ++ ": " ++ show loc

instance Lookup (ObjectNames mode) where
  type LookupKey (ObjectNames mode) = String
  type LookupValue (ObjectNames mode) = ObjectId

  lookupMaybe (ObjectNames graph) name =
    lookupMaybe (ogBindings graph) name

  lookupEither objects name =
    case lookupMaybe objects name of
      Just oid -> Right oid
      Nothing -> Left $ "lookup: object name not found: " ++ show name

-- | The object seam: resolve a post-monomorphization object 'Ref' to its runtime
-- 'ObjectId' against the canonical instance-graph 'ObjectGraph' bindings. The
-- ref's name is final (bare for a 'Shared' top-level instance, FQN for a freshened
-- 'Generative' one). A residual 'Generative' ref, or a name with no identity, is
-- an invariant violation and fails loud — never a defaulting lookup.
objectIdOf :: ObjectGraph -> Ref -> ObjectId
objectIdOf _  ref
  | Generative <- refScope ref =
      error ("objectIdOf: unsubstituted generative object ref reached the eval seam: " ++ refName ref)
objectIdOf og ref =
  case lookupMaybe (ogBindings og) (refName ref) of
    Just oid -> oid
    Nothing  -> error ("objectIdOf: no object identity for resolved reference '" ++ refName ref ++ "'")

-- | Update a variable in the scope where it is defined.
updateVar :: forall mode context. (EvalMode mode, Mergeable (Config mode))
          => String -> Cell mode -> I mode context (Config mode) ()
updateVar name val = do
  cfg <- get
  loc <- lookup (envVarScopes (rtEnv cfg)) name
  updateLoc @mode @context loc val

updateLoc :: forall mode context. (EvalMode mode, Mergeable (Config mode))
          => Loc -> Cell mode -> I mode context (Config mode) ()
updateLoc loc val = do
  cfg <- get
  case updateStore loc val (rtStore cfg) of
    Nothing -> interpError $ "updateLoc: location not found: " ++ show loc
    Just store' -> do
      put $ cfg { rtStore = store' }
      mrgReturn ()

-- | Update a variable in the outer scope (skip the current scope).
-- Used for out/inout parameter semantics.
updateVarInOuterScope :: forall mode context. (EvalMode mode, Mergeable (Config mode))
                      => String -> Cell mode -> I mode context (Config mode) ()
updateVarInOuterScope name val = do
  cfg <- get
  case envVarScopes (rtEnv cfg) of
    [] -> interpError "updateVarInOuterScope: no outer scope"
    [_] -> interpError "updateVarInOuterScope: no outer scope"
    current:outer:rest ->
      case lookupMaybe outer name of
        Just loc ->
          case updateStore loc val (rtStore cfg) of
            Nothing -> interpError $ "updateVarInOuterScope: location not found: " ++ show loc
            Just store' -> do
              put $ cfg { rtStore = store' }
              mrgReturn ()
        Nothing -> do
          let (loc, store') = allocValue val (rtStore cfg)
              outer' = (name, loc) : filter ((/= name) . fst) outer
          put $ cfg
            { rtEnv = (rtEnv cfg) { envVarScopes = current : outer' : rest }
            , rtStore = store'
            }
          mrgReturn ()

allocValue :: Cell mode -> Store mode -> (Loc, Store mode)
allocValue val store =
  let loc = Loc (storeNextLoc store)
  in ( loc
     , store
         { storeNextLoc = storeNextLoc store + 1
         , storeCells = (loc, val) : storeCells store
         }
     )

updateStore :: Loc -> Cell mode -> Store mode -> Maybe (Store mode)
updateStore loc val store = do
  cells' <- go (storeCells store)
  pure store { storeCells = cells' }
  where
    go [] = Nothing
    go ((loc', oldVal):rest)
      | loc == loc' = Just ((loc, val) : rest)
      | otherwise = ((loc', oldVal) :) <$> go rest

--------------------------------------------------------------------------------
-- Scope Management
--------------------------------------------------------------------------------

-- | Push a new empty scope onto the variable stack.
pushScope :: forall mode context. (EvalMode mode, Mergeable (Config mode))
          => I mode context (Config mode) ()
pushScope = do
  cfg <- get
  put $ cfg
    { rtEnv = (rtEnv cfg)
        { envVarScopes = [] : envVarScopes (rtEnv cfg)
        }
    , rtStoreScopeMarks = storeNextLoc (rtStore cfg) : rtStoreScopeMarks cfg
    }
  mrgReturn ()

-- | Pop the top scope from the variable stack.
popScope :: forall mode context. (EvalMode mode, Mergeable (Config mode))
         => I mode context (Config mode) ()
popScope = do
  cfg <- get
  let env' = (rtEnv cfg) { envVarScopes = drop 1 (envVarScopes (rtEnv cfg)) }
  put $ case rtStoreScopeMarks cfg of
    (mark : marks) ->
      let st = rtStore cfg
      in cfg
        { rtEnv = env'
        , rtStore = st
            { storeNextLoc = mark
            , storeCells = filter (\(Loc i, _) -> i < mark) (storeCells st)
            }
        , rtStoreScopeMarks = marks
        }
    [] -> cfg { rtEnv = env' }
  mrgReturn ()

-- | Run an action in a fresh scope.
--
-- Control aborts preserve state, so they must pop the dynamic scope before
-- propagating. Real errors are intentionally not caught here; they stay in the
-- rollback-style error layer.
withScope :: forall mode context a. (EvalMode mode, Mergeable (Config mode))
          => I mode context (Config mode) a -> I mode context (Config mode) a
withScope action = do
  pushScope @mode
  result <- action `catchControl` \abort -> do
    popScope @mode
    throwControl abort
  popScope @mode
  return result

--------------------------------------------------------------------------------
-- Control Context Management
--------------------------------------------------------------------------------

-- | Push a control name onto the context stack.
pushControlContext :: forall mode context. (EvalMode mode, Mergeable (Config mode))
                   => String -> I mode context (Config mode) ()
pushControlContext name = do
  cfg <- get
  put $ cfg { rtEnv = (rtEnv cfg) { envControlContext = name : envControlContext (rtEnv cfg) } }
  mrgReturn ()

-- | Pop the top control name from the context stack.
popControlContext :: forall mode context. (EvalMode mode, Mergeable (Config mode))
                  => I mode context (Config mode) ()
popControlContext = do
  cfg <- get
  put $ cfg { rtEnv = (rtEnv cfg) { envControlContext = drop 1 (envControlContext (rtEnv cfg)) } }
  mrgReturn ()

-- | Get the fully qualified table name using the current control context.
-- Context stack is innermost-first, so we reverse to get Outer.Inner.table format.
getQualifiedTableName :: Config mode -> String -> String
getQualifiedTableName cfg tableName =
  case envControlContext (rtEnv cfg) of
    [] -> tableName
    ctx -> intercalate "." (reverse ctx) ++ "." ++ tableName

--------------------------------------------------------------------------------
-- Declaration Registration
--------------------------------------------------------------------------------

-- | Add a type declaration to the static context.
addTypeDecl :: String -> P4.TypeDeclaration -> StaticContext mode -> StaticContext mode
addTypeDecl name td sc = sc { scTypes = (name, td) : scTypes sc }

addStaticBinding :: String -> StaticBinding -> StaticContext mode -> StaticContext mode
addStaticBinding name binding sc =
  sc { scBindings = insertScope name binding (scBindings sc) }

-- | Add a control or parser declaration to the environment.
addControl :: String -> P4.Declaration -> StaticContext mode -> StaticContext mode
addControl name decl = addStaticBinding name (StaticControl decl)

-- | Add a parser declaration to the environment.
addParser :: String -> P4.Declaration -> StaticContext mode -> StaticContext mode
addParser name decl = addStaticBinding name (StaticParser decl)

-- | Add an action declaration to the environment.
addAction :: String -> P4.Declaration -> StaticContext mode -> StaticContext mode
addAction name decl = addStaticBinding name (StaticAction decl)

-- | Add a table declaration to the environment.
addTable :: String -> P4.Declaration -> StaticContext mode -> StaticContext mode
addTable name decl = addStaticBinding name (StaticTable decl)

-- | Add a function declaration to the environment.
addFunction :: String -> P4.Declaration -> StaticContext mode -> StaticContext mode
addFunction name decl = addStaticBinding name (StaticFunction decl)

lookupStatefulSchemaStatic :: StatefulSchemaId -> StaticContext mode -> Either String ExternInstance
lookupStatefulSchemaStatic schemaId sc =
  case lookupMaybe (scExternInstances sc) schemaId of
    Just inst -> Right inst
    Nothing -> Left $ "lookupStatefulSchemaStatic: unknown stateful schema: " ++ show schemaId

resolveStatefulSchemaId
  :: StatefulKind
  -> String
  -> StaticContext mode
  -> Either String StatefulSchemaId
resolveStatefulSchemaId kind name sc =
  let schemaId = statefulSchemaId kind name
  in case lookupStatefulSchemaStatic schemaId sc of
      Right _ -> Right schemaId
      Left err ->
        case nub
          [ candidateId
          | (candidateId, candidate) <- scExternInstances sc
          , eiKind candidate == kind
          , eiName candidate == name
              || dotQualifiedSuffix name (eiName candidate)
              || dotQualifiedSuffix (eiName candidate) name
          ]
        of
          [candidateId] -> Right candidateId
          [] -> Left err
          candidateIds ->
            Left $ "resolveStatefulSchemaId: ambiguous stateful schema "
                ++ show (kind, name, candidateIds)

--------------------------------------------------------------------------------
-- Declaration Lookup
--------------------------------------------------------------------------------

staticDecls :: (StaticBinding -> Maybe P4.Declaration) -> StaticContext mode -> [(String, P4.Declaration)]
staticDecls project sc =
  [ (name, decl)
  | scope <- scBindings sc
  , (name, binding) <- scope
  , Just decl <- [project binding]
  ]

envActionDecls :: StaticContext mode -> [(String, P4.Declaration)]
envActionDecls = staticDecls $ \case
  StaticAction decl -> Just decl
  _ -> Nothing

envControlDecls :: StaticContext mode -> [(String, P4.Declaration)]
envControlDecls = staticDecls $ \case
  StaticControl decl -> Just decl
  StaticParser decl -> Just decl
  _ -> Nothing

envTableDecls :: StaticContext mode -> [(String, P4.Declaration)]
envTableDecls sc =
  [ (name, decl)
  | scope <- scBindings sc
  , (name, StaticTable decl) <- scope
  ]

envFunctionDecls :: StaticContext mode -> [(String, P4.Declaration)]
envFunctionDecls = staticDecls $ \case
  StaticFunction decl -> Just decl
  _ -> Nothing

--------------------------------------------------------------------------------
-- Error Declarations
--------------------------------------------------------------------------------

-- | Add error members to the environment.
-- Error members are accumulated (new ones appended to end) to maintain stable indices.
-- Standard P4 errors (NoError, PacketTooShort, etc.) should be registered first.
addErrors :: [String] -> StaticContext mode -> StaticContext mode
addErrors names sc = sc { scErrors = scErrors sc ++ newNames }
  where
    -- Only add names that aren't already registered
    existing = scErrors sc
    newNames = filter (`notElem` existing) names

--------------------------------------------------------------------------------
-- Parser Reject Tracking
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- Persistent State (Inter-packet)
--------------------------------------------------------------------------------

-- | Get the persistent state from config.
getPersistentState :: Config mode -> Maybe (PersistentState mode)
getPersistentState = rtPersistentState

-- | Set the persistent state in config.
setPersistentState :: Maybe (PersistentState mode) -> Config mode -> Config mode
setPersistentState ps cfg = cfg { rtPersistentState = ps }

lookupPersistentStatefulObject
  :: StatefulSchemaId -> PersistentState mode -> Either String (StatefulObject mode)
lookupPersistentStatefulObject schemaId ps =
  case lookupMaybe (psStatefulObjects ps) schemaId of
    Just object -> Right object
    Nothing ->
      Left $ "lookupPersistentStatefulObject: stateful object not found: "
          ++ show schemaId

updatePersistentStatefulObject
  :: StatefulSchemaId
  -> StatefulObject mode
  -> PersistentState mode
  -> Either String (PersistentState mode)
updatePersistentStatefulObject schemaId object ps = do
  updated <- updateList schemaId object (psStatefulObjects ps)
  Right ps { psStatefulObjects = updated }
  where
    updateList :: Eq key => key -> value -> AssocMap key value -> Either String (AssocMap key value)
    updateList _ _ [] = Left $ "updatePersistentStatefulObject: stateful object not found: " ++ show schemaId
    updateList key value ((k, oldV):rest)
      | key == k = Right ((k, value) : rest)
      | otherwise = ((k, oldV) :) <$> updateList key value rest

--------------------------------------------------------------------------------
-- Mergeable Instances
--------------------------------------------------------------------------------

-- | Mergeable instance for Env in concrete mode.
-- In concrete mode, there's no symbolic branching, so we use NoStrategy.
instance Mergeable (Env 'C) where
  rootStrategy = NoStrategy

deriving via (Default (Env 'S))
  instance Mergeable (Env 'S)

instance Mergeable (Store 'C) where
  rootStrategy = NoStrategy

deriving via (Default (Store 'S))
  instance Mergeable (Store 'S)

deriving via (Default (ChecksumObject 'S))
  instance Mergeable (ChecksumObject 'S)

deriving via (Default (LocalExternObject 'S))
  instance Mergeable (LocalExternObject 'S)

deriving via (Default (LocalExternState 'S))
  instance Mergeable (LocalExternState 'S)

-- | Mergeable instance for RuntimeState in concrete mode.
instance Mergeable (RuntimeState 'C) where
  rootStrategy = NoStrategy

deriving via (Default (RuntimeState 'S))
  instance Mergeable (RuntimeState 'S)

-- | Mergeable instance for PersistentState in concrete mode.
instance Mergeable (PersistentState 'C) where
  rootStrategy = NoStrategy

deriving via (Default (PersistentState 'S))
  instance Mergeable (PersistentState 'S)

--------------------------------------------------------------------------------
-- Show Instances (Concrete Mode)
--------------------------------------------------------------------------------

-- | Show instance for Env in concrete mode.
-- Uses standalone deriving since Value contains type families.
deriving instance Show (Env 'C)
deriving instance Show (Cell 'C)
deriving instance Show (Store 'C)
deriving instance Show (Snapshot 'C)
deriving instance Show (ChecksumObject 'C)
deriving instance Show (LocalExternObject 'C)
deriving instance Show (LocalExternState 'C)

-- | Show instance for Config in concrete mode.
instance Show (RuntimeState 'C) where
  show cfg = "RuntimeState { rtEnv = " ++ show (rtEnv cfg)
          ++ ", rtStore = " ++ show (rtStore cfg)
          ++ ", rtOutputPacket = " ++ show (rtOutputPacket cfg)
          ++ ", rtPersistentState = " ++ show (rtPersistentState cfg)
          ++ ", rtLocalExternState = " ++ show (rtLocalExternState cfg)
          ++ ", rtSnapshots = " ++ show (rtSnapshots cfg)
          ++ ", rtArchState = " ++ show (rtArchState cfg)
          ++ " }"

-- | Show instance for PersistentState in concrete mode.
deriving instance Show (PersistentState 'C)

-- | Source or control-plane table name.
type TableName = String

type ActionName = String
type ParamName = String

-- | A control-plane match pattern for one key column, mode-polymorphic: the dual
-- of a Core 'Core.KeysetPattern' once its operands are evaluated to values.
-- 'CExact' is an exact\/lpm value, 'CMask' a ternary @value &&& mask@, 'CRange' a
-- @lo .. hi@ range, 'CWild' a don't-care.
data ColPattern (mode :: EvalModeTag)
  = CExact !(Value mode)
  | CMask  !(Value mode) !(Value mode)
  | CRange !(Value mode) !(Value mode)
  | CWild
  deriving (Generic)

deriving via (Default (ColPattern mode))
  instance Mergeable (Value mode) => Mergeable (ColPattern mode)

-- | A control-plane action selection: which action of the table's action list
-- runs ('acWhich' — a concrete index, or a symbolic one with eager semantics over
-- the list) together with the control-plane-supplied argument data per action.
-- 'acWhich' is a bare 'U.GetInteger' index (the definedness bit a 'Value' would
-- carry is meaningless — the controller always picks a defined action).
data ActionChoice (mode :: EvalModeTag) = ActionChoice
  { acWhich :: !(U.GetInteger mode)
  , acData  :: !(AssocMap ActionName [Value mode])
  }
  deriving (Generic)

deriving via (Default (ActionChoice mode))
  instance (Mergeable (Value mode), Mergeable (U.GetInteger mode))
    => Mergeable (ActionChoice mode)

-- | A realized control-plane table entry: the runtime dual of a Core 'Core.Entry'
-- with every operand already evaluated to a 'Value'. 'eInstalled' carries the
-- presence bit as DATA (true in concrete mode; @i < numInstalled@ in symbolic
-- mode), so the evaluator pure-reads it rather than fabricating it. 'eRank' is the
-- regime rank (lpm prefix length \/ numeric priority) — a bare 'U.GetInteger', as
-- a rank is always a defined integer.
data InstalledEntry (mode :: EvalModeTag) = InstalledEntry
  { eInstalled :: !(U.GetBool mode)
  , eKey       :: ![ColPattern mode]
  , eRank      :: !(U.GetInteger mode)
  , eAction    :: !(EntryAction mode)
  }
  deriving (Generic)

deriving via (Default (InstalledEntry mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode), Mergeable (U.GetInteger mode))
    => Mergeable (InstalledEntry mode)

-- | An installed entry's action: either a direct action choice ('ActDirect',
-- the normal table case) or an index into the table's shared action_profile\/
-- action_selector member pool ('ActMember' — the dual of P4Runtime's member
-- reference). The pool is keyed by the profile instance, so several tables that
-- share a profile share its members.
data EntryAction (mode :: EvalModeTag)
  = ActDirect !(ActionChoice mode)
  | ActMember !(U.GetInteger mode)
  deriving (Generic)

deriving via (Default (EntryAction mode))
  instance (Mergeable (Value mode), Mergeable (U.GetInteger mode))
    => Mergeable (EntryAction mode)

-- | A table's control-plane configuration in the entries model: its installed
-- entries plus an optional settable @default_action@ ('trDefault' — 'Nothing'
-- falls back to the program's initial\/@const@ default).
data TableRules (mode :: EvalModeTag) = TableRules
  { trEntries :: ![InstalledEntry mode]
  , trDefault :: !(Maybe (ActionChoice mode))
  }
  deriving (Generic)

deriving via (Default (TableRules mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode), Mergeable (U.GetInteger mode))
    => Mergeable (TableRules mode)

-- | One 'ByActions' table-apply outcome: the full resolved entry the abstract
-- apply chose, retained so a refutation model can be reified into a concrete
-- 'ByEntries' entry that reproduces it, and so the functional-consistency
-- constraint (equal key ⇒ equal entry) can be stated over it. Every apply mints
-- and records its own entry: the lookup key, the (fresh) hit bit, and the minted
-- action choice (index + per-action data over all the table's actions).
data ApplyWitness (mode :: EvalModeTag) = ApplyWitness
  { awTable :: !TableName                           -- ^ the table this apply resolved
  , awKey   :: ![Value mode]                        -- ^ the lookup key the packet presented at this apply
  , awHit   :: !(U.GetBool mode)                    -- ^ the abstract row hit (ran the choice) vs missed (default)
  , awWhich :: !(U.GetInteger mode)                 -- ^ the chosen action index (eager over the table action list)
  , awData  :: !(AssocMap ActionName [Value mode])  -- ^ the chosen per-action control-plane data (all actions)
  }
  deriving (Generic)

deriving via (Default (ApplyWitness mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode), Mergeable (U.GetInteger mode))
    => Mergeable (ApplyWitness mode)

-- | The identity of one 'ByActions' apply occurrence: which apply site
-- ('wiSite') in which epoch ('wiStep'). First-class (rather than a concatenated
-- @site.step.N@ string) so the functional-consistency scope can bucket
-- witnesses by epoch directly — 'Fixed' is one bucket over the whole trace,
-- 'Fresh' is one bucket per 'wiStep' — and Slice-2 counterexample synthesis can
-- lay out per-epoch @piControl@ by the same axis.
data WitnessId = WitnessId { wiSite :: !String, wiStep :: !Int }
  deriving (Eq, Ord, Show, Generic)

deriving via (Default WitnessId) instance Mergeable WitnessId

-- | The live control-plane table configuration: the dual of symbolic table input,
-- threaded as state and read by the table-apply evaluator. Globally one model —
-- 'ByEntries' is the match-action rule set (the full add\/remove\/modify\/
-- set-default command surface) together with the shared action_profile\/selector
-- member pools (keyed by the profile instance name, so tables sharing a profile
-- share its members); 'ByActions' is the abstract "just an action" model: each
-- table-apply mints its own action choice and records the full resolved entry as a
-- per-apply 'ApplyWitness' (keyed by apply-site + step). The functional-consistency
-- constraint over those witnesses (equal key ⇒ equal entry) is what makes the
-- abstraction a sound over-approximation; its scope (whole trace vs per epoch)
-- realizes the 'Fixed'\/'Fresh' lifetime.
data CPTables (mode :: EvalModeTag)
  = ByEntries !(AssocMap TableName (TableRules mode)) !(AssocMap P4.Name [ActionChoice mode])
  | ByActions !(AssocMap WitnessId (ApplyWitness mode))
  deriving (Generic)

deriving via (Default (CPTables mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode), Mergeable (U.GetInteger mode))
    => Mergeable (CPTables mode)

-- | One installed value_set member: a presence bit ('vseInstalled' — true in
-- concrete mode, @i < numInstalled@ in symbolic mode) and its match pattern,
-- one 'ColPattern' per column (a singleton for a scalar value_set, several for a
-- tuple value_set). The dual of an 'InstalledEntry' for the keyless §13.6 surface.
data ValueSetEntry (mode :: EvalModeTag) = ValueSetEntry
  { vseInstalled :: !(U.GetBool mode)
  , vsePattern   :: ![ColPattern mode]
  }
  deriving (Generic)

deriving via (Default (ValueSetEntry mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode))
    => Mergeable (ValueSetEntry mode)

-- | A value_set's control-plane membership: the installed member slots a
-- @select@ on the set tests against.
newtype ValueSetRules (mode :: EvalModeTag) = ValueSetRules { vsEntries :: [ValueSetEntry mode] }
  deriving (Generic)

deriving via (Default (ValueSetRules mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode))
    => Mergeable (ValueSetRules mode)

-- | A meter's rate/burst configuration. Which marker an instance uses is an
-- architecture fact ('sbMeterAlgo'), not a control-plane choice: the controller
-- supplies the rate numbers and the arch fact selects the constructor. All rates
-- are tokens per @ecTime@ tick; all burst sizes are bucket caps.
data MeterParams mode
  = TrTCMParams   -- ^ RFC 2698 two-rate three-colour marker (committed + peak rates).
      { mpCIR :: !(U.GetInteger mode)
      , mpCBS :: !(U.GetInteger mode)
      , mpPIR :: !(U.GetInteger mode)
      , mpPBS :: !(U.GetInteger mode)
      }
  | SrTCMParams   -- ^ RFC 2697 single-rate three-colour marker (one rate, committed +
                  --   excess bursts). Built only when an arch declares it; the kernel
                  --   classifies it distinctly.
      { mpCIR :: !(U.GetInteger mode)
      , mpCBS :: !(U.GetInteger mode)
      , mpEBS :: !(U.GetInteger mode)
      }
  deriving (Generic)

deriving via (Default (MeterParams mode))
  instance Mergeable (U.GetInteger mode) => Mergeable (MeterParams mode)

-- | A configured meter's control-plane state (per meter instance; per-cell
-- configuration is a deferred refinement). Absence means unconfigured (GREEN).
newtype MeterConfig mode = MeterConfig { mcParams :: MeterParams mode }
  deriving (Generic)

deriving via (Default (MeterConfig mode))
  instance Mergeable (U.GetInteger mode) => Mergeable (MeterConfig mode)

-- | The live control-plane state: the table configuration ('cpsTables', the one
-- global model) plus the value_set memberships ('cpsValueSets', carried common
-- state read by @select@-on-value_set), threaded as state across the trace.
data ControlPlaneState (mode :: EvalModeTag) = ControlPlaneState
  { cpsTables    :: !(CPTables mode)
  , cpsValueSets :: !(AssocMap P4.Name (ValueSetRules mode))
  , cpsMeters    :: !(AssocMap StatefulSchemaId (MeterConfig mode))
  }
  deriving (Generic)

deriving via (Default (ControlPlaneState mode))
  instance (Mergeable (Value mode), Mergeable (U.GetBool mode), Mergeable (U.GetInteger mode))
    => Mergeable (ControlPlaneState mode)

-- | The device-initial control-plane state for a model: an empty table
-- configuration of the model's shape and no value_set members. Population is the
-- control plane's job (havoc under the actions model; the controller under the
-- entries model).
initialControlPlane :: CPInputModel mode -> ControlPlaneState mode
initialControlPlane = \case
  CPByActions _ -> ControlPlaneState (ByActions []) [] []
  CPByEntries   -> ControlPlaneState (ByEntries [] []) [] []

-- | The control-plane configuration for a meter instance, or 'Nothing' when the
-- controller has not configured it (an unconfigured meter returns GREEN).
lookupMeterConfig :: forall mode. (EvalMode mode, Mergeable (Config mode))
                  => StatefulSchemaId -> EvalI mode (Maybe (MeterConfig mode))
lookupMeterConfig sid = do
  cfg <- get
  mrgReturn (lookupMaybe (cpsMeters (rtControlPlane cfg)) sid)

-- | A single replication target: one copy to a port with its replica id and
-- class-of-service. Backs both multicast-group members and clone/mirror-session
-- members (a clone session fans out exactly like a multicast group). For TNA PRE
-- two-level pruning, a replica also carries its node's level-1 and level-2
-- exclusion ids ('Nothing' for architectures without exclusion pruning, e.g.
-- v1model/PSA): a copy is pruned when its node's id equals the packet's
-- @level1_exclusion_id@ / @level2_exclusion_id@.
data Replica = Replica
  { repRid    :: Integer        -- ^ egress replica id (v1model @egress_rid@ / PSA @EgressInstance_t@)
  , repPort   :: Integer        -- ^ egress port for this copy
  , repCoS    :: Integer        -- ^ class-of-service for this copy
  , repL1Excl :: Maybe Integer  -- ^ TNA PRE level-1 node exclusion id (pruned iff it equals @level1_exclusion_id@)
  , repL2Excl :: Maybe Integer  -- ^ TNA PRE level-2 node exclusion id (pruned iff it equals @level2_exclusion_id@)
  }
  deriving (Eq, Show)

-- | A clone/mirror session: the replica set it fans out to, an optional
-- truncation length (bits), and whether the session is directed to the CPU port.
data MirrorSession = MirrorSession
  { msReplicas :: [Replica]
  , msTruncate :: Maybe Int
  , msToCpu    :: Bool
  }
  deriving (Eq, Show)

-- | The packet-replication control-plane state: multicast groups, clone/mirror
-- sessions, and the PSA mirror→multicast indirection. A program fact configured
-- by the controller, not branch-varying.
data ReplicationConfig = ReplicationConfig
  { replMcastGroups    :: AssocMap Integer [Replica]       -- ^ multicast group id -> replica set
  , replMirrorSessions :: AssocMap Integer MirrorSession   -- ^ clone/mirror session id -> session
  , replMirrorMcGroups :: AssocMap Integer Integer         -- ^ PSA mirror session id -> multicast group id
  }
  deriving (Eq, Show)

emptyReplicationConfig :: ReplicationConfig
emptyReplicationConfig = ReplicationConfig [] [] []

-- | The single, mode-indexed control-plane input for one run/query: the table
-- model spine ('cpiTables'), the fan-out model ('cpiFanout'), and the given
-- fan-out data ('cpiReplication'/'cpiNetPorts'). These facts are not
-- branch-varying runtime state; they live in the read-only evaluation context.
data ControlPlaneInput (mode :: EvalModeTag) = ControlPlaneInput
  { cpiTables           :: !(CPInputModel mode)
    -- ^ table model: 'CPByEntries' (concrete or symbolic) | 'CPByActions' (symbolic only).
  , cpiFanout           :: !(CPFanoutModel mode)
    -- ^ fan-out model: 'FanoutConcrete' (concrete or symbolic) | 'FanoutSymbolic' K (symbolic only).
  , cpiReplication      :: ReplicationConfig
  , cpiNetPorts         :: [Integer]
    -- ^ PNA direction classification (Fork 3a): the port ids the target treats as
    -- NETWORK ports. @is_net_port(p)@ is membership here; @is_host_port@ is its
    -- complement. Empty = every port is a host port (the default until a run
    -- supplies the classification).
  }

deriving stock instance Show (ControlPlaneInput mode)
deriving stock instance Eq   (ControlPlaneInput mode)

-- | Empty control-plane input: the entries model with concrete fan-out and no
-- data. Mode-polymorphic (both arms are the polymorphic constructors), so it
-- serves concrete replay and the symbolic-entries base alike.
emptyControlPlaneInput :: ControlPlaneInput mode
emptyControlPlaneInput = ControlPlaneInput
  { cpiTables = CPByEntries
  , cpiFanout = FanoutConcrete
  , cpiReplication = emptyReplicationConfig
  , cpiNetPorts = []
  }

-- | The control-plane/STF namespace being matched.
--
-- These are intentionally distinct from source-level P4 call resolution.  A
-- source statement such as @mark_to_drop()@ must resolve by exact source name
-- only, but STF/control-plane inputs have compatibility aliases: tables may be
-- qualified by control instance path, keys may omit @hdr@/@meta@ roots, and
-- table actions may be qualified by their control.
data ControlPlaneNameRole
  = ControlPlaneTableName
  | ControlPlaneKeyName
  | ControlPlaneActionName
  deriving (Eq, Show)

-- | Match a source name against a control-plane/STF name for the requested role.
--
-- All roles accept exact spelling and p4c's full-name dot-to-underscore
-- flattening.  Qualified suffix matching is role-specific compatibility for
-- control-plane names only; it is not used for source-level call dispatch.
controlPlaneNameMatches :: ControlPlaneNameRole -> String -> String -> Bool
controlPlaneNameMatches role sourceName controlPlaneName =
  exactAlias sourceName controlPlaneName
    || dotQualifiedSuffix sourceName controlPlaneName
    || dotQualifiedSuffix controlPlaneName sourceName
    || flattenedSuffixAllowed role sourceName controlPlaneName
    || flattenedSuffixAllowed role controlPlaneName sourceName
    || noActionAlias
  where
    exactAlias lhs rhs =
      lhs == rhs
        || normalized lhs == normalized rhs
    -- p4c localizes core.p4's @NoAction@ per table, renaming it to @_NoAction@
    -- (or @NoAction_1@, ...).  The control plane/STF therefore refers to the
    -- built-in no-op by its localized name even though the source program still
    -- spells it @NoAction@.  Treat all NoAction variants as aliases of one
    -- another so @action_run@ and action-ref resolution recover the source name.
    noActionAlias = case role of
      ControlPlaneActionName -> isNoActionName sourceName && isNoActionName controlPlaneName
      _ -> False

controlPlaneTableNameMatches :: String -> String -> Bool
controlPlaneTableNameMatches =
  controlPlaneNameMatches ControlPlaneTableName

controlPlaneKeyNameMatches :: String -> String -> Bool
controlPlaneKeyNameMatches =
  controlPlaneNameMatches ControlPlaneKeyName

controlPlaneActionNameMatches :: String -> String -> Bool
controlPlaneActionNameMatches =
  controlPlaneNameMatches ControlPlaneActionName

-- | Recognize core.p4's @NoAction@ and the names p4c assigns to its localized
-- copies.  When actions are localized per table, @NoAction@ is renamed with a
-- leading underscore (@_NoAction@) and/or a numeric uniquifier
-- (@NoAction_1@, @_NoAction_2@).  All of these denote the built-in no-op
-- action, so the interpreter treats them interchangeably.
isNoActionName :: String -> Bool
isNoActionName name = stripUniquifier (dropLeadingUnderscore name) == "NoAction"
  where
    dropLeadingUnderscore ('_' : rest) = rest
    dropLeadingUnderscore other        = other
    -- Drop a trailing @_<digits>@ uniquifier, if present.
    stripUniquifier s =
      case break (== '_') s of
        (base, '_' : suffix)
          | not (null suffix) && all isDigit suffix -> base
        _ -> s

-- | Dot-qualified suffix aliasing, e.g. @t@ matches @c.t@ and
-- @meta.fwd.out_bd@ matches @fwd.out_bd@.  Splitting only on dots avoids
-- treating underscores inside source identifiers as qualification boundaries.
dotQualifiedSuffix :: String -> String -> Bool
dotQualifiedSuffix short long =
  let shortSegments = dotSegments (stripKnownPrefix short)
      longSegments = dotSegments (stripKnownPrefix long)
  in not (null shortSegments) && shortSegments `isSuffixOf` longSegments

-- | Flattened suffix compatibility is limited to tables and keys, where p4c
-- commonly flattens paths with underscores.  It is deliberately disabled for
-- actions so a source action @drop@ is not considered an alias for
-- @mark_to_drop@.
flattenedSuffixAllowed :: ControlPlaneNameRole -> String -> String -> Bool
flattenedSuffixAllowed role short long =
  case role of
    ControlPlaneActionName -> False
    ControlPlaneTableName -> flattenedQualifiedSuffix short long
    ControlPlaneKeyName -> flattenedQualifiedSuffix short long

flattenedQualifiedSuffix :: String -> String -> Bool
flattenedQualifiedSuffix short long =
  let short' = normalized short
      long' = normalized long
      suffixAliases =
        [ normalized (intercalate "." segments)
        | segments <- init (tails (dotSegments (stripKnownPrefix long)))
        ]
  in short' /= long'
     && not (null short')
     && ('.' `elem` stripKnownPrefix long || "key." `isPrefixOf` long)
     && short' `elem` suffixAliases

normalized :: String -> String
normalized = map dotToUnderscore . stripKnownPrefix
  where
    dotToUnderscore '.' = '_'
    dotToUnderscore c = c

stripKnownPrefix :: String -> String
stripKnownPrefix s =
  case stripPrefix "key." s of
    Just rest -> rest
    Nothing -> s

dotSegments :: String -> [String]
dotSegments = splitOn '.'

splitOn :: Eq a => a -> [a] -> [[a]]
splitOn delimiter = go []
  where
    go acc [] = [reverse acc]
    go acc (x:xs)
      | x == delimiter = reverse acc : go [] xs
      | otherwise = go (x:acc) xs

--------------------------------------------------------------------------------
-- EvalSym Instances (for collapsing Union after symbolic execution)
--------------------------------------------------------------------------------

-- -- | EvalSym for Env 'S.
-- instance EvalSym (Env 'S) where
--   evalSym _ _ = id

-- instance EvalSym (Store 'S) where
--   evalSym f m s = s
--     { storeCells = [(loc, evalSym f m v) | (loc, v) <- storeCells s]
--     }

-- -- | EvalSym for PersistentState 'S.
-- instance EvalSym (PersistentState 'S) where
--   evalSym f m ps = PersistentState
--     { psStatefulObjects =
--         [(schemaId, evalSym f m object) | (schemaId, object) <- psStatefulObjects ps]
--     }

instance ExtractSym (PersistentState 'U.S) where
  extractSymMaybe ps =
    extractSymMaybe (map snd (psStatefulObjects ps))

-- instance SubstSym (PersistentState 'S) where
--   substSym target replacement ps = PersistentState
--     { psStatefulObjects =
--         [(schemaId, substSym target replacement object) | (schemaId, object) <- psStatefulObjects ps]
--     }

-- instance AlphaRename (PersistentState 'S) where
--   alphaRenameSymbol old new ps = PersistentState
--     { psStatefulObjects =
--         [(schemaId, alphaRenameSymbol old new object) | (schemaId, object) <- psStatefulObjects ps]
--     }
--   alphaRenameNamespace old new ps = PersistentState
--     { psStatefulObjects =
--         [(schemaId, alphaRenameNamespace old new object) | (schemaId, object) <- psStatefulObjects ps]
--     }

-- instance AlphaRename (Env 'S) where
--   alphaRenameSymbol _ _ = id

-- instance AlphaRename (Store 'S) where
--   alphaRenameSymbol old new store = store
--     { storeCells = [(loc, alphaRenameSymbol old new value) | (loc, value) <- storeCells store]
--     }
--   alphaRenameNamespace old new store = store
--     { storeCells = [(loc, alphaRenameNamespace old new value) | (loc, value) <- storeCells store]
--     }

-- instance AlphaRename (ObservedTableKey 'S) where
--   alphaRenameSymbol old new key = key
--     { otkValue = alphaRenameSymbol old new (otkValue key)
--     }
--   alphaRenameNamespace old new key = key
--     { otkValue = alphaRenameNamespace old new (otkValue key)
--     }

-- instance AlphaRename SymbolicTableAction where
--   alphaRenameSymbol old new action = action
--     { staMissingParams =
--         [(paramName, alphaRenameSymbol old new value) | (paramName, value) <- staMissingParams action]
--     }
--   alphaRenameNamespace old new action = action
--     { staMissingParams =
--         [(paramName, alphaRenameNamespace old new value) | (paramName, value) <- staMissingParams action]
--     }

-- instance AlphaRename (TableAppliedHit 'S) where
--   alphaRenameSymbol old new (SymbolicAppliedHit action) =
--     SymbolicAppliedHit (alphaRenameSymbol old new action)
--   alphaRenameNamespace old new (SymbolicAppliedHit action) =
--     SymbolicAppliedHit (alphaRenameNamespace old new action)

-- instance AlphaRename (TableApplyOutcome 'S) where
--   alphaRenameSymbol old new = \case
--     TableApplyHit hit ->
--       TableApplyHit (alphaRenameSymbol old new hit)
--     TableApplyMiss action ->
--       TableApplyMiss action
--   alphaRenameNamespace old new = \case
--     TableApplyHit hit ->
--       TableApplyHit (alphaRenameNamespace old new hit)
--     TableApplyMiss action ->
--       TableApplyMiss action

-- instance AlphaRename (TableApplyObservation 'S) where
--   alphaRenameSymbol old new observation = observation
--     { taoKeys = alphaRenameSymbol old new (taoKeys observation)
--     , taoOutcome = alphaRenameSymbol old new (taoOutcome observation)
--     }
--   alphaRenameNamespace old new observation = observation
--     { taoKeys = alphaRenameNamespace old new (taoKeys observation)
--     , taoOutcome = alphaRenameNamespace old new (taoOutcome observation)
--     }

-- instance AlphaRename (TableApplySlot 'S) where
--   alphaRenameSymbol old new slot = slot
--     { tasObservation = alphaRenameSymbol old new (tasObservation slot)
--     }
--   alphaRenameNamespace old new slot = slot
--     { tasObservation = alphaRenameNamespace old new (tasObservation slot)
--     }

-- instance AlphaRename (TableSelectable 'S) where
--   alphaRenameSymbol old new (SymbolicTableActions actions) =
--     SymbolicTableActions (alphaRenameSymbol old new actions)
--   alphaRenameNamespace old new (SymbolicTableActions actions) =
--     SymbolicTableActions (alphaRenameNamespace old new actions)

-- instance AlphaRename (RuntimeTable 'S) where
--   alphaRenameSymbol old new table = table
--     { rtSelectable = alphaRenameSymbol old new (rtSelectable table)
--     }
--   alphaRenameNamespace old new table = table
--     { rtSelectable = alphaRenameNamespace old new (rtSelectable table)
--     }

-- instance AlphaRename (TableRuntimeState 'S) where
--   alphaRenameSymbol old new tableRuntime = tableRuntime
--     { trsApplySlots = alphaRenameSymbol old new (trsApplySlots tableRuntime)
--     , trsTables = [(name, alphaRenameSymbol old new table) | (name, table) <- trsTables tableRuntime]
--     }
--   alphaRenameNamespace old new tableRuntime = tableRuntime
--     { trsApplySlots = alphaRenameNamespace old new (trsApplySlots tableRuntime)
--     , trsTables = [(name, alphaRenameNamespace old new table) | (name, table) <- trsTables tableRuntime]
--     }

-- instance AlphaRename (TableConfig 'S) where
--   alphaRenameSymbol old new tableConfig = tableConfig
--     { tcApplySlots = alphaRenameSymbol old new (tcApplySlots tableConfig)
--     , tcRuntimeTables =
--         [(name, alphaRenameSymbol old new table) | (name, table) <- tcRuntimeTables tableConfig]
--     }
--   alphaRenameNamespace old new tableConfig = tableConfig
--     { tcApplySlots = alphaRenameNamespace old new (tcApplySlots tableConfig)
--     , tcRuntimeTables =
--         [(name, alphaRenameNamespace old new table) | (name, table) <- tcRuntimeTables tableConfig]
--     }

-- instance AlphaRename (ArchState 'S) where
--   alphaRenameSymbol old new archState = archState
--     { asClone = alphaRenameSymbol old new (asClone archState)
--     , asDigest = alphaRenameSymbol old new (asDigest archState)
--     , asMirror = alphaRenameSymbol old new (asMirror archState)
--     , asParserReject = alphaRenameSymbol old new (asParserReject archState)
--     }
--   alphaRenameNamespace old new archState = archState
--     { asClone = alphaRenameNamespace old new (asClone archState)
--     , asDigest = alphaRenameNamespace old new (asDigest archState)
--     , asMirror = alphaRenameNamespace old new (asMirror archState)
--     , asParserReject = alphaRenameNamespace old new (asParserReject archState)
--     }

-- instance AlphaRename (CloneInfo 'S) where
--   alphaRenameSymbol old new cloneInfo = cloneInfo
--     { ciSession = alphaRenameSymbol old new (ciSession cloneInfo)
--     }
--   alphaRenameNamespace old new cloneInfo = cloneInfo
--     { ciSession = alphaRenameNamespace old new (ciSession cloneInfo)
--     }

-- instance AlphaRename (RuntimeState 'S) where
--   alphaRenameSymbol old new cfg = cfg
--     { rtStore = alphaRenameSymbol old new (rtStore cfg)
--     , rtTableRuntimeState = alphaRenameSymbol old new (rtTableRuntimeState cfg)
--     , rtParserRejectReason = alphaRenameSymbol old new (rtParserRejectReason cfg)
--     , rtOutputPackets = alphaRenameSymbol old new (rtOutputPackets cfg)
--     , rtPersistentState = alphaRenameSymbol old new (rtPersistentState cfg)
--     , rtSnapshots = [(name, alphaRenameSymbol old new value) | (name, value) <- rtSnapshots cfg]
--     , rtArchState = alphaRenameSymbol old new (rtArchState cfg)
--     }
--   alphaRenameNamespace old new cfg = cfg
--     { rtStore = alphaRenameNamespace old new (rtStore cfg)
--     , rtTableRuntimeState = alphaRenameNamespace old new (rtTableRuntimeState cfg)
--     , rtParserRejectReason = alphaRenameNamespace old new (rtParserRejectReason cfg)
--     , rtOutputPackets = alphaRenameNamespace old new (rtOutputPackets cfg)
--     , rtPersistentState = alphaRenameNamespace old new (rtPersistentState cfg)
--     , rtSnapshots = [(name, alphaRenameNamespace old new value) | (name, value) <- rtSnapshots cfg]
--     , rtArchState = alphaRenameNamespace old new (rtArchState cfg)
--     }

-- -- | EvalSym for RuntimeState 'S.
-- instance EvalSym (RuntimeState 'S) where
--   evalSym f m cfg = RuntimeState
--     { rtEnv = evalSym f m (rtEnv cfg)
--     , rtStore = evalSym f m (rtStore cfg)
--     , rtTableRuntimeState = evalSym f m (rtTableRuntimeState cfg)
--     , rtPacket = rtPacket cfg
--     , rtParserRejected = rtParserRejected cfg
--     , rtParserRejectReason = rtParserRejectReason cfg
--     , rtOutputPackets = map (evalSym f m) (rtOutputPackets cfg)
--     , rtMaxEmits = rtMaxEmits cfg
--     , rtPersistentState = fmap (evalSym f m) (rtPersistentState cfg)
--     , rtSnapshots = [(n, evalSym f m v) | (n, v) <- rtSnapshots cfg]
--     , rtArchState = rtArchState cfg
--     }
