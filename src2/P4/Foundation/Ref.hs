{-# LANGUAGE DeriveDataTypeable #-}

-- | The shared reference + table-match vocabulary: resolved references
-- ('Ref'/'RefScope'), fully-qualified names ('FQN'), resolved parameters
-- ('CParam'), the elaborated pipeline tree ('StageNode'), and the table key
-- match kinds ('MatchKind'/'KeyMatchKind'). Both the typed IR ('Core') and the
-- runtime substrate ('Runtime.Env'/'Runtime.Target') speak this vocabulary, so
-- it sits in 'Foundation' (above 'Surface.Ast' only) — neither imports the other.
module Foundation.Ref
  ( -- * Resolved references
    RefScope(..)
  , Ref(refScope, refName)   -- raw ctor intentionally unexported; build via the smart ctors
  , mkSharedRef
  , mkGenerativeRef
    -- * Fully-qualified names
  , FQN(..)
  , renderFQN
    -- * Resolved parameters
  , CParam(..)
    -- * Elaborated pipeline tree
  , StageNode(..)
    -- * Table key match kinds
  , MatchKind(..)
  , KeyMatchKind(..)
  ) where

import Data.Data (Data)
import Data.List (intercalate)

import Surface.Ast (Name, Location, Direction)
import Foundation.Type (ExprTy)

-- | 'Shared' names a top-level declaration that every monomorphized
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

-- | Build a 'Shared' reference (the name resolved to a top-level declaration).
mkSharedRef :: Name -> Ref
mkSharedRef = Ref Shared

-- | Build a 'Generative' reference (the name resolved to a block-local
-- declaration; monomorphization will freshen it).
mkGenerativeRef :: Name -> Ref
mkGenerativeRef = Ref Generative

-- | A fully-qualified name: the root-first list of control/parser-local names.
-- Packages contribute no component (they are transparent); the root is a
-- pipeline control/parser's type name. Rendered to a dotted 'String' only at the
-- string-keyed runtime boundary (see 'renderFQN').
newtype FQN = FQN [Name]
  deriving (Eq, Ord, Show, Data)

-- | Render an 'FQN' to its dotted control-plane string (e.g. @"ingress.inner1.t"@).
renderFQN :: FQN -> String
renderFQN (FQN parts) = intercalate "." parts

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

-- | A table key column's match kind. Each architecture only enables a subset
-- (see 'Elaborate.ArchElab'.@archMatchKinds@).
data MatchKind
  = MKExact      -- ^ @exact@   — equality
  | MKLpm        -- ^ @lpm@     — longest-prefix; prefix length is the priority
  | MKTernary    -- ^ @ternary@ — masked equality
  | MKRange      -- ^ @range@   — inclusive @a..b@
  | MKOptional   -- ^ @optional@ — present-or-wildcard (exact value, or don't-care)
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
