{-# LANGUAGE GHC2024 #-}

-- | The unified verification Model: a transition system over well-sorted
-- 'Term's, the single substrate every backend lowers from. Extraction is
-- property-driven, so the Model already carries the spec's atoms as latched
-- 'mObservables'; 'combine' pairs it with the structural temporal property, and
-- 'theory' is the total, sound replacement for the old declaration-only theory
-- classifier (it sees integer nodes in the transition relation, not just in
-- variable declarations).
module Verify.Core.Model
  ( -- * Variables
    GrisetteRef (..)
  , InputSource (..)
  , FrozenSource (..)
  , StateVar (..)
  , svSort
    -- * Domain + error policy
  , ConstraintKind (..)
  , DomainConstraint (..)
  , FatalErrorPolicy (..)
  , UndefinedBehaviorPolicy (..)
  , AtomFailedLeafPolicy (..)
  , ErrorPolicy (..)
    -- * Observables
  , Label (..)
    -- * Model + problem
  , Model (..)
  , Problem (..)
  , SmallModel (..)
  , modelTerms
    -- * Theory classification
  , Theory (..)
  , TheorySet
  , kindToTheory
  , theory
    -- * Combine
  , CombineError (..)
  , combine
  ) where

import Data.Foldable (toList)
import Data.List (nub)
import Data.Set (Set)
import qualified Data.Set as Set

import Verify.Core.Term
import Verify.Temporal.Logic (LTL)

--------------------------------------------------------------------------------
-- Variables
--------------------------------------------------------------------------------

-- | The decode reference of a variable: its stable Grisette symbol identifier,
-- by which a backend trace value is bound back to a Grisette symbol. (Abstract
-- here; the translation that populates it lands with the extractor — Slice 2b.)
newtype GrisetteRef = GrisetteRef String
  deriving stock (Eq, Ord, Show)

-- | Provenance of a (per-step, re-rolled) input variable.
data InputSource
  = PacketField                 -- ^ a field of the symbolic packet input
  | OobUndefined                -- ^ an out-of-bounds / undefined-read placeholder
  | FreshWitness                -- ^ a fresh control-plane witness symbol
  | OtherInput !String
  deriving stock (Eq, Show)

-- | Provenance of a frozen (rigid across steps) variable.
data FrozenSource
  = QuantifiedValueBinder !String  -- ^ a @forall@ spec binder
  | FixedTableEntry !String        -- ^ a persisted (Fixed-lifetime) table-entry symbol
  | OtherFrozen !String
  deriving stock (Eq, Show)

-- | One state variable: its identity, decode reference, optional initial value
-- (@Nothing@ = UndefinedInit, unconstrained at t=0), and functional next over
-- the current variables and inputs. The kind of @init@ and @next@ is shared by
-- construction, so a variable's category is fixed.
data StateVar = forall k. StateVar
  { svId   :: !VarId
  , svRef  :: !GrisetteRef
  , svInit :: Maybe (Term k)
  , svNext :: !(Term k)
  }

-- | The sort of a state variable (derived from its next relation).
svSort :: StateVar -> Sort
svSort (StateVar _ _ _ n) = sortOf n

--------------------------------------------------------------------------------
-- Domain + error policy
--------------------------------------------------------------------------------

-- | The semantic category of a domain assume (preserved from the legacy
-- @StepConstraintKind@; load-bearing for COI's straddle rule).
data ConstraintKind
  = ArrayOobExcluded
  | FiniteIndexBounds
  | RuntimeErrorExcluded
  | StrategySideCondition
  deriving stock (Eq, Show)

-- | A boolean domain assume restricting the transition relation.
data DomainConstraint = DomainConstraint
  { dcName :: !String
  , dcKind :: !ConstraintKind
  , dcTerm :: !(Term 'BoolK)
  }

-- | Fatal-error handling: a fatal error latches the named bad label.
newtype FatalErrorPolicy = FatalSetsBadLabel Label
  deriving stock (Eq, Show)

-- | Undefined behaviour is excluded by the domain assumes.
data UndefinedBehaviorPolicy = UndefinedBehaviorExcludedByDomain
  deriving stock (Eq, Show)

-- | An atom evaluated on a failed (error) leaf is false unless the bad label holds.
data AtomFailedLeafPolicy = AtomFalseUnlessBadLabel
  deriving stock (Eq, Show)

-- | The (semantic, load-bearing) error policy of the Model.
data ErrorPolicy = ErrorPolicy
  { epFatal            :: !FatalErrorPolicy
  , epUndefined        :: !UndefinedBehaviorPolicy
  , epAtomOnFailedLeaf :: !AtomFailedLeafPolicy
  }
  deriving stock (Eq, Show)

--------------------------------------------------------------------------------
-- Observables
--------------------------------------------------------------------------------

-- | A latched boolean observable name: a semantic monitor (@bad@, …) or a
-- property atom label (@ap_i@) injected during property-driven extraction.
newtype Label = Label String
  deriving stock (Eq, Ord, Show)

--------------------------------------------------------------------------------
-- Model + problem
--------------------------------------------------------------------------------

-- | The transition system. Built /given/ the spec: 'mObservables' already
-- contains the property's atom labels (plus semantic monitors such as @bad@).
data Model = Model
  { mStateVars   :: [StateVar]
  , mInputVars   :: [(VarId, Sort, GrisetteRef, InputSource)]
  , mFrozen      :: [(VarId, Sort, GrisetteRef, FrozenSource)]
  , mDomain      :: [DomainConstraint]
  , mErrorPolicy :: ErrorPolicy
  , mObservables :: [(Label, Term 'BoolK)]
  }

-- | A Model paired with the temporal property over its observable labels.
data Problem = Problem
  { pModel :: Model
  , pSpec  :: LTL Label
  }

-- | A cone-of-influence-reduced 'Problem' (produced by Slice 3's @coi@).
data SmallModel = SmallModel
  { smModel :: Model
  , smSpec  :: LTL Label
  }

-- | Every 'Term' embedded in the Model: each state variable's @next@ and (if
-- present) @init@, every domain assume, and every observable.
modelTerms :: Model -> [SomeTerm]
modelTerms m =
  concatMap stateTerms (mStateVars m)
    ++ map (SomeTerm . dcTerm) (mDomain m)
    ++ map (SomeTerm . snd) (mObservables m)
  where
    stateTerms (StateVar _ _ mi n) = SomeTerm n : maybe [] (\i -> [SomeTerm i]) mi

--------------------------------------------------------------------------------
-- Theory classification
--------------------------------------------------------------------------------

-- | A theory a Model draws on.
data Theory = ThBool | ThBV | ThArray | ThInt
  deriving stock (Eq, Ord, Show, Enum, Bounded)

type TheorySet = Set Theory

-- | The theory a node category belongs to.
kindToTheory :: SortK -> Theory
kindToTheory = \case
  BoolK -> ThBool
  BVK   -> ThBV
  ArrK  -> ThArray
  IntK  -> ThInt

-- | The set of theories the Model uses, by a total structural fold over every
-- embedded term (the sound replacement for @Backend.theoryOf@): @'ThInt' \`elem\`@
-- iff an integer node appears /anywhere/, including in a next relation.
theory :: Model -> TheorySet
theory = Set.map kindToTheory . foldMap (\(SomeTerm t) -> kindsIn t) . modelTerms

--------------------------------------------------------------------------------
-- Combine
--------------------------------------------------------------------------------

-- | Why 'combine' rejected a property.
newtype CombineError = MissingObservables [Label]
  deriving stock (Eq, Show)

-- | Pair the (property-driven) Model with the structural temporal property,
-- failing loud if the property references an atom label the extraction did not
-- latch (no silent fallback to a default observable).
combine :: Model -> LTL Label -> Either CombineError Problem
combine m spec =
  let have    = Set.fromList (map fst (mObservables m))
      missing = nub (filter (`Set.notMember` have) (toList spec))
  in if null missing
       then Right (Problem m spec)
       else Left (MissingObservables missing)
