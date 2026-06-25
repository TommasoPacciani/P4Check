{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | The register/counter/meter value carrier, rebuilt on the unified symbolic
-- array (the M2 swap; see @.plans/symarray/register-swap-plan.md@ §3.1/§3.3/§3.4).
--
-- This replaces the uninterpreted-function lane model: the old
-- @SymbolicLaneBase (dom -~> value)@ /and/ concrete @ConcreteLaneStore@ — and the
-- @StatefulLane@ type-family split between 'SymbolicStatefulLane' and
-- 'ConcreteStatefulLane' — collapse into one mode-polymorphic array carrier
-- 'LaneArray' (@'C@ ⇒ native @Array@, @'S@ ⇒ @SymArray@). The element is shredded
-- into scalar leaves (§3.4: array codomains must be @SupportedNonFuncPrim@
-- scalars, and a register leaf can be an unbounded integer, so a composite
-- taint-carrying @Value@ cannot itself be a codomain), one 'StatefulLane'
-- constructor per leaf kind: bool, unbounded integer, @bit<n>@, @int<n>@.
--
-- Each constructor carries the value array and, for content leaves, a sibling
-- definedness-taint array (one @Bool@ per key); structural leaves (header
-- @$valid@, union tag, @$nextIndex@) carry 'Nothing' for the taint. The per-leaf
-- scalar shapes are exactly the four that 'U.EvalModeArray' provides array
-- instances for, so the carrier's 'Mergeable' derives directly from
-- 'U.EvalModeArray' together with the existential width evidence the
-- constructors carry — no per-leaf wrapper type and no hand-written strategy.
module Runtime.Stateful.Lane
  ( LaneArray
  , StatefulLane(..)
  , StatefulObject(..)
  ) where

import Data.Proxy (Proxy(..))
import Data.Type.Equality (type (:~:)(Refl))
import GHC.Generics (Generic)
import GHC.TypeNats (KnownNat, Nat, sameNat, type (<=))
import Grisette
import qualified Grisette.Unified as U

import Runtime.Stateful.Types (LaneId)

-- | The per-lane array carrier: a register lane is an array from a @w@-bit index
-- key to the lane's scalar value, where @w@ is the key width for the register
-- size. Resolves to a native @Array (WordN w) value@ in concrete mode and a
-- @SymArray (SymWordN w) value@ in symbolic mode.
type LaneArray (mode :: U.EvalModeTag) (w :: Nat) value =
  U.GetArray mode (U.GetWordN mode w) value

-- | One scalar lane of a shredded register element, tagged by its leaf kind and
-- carrying the existential key width @w@ (and, for sized leaves, value width
-- @n@). Each constructor holds the lane id, an optional definedness-taint array
-- (@Nothing@ for structural leaves), and the value array. Mode-polymorphic: the
-- single GADT replaces the old @SymbolicStatefulLane@ / @ConcreteStatefulLane@
-- pair.
data StatefulLane (mode :: U.EvalModeTag) where
  BoolLane ::
    (KnownNat w, 1 <= w) =>
    LaneId ->
    Maybe (LaneArray mode w (U.GetBool mode)) ->
    LaneArray mode w (U.GetBool mode) ->
    StatefulLane mode
  IntegerLane ::
    (KnownNat w, 1 <= w) =>
    LaneId ->
    Maybe (LaneArray mode w (U.GetBool mode)) ->
    LaneArray mode w (U.GetInteger mode) ->
    StatefulLane mode
  BitsLane ::
    (KnownNat w, 1 <= w, KnownNat n, 1 <= n) =>
    LaneId ->
    Maybe (LaneArray mode w (U.GetBool mode)) ->
    LaneArray mode w (U.GetWordN mode n) ->
    StatefulLane mode
  IntLane ::
    (KnownNat w, 1 <= w, KnownNat n, 1 <= n) =>
    LaneId ->
    Maybe (LaneArray mode w (U.GetBool mode)) ->
    LaneArray mode w (U.GetIntN mode n) ->
    StatefulLane mode

-- | A materialized register/counter/meter object: the element type shredded into
-- one lane per scalar leaf.
newtype StatefulObject (mode :: U.EvalModeTag) = StatefulObject
  { soBase :: [StatefulLane mode]
  }
  deriving (Generic)

--------------------------------------------------------------------------------
-- Concrete-mode Show
--
-- Only the concrete ('C) carrier is shown (it backs the concrete
-- 'PersistentState' Show used in debug/trace output). Each concrete leaf —
-- @Array (WordN w) {Bool,Integer,WordN n,IntN n}@ — is 'Show' (the fork's
-- concrete 'Array' derives it; the @KnownNat@ width evidence the existential
-- constructors carry supplies @Show (WordN w)@/@Show (WordN n)@), so the GADT
-- derivation discharges every field directly. The symbolic carrier is never
-- shown.
--------------------------------------------------------------------------------

deriving instance Show (StatefulLane 'U.C)

deriving instance Show (StatefulObject 'U.C)

--------------------------------------------------------------------------------
-- Symbolic-carrier instances
--
-- ExtractSym/SubstSym/EvalSym are NOT bundled in 'UnifiedArrayConstraint'
-- (§3.2); the fork provides them for 'SymArray', and these delegate to each
-- lane's taint and value arrays. Only the symbolic ('S) mode needs them (symbol
-- collection, substitution, and model evaluation are vacuous concretely).
--------------------------------------------------------------------------------

instance ExtractSym (StatefulLane 'U.S) where
  extractSymMaybe (BoolLane _ d v)    = extractSymMaybe (d, v)
  extractSymMaybe (IntegerLane _ d v) = extractSymMaybe (d, v)
  extractSymMaybe (BitsLane _ d v)    = extractSymMaybe (d, v)
  extractSymMaybe (IntLane _ d v)     = extractSymMaybe (d, v)

instance SubstSym (StatefulLane 'U.S) where
  substSym t r (BoolLane laneId d v)    = BoolLane laneId (substSym t r d) (substSym t r v)
  substSym t r (IntegerLane laneId d v) = IntegerLane laneId (substSym t r d) (substSym t r v)
  substSym t r (BitsLane laneId d v)    = BitsLane laneId (substSym t r d) (substSym t r v)
  substSym t r (IntLane laneId d v)     = IntLane laneId (substSym t r d) (substSym t r v)

instance EvalSym (StatefulLane 'U.S) where
  evalSym f m (BoolLane laneId d v)    = BoolLane laneId (evalSym f m d) (evalSym f m v)
  evalSym f m (IntegerLane laneId d v) = IntegerLane laneId (evalSym f m d) (evalSym f m v)
  evalSym f m (BitsLane laneId d v)    = BitsLane laneId (evalSym f m d) (evalSym f m v)
  evalSym f m (IntLane laneId d v)     = IntLane laneId (evalSym f m d) (evalSym f m v)

instance ExtractSym (StatefulObject 'U.S) where
  extractSymMaybe object = extractSymMaybe (soBase object)

instance SubstSym (StatefulObject 'U.S) where
  substSym target replacement object =
    object { soBase = substSym target replacement (soBase object) }

instance EvalSym (StatefulObject 'U.S) where
  evalSym fillDefault model object =
    object { soBase = evalSym fillDefault model (soBase object) }

--------------------------------------------------------------------------------
-- SymEq (symbolic carrier)
--
-- State equality for k-induction's simple-path constraint (the @sᵢ ≠ sⱼ@
-- distinctness used to make the Step trace loop-free). Two lanes are equal iff
-- they have the same leaf kind and the same existential width(s) (matched with
-- 'sameNat'); then their taint and value arrays are compared with the array
-- '.=='. Any kind/width mismatch is 'con' 'False' — total, and unreachable for
-- two states of the /same/ program (identical lane schema), so the mismatch arm
-- is just totality padding. The 'LaneId' is schema metadata (invariant across
-- runs), not state content, so it is not compared.
--------------------------------------------------------------------------------

instance SymEq (StatefulLane 'U.S) where
  BoolLane _ d1 (v1 :: LaneArray 'U.S w1 (U.GetBool 'U.S))
    .== BoolLane _ d2 (v2 :: LaneArray 'U.S w2 (U.GetBool 'U.S)) =
      case sameNat (Proxy @w1) (Proxy @w2) of
        Just Refl -> d1 .== d2 .&& v1 .== v2
        Nothing   -> con False
  IntegerLane _ d1 (v1 :: LaneArray 'U.S w1 (U.GetInteger 'U.S))
    .== IntegerLane _ d2 (v2 :: LaneArray 'U.S w2 (U.GetInteger 'U.S)) =
      case sameNat (Proxy @w1) (Proxy @w2) of
        Just Refl -> d1 .== d2 .&& v1 .== v2
        Nothing   -> con False
  BitsLane _ d1 (v1 :: LaneArray 'U.S w1 (U.GetWordN 'U.S n1))
    .== BitsLane _ d2 (v2 :: LaneArray 'U.S w2 (U.GetWordN 'U.S n2)) =
      case (sameNat (Proxy @w1) (Proxy @w2), sameNat (Proxy @n1) (Proxy @n2)) of
        (Just Refl, Just Refl) -> d1 .== d2 .&& v1 .== v2
        _                      -> con False
  IntLane _ d1 (v1 :: LaneArray 'U.S w1 (U.GetIntN 'U.S n1))
    .== IntLane _ d2 (v2 :: LaneArray 'U.S w2 (U.GetIntN 'U.S n2)) =
      case (sameNat (Proxy @w1) (Proxy @w2), sameNat (Proxy @n1) (Proxy @n2)) of
        (Just Refl, Just Refl) -> d1 .== d2 .&& v1 .== v2
        _                      -> con False
  _ .== _ = con False

instance SymEq (StatefulObject 'U.S) where
  a .== b = soBase a .== soBase b

--------------------------------------------------------------------------------
-- Mergeable
--
-- The carrier must merge through symbolic branches (it lives in the symbolic
-- 'RuntimeState'). Each constructor's array fields are a concrete leaf shape
-- (bool / integer / @bit<n>@ / @int<n>@) over a @WordN@-keyed array, which is
-- exactly what 'U.EvalModeArray' provides 'Mergeable' for; together with the
-- @KnownNat@ width evidence the existential constructors carry, 'deriveWith'
-- discharges every field strategy with no per-leaf wrapper or hand-written
-- 'rootStrategy'.
--------------------------------------------------------------------------------

deriveWith
  ( mempty
      { evalModeConfig =
          [( 0
           , EvalModeConstraints
               [ ''U.EvalModeBV
               , ''U.EvalModeBase
               , ''U.EvalModeInteger
               , ''U.EvalModeArray
               ]
           )]
      , needExtraMergeableUnderEvalMode = True
      }
  )
  [ ''StatefulLane
  , ''StatefulObject
  ]
  [''Mergeable]
