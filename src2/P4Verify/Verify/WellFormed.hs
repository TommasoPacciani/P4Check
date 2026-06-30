{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | The well-formedness predicate on a fresh, arbitrary carried state — the
-- side-condition the k-induction Step assumes of its (otherwise unconstrained)
-- symbolic pre-state, so the inductive step need not hold from states the device
-- can never be in.
--
-- It is sourced from the device model, NOT hardcoded: the constraint on a
-- stateful object is derived from its element-type schema (the 'Carrier'), and a
-- cell's reconstructed 'Value' is checked against the same structural invariants
-- the evaluator maintains. Scalar element types (@bit<W>@, @int<W>@, abstract
-- counters) carry no value constraint ('elemTypeAlwaysWellFormed'); only register
-- cells of a compound type (header \/ header_union \/ header stack) contribute a
-- constraint (one-hot member validity, bounded stack @nextIndex@, validity-guarded
-- header fields).
--
-- The control plane contributes 'con' 'True'. The symbolic-entries model is
-- well-formed by construction — its patterns are schema-typed and its slots are
-- length-stable, minted by the 'ControlPlane.Run' havoc — and the tempting
-- structural invariants (installed entries forming a prefix, action selectors in
-- range) are NOT maintained under controller mutation (@removeBy@ clears an
-- arbitrary entry's presence bit) nor under the model's deliberate
-- over-approximation (@havocChoice@ mints an unconstrained selector), so assuming
-- them would be unsound.
module Verify.WellFormed
  ( CarrierMap
  , wellFormedJoint
  , wellFormedPersistent
  , wellFormedObject
  , valueWellFormed
  ) where

import Grisette (con, symAnd, symNot, (.&&), (.||), (.>=), (.<=))
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import Foundation.Type (VType(..), ValType)
import Runtime.Value (Value(..), Header(..))
import Runtime.Cell (readElemAt)
import Runtime.Stateful.Lane (StatefulObject)
import Foundation.Stateful (Carrier(..), StatefulSchemaId)
import Runtime.Env (PersistentState(..), ControlPlaneState)

-- | The carriers (storage descriptors) of the device's stateful instances,
-- keyed by schema id — the bridge from a carried 'StatefulObject' to its
-- element-type schema. The k-induction engine builds this from the static
-- context's extern instances.
type CarrierMap = [(StatefulSchemaId, Carrier)]

-- | Well-formedness of the joint carried state @(persistent, control plane)@.
-- The control plane is well-formed by construction (see the module note), so the
-- predicate is exactly the persistent part.
wellFormedJoint
  :: CarrierMap
  -> (Maybe (PersistentState 'S), ControlPlaneState 'S)
  -> U.GetBool 'S
wellFormedJoint carriers (persistent, _controlPlane) =
  wellFormedPersistent carriers persistent

-- | Well-formedness of the persistent state: the conjunction over every carried
-- stateful object whose schema is known.
wellFormedPersistent :: CarrierMap -> Maybe (PersistentState 'S) -> U.GetBool 'S
wellFormedPersistent _        Nothing   = con True
wellFormedPersistent carriers (Just ps) =
  symAnd
    [ wellFormedObject carrier object
    | (schemaId, object) <- psStatefulObjects ps
    , Just carrier <- [lookup schemaId carriers]
    ]

-- | A stateful object is well-formed when every cell's reconstructed value is
-- structurally well-formed. Scalar element types carry no invariant
-- ('elemTypeAlwaysWellFormed' short-circuits to 'con' 'True', so a wide scalar
-- register is never enumerated); a compound element type is checked over the
-- carrier's cell slots (@2 ^ cKeyWidth@ — such registers are small in practice).
wellFormedObject :: Carrier -> StatefulObject 'S -> U.GetBool 'S
wellFormedObject carrier object = case cElemType carrier of
  -- Every persisted carrier is dimensioned with a concrete element type by
  -- 'Driver.populatePersistent' (registers carry their declared type, counters
  -- are set to a 'Just', meters are never persisted), so a missing one is a
  -- broken dimensioning invariant — not a well-formed state to assume.
  Nothing -> error "wellFormedObject: persisted stateful carrier has no element type"
  Just elemType
    | elemTypeAlwaysWellFormed elemType -> con True
    | otherwise ->
        symAnd
          [ either (const (con False)) valueWellFormed (readElemAt carrier object (con i))
          | i <- [0 .. 2 ^ cKeyWidth carrier - 1 :: Integer]
          ]

-- | Whether an element type's reconstructed values are unconditionally
-- well-formed: a scalar leaf has no structural invariant; a header \/ union \/
-- stack does (and a struct\/tuple inherits its fields').
elemTypeAlwaysWellFormed :: ValType -> Bool
elemTypeAlwaysWellFormed = \case
  THeader{}      -> False
  THeaderUnion{} -> False
  THeaderStack{} -> False
  TStruct _ fields -> all (elemTypeAlwaysWellFormed . snd) fields
  TTuple elemTypes -> all elemTypeAlwaysWellFormed elemTypes
  _ -> True

-- | Structural well-formedness of a reconstructed storable value: a
-- header_union has at most one valid member (one-hot); a header stack's
-- @nextIndex@ is bounded @0 <= next <= size@; a header's fields are constrained
-- only where the header is valid; structural recursion otherwise. Scalar leaves
-- are unconstrained. (The src2 port of the reference @valueWellFormed@.)
valueWellFormed :: Value 'S -> U.GetBool 'S
valueWellFormed = \case
  VStruct fields -> symAnd (map (valueWellFormed . snd) fields)
  VTuple values  -> symAnd (map valueWellFormed values)
  VHeader header ->
    hdrValid header `symImplies` symAnd (map (valueWellFormed . snd) (hdrFields header))
  VHeaderUnion _ members ->
    atMostOne (map (hdrValid . snd) members)
      .&& symAnd
        [ hdrValid header `symImplies` symAnd (map (valueWellFormed . snd) (hdrFields header))
        | (_, header) <- members
        ]
  VHeaderStack size next _ elems ->
    (next .>= con 0)
      .&& (next .<= con (fromInteger size))
      .&& symAnd (map valueWellFormed elems)
  _ -> con True
  where
    symImplies a b = symNot a .|| b
    atMostOne bs =
      symAnd
        [ symNot (b1 .&& b2)
        | (i, b1) <- zip [0 :: Int ..] bs
        , (j, b2) <- zip [0 ..] bs
        , i < j
        ]
