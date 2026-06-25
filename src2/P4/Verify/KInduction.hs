-- | The symbolic k-induction harness over the @src2@ evaluator.
--
-- This is the home for the model-checking spine — built up incrementally — that
-- proves a temporal property of a P4 device by induction on the packet trace:
-- the carried inter-packet state is the 'JointState' (registers\/counters AND the
-- control-plane table configuration), a transition runs one packet, and a k-trace
-- is k successive transitions from a seed. The /simple-path/ refinement that makes
-- a finite Step trace sound requires the states along it to be pairwise distinct —
-- that distinctness is decided by 'stateEq' below (the @sᵢ ≠ sⱼ@ constraint is
-- @symNot . stateEq@).
module Verify.KInduction
  ( JointState
  , StateProjection(..)
  , stateEq
  , persistentEq
  , controlPlaneEq
  , valueEq
  , listEq
  , assocEq
  , simplePath
  ) where

import Data.List (tails)

import Grisette (con, (.==), (.&&), symAnd, symNot)
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import Runtime.Env
  ( PersistentState(..)
  , ControlPlaneState(..), CPTables(..), TableRules(..), InstalledEntry(..)
  , ValueSetRules(..), ValueSetEntry(..)
  , EntryAction(..), ActionChoice(..), ColPattern(..) )
import Runtime.Stateful.Types (StatefulSchemaId)
import Runtime.Value (Value(..))
import Runtime.Ops (someBVWidth)

-- | The joint switch-lifetime state compared by k-induction: the persistent
-- registers\/counters AND the control-plane table configuration. Both affect
-- future packets, so for two device states to be behaviourally identical both
-- must be equal — the reactive control plane is genuine history-dependent carried
-- state, so omitting it would be unsound (not merely incomplete).
type JointState mode = (Maybe (PersistentState mode), ControlPlaneState mode)

-- | How 'stateEq' projects the joint state before comparing. @spCompareControl@
-- governs whether the control plane participates (see below); @spRelevant@ is the
-- property's cone of influence over the persistent objects — the predicate selects
-- the stateful schema ids that (transitively) feed the property, and objects
-- outside it are dropped from the comparison. Dropping non-cone objects is sound:
-- a cone is closed under the transition's data dependencies and contains every
-- object the property reads, so two states equal on the cone agree on the property
-- and evolve to cone-equal successors — making any cone-level loop a genuine loop
-- for the property. The default cone (all objects relevant) recovers exact
-- representational equality.
data StateProjection = StateProjection
  { spCompareControl :: Bool
  , spRelevant       :: StatefulSchemaId -> Bool
  }

-- | Symbolic equality of two joint carried states. Structural over a concrete
-- length-stable skeleton (table\/action names and entry slots are concrete; the
-- per-slot 'eInstalled' bit is the symbolic liveness), with symbolic '.==' at the
-- value leaves. A sound under-approximation of semantic equality (identical
-- representation ⇒ identical behaviour); finer at entry order \/ inactive slots
-- (costs completeness, never soundness). Symbolic (@'S@) only.
--
-- @spCompareControl@ governs whether the control plane is part of the inductive
-- state: 'True' (the @SymbolicTable Fixed@ / @SymbolicEntries@ models — a frozen
-- ∀-config / history-dependent state) compares 'cpsTables'\/'cpsValueSets';
-- 'False' (only @SymbolicTable Fresh@, where the control plane is a per-packet
-- input re-minted every epoch) projects the joint state down to the persistent
-- component. Sound either way — projecting out a per-packet input can only make
-- 'stateEq' finer-or-equal to semantic equality, never coarser.
stateEq :: StateProjection -> JointState 'S -> JointState 'S -> U.GetBool 'S
stateEq proj (pa, ca) (pb, cb)
  | spCompareControl proj = persistentEq proj pa pb .&& controlPlaneEq ca cb
  | otherwise             = persistentEq proj pa pb

-- | Equality of the persistent (registers\/counters) component, restricted to the
-- property's cone of influence ('spRelevant'): the per-instance stateful objects
-- in the cone are compared with a single array-level '.==' (the 'Grisette.SymEq'
-- on 'Runtime.Stateful.Lane'), guarded by a concrete object-id-set match; objects
-- outside the cone are dropped before the comparison. Two absent states are
-- trivially equal.
persistentEq :: StateProjection -> Maybe (PersistentState 'S) -> Maybe (PersistentState 'S) -> U.GetBool 'S
persistentEq _    Nothing  Nothing  = con True
persistentEq proj (Just a) (Just b) =
  let as = filter (spRelevant proj . fst) (psStatefulObjects a)
      bs = filter (spRelevant proj . fst) (psStatefulObjects b)
  in con (map fst as == map fst bs)
       .&& symAnd [ x .== y | ((_, x), (_, y)) <- zip as bs ]
persistentEq _ _ _ = con False

-- | Equality of the control-plane component, hand-written structurally down to
-- the value leaves (neither 'ControlPlaneState' nor 'Value' has a 'SymEq'). The
-- skeleton (table\/action names, entry-slot count) is concrete; the leaves
-- ('eInstalled', ranks, selectors, key patterns, action data) are symbolic.
controlPlaneEq :: ControlPlaneState 'S -> ControlPlaneState 'S -> U.GetBool 'S
controlPlaneEq a b =
  tableConfigEq (cpsTables a) (cpsTables b)
    .&& assocEq valueSetRulesEq (cpsValueSets a) (cpsValueSets b)

tableConfigEq :: CPTables 'S -> CPTables 'S -> U.GetBool 'S
tableConfigEq (ByEntries m1 p1) (ByEntries m2 p2) =
  assocEq tableRulesEq m1 m2 .&& assocEq (listEq actionChoiceEq) p1 p2
tableConfigEq (ByActions _) (ByActions _) = con True
tableConfigEq _ _ = con False

valueSetRulesEq :: ValueSetRules 'S -> ValueSetRules 'S -> U.GetBool 'S
valueSetRulesEq r s = listEq valueSetEntryEq (vsEntries r) (vsEntries s)

valueSetEntryEq :: ValueSetEntry 'S -> ValueSetEntry 'S -> U.GetBool 'S
valueSetEntryEq e f =
  (vseInstalled e .== vseInstalled f) .&& listEq colPatternEq (vsePattern e) (vsePattern f)

tableRulesEq :: TableRules 'S -> TableRules 'S -> U.GetBool 'S
tableRulesEq r s =
  listEq installedEntryEq (trEntries r) (trEntries s)
    .&& maybeEq actionChoiceEq (trDefault r) (trDefault s)

installedEntryEq :: InstalledEntry 'S -> InstalledEntry 'S -> U.GetBool 'S
installedEntryEq e f =
  (eInstalled e .== eInstalled f)
    .&& listEq colPatternEq (eKey e) (eKey f)
    .&& (eRank e .== eRank f)
    .&& entryActionEq (eAction e) (eAction f)

entryActionEq :: EntryAction 'S -> EntryAction 'S -> U.GetBool 'S
entryActionEq (ActDirect a) (ActDirect b) = actionChoiceEq a b
entryActionEq (ActMember i) (ActMember j) = i .== j
entryActionEq _ _ = con False

actionChoiceEq :: ActionChoice 'S -> ActionChoice 'S -> U.GetBool 'S
actionChoiceEq a b =
  (acWhich a .== acWhich b) .&& assocEq (listEq valueEq) (acData a) (acData b)

colPatternEq :: ColPattern 'S -> ColPattern 'S -> U.GetBool 'S
colPatternEq (CExact x)   (CExact y)   = valueEq x y
colPatternEq (CMask x mx) (CMask y my) = valueEq x y .&& valueEq mx my
colPatternEq (CRange a b) (CRange c d) = valueEq a c .&& valueEq b d
colPatternEq CWild        CWild        = con True
colPatternEq _ _ = con False

-- | Leaf value equality. Same constructor compares definedness and payload
-- (@VBits@ guards on concrete width so 'someBVWidth'-mismatched bitvectors are
-- unequal rather than a '.==' crash); different constructor\/width ⇒ not equal.
-- Table key\/action leaves are always scalars, so this is exactly the kernel
-- @binOp P4.Eq@ on the cases that occur — kept pure (a property test pins the
-- agreement, S4).
valueEq :: Value 'S -> Value 'S -> U.GetBool 'S
valueEq (VBool da a)    (VBool db b)    = (da .== db) .&& (a .== b)
valueEq (VBits da a)    (VBits db b)
  | someBVWidth a == someBVWidth b       = (da .== db) .&& (a .== b)
valueEq (VInt da wa a)  (VInt db wb b)
  | wa == wb                             = (da .== db) .&& (a .== b)
valueEq (VInteger da a) (VInteger db b) = (da .== db) .&& (a .== b)
valueEq _ _ = con False

-- | Concrete-skeleton list equality: different (concrete) length ⇒ unequal, else
-- the symbolic conjunction of the pointwise comparator.
listEq :: (a -> a -> U.GetBool 'S) -> [a] -> [a] -> U.GetBool 'S
listEq f xs ys
  | length xs == length ys = symAnd (zipWith f xs ys)
  | otherwise = con False

maybeEq :: (a -> a -> U.GetBool 'S) -> Maybe a -> Maybe a -> U.GetBool 'S
maybeEq _ Nothing  Nothing  = con True
maybeEq f (Just x) (Just y) = f x y
maybeEq _ _ _ = con False

-- | Concrete-keyset association-map equality (keys are concrete table\/action
-- names): same key sequence ⇒ the symbolic conjunction of the per-key value
-- comparator, else unequal.
assocEq :: Eq k => (v -> v -> U.GetBool 'S) -> [(k, v)] -> [(k, v)] -> U.GetBool 'S
assocEq f m1 m2
  | map fst m1 == map fst m2 = symAnd (zipWith (\(_, x) (_, y) -> f x y) m1 m2)
  | otherwise = con False

-- | The simple-path side-condition for a (Step) trace: every pair of carried
-- joint states is distinct, so a length-@k@ trace is a genuinely loop-free path.
-- @⋀_{i<j} sᵢ ≠ sⱼ@ via 'tails'; empty\/singleton traces are vacuously simple.
-- @proj@ threads to 'stateEq' (see there).
simplePath :: StateProjection -> [JointState 'S] -> U.GetBool 'S
simplePath proj states =
  symAnd [ symNot (stateEq proj si sj) | si : rest <- tails states, sj <- rest ]

