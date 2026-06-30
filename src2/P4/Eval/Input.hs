{-# LANGUAGE DataKinds #-}
{-# LANGUAGE KindSignatures #-}

-- | The unified evaluator INPUT model: the two levels of "what is supplied to a
-- run", mode-parametric (@'C@ concrete replay / @'S@ symbolic verification).
--
-- A device run is one 'RunInput' (the per-run environment that is constant across
-- a packet trace) plus a list of 'PacketInput' (one per packet/step). The single
-- packet @Driver.runP4@ takes one of each; @Driver.stepP4@ takes one
-- 'PacketInput' per step and threads the run-level environment through the
-- 'EvalContext'/'RunConfig'.
--
-- Layering: this sits ABOVE 'Runtime.Env' (it bundles 'Runtime.Env' config
-- types) and 'Runtime.Value'. The per-packet read-only inputs that the
-- architecture seeding needs (port + metadata) are projected by 'stepP4' into
-- the read-only 'EvalContext' (@ecInputPort@/@ecInputMeta@), per the T2 wiring —
-- they are immutable inputs, not branch-varying 'RuntimeState'.
module Eval.Input
  ( PacketInput(..)
  , RunInput(..)
  , SeedMode(..)
  , seedPersistentState
  ) where

import qualified Grisette.Unified as U

import Runtime.Env
  ( AssocMap, ControlPlaneInput, PersistentState, RunConfig )
import Runtime.Value (Packet, Value)
import ControlPlane (CPProgram)
import Surface.Ast (TypeRef)

-- | One packet's worth of input (one per step in a temporal trace).
--
-- 'piPacket' and 'piPort' are the two INTRINSIC per-packet inputs — every packet
-- exists and arrives on some port — so both are always supplied by the harness
-- (the architecture never mints the port). The missing-input policy
-- (@RunConfig.rcMissingPolicy@) applies only to 'piMetadata' and to any other
-- arch-input field the program reads that was not provided.
data PacketInput (mode :: U.EvalModeTag) = PacketInput
  { piPacket   :: Packet mode
    -- ^ The input packet. Goes into the mutable 'RuntimeState' (@rtPacket@): its
    -- cursor advances during extraction, so it is working state, not a read-only
    -- input.
  , piPort     :: U.GetSomeWordN mode
    -- ^ The ingress port — mode-parametric and width-erased (mirrors
    -- @OutCopy.ocPort@: each architecture carries its native port width). Read-only.
  , piMetadata :: AssocMap String (Value mode)
    -- ^ Provided architecture-input metadata, keyed by (flat) arch field name. A
    -- field present here is "provided" with that 'Value'; an absent field is
    -- governed by the per-run missing-input policy at the seed site.
  , piControl  :: CPProgram
    -- ^ This epoch's control-plane program: run (mutating 'rtControlPlane') before
    -- the pipeline, the imperative dual of symbolic table input. Empty (@[]@) is a
    -- no-op epoch (the control plane is unchanged from the previous packet).
  , piTime     :: Maybe (U.GetInteger mode)
    -- ^ This packet's arrival instant. 'Nothing' ⇒ 'Driver.stepP4' defaults it to
    -- the step index (a monotone clock); 'Just' pins an explicit instant. Feeds
    -- @EvalContext.ecTime@.
  }

-- | How a run obtains its initial switch-lifetime (register/counter) state — the
-- persistent-state "seed". The architecture seeding pass
-- (@Driver.populatePersistent@) reads this to decide what to put before the
-- first packet. Three sound starting points; this is the 3-way generalisation of
-- the old @Maybe (PersistentState mode)@ ('Nothing' ↦ 'SeedInitial', 'Just' ↦
-- 'Resume') plus the k-induction Step seed ('SeedFresh').
data SeedMode (mode :: U.EvalModeTag)
  = SeedInitial
    -- ^ Fresh first run: the architecture seeds registers/counters at their
    -- defined initial values (per-register @initial_value@ or the arch's
    -- 'RegisterInitPolicy'; counters at zero). The ordinary device-start seed.
  | SeedFresh
    -- ^ An arbitrary, fully-symbolic persistent state: every stateful object is
    -- unconstrained (@Runtime.Stateful.freshStatefulObject@). The k-induction
    -- Step pre-state — symbolic-only; the concrete interpreter does not yet
    -- realise it (and so it is rejected on the mode-polymorphic @Driver.runP4@
    -- path).
  | Resume (PersistentState mode)
    -- ^ Resume from an already-built persistent state: the run does NOT re-seed.

-- | The persistent state a 'SeedMode' starts the run's mutable config at: only
-- 'Resume' carries one; 'SeedInitial'/'SeedFresh' are populated by the seeding
-- pass, so the config starts empty ('Nothing').
seedPersistentState :: SeedMode mode -> Maybe (PersistentState mode)
seedPersistentState (Resume s) = Just s
seedPersistentState _          = Nothing

-- | The per-run input environment, constant across a packet trace.
--
-- The missing-input policy is NOT a field here: it lives in 'riRunConfig'
-- (@rcMissingPolicy@), the single per-run home reachable everywhere via the
-- 'EvalContext'.
data RunInput (mode :: U.EvalModeTag) = RunInput
  { riControl     :: ControlPlaneInput mode
    -- ^ The folded control-plane input: table model + fan-out model + the given
    -- fanout maps / mirror sessions / net-port classification.
  , riSeed        :: SeedMode mode
    -- ^ How the run obtains its initial switch-lifetime (register/counter) state:
    -- fresh-seeded ('SeedInitial'), arbitrary-symbolic ('SeedFresh', the
    -- k-induction Step seed), or resumed from a supplied state ('Resume').
  , riRunConfig   :: RunConfig
    -- ^ Hard bounds, root namespace, AND the missing-input policy
    -- ('rcMissingPolicy'). The control-plane and fan-out models now live in
    -- 'riControl'.
  , riConstraints :: [U.GetBool mode]
    -- ^ Symbolic input preconditions, @symAssume@'d before the pipeline runs
    -- (e.g. restrict the symbolic packet/port/metadata the harness built). Always
    -- empty (@[]@) in concrete (@'C@) mode.
  , riBinders     :: [(String, TypeRef)]
    -- ^ Verification @forall@ binders, keyed by snapshot name (e.g.
    -- @__p4check_spec_a@) with their surface type. Constant across the trace.
    -- 'Driver.prepareP4' fans these out to BOTH the elaborator ('GlobalEnv.geSnapSeeds'
    -- -> 'Ctx.ctxSnap', so a binder 'Core.ESnap' type-checks) and the runtime
    -- ('EvalContext.ecSnapshotSeeds', the frozen rigid symbolic seed). Always
    -- empty (@[]@) on a non-verification run.
  }
