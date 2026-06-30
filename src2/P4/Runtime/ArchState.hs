{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Architecture-specific state types, separated from ArchModel to avoid
-- circular dependencies (Env needs ArchState, ArchModel needs Env).
module Runtime.ArchState
  ( ArchState(..)
  , emptyArchState
  , CloneInfo(..)
  , CloneType(..)
  , PreservedPath
  , PreservedMeta(..)
  , emptyPreservedMeta
  ) where

import GHC.Generics (Generic)
import Grisette (Default(..), Mergeable(..), MergingStrategy(..), bv, con)
import qualified Grisette.Unified as U

import Runtime.Value (Value(..))

--------------------------------------------------------------------------------
-- Architecture-Specific State
--------------------------------------------------------------------------------

-- | Clone type: ingress-to-egress or egress-to-egress.
-- V1Model uses CloneType_I2E and CloneType_E2E; Tofino mirror sessions are similar.
data CloneType = CloneI2E | CloneE2E
  deriving (Show, Eq, Generic)

-- | Information recorded by a clone extern call. 'ciCond' is the (possibly
-- symbolic) guard under which the clone was requested: the clone slot is
-- always present, and a false guard means "no clone". This lets a symbolic
-- @if (c) clone(...)@ merge canonically — the pipeline driver dispatches on the
-- 'GetBool' guard rather than pattern-matching a symbolic @Maybe@.
data CloneInfo (mode :: U.EvalModeTag) = CloneInfo
  { ciCond       :: U.GetBool mode  -- ^ guard: was a clone requested on this path
  , ciType       :: CloneType
  , ciSession    :: Value mode      -- ^ clone session id (maps to egress port via config)
  , ciFieldIndex :: Maybe Integer   -- ^ field-list index for preserved metadata (clone3)
  }
  deriving (Generic)

-- | Architecture-specific state accumulated during pipeline execution.
-- This is separate from the P4 program state (Config/Env) — it tracks
-- architecture-level decisions that the pipeline driver acts on after a phase.
-- The clone/resubmit/recirculate intents are guard-carrying so that a symbolic
-- request merges to a single normal form (no concrete @case@ on a symbolic
-- @Maybe@).
data ArchState (mode :: U.EvalModeTag) = ArchState
  { asClone        :: CloneInfo mode    -- ^ always-present; 'ciCond' false ⇒ no clone
  , asResubmit     :: (U.GetBool mode, Maybe Integer)
    -- ^ guard + preserved field-list index for resubmit (last-call-wins)
  , asRecirculate  :: (U.GetBool mode, Maybe Integer)
    -- ^ guard + preserved field-list index for recirculate (last-call-wins)
  , asDigest       :: Maybe (Value mode)
    -- ^ Digest data to send to the control plane (V1Model digest()).
  , asMirror       :: Maybe (Value mode)
    -- ^ Mirror session id (Tofino), consumed by the pipeline driver after egress.
  , asPnaFwd       :: (U.GetBool mode, U.GetSomeWordN mode)
    -- ^ PNA's hidden per-packet forwarding decision (PNA spec §6.7:
    -- @send_to_port@ / @drop_packet@ "modify hidden state for this packet" — there
    -- is no program-visible output port). The guard is "the packet is forwarded"
    -- (¬drop); the port is the destination (gated by the guard). Last-call-wins:
    -- @send_to_port(p)@ ⇒ @(True, p)@, @drop_packet()@ ⇒ @(False, _)@. The default
    -- is @(True, 0)@: bmv2 @pna_nic@ implicitly forwards to port 0 unless
    -- @drop_packet@ is called (confirmed against the p4testgen PNA model). Read by
    -- the PNA driver after @MainControl@ to build the output copy.
  , asPnaMirror    :: [(U.GetBool mode, U.GetSomeWordN mode)]
    -- ^ PNA's mirror slots (pna.p4 @mirror_packet(slot, session)@): a fixed vector
    -- of 4 slots (PNA spec mirror slots 0–3), each a guard + the @MirrorSessionId_t@
    -- (16-bit) it was last set to. last-session-per-slot-wins: a later
    -- @mirror_packet@ to the same slot overwrites it. Independent of the forwarding
    -- decision (pna.p4 lists only @drop@/@send_to_port@ as the forwarding set), so
    -- the driver turns each occupied slot into an EXTRA output copy.
  , asPnaRecirc    :: U.GetBool mode
    -- ^ PNA tc @recirculate()@ request (Fork 4): when true at end-of-pass, the
    -- driver re-enters the parser with @recirculated = true@ instead of emitting,
    -- bounded by 'rcRecircBound'. bmv2 has no @recirculate()@ so this stays false.
  , asUbpfPass     :: U.GetBool mode
    -- ^ uBPF hidden per-packet disposition. The include specifies that
    -- @mark_to_drop@ / @mark_to_pass@ modify hidden state rather than user-visible
    -- metadata; default is pass, and calls are last-wins.
  }
  deriving (Generic)

-- | A metadata field addressed by its runtime bus path: the struct TYPE name the
-- field's struct is bound under (see @Arch.Model.setBusField@) plus the nested
-- field selectors to reach it. The same identity at the @field_list annotation
-- site and the runtime read/write site.
type PreservedPath = (String, [String])

-- | A snapshot of the metadata fields preserved across a parser re-entry
-- (resubmit / recirculate / clone_preserving_field_list). Threaded as a plain
-- value into the single re-entry that consumes it (never merged; see spec A2).
data PreservedMeta (mode :: U.EvalModeTag) = PreservedMeta
  { pmIndex  :: Maybe Integer                    -- ^ the _preserving_field_list(idx); 'Nothing' = preserve nothing
  , pmFields :: [(PreservedPath, Value mode)]    -- ^ snapshot of preserved field values
  }
  deriving (Generic)

-- | Preserve nothing (plain @clone()@ / no re-entry preservation).
emptyPreservedMeta :: PreservedMeta mode
emptyPreservedMeta = PreservedMeta Nothing []

-- | Empty architecture state — no pending operations (all guards false).
emptyArchState :: forall mode. U.EvalModeBase mode => ArchState mode
emptyArchState = ArchState
  { asClone        = CloneInfo falseB CloneI2E noClonePending Nothing
  , asResubmit     = (falseB, Nothing)
  , asRecirculate  = (falseB, Nothing)
  , asDigest       = Nothing
  , asMirror       = Nothing
  , asPnaFwd       = (U.withMode @mode True (con True), pnaPort0)
  , asPnaMirror    = replicate 4 (falseB, mirrorSess0)
  , asPnaRecirc    = falseB
  , asUbpfPass     = U.withMode @mode True (con True)
  }
  where
    falseB :: U.GetBool mode
    falseB = U.withMode @mode False (con False)
    -- A defined 16-bit zero MirrorSessionId_t for the empty mirror slots (gated
    -- off by the false guard; overwritten by any real @mirror_packet@).
    mirrorSess0 :: U.GetSomeWordN mode
    mirrorSess0 = U.withMode @mode (bv 16 (0 :: Integer)) (bv 16 (0 :: Integer))
    -- PNA's default forwarding destination (PNA spec §6.7 hidden state): port 0,
    -- guard True (forwarded) — bmv2 @pna_nic@ forwards to port 0 unless
    -- @drop_packet@ is called. A defined 32-bit zero (PortId_t width on bmv2).
    pnaPort0 :: U.GetSomeWordN mode
    pnaPort0 = U.withMode @mode (bv 32 (0 :: Integer)) (bv 32 (0 :: Integer))
    -- The clone slot is ALWAYS present ('CloneInfo' doc: 'ciCond' false ⇒ no
    -- clone), so its session must be a DEFINED value — the guard 'ciCond', not
    -- field undefinedness, encodes "no clone". The reset session is therefore a
    -- defined zero of the v1model clone-session type
    -- ('clone(in CloneType, in bit<32> session)'); it is gated off by
    -- 'ciCond=false' and overwritten by any real 'clone()'.
    noClonePending :: Value mode
    noClonePending = VBits (U.withMode @mode True (con True))
                           (U.withMode @mode (bv 32 (0 :: Integer)) (bv 32 (0 :: Integer)))

-- Mergeable instances, per-mode (matching the rest of the runtime substrate):
-- concrete mode never structurally merges ('NoStrategy'); symbolic mode merges
-- field-wise so a clone/resubmit/recirculate guard stays a solvable leaf.
deriving via (Default CloneType) instance Mergeable CloneType

instance Mergeable (CloneInfo 'U.C) where
  rootStrategy = NoStrategy
deriving via (Default (CloneInfo 'U.S)) instance Mergeable (CloneInfo 'U.S)

instance Mergeable (ArchState 'U.C) where
  rootStrategy = NoStrategy
deriving via (Default (ArchState 'U.S)) instance Mergeable (ArchState 'U.S)

instance Mergeable (PreservedMeta 'U.C) where
  rootStrategy = NoStrategy
deriving via (Default (PreservedMeta 'U.S)) instance Mergeable (PreservedMeta 'U.S)

deriving instance Show (CloneInfo 'U.C)
deriving instance Show (ArchState 'U.C)
deriving instance Show (PreservedMeta 'U.C)
