{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The @(architecture, target)@ device description, as one pure declarative
-- value read as ambient context by the whole pipeline.
--
-- A P4 program plus its architecture is an under-specification: the language
-- spec hands a large set of behaviors to the realizing device (extern
-- semantics, undefined values, packet replication, drop signalling, …). This
-- module makes that implementation-defined boundary explicit and total. A
-- 'TargetModel' is selected once by 'targetFor' from the parsed @(arch, target)@
-- and then read everywhere:
--
--   * the elaborator consults the static 'TargetProfile' (legality + type-shape);
--   * the evaluator /interprets/ the dynamic fields with universal kernels —
--     undefined values via the fresh-value machinery, hash/checksum via the
--     shared checksum kernel, and so on.
--
-- Every field is pure, mode-agnostic data: behavior is "which universal
-- mechanism applies", never a closure into the evaluator. This keeps the model
-- at the base of the module graph, so the read-only contexts can embed it
-- directly with no dependency inversion. The policy vocabulary the model is
-- built from ('RegisterInitPolicy', 'DirectCounterSite') lives here too, so the
-- model has no upward dependencies; both are re-exported from their historical
-- homes for existing call sites.
module Runtime.Target
  ( -- * The model
    TargetModel(..)
  , ArchSpec(..)
  , ImplDefined(..)
  , TargetProfile(..)
  , TargetExterns(..)
  , StatefulBehavior(..)
    -- * Verdicts and knobs
  , UndefSite(..)
  , UndefStrategy(..)
  , RandomModel(..)
  , DropModel(..)
  , SaturatingSupport(..)
  , ShiftOORPolicy(..)
  , EntryTieBreak(..)
  , EntryAnnPriority(..)
  , MeterAlgo(..)
  , RegisterAtomicity(..)
  , CounterBasis(..)
  , InstanceScheme(..)
  , ReplicationLimits(..)
  , MetaBus(..)
  , MetaField(..)
  , FieldFill(..)
  , DerivedQuantity(..)
  , ConstFill(..)
  , TimeUnit(..)
  , v1MetaSchema
  , psaMetaSchema
  , pnaMetaSchema
  , ExternName
    -- * Relocated policy vocabulary
  , RegisterInitPolicy(..)
  , DirectCounterSite(..)
    -- * Selection
  , archOfTarget
  , architectureOf
  , targetFor
    -- * Rung selection (caller-driven realization level)
  , Rung(..)
  , RungChoice(..)
  , rungOf
  ) where

import Data.Text (Text)

import Foundation.Ref (MatchKind(..))
import Foundation.Type (VType(..), ValType)
import qualified Surface.Ast as P4

--------------------------------------------------------------------------------
-- Relocated policy vocabulary (re-exported from Runtime.Stateful / Runtime.Env)
--------------------------------------------------------------------------------

-- | How a freshly-instantiated @register@ cell reads before its first write.
-- 'ZeroInit' seeds the spec zero; 'UndefinedInit' seeds an undefined value, so a
-- read-before-write is nondeterministic garbage. (Register contents are stable
-- per cell across reads until written — this is /not/ the per-read
-- nondeterminism of uninitialized variables.)
data RegisterInitPolicy = ZeroInit | UndefinedInit
  deriving (Show, Eq)

-- | When a @DirectCounter@'s matched cell is updated. 'AtCount' increments only
-- when the action body calls @count()@; 'AtApply' fires at the table apply after
-- match and makes @count()@ a no-op.
data DirectCounterSite = AtCount | AtApply
  deriving (Eq, Show)

--------------------------------------------------------------------------------
-- The model
--------------------------------------------------------------------------------

type ExternName = String

-- | The complete device description, selected by @(architecture, target)@.
-- | The complete device description, selected by a 'P4.TargetChoice'.
data TargetModel = TargetModel
  { tmChoice :: P4.TargetChoice
    -- ^ typed identity: the (arch-recovered) selection this model was built from.
  , tmArch   :: ArchSpec
    -- ^ facts FIXED by the architecture (identical across all its targets).
  , tmImpl   :: ImplDefined
    -- ^ the implementation-defined boundary the spec hands to the target.
  }

-- | The facts an 'P4.Architecture' fixes for every one of its targets: the
-- static elaboration profile, the drop-signalling mechanism, the CPU port, and
-- the intrinsic-metadata schema.
data ArchSpec = ArchSpec
  { asProfile    :: TargetProfile
    -- ^ static facts consulted by the elaborator.
  , asDrop       :: DropModel
  , asCpuPort    :: Maybe Integer
  , asMetaSchema :: [MetaBus]
  , asPortMetadataSize :: Maybe Int
    -- ^ phase-0 / port-metadata region width in BITS, prepended to the wire ahead
    -- of the packet and read by @port_metadata_unpack@ / @advance@. 'Just' only for
    -- arches that prepend it (TNA = 64, T2NA = 192); 'Nothing' otherwise.
  }

-- | The implementation-defined boundary the language spec hands to the device
-- (NOT architecture-keyed — PSA bmv2 and dpdk share a grammar yet differ here).
-- The abstract target ('P4.SpecOf') resolves every field to its
-- over-approximation ('topImpl'); a concrete device pins the choices it realizes.
data ImplDefined = ImplDefined
  { idUndefined    :: UndefSite -> UndefStrategy
    -- ^ the per-site undefined-value verdict, realized by the evaluator.
  , idRegisterInit :: Maybe RegisterInitPolicy
  , idDirectCtr    :: DirectCounterSite
  , idTieBreak     :: EntryTieBreak
  , idEntryAnnPriority :: EntryAnnPriority
    -- ^ whether the BMv2 @\@priority(N)@ entry annotation is honored as an
    -- entry's effective priority (bmv2-JSON family only).
  , idExtern       :: TargetExterns
    -- ^ realization choices for non-stateful externs (hash/random/checksum).
  , idStateful     :: StatefulBehavior
    -- ^ meter/counter/register knobs consulted by the stateful path.
  , idReplication  :: ReplicationLimits
  }

-- | Static legality and type-shape facts, consulted during elaboration.
data TargetProfile = TargetProfile
  { tpSaturating   :: SaturatingSupport
  , tpShiftOOR     :: ShiftOORPolicy
  , tpMatchKinds   :: [MatchKind]
    -- ^ the value match kinds this target enables for table keys.
  , tpHashAlgos    :: [Text]
    -- ^ enabled @HashAlgorithm@ enum-member names.
  , tpMaxTableSize :: Maybe Int
  , tpExternsOK    :: ExternName -> Bool
  }

-- | The verdict for reading an undefined value at a given site. Reading an
-- undefined value has no side effect, so the realization is universal machinery
-- selected by this verdict.
data UndefStrategy
  = Arbitrary  -- ^ an unconstrained value of the type (fresh per read).
  | Zero       -- ^ the deterministic zero/default value.
  | Poison     -- ^ a trap: reading is a hard error on this device.
  deriving (Eq, Show)

-- | The program sites at which an undefined value can be read.
data UndefSite
  = UninitVar         -- ^ read of an uninitialized variable.
  | InvalidHeaderRead -- ^ field read of an invalid header.
  | OOBStackRead      -- ^ read past a header-stack bound.
  | OOBStackIsValid   -- ^ @isValid()@ of an out-of-bounds stack element.
  | UninitEnumError   -- ^ read of an uninitialized @enum@/@error@ (may be a non-member).
  | UnionSiblingRead  -- ^ read of a union member after a sibling was set valid.
  | EarlyExitOutParam -- ^ an @out@/@inout@ parameter value after an early @exit@.
  deriving (Eq, Show)

-- | Realization of the non-stateful externs. Hash/checksum are the shared
-- checksum kernel dispatched by algorithm name and gated by 'tpHashAlgos'; only
-- the randomness realization is a per-target choice.
data TargetExterns = TargetExterns
  { teRandom :: RandomModel }

-- | How @random()@ is realized.
data RandomModel = RandomUniform | RandomUnspecified
  deriving (Eq, Show)

-- | Knobs consulted by the stateful (register/counter/meter) path.
data StatefulBehavior = StatefulBehavior
  { sbMeterAlgo      :: MeterAlgo
  , sbCounterBasis   :: CounterBasis
  , sbRegisterAtomic :: RegisterAtomicity
  }

-- | How drop is signalled. Some devices encode it as a sentinel egress value,
-- others as a boolean flag with a polarity and initial value.
data DropModel
  = NoArchitectureDrop                 -- ^ Core P4 has no architecture-defined disposition.
  | DropEgressValue Integer            -- ^ drop iff the egress spec equals this value.
  | DropMetaFlag { dropDefault :: Bool } -- ^ drop iff a boolean flag holds; the field's initial value.
  | DropByForwardingFn                 -- ^ drop is an extern-call effect, not encoded in any
                                       -- program-visible metadata (PNA: @drop_packet@ sets hidden
                                       -- per-packet state; the driver tracks it in 'ArchState').
  | DropByCtlBit { dcCtlBus :: P4.Name, dcCtlField :: P4.Name, dcBit :: Int }
                                       -- ^ drop iff bit @dcBit@ of an output-metadata control field
                                       -- holds (TNA @ig_intr_md_for_dprsr.drop_ctl@ bit 0); the field's
                                       -- initial value is 0, so the default disposition is /forward/.
  deriving (Eq, Show)

data SaturatingSupport = SatSupported | SatRejected
  deriving (Eq, Show)
data ShiftOORPolicy    = ShiftByAmount | ShiftRejected
  deriving (Eq, Show)
data EntryTieBreak     = LowestIndexWins | TieNondet
  deriving (Eq, Show)
-- | Whether the device honors the BMv2 @\@priority(N)@ entry annotation. It is
-- not P4-16/P4Runtime: only the bmv2-JSON backend family (v1model/PSA/PNA bmv2,
-- via the shared @ControlConverter@) consumes it on source-declared entries;
-- the spec target, P4Runtime, DPDK, and the eBPF family ignore it.
data EntryAnnPriority  = HonorEntryAnnPriority | IgnoreEntryAnnPriority
  deriving (Eq, Show)
data MeterAlgo         = SrTCM | TrTCM
  deriving (Eq, Show)
data RegisterAtomicity = AtomicRMW | NonAtomicRMW
  deriving (Eq, Show)

-- | The byte-count basis a counter measures against.
data CounterBasis = CounterBasis { cbIncludesFCS :: Bool, cbStartOffset :: Int }
  deriving (Eq, Show)

-- | How the replication engine assigns the per-copy instance id.
data InstanceScheme = InstanceFromConfig | InstanceSequential
  deriving (Eq, Show)

-- | Device caps on packet replication and re-entry.
data ReplicationLimits = ReplicationLimits
  { rlMaxCopies :: Maybe Int
  , rlLoopCut   :: Maybe Int
  , rlInstance  :: InstanceScheme
  , rlTruncate  :: Bool
  }

-- | The intrinsic-metadata schema the architecture fixes, as a list of intrinsic
-- structs (one 'MetaBus' per @standard_metadata_t@ / PSA @psa_*_metadata_t@). It
-- is pure data — the single source of each struct's /shape/ (consumed where the
-- elaborator needs the type) and of each field's value-origin ('FieldFill'),
-- which the shared @Arch.Model.seedMetaFields@ kernel interprets. /When/ each
-- struct is seeded is the per-arch schedule and stays in the @ArchDriver@.
data MetaBus = MetaBus
  { mbStruct :: P4.Name
  , mbFields :: [MetaField]
  }
  deriving (Eq, Show)

data MetaField = MetaField
  { mfName :: P4.Name
  , mfType :: ValType
  , mfFill :: FieldFill
  , mfUnit :: Maybe TimeUnit
  }
  deriving (Eq, Show)

-- | Where an intrinsic field's value comes from when its bus is seeded. The
-- taxonomy is small and stable across architectures; the @seedMetaFields@ kernel
-- owns the uniform interpretation of each case.
data FieldFill
  = FromPort                 -- ^ the intrinsic ingress/egress port, bit-cast to width
  | FromInput                -- ^ a provided environmental input, else the missing-input policy
  | FromClock                -- ^ the per-packet clock instant ('EvalContext.ecTime'), bit-cast to width
  | FromEgressClock          -- ^ the egress instant: the arrival clock plus a non-negative residence delay (a harness-provided value is validated at/after arrival; an absent one defaults to zero delay in @'C@ and a fresh delay in @'S@), bit-cast to width
  | Derived DerivedQuantity  -- ^ computed from the packet/state
  | FreshSymbolic            -- ^ always fresh-defined-symbolic (queue/timing garbage)
  | InitConst ConstFill      -- ^ an architecture-mandated initial literal (e.g. PSA @drop // true@)
  | LeaveUndefined           -- ^ untouched: a program output, written before it is read
  deriving (Eq, Show)

-- | The closed set of quantities a field can be derived from. Kept tiny on
-- purpose; extend only when a target genuinely derives something new.
data DerivedQuantity = PacketLengthBytes | PacketLengthBits
  deriving (Eq, Show)

-- | An architecture-mandated initial literal for an 'InitConst' field.
data ConstFill = FillBool Bool | FillInt Integer
  deriving (Eq, Show)

-- | Timestamp resolution unit. (Enumeration pending per-target confirmation.)
data TimeUnit = Nanoseconds | Microseconds
  deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Selection
--------------------------------------------------------------------------------

-- | The architecture a device realizes (total: exactly one arch per device).
archOfTarget :: P4.Target -> P4.Architecture
archOfTarget P4.Bmv2       = P4.V1Model
archOfTarget P4.PsaBmv2    = P4.PSA
archOfTarget P4.PsaDpdk    = P4.PSA
archOfTarget P4.PnaBmv2    = P4.PNA
archOfTarget P4.PnaDpdk    = P4.PNA
archOfTarget P4.PnaTc      = P4.PNA
archOfTarget P4.EbpfKernel = P4.EBPF
archOfTarget P4.Ubpf       = P4.UBPF
archOfTarget P4.Xdp        = P4.XDP

-- | The architecture a choice resolves to: named by the abstract 'P4.SpecOf',
-- recovered from the device by 'P4.Concrete'.
architectureOf :: P4.TargetChoice -> P4.Architecture
architectureOf (P4.SpecOf a)   = a
architectureOf (P4.Concrete t) = archOfTarget t

-- | The realization rung — the level of the implementation-defined lattice a run
-- executes at. Totally ordered (@Ord@ IS the ⊏ order): a higher rung is a more
-- pinned-down (less abstract) realization. 'Language' is the @topImpl@ root (every
-- knob most-uninterpreted), 'Architecture' is @abstractFor arch@, 'Device' is
-- @implFor (Concrete dev)@.
data Rung = Language | Architecture | Device
  deriving (Eq, Ord, Show)

-- | What the CALLER supplies to select a rung — execution intent, deliberately
-- arch-agnostic (the program's @\$arch@ is a separate, parsed fact). Combined with
-- the parsed architecture by @resolveRung@ (in "Driver") into a 'P4.TargetChoice'.
data RungChoice
  = AtLanguage        -- ^ the 'Language' rung: abstract every impl-defined knob.
  | AtArchitecture    -- ^ the 'Architecture' rung: @SpecOf@ the program's @\$arch@.
  | AtDevice P4.Target -- ^ the 'Device' rung: a concrete device (validated vs the arch).
  deriving (Eq, Show)

rungOf :: RungChoice -> Rung
rungOf AtLanguage     = Language
rungOf AtArchitecture = Architecture
rungOf (AtDevice _)   = Device

-- | Select the full device description for a target choice. The architecture is
-- recovered from the choice; 'tmArch' is fixed by it, 'tmImpl' is resolved
-- through the abstract/concrete lattice.
targetFor :: P4.TargetChoice -> TargetModel
targetFor c = TargetModel
  { tmChoice = c
  , tmArch   = archSpec (architectureOf c)
  , tmImpl   = implFor c
  }

-- | The per-architecture fixed facts (profile, drop mechanism, CPU port,
-- intrinsic-metadata schema).
archSpec :: P4.Architecture -> ArchSpec
archSpec arch = case arch of
  P4.Core    -> ArchSpec (profile coreMatchKinds) NoArchitectureDrop Nothing           emptyMeta Nothing
  P4.V1Model -> ArchSpec (profile v1MatchKinds)  (DropEgressValue 511) Nothing           v1MetaSchema Nothing
  P4.PSA     -> ArchSpec ((profile psaMatchKinds) { tpHashAlgos = psaHashAlgos })
                         (DropMetaFlag psaDropDefault) (Just 0xfffffffd) psaMetaSchema Nothing
  P4.PNA     -> ArchSpec ((profile pnaMatchKinds) { tpHashAlgos = psaHashAlgos })
                         DropByForwardingFn (Just 0xfffffffd) pnaMetaSchema Nothing
  P4.TNA     -> ArchSpec (profile tnaMatchKinds) tnaDrop Nothing tnaMetaSchema (Just 64)
  P4.T2NA    -> ArchSpec (profile tnaMatchKinds) tnaDrop Nothing tnaMetaSchema (Just 192)
  P4.EBPF    -> ArchSpec (profile bpfMatchKinds) (DropMetaFlag False)  Nothing           emptyMeta Nothing
  P4.UBPF    -> ArchSpec (profile bpfMatchKinds) (DropMetaFlag False)  Nothing           ubpfMetaSchema Nothing
  P4.XDP     -> ArchSpec (profile bpfMatchKinds) (DropMetaFlag False)  Nothing           xdpMetaSchema Nothing
  where
    profile mks = TargetProfile
      { tpSaturating   = SatSupported
      , tpShiftOOR     = ShiftByAmount
      , tpMatchKinds   = mks
      , tpHashAlgos    = []
      , tpMaxTableSize = Nothing
      , tpExternsOK    = const True }
    emptyMeta     = []
    coreMatchKinds = [MKExact, MKTernary, MKLpm]
    -- TNA/T2NA: drop iff bit 0 of the ingress deparser's @drop_ctl@ output field
    -- (egress mirrors this on its own deparser metadata). Default 0 ⇒ forward.
    tnaDrop       = DropByCtlBit "ingress_intrinsic_metadata_for_deparser_t" "drop_ctl" 0
    v1MatchKinds  = [MKExact, MKTernary, MKLpm, MKRange, MKOptional]
    psaMatchKinds = [MKExact, MKTernary, MKLpm, MKRange, MKOptional]
    pnaMatchKinds = [MKExact, MKTernary, MKLpm, MKRange, MKOptional]
    bpfMatchKinds = [MKExact, MKTernary, MKLpm]
    tnaMatchKinds = [MKExact, MKTernary, MKLpm, MKRange]

-- | The v1model @standard_metadata_t@ schema: every field with its width and
-- value-origin. Inputs (@ingress_port@ from the port, @ingress_global_timestamp@
-- from the environment, @packet_length@ derived) are seeded at ingress entry;
-- the queueing/timing fields are fresh at egress entry; everything else is a
-- pipeline output the program writes. This is the single source the v1model
-- driver reads back (via 'asMetaSchema') to seed the bus.
v1MetaSchema :: [MetaBus]
v1MetaSchema =
  [ MetaBus "standard_metadata_t"
      [ MetaField "ingress_port"             (TBits 9)  FromPort                    Nothing
      , MetaField "egress_spec"              (TBits 9)  LeaveUndefined              Nothing
      , MetaField "egress_port"              (TBits 9)  LeaveUndefined              Nothing
      , MetaField "instance_type"            (TBits 32) LeaveUndefined              Nothing
      , MetaField "packet_length"            (TBits 32) (Derived PacketLengthBytes) Nothing
      , MetaField "enq_timestamp"            (TBits 32) FreshSymbolic               Nothing
      , MetaField "enq_qdepth"               (TBits 19) FreshSymbolic               Nothing
      , MetaField "deq_timedelta"            (TBits 32) FreshSymbolic               Nothing
      , MetaField "deq_qdepth"               (TBits 19) FreshSymbolic               Nothing
      , MetaField "mcast_grp"                (TBits 16) LeaveUndefined              Nothing
      , MetaField "ingress_global_timestamp" (TBits 48) FromClock                   Nothing
      , MetaField "egress_global_timestamp"  (TBits 48) FromEgressClock             Nothing
      , MetaField "egress_rid"               (TBits 16) LeaveUndefined              Nothing
      , MetaField "checksum_error"           (TBits 1)  LeaveUndefined              Nothing
      , MetaField "parser_error"             TError     LeaveUndefined              Nothing
      , MetaField "priority"                 (TBits 3)  LeaveUndefined              Nothing
      ]
  ]

-- | The PSA intrinsic-metadata schema (bmv2/dpdk PSA widths, which are
-- identical): the seven @psa_*_metadata_t@ structs with each field's
-- value-origin. The input @ingress_port@ is 'FromPort'; the queueing timestamps
-- are 'FreshSymbolic'; the output structs carry the architecture-mandated
-- initials (@drop@, @class_of_service@, @multicast_group@, …) as 'InitConst';
-- everything the PSA schedule sets per pass/copy (@packet_path@, @egress_port@,
-- @instance@, egress @class_of_service@) or that the program writes is
-- 'LeaveUndefined'. The PSA driver reads this back (via 'asMetaSchema') to seed
-- each bus; the cross-pass monotonic-timestamp assume and the per-copy schedule
-- values stay in the driver closure (the timestamps are seeded there, not by the
-- kernel, so the assume can ride along).
psaMetaSchema :: [MetaBus]
psaMetaSchema =
  [ MetaBus "psa_ingress_parser_input_metadata_t"
      [ MetaField "ingress_port" (TBits 32) FromPort       Nothing
      , MetaField "packet_path"  TInteger   LeaveUndefined Nothing
      ]
  , MetaBus "psa_egress_parser_input_metadata_t"
      [ MetaField "egress_port"  (TBits 32) LeaveUndefined Nothing
      , MetaField "packet_path"  TInteger   LeaveUndefined Nothing
      ]
  , MetaBus "psa_ingress_input_metadata_t"
      [ MetaField "ingress_port"      (TBits 32) FromPort       Nothing
      , MetaField "packet_path"       TInteger   LeaveUndefined Nothing
      , MetaField "ingress_timestamp" (TBits 64) FreshSymbolic  Nothing
      , MetaField "parser_error"      TError     LeaveUndefined Nothing
      ]
  , MetaBus "psa_ingress_output_metadata_t"
      [ MetaField "class_of_service" (TBits 8)  (InitConst (FillInt 0))               Nothing
      , MetaField "clone"            TBool      (InitConst (FillBool False))          Nothing
      , MetaField "clone_session_id" (TBits 16) LeaveUndefined                       Nothing
      , MetaField "drop"             TBool      (InitConst (FillBool psaDropDefault)) Nothing
      , MetaField "resubmit"         TBool      (InitConst (FillBool False))          Nothing
      , MetaField "multicast_group"  (TBits 32) (InitConst (FillInt 0))               Nothing
      , MetaField "egress_port"      (TBits 32) LeaveUndefined                       Nothing
      ]
  , MetaBus "psa_egress_input_metadata_t"
      [ MetaField "class_of_service" (TBits 8)  LeaveUndefined Nothing
      , MetaField "egress_port"      (TBits 32) LeaveUndefined Nothing
      , MetaField "packet_path"      TInteger   LeaveUndefined Nothing
      , MetaField "instance"         (TBits 16) LeaveUndefined Nothing
      , MetaField "egress_timestamp" (TBits 64) FreshSymbolic  Nothing
      , MetaField "parser_error"     TError     LeaveUndefined Nothing
      ]
  , MetaBus "psa_egress_deparser_input_metadata_t"
      [ MetaField "egress_port"      (TBits 32) LeaveUndefined Nothing
      ]
  , MetaBus "psa_egress_output_metadata_t"
      [ MetaField "clone"            TBool      (InitConst (FillBool False)) Nothing
      , MetaField "clone_session_id" (TBits 16) LeaveUndefined               Nothing
      , MetaField "drop"             TBool      (InitConst (FillBool False)) Nothing
      ]
  ]

-- | The PSA ingress-output @drop@ initial (@true@: a packet is dropped unless the
-- program forwards it) — single-sourced with the PSA 'DropModel' polarity in
-- 'archSpec'. (The egress-output @drop@ initial is @false@, an independent
-- literal in the schema: a packet survived to egress leaves unless re-dropped.)
psaDropDefault :: Bool
psaDropDefault = True

-- | The hash/checksum algorithms PSA enables, by @PSA_HashAlgorithm_t@ member
-- name (identical in the bmv2 and dpdk includes ⇒ an arch-level fact). The shared
-- 'Runtime.Checksum' kernel is dispatched by these names.
psaHashAlgos :: [Text]
psaHashAlgos =
  [ "IDENTITY", "CRC32", "CRC32_CUSTOM", "CRC16", "CRC16_CUSTOM"
  , "ONES_COMPLEMENT16", "TARGET_DEFAULT" ]

-- | The PNA intrinsic-metadata schema (bmv2 @pna_nic@ widths; @PortId_t@ =
-- @bit<32>@). The PNA pipeline is a single pass — @PNA_NIC(MainParser, MainControl,
-- MainDeparser)@, no ingress/egress split — so there are just three structs. The
-- main-parser/main-input @input_port@ is 'FromPort'; @timestamp@ is 'FreshSymbolic'
-- (time is not modeled); @class_of_service@ (input) is 'FromInput'; @parser_error@
-- is 'LeaveUndefined' (the architecture assigns it from the parser outcome — the
-- A5a disposition, wired per-arch in B3b). @recirculated@ is @false@ in B3a (no
-- recirculation until B3b). The output struct's @class_of_service@ carries its
-- architecture-mandated @0@ initial as 'InitConst'.
pnaMetaSchema :: [MetaBus]
pnaMetaSchema =
  [ MetaBus "pna_main_parser_input_metadata_t"
      [ MetaField "recirculated" TBool      (InitConst (FillBool False)) Nothing
      , MetaField "input_port"   (TBits 32) FromPort                     Nothing
      ]
  , MetaBus "pna_main_input_metadata_t"
      [ MetaField "recirculated"     TBool      (InitConst (FillBool False)) Nothing
      , MetaField "timestamp"        (TBits 64) FromClock                    Nothing
      , MetaField "parser_error"     TError     LeaveUndefined               Nothing
      , MetaField "class_of_service" (TBits 8)  FromInput                    Nothing
      , MetaField "input_port"       (TBits 32) FromPort                     Nothing
      ]
  , MetaBus "pna_main_output_metadata_t"
      [ MetaField "class_of_service" (TBits 8)  (InitConst (FillInt 0)) Nothing
      ]
  ]

-- | The TNA/T2NA intrinsic-metadata schema (tofino1 widths; @PortId_t@ = bit<9>,
-- @QueueId_t@ = bit<5>, @MulticastGroupId_t@ = bit<16>). Two of the eight buses
-- are P4 @header@s (@ingress_intrinsic_metadata_t@, @egress_intrinsic_metadata_t@)
-- — the architecture provides them, so the driver marks them valid before
-- seeding. Inputs (@ingress_port@ 'FromPort', @ingress_mac_tstamp@ 'FromInput')
-- are seeded at ingress entry; queueing/timing fields are 'FreshSymbolic'; output
-- structs carry their forward-default initials ('InitConst' 0, single-sourced
-- with the 'DropByCtlBit' @drop_ctl@); everything the program writes
-- (@ucast_egress_port@) or the schedule sets (@egress_port@, @egress_rid@) is
-- 'LeaveUndefined' (omitted). T2NA adds the ghost bus + @CSUM_MBE@ in slice B4c.
tnaMetaSchema :: [MetaBus]
tnaMetaSchema =
  [ MetaBus "ingress_intrinsic_metadata_t"
      [ MetaField "ingress_port"       (TBits 9)  FromPort                Nothing
      , MetaField "ingress_mac_tstamp" (TBits 48) FromInput               Nothing
      , MetaField "resubmit_flag"      (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "packet_version"     (TBits 2)  FreshSymbolic           Nothing
      ]
  , MetaBus "ingress_intrinsic_metadata_from_parser_t"
      [ MetaField "global_tstamp" (TBits 48) FreshSymbolic Nothing
      , MetaField "global_ver"    (TBits 32) FreshSymbolic Nothing
      ]
  , MetaBus "ingress_intrinsic_metadata_for_tm_t"
      [ MetaField "ucast_egress_port"     (TBits 9)  (InitConst (FillInt 0)) Nothing
      , MetaField "bypass_egress"         (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "deflect_on_drop"       (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "ingress_cos"           (TBits 3)  (InitConst (FillInt 0)) Nothing
      , MetaField "qid"                   (TBits 5)  (InitConst (FillInt 0)) Nothing
      , MetaField "icos_for_copy_to_cpu"  (TBits 3)  (InitConst (FillInt 0)) Nothing
      , MetaField "copy_to_cpu"           (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "packet_color"          (TBits 2)  (InitConst (FillInt 0)) Nothing
      , MetaField "disable_ucast_cutthru" (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "enable_mcast_cutthru"  (TBits 1)  (InitConst (FillInt 0)) Nothing
      , MetaField "mcast_grp_a"           (TBits 16) (InitConst (FillInt 0)) Nothing
      , MetaField "mcast_grp_b"           (TBits 16) (InitConst (FillInt 0)) Nothing
      , MetaField "level1_mcast_hash"     (TBits 13) (InitConst (FillInt 0)) Nothing
      , MetaField "level2_mcast_hash"     (TBits 13) (InitConst (FillInt 0)) Nothing
      , MetaField "level1_exclusion_id"   (TBits 16) (InitConst (FillInt 0)) Nothing
      , MetaField "level2_exclusion_id"   (TBits 9)  (InitConst (FillInt 0)) Nothing
      , MetaField "rid"                   (TBits 16) (InitConst (FillInt 0)) Nothing
      ]
  , MetaBus "ingress_intrinsic_metadata_for_deparser_t"
      [ MetaField "drop_ctl"      (TBits 3) (InitConst (FillInt 0)) Nothing
      , MetaField "digest_type"   (TBits 3) (InitConst (FillInt 0)) Nothing
      , MetaField "resubmit_type" (TBits 3) (InitConst (FillInt 0)) Nothing
      , MetaField "mirror_type"   (TBits 3) (InitConst (FillInt 0)) Nothing
      ]
  , MetaBus "egress_intrinsic_metadata_t"
      [ MetaField "enq_qdepth"           (TBits 19) FreshSymbolic               Nothing
      , MetaField "enq_congest_stat"     (TBits 2)  FreshSymbolic               Nothing
      , MetaField "enq_tstamp"           (TBits 18) FreshSymbolic               Nothing
      , MetaField "deq_qdepth"           (TBits 19) FreshSymbolic               Nothing
      , MetaField "deq_congest_stat"     (TBits 2)  FreshSymbolic               Nothing
      , MetaField "app_pool_congest_stat" (TBits 8) FreshSymbolic               Nothing
      , MetaField "deq_timedelta"        (TBits 18) FreshSymbolic               Nothing
      , MetaField "egress_qid"           (TBits 5)  FreshSymbolic               Nothing
      , MetaField "egress_cos"           (TBits 3)  FreshSymbolic               Nothing
      , MetaField "deflection_flag"      (TBits 1)  FreshSymbolic               Nothing
      , MetaField "egress_rid"           (TBits 16) LeaveUndefined              Nothing
      , MetaField "egress_rid_first"     (TBits 1)  LeaveUndefined              Nothing
      , MetaField "pkt_length"           (TBits 16) (Derived PacketLengthBytes) Nothing
      ]
  , MetaBus "egress_intrinsic_metadata_from_parser_t"
      [ MetaField "global_tstamp" (TBits 48) FreshSymbolic Nothing
      , MetaField "global_ver"    (TBits 32) FreshSymbolic Nothing
      ]
  , MetaBus "egress_intrinsic_metadata_for_deparser_t"
      [ MetaField "drop_ctl"        (TBits 3) (InitConst (FillInt 0)) Nothing
      , MetaField "mirror_type"     (TBits 3) (InitConst (FillInt 0)) Nothing
      , MetaField "coalesce_flush"  (TBits 1) (InitConst (FillInt 0)) Nothing
      , MetaField "coalesce_length" (TBits 7) (InitConst (FillInt 0)) Nothing
      ]
  , MetaBus "egress_intrinsic_metadata_for_output_port_t"
      [ MetaField "capture_tstamp_on_tx" (TBits 1) (InitConst (FillInt 0)) Nothing
      , MetaField "update_delay_on_tx"   (TBits 1) (InitConst (FillInt 0)) Nothing
      ]
  ]

-- | The uBPF @standard_metadata@ schema from @ubpf_model.p4@. The architecture
-- provides @input_port@ and derives @packet_length@ from the input packet; the
-- remaining fields are program outputs or hidden target state and stay undefined
-- until the program writes them. Disposition is not read from this struct:
-- @mark_to_drop@ / @mark_to_pass@ update hidden 'ArchState' instead.
ubpfMetaSchema :: [MetaBus]
ubpfMetaSchema =
  [ MetaBus "standard_metadata"
      [ MetaField "input_port"    (TBits 32) FromPort                    Nothing
      , MetaField "packet_length" (TBits 32) (Derived PacketLengthBytes) Nothing
      , MetaField "output_action" TInteger   LeaveUndefined              Nothing
      , MetaField "output_port"   (TBits 32) LeaveUndefined              Nothing
      , MetaField "clone"         TBool      LeaveUndefined              Nothing
      , MetaField "clone_port"    (TBits 32) LeaveUndefined              Nothing
      ]
  ]

-- | The XDP switch metadata schema from @xdp_model.p4@. @xdp_input.input_port@
-- is supplied by the harness; @xdp_output@ is written by the switch control.
xdpMetaSchema :: [MetaBus]
xdpMetaSchema =
  [ MetaBus "xdp_input"
      [ MetaField "input_port" (TBits 32) FromPort Nothing ]
  , MetaBus "xdp_output"
      [ MetaField "output_action" TInteger   LeaveUndefined Nothing
      , MetaField "output_port"   (TBits 32) LeaveUndefined Nothing
      ]
  ]

-- | Level 0 of the implementation-defined lattice: the P4-16 LANGUAGE
-- over-approximation — every knob at its most-permissive ("unspecified") setting,
-- before any architecture or device narrows it. Each implementation-defined enum
-- carries its own unspecified case, so this is a genuine value, not a placeholder.
topImpl :: ImplDefined
topImpl = ImplDefined
  { idUndefined    = const Arbitrary
  , idRegisterInit = Just UndefinedInit
  , idDirectCtr    = AtCount
  , idTieBreak     = TieNondet
  , idEntryAnnPriority = IgnoreEntryAnnPriority
  , idExtern       = TargetExterns RandomUnspecified
  , idStateful     = StatefulBehavior SrTCM (CounterBasis False 0) NonAtomicRMW
  , idReplication  = ReplicationLimits Nothing Nothing InstanceFromConfig False
  }

-- | Level 1: the abstract target ('P4.SpecOf') of an architecture — 'topImpl'
-- narrowed by what the architecture guarantees. Per-arch, so it encodes real
-- divergence (eBPF/XDP expose no @register@ extern at all); arch-specific
-- tightenings beyond that are Phase-B work.
abstractFor :: P4.Architecture -> ImplDefined
abstractFor P4.Core = topImpl
abstractFor P4.XDP  = topImpl { idRegisterInit = Nothing }
-- PSA mandates RFC 2698 (two-rate three-color) metering for every conforming
-- target (the @Meter.execute@ contract in psa.p4) — an arch-level narrowing of
-- 'topImpl', independent of the device. (Carried data; consultation deferred.)
abstractFor P4.PSA  = topImpl { idStateful = (idStateful topImpl) { sbMeterAlgo = TrTCM } }
-- PNA's @Meter.execute@ contract (pna.p4) is RFC 2698, like PSA — an arch-level
-- narrowing of 'topImpl', independent of the device. (Carried data; consultation
-- deferred with PSA's.)
abstractFor P4.PNA  = topImpl { idStateful = (idStateful topImpl) { sbMeterAlgo = TrTCM } }
-- TNA/T2NA are modeled at the abstract-target level only (no concrete Tofino
-- device, decisions 14–15). The arch guarantees that matter for the
-- implementation-defined boundary are already 'topImpl' defaults — a Tofino PHV
-- read is undefined garbage ('Arbitrary', not zero), registers without an
-- explicit @initial_value@ are 'UndefinedInit', and ties are unspecified
-- ('TieNondet') absent a pinned device. (The arch-level profile tightenings —
-- saturation, hash over @HashAlgorithm_t@, match_kinds — live in 'archSpec'.)
abstractFor P4.TNA  = topImpl
abstractFor P4.T2NA = topImpl
abstractFor _       = topImpl

-- | Level 2: a concrete device — its architecture's abstract target with the
-- choices the device realizes pinned. Unpinned fields fall through to the
-- arch-level over-approximation (Phase B refines them per device).
implFor :: P4.TargetChoice -> ImplDefined
implFor (P4.SpecOf a)   = abstractFor a
implFor (P4.Concrete t) = (abstractFor (archOfTarget t))
  { idUndefined    = const (undefinedVerdict t)
  , idRegisterInit = registerInit t
  , idDirectCtr    = directCtr t
  , idTieBreak     = LowestIndexWins   -- every modeled device resolves ties by install order
  , idEntryAnnPriority = annPrioPolicy t
  }
  where
    -- The bmv2-JSON backend family (v1model/PSA/PNA bmv2) consumes @\@priority@ on
    -- source-declared entries via the shared @ControlConverter@; DPDK is a
    -- distinct backend and the eBPF family does not.
    annPrioPolicy P4.Bmv2    = HonorEntryAnnPriority
    annPrioPolicy P4.PsaBmv2 = HonorEntryAnnPriority
    annPrioPolicy P4.PnaBmv2 = HonorEntryAnnPriority
    annPrioPolicy _          = IgnoreEntryAnnPriority
    -- bmv2/eBPF/DPDK/p4tc zero-init their storage, so an undefined read is a
    -- deterministic zero. (Tofino, which leaves garbage, is not a concrete device
    -- here — it is modeled at the abstract-target level where the verdict is
    -- 'Arbitrary'; see 'abstractFor P4.TNA'.)
    undefinedVerdict _ = Zero

    registerInit P4.Bmv2       = Just ZeroInit
    registerInit P4.PsaBmv2    = Just ZeroInit
    registerInit P4.PsaDpdk    = Just ZeroInit
    registerInit P4.PnaBmv2    = Just ZeroInit
    registerInit P4.EbpfKernel = Just ZeroInit
    registerInit P4.Ubpf       = Just ZeroInit
    registerInit P4.Xdp        = Nothing
    registerInit _             = Just UndefinedInit

    directCtr P4.Bmv2 = AtApply
    directCtr _       = AtCount
