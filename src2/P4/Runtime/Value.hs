{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveAnyClass #-}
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

-- | Mode-polymorphic values for the P4 interpreter.
-- This module defines Value types that work in both concrete (C) and symbolic (S) modes.
module Runtime.Value
  (
    Value(..)
  , Handle(..)
  , Bound(..)
  , Header(..)
  -- , ValueTag(..)
  -- , BVShape(..)
  -- , valueTag
  , PacketTail(..)
  , EmittedPacket(..)
  , OutCopy(..)
  , PacketPath(..)
  , Packet(..)
  , GetFunction
  , emptyPacketCursor
  , infPacketCursor
  , packetCursorFromBytes
  , defaultPacketCapacityBytes
  , serializedWidth
  , conjoinLeafDef
  , errorNameEq
  , errorNameNeq
  , liftConcrete
  ) where

import Data.Proxy (Proxy(..))
import qualified Data.Text as T
import Data.Word (Word8)
import GHC.Generics (Generic)
import GHC.TypeNats (natVal)
import Grisette
import Grisette.Unified
import qualified Grisette.Unified as U

import Runtime.Object
import Foundation.Stateful
import Foundation.Type

--------------------------------------------------------------------------------
-- Unified Value Type
--------------------------------------------------------------------------------

-- | Mode-polymorphic value representation.
-- In concrete mode (C), this uses regular Haskell types.
-- In symbolic mode (S), this uses Grisette symbolic types.
--
-- Primitive values carry a definedness bit (GetBool mode) to track initialization.
-- This enables merging of values where one branch initialized and another didn't.
-- In concrete mode: defined=False triggers runtime error on access.
-- In symbolic mode: defined is symbolic, enabling proper ITE merging.
data Value (mode :: EvalModeTag)
  -- Primitive values with definedness bit (first arg)
  = VBool (GetBool mode) (GetBool mode)         -- ^ (defined, value) Boolean (P4 bool)
  | VBits (GetBool mode) (GetSomeWordN mode)    -- ^ (defined, value) Bitvector (P4 bit<W>)
  | VInt (GetBool mode) Integer (GetInteger mode) -- ^ (defined, width, value) Signed integer (P4 int<W>)
  | VInteger (GetBool mode) (GetInteger mode)   -- ^ (defined, value) Unbounded integer
  | VString (GetBool mode) (GetData mode String) -- ^ (defined, value) String value
  | VError (GetBool mode) (GetData mode P4ErrorName) -- ^ (defined, value) P4 error member
  | VVoid                                       -- ^ Unit type for void returns (no definedness needed)
  | VDontCare                                   -- ^ Wildcard value (_) for select patterns
  | VRange (Value mode) (Value mode)             -- ^ Lazy inclusive finite range (lo .. hi)
  | VList [Value mode]                           -- ^ Materialized finite collection
  -- Compound values (definedness tracked per-field)
  | VStruct [(String, Value mode)]              -- ^ Struct fields (each field has own definedness)
  | VHeader (Header mode)                       -- ^ Header with validity
  | VHeaderUnion String [(String, Header mode)] -- ^ Header union with member headers
  | VHeaderStack Integer (GetInteger mode) ValType [Value mode]
      -- ^ Header stack: size, nextIndex (mode-polymorphic), element type, elements
  | VTuple [Value mode]                         -- ^ Tuple (each element has own definedness)
  -- Variable-length bitvector (P4 varbit<N>)
  | VVarbit (GetBool mode)             -- ^ Definedness bit
            Integer                    -- ^ Max width from declaration (e.g., 8032 for varbit<8032>)
            (GetSomeWordN mode)        -- ^ Data bits (padded to max width with fresh symbolic bits)
            (GetInteger mode)          -- ^ Actual length in bits (symbolic in S mode)
      -- ^ For symbolic execution: data is max-width symbolic, length tracks actual extracted size
      -- Access beyond length is undefined behavior; length queries return symbolic length
  -- Packet special marker
  | VInf                               -- ^ Infinite symbolic bytes marker (for packet input lists)
      -- ^ In concrete mode: should not appear (error if extracted from)
      -- ^ In symbolic mode: when encountered during extraction, generate fresh symbolic bits
  | VPacketTail (GetInteger mode)      -- ^ Deferred unparsed packet remainder: start bit index (deparse cursor); bytes/length resolved from the packet under a model.
  | VMissingInput ValType String          -- ^ Strict-mode sentinel for an UNPROVIDED architecture-input field: its declared type and qualified name. Carries no runtime payload; it is forced by 'demand' at operator-operand sites (a use), where it raises a MissingInput error. Only ever created under 'Strict' missing-input policy (Permissive seeds the default value directly), so it is unconditionally an error to use.
  deriving (Generic)

--------------------------------------------------------------------------------
-- Block-typed handles & environment bindings
--------------------------------------------------------------------------------

-- | A block-typed runtime handle: a reference to a non-value entity (§18.2
-- instance). Lifted out of 'Value' (was @VObject@/@VStatefulRef@) because these
-- have a /block/ type, not a value type — they are not values. An object handle
-- now carries its 'BType' (the former @VObject@ carried no type at all).
data Handle
  = HObject   !ObjectId !BlockType              -- ^ extern/control/parser/package instance, typed
  | HStateful !StatefulSchemaId !StatefulKind   -- ^ register/counter/meter schema reference
  | HPacket   !PacketRole                       -- ^ core.p4 packet_in / packet_out object, by role (one buffer per role)
  deriving (Eq, Show, Generic)

-- | A runtime / Γ binding is a value OR a block-typed handle — handles are not
-- values, so the scope binds this sum rather than stuffing handles into 'Value'.
data Bound mode = BVal !(Value mode) | BHandle !Handle
  deriving (Generic)

deriving via (Default Handle)        instance Mergeable Handle
instance Mergeable (Bound 'C) where rootStrategy = NoStrategy
deriving via (Default (Bound 'S))    instance Mergeable (Bound 'S)

--------------------------------------------------------------------------------
-- Header Type
--------------------------------------------------------------------------------

-- | Mode-polymorphic header with validity flag.
data Header (mode :: EvalModeTag) = Header
  { hdrName   :: String                         -- ^ e.g. "ipv4"
  , hdrValid  :: GetBool mode                   -- ^ isValid flag
  , hdrFields :: [(String, Value mode)]         -- ^ Field name -> value
  }
  deriving (Generic)

--------------------------------------------------------------------------------
-- Packet Type
--------------------------------------------------------------------------------

type family GetFunction (mode :: EvalModeTag) a b where
  GetFunction 'C a b = a =-> b
  GetFunction 'S a b = SymType a -~> SymType b

-- | The packet under parse/deparse: one flat symbolic bitvector plus a symbolic
-- length. There is no byte-index function and no @archSize@: 'bits' carries its
-- own (per-run concrete) width, so the whole packet is a single Grisette
-- solvable leaf that merges with 'symIte' (Grisette POPL'23 §3.1) instead of a
-- length-indexed structure. Payload is NOT modelled — the buffer width is
-- exactly the parser's reach (the abstract interpreter's parse-depth bound).
data Packet (mode :: EvalModeTag) = PacketCursor
    { bits    :: U.GetSomeWordN mode  -- ^ Flat bits, MSB-first wire order; width = 8·(parse-depth bound), a per-run concrete constant.
    , cursor  :: U.GetInteger mode    -- ^ Read position in bits (concrete in practice; advances by known widths).
    , wireLen :: U.GetWordN mode 32   -- ^ True received length in bits; gates PacketTooShort; may exceed someBVWidth bits (the opaque payload tail past the parse-reach buffer).
    }
    deriving (Generic)

deriving via (Default (Packet 'S)) instance Mergeable (Packet 'S)

-- | Default symbolic packet capacity in bytes (MTU). Phase 2 derives a tighter
-- bound from the parser graph; this is the fallback.
defaultPacketCapacityBytes :: Int
defaultPacketCapacityBytes = 1500

-- | Build a concrete packet cursor from raw bytes.
-- The function domain is byte offsets, so each entry stores the byte at that
-- position and the packet length tracks the exact number of valid bits.
packetCursorFromBytes :: [Word8] -> Packet 'C
packetCursorFromBytes bytes =
  PacketCursor
    { bits    = bv (max 8 (length bytes * 8)) packedValue
    , cursor  = 0
    , wireLen = fromIntegral (length bytes * 8)
    }
  where
    -- Wire order: the first byte is the most significant (network byte order).
    packedValue :: Integer
    packedValue = foldl (\acc byte -> acc * 256 + toInteger byte) 0 bytes

-- | Build an empty packet cursor. This is the canonical packet-independent
-- default for runtime construction sites that do not yet have packet input.
emptyPacketCursor :: forall mode. U.DecideEvalMode mode => Packet mode
emptyPacketCursor =
  PacketCursor
    { bits    = U.withMode @mode (bv 8 (0 :: Integer)) (ssymBV 8 (identifier (T.pack "packet.empty")))
    , cursor  = U.withMode @mode 0 (con 0)
    , wireLen = U.withMode @mode 0 (con 0)
    }

-- | Build a symbolic packet cursor with unconstrained contents and length.
-- MUST NOT be used: it has no live caller, and its symbol identity
-- ("packet.input"/"packet.input.bitLength") is not settled under the P-A
-- naming substrate (packet-input identity is the harness's responsibility).
infPacketCursor :: Int -> Packet 'S
infPacketCursor capacityBytes =
  PacketCursor
    { bits    = ssymBV (max 8 (capacityBytes * 8)) (identifier (T.pack "packet.input"))
    , cursor  = con 0
    , wireLen = ssym (identifier (T.pack "packet.input.bitLength")) :: SymWordN 32
    }

--------------------------------------------------------------------------------
-- Emitted Packet (Output Tracking)
--------------------------------------------------------------------------------

data PacketTail (mode :: EvalModeTag) = PacketTail
  { ptBits   :: U.GetSomeWordN mode
  , ptCursor :: U.GetInteger mode
  , ptBitLen :: U.GetWordN mode 32
  }
  deriving (Generic)

deriving via (Default (PacketTail 'S)) instance Mergeable (PacketTail 'S)

-- | The single output packet built by the deparser: an optional emitted-header
-- packet plus the unparsed input tail. 'Nothing' means the deparser's static
-- emit bound is zero, so no header backing buffer exists. A present 'Packet'
-- owns both its fixed bitvector capacity and its live wire length.
data EmittedPacket (mode :: EvalModeTag) = EmittedPacket
  { epHeaders :: Maybe (Packet mode)
  , epTail    :: PacketTail mode         -- ^ Unparsed input suffix appended after emitted headers.
  }
  deriving (Generic)

-- | One candidate output copy in the guarded-copy set an arch driver produces.
-- Each pipeline path (unicast, clone I2E/E2E, resubmit, a multicast replica) is
-- a FIXED slot; its symbolic forwarding decision lives in 'ocPresent', so the
-- copy set has path-invariant length and merges to a single ORG normal form
-- (Grisette POPL'23) instead of splitting one branch per decision.
data OutCopy (mode :: EvalModeTag) = OutCopy
  { ocPresent  :: GetBool mode           -- ^ whether this copy is emitted (the forwarding decision)
  , ocPort     :: Maybe (U.GetSomeWordN mode) -- ^ egress port; 'Nothing' for port-less filter arches (EBPF), 'Just' otherwise. Width-erased so each arch carries its native port width
  , ocPacket   :: EmittedPacket mode     -- ^ the deparsed packet for this copy
  , ocPath     :: PacketPath             -- ^ concrete provenance of this slot (normal / clone / resubmit / recirculate); path-invariant per slot
  , ocInstance :: Maybe (U.GetSomeWordN mode) -- ^ replica instance id (v1model @egress_rid@ / PSA @EgressInstance_t@); 'Nothing' when the path has none
  , ocCoS      :: Maybe (U.GetSomeWordN mode)  -- ^ class-of-service for this copy; 'Nothing' when the path has none
  }
  deriving (Generic)

-- | The concrete provenance of an 'OutCopy' slot. Each pipeline path is a fixed
-- slot, so the path is concrete and path-invariant (the same-index slot always
-- carries the same path on every symbolic path); it merges as a leaf and never
-- becomes symbolic, preserving the path-invariant length of the copy set.
data PacketPath
  = PNormal | PNormalUnicast | PNormalMulticast
  | PCloneI2E | PCloneE2E | PResubmit | PRecirculate
  deriving (Eq, Show, Generic)


--------------------------------------------------------------------------------
-- Value Constructors
--------------------------------------------------------------------------------

-- | Create a boolean value with explicit definedness.
-- mkBoolValue :: GetBool mode -> GetBool mode -> Value mode
-- mkBoolValue defined val = VBool defined val

-- | Create a defined boolean value (convenience: always defined).
-- -- Uses withMode to produce the right "true" value for each mode.
-- mkDefinedBool :: forall mode. (EvalModeBase mode) => GetBool mode -> Value mode
-- mkDefinedBool val = U.withMode @mode
--   (VBool True val)       -- Concrete: defined = True
--   (VBool (con True) val) -- Symbolic: defined = con True

-- -- | Create a bitvector value with explicit definedness.
-- mkBitsValue :: GetBool mode -> GetSomeWordN mode -> Value mode
-- mkBitsValue defined val = VBits defined val

-- -- | Create an unbounded integer value with explicit definedness.
-- mkIntegerValue :: GetBool mode -> GetInteger mode -> Value mode
-- mkIntegerValue defined val = VInteger defined val

-- -- | Create a defined unbounded integer value (convenience: always defined).
-- -- Uses withMode to produce the right "true" value for each mode.
-- mkDefinedInteger :: forall mode. (EvalModeBase mode) => GetInteger mode -> Value mode
-- mkDefinedInteger val = U.withMode @mode
--   (VInteger True val)       -- Concrete: defined = True
--   (VInteger (con True) val) -- Symbolic: defined = con True

-- -- | Create a struct value from fields.
-- mkStructValue :: [(String, Value mode)] -> Value mode
-- mkStructValue = VStruct

--------------------------------------------------------------------------------
-- Value Inspection
--------------------------------------------------------------------------------

serializedWidth :: Num (U.GetInteger mode) => Value mode -> U.GetInteger mode
serializedWidth (VBool _ _) = 1
serializedWidth (VBits _ (SomeBV (_ :: bv n))) = fromIntegral (natVal (Proxy @n))
serializedWidth (VBits _ (SomeBVLit _)) = error "serializedWidth: literal has undetermined width"
serializedWidth (VInt _ w _) = fromInteger w
serializedWidth (VVarbit _ _ _ len) = len
serializedWidth (VStruct fields) = sum (map (serializedWidth . snd) fields)
serializedWidth (VHeader hdr) = sum (map (serializedWidth . snd) (hdrFields hdr))
serializedWidth _ = error "serializedWidth: unsupported value type"

-- | Fold a definedness condition into every scalar leaf of a value: each leaf's
-- definedness bit becomes @leafDef .&& cond@, composite shape preserved. Used to
-- mark a header's fields uninitialized on re-validate (cond = the header's PRIOR
-- validity, so an already-valid header is idempotent and an invalid->valid one
-- gets undefined fields) and to force the realize-at-read gate on a field of an
-- invalid header (cond = False). Non-leaf, non-composite values pass through.
conjoinLeafDef :: forall mode. U.EvalModeBase mode => GetBool mode -> Value mode -> Value mode
conjoinLeafDef cond = go
  where
    go = \case
      VBits    d w     -> VBits    (d .&& cond) w
      VBool    d b     -> VBool    (d .&& cond) b
      VInt     d w i   -> VInt     (d .&& cond) w i
      VInteger d i     -> VInteger (d .&& cond) i
      VVarbit  d w b l -> VVarbit  (d .&& cond) w b l
      VError   d e     -> VError   (d .&& cond) e
      VString  d s     -> VString  (d .&& cond) s
      VStruct  fs      -> VStruct  [(n, go v) | (n, v) <- fs]
      VTuple   vs      -> VTuple   (map go vs)
      VList    vs      -> VList    (map go vs)
      VRange   lo hi   -> VRange   (go lo) (go hi)
      VHeader  h       -> VHeader  (goHdr h)
      VHeaderUnion n ms -> VHeaderUnion n [(k, goHdr h) | (k, h) <- ms]
      VHeaderStack sz ix et hs -> VHeaderStack sz ix et (map go hs)
      v                -> v
    goHdr h = h { hdrFields = [(n, go v) | (n, v) <- hdrFields h] }


--------------------------------------------------------------------------------
-- Value Conversion
--------------------------------------------------------------------------------

-- -- | Extract boolean from a value (errors if not a boolean).
-- -- Note: This returns the value regardless of definedness - caller should check isDefined.
-- toBool :: Value mode -> GetBool mode
-- toBool (VBool _ b) = b
-- toBool _ = error "toBool: not a boolean value"

-- | Compare mode-polymorphic P4 error names without exposing the concrete
-- representation used by GetData.
errorNameEq :: forall mode. EvalModeBase mode
            => GetData mode P4ErrorName -> GetData mode P4ErrorName -> GetBool mode
errorNameEq lhs rhs = U.withMode @mode
  (lhs == rhs)
  (U.simpleMerge $ do
    P4ErrorName lhsName <- lhs
    P4ErrorName rhsName <- rhs
    return $ con (lhsName == rhsName))

errorNameNeq :: forall mode. EvalModeBase mode
             => GetData mode P4ErrorName -> GetData mode P4ErrorName -> GetBool mode
errorNameNeq lhs rhs = U.withMode @mode
  (lhs /= rhs)
  (U.simpleMerge $ do
    P4ErrorName lhsName <- lhs
    P4ErrorName rhsName <- rhs
    return $ con (lhsName /= rhsName))

--------------------------------------------------------------------------------
-- Mergeable Instances
--------------------------------------------------------------------------------

-- | Mergeable instance for Header in concrete mode.
-- In concrete mode, there's no symbolic branching, so we use NoStrategy.
instance Mergeable (Header 'C) where
  rootStrategy = NoStrategy

-- | Mergeable instance for Header in symbolic mode.
deriving via (Default (Header 'S)) instance Mergeable (Header 'S)

data BVShape
  = BVKnownWidth Int
  | BVUnknownWidth
  deriving (Eq, Ord, Show)

-- | Mergeable instance for EmittedPacket in concrete mode.
instance Mergeable (EmittedPacket 'C) where
  rootStrategy = NoStrategy

-- | Mergeable instance for EmittedPacket in symbolic mode.
deriving via (Default (EmittedPacket 'S)) instance Mergeable (EmittedPacket 'S)

-- | Mergeable instances for OutCopy (the guarded-copy slot).
instance Mergeable (OutCopy 'C) where
  rootStrategy = NoStrategy
deriving via (Default (OutCopy 'S)) instance Mergeable (OutCopy 'S)

-- | 'PacketPath' is concrete and path-invariant per slot, so it merges as a leaf
-- (the sorted 'Default' strategy); two slots merged at the same index always
-- share a path, so this never produces a symbolic path.
deriving via (Default PacketPath) instance Mergeable PacketPath

-- | Mergeable instance for Value in concrete mode.
-- In concrete mode, there's no symbolic branching, so we use NoStrategy.
instance Mergeable (Value 'C) where
  rootStrategy = NoStrategy

-- | Mergeable instance for Value in symbolic mode.
deriving via (Default (Value 'S)) instance Mergeable (Value 'S)

-- | Lift a fully-concrete compile-time value (@Value 'C@) into the current
-- mode's value: the identity in concrete mode, and a per-leaf concrete->symbolic
-- conversion (Grisette's generic 'ToSym') in symbolic mode. Backs the runtime
-- read of an elaboration-folded top-level @const@ (§18.2, Step 7).
deriving via (Default (Header 'S)) instance ToSym (Header 'C) (Header 'S)
deriving via (Default (Value 'S))  instance ToSym (Value 'C)  (Value 'S)

liftConcrete :: forall mode. U.DecideEvalMode mode => Value 'C -> Value mode
liftConcrete v = U.withMode @mode v (toSym v)

-- | Tag type for Value constructor discrimination.
-- Used by shape helpers that need a concrete structural summary of values.
-- The tag carries every structural fact needed by the pure same-shape merge:
-- widths, field names, element types, list lengths, and object identity.
-- Values with different tags stay as separate Union branches.
data ValueTag
  = TagBool
  | TagBits BVShape       -- ^ Bitvector with width, or undetermined literal
  | TagInt Integer        -- ^ Signed int with width
  | TagInteger
  | TagString
  | TagError
  | TagVoid               -- ^ Void type (replaces TagUnit TVoid)
  | TagDontCare           -- ^ Wildcard (_)
  | TagRange ValueTag ValueTag
  | TagList [ValueTag]
  | TagStruct [(String, ValueTag)]
  | TagHeader HeaderShape
  | TagHeaderUnion String [(String, HeaderShape)]
  | TagHeaderStack Integer ValType [ValueTag]
  | TagTuple [ValueTag]
  | TagVarbit Integer BVShape
  | TagInf                -- ^ Infinite symbolic marker
  | TagPacketTail         -- ^ Deferred packet remainder (start index merges via ITE)
  | TagMissingInput ValType String  -- ^ Unprovided arch-input sentinel (declared type, qualified name)
  deriving (Eq, Ord, Show)

data HeaderShape = HeaderShape String [(String, ValueTag)]
  deriving (Eq, Ord, Show)

--------------------------------------------------------------------------------
-- Show Instances (Concrete Mode)
--------------------------------------------------------------------------------

-- | Show instance for EmittedPacket in concrete mode (derived; all concrete
-- fields are Show, so no hand-formatting).
deriving instance Show (PacketTail 'C)
instance Show (EmittedPacket 'C) where
  show ep = "EmittedPacket {epHeaders = " ++ headerState
         ++ ", epTail = " ++ show (epTail ep) ++ "}"
    where
      headerState = case epHeaders ep of
        Nothing -> "Nothing"
        Just _  -> "Just <packet>"

-- | Show instance for OutCopy in concrete mode.
instance Show (OutCopy 'C) where
  show oc = "OutCopy { ocPresent = " ++ show (ocPresent oc)
            ++ ", ocPort = " ++ show (ocPort oc)
            ++ ", ocPacket = " ++ show (ocPacket oc)
            ++ ", ocPath = " ++ show (ocPath oc)
            ++ ", ocInstance = " ++ show (ocInstance oc)
            ++ ", ocCoS = " ++ show (ocCoS oc) ++ " }"

-- | Show instance for Header in concrete mode.
-- Uses standalone deriving since GetBool 'C = Bool which has Show.
deriving instance Show (Header 'C)

-- | Show instance for Value in concrete mode.
deriving instance Show (Value 'C)
