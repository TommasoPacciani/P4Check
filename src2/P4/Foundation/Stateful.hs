{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DerivingVia #-}

-- | Stateful *schema* descriptors: the stable, IR-facing "what is this
-- register/counter/meter" types — identifiers, kind, element schema, and the
-- per-leaf lane schema. These are referenced by the Core IR
-- ('StatefulSchemaId') and the elaborator ('StatefulKind' + the schemas

-- import the carrier.
module Foundation.Stateful
  ( LaneId(..)
  , StatefulKind(..)
  , CounterRepr(..)
  , counterReprType
  , FieldPath(..)
  , LaneRole(..)
  , LaneSchema(..)
  , StatefulSchemaId(..)
  , statefulSchemaId
  , Carrier(..)
  , Indexing(..)
  , MeterMode(..)
  , MeterColor(..)
  , meterCellType
  , lanesOfType
  , keyWidthForSize
  ) where

import GHC.Generics (Generic)
import Data.Data (Data)
import Data.List (intercalate)
import Grisette

import Foundation.Type (VType(..), ValType)

newtype LaneId = LaneId
  { unLaneId :: String
  }
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default LaneId)

instance ExtractSym LaneId where
  extractSymMaybe _ = Just emptySet

instance SubstSym LaneId where
  substSym _ _ = id

instance EvalSym LaneId where
  evalSym _ _ = id

data StatefulKind
  = StatefulRegister
  | StatefulCounter
  | StatefulMeter
  deriving (Eq, Ord, Show, Generic, Data)
  deriving Mergeable via (Default StatefulKind)

-- | How a counter cell is shaped, arch-neutral (counter-model.md CM-D2). One ADT
-- folds the cell SHAPE and the leaf type together so illegal combinations are
-- unrepresentable; the readable element 'Type' is a total derivation
-- ('counterReprType'). Abstract counts (PSA/v1model, width implementation-defined)
-- are unbounded; a 'RawCount' is a fixed-width value (ebpf @CounterArray@: W=32).
data CounterRepr
  = Packets             -- ^ one abstract (unbounded) packet count
  | Bytes               -- ^ one abstract byte count
  | PacketsAndBytes     -- ^ two abstract counts, both control-plane-readable
  | RawCount Integer    -- ^ one fixed-width @bit<W>@ value
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default CounterRepr)

-- | The element 'Type' a 'CounterRepr' shreds into via 'lanesOfType' (CM-D2).
-- PACKETS_AND_BYTES is a named two-field struct (self-describing for control-plane
-- reads, and on the fully-supported struct value/seed/read path — a positional
-- 'TTuple' is not handled by 'defaultValueFromType').
counterReprType :: CounterRepr -> ValType
counterReprType = \case
  Packets         -> TInteger
  Bytes           -> TInteger
  PacketsAndBytes -> TStruct "$counter_packets_and_bytes" [("packets", TInteger), ("bytes", TInteger)]
  RawCount w      -> TBits w

newtype FieldPath = FieldPath
  { unFieldPath :: [String]
  }
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default FieldPath)

-- | Whether a stored leaf is a structural leaf (header @$valid@, header-union
-- one-hot tag, header-stack @$nextIndex@) — a bare array with no definedness
-- taint — or an ordinary content leaf, which carries a sibling defined bit.
data LaneRole
  = Structural
  | Content
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default LaneRole)

data LaneSchema
  = BoolLaneSchema LaneId FieldPath LaneRole
  | IntegerLaneSchema LaneId FieldPath LaneRole
  | BitsLaneSchema LaneId FieldPath Integer LaneRole
  | IntLaneSchema LaneId FieldPath Integer LaneRole
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default LaneSchema)

newtype StatefulSchemaId = StatefulSchemaId
  { unStatefulSchemaId :: String
  }
  deriving (Eq, Ord, Show, Generic, Data)
  deriving Mergeable via (Default StatefulSchemaId)

statefulSchemaId :: StatefulKind -> String -> StatefulSchemaId
statefulSchemaId kind name =
  StatefulSchemaId (kindPrefix kind ++ ":" ++ name)
  where
    kindPrefix StatefulRegister = "register"
    kindPrefix StatefulCounter = "counter"
    kindPrefix StatefulMeter = "meter"

--------------------------------------------------------------------------------
-- Lane carrier descriptor (the runtime view of a stateful instance's storage).
-- Used standalone for header stacks (Cell.elemSchema synthesises one inline)
-- and embedded inside an 'ExternInstance' for stateful externs (register /
-- counter / meter). Mergeable: rides inside 'Cell' constructors which are
-- merged on the symbolic side.
--------------------------------------------------------------------------------

data Carrier = Carrier
  { cId       :: !StatefulSchemaId
  , cKeyWidth :: !Integer
  , cElemType :: !(Maybe ValType)   -- ^ element value type (registers/stacks; 'Nothing' for lane-less counter/meter carriers until the Driver dimensions them)
  , cLanes    :: ![LaneSchema]
  }
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default Carrier)

-- | How a counter / meter is addressed: directly (one cell per matched table
-- entry; PSA @DirectCounter@ / @DirectMeter@) or by an explicit index
-- (@count(i)@ / @execute(i)@; PSA @Counter@ / @Meter@). Register has no
-- direct form (its constructors all carry @size@) and so does not use this
-- type.
data Indexing
  = Direct
  | Indexed !Integer
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default Indexing)

-- | Meter accounting mode (RFC 2698 colour-blind / colour-aware variants share
-- this; the variant selection is at the @execute@ method level, not the
-- meter's static shape).
data MeterMode
  = MeterPackets
  | MeterBytes
  deriving (Eq, Ord, Show, Generic)
  deriving Mergeable via (Default MeterMode)

-- | RFC 2698 meter colour. The on-the-wire code (the enum-member value of a
-- program's colour type, or a target default for v1model's bare @bit<W>@) is
-- resolved at the meter op's result site; this is the abstract result.
data MeterColor = Green | Yellow | Red
  deriving (Eq, Ord, Show, Enum, Bounded, Generic)
  deriving Mergeable via (Default MeterColor)

-- | The element type of an indexed or direct meter cell: the colour-marker
-- bucket state. @tc@ is the committed-bucket tokens; @tp@ is the second-bucket
-- tokens (the peak bucket for trTCM, the excess bucket for srTCM); @last@ is the
-- @ecTime@ instant of the last refill (0 = never refilled, treated as full on
-- the first configured execute); @color@ is the last result colour as a
-- 'MeterColor' ordinal (seed 0 = @fromEnum Green@). The on-the-wire colour code
-- is resolved from this ordinal at the meter op's result site.
meterCellType :: ValType
meterCellType = TStruct "$meter_bucket"
  [ ("tc",    TInteger)
  , ("tp",    TInteger)
  , ("last",  TInteger)
  , ("color", TInteger)
  ]

--------------------------------------------------------------------------------
-- Shred layout: a P4 'Type' -> its per-leaf 'LaneSchema's, plus the cell-index
-- key width. The single source of truth for both the elaborator's register
-- schemas and the P3 cell store; the inverse of 'reconstructValue'.
--------------------------------------------------------------------------------

-- | Shred a (stateful element / cell) type into one lane per scalar leaf,
-- following the dotted field path. Headers contribute a structural @$valid@
-- leaf plus their fields; header unions contribute their member headers; tuples
-- are indexed positionally. Mirrors 'reconstructValue'/'valueAtPath'.
lanesOfType :: ValType -> Either String [LaneSchema]
lanesOfType = go []
  where
    go path t = case t of
      TBool    -> Right [BoolLaneSchema    (lid path) (FieldPath path) Content]
      TBits w  -> Right [BitsLaneSchema    (lid path) (FieldPath path) w Content]
      TInt w   -> Right [IntLaneSchema     (lid path) (FieldPath path) w Content]
      TInteger -> Right [IntegerLaneSchema (lid path) (FieldPath path) Content]
      TStruct _ fs -> concat <$> traverse (\(fn, ft) -> go (path ++ [fn]) ft) fs
      THeader _ fs -> do
        let validPath = path ++ ["$valid"]
        fieldLanes <- concat <$> traverse (\(fn, ft) -> go (path ++ [fn]) ft) fs
        Right (BoolLaneSchema (lid validPath) (FieldPath validPath) Structural : fieldLanes)
      THeaderUnion _ members ->
        concat <$> traverse (\(mn, mt) -> go (path ++ [mn]) mt) members
      TTuple elemTypes ->
        concat <$> traverse (\(idx, et) -> go (path ++ [show idx]) et) (zip [(0 :: Int) ..] elemTypes)
      _ -> Left ("stateful element type not supported: " ++ show t)
    lid []   = LaneId "value"
    lid path = LaneId (intercalate "." path)

-- | The cell-index array key width: bits to address @size@ cells (indices
-- @0 .. size-1@), i.e. @ceil(log2 size)@, floored at 1 (the carrier requires
-- @1 <= w@). Indices past @size@ are caught by the @ssSize@ bounds check.
keyWidthForSize :: Integer -> Integer
keyWidthForSize n
  | n <= 1    = 1
  | otherwise = go 0 1
  where
    go acc k | k >= n    = acc
             | otherwise = go (acc + 1) (k * 2)
