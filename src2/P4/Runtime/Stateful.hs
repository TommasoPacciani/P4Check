{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TupleSections #-}

-- | Carrier operations for the unified-array register/counter/meter store: how
-- a 'Runtime.Stateful.Lane.StatefulObject' is built from a
-- 'Runtime.Stateful.Types.StatefulSchema' and how a single cell is read and
-- written via the unified array @selectArray@/@storeArray@ primitives.
--
-- This is the pure carrier layer (no 'Runtime.Monad.EvalI'): the @EvalI@-wrapped
-- @readStatefulObject@/@appendStatefulWrite@/@updateStatefulCell@ that thread the
-- persistent state live above this, in the Env-dependent port, and call into the
-- operations defined here.
--
-- The carrier owns /mechanisms/, not /policy/: it does not decide /which/
-- initial-value policy applies (that is the arch's 'RegisterInitPolicy'). A
-- register's initial contents (value and definedness) are realised here from an
-- architecture-defined choice: a seed 'Runtime.Value.Value'
-- ('constantStatefulObject'), a fully-symbolic object ('freshStatefulObject'),
-- or the arch undefined-init seed ('undefinedStatefulObject' — fresh symbolic
-- value + 'constArray False' definedness, §3.5).
module Runtime.Stateful
  ( indexWidthForSize
  , bitsToHold
  , withLaneWidth
  , withLaneWidthUnsafe
  , LaneValue(..)
  , encodeLaneValue
  , decodeLaneValue
  , reconstructValue
  , valueAtPath
  , selectLaneValue
  , storeLaneValue
  , laneIdOf
  , statefulLaneId
  , laneFieldPath
  , constantStatefulObject
  , freshStatefulObject
  , undefinedStatefulObject
  , RegisterInitPolicy(..)
  , lookupStatefulSchema
  , statefulIndexInBounds
  , readStatefulObject
  , appendStatefulWrite
  , updateStatefulCell
  , integerToWord
  ) where

import Control.Monad (foldM, zipWithM)
import Data.List (intercalate)
import Data.Proxy (Proxy(..))
import Data.Type.Equality ((:~:)(..))
import GHC.TypeNats (KnownNat, SomeNat(..), natVal, sameNat, someNatVal, type (<=), type (<=?))
import Unsafe.Coerce (unsafeCoerce)
import qualified Data.Text as T

import Grisette (Identifier, SExpr(Atom, List), SomeBV(..), SymIntN, SymInteger, SymWordN, WordN, con, mrgReturn, ssym, withMetadata, (.&&))
import qualified Grisette.Internal.Core.Data.Class.SymFromIntegral as SFI
import Grisette.Unified (EvalModeTag(..))
import qualified Grisette.Unified as U

import Runtime.Env
  ( EvalConfig
  , EvalI
  , ecStatic
  , interpError
  , lookupPersistentStatefulObject
  , lookupStatefulSchemaStatic
  , rtPersistentState
  , undefinedBehavior
  , updatePersistentStatefulObject
  )
import Runtime.Monad (EvalModeStateful, askEvalContext, get, put)
import Runtime.Type (VType(..), ValType)
import Runtime.Target (RegisterInitPolicy(..))
import Runtime.Stateful.Lane
  ( LaneArray
  , StatefulLane(..)
  , StatefulObject(..)
  )
import Runtime.Stateful.Types
import Runtime.Stateful.Instance (ExternInstance(..), eiStaticSize)
import Runtime.Value (Value(..), Header(..), hdrFields, hdrValid)

-- | The cell-index domain is @bit<W>@ with @W@ just wide enough to address every
-- cell (indices @0 .. size-1@), and at least one bit so the lane domain is a
-- valid non-empty bitvector type.
indexWidthForSize :: Integer -> Integer
indexWidthForSize n = max 1 (bitsToHold (n - 1))

bitsToHold :: Integer -> Integer
bitsToHold k
  | k <= 0 = 0
  | otherwise = 1 + bitsToHold (k `div` 2)

-- | The value of a single cell of a single lane: an optional definedness bit
-- ('Nothing' for structural leaves) and the scalar payload. This is the
-- transient intermediate between a 'Runtime.Value.Value' element and the lane
-- arrays — produced by the encode path before a write and reassembled into a
-- 'Runtime.Value.Value' on a read. It is never stored in the symbolic state, so
-- it needs no 'Mergeable'.
data LaneValue (mode :: U.EvalModeTag) where
  BoolLaneValue ::
    Maybe (U.GetBool mode) ->
    U.GetBool mode ->
    LaneValue mode
  IntegerLaneValue ::
    Maybe (U.GetBool mode) ->
    U.GetInteger mode ->
    LaneValue mode
  BitsLaneValue ::
    (KnownNat n, 1 <= n) =>
    Maybe (U.GetBool mode) ->
    U.GetWordN mode n ->
    LaneValue mode
  IntLaneValue ::
    (KnownNat n, 1 <= n) =>
    Maybe (U.GetBool mode) ->
    U.GetIntN mode n ->
    LaneValue mode

-- | Reflect a runtime lane/key width into a type-level 'KnownNat' with the
-- @1 <= n@ evidence the array key/value types require. The @1 <= n@ proof is
-- materialized by 'unsafeCoerce' on a 'Refl' witness, sound because the width is
-- checked to be at least one first.
withLaneWidth
  :: String
  -> Integer
  -> (forall n. (KnownNat n, 1 <= n) => Proxy n -> Either String a)
  -> Either String a
withLaneWidth context width body
  | width < 1 =
      Left $ context ++ ": width must be at least 1, got " ++ show width
  | otherwise =
      case someNatVal (fromInteger width) of
        SomeNat (proxy :: Proxy n) ->
          case unsafeCoerce (Refl :: 1 :~: 1) :: (1 <=? n) :~: 'True of
            Refl -> body proxy

withLaneWidthUnsafe
  :: String
  -> Integer
  -> (forall n. (KnownNat n, 1 <= n) => Proxy n -> a)
  -> a
withLaneWidthUnsafe context width body =
  case withLaneWidth context width (Right . body) of
    Right value -> value
    Left err -> error err

-- | Build a constant object: every cell of every lane holds the same value,
-- taken from the supplied seed @Value@ (the architecture-defined initial
-- contents for a register, or the spec zero for a counter/meter). Definedness
-- rides inside the seed @Value@ and is never invented here.
constantStatefulObject
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> Value mode -> Either String (StatefulObject mode)
constantStatefulObject carrier value =
  withLaneWidthUnsafe "constantStatefulObject" (cKeyWidth carrier) $ \(_ :: Proxy w) ->
    let mkArr :: forall v. U.UnifiedArray mode (U.GetWordN mode w) v => v -> LaneArray mode w v
        mkArr = U.constArray
        broadcast :: LaneId -> LaneValue mode -> StatefulLane mode
        broadcast laneId = \case
          BoolLaneValue d v    -> BoolLane    laneId (mkArr <$> d) (mkArr v)
          IntegerLaneValue d v -> IntegerLane laneId (mkArr <$> d) (mkArr v)
          BitsLaneValue d v    -> BitsLane    laneId (mkArr <$> d) (mkArr v)
          IntLaneValue d v     -> IntLane     laneId (mkArr <$> d) (mkArr v)
    in StatefulObject
         <$> traverse
               (\lane -> broadcast (laneIdOf lane) <$> encodeLaneValue @mode lane value)
               (cLanes carrier)

-- | Project the scalar leaf for one lane out of an element @Value@: follow the
-- lane's field path and match its kind. Definedness comes from the projected
-- value (content leaves) or is dropped ('Nothing') for structural leaves.
encodeLaneValue
  :: forall mode. EvalModeStateful mode
  => LaneSchema -> Value mode -> Either String (LaneValue mode)
encodeLaneValue lane value =
  let taint Structural _ = Nothing
      taint Content    d = Just d
  in case lane of
    BoolLaneSchema _ (FieldPath path) role -> do
      field <- valueAtPath @mode path value
      case field of
        VBool defined b -> Right (BoolLaneValue (taint role defined) b)
        _ -> Left $ "encodeLaneValue: expected bool at " ++ show path
    IntegerLaneSchema _ (FieldPath path) role -> do
      field <- valueAtPath @mode path value
      case field of
        VInteger defined i -> Right (IntegerLaneValue (taint role defined) i)
        _ -> Left $ "encodeLaneValue: expected integer at " ++ show path
    BitsLaneSchema _ (FieldPath path) width role -> do
      field <- valueAtPath @mode path value
      case field of
        VBits defined bits -> encodeBits @mode (taint role defined) width bits
        -- Header-stack @$nextIndex@ arrives as an integer in the @Value@ but is
        -- stored as @bit<width>@; it is structural, so 'taint' drops its bit. A
        -- content bit-lane should only ever see a 'VBits' (operands are coerced
        -- to the lane type at the write boundary); if an integer does reach a
        -- content lane, 'taint' still carries its definedness rather than losing it.
        VInteger defined i ->
          withLaneWidth "encodeLaneValue" width $ \(_ :: Proxy n) ->
            Right (BitsLaneValue (taint role defined) (integerToWord @mode @n i))
        _ -> Left $ "encodeLaneValue: expected bit<" ++ show width ++ "> at " ++ show path
    IntLaneSchema _ (FieldPath path) width role -> do
      field <- valueAtPath @mode path value
      case field of
        VInt defined valueWidth i
          | valueWidth == width ->
              withLaneWidth "encodeLaneValue" width $ \(_ :: Proxy n) ->
                Right (IntLaneValue (taint role defined) (integerToInt @mode @n i))
          | otherwise ->
              Left $ "encodeLaneValue: int width mismatch at " ++ show path
                       ++ ": expected " ++ show width ++ ", got " ++ show valueWidth
        _ -> Left $ "encodeLaneValue: expected int<" ++ show width ++ "> at " ++ show path

-- | Extract a fixed-width @bit<width>@ leaf from the some-width bitvector a
-- 'VBits' carries. The 'U.withMode' split is required to reduce
-- @GetSomeWordN mode@ to a concrete 'SomeBV' so its constructors can be matched.
encodeBits
  :: forall mode. EvalModeStateful mode
  => Maybe (U.GetBool mode) -> Integer -> U.GetSomeWordN mode -> Either String (LaneValue mode)
encodeBits defined width bits =
  U.withMode @mode
    (case bits of
      SomeBV (v :: WordN n)
        | toInteger (natVal (Proxy @n)) == width -> Right (BitsLaneValue defined v)
        | otherwise -> Left (bitsWidthMismatch width (natVal (Proxy @n)))
      SomeBVLit _ -> Left "encodeBits: bitvector seed has unresolved width")
    (case bits of
      SomeBV (v :: SymWordN n)
        | toInteger (natVal (Proxy @n)) == width -> Right (BitsLaneValue defined v)
        | otherwise -> Left (bitsWidthMismatch width (natVal (Proxy @n)))
      SomeBVLit _ -> Left "encodeBits: bitvector seed has unresolved width")
  where
    bitsWidthMismatch expected actual =
      "encodeBits: width mismatch: expected " ++ show expected ++ ", got " ++ show actual

-- | Integer to a stored @bit<n>@ value (the structural header-stack @$nextIndex@
-- lane, whose @Value@ representation is an integer).
integerToWord
  :: forall mode n. (EvalModeStateful mode, KnownNat n, 1 <= n)
  => U.GetInteger mode -> U.GetWordN mode n
integerToWord i =
  U.withMode @mode (fromInteger i) (SFI.symFromIntegral i :: SymWordN n)

integerToInt
  :: forall mode n. (EvalModeStateful mode, KnownNat n, 1 <= n)
  => U.GetInteger mode -> U.GetIntN mode n
integerToInt i =
  U.withMode @mode (fromInteger i) (SFI.symFromIntegral i :: SymIntN n)

-- | Follow a dotted field path into an element @Value@ to the leaf sub-value.
valueAtPath
  :: forall mode. EvalModeStateful mode
  => [String] -> Value mode -> Either String (Value mode)
valueAtPath [] value = Right value
valueAtPath ["$valid"] (VHeader header) =
  Right (VBool (hdrValid header) (hdrValid header))
valueAtPath (fieldName:path) (VStruct fields) =
  maybe (Left $ "valueAtPath: missing struct field " ++ fieldName)
        (valueAtPath @mode path) (lookup fieldName fields)
valueAtPath (fieldName:path) (VHeader header)
  | fieldName == "$valid" && null path = Right (VBool (hdrValid header) (hdrValid header))
  | otherwise =
      maybe (Left $ "valueAtPath: missing header field " ++ fieldName)
            (valueAtPath @mode path) (lookup fieldName (hdrFields header))
valueAtPath (memberName:path) (VHeaderUnion _ members) =
  maybe (Left $ "valueAtPath: missing union member " ++ memberName)
        (valueAtPath @mode path . VHeader) (lookup memberName members)
valueAtPath ["$nextIndex"] (VHeaderStack _ next _ _) =
  -- the wrapper definedness bit is ignored downstream ($nextIndex is structural).
  Right (VInteger (U.withMode @mode True (con True)) next)
valueAtPath (indexText:path) (VHeaderStack _ _ _ elems) =
  case reads indexText of
    [(index, "")] | index >= 0 && index < length elems ->
      valueAtPath @mode path (elems !! index)
    _ -> Left $ "valueAtPath: invalid stack index " ++ indexText
valueAtPath (indexText:path) (VTuple values) =
  case reads indexText of
    [(index, "")] | index >= 0 && index < length values ->
      valueAtPath @mode path (values !! index)
    _ -> Left $ "valueAtPath: invalid tuple index " ++ indexText
valueAtPath path _ =
  Left $ "valueAtPath: cannot project " ++ show path

laneIdOf :: LaneSchema -> LaneId
laneIdOf (BoolLaneSchema laneId _ _)    = laneId
laneIdOf (IntegerLaneSchema laneId _ _) = laneId
laneIdOf (BitsLaneSchema laneId _ _ _)  = laneId
laneIdOf (IntLaneSchema laneId _ _ _)   = laneId

-- | The stable structured identifier for a stateful lane's symbolic array (D5):
-- base = the schema id, metadata = @(lane <laneId> <tag...>)@. Deterministic and
-- index-free, so the register denotes the same SMT variable across reads and
-- steps; the content-definedness sibling adds a trailing @defined@ atom.
statefulLaneIdent :: Carrier -> LaneId -> [SExpr] -> Identifier
statefulLaneIdent carrier laneId tag =
  withMetadata (T.pack (unStatefulSchemaId (cId carrier)))
               (List (Atom (T.pack "lane") : Atom (T.pack (unLaneId laneId)) : tag))

-- | A fresh fully-symbolic object: every lane's value array (and, for content
-- leaves, its definedness sibling) is an uninterpreted symbolic array seeded
-- from a stable structured per-lane identifier ('statefulLaneIdent') — the array
-- analogue of the old per-lane uninterpreted-function seeding.
freshStatefulObject :: Carrier -> StatefulObject 'S
freshStatefulObject carrier =
  withLaneWidthUnsafe "freshStatefulObject" (cKeyWidth carrier) $ \(_ :: Proxy w) ->
    StatefulObject (map (freshLane @w) (cLanes carrier))
  where
    freshLane :: forall w. (KnownNat w, 1 <= w) => LaneSchema -> StatefulLane 'S
    freshLane lane =
      let definedFor :: LaneRole -> LaneId -> Maybe (LaneArray 'S w (U.GetBool 'S))
          definedFor Structural _      = Nothing
          definedFor Content    laneId = Just (ssym (statefulLaneIdent carrier laneId [Atom (T.pack "defined")]))
      in case lane of
        BoolLaneSchema laneId _ role ->
          BoolLane laneId (definedFor role laneId)
            (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetBool 'S))
        IntegerLaneSchema laneId _ role ->
          IntegerLane laneId (definedFor role laneId)
            (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetInteger 'S))
        BitsLaneSchema laneId _ width role ->
          withLaneWidthUnsafe "freshStatefulObject" width $ \(_ :: Proxy n) ->
            BitsLane laneId (definedFor role laneId)
              (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetWordN 'S n))
        IntLaneSchema laneId _ width role ->
          withLaneWidthUnsafe "freshStatefulObject" width $ \(_ :: Proxy n) ->
            IntLane laneId (definedFor role laneId)
              (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetIntN 'S n))

-- | An undefined object: every cell holds an undefined value. In symbolic mode
-- the value array is a fresh uninterpreted array (the verifier must consider any
-- contents) and the content-leaf definedness is a constant-false array (the cell
-- is flagged undefined); in concrete mode the value is the spec zero with a
-- constant-false definedness. Contents are stable per cell across reads until
-- written — the correct register semantics, and deliberately /not/ the language
-- spec's per-read-nondeterministic uninitialized header/variable reads. This is
-- the 'UndefinedInit' counterpart to the zero seed of 'constantStatefulObject'.
undefinedStatefulObject
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode
undefinedStatefulObject carrier =
  withLaneWidthUnsafe "undefinedStatefulObject" (cKeyWidth carrier) $ \(_ :: Proxy w) ->
    StatefulObject (map (undefLane @w) (cLanes carrier))
  where
    falseB :: U.GetBool mode
    falseB = U.withMode @mode False (con False)

    undefLane :: forall w. (KnownNat w, 1 <= w) => LaneSchema -> StatefulLane mode
    undefLane lane =
      let undefinedFor :: LaneRole -> Maybe (LaneArray mode w (U.GetBool mode))
          undefinedFor Structural = Nothing
          undefinedFor Content    = Just (U.constArray falseB)
      in case lane of
        BoolLaneSchema laneId _ role ->
          BoolLane laneId (undefinedFor role)
            (U.withMode @mode (U.constArray False)
                              (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetBool 'S))
              :: LaneArray mode w (U.GetBool mode))
        IntegerLaneSchema laneId _ role ->
          IntegerLane laneId (undefinedFor role)
            (U.withMode @mode (U.constArray 0)
                              (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetInteger 'S))
              :: LaneArray mode w (U.GetInteger mode))
        BitsLaneSchema laneId _ width role ->
          withLaneWidthUnsafe "undefinedStatefulObject" width $ \(_ :: Proxy n) ->
            BitsLane laneId (undefinedFor role)
              (U.withMode @mode (U.constArray 0)
                                (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetWordN 'S n))
                :: LaneArray mode w (U.GetWordN mode n))
        IntLaneSchema laneId _ width role ->
          withLaneWidthUnsafe "undefinedStatefulObject" width $ \(_ :: Proxy n) ->
            IntLane laneId (undefinedFor role)
              (U.withMode @mode (U.constArray 0)
                                (ssym (statefulLaneIdent carrier laneId []) :: LaneArray 'S w (U.GetIntN 'S n))
                :: LaneArray mode w (U.GetIntN mode n))

--------------------------------------------------------------------------------
-- Per-cell read / write on the unified-array carrier
--
-- The single 'selectArray'/'storeArray' path serves both modes ('C native
-- 'Array', 'S 'SymArray'); the old concrete-vs-symbolic write split is gone
-- (register-swap-plan §5). A cell index is converted to the lane's @bit<w>@ key
-- via 'integerToWord' at the lane's existential key width. Reads are total
-- (array @select@ is defined at every key); bounds checking lives in
-- 'updateStatefulCell'.
--------------------------------------------------------------------------------

-- | The lane id carried by a materialized lane (the carrier analogue of
-- 'laneIdOf' on a 'LaneSchema').
statefulLaneId :: StatefulLane mode -> LaneId
statefulLaneId (BoolLane laneId _ _)    = laneId
statefulLaneId (IntegerLane laneId _ _) = laneId
statefulLaneId (BitsLane laneId _ _)    = laneId
statefulLaneId (IntLane laneId _ _)     = laneId

-- | Read one cell of one lane: project the scalar (and, for content leaves, the
-- definedness bit) out of the lane's arrays at the cell key.
selectLaneValue
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => U.GetInteger mode -> StatefulLane mode -> LaneValue mode
selectLaneValue index lane = case lane of
  BoolLane _ mdef (val :: LaneArray mode w (U.GetBool mode)) ->
    let key = integerToWord index :: U.GetWordN mode w
    in BoolLaneValue (readAt key <$> mdef) (U.selectArray val key)
  IntegerLane _ mdef (val :: LaneArray mode w (U.GetInteger mode)) ->
    let key = integerToWord index :: U.GetWordN mode w
    in IntegerLaneValue (readAt key <$> mdef) (U.selectArray val key)
  BitsLane _ mdef (val :: LaneArray mode w (U.GetWordN mode n)) ->
    let key = integerToWord index :: U.GetWordN mode w
    in BitsLaneValue (readAt key <$> mdef) (U.selectArray val key)
  IntLane _ mdef (val :: LaneArray mode w (U.GetIntN mode n)) ->
    let key = integerToWord index :: U.GetWordN mode w
    in IntLaneValue (readAt key <$> mdef) (U.selectArray val key)
  where
    readAt
      :: forall w v. U.UnifiedArray mode (U.GetWordN mode w) v
      => U.GetWordN mode w -> LaneArray mode w v -> v
    readAt key arr = U.selectArray arr key

-- | Write one cell of one lane: store the scalar (and, when both the lane has a
-- definedness sibling and the value carries a definedness bit, the bit) at the
-- cell key. Structural leaves ('Nothing' taint) keep their definedness; a
-- lane/value kind or width mismatch is a 'Left'.
storeLaneValue
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => U.GetInteger mode -> LaneValue mode -> StatefulLane mode -> Either String (StatefulLane mode)
storeLaneValue index laneValue lane = case (lane, laneValue) of
  (BoolLane laneId mdef (val :: LaneArray mode w (U.GetBool mode)), BoolLaneValue mdv v) ->
    let key = integerToWord index :: U.GetWordN mode w
    in Right (BoolLane laneId (storeDef key mdef mdv) (U.storeArray val key v))
  (IntegerLane laneId mdef (val :: LaneArray mode w (U.GetInteger mode)), IntegerLaneValue mdv v) ->
    let key = integerToWord index :: U.GetWordN mode w
    in Right (IntegerLane laneId (storeDef key mdef mdv) (U.storeArray val key v))
  (BitsLane laneId mdef (val :: LaneArray mode w (U.GetWordN mode n)), BitsLaneValue mdv (v :: U.GetWordN mode m)) ->
    case sameNat (Proxy @n) (Proxy @m) of
      Just Refl ->
        let key = integerToWord index :: U.GetWordN mode w
        in Right (BitsLane laneId (storeDef key mdef mdv) (U.storeArray val key v))
      Nothing -> Left $ "storeLaneValue: bit lane width mismatch for " ++ show laneId
  (IntLane laneId mdef (val :: LaneArray mode w (U.GetIntN mode n)), IntLaneValue mdv (v :: U.GetIntN mode m)) ->
    case sameNat (Proxy @n) (Proxy @m) of
      Just Refl ->
        let key = integerToWord index :: U.GetWordN mode w
        in Right (IntLane laneId (storeDef key mdef mdv) (U.storeArray val key v))
      Nothing -> Left $ "storeLaneValue: int lane width mismatch for " ++ show laneId
  _ -> Left $ "storeLaneValue: lane/value kind mismatch for " ++ show (statefulLaneId lane)
  where
    -- Store the definedness bit only when both sides are present (a structural
    -- leaf has no taint array; an encoded structural value has no bit).
    storeDef
      :: forall w. U.UnifiedArray mode (U.GetWordN mode w) (U.GetBool mode)
      => U.GetWordN mode w
      -> Maybe (LaneArray mode w (U.GetBool mode))
      -> Maybe (U.GetBool mode)
      -> Maybe (LaneArray mode w (U.GetBool mode))
    storeDef key (Just dArr) (Just dv) = Just (U.storeArray dArr key dv)
    storeDef _   mdef        _         = mdef

--------------------------------------------------------------------------------
-- Lane scalar <-> Value conversion (carrier-independent)
--------------------------------------------------------------------------------

-- | Reassemble a 'Value' element from one cell's content lanes, following the
-- element type's structure (the inverse of 'encodeLaneValue' over a whole
-- element). Structural slots ($valid, $nextIndex) are read directly here.
reconstructValue
  :: forall mode. EvalModeStateful mode
  => Carrier -> ValType -> [String] -> [(LaneSchema, LaneValue mode)] -> Either String (Value mode)
reconstructValue carrier ty path laneValues =
  case ty of
    TBool -> primitive (BoolLaneSchema (mkLaneId path) (FieldPath path) Content)
    TInteger -> primitive (IntegerLaneSchema (mkLaneId path) (FieldPath path) Content)
    TBits width -> primitive (BitsLaneSchema (mkLaneId path) (FieldPath path) width Content)
    TInt width -> primitive (IntLaneSchema (mkLaneId path) (FieldPath path) width Content)
    TTuple elemTypes ->
      VTuple <$> zipWithM (\idx elemType -> reconstructValue @mode carrier elemType (path ++ [show idx]) laneValues) [(0 :: Int)..] elemTypes
    TStruct _name fields ->
      VStruct <$> mapM (\(fieldName, fieldType) -> (fieldName,) <$> reconstructValue @mode carrier fieldType (path ++ [fieldName]) laneValues) fields
    THeader name fields -> do
      valid <- case lookupLaneValue (path ++ ["$valid"]) laneValues of
        Just (BoolLaneValue _ b) -> Right b
        _ -> Left $ "reconstructValue: missing header validity lane for " ++ name
      fieldValues <- mapM (\(fieldName, fieldType) -> (fieldName,) <$> reconstructValue @mode carrier fieldType (path ++ [fieldName]) laneValues) fields
      Right (VHeader (Header name valid fieldValues))
    THeaderUnion name members ->
      VHeaderUnion name <$> mapM
        (\(memberName, memberTy) -> do
            memberValue <- reconstructValue @mode carrier memberTy (path ++ [memberName]) laneValues
            case memberValue of
              VHeader header -> Right (memberName, header)
              _ -> Left $ "reconstructValue: header_union member is not a header in " ++ name)
        members
    THeaderStack elemType size -> do
      next <- case lookupLaneValue (path ++ ["$nextIndex"]) laneValues of
        Just (BitsLaneValue _ bits) -> Right (laneWordToInteger @mode bits)
        _ -> Left $ "reconstructValue: missing header stack nextIndex lane at " ++ show path
      elems <- mapM (\idx -> reconstructValue @mode carrier elemType (path ++ [show idx]) laneValues) [0 .. size - 1]
      Right (VHeaderStack size next elemType elems)
    other ->
      Left $ "reconstructValue: unsupported stateful element type: " ++ show other
  where
    primitive lane =
      case lookupLaneValue (laneFieldPathList lane) laneValues of
        Just laneValue -> decodeLaneValue @mode carrier lane laneValue
        Nothing -> Left $ "reconstructValue: missing lane at " ++ show path
    laneFieldPathList lane = let FieldPath p = laneFieldPath lane in p

-- | Decode a single content lane's cell value back into a 'Value'. The lane is
-- content (structural leaves are read directly in 'reconstructValue'), so the
-- definedness bit is always present.
decodeLaneValue
  :: forall mode. EvalModeStateful mode
  => Carrier -> LaneSchema -> LaneValue mode -> Either String (Value mode)
decodeLaneValue carrier lane laneValue =
  case (lane, laneValue) of
    (BoolLaneSchema {}, BoolLaneValue defined b) ->
      (`VBool` b) <$> requireDefined defined
    (IntegerLaneSchema {}, IntegerLaneValue defined i) ->
      (`VInteger` i) <$> requireDefined defined
    (BitsLaneSchema {}, BitsLaneValue defined bits) ->
      (`VBits` laneBitsToValue @mode bits) <$> requireDefined defined
    (IntLaneSchema {}, IntLaneValue defined i) ->
      (\d -> VInt d (laneIntWidth i) (laneIntToInteger @mode i)) <$> requireDefined defined
    _ ->
      Left $ "decodeLaneValue: lane/value mismatch in " ++ unStatefulSchemaId (cId carrier)
  where
    requireDefined =
      maybe (Left $ "decodeLaneValue: content lane missing definedness in " ++ unStatefulSchemaId (cId carrier)) Right

lookupLaneValue :: [String] -> [(LaneSchema, LaneValue mode)] -> Maybe (LaneValue mode)
lookupLaneValue path laneValues =
  lookup (FieldPath path) [(laneFieldPath lane, laneValue) | (lane, laneValue) <- laneValues]

mkLaneId :: [String] -> LaneId
mkLaneId [] = LaneId "value"
mkLaneId path = LaneId (intercalate "." path)

laneFieldPath :: LaneSchema -> FieldPath
laneFieldPath (BoolLaneSchema _ path _)    = path
laneFieldPath (IntegerLaneSchema _ path _) = path
laneFieldPath (BitsLaneSchema _ path _ _)  = path
laneFieldPath (IntLaneSchema _ path _ _)   = path

laneBitsToValue
  :: forall mode n. (EvalModeStateful mode, KnownNat n, 1 <= n)
  => U.GetWordN mode n -> U.GetSomeWordN mode
laneBitsToValue value =
  U.withMode @mode
    (SomeBV value)
    (SomeBV value)

laneIntWidth :: forall mode n. KnownNat n => U.GetIntN mode n -> Integer
laneIntWidth _ =
  toInteger (natVal (Proxy @n))

laneIntToInteger
  :: forall mode n. (EvalModeStateful mode, KnownNat n, 1 <= n)
  => U.GetIntN mode n -> U.GetInteger mode
laneIntToInteger value =
  U.withMode @mode
    (toInteger value)
    (SFI.symFromIntegral value :: SymInteger)

laneWordToInteger
  :: forall mode n. (EvalModeStateful mode, KnownNat n, 1 <= n)
  => U.GetWordN mode n -> U.GetInteger mode
laneWordToInteger value =
  U.withMode @mode
    (toInteger value)
    (SFI.symFromIntegral value :: SymInteger)

--------------------------------------------------------------------------------
-- EvalI wrappers (thread the persistent state via the Env)
--------------------------------------------------------------------------------

-- | Resolve a schema id to its 'ExternInstance' from the static context.
lookupStatefulSchema
  :: forall mode. EvalModeStateful mode
  => StatefulSchemaId -> EvalI mode ExternInstance
lookupStatefulSchema schemaId = do
  context <- askEvalContext @mode
  case lookupStatefulSchemaStatic schemaId (ecStatic context) of
    Right inst -> return inst
    Left err -> interpError err

-- | Whether a cell index is within @0 .. size-1@.  Takes the cell-array size
-- explicitly (carrier-independent) since the carrier itself does not record
-- size: the size lives on the owning header stack ('Stack' constructor) or
-- 'CellShape' ('RegisterCell' / @Indexed@ counter / @Indexed@ meter).
statefulIndexInBounds
  :: forall mode. EvalModeStateful mode => Integer -> U.GetInteger mode -> U.GetBool mode
statefulIndexInBounds size index =
  (index U..>= U.withMode @mode 0 (con 0))
    .&& (index U..< U.withMode @mode size (con size))

-- | Read the element at a cell index. Pure: the lane store is not mutated, so
-- no object is threaded back.
readStatefulObject
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> U.GetInteger mode -> EvalI mode (Value mode)
readStatefulObject carrier object index =
  case cElemType carrier of
    Nothing -> interpError "readStatefulObject: carrier has no element type"
    Just et -> case traverse (\lane -> (lane,) <$> laneValueAt (laneIdOf lane)) (cLanes carrier)
                      >>= reconstructValue @mode carrier et [] of
                 Right value -> return value
                 Left err    -> interpError err
  where
    laneValueAt laneId =
      case [ l | l <- soBase object, statefulLaneId l == laneId ] of
        [l] -> Right (selectLaneValue @mode index l)
        []  -> Left $ "readStatefulObject: missing lane: " ++ show laneId
        _   -> Left $ "readStatefulObject: duplicate lane: " ++ show laneId

-- | Write @value@ at a cell index: encode each lane of the element and store it
-- into the matching carrier lane. One unified-array path for both modes. No
-- upfront shape guard — a missing/kind-/width-mismatched lane surfaces as the
-- 'Left' from 'encodeLaneValue'/'storeLaneValue' (→ 'interpError').
appendStatefulWrite
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> U.GetInteger mode -> Value mode -> EvalI mode (StatefulObject mode)
appendStatefulWrite carrier object index value =
  case traverse (\lane -> (laneIdOf lane,) <$> encodeLaneValue @mode lane value) (cLanes carrier) of
    Left err -> interpError err
    Right laneValues ->
      case foldM applyOne (soBase object) laneValues of
        Right lanes -> return object { soBase = lanes }
        Left err -> interpError err
  where
    applyOne lanes (laneId, laneValue) = go lanes
      where
        go [] = Left $ "appendStatefulWrite: missing lane: " ++ show laneId
        go (l:ls)
          | statefulLaneId l == laneId = (: ls) <$> storeLaneValue @mode index laneValue l
          | otherwise = (l :) <$> go ls

-- | Read-modify-write a cell: bounds-checked, then persist the updated object.
-- Out-of-bounds is undefined behavior.
updateStatefulCell
  :: forall mode. EvalConfig mode
  => StatefulSchemaId
  -> U.GetInteger mode
  -> (Value mode -> EvalI mode (Value mode))
  -> EvalI mode (Value mode)
updateStatefulCell schemaId index updateFn = do
  ei <- lookupStatefulSchema @mode schemaId
  let carrier = eiCarrier ei
      size    = eiStaticSize ei
  cfg <- get
  ps <- case rtPersistentState cfg of
    Just ps -> return ps
    Nothing -> interpError $ "updateStatefulCell: no persistent state for " ++ show schemaId
  object <- case lookupPersistentStatefulObject schemaId ps of
    Right object -> return object
    Left err -> interpError err
  U.mrgIf @mode
    (statefulIndexInBounds @mode size index)
    (do
        oldVal <- readStatefulObject @mode carrier object index
        newVal <- updateFn oldVal
        updatedObject <- appendStatefulWrite @mode carrier object index newVal
        cfg' <- get
        case rtPersistentState cfg' >>= either (const Nothing) Just . updatePersistentStatefulObject schemaId updatedObject of
          Just ps' -> put cfg' { rtPersistentState = Just ps' } >> mrgReturn newVal
          Nothing -> interpError $ "updateStatefulCell: failed to update " ++ show schemaId)
    (undefinedBehavior $ "updateStatefulCell: index out of bounds for " ++ show schemaId)
