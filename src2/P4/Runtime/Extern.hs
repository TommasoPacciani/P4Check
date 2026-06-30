{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Extern object operations for the P4 interpreter.
-- This module handles counters, meters, registers, and helper constructors for
-- instantiated extern objects.
module Runtime.Extern
  ( -- * Counter Operations
    counterCountById
  , counterAddById
  , counterIncrementById
  , directCounterCountById
    -- * Packet length / byte basis
  , packetLength
  , packetByteLength
  , applyCounterBasis
    -- * Meter Operations
  , meterExecuteById
  , meterExecuteAwareById
  , directMeterRead
    -- * Register Operations
  , registerReadById
  , registerWriteById
    -- * Value Conversion
  , vBitsToSymInteger
    -- * Default Value Creation
  , createZeroValue
  ) where

import Data.List (nub)
import Grisette hiding (mrgIf, (.==))
import Grisette.Unified
import qualified Grisette.Unified as U

import Runtime.Env
import Runtime.Monad
import Runtime.Ops
import Foundation.Type
import Runtime.Value
import Runtime.Value.Conversion
import Runtime.Stateful
import Foundation.Stateful
import Runtime.Stateful.Instance (ExternInstance(..), CellShape(..), eiStaticSize)
import Runtime.Stateful.Lane (StatefulObject(..))
import Runtime.Context (qualifySymbolName, currentStaticEnv)
import Runtime.Fresh (undefinedRead)
import Runtime.Target (UndefSite(..), CounterBasis(..), sbCounterBasis, idStateful, tmImpl)
import Runtime.Cell (cellToValue)
import Runtime.BinOp (evalBinOp)
import qualified Surface.Ast as P4

--------------------------------------------------------------------------------
-- Counter Operations
--------------------------------------------------------------------------------

-- | Increment a counter at an index (supports symbolic indices).
-- TODO(symarray): transient schema-id-keyed core shared by the AST interpreter
-- and the typed Core evaluator. When the Grisette symbolic array lands, counter
-- cells become an array store keyed by 'StatefulSchemaId' and this simplifies.
counterCountById :: forall mode. EvalConfig mode
                 => StatefulSchemaId -> Value mode -> EvalI mode ()
counterCountById schemaId idxVal = do
  ei     <- lookupStatefulSchema @mode schemaId
  repr   <- case eiShape ei of
              CounterCell _ cr -> mrgReturn cr
              _ -> interpError ("count(): not a counter instance: " ++ show schemaId
                                ++ " (kind=" ++ show (eiKind ei) ++ ")")
  idx    <- vBitsToSymInteger @mode idxVal
  pb     <- withMode @mode (packetByteLengthConcrete <$> get)
                           (packetByteLengthSymbolic <$> get)
  basis  <- sbCounterBasis . idStateful . tmImpl . scTarget <$> currentStaticEnv @mode
  bytes  <- applyCounterBasis @mode basis pb
  _      <- updateStatefulCell @mode schemaId idx (countStep @mode repr bytes)
  mrgReturn ()

-- | Tag-driven counter update (counter-model.md CM-D4): the per-leaf deltas one
-- packet observation implies, dispatched on the cell's 'CounterRepr' (NOT guessed
-- from the value shape). Packet leaves gain 1, byte leaves gain the packet's byte
-- length. The cell shape is itself derived from the same 'CounterRepr'
-- ('counterReprType'), so a mismatch is an invariant violation — fail loud.
countStep :: forall mode. (EvalConfig mode, ToSym Integer (GetInteger mode))
          => CounterRepr -> GetInteger mode -> Value mode -> EvalI mode (Value mode)
countStep repr packetBytes v = case (repr, v) of
  (Packets, VInteger d i) -> mrgReturn (VInteger d (i + toSym (1 :: Integer)))
  (Bytes,   VInteger d b) -> mrgReturn (VInteger d (b + packetBytes))
  (PacketsAndBytes, VStruct [(pn, VInteger d1 p), (bn, VInteger d2 b)]) ->
    mrgReturn (VStruct [ (pn, VInteger d1 (p + toSym (1 :: Integer)))
                       , (bn, VInteger d2 (b + packetBytes)) ])
  _ -> interpError "count(): counter cell shape does not match its CounterRepr"

-- | Adjust the raw packet byte length a byte-counting counter records, per the
-- target's 'CounterBasis': add the 4-byte Ethernet FCS when the device bills the
-- wire frame ('cbIncludesFCS'), and drop a fixed start offset ('cbStartOffset'),
-- clamped at zero (a runt shorter than the offset counts no payload). The default
-- basis @(False, 0)@ is the identity. Monadic so the zero-clamp is the one unified
-- 'U.mrgIf' branch rather than a mode-split.
applyCounterBasis :: forall mode. EvalConfig mode
                  => CounterBasis -> GetInteger mode -> EvalI mode (GetInteger mode)
applyCounterBasis (CounterBasis fcs off) pb =
  let delta = toSym (toInteger ((if fcs then 4 else 0) - off)) :: GetInteger mode
      zero  = toSym (0 :: Integer)                             :: GetInteger mode
      pb'   = pb + delta
  in U.mrgIf @mode (pb' U..>= zero) (pure pb') (pure zero)

-- | ebpf @CounterArray.add(index, value)@ (counter-model.md CM-D4): the single
-- fixed-width 'RawCount' cell gains @amount@ (a @bit<W>@ value), via the canonical
-- bitvector add 'evalBinOp'.
counterAddById :: forall mode. EvalConfig mode
               => StatefulSchemaId -> Value mode -> Value mode -> EvalI mode ()
counterAddById schemaId idxVal amount = do
  idx <- vBitsToSymInteger @mode idxVal
  _   <- updateStatefulCell @mode schemaId idx (\cell -> evalBinOp P4.Plus cell amount)
  mrgReturn ()

-- | ebpf @CounterArray.increment(index)@ (CM-D4): add 1, sized to the cell so the
-- bitvector add is width-clean for any 'RawCount' width.
counterIncrementById :: forall mode. EvalConfig mode
                     => StatefulSchemaId -> Value mode -> EvalI mode ()
counterIncrementById schemaId idxVal = do
  idx <- vBitsToSymInteger @mode idxVal
  _   <- updateStatefulCell @mode schemaId idx $ \cell -> case cell of
           VBits _ w -> evalBinOp P4.Plus cell
                          (VBits (toSym True)
                                 (intToSomeBV @mode (toInteger (someBVWidth w)) (toSym (1 :: Integer))))
           _ -> interpError "CounterArray.increment: cell is not a fixed-width value"
  mrgReturn ()

-- TODO(symarray): the 'String' seed is threaded only for the diagnostic name;
-- it disappears with the symbolic-array register model. The update is keyed by
-- the resolved 'StatefulSchemaId' directly (no value-encoded object decode).
directCounterCountById :: forall mode. EvalConfig mode
                       => String -> StatefulSchemaId -> EvalI mode ()
directCounterCountById seedName schemaId =
  withMode @mode
    (directCounterCountConcrete schemaId)
    (directCounterCountSymbolic seedName)
  where
    directCounterCountConcrete :: StatefulSchemaId -> EvalI 'C ()
    directCounterCountConcrete schemaId' = do
      cfg <- get
      basis <- sbCounterBasis . idStateful . tmImpl . scTarget <$> currentStaticEnv @'C
      packetBytes <- applyCounterBasis @'C basis (packetByteLengthConcrete cfg)
      -- 'updateStatefulCell' fails loud if the counter's persistent cell is
      -- absent, so existence no longer needs a value-encoded guard.
      _ <- updateStatefulCell @'C schemaId' 0 (incrementValueConcrete packetBytes)
      mrgReturn ()

    directCounterCountSymbolic :: String -> EvalI 'S ()
    directCounterCountSymbolic seedName' =
      interpError $ "directCounterCount: direct counters are not modeled in symbolic mode: " ++ seedName'

incrementValueConcrete :: Integer -> Value 'C -> EvalI 'C (Value 'C)
incrementValueConcrete packetBytes = \case
  VInteger d i -> mrgReturn $ VInteger d (i + 1)
  VTuple [VInteger d bytes] -> mrgReturn $ VTuple [VInteger d (bytes + packetBytes)]
  VTuple [VInteger d1 packets, VInteger d2 bytes] ->
    mrgReturn $ VTuple [VInteger d1 (packets + 1), VInteger d2 (bytes + packetBytes)]
  _ -> interpError "incrementValueConcrete: malformed direct-counter cell (expected packets / bytes / packets-and-bytes)"

--------------------------------------------------------------------------------
-- Meter Operations
--------------------------------------------------------------------------------

-- Meters are not yet modeled: P4Check models neither rate nor time, so a
-- meter's color and bucket state cannot be produced faithfully. Rather than
-- fabricate an arbitrary color (an unsound silent over-approximation that also
-- left 'execute' and 'direct_meter.read' returning independent colors), the
-- | Colour-blind indexed @meter.execute@: classify this packet against the
-- meter's configured rates, update the cell, and return the result colour as a
-- 'MeterColor' ordinal (0 = Green, 1 = Yellow, 2 = Red). The on-the-wire code is
-- resolved from the ordinal at the call site, which holds the result type.
meterExecuteById :: forall mode. EvalConfig mode
                 => StatefulSchemaId -> Value mode -> EvalI mode (GetInteger mode)
meterExecuteById sid idxVal = meterIndexed @mode sid idxVal (toSym (toInteger (fromEnum Green)))

-- | Colour-aware indexed @meter.execute(index, pre-colour)@: as 'meterExecuteById'
-- but the incoming colour ordinal clamps the result downward (a packet entering
-- Yellow can never leave Green; entering Red stays Red).
meterExecuteAwareById :: forall mode. EvalConfig mode
                      => StatefulSchemaId -> Value mode -> GetInteger mode -> EvalI mode (GetInteger mode)
meterExecuteAwareById sid idxVal preColor = meterIndexed @mode sid idxVal preColor

-- | The shared indexed-meter step. An unconfigured meter returns Green and
-- leaves the cell untouched (the controller has installed no rates); a
-- configured meter reads its bucket cell, refills against elapsed time, marks
-- the packet, and writes the updated buckets and colour back.
meterIndexed :: forall mode. EvalConfig mode
             => StatefulSchemaId -> Value mode -> GetInteger mode -> EvalI mode (GetInteger mode)
meterIndexed sid idxVal preColor = do
  ei    <- lookupStatefulSchema @mode sid
  mmode <- case eiShape ei of
             MeterCell _ m -> mrgReturn m
             other         -> interpError ("meter execute: not a meter instance: " ++ show sid
                                           ++ " (shape=" ++ show other ++ ")")
  mconf <- lookupMeterConfig sid
  case mconf of
    Nothing                   -> mrgReturn (toSym (toInteger (fromEnum Green)))
    Just (MeterConfig params) -> do
      let seed = eiName ei
      now    <- ecTime <$> askEvalContext @mode
      demand <- meterDemand @mode mmode
      cell   <- registerReadById @mode Nothing seed sid idxVal
      (tc, tx, lastT, _col) <- meterCellFields @mode cell
      let (ord, tc', tx', last') = meterStepCell @mode params preColor now demand (tc, tx, lastT)
          cell' = VStruct [ ("tc",    VInteger (toSym True) tc')
                          , ("tp",    VInteger (toSym True) tx')
                          , ("last",  VInteger (toSym True) last')
                          , ("color", VInteger (toSym True) ord) ]
      registerWriteById @mode Nothing seed sid idxVal cell'
      mrgReturn ord

-- | The per-packet demand a meter charges: one unit per packet, or the packet's
-- byte length (adjusted by the target's 'CounterBasis', as for byte counters)
-- when the meter measures bytes.
meterDemand :: forall mode. EvalConfig mode => MeterMode -> EvalI mode (GetInteger mode)
meterDemand = \case
  MeterPackets -> mrgReturn (toSym (1 :: Integer))
  MeterBytes   -> do
    pb    <- withMode @mode (packetByteLengthConcrete <$> get) (packetByteLengthSymbolic <$> get)
    basis <- sbCounterBasis . idStateful . tmImpl . scTarget <$> currentStaticEnv @mode
    applyCounterBasis @mode basis pb

-- | Shred a meter bucket cell into its (committed tokens, second-bucket tokens,
-- last-refill instant) fields. A shape mismatch is an invariant violation
-- ('meterCellType' built the cell), so fail loud.
meterCellFields :: forall mode. EvalConfig mode
                => Value mode -> EvalI mode (GetInteger mode, GetInteger mode, GetInteger mode, GetInteger mode)
meterCellFields = \case
  VStruct [ ("tc", VInteger _ tc), ("tp", VInteger _ tp)
          , ("last", VInteger _ l), ("color", VInteger _ c) ] -> mrgReturn (tc, tp, l, c)
  _ -> interpError "meter execute: meter cell shape does not match $meter_bucket"

-- | One marker step over the bucket integers, dispatched on the configured
-- algorithm. @last = 0@ is the never-refilled sentinel: the first configured
-- execute sees full buckets. Returns @(colour ordinal, tc', second', now)@.
meterStepCell :: forall mode. EvalConfig mode
              => MeterParams mode -> GetInteger mode -> GetInteger mode -> GetInteger mode
              -> (GetInteger mode, GetInteger mode, GetInteger mode)
              -> (GetInteger mode, GetInteger mode, GetInteger mode, GetInteger mode)
meterStepCell params preColor now demand (tc, tx, lastT) =
  let i n            = toSym (n :: Integer) :: GetInteger mode
      firstTime      = lastT .== i 0
      elapsed        = now - lastT
      -- A bucket refills at its rate up to its cap; an unrefilled meter starts full.
      refill cap rate cur =
        U.symIte @mode firstTime cap
          (let x = cur + rate * elapsed in U.symIte @mode (x U..>= cap) cap x)
  in case params of
       TrTCMParams cir cbs pir pbs ->                          -- RFC 2698
         let tc' = refill cbs cir tc
             tp' = refill pbs pir tx
             (ord, tcF, tpF) = classifyTrTCM @mode preColor demand (tc', tp')
         in (ord, tcF, tpF, now)
       SrTCMParams cir cbs ebs ->                              -- RFC 2697
         let add      = cir * elapsed
             filled   = tc + add
             overflow = U.symIte @mode (filled U..>= cbs) (filled - cbs) (i 0)
             tc'      = U.symIte @mode firstTime cbs (U.symIte @mode (filled U..>= cbs) cbs filled)
             teFilled = tx + overflow
             te'      = U.symIte @mode firstTime ebs (U.symIte @mode (teFilled U..>= ebs) ebs teFilled)
             (ord, tcF, teF) = classifySrTCM @mode preColor demand (tc', te')
         in (ord, tcF, teF, now)

-- | RFC 2698 two-rate marker. The peak bucket gates Red; the committed bucket
-- gates Green; a packet that already entered as Yellow cannot become Green, and
-- one that entered Red stays Red. Returns @(ordinal, tc'', tp'')@.
classifyTrTCM :: forall mode. EvalConfig mode
              => GetInteger mode -> GetInteger mode -> (GetInteger mode, GetInteger mode)
              -> (GetInteger mode, GetInteger mode, GetInteger mode)
classifyTrTCM preColor b (tc, tp) =
  let i n      = toSym (n :: Integer) :: GetInteger mode
      isRed    = (preColor U..== i 2) .|| (tp U..< b)
      isYellow = symNot isRed .&& ((preColor U..>= i 1) .|| (tc U..< b))
      tpF      = U.symIte @mode isRed tp (tp - b)
      tcF      = U.symIte @mode (isRed .|| isYellow) tc (tc - b)
      ord      = U.symIte @mode isRed (i 2) (U.symIte @mode isYellow (i 1) (i 0))
  in (ord, tcF, tpF)

-- | RFC 2697 single-rate marker. Green needs the committed bucket; Yellow needs
-- the excess bucket; colour-aware downgrades only (a Red-marked packet cannot
-- regain colour). Returns @(ordinal, tc'', te'')@.
classifySrTCM :: forall mode. EvalConfig mode
              => GetInteger mode -> GetInteger mode -> (GetInteger mode, GetInteger mode)
              -> (GetInteger mode, GetInteger mode, GetInteger mode)
classifySrTCM preColor b (tc, te) =
  let i n       = toSym (n :: Integer) :: GetInteger mode
      canGreen  = (preColor U..== i 0) .&& (tc U..>= b)
      canYellow = symNot canGreen .&& (preColor U..<= i 1) .&& (te U..>= b)
      tcF       = U.symIte @mode canGreen  (tc - b) tc
      teF       = U.symIte @mode canYellow (te - b) te
      ord       = U.symIte @mode canGreen (i 0) (U.symIte @mode canYellow (i 1) (i 2))
  in (ord, tcF, teF)

directMeterRead :: forall mode. EvalConfig mode
                => String -> Int -> EvalI mode (Value mode)
directMeterRead meterName _colorWidth =
  interpError $ "directMeterRead: meters are not yet modeled: " ++ meterName

--------------------------------------------------------------------------------
-- Register Operations (Sparse with Symbolic Index Support)
--------------------------------------------------------------------------------

-- | Schema-id-keyed core of 'resolveStatefulObject': fetch the schema and its
-- current persistent object. The internal error path names the schema by its id
-- string (it fires only when persistent state is absent — an invariant break).
resolveStatefulObjectById :: forall mode. EvalConfig mode
                          => StatefulSchemaId
                          -> EvalI mode (ExternInstance, StatefulObject mode)
resolveStatefulObjectById schemaId = do
  ei <- lookupStatefulSchema @mode schemaId
  cfg <- get
  ps <- maybe (interpError $ "resolveStatefulObjectById: no persistent state for " ++ unStatefulSchemaId schemaId) pure (rtPersistentState cfg)
  object <- either interpError pure (lookupPersistentStatefulObject schemaId ps)
  pure (ei, object)

-- TODO(symarray): 'seedName' is threaded only to preserve the AST path's OOB
-- warning key and fresh-undefined symbol name; it goes away when registers
-- become a symbolic array (read collapses to array select).
registerReadById :: forall mode. EvalConfig mode
                 => Maybe P4.Location -> String -> StatefulSchemaId -> Value mode
                 -> EvalI mode (Value mode)
registerReadById loc seedName schemaId idxVal = do
  (ei, object) <- resolveStatefulObjectById @mode schemaId
  let carrier = eiCarrier ei
  symIdx <- vBitsToSymInteger @mode idxVal
  let inBounds = statefulIndexInBounds @mode (eiStaticSize ei) symIdx
  U.mrgIf @mode
    inBounds
    -- A read is pure (see readStatefulObject): no persistent-state write-back.
    (readStatefulObject @mode carrier object symIdx)
    -- P4/PSA spec: an out-of-bounds read is not a fatal error; it yields an
    -- undefined value. We warn and return a fresh undefined value of the
    -- register's element type.
    (do
        emitArrayOOB @mode @(EvalContext mode) @(RuntimeState mode) seedName loc (symNot inBounds)
        et <- maybe (interpError "registerRead: register carrier has no element type")
                    pure (cElemType carrier)
        undefinedRead @mode OOBStackRead seedName et Nothing)

-- TODO(symarray): 'seedName' is threaded only to preserve the AST path's OOB
-- warning key and the update-failure message; it goes away when registers
-- become a symbolic array (write collapses to array store).
registerWriteById :: forall mode. EvalConfig mode
                  => Maybe P4.Location -> String -> StatefulSchemaId -> Value mode -> Value mode
                  -> EvalI mode ()
registerWriteById loc seedName schemaId idxVal newVal = do
  (ei, object) <- resolveStatefulObjectById @mode schemaId
  let carrier = eiCarrier ei
  symIdx <- vBitsToSymInteger @mode idxVal
  let inBounds = statefulIndexInBounds @mode (eiStaticSize ei) symIdx
  U.mrgIf @mode
    inBounds
    (do
        updatedObject <- appendStatefulWrite @mode carrier object symIdx newVal
        cfg' <- get
        case rtPersistentState cfg' >>= either (const Nothing) Just . updatePersistentStatefulObject schemaId updatedObject of
          Just ps' -> put cfg' { rtPersistentState = Just ps' } >> mrgReturn ()
          Nothing -> interpError $ "registerWrite: failed to update register: " ++ seedName)
    -- P4/PSA spec: an out-of-bounds write has no effect on state (no fatal
    -- error). We warn and leave the register unchanged.
    (do
        emitArrayOOB @mode @(EvalContext mode) @(RuntimeState mode) seedName loc (symNot inBounds)
        mrgReturn ())

--------------------------------------------------------------------------------
-- Shared Helpers
--------------------------------------------------------------------------------

packetByteLengthConcrete :: Config 'C -> Integer
packetByteLengthConcrete = packetByteLength . rtPacket

packetByteLengthSymbolic :: Config 'S -> SymInteger
packetByteLengthSymbolic = packetByteLength . rtPacket

-- | The packet's length in bytes: the ceiling of its bit length ('wireLen'). The
-- single bits-to-bytes core shared by counter byte-billing and the
-- @packet_length@ metadata; the per-mode 'packetByteLengthConcrete'/'Symbolic'
-- are thin wrappers reading 'rtPacket'.
packetByteLength :: forall mode. EvalConfig mode => Packet mode -> GetInteger mode
packetByteLength pkt = U.withMode @mode
  (let (q, r) = toInteger (wireLen pkt) `divMod` 8 in q + if r == 0 then 0 else 1)
  ((Grisette.symFromIntegral (wireLen pkt) + 7) `div` 8)

-- | The input packet's @packet_length@ as a defined @bit<32>@ value, per the
-- target's byte basis: the ceiling byte length ('packetByteLength') adjusted by
-- 'applyCounterBasis' (FCS inclusion + start offset). The shared kernel an arch
-- seeds its @packet_length@ metadata from (Phase B).
packetLength :: forall mode. EvalConfig mode
             => CounterBasis -> Packet mode -> EvalI mode (Value mode)
packetLength basis pkt = do
  bytes <- applyCounterBasis @mode basis (packetByteLength @mode pkt)
  mrgReturn (VBits (toSym True) (intToSomeBV @mode 32 bytes))
