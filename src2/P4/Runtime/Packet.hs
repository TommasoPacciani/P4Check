{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | Packet I/O operations for the P4 interpreter.
-- This module handles packet extraction (pkt.extract) and emission (pkt.emit).
--
-- == Packet Model
--
-- The interpreter models packets differently in concrete and symbolic modes:
--
-- === Concrete Mode
-- The input packet is a single list of known values (`psInput`).
-- - Extract: remove from front of list, bind to variable
-- - If list is empty on extract → error (packet too short)
-- - Lookahead: peek without removing
-- - Advance: remove without binding
--
-- === Symbolic Mode
-- Two lists: input list (`psInput`) and construction list (`psBuilt`).
-- - `psInput` can contain: concrete values, symbolic values, or `VInf` marker
-- - Examples:
--   - @[VInf]@ = fully symbolic packet of arbitrary width
--   - @[VBits 0x0000, VBits any_32, VBits 0x0000]@ = fixed width, first/last known
--   - @[VBits 0x0000, VBits any_32, VInf]@ = partially known + infinite
-- - Final packet = construction list + remaining input list
--
-- Extract:
-- - If input empty → error
-- - If input has value → remove, bind, add to construction
-- - If input is VInf → create fresh symbolic, bind, add to construction, keep VInf
--
-- Lookahead:
-- - If input has values → peek
-- - If input is [VInf] → generate fresh, add to input list, don't bind
-- - If input is [] → error
--
-- Advance:
-- - If input has values → move to construction
-- - If input is [VInf] → generate fresh, add to construction
-- - If input is [] → error
--
module Runtime.Packet
  ( -- * Packet Constraints
    EvalPacketC
    -- * Packet Extraction
  , extractWidth_
  , readPacketValueWithVarbit_
  , validateExtractVarbitValue
  , findVarbitMaxWidth
    -- * Packet Cursor
  , canRead
  , cursorAdd
  , advanceWidth_
  , packetCursorFromValues
  , prependPacketValues
  , emittedPacketCursor
    -- * Packet Emission
  , emitValue
  , emitHeader
  , truncateEmitted
    -- * Bitvector helpers
  , shiftBitsUp
  ) where

import Data.Bits (shiftL, shiftR, (.&.), (.|.))
import GHC.TypeNats (sameNat)
import Data.Type.Equality ((:~:)(Refl))
import Data.Proxy (Proxy(..))
import Grisette
import qualified Grisette as G
import Grisette.Unified
import qualified Grisette.Unified as U
import Unsafe.Coerce ()

import Foundation.Type
import Runtime.Value
import Runtime.Value.Conversion (intToSomeBV, boolToSomeBV)
import Runtime.Monad
import Runtime.Env
import Runtime.Ops

type EvalPacketC mode =
  EvalConfig mode

canRead :: forall mode. EvalMode mode
        => U.GetInteger mode -> EvalI mode (U.GetBool mode)
canRead n = do
  cfg <- get
  let pkt = rtPacket cfg
      need :: U.GetWordN mode 32
      need = U.withMode @mode (fromIntegral (cursor pkt + n)) (G.symFromIntegral (cursor pkt + n))
      bufBits :: U.GetWordN mode 32
      bufBits = fromIntegral (someBVWidth (bits pkt))
  -- Readable iff the end position cursor+n is within the true wire length (spec
  -- ParserModel lengthInBits ⇒ PacketTooShort past it) AND within the parse-reach
  -- buffer (so readPacketBits' bvSelect stays in range).
  pure $ (need U..<= wireLen pkt) .&& (need U..<= bufBits)

extractWidth_ :: Num (U.GetInteger mode)
              => Maybe (U.GetInteger mode) -> Value mode -> U.GetInteger mode
extractWidth_ mVarbitSize = go
  where
    go (VStruct fields) = sum (map (go . snd) fields)
    go (VHeader hdr) = sum (map (go . snd) (hdrFields hdr))
    go varbit@(VVarbit _ _ _ _) =
      maybe (serializedWidth varbit) id mVarbitSize
    go val = serializedWidth val

validateExtractVarbitValue :: Value mode -> Integer -> Maybe P4Error
validateExtractVarbitValue val size
  | size < 0 || size `mod` 8 /= 0 =
      Just (NamedP4Error (P4ErrorName "ParserInvalidArgument"))
  | otherwise =
      case findVarbitMaxWidth val of
        Just maxW | size > maxW ->
          Just (NamedP4Error (P4ErrorName "HeaderTooShort"))
        _ -> Nothing

-- | The declared maximum width @W@ of the (first) @varbit<W>@ reached inside a
-- value, or 'Nothing' if it has no varbit field. Used both by the concrete
-- 'validateExtractVarbitValue' and by the Core evaluator's symbolic
-- @HeaderTooShort@ bound check on a dynamic extract length.
findVarbitMaxWidth :: Value mode -> Maybe Integer
findVarbitMaxWidth (VVarbit _ maxW _ _) = Just maxW
findVarbitMaxWidth (VStruct fields) = findVarbitMaxWidthInFields fields
findVarbitMaxWidth (VHeader hdr) = findVarbitMaxWidthInFields (hdrFields hdr)
findVarbitMaxWidth _ = Nothing

findVarbitMaxWidthInFields :: [(String, Value mode)] -> Maybe Integer
findVarbitMaxWidthInFields [] = Nothing
findVarbitMaxWidthInFields ((_, fieldVal) : rest) =
  case findVarbitMaxWidth fieldVal of
    Just maxW -> Just maxW
    Nothing -> findVarbitMaxWidthInFields rest

readPacketBits ::
  forall mode. EvalPacketC mode
  => Packet mode
  -> U.GetInteger mode
  -> Int
  -> U.GetSomeWordN mode
readPacketBits pkt pos needed
  | needed <= 0 =
      error "readPacketBits: requested width must be positive"
  | otherwise =
      bvSelect 0 needed
        (shiftBitsDown @mode (fromIntegral total - pos)
          (concatBits @mode (bits pkt) (bv needed (0 :: Integer))))
  where
    total = someBVWidth (bits pkt) :: Int

readPacketValueWithVarbit_ ::
  forall mode. EvalPacketC mode
  => Maybe (U.GetInteger mode)
  -> Value mode
  -> EvalI mode (Value mode)
readPacketValueWithVarbit_ mVarbitSize v = do
  cfg <- get
  let pkt = rtPacket cfg
  pure (go pkt (cursor pkt) v)
  where
    go pkt pos oldVal = case oldVal of
      VStruct fields ->
        VStruct (readFields pkt pos fields)
      VHeader hdr ->
        VHeader (hdr { hdrFields = readFields pkt pos (hdrFields hdr), hdrValid = toSym True })
      VVarbit _ maxW _ _ ->
        let ell     = maybe (fromIntegral maxW) id mVarbitSize
            window  = readPacketBits @mode pkt pos (fromIntegral maxW)
            backing = maskLowBits @mode ell
                        (shiftBitsDown @mode (fromIntegral maxW - ell) window)
        in VVarbit (toSym True) maxW backing ell
      _ ->
        convertToFieldType oldVal $
          VBits (toSym True) (readPacketBits @mode pkt pos (getExtractWidth oldVal))

    readFields _ _ [] = []
    readFields pkt pos ((fieldName, fieldVal) : rest) =
      let typedVal = go pkt pos fieldVal
          nextPos = pos + extractWidth_ mVarbitSize fieldVal
      in (fieldName, typedVal) : readFields pkt nextPos rest

    -- A varbit reads the full declared maximum width @W@ (a concrete bit count,
    -- since the packet reader needs a concrete width); the symbolic length ℓ is
    -- the boundary, applied by masking the backing to its low ℓ bits at store
    -- (length-as-boundary, lvalue-model.md §6).
    getExtractWidth (VBits _ bitVec) = someBVWidth bitVec
    getExtractWidth (VBool _ _) = 1
    getExtractWidth (VInt _ w _) = fromIntegral w
    getExtractWidth (VVarbit _ maxW _ _) = fromIntegral maxW
    getExtractWidth _ = error "readPacketValueWithVarbit_: unsupported value type"

    convertToFieldType targetVal extractedVal = case (targetVal, extractedVal) of
      (VBits _ _, VBits _ _) -> extractedVal
      (VInt _ w _, VBits _ bv') -> withMode @mode
        (case bv' of
          SomeBV conBv -> VInt True w (toSignedInteger w (toInteger conBv))
          SomeBVLit _ -> error "readPacketValueWithVarbit_: SomeBVLit is not supported for int fields")
        extractedVal
      (VBool _ _, VBits _ bv') -> withMode @mode
        (case bv' of
          SomeBV conBv -> VBool True (toInteger conBv /= 0)
          SomeBVLit _ -> error "readPacketValueWithVarbit_: SomeBVLit is not supported for bool fields")
        extractedVal
      _ -> extractedVal

    toSignedInteger signedWidth unsigned =
      let maxPositive = 2 ^ (signedWidth - 1) - 1
      in if unsigned > maxPositive then unsigned - 2 ^ signedWidth else unsigned

-- | Zero out the bits at positions @>= ell@ of a bitvector, keeping a clean
-- low-@ell@ value. This is the varbit length-as-boundary mask (lvalue-model.md
-- §6): the @bit<W>@ backing only carries meaning below the (possibly symbolic)
-- length ℓ. Concrete mode masks with a plain @(1 << ell) - 1@ (truncated to the
-- backing width, so @ell >= W@ leaves every bit); symbolic mode builds the same
-- mask with 'symShift' so a dynamic ℓ stays a solvable leaf.
maskLowBits :: forall mode. EvalMode mode
            => U.GetInteger mode -> U.GetSomeWordN mode -> U.GetSomeWordN mode
maskLowBits ell someBits = U.withMode @mode
  (case someBits of
     SomeBV (bits :: WordN n) ->
       let maskI = (1 `shiftL` fromIntegral ell) - 1 :: Integer
       in SomeBV (bits .&. fromInteger maskI)
     SomeBVLit _ -> error "maskLowBits: SomeBVLit is not supported")
  (case someBits of
     SomeBV (bits :: SymWordN n) ->
       let ellBV = G.symFromIntegral ell :: SymWordN n
           mask  = (1 `symShift` ellBV) - 1
       in SomeBV (bits .&. mask)
     SomeBVLit _ -> error "maskLowBits: SomeBVLit is not supported")

-- | Shift a bitvector's bits UP (toward the MSB) by @n@ positions, keeping the
-- backing width (any bits shifted past the top are dropped). The MSB-side dual
-- of 'maskLowBits' used by the emit fold to place a field above the bits emitted
-- so far: concrete mode uses 'shiftL'; symbolic mode uses 'symShift' by a
-- (possibly dynamic) amount so a symbolic shift stays a solvable leaf.
shiftBitsUp :: forall mode. EvalMode mode
            => U.GetInteger mode -> U.GetSomeWordN mode -> U.GetSomeWordN mode
shiftBitsUp n someBits = U.withMode @mode
  (case someBits of
     SomeBV (b :: WordN w) -> SomeBV (b `shiftL` fromIntegral n)
     SomeBVLit _ -> error "shiftBitsUp: SomeBVLit is not supported")
  (case someBits of
     SomeBV (b :: SymWordN w) -> SomeBV (b `symShift` G.symFromIntegral n)
     SomeBVLit _ -> error "shiftBitsUp: SomeBVLit is not supported")

shiftBitsDown :: forall mode. EvalMode mode
              => U.GetInteger mode -> U.GetSomeWordN mode -> U.GetSomeWordN mode
shiftBitsDown n someBits = U.withMode @mode
  (case someBits of
     SomeBV (b :: WordN w) -> SomeBV (b `shiftR` fromIntegral n)
     SomeBVLit _ -> error "shiftBitsDown: SomeBVLit is not supported")
  (case someBits of
     SomeBV (b :: SymWordN w) ->
       SomeBV (b `symShiftNegated` G.symFromIntegral n)
     SomeBVLit _ -> error "shiftBitsDown: SomeBVLit is not supported")

-- | Bitwise OR of two equal-width 'SomeBV's (the emit fold OR-s each placed
-- field into the fixed-width accumulator). The widths are equal by construction
-- (both the buffer width @W@), confirmed with 'sameNat'; a mismatch is an
-- internal error.
someBVOr :: forall mode. EvalMode mode
         => U.GetSomeWordN mode -> U.GetSomeWordN mode -> U.GetSomeWordN mode
someBVOr a b = U.withMode @mode
  (case (a, b) of
     (SomeBV (x :: WordN n), SomeBV (y :: WordN m)) ->
       case sameNat (Proxy @n) (Proxy @m) of
         Just Refl -> SomeBV (x .|. y)
         Nothing   -> error "someBVOr: width mismatch"
     _ -> error "someBVOr: SomeBVLit is not supported")
  (case (a, b) of
     (SomeBV (x :: SymWordN n), SomeBV (y :: SymWordN m)) ->
       case sameNat (Proxy @n) (Proxy @m) of
         Just Refl -> SomeBV (x .|. y)
         Nothing   -> error "someBVOr: width mismatch"
     _ -> error "someBVOr: SomeBVLit is not supported")

cursorAdd ::
  forall mode.
  EvalMode mode
  => U.GetInteger mode
  -> I mode (EvalContext mode) (RuntimeState mode) ()
cursorAdd w = do
  cfg <- get
  let pkt = rtPacket cfg
  put $ cfg
    { rtPacket = pkt
        { cursor = cursor pkt + w
        }
    }
  pure ()

-- | Skip @width@ bits of input (the shared core of @packet.advance@ and the
-- discard extract @packet.extract<T>(_)@). Advances the cursor if the packet
-- has enough remaining bits, otherwise rejects the parse with 'PacketTooShort'.
-- Returns 'VVoid'. (Lifted from @Expression.hs@ so the Core evaluator can share
-- it without depending on the AST interpreter.)
advanceWidth_ :: forall mode. EvalCStep mode
              => U.GetInteger mode -> EvalI mode (Value mode)
advanceWidth_ w = do
  ok <- canRead @mode w
  U.mrgIf @mode ok
    (cursorAdd @mode w >> mrgReturn VVoid)
    (throwControl (AbortReject PacketTooShort))

-- | Serialize a list of values into one flat bitvector in MSB-first wire order
-- by concatenating each header field's serialized 'VBits'. 'Nothing' when the
-- values carry no bits. Shared by 'packetCursorFromValues' and
-- 'prependPacketValues'.
serializeValuesToBits :: forall mode. EvalMode mode => [Value mode] -> Maybe (U.GetSomeWordN mode)
serializeValuesToBits values =
  case [ b | v <- values, VBits _ b <- collectHeaderValues @mode [("", v)] ] of
    []       -> Nothing
    (c : cs) -> Just (foldl (concatBits @mode) c cs)

-- | Build a whole packet cursor from serialized values, with no trailing input
-- (resubmit/recirculate replay). Flat model: the packet is exactly the
-- concatenation of the value bits; 'bitLen' is that width and 'cursor' is 0.
packetCursorFromValues :: EvalPacketC 'C => [Value 'C] -> Packet 'C
packetCursorFromValues values =
  case serializeValuesToBits @'C values of
    Nothing      -> PacketCursor { bits = bv 8 (0 :: Integer), cursor = 0, wireLen = 0 }
    Just allBits ->
      PacketCursor
        { bits    = allBits
        , cursor  = 0
        , wireLen = fromIntegral (someBVWidth allBits)
        }

-- | Glue a finite, concrete-width prefix of serialized values onto the FRONT of
-- the live input (the bits from the current cursor to the buffer end), resetting
-- the cursor to 0. This models the Tofino/TNA ingress parser prefix
-- (ingress_intrinsic_metadata + port_metadata) the parser extracts ahead of the
-- wire bytes. Flat model: one 'concatBits' of the prefix in front of the
-- post-cursor tail slice; 'bitLen' shifts by the prefix width minus the consumed
-- cursor. Uniform across modes — 'concatBits' handles arbitrary, sub-byte prefix
-- widths, so no per-mode shift machinery is needed.
prependPacketValues :: forall mode. EvalPacketC mode
                    => [Value mode] -> Packet mode -> Packet mode
prependPacketValues values pkt =
  case serializeValuesToBits @mode values of
    Nothing -> pkt
    Just prefixBits ->
      let prefixWidth = someBVWidth prefixBits
          total       = someBVWidth (bits pkt)
          cursorC     = U.withMode @mode (cursor pkt)
            (case toCon (cursor pkt) of
               Just c  -> c
               Nothing -> error "prependPacketValues: symbolic cursor is not supported")
          -- Wire bits at positions [cursor, total): the low (total - cursor) bits.
          tailBits = bvSelect 0 (total - fromInteger cursorC) (bits pkt)
      in PacketCursor
           { bits    = concatBits @mode prefixBits tailBits
           , cursor  = U.withMode @mode 0 (con 0)
           , wireLen = U.withMode @mode
               (fromIntegral prefixWidth + wireLen pkt - fromIntegral cursorC)
               (fromIntegral prefixWidth + wireLen pkt - G.symFromIntegral (cursor pkt))
           }

-- | Reify a deparser output as the next input packet: emitted headers followed
-- by the unparsed packet tail. Both pieces have fixed-capacity buffers and live
-- lengths; this packs their live prefixes into one top-aligned packet buffer.
emittedPacketCursor :: forall mode. EvalPacketC mode => EmittedPacket mode -> Packet mode
emittedPacketCursor ep = case epHeaders ep of
  Nothing ->
    PacketCursor
      { bits = shiftBitsUp @mode (ptCursor tail) (ptBits tail)
      , cursor = U.withMode @mode 0 (con 0)
      , wireLen = ptBitLen tail
      }
  Just headers ->
    PacketCursor
      { bits = someBVOr @mode headerPart tailPart
      , cursor = U.withMode @mode 0 (con 0)
      , wireLen = wireLen headers + ptBitLen tail
      }
    where
      headerCap = someBVWidth (bits headers)
      tailCap = someBVWidth (ptBits tail)
      totalCap = headerCap + tailCap
      headerUsed :: U.GetInteger mode
      headerUsed =
        U.withMode @mode
          (toInteger (wireLen headers))
          (G.symFromIntegral (wireLen headers))
      headerPart =
        shiftBitsUp @mode
          (fromIntegral tailCap)
          (bvZext totalCap (bits headers))
      tailPacked =
        shiftBitsUp @mode (ptCursor tail) (ptBits tail)
      tailPart =
        shiftBitsUp @mode
          (fromIntegral totalCap - headerUsed - fromIntegral tailCap)
          (bvZext totalCap tailPacked)
  where
    tail = epTail ep

-- extract_ ::
--   forall mode archSize. EvalPacketC mode archSize
--   => Value mode
--   -> EvalI mode archSize (Value mode)
-- -- Extract takes a value(probably undefined wrapping some type, but it could be an existing header value too). upon success it return a new value with the extracted data from the packet 
-- extract_ v = do
--   let width :: U.GetInteger mode = serializedWidth v
--   ok <- canRead @mode @archSize width
--   U.mrgIf @mode ok
--     ( do
--         val <- readPacketValue_ @mode @archSize v
--         cursorAdd width
--         mrgReturn val
--     )
--     (
--       rejectParserWith @mode PacketTooShort >> mrgReturn v
--     )

  {-
• Pseudo-code shape:

  data PacketError = PacketTooShort

  remainingBits :: Packet mode archSize -> U.GetInteger mode
  remainingBits p =
    packetBitLength p - cursor p

  extract ::
    forall mode archSize m.
    Packet mode archSize ->
    U.GetInteger mode ->
    m (U.GetWordN mode archSize, Packet mode archSize)
  extract p fieldWidth = do
    let canRead = fieldWidth <= remainingBits p

    if canRead
      then do
        let value = packet p # cursor p
        let p' =
              p { cursor = cursor p + fieldWidth
                }
        pure (value, p')
      else
        throwError PacketTooShort

  In symbolic Grisette style, the important part is that canRead may be symbolic, so the real version should use Grisette branching instead of normal concrete if:

  extract p fieldWidth =
    mrgIf (fieldWidth <= remainingBits p)
      (do
        let value = packet p # cursor p
        let p' = p { cursor = cursor p + fieldWidth }
        pure (value, p'))
      (throwError PacketTooShort)

  Initial symbolic packet would look conceptually like:

  initPacket =
    PacketCursor
      { packet       = ssym "packet"
      , packetBitLength = ssym "packetBitLength"
      , cursor       = 0
      }

  and you should assume/assert:
TODO in the top level caller when buldign a context  do 
    initPacket = do
    let p =
          PacketCursor
            { packe
            , 
            , cursor       = 0
            }
together with   symAssume (packetBitLength p .>= 0)

then     mrgIf (cursor p + fieldWidth .<= packetBitLength p)
 in the extract preserves the invariant 
  -}



--------------------------------------------------------------------------------
-- Packet Emission
--------------------------------------------------------------------------------

-- | Emit a value to the output packet.
-- Handles both single headers and structs containing headers.
emitValue :: forall mode. (EvalMode mode, Mergeable (Config mode))
          => Value mode -> EvalI mode (Value mode)
emitValue val = case val of
  VHeader hdr -> do
    emitHeader @mode hdr
    mrgReturn VVoid
  VHeaderUnion _ members -> do
    mapM_ (emitHeader @mode . snd) members
    mrgReturn VVoid
  VStruct fields -> do
    -- Emit each header in the struct in order
    mapM_ (emitValue @mode . snd) fields
    mrgReturn VVoid
  VHeaderStack _size _nextIdx _elemType headers -> do
    -- Emit each header in the stack in order
    mapM_ (emitValue @mode) headers
    mrgReturn VVoid
  _ -> interpError "emit: argument must be a header or struct of headers"

-- | Emit a single header into the flat output packet ('EmittedPacket'), the
-- top-aligned symbolic-shift fold (packet-model.md, "Output packet — flat
-- L-cursor"). The emitted-header packet buffer has a fixed width @W@ (=
-- @deparserEmitBound@, seeded by the deparse stage) and is laid out MSB-first
-- TOP-aligned: each emitted field's low-ℓ bits ('maskLowBits') are zero-extended
-- to @W@ and shifted UP ('shiftBitsUp') to offset @W − used − ℓ@, just below the
-- already-emitted content, then OR-ed in. So the first-emitted header sits in
-- the high bits, matching the input layout and 'readPacketBits'; the spare low
-- @W − wireLen@ bits stay zero padding the reader never reaches (gated by
-- 'wireLen'/'canRead'). @ℓ@ is the field width, or a varbit's (possibly
-- symbolic) length, so a symbolic varbit length is now real support — the old
-- concrete-only gap is gone. An invalid header contributes nothing: the whole
-- placement is gated by 'hdrValid' via 'mrgIf', whose absent branch leaves the
-- buffer (and 'wireLen') unchanged, so the container shape stays path-invariant
-- and merges to one ORG normal form.
--
-- The deparse stage must seed a nonzero-capacity header packet before an emit.
-- 'Nothing' means a statically empty deparser, so an emit is an invariant bug.
emitHeader :: forall mode. (EvalMode mode, Mergeable (Config mode))
           => Header mode -> EvalI mode ()
emitHeader hdr = do
  cfg <- get
  case rtOutputPacket cfg of
    Nothing -> interpError
      "emit: output packet buffer is not initialized; the deparse stage must seed it before any emit"
    Just ep -> case epHeaders ep of
      Nothing
        | null (concatMap (fieldEmit . snd) (hdrFields hdr)) -> mrgReturn ()
        | otherwise -> interpError
            "emit: zero-capacity deparser buffer cannot emit bits"
      Just headers -> do
        let w :: Int
            w = someBVWidth (bits headers)
            used0 :: U.GetInteger mode
            used0 = U.withMode @mode (toInteger (wireLen headers)) (G.symFromIntegral (wireLen headers))
            -- Place one field's low-ℓ bits top-aligned, just below the content
            -- emitted so far (@used@ bits, growing from the header packet's live length).
            place (acc, used) (fb, ell) =
              let off    = fromIntegral w - used - ell
                  placed = shiftBitsUp @mode off (bvZext w (maskLowBits @mode ell fb))
              in (someBVOr @mode acc placed, used + ell)
            (bits', used') = foldl place (bits headers, used0)
                                   (concatMap (fieldEmit . snd) (hdrFields hdr))
            newLen :: U.GetWordN mode 32
            newLen = U.withMode @mode (fromIntegral used') (G.symFromIntegral used')
        U.mrgIf @mode (hdrValid hdr)
          (put cfg { rtOutputPacket = Just ep
                       { epHeaders = Just headers
                           { bits = bits'
                           , wireLen = newLen } } })
          (mrgReturn ())
  where
    -- Flatten a header field into its serialized (bits, live-length) pairs. A
    -- header's fields are scalars (bit/int/bool) or a varbit; structs/nested
    -- headers are walked defensively. ℓ is the field width, or the varbit's
    -- (possibly symbolic) length.
    fieldEmit :: Value mode -> [(U.GetSomeWordN mode, U.GetInteger mode)]
    fieldEmit v = case v of
      VBits _ b         -> [(b, fromIntegral (someBVWidth b))]
      VInt _ wv iv      -> [(intToSomeBV @mode wv iv, fromIntegral wv)]
      VBool _ bl        -> [(boolToSomeBV @mode bl, 1)]
      VVarbit _ _ b len -> [(b, len)]
      VStruct fs        -> concatMap (fieldEmit . snd) fs
      VHeader h         -> concatMap (fieldEmit . snd) (hdrFields h)
      _                 -> error "emitHeader: non-serializable header field (expected bit/int/bool/varbit or nested struct/header)"

-- | Truncate the deparsed output to @nBytes@ bytes (v1model @truncate()@): clamp
-- the emitted output — emitted-header packet followed by the
-- unparsed payload tail — to @nBytes * 8@ bits, dropping payload bits first and
-- then header bits. A length at or beyond the current total is a no-op.
-- The clamp is a 'symIte', so a symbolic truncate length is supported in 'S.
truncateEmitted :: forall mode. EvalMode mode
                => U.GetWordN mode 32 -> EmittedPacket mode -> EmittedPacket mode
truncateEmitted nBytes ep =
  let budget = nBytes * 8
      headers = epHeaders ep
      hdrLen = maybe (fromInteger 0)
                     (\h -> U.symIte @mode (wireLen h U..<= budget) (wireLen h) budget)
                     headers
      remain = budget - hdrLen
      tail = epTail ep
      payLen = U.symIte @mode (ptBitLen tail U..<= remain) (ptBitLen tail) remain
  in ep { epHeaders = fmap (\h -> h { wireLen = hdrLen }) headers
        , epTail = tail { ptBitLen = payLen } }

--------------------------------------------------------------------------------
-- Header Value Collection for Emit
--------------------------------------------------------------------------------

-- | Collect Values from header fields for emit.
-- Returns list of VBits values from each field in order.
collectHeaderValues :: forall mode. EvalMode mode => [(String, Value mode)] -> [Value mode]
collectHeaderValues = concatMap collectFieldValue
  where
    collectFieldValue :: (String, Value mode) -> [Value mode]
    collectFieldValue (_fieldName, val) = case val of
      VBits d bv' -> [VBits d bv']  -- Keep original definedness
      VInt d w intVal -> [VBits d (intToSomeBV @mode w intVal)]
      VBool d b -> [VBits d (boolToSomeBV @mode b)]
      VVarbit d _ bv' len -> varbitToEmitValues @mode d bv' len
      VStruct fields -> concatMap collectFieldValue fields
      VHeader hdr -> collectHeaderValues @mode (hdrFields hdr)
      VHeaderUnion _ members -> concatMap (collectHeaderValues @mode . hdrFields . snd) members
      _ -> error "collectHeaderValues: non-serializable value type in resubmit/recirculate data"

    varbitToEmitValues :: forall m. EvalMode m
                        => GetBool m -> GetSomeWordN m -> GetInteger m -> [Value m]
    varbitToEmitValues d bits len = withMode @m
      (emitConcreteVarbit d bits len)
      (emitSymbolicVarbit d bits len)

    emitConcreteVarbit :: GetBool 'C -> SomeWordN -> Integer -> [Value 'C]
    emitConcreteVarbit d bits len =
      let emitWidth = min (fromIntegral len) (someBVWidth bits)
      in if emitWidth <= 0
         then []
         else
           let mask = (1 `shiftL` emitWidth) - 1
               val = unarySomeBV toInteger (error "emitConcreteVarbit: SomeBVLit") bits .&. mask
           in [VBits d (mkConWordN emitWidth val)]

    emitSymbolicVarbit :: GetBool 'S -> SomeSymWordN -> SymInteger -> [Value 'S]
    emitSymbolicVarbit d bits len =
      let bitsWidth = someBVWidth bits
          concreteLen :: Int
          concreteLen = maybe bitsWidth fromIntegral (toCon len :: Maybe Integer)
          emitWidth = min concreteLen bitsWidth
      in if emitWidth <= 0
         then []
         else [VBits d (sliceBottomBitsSymWordN emitWidth bits)]
