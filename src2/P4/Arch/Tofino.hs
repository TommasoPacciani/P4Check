{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE OverloadedStrings #-}

-- | The Tofino Native Architecture (TNA, @tna.p4@ on tofino1): grammar,
-- elaboration, evaluation, and the two-pass pipeline driver.
--
-- TNA's pipeline is the PSA-shaped two pass — @Pipeline(IngressParser, Ingress,
-- IngressDeparser, EgressParser, Egress, EgressDeparser)@, wrapped by a @Switch@
-- of up to four pipes (single-pipe modeled; multi-pipe / @MultiParserSwitch@
-- deferred). Forwarding is metadata-bus, not extern-driven: the egress port is
-- @ig_intr_md_for_tm.ucast_egress_port@ and drop is bit 0 of
-- @ig_intr_md_for_dprsr.drop_ctl@ (default 0 ⇒ forward) — the 'DropByCtlBit'
-- model.
--
-- The extension @x@ ('TnaExt') holds only the NON-stateful externs as
-- call/method nodes; stateful externs (@Register@/@Counter@/@Meter@/…) route
-- through the shared Core stateful path ('elabStatefulExtern'). The
-- abstract-method invokers (@RegisterAction.execute@, …) carry the receiver
-- 'ObjectId' and are run via 'Eval.invokeAbstract' (slice T3).
--
-- Eval scope: @Hash@/@Random@, @Mirror@/@Resubmit@/@Digest@ (write
-- 'Runtime.ArchState'), the pure free functions, the @RegisterAction@ RMW +
-- @predicate@ (T3-B/C) and @MathUnit@/@RegisterParam@ (T3-D/E) are evaluated;
-- the remaining per-object externs (incremental @Checksum@ → T4, @ParserCounter@
-- \/ @ParserPriority@ → T6) are TYPED here but DEFERRED at eval with a loud
-- 'NotYetImplemented' — never a silent no-op.
module Arch.Tofino
  ( TnaExt(..)
  , TnaExpr
  ) where

import qualified Surface.Ast as P4
import qualified Core as C
import Core (Expr, renderFQN, Ref)
import Foundation.Type (VType(..), ExprTy(..), ValType)
import Runtime.Object (ObjectId)
import Foundation.Stateful (CounterRepr(..), MeterMode(..), StatefulSchemaId)
import Elaborate (ArchElab(..), ResolvedExtern(..), TypeError(..), Elab, ObjectDescriptor(..), resolveObject)
import Elaborate.Stateful
  ( elabRegisterFromArgs, elabCounterEnumStyle, elabMeterEnumStyle
  , elabDirectCounterEnumStyle, elabDirectMeterEnumStyle )
import Control.Monad.Except (throwError)
import Control.Monad.Reader (ask)
import Data.Data (Data)
import Data.Bits ((.&.))

import Eval (EvalArchExt(..), evalExpr, assignLValue, readVarCell, invokeAbstract, allocScratchCell, readLRef, resolveLValue, writeLRef)
import Eval.Expr (demand)
import Eval.Types (LRef(..), LStep(..))
import Runtime.Extern (registerReadById, registerWriteById)
import Runtime.Stateful (lookupStatefulSchema)
import Runtime.Stateful.Instance (eiName)
import Runtime.Env
  ( EvalCStep, EvalI, interpError, rtArchState, rtPacket, scTarget
  , objectIdOf, scObjectGraph, scObjectInits, odBoundRegister
  , rtLocalExternState, unLocalExternState, csumDeposit, scAfterExtract, ecStatic
  , EvalContext, LocalExternObject(..), ChecksumDepositTarget(..)
  , cpiReplication, replMcastGroups, repRid, repPort, repL1Excl, repL2Excl )
import Runtime.Context (currentStaticEnv, currentControlPlaneInput)
import Runtime.Value
  ( Value(..), OutCopy(..), PacketPath(..), Packet(..), EmittedPacket(..) )
import Runtime.Value.Conversion (someBVEqInt, serializeValueBV, intToSomeBV, someBVToInteger)
import Runtime.Ops (someBVWidth, toIdent)
import Runtime.Checksum
  ( hashBitsByAlgo, getChecksumObject, putChecksumObject
  , checksumAdd, checksumSubtract, checksumResult, checksumVerify, checksumUpdate )
import Runtime.Fresh (freshDefinedValueFromType, defaultValueFromType)
import Runtime.BinOp (evalBinOp)
import Runtime.Packet (emittedPacketCursor, canRead, readPacketValueWithVarbit_, cursorAdd)
import Runtime.Monad (mrgModify', get, put, localEvalContext)
import Runtime.Target (asMetaSchema, asPortMetadataSize, tmArch, MetaBus(..))
import Arch.Model
  ( ArchDriver(..), StageNode(..), runStage, seedDeparseBuffer, getEmitted
  , seedMetaFields, setBusField, busFieldBV, bvOfWidth, setBusValid, staticallyDead )
import Grisette (mrgReturn, toSym, symNot, (.&&), (.||), bvSelect, bvConcat, bvZext, freshString, SymInteger, ssym, (#), type (-~>))
import qualified Grisette.Unified as U
import qualified Runtime.ArchState as AS
import Text.Megaparsec.Pos (initialPos)

type TnaExpr = Expr TnaExt

--------------------------------------------------------------------------------
-- The TNA (tofino1) non-stateful extern grammar
--------------------------------------------------------------------------------

-- | The @tna.p4@ non-stateful externs as resolved call/method nodes. Object
-- methods carry the receiver 'ObjectId' (for per-object state — checksum
-- accumulator, the @RegisterAction@→@Register@ binding — and for reading the
-- result width off the instance's type arguments). Stateful Register/Counter/
-- Meter/etc. are NOT here (shared Core stateful path).
data TnaExt
  -- Checksum (incremental csum16 object) — eval deferred to T4 -----------------
  = TnaChecksumAdd                   !Ref !(Expr TnaExt)   -- ^ @csum.add(data)@
  | TnaChecksumSubtract              !Ref !(Expr TnaExt)   -- ^ @csum.subtract(data)@
  | TnaChecksumSubtractAllAndDeposit !Ref !(Expr TnaExt)   -- ^ @csum.subtract_all_and_deposit(out)@
  | TnaChecksumGet                   !Ref                  -- ^ @csum.get()@ → bit<16>
  | TnaChecksumVerify                !Ref                  -- ^ @csum.verify()@ → bool
  | TnaChecksumUpdate                !Ref !(Expr TnaExt) !Bool -- ^ @csum.update(data[, zeros_as_ones])@
  -- Hash / Random (stateless; algo + out width W pinned at elaboration) --------
  | TnaHashGet   !String !Integer !(Expr TnaExt) -- ^ @Hash<W>(algo).get(data)@: algo, out width W, data
  | TnaRandomGet !Integer                        -- ^ @Random<W>.get()@ → W (out width W)
  -- ParserCounter / ParserPriority — eval deferred to T6 ----------------------
  | TnaParserCounterSet  !Ref !(Expr TnaExt)               -- ^ @set(value)@
  | TnaParserCounterSet8 !Ref ![Expr TnaExt]              -- ^ @set(field, max, rotate, mask, add)@
  | TnaParserCounterIsZero !Ref                           -- ^ @is_zero()@ → bool
  | TnaParserCounterIsNeg  !Ref                           -- ^ @is_negative()@ → bool
  | TnaParserCounterIncr !Ref !(Expr TnaExt)              -- ^ @increment(value)@
  | TnaParserCounterDecr !Ref !(Expr TnaExt)              -- ^ @decrement(value)@
  | TnaParserPrioritySet !Ref !(Expr TnaExt)              -- ^ @set(prio)@
  -- MathUnit / RegisterParam (T3-D / T3-E) ------------------------------------
  | TnaMathExecute       !Ref !(Expr TnaExt) !Integer    -- ^ @MathUnit<T>.execute(x)@ → T (T = bit<W>)
  | TnaRegisterParamRead !Ref !ValType                   -- ^ @RegisterParam<T>.read()@ → T
  -- forwarding-adjacent: Mirror / Resubmit / Digest (write ArchState) ---------
  | TnaMirrorEmit   !Ref !(Expr TnaExt) !(Maybe (Expr TnaExt)) -- ^ @Mirror.emit(session[, hdr])@
  | TnaResubmitEmit !Ref !(Maybe (Expr TnaExt))           -- ^ @Resubmit.emit([hdr])@
  | TnaDigestPack   !Ref !(Expr TnaExt)                   -- ^ @Digest.pack(data)@
  -- abstract-apply invokers (A4) — eval in T3-B ------------------------------
  | TnaRegActionExecute       !Ref !(Maybe (Expr TnaExt)) -- ^ @RegisterAction.execute[(index)]@
  | TnaRegActionExecuteLog    !Ref                        -- ^ @RegisterAction.execute_log()@
  | TnaRegActionPredicate     !Ref ![Expr TnaExt]        -- ^ @RegisterAction.predicate(...)@ → bit<4>
  | TnaDirectRegActionExecute !Ref                        -- ^ @DirectRegisterAction.execute()@
  | TnaSelectorActionExecute  !Ref !(Maybe (Expr TnaExt)) -- ^ @SelectorAction.execute([index])@ → bit<1>
  -- free functions ------------------------------------------------------------
  | TnaMax !(Expr TnaExt) !(Expr TnaExt)                       -- ^ @max<T>(a, b)@ → T
  | TnaMin !(Expr TnaExt) !(Expr TnaExt)                       -- ^ @min<T>(a, b)@ → T
  | TnaFunnelShiftRight !(Expr TnaExt) !(Expr TnaExt) !(Expr TnaExt) !Integer
                                                               -- ^ @funnel_shift_right(dst, s1, s2, amt)@
  | TnaInvalidate  !(Expr TnaExt)                              -- ^ @invalidate(field)@
  | TnaIsValidated !(Expr TnaExt)                             -- ^ @is_validated(field)@ → bool
  | TnaSizeInBits  !(Expr TnaExt)                             -- ^ @sizeInBits(h)@ → bit<32>
  | TnaSizeInBytes !(Expr TnaExt)                            -- ^ @sizeInBytes(h)@ → bit<32>
  | TnaPortMetadataUnpack !ValType                          -- ^ @port_metadata_unpack<T>(pkt)@ → T (result type T)
  deriving (Eq, Show, Data)

--------------------------------------------------------------------------------
-- Elaboration
--------------------------------------------------------------------------------

instance ArchElab TnaExt where
  -- The result type/width is already on the node `Ann` (`reReturn`, computed
  -- from the extern signature + instance type args), so this hook only shapes
  -- the node; object methods bind the receiver id from `reObject`.
  archExtern re = case (reHead re, reMethod re, reObject re, reArgs re) of
    -- free functions ----------------------------------------------------------
    ("", "max", _, [a, b]) -> Just (pure (TnaMax a b))
    ("", "min", _, [a, b]) -> Just (pure (TnaMin a b))
    ("", "funnel_shift_right", _, [dst, s1, s2, amtE]) ->
      Just (TnaFunnelShiftRight dst s1 s2 <$> intLit (reLoc re) amtE)
    ("", "invalidate",   _, [x]) -> Just (pure (TnaInvalidate x))
    ("", "is_validated", _, [x]) -> Just (pure (TnaIsValidated x))
    ("", "sizeInBits",   _, [h]) -> Just (pure (TnaSizeInBits h))
    ("", "sizeInBytes",  _, [h]) -> Just (pure (TnaSizeInBytes h))
    ("", "port_metadata_unpack", _, [_pktE]) -> Just $ case reReturn re of
      TVal vt -> pure (TnaPortMetadataUnpack vt)
      _ -> throwError (NotYetImplemented
             "TNA port_metadata_unpack: result type is not a value type" (reLoc re))
    -- Checksum (incremental csum16) -------------------------------------------
    ("Checksum", "add",      Just o, [d]) -> Just (pure (TnaChecksumAdd o d))
    ("Checksum", "subtract", Just o, [d]) -> Just (pure (TnaChecksumSubtract o d))
    ("Checksum", "subtract_all_and_deposit", Just o, [x]) -> Just (pure (TnaChecksumSubtractAllAndDeposit o x))
    ("Checksum", "get",    Just o, []) -> Just (pure (TnaChecksumGet o))
    ("Checksum", "verify", Just o, []) -> Just (pure (TnaChecksumVerify o))
    ("Checksum", "update", Just o, [d])    -> Just (pure (TnaChecksumUpdate o d False))
    ("Checksum", "update", Just o, [d, z]) -> Just (TnaChecksumUpdate o d <$> boolLit (reLoc re) z)
    -- Hash / Random (algo + out width W pinned here) --------------------------
    ("Hash",   "get", _, [d]) -> Just $ do
      ctx  <- ask
      algo <- resolveTnaHashAlgo ctx re
      w    <- widthOfReturn re
      pure (TnaHashGet algo w d)
    ("Random", "get", _, []) -> Just (TnaRandomGet <$> widthOfReturn re)
    -- ParserCounter / ParserPriority ------------------------------------------
    ("ParserCounter", "set", Just o, [v])            -> Just (pure (TnaParserCounterSet o v))
    ("ParserCounter", "set", Just o, vs@[_,_,_,_,_]) -> Just (pure (TnaParserCounterSet8 o vs))
    ("ParserCounter", "is_zero",     Just o, []) -> Just (pure (TnaParserCounterIsZero o))
    ("ParserCounter", "is_negative", Just o, []) -> Just (pure (TnaParserCounterIsNeg o))
    ("ParserCounter", "increment", Just o, [v]) -> Just (pure (TnaParserCounterIncr o v))
    ("ParserCounter", "decrement", Just o, [v]) -> Just (pure (TnaParserCounterDecr o v))
    ("ParserPriority", "set", Just o, [p]) -> Just (pure (TnaParserPrioritySet o p))
    -- MathUnit / RegisterParam ------------------------------------------------
    ("MathUnit",      "execute", Just o, [x]) -> Just (TnaMathExecute o x <$> widthOfReturn re)
    ("RegisterParam", "read",    Just o, []) -> Just (TnaRegisterParamRead o <$> valTypeOfReturn re)
    -- Mirror / Resubmit / Digest ----------------------------------------------
    ("Mirror",   "emit", Just o, [s])    -> Just (pure (TnaMirrorEmit o s Nothing))
    ("Mirror",   "emit", Just o, [s, h]) -> Just (pure (TnaMirrorEmit o s (Just h)))
    ("Resubmit", "emit", Just o, [])     -> Just (pure (TnaResubmitEmit o Nothing))
    ("Resubmit", "emit", Just o, [h])    -> Just (pure (TnaResubmitEmit o (Just h)))
    ("Digest",   "pack", Just o, [d])    -> Just (pure (TnaDigestPack o d))
    -- RegisterAction / DirectRegisterAction / SelectorAction (abstract apply) -
    ("RegisterAction", "execute",     Just o, [i]) -> Just (pure (TnaRegActionExecute o (Just i)))
    ("RegisterAction", "execute_log", Just o, [])  -> Just (pure (TnaRegActionExecuteLog o))
    ("RegisterAction", "predicate",   Just o, ps)  -> Just (pure (TnaRegActionPredicate o ps))
    ("DirectRegisterAction", "execute", Just o, []) -> Just (pure (TnaDirectRegActionExecute o))
    ("SelectorAction", "execute", Just o, [])  -> Just (pure (TnaSelectorActionExecute o Nothing))
    ("SelectorAction", "execute", Just o, [i]) -> Just (pure (TnaSelectorActionExecute o (Just i)))
    _ -> Nothing
    where
      -- The out width W of @Hash<W>@ / @Random<W>@ from the (grounded) return type.
      widthOfReturn r = case reReturn r of
        TVal (TBits bw) -> pure bw
        _ -> throwError (NotYetImplemented "TNA Hash/Random: result type is not bit<W>" (reLoc r))
      -- @MathUnit<T>@ result width (T = bit<W>); MathUnit's UF is a bit-vector codomain.
      -- @RegisterParam<T>@ result type T (any value type the CP config carries).
      valTypeOfReturn r = case reReturn r of
        TVal vt -> pure vt
        _ -> throwError (NotYetImplemented "TNA RegisterParam: result is not a value type" (reLoc r))
      -- @Hash<W>(algo)@: the algorithm is a ctor arg on the instance, read off the
      -- retained ctor args and pinned onto the node (eval is a stateless dispatch).
      resolveTnaHashAlgo ctx r = case reObjName r >>= resolveObject ctx of
        Just (_, desc) | Just a <- ctorAlgo (odCtorArgs desc) -> pure a
        _ -> throwError (NotYetImplemented
               ("TNA Hash: unsupported or missing algorithm for instance "
                ++ maybe "<?>" id (reObjName r)) (reLoc r))
      ctorAlgo args = case args of
        (a : _) | P4.BinaryOperation P4.Member _ rr <- argExpr a
                , P4.NameUsage (P4.NameRef _ mem)    <- P4.locVal rr -> canonAlgo mem
        _ -> Nothing
      argExpr (P4.Argument _ e)        = P4.locVal e
      argExpr (P4.NamedArgument _ _ e) = P4.locVal e
      -- HashAlgorithm_t → kernel-canonical name; unmodeled members (RANDOM, XOR8/32,
      -- CRC8/64, CUSTOM-via-CRCPolynomial) fail loud at elab (sound, never silent).
      canonAlgo = \case
        "IDENTITY" -> Just "identity"
        "XOR16"    -> Just "xor16"
        "CRC16"    -> Just "crc16"
        "CRC32"    -> Just "crc32"
        _          -> Nothing

  archNativeSelectRange _ = False

  -- TNA stateful externs through the shared Core path: @Register<T,I>@ (1-arg +
  -- 2-arg @initial_value@ overload), @Counter<W,I>@ / @DirectCounter<W>@ keyed by
  -- @CounterType_t@, @Meter<I>@ / @DirectMeter@ keyed by @MeterType_t@. Members
  -- are uppercase (tofino1_base.p4). Lpf/Wred/DirectRegister/ActionProfile/
  -- ActionSelector are not yet claimed (a program using them fails loud at elab).
  elabStatefulExtern _ ets sc inst@(P4.Instantiation _ tref _ _ _) =
    case P4.locVal tref of
      P4.TypeName (P4.NameRef _ n)          -> dispatchStateful n
      P4.SpecializedType (P4.NameRef _ n) _ -> dispatchStateful n
      _                                     -> Nothing
    where
      dispatchStateful = \case
        "Register"      -> Just (elabRegisterFromArgs            ets sc inst)
        "Counter"       -> Just (elabCounterEnumStyle       tnaCounter ets sc inst)
        "DirectCounter" -> Just (elabDirectCounterEnumStyle tnaCounter inst)
        "Meter"         -> Just (elabMeterEnumStyle         tnaMeter   ets sc inst)
        "DirectMeter"   -> Just (elabDirectMeterEnumStyle   tnaMeter   inst)
        _               -> Nothing
      tnaCounter = [("PACKETS", Packets), ("BYTES", Bytes), ("PACKETS_AND_BYTES", PacketsAndBytes)]
      tnaMeter   = [("PACKETS", MeterPackets), ("BYTES", MeterBytes)]
  elabStatefulExtern _ _ _ _ = Nothing

-- | A @bool@ literal argument (Checksum @update@'s @zeros_as_ones@).
boolLit :: P4.Location -> Expr TnaExt -> Elab Bool
boolLit _   (C.Expr _ (C.ELit (C.LBool b))) = pure b
boolLit loc _ = throwError (NotYetImplemented "Tofino Checksum.update zeros_as_ones must be a bool literal" loc)

-- | A compile-time @int@ literal argument (@funnel_shift_right@'s shift amount).
intLit :: P4.Location -> Expr TnaExt -> Elab Integer
intLit _   (C.Expr _ (C.ELit (C.LInt n))) = pure n
intLit loc _ = throwError (NotYetImplemented "Tofino funnel_shift_right shift amount must be an int literal" loc)

--------------------------------------------------------------------------------
-- Evaluation (Digest/Hash/Random/free-fns + RegisterAction RMW (T3-B/C) +
-- MathUnit/RegisterParam (T3-D/E) faithful; Checksum→T4, ParserCounter→T6,
-- Mirror/Resubmit→T2 deferred, all loud — never a silent no-op)
--------------------------------------------------------------------------------

instance EvalArchExt TnaExt where
  evalArchExt :: forall mode. EvalCStep mode => P4.Location -> TnaExt -> EvalI mode (Value mode)
  evalArchExt loc = \case
    -- Digest.pack(data): record the digest stream data for the control plane.
    TnaDigestPack _oid d -> do
      dataVal <- evalExpr d
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asDigest = Just dataVal } })
      mrgReturn VVoid

    -- T3-B RegisterAction.execute[(index)] — the read-modify-write the abstract
    -- @apply(inout T value, out U rv)@ defines: read the bound register lane into
    -- a scratch cell, invoke @apply@ over it (§6.8 copy-in/out mutates the cell),
    -- write the mutated value back, return @rv@. The bound register's schema id
    -- comes from the T3-A 'scObjectInits' binding.
    TnaRegActionExecute ref mIdxE -> do
      oid <- oidOf ref
      sid <- boundRegisterOf oid "RegisterAction.execute"
      idxVal <- maybe (interpError "Tofino RegisterAction.execute: indexed execute requires an index")
                      (\idxE -> evalExpr idxE >>= demand) mIdxE
      regActionRMW oid sid idxVal

    -- T3-C predicate(cmplo, cmphi) = (bit<4>)(1 << (2*hi + lo)); both args are
    -- @optional default-false bools. A pure one-hot nibble, no fork on the lane.
    TnaRegActionPredicate _ref args -> do
      let argAt i = case drop i args of (e : _) -> Just e; _ -> Nothing
      loB <- maybe (mrgReturn (toSym False)) evalBoolArg (argAt 0)
      hiB <- maybe (mrgReturn (toSym False)) evalBoolArg (argAt 1)
      let nib :: Integer -> Value mode
          nib v = VBits (toSym True) (bvOfWidth 4 v)
      U.mrgIf @mode hiB
        (U.mrgIf @mode loB (mrgReturn (nib 8)) (mrgReturn (nib 4)))
        (U.mrgIf @mode loB (mrgReturn (nib 2)) (mrgReturn (nib 1)))

    -- Deferred register-action forms (loud, never silent):
    TnaRegActionExecuteLog{}    -> defer "T3-F" "RegisterAction.execute_log"
    TnaDirectRegActionExecute{} -> defer "T5"   "DirectRegisterAction.execute"  -- per-table-entry register lives in T5
    TnaSelectorActionExecute{}  -> defer "T5"   "SelectorAction.execute"        -- ActionSelector + liveness register live in T5

    -- Per-object state/compute externs — deferred to their owning slice (loud,
    -- never a silent no-op). The result width and per-object config are not yet
    -- threaded for these.
    -- T4-A/B Checksum (incremental one's-complement csum16 object): a per-packet
    -- accumulator keyed by the receiver 'ObjectId' (auto-reset per packet via the
    -- local-extern store). @add@/@subtract@ fold a field list in/out; @get@ returns
    -- the calculated checksum (complement of the running sum, RFC 1624); @verify@
    -- is (complemented sum == 0); @update@ folds data and returns the checksum
    -- one-shot (@zeros_as_ones@ encodes a zero result as all-ones). Same kernel the
    -- v1model/PSA checksum externs use.
    TnaChecksumAdd ref d -> do
      oid  <- oidOf ref
      v    <- evalExpr d
      obj' <- checksumAdd v =<< getChecksumObject oid
      putChecksumObject oid obj'
      mrgReturn VVoid
    TnaChecksumSubtract ref d -> do
      oid  <- oidOf ref
      v    <- evalExpr d
      obj' <- checksumSubtract v =<< getChecksumObject oid
      putChecksumObject oid obj'
      mrgReturn VVoid
    TnaChecksumGet ref    -> oidOf ref >>= fmap (checksumResult @mode) . getChecksumObject
    TnaChecksumVerify ref -> oidOf ref >>= getChecksumObject >>= checksumVerify
    TnaChecksumUpdate ref d z -> do
      oid <- oidOf ref
      v   <- evalExpr d
      obj <- getChecksumObject oid
      checksumUpdate v z obj
    -- T4-C subtract_all_and_deposit(out residual): deposit the running checksum
    -- into @residual@ and mark this instance an auto-subtract sink, so every field
    -- extracted after the call is subtracted from the accumulator (the residual is
    -- refreshed each time). The coupling rides the post-extract hook injected by
    -- 'driveTna'; the parser extract path is untouched.
    TnaChecksumSubtractAllAndDeposit ref residualE -> do
      oid    <- oidOf ref
      obj    <- getChecksumObject oid
      target <- checksumDepositTarget residualE
      let obj' = obj { csumDeposit = Just target }
      putChecksumObject oid obj'
      writeChecksumDeposit target (checksumResult @mode obj')
      mrgReturn VVoid
    -- Hash<W>(algo).get(data): shared CRC/checksum kernel, fit to W (uninterpreted
    -- in symbolic mode). The shared hash kernel T2-A/T5-C member-hashing consume.
    TnaHashGet algo w dataE -> do
      bits <- hashBitsByAlgo algo =<< evalExpr dataE
      let w' = fromIntegral w
          nw = someBVWidth bits
          fit | nw == w'  = bits
              | nw >  w'  = bvSelect 0 w' bits
              | otherwise = bvZext w' bits
      mrgReturn (VBits (toSym True) fit)

    -- Random<W>.get(): uniform draw = fresh DEFINED symbolic W-bit value.
    TnaRandomGet w ->
      freshDefinedValueFromType @mode (\n -> toIdent <$> freshString n)
                                "tna.random" (TBits w)
    TnaParserCounterSet{}    -> defer "T6" "ParserCounter.set"
    TnaParserCounterSet8{}   -> defer "T6" "ParserCounter.set/5"
    TnaParserCounterIsZero{} -> defer "T6" "ParserCounter.is_zero"
    TnaParserCounterIsNeg{}  -> defer "T6" "ParserCounter.is_negative"
    TnaParserCounterIncr{}   -> defer "T6" "ParserCounter.increment"
    TnaParserCounterDecr{}   -> defer "T6" "ParserCounter.decrement"
    TnaParserPrioritySet{}   -> defer "T6" "ParserPriority.set"
    -- T3-D MathUnit.execute(x): an uninterpreted function of the input, keyed by
    -- the instance (its configured interpolation table) — the settled sound
    -- over-approximation, NOT the faithful fixed-point interpolation. Symbolic: a
    -- fixed UF symbol applied to x, fit to the result width. Concrete: the
    -- interpolation is not modeled, so fail loud rather than fake a value.
    TnaMathExecute ref xE w -> do
      oid <- oidOf ref
      xb  <- tnaBits =<< evalExpr xE
      U.withMode @mode
        (interpError "Tofino MathUnit.execute: fixed-point interpolation not modeled (symbolic-only over-approximation)")
        (let f = ssym (toIdent ("tna.mathunit." ++ show oid)) :: SymInteger -~> SymInteger
         in mrgReturn (VBits (toSym True) (intToSomeBV @mode w (f # someBVToInteger @mode xb))))

    -- T3-E RegisterParam.read(): the control-plane-configured constant of type T,
    -- one per instance. A defined value keyed deterministically by the object id,
    -- so every read returns the same value (symbolic: one fixed per-instance
    -- symbol; concrete: the defined default, no register-param config input wired).
    TnaRegisterParamRead ref ty -> do
      oid <- oidOf ref
      freshDefinedValueFromType @mode
        (\n -> pure (toIdent ("tna.regparam." ++ show oid ++ "." ++ n)))
        "tna.regparam" ty
    TnaMirrorEmit{}          -> defer "T2" "Mirror.emit"
    TnaResubmitEmit{}        -> defer "T2" "Resubmit.emit"
    -- max/min<T>(a,b): pick by the value's own P4 ordering.
    TnaMax a b -> tnaPick P4.GEQ a b
    TnaMin a b -> tnaPick P4.LEQ a b

    -- funnel_shift_right(out dst, s1, s2, amt): dst = (s1 ++ s2) >> amt, low width(T).
    TnaFunnelShiftRight dstE s1E s2E amt -> do
      b1 <- tnaBits =<< evalExpr s1E
      b2 <- tnaBits =<< evalExpr s2E
      let w  = someBVWidth b1
          lo = bvSelect (fromIntegral amt) w (bvConcat b1 b2)
      assignLValue dstE (VBits (toSym True) lo)
      mrgReturn VVoid

    -- sizeInBits / sizeInBytes(x): serialized width of the value.
    TnaSizeInBits  x -> tnaSize id          =<< evalExpr x
    TnaSizeInBytes x -> tnaSize (`div` 8)   =<< evalExpr x

    -- PHV field-level validity → folded into T8 (not header validity). Loud.
    TnaInvalidate{}         -> defer "T8" "invalidate"
    TnaIsValidated{}        -> defer "T8" "is_validated"

    -- port_metadata_unpack<T>(pkt): read T from the front of the phase-0 region
    -- (prepended ahead of the packet by the driver), then consume the FULL
    -- PORT_METADATA_SIZE region so subsequent extracts stay aligned. bf-p4c lowers
    -- this to @pkt.extract<T>@ against a separate phase-0 buffer; in our flat-wire
    -- model the region is inline, so we advance the whole region width here.
    TnaPortMetadataUnpack vt -> do
      sc  <- currentStaticEnv @mode
      pms <- maybe (interpError "Tofino port_metadata_unpack: the arch model carries no PORT_METADATA_SIZE")
                   mrgReturn (asPortMetadataSize (tmArch (scTarget sc)))
      shape <- defaultValueFromType @mode "port_metadata_unpack" vt
      ok    <- canRead @mode (fromIntegral pms)
      U.mrgIf @mode ok
        (do v <- readPacketValueWithVarbit_ @mode Nothing shape
            cursorAdd @mode (fromIntegral pms)
            mrgReturn v)
        (interpError "Tofino port_metadata_unpack: phase-0 region absent (driver prepend invariant violated)")
    where
      defer :: String -> String -> EvalI mode (Value mode)
      defer slice n = interpError ("Tofino " ++ n ++ ": not yet implemented (slice " ++ slice ++ ")")
      -- Resolve a receiver reference to its per-instance 'ObjectId' (the eval
      -- seam): a residual generative ref fails loud inside 'objectIdOf'.
      oidOf :: Ref -> EvalI mode ObjectId
      oidOf ref = do
        sc <- currentStaticEnv @mode
        mrgReturn (objectIdOf (scObjectGraph sc) ref)
      -- The T3-A bound-register schema id for a RegisterAction object (loud if a
      -- register-action node carries no binding — an invariant violation).
      boundRegisterOf :: ObjectId -> String -> EvalI mode StatefulSchemaId
      boundRegisterOf oid who = do
        sc <- currentStaticEnv @mode
        maybe (interpError ("Tofino " ++ who ++ ": no bound register for object " ++ show oid
                            ++ " (T3-A binding missing)"))
              mrgReturn
              (odBoundRegister =<< lookup oid (scObjectInits sc))
      -- The read-modify-write loop §execute defines: read lane -> stage value
      -- (inout) + rv (out) in scratch cells -> invoke @apply@ (§6.8 mutates them)
      -- -> write the mutated value back -> return rv.
      regActionRMW :: ObjectId -> StatefulSchemaId -> Value mode -> EvalI mode (Value mode)
      regActionRMW oid sid idxVal = do
        seed     <- eiName <$> lookupStatefulSchema @mode sid
        value    <- registerReadById @mode (Just loc) seed sid idxVal
        valueLoc <- allocScratchCell value
        rvLoc    <- allocScratchCell value     -- out param: bindParams defaults it, content overwritten on copy-out
        _        <- invokeAbstract oid "apply" [Right (LRef valueLoc []), Right (LRef rvLoc [])]
        value'   <- readLRef (LRef valueLoc [])
        registerWriteById @mode (Just loc) seed sid idxVal value'
        readLRef (LRef rvLoc [])
      -- Evaluate a predicate operand to its symbolic boolean.
      evalBoolArg :: Expr TnaExt -> EvalI mode (U.GetBool mode)
      evalBoolArg e = do
        v <- evalExpr e >>= demand
        case v of
          VBool _ b -> mrgReturn b
          _         -> interpError "Tofino RegisterAction.predicate: argument is not a bool"
      tnaBits :: Value mode -> EvalI mode (U.GetSomeWordN mode)
      tnaBits (VBits _ b) = mrgReturn b
      tnaBits _           = interpError "Tofino: expected a bit<W> value"
      tnaPick :: P4.BinaryOperation -> Expr TnaExt -> Expr TnaExt -> EvalI mode (Value mode)
      tnaPick op a b = do
        va  <- evalExpr a
        vb  <- evalExpr b
        cmp <- evalBinOp op va vb
        case cmp of
          VBool _ gb -> U.mrgIf @mode gb (mrgReturn va) (mrgReturn vb)
          _          -> interpError "Tofino max/min: comparison did not yield bool"
      tnaSize :: (Int -> Int) -> Value mode -> EvalI mode (Value mode)
      tnaSize f v = do
        mb <- serializeValueBV v
        let n = maybe 0 someBVWidth mb
        mrgReturn (VBits (toSym True) (bvOfWidth 32 (fromIntegral (f n))))

--------------------------------------------------------------------------------
-- The TNA device-model driver (ArchDriver) — slice B4a: PSA-shaped two pass,
-- single pipe, metadata-bus forwarding (ucast_egress_port + drop_ctl[0]).
--------------------------------------------------------------------------------

-- | Drive a single TNA @Pipeline(IngressParser, Ingress, IngressDeparser,
-- EgressParser, Egress, EgressDeparser)@. Ingress parses+processes+deparses; the
-- ingress-emitted packet is re-parsed by the egress pass; one output copy is
-- emitted to @ig_intr_md_for_tm.ucast_egress_port@, gated by ¬drop (bit 0 of the
-- ingress AND egress @drop_ctl@). The architecture-provided intrinsic-metadata
-- headers are marked valid before seeding. Multicast / mirror / resubmit
-- re-entry are later refinements; multi-pipe @Switch@ is deferred (loud).

-- | Resolve a @subtract_all_and_deposit@ residual l-value to its stable deposit
-- address: the root store 'Loc' plus a field-name path. A slice\/index path or
-- @_@ is rejected loud rather than silently dropped.
checksumDepositTarget :: forall x mode. (EvalArchExt x, EvalCStep mode)
                      => C.Expr x -> EvalI mode ChecksumDepositTarget
checksumDepositTarget e = resolveLValue e >>= \case
  LDiscard       -> interpError
    "Tofino Checksum.subtract_all_and_deposit: residual target is '_' (no l-value to deposit into)"
  LRef loc steps -> ChecksumDepositTarget . (,) loc <$> traverse stepName steps
  where
    stepName :: LStep mode -> EvalI mode String
    stepName (LField _ n) = pure n
    stepName _            = interpError
      "Tofino Checksum.subtract_all_and_deposit: residual must be a plain field path (slice/index unsupported)"

-- | Write a value to a checksum deposit target (rebuild the field path; the
-- 'CA.Location' on each step is only diagnostic, so a synthetic one suffices).
writeChecksumDeposit :: forall mode. EvalCStep mode
                     => ChecksumDepositTarget -> Value mode -> EvalI mode ()
writeChecksumDeposit (ChecksumDepositTarget (loc, names)) =
  writeLRef (LRef loc (map (LField (initialPos "<checksum-deposit>")) names) :: LRef mode)

-- | The post-extract hook ('scAfterExtract') for active checksum deposit sinks:
-- subtract the just-extracted field from every active sink's accumulator and
-- refresh its deposited residual. A no-op when no sink is active (the common
-- case: nothing sets 'csumDeposit' until @subtract_all_and_deposit@ is called).
afterExtractAutoSubtract :: forall mode. EvalCStep mode
                         => Value mode -> EvalI mode ()
afterExtractAutoSubtract extracted = do
  cfg <- get
  sequence_
    [ do obj' <- checksumSubtract extracted obj
         putChecksumObject oid obj'
         writeChecksumDeposit target (checksumResult @mode obj')
    | (oid, LocalChecksum obj) <- unLocalExternState (rtLocalExternState cfg)
    , Just target <- [csumDeposit obj] ]

driveTna :: forall mode. EvalCStep mode
         => [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
driveTna stages emitBounds = case leaves stages of
  [igPrsr, ig, igDprsr, egPrsr, eg, egDprsr] -> localEvalContext withAutoSubtract $ do
    wIngress <- emitBoundOf igDprsr
    wEgress  <- emitBoundOf egDprsr
    -- Ingress provisioning. ingress_intrinsic_metadata_t (64b) + the phase-0
    -- port-metadata region are PREPENDED to the wire and EXTRACTED by the program's
    -- parser (the faithful TofinoIngressParser shape); the parser→writeBus plumbing
    -- then carries the extracted header to the control. We seed the bus only to
    -- BUILD the prefix (its FieldFills synthesize ingress_port etc.); the parser
    -- overwrites it on extract. The control-side buses (from_parser / for_tm /
    -- for_deparser) are never on the wire and are seeded as bus cells.
    setBusValid busIgMd
    seedBus busIgMd
    pms   <- portMetadataSize
    igPfx <- intrinsicBV busIgMd
    prependBits (bvConcat igPfx (bvOfWidth pms 0))
    mapM_ seedBus [ busIgFromPrsr, busIgForTm, busIgForDprsr ]
    _ <- runStage igPrsr
    _ <- runStage ig
    seedDeparseBuffer wIngress
    _ <- runStage igDprsr
    epIngress   <- getEmitted
    postIngress <- get
    portBV    <- busFieldBV busIgForTm    "ucast_egress_port"
    igDropCtl <- busFieldBV busIgForDprsr "drop_ctl"
    mgA       <- busFieldBV busIgForTm    "mcast_grp_a"
    mgB       <- busFieldBV busIgForTm    "mcast_grp_b"
    l1Excl    <- busFieldBV busIgForTm    "level1_exclusion_id"
    l2Excl    <- busFieldBV busIgForTm    "level2_exclusion_id"
    repl      <- cpiReplication <$> currentControlPlaneInput @mode
    -- One egress pass per replica. Reset to the post-ingress base so copies are
    -- independent, re-parse the ingress-emitted bytes with egress_intrinsic_metadata_t
    -- prepended (egress_port + per-replica egress_rid/egress_rid_first for this copy;
    -- no phase-0 at egress), run egress, and build the OutCopy gated by the caller's
    -- forwarding guard ∧ ¬egress-drop (drop_ctl[0]). @repInfo@ is @Just (rid, first)@
    -- for a replicated copy (sets egress_rid + egress_rid_first, ocInstance = rid) and
    -- 'Nothing' for unicast (no egress_rid, ocInstance = 'Nothing').
    let igNotDrop = symNot (droppedBy igDropCtl)
        runEgress :: U.GetBool mode -> U.GetSomeWordN mode -> PacketPath
                  -> Maybe (Integer, Bool) -> EvalI mode [OutCopy mode]
        runEgress present egPort path repInfo
          | staticallyDead present = mrgReturn []
          | otherwise = do
              put postIngress
              mrgModify' @mode (\c -> c { rtPacket = packetOf epIngress })
              setBusValid busEgMd
              seedBus busEgMd
              setBusField busEgMd "egress_port" (VBits (toSym True) egPort)
              case repInfo of
                Just (rid, first) -> do
                  setBusField busEgMd "egress_rid"
                    (VBits (toSym True) (bvOfWidth 16 rid))
                  setBusField busEgMd "egress_rid_first"
                    (VBits (toSym True) (bvOfWidth 1 (if first then 1 else 0)))
                Nothing -> mrgReturn ()
              egPfx <- intrinsicBV busEgMd
              prependBits egPfx
              mapM_ seedBus [ busEgFromPrsr, busEgForDprsr, busEgForOport ]
              _ <- runStage egPrsr
              _ <- runStage eg
              seedDeparseBuffer wEgress
              _ <- runStage egDprsr
              epEgress  <- getEmitted
              egDropCtl <- busFieldBV busEgForDprsr "drop_ctl"
              mrgReturn [ OutCopy (present .&& symNot (droppedBy egDropCtl))
                                  (Just egPort) epEgress path
                                  ((\(rid, _) -> bvOfWidth 16 rid) <$> repInfo) Nothing ]
        -- Unicast: forwarded to ucast_egress_port when no multicast group is
        -- selected (mcast_grp_a = mcast_grp_b = 0) and not ingress-dropped.
        noMcast = someBVEqInt @mode mgA 0 .&& someBVEqInt @mode mgB 0
        -- PRE multicast fan-out: a config-fixed slot per (group, replica) over
        -- replMcastGroups (static unfold, merge-law safe). A replica is live when
        -- either group selector (mcast_grp_a/b) names its group AND it survives
        -- two-level exclusion pruning (its node's l1/l2 exclusion id ≠ the packet's
        -- level1/2_exclusion_id). egress_rid carries the replica rid; egress_rid_first
        -- marks the first copy of each rid across the fan-out.
        mcPairs = [ (gid, r) | (gid, reps) <- replMcastGroups repl, r <- reps ]
        firsts  = let go _ [] = []
                      go seen ((_, r) : xs) = (repRid r `notElem` seen) : go (repRid r : seen) xs
                  in go ([] :: [Integer]) mcPairs
        mcGuard gid r =
          foldl (.&&)
            (igNotDrop .&& (someBVEqInt @mode mgA gid .|| someBVEqInt @mode mgB gid))
            (  [ symNot (someBVEqInt @mode l1Excl x) | Just x <- [repL1Excl r] ]
            ++ [ symNot (someBVEqInt @mode l2Excl x) | Just x <- [repL2Excl r] ] )
    uni <- runEgress (igNotDrop .&& noMcast) portBV PNormalUnicast Nothing
    mcs <- sequence
             [ runEgress (mcGuard gid r) (bvOfWidth 9 (repPort r)) PNormalMulticast
                         (Just (repRid r, first))
             | ((gid, r), first) <- zip mcPairs firsts ]
    mrgReturn (uni ++ concat mcs)
  _ -> interpError
    "ArchDriver TnaExt: expected a single Pipeline(ingress_parser, ingress, \
    \ingress_deparser, egress_parser, egress, egress_deparser) - multi-pipe \
    \Switch / MultiParserSwitch is not yet supported"
  where
    -- T4-C: install the post-extract auto-subtract hook for the whole pipeline,
    -- so a @subtract_all_and_deposit@ sink created in a parser subtracts every
    -- subsequently-extracted field. Cheap no-op until a sink is active.
    withAutoSubtract :: EvalContext mode -> EvalContext mode
    withAutoSubtract ec =
      ec { ecStatic = (ecStatic ec) { scAfterExtract = Just afterExtractAutoSubtract } }

    -- The TNA intrinsic-metadata buses (struct + header type names).
    busIgMd, busIgFromPrsr, busIgForTm, busIgForDprsr :: String
    busIgMd       = "ingress_intrinsic_metadata_t"
    busIgFromPrsr = "ingress_intrinsic_metadata_from_parser_t"
    busIgForTm    = "ingress_intrinsic_metadata_for_tm_t"
    busIgForDprsr = "ingress_intrinsic_metadata_for_deparser_t"
    busEgMd, busEgFromPrsr, busEgForDprsr, busEgForOport :: String
    busEgMd       = "egress_intrinsic_metadata_t"
    busEgFromPrsr = "egress_intrinsic_metadata_from_parser_t"
    busEgForDprsr = "egress_intrinsic_metadata_for_deparser_t"
    busEgForOport = "egress_intrinsic_metadata_for_output_port_t"

    -- drop iff bit 0 of a @drop_ctl@ field is set (the unicast/multicast/resubmit
    -- disable bit; 'DropByCtlBit'). Default @drop_ctl@ = 0 ⇒ forward.
    droppedBy :: U.GetSomeWordN mode -> U.GetBool mode
    droppedBy ctl = symNot (someBVEqInt @mode (ctl .&. bvOfWidth (someBVWidth ctl) 1) 0)

    -- Seed one intrinsic-metadata bus from the arch model's schema.
    seedBus :: String -> EvalI mode ()
    seedBus bus = do
      sc <- currentStaticEnv @mode
      case [ mbFields b | b <- asMetaSchema (tmArch (scTarget sc)), mbStruct b == bus ] of
        (fs : _) -> seedMetaFields bus fs
        []       -> interpError ("ArchDriver TnaExt: " ++ bus ++ " schema missing from the arch model")

    -- The arch's phase-0 / port-metadata region width in bits.
    portMetadataSize :: EvalI mode Int
    portMetadataSize = do
      sc <- currentStaticEnv @mode
      maybe (interpError "ArchDriver TnaExt: the TNA arch model carries no PORT_METADATA_SIZE")
            mrgReturn (asPortMetadataSize (tmArch (scTarget sc)))

    -- Serialize a seeded intrinsic-metadata bus header to its wire bits.
    intrinsicBV :: String -> EvalI mode (U.GetSomeWordN mode)
    intrinsicBV bus = do
      v <- readVarCell bus
      mb <- serializeValueBV v
      maybe (interpError ("ArchDriver TnaExt: " ++ bus ++ " serialized to zero width")) mrgReturn mb

    -- Prepend bits ahead of the packet (MSB-first ⇒ read first); cursor stays put
    -- (0 at parse entry), wire length grows by the prefix width.
    prependBits :: U.GetSomeWordN mode -> EvalI mode ()
    prependBits prefix = mrgModify' @mode $ \c ->
      let pkt = rtPacket c
      in c { rtPacket = pkt { bits    = bvConcat prefix (bits pkt)
                            , wireLen = wireLen pkt + fromIntegral (someBVWidth prefix) } }

    -- The egress-re-parsed packet: emitted headers followed by the unparsed tail.
    packetOf :: EmittedPacket mode -> Packet mode
    packetOf = emittedPacketCursor

    emitBoundOf :: StageNode -> EvalI mode Int
    emitBoundOf st = maybe (interpError ("ArchDriver TnaExt: no deparser emit bound for stage '"
                                         ++ stageName st ++ "'"))
                           mrgReturn (lookup (stageName st) emitBounds)
    stageName :: StageNode -> String
    stageName (StageBlock _ fqn _) = renderFQN fqn
    stageName (StagePackage _ _)   = error "ArchDriver TnaExt: a package has no stage name"
    stageName (StageExtern _ _)    = error "ArchDriver TnaExt: an extern has no stage name"

    leaves :: [StageNode] -> [StageNode]
    leaves []                      = []
    leaves (b@StageBlock{}    : r) = b : leaves r
    leaves (StagePackage _ cs : r) = leaves cs ++ leaves r
    leaves (StageExtern{}     : r) = leaves r

instance ArchDriver TnaExt where
  adDrivePipeline _ = driveTna

