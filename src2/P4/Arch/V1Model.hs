{-# LANGUAGE DeriveDataTypeable #-}
-- | DRAFT (phase 1, exemplar). Intended home: src/P4/P4semantics/Core/Arch/V1Model.hs.
--
-- The v1model.p4 extern grammar as a typed language. The full v1model language
-- is @type V1Expr = Core.Expr V1Ext@ — Core (core.p4 + builtins) plus these
-- nodes, reached through Core's 'Core.EArch' hole. Children are @Core.Expr V1Ext@,
-- so the whole tree stays in one language.
--
-- Other arches mirror this shape: PsaExt (send_to_port/multicast/.../Register),
-- TofinoExt (Mirror.emit/Resubmit.emit/Hash.get/Register/Counter/Checksum),
-- PnaExt (subset). UBPF/XDP/EBPF have empty extensions today (use Void).
module Arch.V1Model (V1Ext(..), CloneKind(..), V1Expr) where

import qualified Core as C
import Core (Expr)
import Core (MatchKind(..), renderFQN)
import Foundation.Type (VType(..), ExprTy(..), P4Error(AssertFailed), InterpError(AssumptionViolated))
import qualified Surface.Ast as P4
import Elaborate (ArchElab(..), ResolvedExtern(..), TypeError(..), Elab, gateChecksumData)
import Elaborate.Stateful
  ( elabRegisterFromArgs, elabCounterEnumStyle, elabMeterEnumStyle
  , elabDirectCounterEnumStyle, elabDirectMeterEnumStyle )
import Control.Monad.Except (throwError)
import Eval (EvalArchExt(..), evalExpr, assignLValue, readVarCell)
import Arch.Model (ArchDriver(..), StageNode(..), runStage, setBusField, busFieldBV, seedDeparseBuffer, getEmitted, bvOfWidth, seedMetaFields, staticallyDead, snapshotByIndex, restorePreserved, recordParserError)
import Foundation.Stateful (CounterRepr(..), MeterMode(..))
import Runtime.Fresh (valueToCompileTimeInteger)
import Runtime.Context (currentControlPlaneInput, currentStaticEnv)
import Runtime.Value.Conversion
  ( someBVEqInt, vBitsToSymInteger, serializeValueBV, serializeValueBitsWithError
  , serializedBitsToBytes, someBVToInteger, intToSomeBV, toBoolCondition )
import Runtime.Ops (toIdent, someBVWidth)
import Runtime.Packet (emittedPacketCursor)
import Runtime.Checksum (applyHashRange, hashBitsByAlgo)

import Data.Functor.Identity (Identity(..))
import Data.Proxy (Proxy(..))
import Data.Data (Data)
import Grisette (bv, con, toSym, mrgReturn, mrgSingle, SymWordN, SomeBV(..), SymInteger, ssym, (#), type (-~>), (.&&), (.||), symNot)
import GHC.TypeNats (KnownNat, natVal, type (<=))
import qualified Grisette.Unified as U
import Runtime.Value (Value(..), Packet(..), EmittedPacket(..), OutCopy(..), PacketPath(..))
import Runtime.Monad (mrgModify', emitLog, get, put, localEvalContext, askEvalContext, throwRealError)
import Runtime.Env
  ( EvalCStep, interpError, EvalI, rtArchState, EvalContext, RuntimeState, rtPacket
  , cpiReplication, replMcastGroups, replMirrorSessions, Replica(..), MirrorSession(..), ecSymbolNamespace
  , ecRunConfig, rcRecircBound, rtPersistentState, scTarget, ecTime )
import Runtime.Target (asMetaSchema, tmArch, MetaBus(..), MetaField(..), FieldFill(..))
import qualified Runtime.ArchState as AS

type V1Expr = Expr V1Ext

--------------------------------------------------------------------------------
-- standard_metadata_t struct definition
--------------------------------------------------------------------------------

-- | clone variants collapse to a kind + session; the optional field-list is retained.
data CloneKind = CloneI2E | CloneE2E
  deriving (Eq, Show, Data)

data V1Ext
  -- Forwarding / recirculation (record intent in ArchState) ---------------------
  = V1MarkToDrop !(Expr V1Ext)                       -- ^ mark_to_drop(standard_metadata): write the named l-value
  | V1MarkToDropImpl                                 -- ^ mark_to_drop(): deprecated 0-arg; write the implicit standard_metadata bus
  | V1Clone      !CloneKind !(Expr V1Ext) !(Maybe (Expr V1Ext))
                                                     -- ^ clone/clone3/clone_preserving_field_list: session, optional field-list
  | V1Resubmit    !(Expr V1Ext)                      -- ^ resubmit_preserving_field_list(field_list)
  | V1Recirculate !(Expr V1Ext)                      -- ^ recirculate_preserving_field_list(field_list)

  -- Hash / checksum (algo evaluates to a HashAlgorithm enum via Core.EEnum) ------
  | V1Hash           !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext)
                                                     -- ^ hash(out result, algo, base, data, max)
  | V1UpdateChecksum !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext)
                                                     -- ^ update_checksum: cond, data, checksum, algo
  | V1VerifyChecksum !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext)
                                                     -- ^ verify_checksum: cond, data, checksum, algo

  -- Misc externs ----------------------------------------------------------------
  | V1Digest !(Expr V1Ext)                           -- ^ digest(receiver, data): data
  | V1Random !(Expr V1Ext) !(Expr V1Ext) !(Expr V1Ext)  -- ^ random(out result, lo, hi)
  | V1LogMsg !String ![Expr V1Ext]                   -- ^ log_msg("fmt"{, data})
  | V1Assert !(Expr V1Ext)                           -- ^ assert(check): P4-level AssertFailed if check is false
  deriving (Eq, Show, Data)


--------------------------------------------------------------------------------
-- Elaboration of v1model free-function externs
--------------------------------------------------------------------------------

-- | Lifts the string cases of @amExternCall@ for v1model into typed nodes. All
-- v1model externs are free functions (no object methods — register/counter/meter
-- go through the shared State path), so 'elabMethod' is always 'Nothing'.
instance ArchElab V1Ext where
  archExtern re = case (reMethod re, reArgs re) of
    ("mark_to_drop", [m])             -> Just (pure (V1MarkToDrop m))
    ("mark_to_drop", [])              -> Just (pure V1MarkToDropImpl)
    ("clone",        [typ, sess])     -> Just (clone re typ sess Nothing)
    ("clone3",       [typ, sess, fl]) -> Just (clone re typ sess (Just fl))
    ("clone_preserving_field_list", [typ, sess, fl]) -> Just (clone re typ sess (Just fl))
    ("resubmit_preserving_field_list",   [fl]) -> Just (pure (V1Resubmit fl))
    ("recirculate_preserving_field_list", [fl]) -> Just (pure (V1Recirculate fl))
    ("hash", [out, algo, base, dat, mx]) ->
      Just (do dat' <- gateChecksumData dat; pure (V1Hash out algo base dat' mx))
    ("update_checksum", [c, d, ck, a]) ->
      Just (do d' <- gateChecksumData d; pure (V1UpdateChecksum c d' ck a))
    ("update_checksum_with_payload", _) ->
      Just (throwError (NotYetImplemented "update_checksum_with_payload is unsupported" (reLoc re)))
    ("verify_checksum", [c, d, ck, a]) ->
      Just (do d' <- gateChecksumData d; pure (V1VerifyChecksum c d' ck a))
    ("verify_checksum_with_payload", _) ->
      Just (throwError (NotYetImplemented "verify_checksum_with_payload is unsupported" (reLoc re)))
    ("digest", [_recv, d])    -> Just (pure (V1Digest d))
    ("random", [out, lo, hi]) -> Just (pure (V1Random out lo hi))
    ("log_msg", fmtE : rest) | Just s <- litString fmtE -> Just (pure (V1LogMsg s rest))
    ("log_msg", _) ->
      Just (throwError (NotYetImplemented "log_msg format must be a string literal" (reLoc re)))
    ("assert", [c]) -> Just (pure (V1Assert c))
    _ -> Nothing
  archNativeSelectRange _ = False

  -- v1model's stateful externs: @register<T>@ (1-arg, no @initial_value@
  -- overload), @counter@ / @direct_counter@ keyed by @CounterType@, @meter@ /
  -- @direct_meter@ keyed by @MeterType@. Enum members are lowercase, matching
  -- @v1model.p4@'s declarations (cf. wave 2 of the extern-instance refactor).
  elabStatefulExtern _ ets sc inst@(P4.Instantiation _ tref _ _ _) =
    case P4.locVal tref of
      P4.TypeName (P4.NameRef _ n)            -> dispatch n
      P4.SpecializedType (P4.NameRef _ n) _   -> dispatch n
      _                                       -> Nothing
    where
      dispatch = \case
        "register"       -> Just (elabRegisterFromArgs           ets sc inst)
        "counter"        -> Just (elabCounterEnumStyle       v1Counter ets sc inst)
        "direct_counter" -> Just (elabDirectCounterEnumStyle v1Counter inst)
        "meter"          -> Just (elabMeterEnumStyle         v1Meter   ets sc inst)
        "direct_meter"   -> Just (elabDirectMeterEnumStyle   v1Meter   inst)
        _                -> Nothing
      v1Counter = [("packets", Packets), ("bytes", Bytes), ("packets_and_bytes", PacketsAndBytes)]
      v1Meter   = [("packets", MeterPackets), ("bytes", MeterBytes)]
  elabStatefulExtern _ _ _ _ = Nothing

-- | @clone@/@clone3@/@clone_preserving_field_list@: the clone-type argument must
-- be a @CloneType@ enum literal (I2E/E2E). Anything else (e.g. a variable) needs
-- evaluation we do not perform here, so it fails loudly rather than defaulting.
-- The optional field-list argument is retained on the node.
clone :: ResolvedExtern V1Ext -> Expr V1Ext -> Expr V1Ext -> Maybe (Expr V1Ext) -> Elab V1Ext
clone re typ sess mfl = (\k -> V1Clone k sess mfl) <$> cloneKind (reLoc re) typ

cloneKind :: P4.Location -> Expr V1Ext -> Elab CloneKind
cloneKind _   (C.Expr _ (C.EEnum _ "I2E" _)) = pure CloneI2E
cloneKind _   (C.Expr _ (C.EEnum _ "E2E" _)) = pure CloneE2E
cloneKind loc _ = throwError (NotYetImplemented "clone type must be a CloneType.I2E/E2E enum literal" loc)

-- | The format argument of @log_msg@ is a string literal.
litString :: Expr V1Ext -> Maybe String
litString (C.Expr _ (C.ELit (C.LString s))) = Just s
litString _ = Nothing

--------------------------------------------------------------------------------
-- Evaluation of v1model externs (eval-side mirror of the ArchElab instance)
--------------------------------------------------------------------------------

-- | Dispatch a typed v1model extern node in the real runtime — the typed
-- successor of @ArchModel.amExternCall@'s string match for v1model. Where the
-- AST handler threaded @ArchState@ explicitly (returning @(Value, ArchState)@,
-- which the dispatcher installed), Core mutates 'rtArchState' in the monad
-- directly, and out-parameters are written through 'assignLValue'.
instance EvalArchExt V1Ext where
  evalArchExt :: forall mode. EvalCStep mode
              => P4.Location -> V1Ext -> EvalI mode (Value mode)
  evalArchExt loc ext = case ext of

    -- mark_to_drop(standard_metadata): egress_spec := DROP_PORT (511), mcast_grp := 0.
    V1MarkToDrop m -> do
      cur <- evalExpr m
      case cur of
        VStruct fields ->
          case filter (`notElem` map fst fields) ["egress_spec", "mcast_grp"] of
            [] -> do
              let markDropField (fn, v) = case fn of
                    "egress_spec" -> (fn, VBits (toSym True) (bv 9 (511 :: Integer)))
                    "mcast_grp"   -> (fn, VBits (toSym True) (bv 16 (0 :: Integer)))
                    _             -> (fn, v)
              assignLValue m (VStruct (map markDropField fields))
              mrgReturn VVoid
            missing -> interpError ("mark_to_drop: standard_metadata missing field(s) " ++ show missing)
        _ -> interpError "mark_to_drop: argument is not a struct"

    -- mark_to_drop() (deprecated 0-arg form): same effect on the implicit
    -- standard_metadata bus (egress_spec := DROP_PORT 511, mcast_grp := 0).
    V1MarkToDropImpl -> do
      setBusField "standard_metadata_t" "egress_spec" (VBits (toSym True) (bv 9 (511 :: Integer)))
      setBusField "standard_metadata_t" "mcast_grp"   (VBits (toSym True) (bv 16 (0 :: Integer)))
      mrgReturn VVoid

    -- clone/clone3/clone_preserving_field_list: record clone intent in ArchState.
    -- The field-list is discarded (ciFieldIndex = Nothing), matching the AST.
    V1Clone kind sessE mfl -> do
      sessVal <- evalExpr sessE
      idx <- traverse (\fl -> valueToCompileTimeInteger =<< evalExpr fl) mfl
      let ct = case kind of CloneI2E -> AS.CloneI2E; CloneE2E -> AS.CloneE2E
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asClone = AS.CloneInfo (toSym True) ct sessVal idx } })
      mrgReturn VVoid

    -- resubmit/recirculate_preserving_field_list(index): record intent + the
    -- compile-time field-list index (last-call-wins; preserved set resolved from
    -- @field_list(index) annotations at the boundary).
    V1Resubmit fl -> do
      idx <- valueToCompileTimeInteger =<< evalExpr fl
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asResubmit = (toSym True, Just idx) } })
      mrgReturn VVoid
    V1Recirculate fl -> do
      idx <- valueToCompileTimeInteger =<< evalExpr fl
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asRecirculate = (toSym True, Just idx) } })
      mrgReturn VVoid

    -- digest(receiver, data): record the digest data in ArchState.
    V1Digest d -> do
      dataVal <- evalExpr d
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asDigest = Just dataVal } })
      mrgReturn VVoid

    -- random(out result, lo, hi): nondeterministic draw in [lo, hi]. Returning a
    -- fixed bound fakes the nondeterminism, so this is not yet modeled.
    V1Random _out _lo _hi -> interpError "v1model random: not yet implemented"

    -- log_msg("fmt"{, data}): emit a log diagnostic.
    V1LogMsg fmt rest -> do
      payload <- case rest of
        []  -> mrgReturn Nothing
        [p] -> Just <$> evalExpr p
        _   -> interpError "log_msg: expected at most one data argument"
      let msgData = U.withMode @mode (Identity fmt) (mrgSingle fmt)
      emitLog @mode @(EvalContext mode) @(RuntimeState mode) (Just loc) msgData payload
      mrgReturn VVoid

    -- assert(check): no-op when true; a P4-level AssertFailed when false.
    V1Assert condE -> do
      c <- toBoolCondition @mode =<< evalExpr condE
      U.mrgIf @mode c (mrgReturn VVoid) (throwRealError (Left AssertFailed))

    V1Hash out algoE baseE datE maxE -> do
      base <- evalExpr baseE
      mx   <- evalExpr maxE
      outW <- case C.exprValType out of
                Just (TBits w) -> mrgReturn w
                _ -> interpError "v1model hash: out parameter must be a bit<W> lvalue"
      res  <- v1ComputeHash outW algoE datE base mx
      assignLValue out res
      mrgReturn VVoid

    V1UpdateChecksum condE datE ckE algoE -> do
      c <- toBoolCondition @mode =<< evalExpr condE
      U.mrgIf @mode c
        (do bits  <- v1HashBits algoE datE
            ckVal <- evalExpr ckE
            ckW   <- case ckVal of
                       VBits _ b -> mrgReturn (someBVWidth b)
                       _         -> interpError "update_checksum: checksum operand is not a bit<W> value"
            assignLValue ckE
              (VBits (toSym True)
                 (intToSomeBV @mode (fromIntegral ckW) (someBVToInteger @mode bits))))
        (mrgReturn ())
      mrgReturn VVoid

    V1VerifyChecksum condE datE ckE algoE -> do
      c <- toBoolCondition @mode =<< evalExpr condE
      U.mrgIf @mode c
        (do bits   <- v1HashBits algoE datE
            ckVal  <- evalExpr ckE
            actual <- case ckVal of
                        VBits _ b -> mrgReturn b
                        _         -> interpError "verify_checksum: checksum operand is not a bit<W> value"
            U.mrgIf @mode (symNot (bits U..== actual))
              (setBusField "standard_metadata_t" "checksum_error"
                 (VBits (toSym True) (bv 1 (1 :: Integer))))
              (mrgReturn ()))
        (mrgReturn ())
      mrgReturn VVoid

    where
      v1HashAlgorithmName :: Expr V1Ext -> Maybe String
      v1HashAlgorithmName (C.Expr _ (C.EEnum _ n _)) = Just n
      v1HashAlgorithmName _                          = Nothing

      -- | Raw per-algorithm hash/checksum bits over @data@ (no range
      -- arithmetic); shared by hash, update_checksum and verify_checksum. The
      -- dispatch lives in 'Runtime.Checksum.hashBitsByAlgo' (shared with PSA's
      -- @Hash@ / @Checksum@); here we only resolve the algorithm enum member.
      v1HashBits :: Expr V1Ext -> Expr V1Ext -> EvalI mode (U.GetSomeWordN mode)
      v1HashBits algoE datE = case v1HashAlgorithmName algoE of
        Just algo -> hashBitsByAlgo algo =<< evalExpr datE
        Nothing   -> interpError "hash: expected HashAlgorithm.<name> constant"

      v1ComputeHash :: Integer -> Expr V1Ext -> Expr V1Ext -> Value mode -> Value mode
                    -> EvalI mode (Value mode)
      v1ComputeHash resultWidth algoE datE base mx = do
        bits <- v1HashBits algoE datE
        applyHashRange @mode resultWidth bits base mx

--------------------------------------------------------------------------------
-- The v1model device-model driver (ArchDriver)
--------------------------------------------------------------------------------

-- | The v1model pipeline + instantiation driver. @standard_metadata_t@ is
-- declared in the v1model include (no prelude synthesis); the register-init
-- policy ('ZeroInit') and direct-counter site ('AtApply') are device facts in
-- the target model. Per-field /seeding/ reads the @standard_metadata_t@
-- 'MetaBus' from the arch model ('asMetaSchema') and interprets each field's
-- 'FieldFill' via the shared 'seedMetaFields' kernel.
instance ArchDriver V1Ext where
  -- v1model parser-outcome disposition (P4-16 §"The Parser abstract machine",
  -- choice (b)): a rejected packet is passed to the next block with the parser
  -- error recorded in @standard_metadata.parser_error@ (never dropped at the
  -- architecture level — the program decides). 'rtParserError' is the neutral
  -- @ParserModel.parseError@ (Nothing ⇒ accept ⇒ @error.NoError@).
  adParserDisposition :: forall mode. EvalCStep mode => Proxy V1Ext -> P4.Name -> EvalI mode ()
  adParserDisposition _ = recordParserError

  -- The v1model packet-management schedule (Increments I1–I4): a bounded re-entry
  -- driver over parser→verifyChecksum→ingress, then clone (I2E independent),
  -- resubmit XOR drop/unicast/multicast fan-out, with per-egress-run E2E clone and
  -- recirculate. Realized as the agreed L1+B design (Part D of
  -- drivepipeline-agreed-vs-impl.md): every re-entry alternative is ALWAYS
  -- descended (so the 'OutCopy' vector has path-invariant length → single ORG
  -- normal form, stable through recirculate), and the symbolic forwarding decision
  -- rides a 'present' guard threaded into each slot's 'ocPresent' and into
  -- 'runGuarded' (= 'mrgIf present act (pure ())'), which path-qualifies the
  -- threaded side effects (state, ExceptT, Warnings/Logs). Lists are built
  -- deterministically with '++'; there is no 'mrgIf' over [OutCopy].
  -- Recirculate / resubmit / E2E-clone re-entry shares one depth cap
  -- ('rcRecircBound'); exceeding it is a loud error, gated by 'present' so only the
  -- path that actually reaches the bound aborts. A re-entered packet is reset to the
  -- pre-ingress baseline ('orig'); fields tagged '@field_list(idx)' for the matching
  -- '*_preserving_field_list(idx)' call are then restored ('restorePreserved'). An
  -- E2E clone instead carries the end-of-egress headers but resets standard_metadata
  -- and user metadata to the start-of-packet baseline (clone semantics), restoring
  -- only the preserved field list. Registers (persistent state) persist across all
  -- re-entries.
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy V1Ext -> [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
  adDrivePipeline _ stages emitBounds =
    case leaves stages of
      [parserB, vcB, ingB, egB, ckB, depB] -> do
        w <- maybe (interpError ("ArchDriver V1Ext: no deparser emit bound for stage '"
                                 ++ stageName depB ++ "'"))
                   mrgReturn (lookup (stageName depB) emitBounds)
        cap  <- (rcRecircBound . ecRunConfig) <$> askEvalContext @mode
        -- v1model input seeding: the generic bus binding (Driver.drivePipeline)
        -- leaves standard_metadata fully undefined; seed the architecture's input
        -- fields here, before snapshotting 'orig', so re-entry's 'reentryReset'
        -- (which restores 'orig') carries the seeded inputs.
        seedStdInput
        orig <- get
        -- E2E-clone fresh baseline: a clone receives fresh standard_metadata and
        -- user metadata (the start-of-packet 'orig' values), preserving only the
        -- '@field_list' it names. The user-metadata bus is the v1model control's
        -- metadata parameter — positionally, the non-'standard_metadata_t' struct
        -- param after the headers param (deferred: a more semantic role lookup off
        -- the package/parser type variables 'Parser<H, M>(...)').
        let egParams = case egB of { StageBlock _ _ ps -> ps; StagePackage _ _ -> []; StageExtern _ _ -> [] }
        metaBus <- case [ tn | C.CParam _ (TVal (TStruct tn _)) _ _ <- egParams, tn /= "standard_metadata_t" ] of
                     (_headers : meta : _) -> mrgReturn meta
                     _ -> interpError "ArchDriver V1Ext: cannot identify the user-metadata bus from the egress control signature"
        metaFresh <- readVarCell metaBus
        stdFresh  <- readVarCell "standard_metadata_t"
        let cloneFreshReset = AS.PreservedMeta Nothing
              [ ((metaBus, []), metaFresh), (("standard_metadata_t", []), stdFresh) ]
        let
          -- Full pipeline pass from the parser (initial / resubmit / recirculate),
          -- ALWAYS descended; the symbolic decision rides 'present'. Clone I2E is
          -- independent of the resubmit-vs-forward choice; resubmit (re-enter parser
          -- with the original packet) and normal forwarding are mutually-exclusive
          -- guards on the SAME fixed vector (both subtrees descended).
          drive :: Int -> Packet mode -> Integer -> U.GetBool mode -> AS.PreservedMeta mode -> EvalI mode [OutCopy mode]
          drive depth pkt itype present pmeta
            -- Statically-dead re-entry (a concretely-false guard) is unreachable, so
            -- pruning it is observationally equivalent and collapses the otherwise
            -- exponential dead re-entry tree (see 'staticallyDead' in Arch.Model).
            | staticallyDead present = mrgReturn []
            -- Past the shared re-entry cap: a loud error, but only on the path that
            -- actually reaches it (gated by 'present'); other paths drop out.
            | depth > cap = runGuarded present
                              (interpError "ArchDriver V1Ext: re-entry bound exceeded")
                            >> mrgReturn []
            | otherwise = do
                runGuarded present $ do
                  reentryReset orig
                  restorePreserved pmeta
                  mrgModify' @mode (\c -> c { rtPacket = pkt })
                  setInstanceType itype
                  _ <- runStage parserB
                  adParserDisposition (Proxy @V1Ext) "standard_metadata_t"
                  _ <- runStage vcB
                  runStage ingB >> mrgReturn ()
                postIngress <- get
                -- clone I2E (independent): re-parse the original packet, run egress,
                -- instance_type = INGRESS_CLONE (1). The egress run is always
                -- descended; its 'present' is the I2E guard.
                let clI       = AS.asClone (rtArchState postIngress)
                    i2eActive = AS.ciType clI == AS.CloneI2E
                (i2eCfgG, i2ePort) <- mirrorPort (AS.ciSession clI)
                let i2ePresent = present .&& (if i2eActive then AS.ciCond clI else falseB) .&& i2eCfgG
                pmClone <- snapshotByIndex (AS.ciFieldIndex clI)
                i2eOuts <- do
                  runGuarded i2ePresent $ do
                    reentryReset orig
                    restorePreserved pmClone
                    mrgModify' @mode (\c -> c { rtPacket = rtPacket orig })
                    setInstanceType 1
                    runStage parserB >> mrgReturn ()
                    adParserDisposition (Proxy @V1Ext) "standard_metadata_t"
                  runEgress (depth + 1) PCloneI2E Nothing i2ePresent i2ePort
                -- resubmit XOR normal forwarding (mutually-exclusive guards). Both
                -- subtrees run from 'postIngress'; their states are merged on
                -- 'resub' (state-level merge, Part D) so the taken branch's
                -- persistent (register) writes survive (A8), while the 'OutCopy'
                -- vector is concatenated deterministically.
                put postIngress
                let (resub, resubIdx) = AS.asResubmit (rtArchState postIngress)
                pmResub <- snapshotByIndex resubIdx
                resubOuts <- drive (depth + 1) (rtPacket orig) 6 (present .&& resub) pmResub
                sResub <- get
                put postIngress
                fwdOuts <- forward depth (present .&& symNot resub) postIngress
                sFwd <- get
                U.mrgIf @mode resub (put sResub) (put sFwd)
                mrgReturn (i2eOuts ++ resubOuts ++ fwdOuts)

          -- drop/unicast/multicast fan-out from a post-ingress snapshot; each slot
          -- is a fixed vector position gated by its forwarding guard ∧ 'present'.
          forward :: Int -> U.GetBool mode -> RuntimeState mode -> EvalI mode [OutCopy mode]
          forward depth present postIngress = do
            cp <- currentControlPlaneInput @mode
            put postIngress
            drop_ <- isDrop
            uni   <- isUnicast
            espec <- stdFieldBV "egress_spec"
            let slot tag path p portSBV ridI mitype = nsLocal tag $ do
                  put postIngress
                  runGuarded p $ do
                    setStdField "egress_rid" (VBits (toSym True) (bvOfWidth 16 ridI))
                    maybe (mrgReturn ()) setInstanceType mitype
                  runEgress depth path (Just (bvOfWidth 16 ridI)) p portSBV
            -- Unicast egress keeps the arrival 'instance_type' (NORMAL / RESUBMIT 6
            -- / RECIRC 4 — already in 'postIngress'); only multicast replicas are
            -- re-tagged REPLICATION (5).
            unicast <- slot "egress.unicast" PNormalUnicast (present .&& uni .&& symNot drop_) espec 0 Nothing
            mcasts  <- sequence
              [ do g <- mcastGrpEq gid
                   slot ("egress.mcast.g" ++ show gid ++ ".r" ++ show (repRid r)) PNormalMulticast
                        (present .&& symNot uni .&& g) (portSomeBV (repPort r)) (repRid r) (Just 5)
              | (gid, reps) <- replMcastGroups (cpiReplication cp), r <- reps ]
            mrgReturn (unicast ++ concat mcasts)

          -- egress→computeChecksum→deparser for one copy, then the after-egress
          -- schedule: this copy's output (gated by present ∧ ¬drop ∧ ¬recirculate),
          -- recirculate (full re-entry on the deparsed packet, instance_type=RECIRC
          -- 4) and E2E clone (re-run egress from the end-of-egress PHV,
          -- instance_type=EGRESS_CLONE 2) — both always descended under their guard.
          -- The deparse buffer is seeded UNCONDITIONALLY (before the 'present' guard)
          -- so 'getEmitted' is valid even when this slot's deparser is gated off (a
          -- not-taken slot then carries the empty packet, discarded by false
          -- 'ocPresent').
          runEgress :: Int -> PacketPath -> Maybe (U.GetSomeWordN mode)
                    -> U.GetBool mode -> U.GetSomeWordN mode -> EvalI mode [OutCopy mode]
          runEgress depth ocpath ocinst present portSBV
            | staticallyDead present = mrgReturn []
            | depth > cap = runGuarded present
                              (interpError "ArchDriver V1Ext: re-entry bound exceeded (egress)")
                            >> mrgReturn []
            | otherwise = do
                seedDeparseBuffer w
                runGuarded present $ do
                  setStdField "egress_port" (VBits (toSym True) portSBV)
                  seedEgressMeta
                  _ <- runStage egB
                  _ <- runStage ckB
                  runStage depB >> mrgReturn ()
                ep    <- getEmitted
                postE <- get
                dropE <- isDrop
                let cl      = AS.asClone (rtArchState postE)
                    recircG = present .&& fst (AS.asRecirculate (rtArchState postE))
                    e2eRaw  = if AS.ciType cl == AS.CloneE2E then AS.ciCond cl else falseB
                (e2eCfgG, e2ePort) <- mirrorPort (AS.ciSession cl)
                let e2ePresent = present .&& e2eRaw .&& e2eCfgG
                -- recirculate and E2E clone both branch from the end-of-egress
                -- state 'postE'; their states are merged back (recirc first, then
                -- E2E) so each taken re-entry's persistent (register) writes survive
                -- (A8), while the 'OutCopy' vector is concatenated deterministically.
                pmRecirc   <- snapshotByIndex (snd (AS.asRecirculate (rtArchState postE)))
                recircOuts <- drive (depth + 1) (packetOf ep) 4 recircG pmRecirc
                sRecirc <- get
                put postE
                pmE2E <- snapshotByIndex (AS.ciFieldIndex cl)
                e2eOuts <- do
                  runGuarded e2ePresent $ do
                    restorePreserved cloneFreshReset   -- fresh std + user metadata
                    restorePreserved pmE2E             -- re-apply @field_list (overrides reset)
                    setInstanceType 2                  -- EGRESS_CLONE (overrides std reset)
                    -- The cloned packet has issued no forwarding request of its own;
                    -- clear the originating egress's clone/recirculate/resubmit
                    -- intents (the I2E path gets this via 'reentryReset'; E2E cannot
                    -- reset the PHV, so reset only the arch forwarding fields) so the
                    -- clone's egress does not re-clone/re-recirculate every pass.
                    mrgModify' @mode (\c -> c { rtArchState = (rtArchState c)
                      { AS.asClone       = AS.asClone       (rtArchState orig)
                      , AS.asRecirculate = AS.asRecirculate (rtArchState orig)
                      , AS.asResubmit    = AS.asResubmit    (rtArchState orig) } })
                  runEgress (depth + 1) PCloneE2E Nothing e2ePresent e2ePort
                sE2e <- get
                put postE
                runGuarded recircG (put sRecirc)
                sAfterRecirc <- get
                U.mrgIf @mode e2ePresent (put sE2e) (put sAfterRecirc)
                let thisOut = OutCopy (present .&& symNot dropE .&& symNot recircG)
                                      (Just portSBV) ep ocpath ocinst Nothing
                mrgReturn (thisOut : recircOuts ++ e2eOuts)
        drive 0 (rtPacket orig) 0 trueB AS.emptyPreservedMeta
      _ -> interpError
        "ArchDriver V1Ext: expected the 6 v1model stages \
        \(parser, verifyChecksum, ingress, egress, computeChecksum, deparser)"
    where
      -- Flatten the resolved tree to its leaf control/parser blocks (v1model is
      -- already flat; this also tolerates a package wrapper defensively).
      leaves []                          = []
      leaves (b@StageBlock{}      : r)   = b : leaves r
      leaves (StagePackage _ cs   : r)   = leaves cs ++ leaves r
      leaves (StageExtern{}       : r)   = leaves r

      stageName (StageBlock _ fqn _) = renderFQN fqn
      stageName (StagePackage _ _)   = error "ArchDriver V1Ext: a package has no stage name"
      stageName (StageExtern _ _)    = error "ArchDriver V1Ext: an extern has no stage name"

      -- standard_metadata bus field access (specializes the shared bus accessors
      -- to the "standard_metadata_t" VStruct seeded by adInitConfig).
      setStdField :: String -> Value mode -> EvalI mode ()
      setStdField = setBusField "standard_metadata_t"
      stdFieldBV :: String -> EvalI mode (U.GetSomeWordN mode)
      stdFieldBV = busFieldBV "standard_metadata_t"

      -- v1model forwarding predicates (egress_spec == 511 ⇒ drop; mcast_grp == 0
      -- ⇒ unicast; mcast_grp == gid ⇒ that group).
      isDrop, isUnicast :: EvalI mode (U.GetBool mode)
      isDrop      = (\b -> someBVEqInt @mode b 511) <$> stdFieldBV "egress_spec"
      isUnicast   = (\b -> someBVEqInt @mode b 0)   <$> stdFieldBV "mcast_grp"
      mcastGrpEq :: Integer -> EvalI mode (U.GetBool mode)
      mcastGrpEq g = (\b -> someBVEqInt @mode b (fromInteger g)) <$> stdFieldBV "mcast_grp"

      -- per-copy egress metadata.
      setInstanceType :: Integer -> EvalI mode ()
      setInstanceType code = setStdField "instance_type" (VBits (toSym True) (bvOfWidth 32 code))

      -- The standard_metadata schema (the single source of field shape + fill),
      -- read back from the arch model and partitioned by fill-class into the two
      -- v1model seeding phases: the inputs (port / environmental / derived) at
      -- ingress entry, the queue/timing fields fresh at egress entry. Every other
      -- field is a pipeline OUTPUT left at the generic 'bindBus' undefined
      -- default. The shared 'seedMetaFields' kernel interprets each fill-class.
      stdSchema :: EvalI mode [MetaField]
      stdSchema = do
        sc <- currentStaticEnv @mode
        case [ mbFields b | b <- asMetaSchema (tmArch (scTarget sc))
                          , mbStruct b == "standard_metadata_t" ] of
          (fs : _) -> pure fs
          []       -> interpError "ArchDriver V1Ext: standard_metadata_t schema missing from the arch model"

      seedStdInput :: EvalI mode ()
      seedStdInput = do
        fs <- stdSchema
        seedMetaFields "standard_metadata_t" (filter (ingressInput . mfFill) fs)
        where ingressInput FromPort    = True
              ingressInput FromInput   = True
              ingressInput (Derived _) = True
              ingressInput _           = False

      -- D4 egress-entry seed: the queue/timing fields (FreshSymbolic) are
      -- fresh-defined-symbolic at egress entry (distinct per slot via the slot's
      -- symbol namespace).
      seedEgressMeta :: EvalI mode ()
      seedEgressMeta = do
        fs <- stdSchema
        seedMetaFields "standard_metadata_t" (filter ((== FreshSymbolic) . mfFill) fs)
        -- egress_global_timestamp is at or after ingress_global_timestamp (= the
        -- packet clock ecTime); the queueing delay between them is non-negative.
        egTs <- someBVToInteger @mode <$> stdFieldBV "egress_global_timestamp"
        now  <- ecTime <$> askEvalContext @mode
        U.mrgIf @mode (egTs U..>= now) (mrgReturn ()) (throwRealError (Right AssumptionViolated))

      portSomeBV :: Integer -> U.GetSomeWordN mode
      portSomeBV p = bvOfWidth 9 p

      -- Run a sub-computation under a distinct symbol namespace (so each slot's
      -- fresh symbolic seeds are independent — B2).
      nsLocal :: String -> EvalI mode a -> EvalI mode a
      nsLocal tag = localEvalContext @mode
        (\c -> c { ecSymbolNamespace = bump (ecSymbolNamespace c) })
        where bump ns = if null ns then tag else ns ++ "." ++ tag

      -- Reset to a base state for re-entry: restore everything to @st@ EXCEPT the
      -- persistent (register) state, which is switch-lifetime and survives
      -- recirculate/resubmit/clone (so a re-entered packet sees earlier writes).
      reentryReset :: RuntimeState mode -> EvalI mode ()
      reentryReset st = do
        cur <- get
        put st { rtPersistentState = rtPersistentState cur }

      falseB :: U.GetBool mode
      falseB = U.withMode @mode False (con False)

      trueB :: U.GetBool mode
      trueB = U.withMode @mode True (con True)

      -- Run side effects only on the live path: 'mrgIf' path-qualifies the threaded
      -- state / 'ExceptT' / 'Warnings'/'Logs' by 'p', and the no-op else branch
      -- leaves the result vector's shape untouched (Option B, Part D).
      runGuarded :: U.GetBool mode -> EvalI mode () -> EvalI mode ()
      runGuarded p act = U.mrgIf @mode p act (mrgReturn ())

      -- Recirculated/clone packet: emitted headers followed by the unparsed tail.
      packetOf :: EmittedPacket mode -> Packet mode
      packetOf = emittedPacketCursor

      -- Resolve a clone/mirror session id to (configured?, egress port) by a
      -- symbolic select over the control-plane mirror-session map (§4): the guard
      -- is the OR of session matches, the port a symbolic select; concrete in 'C.
      mirrorPort :: Value mode -> EvalI mode (U.GetBool mode, U.GetSomeWordN mode)
      mirrorPort sessVal = do
        cp <- currentControlPlaneInput @mode
        sess <- vBitsToSymInteger @mode sessVal
        let step (cfg, prt) (s, p) =
              let eq = sess U..== fromInteger s
              in (cfg .|| eq, U.symIte @mode eq (bvOfWidth 9 p) prt)
        pure (foldl step (falseB, bvOfWidth 9 0)
                [ (s, repPort r)
                | (s, sess) <- replMirrorSessions (cpiReplication cp)
                , r <- take 1 (msReplicas sess) ])
