{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE EmptyDataDeriving #-}

-- | Architecture extension types for the BPF family (XDP / UBPF / EBPF).
--
-- Each of the three gets its OWN architecture extension type, so the per-arch
-- 'Elaborate.ArchElab' / 'Eval.EvalArchExt' /
-- 'Arch.Model.ArchDriver' instances are distinct: the classes are keyed on the
-- extension @x@, and a shared 'Void' could carry only a single device model.
--
-- All three are uninhabited today: none add architecture-specific expression
-- syntax, so Core's 'Core.EArch' hole can never occur and the Layer-1 hooks are
-- trivial ('elabFun'/'elabMethod' say "not mine"; 'evalArchExt' is
-- unreachable). XDP models no externs at all, so its empty form is final. When
-- ubpf/ebpf externs are modeled, 'UbpfExt' / 'EbpfExt' gain one constructor per
-- extern (dispatched through 'elabFun'); each arch's 'ArchDriver' device model
-- arrives with its own phase.
module Arch.Bpf
  ( XdpExt, UbpfExt, EbpfExt
  , XdpExpr, UbpfExpr, EbpfExpr
  ) where

import qualified Grisette.Unified as U
import qualified Grisette as G
import Grisette (con, freshString, mrgReturn, toSym, (.||))

import Core (Expr(..), ExprF(..), StatefulRef, mkStatefulRef, refScope, refName, schemaIdOf)
import Core (CParam(..), renderFQN)
import Foundation.Type (VType(..), ExprTy(..), ValType)
import Runtime.Value (Value(..), Packet(..), EmittedPacket(..), OutCopy(..), PacketPath(..), PacketTail(..))
import Runtime.Ops (someBVWidth)
import Foundation.Stateful (StatefulSchemaId, StatefulKind(..), statefulSchemaId)
import Runtime.Extern (counterAddById, counterIncrementById)
import Runtime.Monad (get, put, askEvalContext, mrgModify')
import Runtime.Env (EvalCStep, EvalI, interpError, rtPacket, rtArchState, rtOutputPacket, ecInputPort, scTarget)
import Runtime.Cast (castValue)
import Runtime.Value.Conversion (vBitsToSymInteger)
import Runtime.Packet (truncateEmitted)
import Runtime.Fresh (freshDefinedValueFromType)
import Runtime.Ops (toIdent)
import Runtime.Checksum (checksumReplace, hashBitsByAlgo)
import Elaborate (ArchElab(..), ResolvedExtern(..))
import Elaborate.Stateful (elabCounterRawCount, elabRegisterFromArgs)
import qualified Data.Map.Strict as Map
import qualified Surface.Ast as P4
import Eval (EvalArchExt(..), evalExpr, assignLValue)
import Arch.Model
  ( ArchDriver(..), StageNode(..), runStage
  , readBusField, setBusField, busFieldBV, seedDeparseBuffer, getEmitted
  , seedMetaFields )
import Runtime.Context (currentStaticEnv)
import Runtime.Target (asMetaSchema, tmArch, MetaBus(..))
import Data.Proxy (Proxy)
import Data.Data (Data)
import qualified Runtime.ArchState as AS

-- | Uninhabited XDP extension: XDP's declared externs are wired in the XDP slice,
-- but the switch driver itself does not need an architecture expression node.
data XdpExt  deriving (Eq, Show, Data)

-- | uBPF declared free externs from @ubpf_model.p4@.
data UbpfExt
  = UbpfMarkToDrop
  | UbpfMarkToPass
  | UbpfTimeGetNs
  | UbpfTruncate !UbpfExpr
  | UbpfHash !UbpfExpr !UbpfExpr !UbpfExpr
  | UbpfCsumReplace2 !UbpfExpr !UbpfExpr !UbpfExpr
  | UbpfCsumReplace4 !UbpfExpr !UbpfExpr !UbpfExpr
  deriving (Eq, Show, Data)

-- | The EBPF architecture extension: the @CounterArray@ data-plane methods
-- (counter-model.md CM-D2/D4). Each node carries the resolved counter
-- 'StatefulSchemaId' plus the index (and, for @add@, the value) sub-expressions.
data EbpfExt
  = EbpfCounterIncrement !StatefulRef !EbpfExpr            -- ^ counter.increment(index)
  | EbpfCounterAdd       !StatefulRef !EbpfExpr !EbpfExpr  -- ^ counter.add(index, value)
  deriving (Eq, Show, Data)

type XdpExpr  = Expr XdpExt
type UbpfExpr = Expr UbpfExt
type EbpfExpr = Expr EbpfExt

-- The eBPF model (ebpf_model.p4) supports the core.p4 match kinds. No arch
-- externs are dispatched, so 'elabFun'/'elabMethod' always decline.
instance ArchElab XdpExt where
  archExtern _ = Nothing
  archNativeSelectRange _ = False

instance ArchElab UbpfExt where
  archExtern re = case (reMethod re, reArgs re) of
    ("mark_to_drop", []) -> Just (pure UbpfMarkToDrop)
    ("mark_to_pass", []) -> Just (pure UbpfMarkToPass)
    ("ubpf_time_get_ns", []) -> Just (pure UbpfTimeGetNs)
    ("truncate", [n]) -> Just (pure (UbpfTruncate n))
    ("hash", [result, algo, dat]) -> Just (pure (UbpfHash result algo dat))
    ("csum_replace2", [csum, old, new]) -> Just (pure (UbpfCsumReplace2 csum old new))
    ("csum_replace4", [csum, old, new]) -> Just (pure (UbpfCsumReplace4 csum old new))
    _ -> Nothing
  archNativeSelectRange _ = False

  elabStatefulExtern _ ets sc inst@(P4.Instantiation _ tref _ _ _) =
    case P4.locVal tref of
      P4.TypeName (P4.NameRef _ "Register")          -> Just (elabRegisterFromArgs ets sc inst)
      P4.SpecializedType (P4.NameRef _ "Register") _ -> Just (elabRegisterFromArgs ets sc inst)
      _                                              -> Nothing
  elabStatefulExtern _ _ _ _ = Nothing

instance ArchElab EbpfExt where
  -- CounterArray.increment(index) / add(index, value): the counter schema id is
  -- derived from the receiver instance name (the same key 'geState' uses), so no
  -- env lookup is needed (CM-D1 = option B).
  archExtern re = case (reMethod re, reArgs re, reObject re) of
    ("increment", [idx],      Just ref) -> Just (pure (EbpfCounterIncrement (counterRefOf ref) idx))
    ("add",       [idx, val], Just ref) -> Just (pure (EbpfCounterAdd       (counterRefOf ref) idx val))
    _ -> Nothing
    where counterRefOf ref = mkStatefulRef (refScope ref) StatefulCounter (refName ref)
  archNativeSelectRange _ = False

  -- ebpf's only stateful extern is @CounterArray(max_index, sparse)@; the cell
  -- width is fixed at 32 (counter-model.md CM-CONFIRM-1) and the @sparse@ ctor
  -- arg is a runtime hint (no semantic effect on our model).
  elabStatefulExtern _ _ets sc inst@(P4.Instantiation _ tref _ _ _) =
    case P4.locVal tref of
      P4.TypeName (P4.NameRef _ "CounterArray")          -> Just (elabCounterRawCount 32 sc inst)
      P4.SpecializedType (P4.NameRef _ "CounterArray") _ -> Just (elabCounterRawCount 32 sc inst)
      _                                                  -> Nothing
  elabStatefulExtern _ _ _ _ = Nothing

-- 'Core.EArch' cannot occur (the extension is uninhabited), so the eval hook is
-- unreachable and eliminates its argument with an empty case.
instance EvalArchExt XdpExt where
  evalArchExt _ x = case x of {}

instance EvalArchExt UbpfExt where
  evalArchExt :: forall mode. EvalCStep mode => P4.Location -> UbpfExt -> EvalI mode (Value mode)
  evalArchExt _loc ext =
    let targetFresh :: String -> String -> ValType -> EvalI mode (Value mode)
        targetFresh concreteMsg seed ty = U.withMode @mode
          (interpError concreteMsg)
          (freshDefinedValueFromType @mode (\nm -> toIdent <$> freshString nm) seed ty)

        csumReplace :: Int -> UbpfExpr -> UbpfExpr -> UbpfExpr -> EvalI mode (Value mode)
        csumReplace oldWidth csumE oldE newE = do
          csumV <- evalExpr csumE
          oldV  <- evalExpr oldE
          newV  <- evalExpr newE
          checksumReplace @mode oldWidth csumV oldV newV
    in case ext of
    UbpfMarkToDrop -> do
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asUbpfPass = toSym False } })
      mrgReturn VVoid
    UbpfMarkToPass -> do
      mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asUbpfPass = toSym True } })
      mrgReturn VVoid
    UbpfTimeGetNs ->
      targetFresh "ubpf_time_get_ns: concrete replay requires a time input" "ubpf.time_get_ns" (TBits 48)
    UbpfTruncate lenE -> do
      lenV <- evalExpr lenE
      lenI <- vBitsToSymInteger @mode lenV
      let minLen = U.withMode @mode (14 :: Integer) (con (14 :: Integer))
          lenClamped = U.symIte @mode (lenI U..< minLen) minLen lenI
          len32 = U.withMode @mode (fromInteger lenClamped) (G.symFromIntegral lenClamped)
      cfg <- get
      ep <- maybe (interpError "uBPF truncate: deparser output buffer is not initialized")
                  pure (rtOutputPacket cfg)
      put cfg { rtOutputPacket = Just (truncateEmitted @mode len32 ep) }
      mrgReturn VVoid
    UbpfHash resultE algoE datE -> case algoE of
      Expr _ (EEnum _ "lookup3" _) -> do
        bits <- hashBitsByAlgo "lookup3" =<< evalExpr datE
        assignLValue resultE (VBits (toSym True) bits)
        mrgReturn VVoid
      _ -> interpError "uBPF hash: algorithm must be HashAlgorithm.lookup3"
    UbpfCsumReplace2 c old new -> csumReplace 16 c old new
    UbpfCsumReplace4 c old new -> csumReplace 32 c old new

instance EvalArchExt EbpfExt where
  evalArchExt _loc = \case
    EbpfCounterIncrement sid idxE -> do
      idx <- evalExpr idxE
      counterIncrementById (schemaIdOf sid) idx
      mrgReturn VVoid
    EbpfCounterAdd sid idxE valE -> do
      idx <- evalExpr idxE
      val <- evalExpr valE
      counterAddById (schemaIdOf sid) idx val
      mrgReturn VVoid

-- The EBPF filter device model: run the parser, run the filter control, read its
-- @out bool accept@ verdict (E-D1: from the generalized 'runStage' writebacks),
-- and emit ONE present-guarded copy of the ORIGINAL packet on accept (E-D2: no
-- deparser, so nothing is re-serialized; the input passes through faithfully —
-- known buffer bits preserved as emitted content, only the unparsed remainder
-- past the parse-reach buffer left opaque). EBPF has no egress port, so 'ocPort'
-- is 'Nothing' (E-D3).
instance ArchDriver EbpfExt where
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy EbpfExt -> [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
  adDrivePipeline _ stages _ = case leaves stages of
    [prsB, filtB@(StageBlock _ _ filtParams)] -> do
      _   <- runStage prsB
      wbs <- runStage filtB
      accept <- case [ b | (CParam _ (TVal TBool) _ _, Just (VBool _ b)) <- zip filtParams wbs ] of
                  (b : _) -> mrgReturn b
                  _       -> interpError "ArchDriver EbpfExt: filter control produced no bool verdict"
      pkt <- rtPacket <$> get
      -- Faithful pass-through (E-D2): the accepted output IS the input packet.
      -- Preserve the known buffer bits as emitted content; only the genuinely
      -- unparsed remainder past the parse-reach buffer stays the opaque tail.
      let bufW :: U.GetWordN mode 32
          bufW     = fromIntegral (someBVWidth (bits pkt))
          emitLen  = U.symIte @mode (bufW U..< wireLen pkt) bufW (wireLen pkt)  -- min(wireLen, bufferWidth)
          emitCursor :: U.GetInteger mode
          emitCursor = U.withMode @mode (toInteger emitLen) (G.symFromIntegral emitLen)
          tail = PacketTail
            { ptBits = bits pkt
            , ptCursor = emitCursor
            , ptBitLen = wireLen pkt - emitLen
            }
          original = EmittedPacket
            (Just PacketCursor
              { bits = bits pkt
              , cursor = U.withMode @mode 0 (con 0)
              , wireLen = emitLen
              })
            tail
      mrgReturn [ OutCopy accept Nothing original PNormal Nothing Nothing ]
    _ -> interpError
      "ArchDriver EbpfExt: expected ebpfFilter(parse, filter) — a package over a parser and a filter control"
    where
      leaves [] = []
      leaves (b@StageBlock{}      : r) = b : leaves r
      leaves (StagePackage _ cs   : r) = leaves cs ++ leaves r
      leaves (StageExtern{}       : r) = leaves r

instance ArchDriver UbpfExt where
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy UbpfExt -> [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
  adDrivePipeline _ stages emitBounds = case leaves stages of
    [parserB, pipeB, deparserB] -> do
      seedBus "standard_metadata"
      _ <- runStage parserB
      _ <- runStage pipeB
      w <- emitBoundOf deparserB
      seedDeparseBuffer w
      _ <- runStage deparserB
      ep <- getEmitted
      pass <- AS.asUbpfPass . rtArchState <$> get
      outPort <- busFieldBV "standard_metadata" "output_port"
      mrgReturn [OutCopy pass (Just outPort) ep PNormalUnicast Nothing Nothing]
    _ -> interpError
      "ArchDriver UbpfExt: expected ubpf(parse, pipeline, deparser) - a package over \
      \a parser, a pipeline control, and a deparser"
    where
      leaves []                        = []
      leaves (b@StageBlock{}      : r) = b : leaves r
      leaves (StagePackage _ cs   : r) = leaves cs ++ leaves r
      leaves (StageExtern{}       : r) = leaves r

      seedBus :: String -> EvalI mode ()
      seedBus bus = do
        sc <- currentStaticEnv @mode
        case [ mbFields b | b <- asMetaSchema (tmArch (scTarget sc)), mbStruct b == bus ] of
          (fs : _) -> seedMetaFields bus fs
          []       -> interpError ("ArchDriver UbpfExt: " ++ bus ++ " schema missing from the arch model")

      emitBoundOf :: StageNode -> EvalI mode Int
      emitBoundOf st = maybe (interpError ("ArchDriver UbpfExt: no deparser emit bound for stage '"
                                           ++ stageName st ++ "'"))
                             mrgReturn (lookup (stageName st) emitBounds)
      stageName (StageBlock _ fqn _) = renderFQN fqn
      stageName (StagePackage _ _)   = error "ArchDriver UbpfExt: a package has no stage name"
      stageName (StageExtern _ _)    = error "ArchDriver UbpfExt: an extern has no stage name"

-- | The XDP "switch" device model (xdp_model.p4): parser -> switch -> deparser,
-- then the @xdp_action@ verdict the switch wrote to @out xdp_output omd@. Because
-- 'ocPort' is a static 'Maybe', the per-action mapping is a fixed two-slot
-- present-guarded 'OutCopy' vector (mirroring v1model's fixed-vector scheme):
--   DROP/ABORTED -> neither present; PASS -> host slot ('ocPort' = 'Nothing');
--   TX -> port slot = xdp_input.input_port; REDIRECT -> port slot = output_port.
-- @output_action@ is a plain enum, so its value is a 'VInteger' ordinal; the
-- ordinals are declaration order in xdp_model.p4 (the arch owns its constants, as
-- v1model/PSA do). BPF maps are not modelled (uninhabited 'XdpExt' => any map
-- extern fails loud at elaboration), so there is no @register<>@ to seed: the
-- device model's register-init policy is 'Nothing'.
instance ArchDriver XdpExt where
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy XdpExt -> [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
  adDrivePipeline _ stages emitBounds = case leaves stages of
    [parserB, switchB, deparserB] -> do
      w <- maybe (interpError ("ArchDriver XdpExt: no deparser emit bound for stage '"
                               ++ stageName deparserB ++ "'"))
                 mrgReturn (lookup (stageName deparserB) emitBounds)
      -- seed xdp_input.input_port from the harness ingress port (bit<32>).
      mport <- ecInputPort <$> askEvalContext @mode
      maybe (interpError "ArchDriver XdpExt: ingress port not supplied by harness")
            (\p -> castValue (VBits (toSym True) p) (TBits 32)
                     >>= setBusField "xdp_input" "input_port")
            mport
      _ <- runStage parserB
      _ <- runStage switchB
      seedDeparseBuffer w
      _ <- runStage deparserB
      ep      <- getEmitted
      action  <- readBusField "xdp_output" "output_action" >>= vBitsToSymInteger @mode
      outPort <- busFieldBV "xdp_output" "output_port"
      inPort  <- busFieldBV "xdp_input"  "input_port"
      let isPass     = action U..== fromInteger xdpPass
          isTx       = action U..== fromInteger xdpTx
          isRedirect = action U..== fromInteger xdpRedirect
          hostSlot   = OutCopy isPass Nothing ep PNormal Nothing Nothing
          portSel    = U.symIte @mode isRedirect outPort inPort
          portSlot   = OutCopy (isTx .|| isRedirect) (Just portSel) ep PNormalUnicast Nothing Nothing
      mrgReturn [hostSlot, portSlot]
    _ -> interpError
      "ArchDriver XdpExt: expected xdp(parser, switch, deparser) - a package over \
      \a parser, a switch control, and a deparser"
    where
      leaves []                        = []
      leaves (b@StageBlock{}      : r) = b : leaves r
      leaves (StagePackage _ cs   : r) = leaves cs ++ leaves r
      leaves (StageExtern{}       : r) = leaves r
      stageName (StageBlock _ fqn _) = renderFQN fqn
      stageName (StagePackage _ _)   = error "ArchDriver EbpfExt: a package has no stage name"
      stageName (StageExtern _ _)    = error "ArchDriver EbpfExt: an extern has no stage name"
      -- xdp_action ordinals (declaration order): ABORTED=0, DROP=1, PASS=2, TX=3, REDIRECT=4.
      xdpPass, xdpTx, xdpRedirect :: Integer
      xdpPass     = 2
      xdpTx       = 3
      xdpRedirect = 4
