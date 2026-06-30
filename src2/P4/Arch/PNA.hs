-- | The Portable NIC Architecture (PNA) — the bmv2/tc dialect: grammar,
-- elaboration, evaluation, and the single-pass pipeline driver.
--
-- PNA's pipeline is one pass — @PNA_NIC(MainParser, MainControl, MainDeparser)@,
-- no ingress/egress split and no pre-control. The forwarding decision is made by
-- extern FUNCTIONS that "modify hidden state for this packet" (PNA spec §6.7):
-- @send_to_port@ sets the destination, @drop_packet@ marks the packet dropped,
-- last-call-wins. That hidden state has no program-visible home, so it lives in
-- 'Runtime.ArchState.asPnaFwd' and the driver reads it after @MainControl@. The
-- default is forward-to-port-0 (bmv2 @pna_nic@), not drop.
--
-- The bmv2 and tc targets share ONE dialect (3-block pipeline, @PNA_Source_t@,
-- @is_host_port@/@is_net_port@, @SelectByDirection(bool)@). The invariant externs
-- live in 'PnaCommon'; the per-cell carriers ('PnaBmv2Ext', 'PnaTcExt') embed it
-- and add only their own (tc: @recirculate@; deferred tc @skb_*@). The dpdk
-- dialect (4-block pre-control IPsec pipeline, @PNA_Direction_t@) is a separate,
-- as-yet-unsupported architecture (deferred slice B3c).
--
-- Deferred (fail-loud — an unmodeled extern is an elaboration error, never a
-- silent no-op): @add_entry@/@add_entry_if@, the expire-timer family, tc @skb_*@.
module Arch.PNA
  ( PnaCommon(..)
  , PnaBmv2Ext(..)
  , PnaTcExt(..)
  , PnaBmv2Expr
  , PnaTcExpr
  ) where

import qualified Surface.Ast as P4
import qualified Grisette.Unified as U
import Grisette (toSym, mrgReturn, symNot, freshString, (.||), (.&&))

import Core (Expr, renderFQN, exprType)
import Foundation.Type (VType(..), ExprTy(..))
import Runtime.Value (Value(..), OutCopy(..), PacketPath(..), Packet(..), EmittedPacket(..))
import Runtime.Value.Conversion (someBVEqInt)
import Runtime.Ops (toIdent)
import Runtime.Packet (emittedPacketCursor)
import Runtime.Fresh (freshDefinedValueFromType)
import Runtime.Context (currentStaticEnv, currentControlPlaneInput)
import Foundation.Stateful (CounterRepr(..), MeterMode(..))
import Runtime.Monad (mrgModify', get, put, askEvalContext)
import Runtime.Env
  ( EvalCStep, EvalI, interpError, rtArchState, rtPacket, scTarget, ExternType, cpiNetPorts
  , cpiReplication, replMirrorSessions, Replica(..), MirrorSession(..)
  , ecRunConfig, rcRecircBound, RuntimeState, rtPersistentState )
import Arch.Model
  ( ArchDriver(..), StageNode(..), runStage, seedDeparseBuffer, getEmitted
  , seedMetaFields, bvOfWidth, setBusField, staticallyDead, recordParserError )
import Elaborate (ArchElab(..), ResolvedExtern(..), TypeError(..), Elab, ElabBase)
import Elaborate.Stateful
  ( elabRegisterFromArgs, elabCounterEnumStyle, elabMeterEnumStyle
  , elabDirectCounterEnumStyle, elabDirectMeterEnumStyle )
import Control.Monad.Except (throwError)
import Eval (EvalArchExt(..), evalExpr)
import Runtime.Target (asMetaSchema, tmArch, MetaBus(..))
import qualified Runtime.ArchState as AS
import Elaborate.Base (TypeScope)
import Runtime.Stateful.Instance (ExternInstance)
import Data.Map (Map)
import Data.Data (Data)
import Data.Proxy (Proxy)

type PnaBmv2Expr = Expr PnaBmv2Ext
type PnaTcExpr   = Expr PnaTcExt

--------------------------------------------------------------------------------
-- The shared (bmv2/tc) extern grammar and the per-cell carriers
--------------------------------------------------------------------------------

-- | The invariant PNA extern set, shared by the bmv2/tc dialect. Holds @Expr x@
-- so a cell's own externs can appear as argument sub-expressions. B3b models the
-- forwarding spine (B3a) here; the direction/mirror/flow-id tier lands as further
-- constructors as those slices are built.
data PnaCommon x
  = PnaSendToPort !(Expr x)   -- ^ @send_to_port(dest_port)@
  | PnaDropPacket             -- ^ @drop_packet()@
  | PnaMirrorPacket !(Expr x) !(Expr x)             -- ^ @mirror_packet(slot, session)@ — extra copy
  | PnaIsHostPort !(Expr x)                          -- ^ @is_host_port(p)@ → bool
  | PnaIsNetPort  !(Expr x)                          -- ^ @is_net_port(p)@ → bool
  | PnaSelectByDirection !(Expr x) !(Expr x) !(Expr x) -- ^ @SelectByDirection(is_net, from_net, from_host)@ (pure)
  | PnaAllocateFlowId                               -- ^ @allocate_flow_id()@ → FlowId_t
  deriving (Eq, Show, Data)

-- | The bmv2 cell adds nothing beyond the common set.
newtype PnaBmv2Ext = Bmv2Common (PnaCommon PnaBmv2Ext)
  deriving (Eq, Show, Data)

-- | The tc cell adds @recirculate()@ (and, deferred, the @skb_*@ family).
data PnaTcExt
  = TcCommon !(PnaCommon PnaTcExt)
  | TcRecirculate              -- ^ @extern void recirculate()@ (re-entry; wired in the recirc slice)
  deriving (Eq, Show, Data)

--------------------------------------------------------------------------------
-- Shared elaboration: the common free functions + the stateful externs
--------------------------------------------------------------------------------

-- | Elaborate a common (bmv2/tc) free-function call. Generic over the cell @x@:
-- the produced 'PnaCommon' is wrapped into the cell by the caller.
elabPnaCommon :: ResolvedExtern x -> Maybe (Elab (PnaCommon x))
elabPnaCommon re = case (reMethod re, reArgs re) of
  ("send_to_port",  [p])      -> Just (pure (PnaSendToPort p))
  ("drop_packet",   [])       -> Just (pure PnaDropPacket)
  ("mirror_packet", [s, sess]) -> Just (pure (PnaMirrorPacket s sess))
  ("is_host_port",  [p])      -> Just (pure (PnaIsHostPort p))
  ("is_net_port",   [p])      -> Just (pure (PnaIsNetPort p))
  ("SelectByDirection", [b, n, h]) -> Just (pure (PnaSelectByDirection b n h))
  ("allocate_flow_id", [])    -> Just (pure PnaAllocateFlowId)
  _                           -> Nothing

instance ArchElab PnaBmv2Ext where
  archExtern re = (fmap . fmap) Bmv2Common (elabPnaCommon re)
  archNativeSelectRange _ = False
  elabStatefulExtern _ = elabPnaStateful

instance ArchElab PnaTcExt where
  archExtern re
    | reMethod re == "recirculate" = case reArgs re of [] -> Just (pure TcRecirculate); _ -> Nothing
    | otherwise                    = (fmap . fmap) TcCommon (elabPnaCommon re)
  archNativeSelectRange _ = False
  elabStatefulExtern _ = elabPnaStateful

-- | The shared stateful-extern dispatch (Register/Counter/DirectCounter/Meter/
-- DirectMeter via the Core stateful path), independent of the cell. PNA's
-- counter/meter enum members match PSA's.
elabPnaStateful :: Map P4.Name ExternType -> TypeScope -> P4.Declaration -> Maybe (ElabBase ExternInstance)
elabPnaStateful ets sc inst@(P4.Instantiation _ tref _ _ _) =
  case P4.locVal tref of
    P4.TypeName (P4.NameRef _ n)          -> dispatch n
    P4.SpecializedType (P4.NameRef _ n) _ -> dispatch n
    _                                     -> Nothing
  where
    dispatch = \case
      "Register"      -> Just (elabRegisterFromArgs            ets sc inst)
      "Counter"       -> Just (elabCounterEnumStyle       pnaCounter ets sc inst)
      "DirectCounter" -> Just (elabDirectCounterEnumStyle pnaCounter inst)
      "Meter"         -> Just (elabMeterEnumStyle         pnaMeter   ets sc inst)
      "DirectMeter"   -> Just (elabDirectMeterEnumStyle   pnaMeter   inst)
      _               -> Nothing
    pnaCounter = [("PACKETS", Packets), ("BYTES", Bytes), ("PACKETS_AND_BYTES", PacketsAndBytes)]
    pnaMeter   = [("PACKETS", MeterPackets), ("BYTES", MeterBytes)]
elabPnaStateful _ _ _ = Nothing

--------------------------------------------------------------------------------
-- Shared evaluation
--------------------------------------------------------------------------------

-- | Evaluate a common extern. The forwarding functions write the hidden
-- per-packet decision 'AS.asPnaFwd' (guard = forwarded, port = destination),
-- last-call-wins; the driver reads it after @MainControl@.
evalPnaCommon :: forall mode x. (EvalCStep mode, EvalArchExt x) => P4.Location -> PnaCommon x -> EvalI mode (Value mode)
evalPnaCommon _loc = \case
  PnaSendToPort portE -> do
    v <- evalExpr portE
    case v of
      VBits _ b -> do
        mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asPnaFwd = (toSym True, b) } })
        mrgReturn VVoid
      _ -> interpError "PNA send_to_port: dest_port is not bit<>"
  PnaDropPacket ->
    mrgModify' @mode
      (\c -> let (_, p) = AS.asPnaFwd (rtArchState c)
             in c { rtArchState = (rtArchState c) { AS.asPnaFwd = (toSym False, p) } })
    >> mrgReturn VVoid
  -- mirror_packet(slot, session): record the session in the addressed slot
  -- (last-session-per-slot-wins). Independent of the forwarding decision.
  PnaMirrorPacket slotE sessE -> do
    sv <- evalExpr slotE
    se <- evalExpr sessE
    case (sv, se) of
      (VBits _ slotBV, VBits _ sessBV) ->
        mrgModify' @mode
          (\c -> c { rtArchState = (rtArchState c)
                       { AS.asPnaMirror = updateSlots slotBV sessBV (AS.asPnaMirror (rtArchState c)) } })
        >> mrgReturn VVoid
      _ -> interpError "PNA mirror_packet: slot/session is not bit<>"
  -- is_net_port(p) = p ∈ the target's network-port set; is_host_port = ¬that.
  PnaIsNetPort  pe -> VBool (toSym True)          <$> portIsNet pe
  PnaIsHostPort pe -> VBool (toSym True) . symNot <$> portIsNet pe
  -- SelectByDirection is the pure ternary @is_net ? from_net : from_host@.
  PnaSelectByDirection bE nE hE -> do
    bv <- evalExpr bE
    case bv of
      VBool _ cond -> U.mrgIf @mode cond (evalExpr nE) (evalExpr hE)
      _            -> interpError "PNA SelectByDirection: condition is not bool"
  -- allocate_flow_id() yields a freshly-allocated FlowId_t (any 32-bit id).
  PnaAllocateFlowId ->
    freshDefinedValueFromType @mode (\nm -> toIdent <$> freshString nm) "pna.flow_id" (TBits 32)
  where
    -- Classify a port expression as a network port via the control-plane net-port
    -- set ('cpiNetPorts'); empty set ⇒ every port is a host port.
    portIsNet pe = do
      v <- evalExpr pe
      case v of
        VBits _ b -> do
          cp <- currentControlPlaneInput @mode
          mrgReturn (foldr (\n acc -> someBVEqInt @mode b (fromInteger n) .|| acc)
                           (toSym False) (cpiNetPorts cp))
        _ -> interpError "PNA is_*_port: argument is not bit<>"
    -- Conditionally overwrite the addressed mirror slot (each of the 4 fixed
    -- slots is updated under the guard @slot == i@; last write per slot wins).
    updateSlots slotBV sessBV slots =
      [ ( U.symIte @mode hit (toSym True) g
        , U.symIte @mode hit sessBV s )
      | (i, (g, s)) <- zip [0 :: Integer ..] slots
      , let hit = someBVEqInt @mode slotBV (fromInteger i) ]

instance EvalArchExt PnaBmv2Ext where
  evalArchExt loc (Bmv2Common c) = evalPnaCommon loc c

instance EvalArchExt PnaTcExt where
  evalArchExt loc (TcCommon c) = evalPnaCommon loc c
  evalArchExt _   TcRecirculate = setPnaRecirc

-- | tc @recirculate()@: request a parser re-entry for this packet. The driver
-- consumes 'AS.asPnaRecirc' at end-of-pass (bounded by 'rcRecircBound').
setPnaRecirc :: forall mode. EvalCStep mode => EvalI mode (Value mode)
setPnaRecirc =
  mrgModify' @mode (\c -> c { rtArchState = (rtArchState c) { AS.asPnaRecirc = toSym True } })
  >> mrgReturn VVoid

--------------------------------------------------------------------------------
-- The shared single-pass device-model driver
--------------------------------------------------------------------------------

-- | Drive the PNA main pipeline (MainParser → MainControl → MainDeparser) with
-- bounded explicit recirculation. Each pass emits the hidden forwarding copy
-- ('AS.asPnaFwd') plus one copy per occupied mirror slot ('AS.asPnaMirror'). When
-- tc @recirculate()@ set 'AS.asPnaRecirc', the packet re-enters the parser with
-- @recirculated = true@ on the just-deparsed bytes (bounded by 'rcRecircBound')
-- and that pass emits nothing; bmv2 never requests it, so it is single-pass.
drivePna :: forall x mode. (ArchDriver x, EvalCStep mode)
         => Proxy x -> [StageNode] -> [(String, Int)] -> EvalI mode [OutCopy mode]
drivePna px stages emitBounds = case leaves stages of
  [parserB, controlB, deparserB] -> do
    w   <- maybe (interpError ("ArchDriver PNA: no deparser emit bound for stage '"
                               ++ stageName deparserB ++ "'"))
                 mrgReturn (lookup (stageName deparserB) emitBounds)
    cap <- (rcRecircBound . ecRunConfig) <$> askEvalContext @mode
    mapM_ seedBus [ "pna_main_parser_input_metadata_t"
                  , "pna_main_input_metadata_t"
                  , "pna_main_output_metadata_t" ]
    orig <- get   -- start-of-packet state (buses seeded, recirculated = false)
    let
      drive :: Int -> Packet mode -> U.GetBool mode -> EvalI mode [OutCopy mode]
      drive depth pkt present
        | staticallyDead present = mrgReturn []
        | depth > cap = runGuarded present
                          (interpError "ArchDriver PNA: recirculation bound exceeded")
                        >> mrgReturn []
        | otherwise = do
            runGuarded present $ do
              reentryReset orig
              mrgModify' @mode (\c -> c { rtPacket = pkt })
              if depth > 0 then setRecirculated else mrgReturn ()
            _ <- runStage parserB
            adParserDisposition px "pna_main_input_metadata_t"
            _ <- runStage controlB
            seedDeparseBuffer w
            runGuarded present (runStage deparserB >> mrgReturn ())
            ep         <- getEmitted
            (fwd, prt) <- (AS.asPnaFwd    . rtArchState) <$> get
            mir        <- (AS.asPnaMirror . rtArchState) <$> get
            recircReq  <- (AS.asPnaRecirc . rtArchState) <$> get
            post       <- get
            -- Emit only on a non-recirculating path; the recirc branch is always
            -- descended under its guard and re-parses the deparsed packet.
            let recircG = present .&& recircReq
                emitG   = present .&& symNot recircReq
            emitCopies <- buildCopies emitG ep fwd prt mir
            recircOuts <- drive (depth + 1) (packetOf ep) recircG
            sRecirc    <- get
            put post
            U.mrgIf @mode recircReq (put sRecirc) (put post)
            mrgReturn (emitCopies ++ recircOuts)
    drive 0 (rtPacket orig) (toSym True)
  _ -> interpError
    "ArchDriver PNA: expected PNA_NIC(main_parser, main_control, main_deparser) \
    \- a package over a parser, a control, and a deparser"
  where
    leaves []                       = []
    leaves (b@StageBlock{}     : r) = b : leaves r
    leaves (StagePackage _ cs  : r) = leaves cs ++ leaves r
    leaves (StageExtern{}      : r) = leaves r
    stageName (StageBlock _ fqn _) = renderFQN fqn
    stageName (StagePackage _ _)   = error "ArchDriver PNA: a package has no stage name"
    stageName (StageExtern _ _)    = error "ArchDriver PNA: an extern has no stage name"
    -- This pass's output copies: the forwarding copy + one per mirror slot, all
    -- gated by @emitG@ (false on a recirculating pass).
    buildCopies :: U.GetBool mode -> EmittedPacket mode -> U.GetBool mode
                -> U.GetSomeWordN mode -> [(U.GetBool mode, U.GetSomeWordN mode)]
                -> EvalI mode [OutCopy mode]
    buildCopies emitG ep fwd prt mir = do
      mirrorCopies <- sequence
        [ do (cfgG, port) <- pnaMirrorPort sessBV
             mrgReturn (OutCopy (emitG .&& g .&& cfgG) (Just port) ep PNormalUnicast Nothing Nothing)
        | (g, sessBV) <- mir ]
      mrgReturn (OutCopy (emitG .&& fwd) (Just prt) ep PNormalUnicast Nothing Nothing : mirrorCopies)
    -- Restore the start-of-packet state for a re-entry, but keep the persistent
    -- (register/counter/meter) state written so far — it survives recirculation.
    reentryReset :: RuntimeState mode -> EvalI mode ()
    reentryReset st = do
      cur <- get
      put st { rtPersistentState = rtPersistentState cur }
    runGuarded :: U.GetBool mode -> EvalI mode () -> EvalI mode ()
    runGuarded p act = U.mrgIf @mode p act (mrgReturn ())
    -- The recirculated/deparsed packet, read from the top of the output buffer.
    packetOf :: EmittedPacket mode -> Packet mode
    packetOf = emittedPacketCursor
    -- Mark the re-entry as recirculated in the PNA parser-input/main-input buses.
    setRecirculated :: EvalI mode ()
    setRecirculated = do
      setBusField "pna_main_parser_input_metadata_t" "recirculated" vtrue
      setBusField "pna_main_input_metadata_t"        "recirculated" vtrue
      where vtrue = VBool (toSym True) (toSym True)
    -- Resolve a mirror @session@ id to (is-configured, egress port) over the
    -- control-plane mirror-session table (the v1model/PSA mirror resolution).
    pnaMirrorPort :: U.GetSomeWordN mode -> EvalI mode (U.GetBool mode, U.GetSomeWordN mode)
    pnaMirrorPort sessBV = do
      cp <- currentControlPlaneInput @mode
      let step (cfg, prt) (sid, p) =
            let eq = someBVEqInt @mode sessBV (fromInteger sid)
            in (cfg .|| eq, U.symIte @mode eq (bvOfWidth 32 p) prt)
      mrgReturn (foldl step (toSym False, bvOfWidth 32 0)
        [ (sid, repPort r)
        | (sid, sess) <- replMirrorSessions (cpiReplication cp)
        , r <- take 1 (msReplicas sess) ])
    seedBus :: P4.Name -> EvalI mode ()
    seedBus bus = do
      sc <- currentStaticEnv @mode
      case [ mbFields b | b <- asMetaSchema (tmArch (scTarget sc)), mbStruct b == bus ] of
        (fs : _) -> seedMetaFields bus fs
        []       -> interpError ("ArchDriver PNA: " ++ bus ++ " schema missing from the arch model")

instance ArchDriver PnaBmv2Ext where
  adParserDisposition _ = recordParserError
  adDrivePipeline p = drivePna p

instance ArchDriver PnaTcExt where
  adParserDisposition _ = recordParserError
  adDrivePipeline p = drivePna p
