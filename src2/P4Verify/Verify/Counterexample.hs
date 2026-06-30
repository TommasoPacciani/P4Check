{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Counterexample synthesis: lower a solver 'Model' over a symbolic trace into
-- a concrete 'RunInput' \/ 'PacketInput' sequence that, replayed under
-- @CPByEntries@, re-exhibits the violation.
module Verify.Counterexample
  ( Counterexample(..)
  , concretizeValue
  , concretizePacket
  , concretePacketInput
  , concretizeWitness
  , synthEntry
  , synthesizeCounterexample
  , concretizeCounterexample
  ) where

import Data.Functor.Identity (Identity(..))
import Data.Maybe (isNothing)

import Grisette
  ( Model, EvalSym(evalSym), ToCon(toCon), Union
  , Mergeable, toGuardedList )
import Grisette.Unified (EvalModeTag(..))

import qualified Core as C
import qualified Surface.Ast as P4
import ControlPlane (CPExt(..), CPProgram)
import Runtime.Env
  ( ApplyWitness(..), TableShape(..), TableAction(..), ActionLifetime(..)
  , AssocMap )
import Eval.Input (PacketInput(..))
import Foundation.Type (ValType, VType(..))
import Runtime.Value (Value(..), Header(..), Packet(..))
import STF.Run (cpStmt, litExpr)
import Verify.Trace (StepObs, perEpochWitnesses)

--------------------------------------------------------------------------------
-- Value concretization
--------------------------------------------------------------------------------

-- | Concretize a symbolic value under a solver model. Uses 'evalSym True' to
-- fill defaults for any unconstrained symbols (zero/False), then lowers to 'C'.
concretizeValue :: Model -> Value 'S -> Value 'C
concretizeValue m = \case
  VBool d v       -> VBool (c "VBool.defined" d) (c "VBool.value" v)
  VBits d bv      -> VBits (c "VBits.defined" d) (c "VBits.value" bv)
  VInt d w v      -> VInt (c "VInt.defined" d) w (c "VInt.value" v)
  VInteger d v    -> VInteger (c "VInteger.defined" d) (c "VInteger.value" v)
  VString d s     -> VString (c "VString.defined" d) (cU s)
  VError d e      -> VError (c "VError.defined" d) (cU e)
  VVoid           -> VVoid
  VDontCare       -> VDontCare
  VRange lo hi    -> VRange (go lo) (go hi)
  VList vs        -> VList (map go vs)
  VStruct fs      -> VStruct [(n, go v) | (n, v) <- fs]
  VHeader h       -> VHeader (concretizeHeader m h)
  VHeaderUnion n hs -> VHeaderUnion n [(hn, concretizeHeader m h) | (hn, h) <- hs]
  VHeaderStack sz nx ty elems ->
    VHeaderStack sz (c "VHeaderStack.nextIndex" nx) ty (map go elems)
  VTuple vs       -> VTuple (map go vs)
  VVarbit d maxW bits len -> VVarbit (c "VVarbit.defined" d) maxW (c "VVarbit.bits" bits) (c "VVarbit.length" len)
  VInf            -> VInf
  VPacketTail idx -> VPacketTail (c "VPacketTail.index" idx)
  VMissingInput ty nm -> VMissingInput ty nm
  where
    go = concretizeValue m
    c :: (EvalSym a, ToCon a b) => String -> a -> b
    c label a = case toCon (evalSym True m a) of
      Just v  -> v
      Nothing -> error ("concretizeValue." ++ label ++ ": evalSymToCon remained non-concrete")
    cU :: (Mergeable a, EvalSym a) => Union a -> Identity a
    cU u = case toGuardedList (evalSym True m u) of
      [(_, v)] -> Identity v
      _        -> error "concretizeValue: Union did not collapse to single branch under model"

concretizeHeader :: Model -> Header 'S -> Header 'C
concretizeHeader m (Header nm v fs) =
  Header nm (safeEval m "concretizeHeader.valid" v) [(n, concretizeValue m val) | (n, val) <- fs]

concretizePacket :: Model -> Packet 'S -> Packet 'C
concretizePacket m (PacketCursor b cur wl) =
  PacketCursor (safeEval m "concretizePacket.bits" b) (safeEval m "concretizePacket.cursor" cur) (safeEval m "concretizePacket.wireLen" wl)

-- | Concretize a whole input envelope under a solver model: the packet bytes,
-- the ingress port word, and each provided metadata value are lowered to 'C';
-- 'piControl' is mode-agnostic ('CPProgram') and passes through unchanged. The
-- result is a runnable concrete input the evaluator can replay directly.
concretePacketInput :: Model -> PacketInput 'S -> PacketInput 'C
concretePacketInput m (PacketInput pkt port meta ctrl time) = PacketInput
  { piPacket   = concretizePacket m pkt
  , piPort     = safeEval m "concretePacketInput.port" port
  , piMetadata = [(k, concretizeValue m v) | (k, v) <- meta]
  , piControl  = ctrl
  , piTime     = fmap (safeEval m "concretePacketInput.time") time
  }

--------------------------------------------------------------------------------
-- Witness concretization
--------------------------------------------------------------------------------

concretizeWitness :: Model -> ApplyWitness 'S -> ApplyWitness 'C
concretizeWitness m (ApplyWitness tbl key hit which dat) = ApplyWitness
  { awTable = tbl
  , awKey   = map (concretizeValue m) key
  , awHit   = safeEval m "concretizeWitness.hit" hit
  , awWhich = safeEval m "concretizeWitness.which" which
  , awData  = [(an, map (concretizeValue m) vs) | (an, vs) <- dat]
  }

safeEval :: (EvalSym a, ToCon a b) => Model -> String -> a -> b
safeEval m label a = case toCon (evalSym True m a) of
  Just v  -> v
  Nothing -> error (label ++ ": evalSymToCon remained non-concrete")

--------------------------------------------------------------------------------
-- Entry synthesis
--------------------------------------------------------------------------------

-- | Synthesize a 'CPAdd' statement from a concrete witness. A hit witness
-- becomes an exact entry; a miss produces 'Nothing' (the program default
-- reproduces it). Profile/selector tables fail loud.
synthEntry :: AssocMap P4.Name TableShape -> ApplyWitness 'C -> Either String (Maybe (C.Stmt CPExt))
synthEntry schemas w
  | not (awHit w) = Right Nothing
  | otherwise = case lookup (awTable w) schemas of
      Nothing -> Left ("synthEntry: unknown table " ++ awTable w)
      Just shape
        | not (isNothing (tsImpl shape)) ->
            Left ("synthesis of profile/selector table " ++ awTable w ++ " deferred to Slice 3")
        | otherwise -> Just <$> buildEntry shape w

-- | The dual of 'synthEntry' for the 'Fresh' layout: remove a prior epoch's
-- entry (by its witnessed key) before the next epoch reinstalls its own. A miss
-- installed nothing, so removes nothing; profile/selector tables fail loud.
synthRemove :: AssocMap P4.Name TableShape -> ApplyWitness 'C -> Either String (Maybe (C.Stmt CPExt))
synthRemove schemas w
  | not (awHit w) = Right Nothing
  | otherwise = case lookup (awTable w) schemas of
      Nothing -> Left ("synthRemove: unknown table " ++ awTable w)
      Just shape
        | not (isNothing (tsImpl shape)) ->
            Left ("synthesis of profile/selector table " ++ awTable w ++ " deferred to Slice 3")
        | otherwise -> Right (Just (cpStmt (CPRemove (awTable w) (witnessKeyset shape w) Nothing)))

buildEntry :: TableShape -> ApplyWitness 'C -> Either String (C.Stmt CPExt)
buildEntry shape w =
  let actions = tsActions shape
      idx     = fromInteger (awWhich w)
  in if idx < 0 || idx >= length actions
       then Left ("buildEntry: action index " ++ show (awWhich w) ++ " out of range [0,"
                  ++ show (length actions) ++ ") for table " ++ awTable w
                  ++ " (witness range-constraint invariant violated)")
       else if not (tsInstallable shape !! idx)
       then Left ("buildEntry: action index " ++ show idx ++ " (" ++ taIdentity (actions !! idx)
                  ++ ") is @defaultonly / not controller-installable in table " ++ awTable w)
       else
         let ta = actions !! idx; actName = taIdentity ta; actPtys = taParamTypes ta
         in case lookup actName (awData w) of
              Nothing -> Left ("buildEntry: no control-plane data minted for action " ++ actName
                               ++ " in table " ++ awTable w)
              Just vs
                | length vs /= length actPtys ->
                    Left ("buildEntry: action " ++ actName ++ " data arity " ++ show (length vs)
                          ++ " /= " ++ show (length actPtys) ++ " directionless params in table " ++ awTable w)
                | otherwise ->
                    let actArgs = zipWith valueToLitExpr actPtys vs
                        entry   = C.Entry
                          { C.enKeySet   = witnessKeyset shape w
                          , C.enAction   = C.ActionRef (C.mkSharedRef actName) actArgs
                          , C.enPriority = Nothing
                          , C.enAnnPriority = Nothing
                          , C.enConst    = False
                          }
                    in Right (cpStmt (CPAdd (awTable w) entry))

-- | The keyset patterns a witness's lookup key reproduces, one per key column.
-- Shared by the add (entry) and remove (reconfigure) paths.
witnessKeyset :: TableShape -> ApplyWitness 'C -> [C.KeysetPattern CPExt]
witnessKeyset shape w = zipWith keyFromValue (tsKeys shape) (awKey w)

-- | Convert a concrete key value to an exact keyset pattern matching it.
keyFromValue :: (C.KeyMatchKind, ValType) -> Value 'C -> C.KeysetPattern CPExt
keyFromValue (C.SelectorKey, _) _ = C.KDontCare
keyFromValue (C.ValueMatch mk, ty) v =
  let iv = valueToInteger v
  in case mk of
       C.MKExact    -> C.KValue (litExpr ty iv)
       C.MKTernary  -> C.KMask (litExpr ty iv) (litExpr ty (allOnes ty))
       C.MKOptional -> C.KMask (litExpr ty iv) (litExpr ty (allOnes ty))
       C.MKLpm      -> C.KMask (litExpr ty iv) (litExpr ty (allOnes ty))
       C.MKRange    -> C.KRange (litExpr ty iv) (litExpr ty iv)

-- | Extract the integer value from a concrete 'Value 'C'.
valueToInteger :: Value 'C -> Integer
valueToInteger (VBool _ b)    = if b then 1 else 0
valueToInteger (VBits _ bv)   = toInteger bv
valueToInteger (VInt _ _ i)   = i
valueToInteger (VInteger _ i) = i
valueToInteger _              = 0

-- | Build a typed literal expression from a concrete value.
valueToLitExpr :: ValType -> Value 'C -> C.Expr CPExt
valueToLitExpr ty v = litExpr ty (valueToInteger v)

allOnes :: ValType -> Integer
allOnes ty = case typeWidthBits ty of
  Just w  -> 2 ^ w - 1
  Nothing -> 0xFFFFFFFFFFFFFFFF

typeWidthBits :: ValType -> Maybe Integer
typeWidthBits (TBits w)    = Just (fromIntegral w)
typeWidthBits (TInt w)     = Just (fromIntegral w)
typeWidthBits TBool        = Just 1
typeWidthBits _            = Nothing

--------------------------------------------------------------------------------
-- Per-epoch piControl synthesis
--------------------------------------------------------------------------------

-- | Lay out the per-epoch control-plane programs ('piControl') that reproduce a
-- refutation's witnessed entries under @CPByEntries@, by lifetime:
--
--   * 'Fixed' — one control-plane function for the whole trace: install every
--     hit-witness entry once in epoch 0, @[]@ thereafter (the rules carry
--     forward cumulatively).
--   * 'Fresh' — the function may differ per epoch: epoch @i@ removes epoch
--     @i-1@'s witnessed keys then adds its own, since the rules carry forward.
--
-- Returns one 'CPProgram' per epoch (aligned to the packet list). Misses
-- synthesize nothing (a 'ByActions' miss runs the program default, reproduced on
-- replay for free); profile/selector witnesses fail loud (deferred to Slice 3).
synthesizeCounterexample
  :: Model
  -> ActionLifetime
  -> AssocMap P4.Name TableShape
  -> [StepObs 'S]
  -> Either String [CPProgram]
synthesizeCounterexample model lifetime schemas obs =
  case lifetime of
    Fixed -> do
      adds <- addStmts (concat conPerEpoch)
      Right (adds : replicate (max 0 (nEpochs - 1)) [])
    Fresh -> traverse epochProgram [0 .. nEpochs - 1]
  where
    nEpochs     = length obs
    -- 0-indexed by epoch position (aligned to the packet list), each the
    -- witnesses newly minted that epoch — independent of the @rtStepIndex@ base.
    conPerEpoch = map (map (concretizeWitness model)) (perEpochWitnesses obs)
    epochAt i   = if i >= 0 && i < length conPerEpoch then Just (conPerEpoch !! i) else Nothing
    addStmts    ws = (\xs -> [s | Just s <- xs]) <$> traverse (synthEntry schemas) ws
    removeStmts ws = (\xs -> [s | Just s <- xs]) <$> traverse (synthRemove schemas) ws
    epochProgram i = do
      rm <- maybe (Right []) removeStmts (epochAt (i - 1))
      ad <- maybe (Right []) addStmts    (epochAt i)
      Right (rm ++ ad)

--------------------------------------------------------------------------------
-- The assembled counterexample trace
--------------------------------------------------------------------------------

-- | A concrete counterexample trace: the per-epoch concrete inputs that, replayed
-- from device-start ('SeedInitial') under @CPByEntries@, re-exhibit the violation.
-- Each packet's 'piControl' already carries the control-plane program for its
-- epoch — synthesized from the model's witnesses under @CPByActions@, or the
-- pins' own imperative program under @CPByEntries@ — so the whole trace is
-- self-contained for replay.
data Counterexample = Counterexample
  { cePackets :: [PacketInput 'C]  -- ^ per-epoch concrete inputs (the full BASE prefix)
  , ceDepth   :: Int               -- ^ epochs concretized (= trace length)
  , ceModel   :: Model             -- ^ the raw refuting model, retained for diagnostics
  }

-- | A summarizing 'Show' (depth, epoch count, model). The per-epoch concrete
-- inputs are consumed structurally by the replay\/debugger via 'cePackets', not
-- through 'Show' — and 'Packet' is a single solvable leaf with no 'Show', so a
-- field-by-field render would force a 'Show' tower this slice does not need.
instance Show Counterexample where
  show ce = "Counterexample{ceDepth=" ++ show (ceDepth ce)
         ++ ", cePackets=" ++ show (length (cePackets ce)) ++ " epoch(s)"
         ++ ", ceModel=" ++ show (ceModel ce) ++ "}"

-- | Assemble a 'Counterexample' from a refuting model and the BASE trace.
-- @lifetime@ is 'Just' the abstract control-plane lifetime under @CPByActions@
-- (the model's witnesses become per-epoch 'piControl' add\/remove programs), or
-- 'Nothing' under @CPByEntries@ (the pins' own 'piControl' already drives the
-- entries, so it is concretized through unchanged). Profile\/selector witnesses
-- fail loud (deferred to Slice 3).
concretizeCounterexample
  :: Model
  -> Maybe ActionLifetime
  -> AssocMap P4.Name TableShape
  -> [StepObs 'S]
  -> [PacketInput 'S]
  -> Either String Counterexample
concretizeCounterexample model lifetime schemas obs pins =
  let packets0 = map (concretePacketInput model) pins
      done ps  = Right (Counterexample ps (length pins) model)
  in case lifetime of
       Nothing -> done packets0
       Just lt -> do
         cps <- synthesizeCounterexample model lt schemas obs
         done (zipWith (\pkt cp -> pkt { piControl = cp }) packets0 cps)
