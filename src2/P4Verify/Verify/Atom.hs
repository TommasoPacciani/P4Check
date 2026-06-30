{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE TypeApplications #-}

-- | The spec-atom evaluator (S2b): evaluate one atomic proposition ('E') against
-- one epoch's observation ('Verify.Trace.StepObs') to a symbolic boolean.
--
-- This is the @src2@ port of the reference @Atom.evalSpecBoolFromNamedObs@. It is
-- decoupled from the interpreter monad: the value-ops run in the monad-agnostic
-- kernel ('Runtime.ValueOps.binOp') over @'ExceptT' 'Error' 'Union'@, so no
-- 'Runtime.Env.EvalContext'\/'Runtime.Env.RuntimeState' is needed — the captured
-- values already live in the 'StepObs'.
--
-- The @reached-bit@ ('ObservedValue') tracks whether each sub-term was actually
-- observed this epoch. A 'Term' whose snapshot is absent (the packet did not
-- reach that location — dropped or early-exit) is /unobserved/, NOT an error:
-- the atom is false on that path rather than refuting. This is deliberately a
-- different path from 'Core.ESnap' (whose miss is a loud @interpError@, sound
-- only because 'Core.ESnap' is exclusively a 'forall' binder): binder
-- occurrences are rewritten to 'Core.ESnap' by 'rewriteBindersE' up front and so
-- never reach the 'Term' miss path here.
module Verify.Atom
  ( evalAtom
  , ObservedValue(..)
  ) where

import GHC.Generics (Generic)

import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Grisette
  ( Default(..), Mergeable, Union, bv, con, symIte, symNot, toCon, toGuardedList
  , (.&&), (.||) )
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import Foundation.Type (Error, InterpError(InterpError), VType(TBits, TInt))
import Runtime.Value (Value(..), OutCopy(..))
import Runtime.Ops (someBVWidth)
import qualified Runtime.ValueOps as VO
import Verify.Spec (E(..), Binder(..), genSnapName, genHitName, rewriteBindersE)
import Verify.Trace (StepObs(..))

-- | A value observed during one epoch, paired with the symbolic guard under
-- which it was actually reached. Mirrors the reference 'ObservedValue'.
data ObservedValue = ObservedValue
  { observedReached :: U.GetBool 'S
  , observedValue   :: Value 'S
  }
  deriving stock Generic
  deriving (Mergeable) via (Default ObservedValue)

-- | The atom-evaluation monad: symbolic branching ('Union') with the
-- interpreter 'Error' as the failure mode, so the value-op kernel's 'mrgReturn'
-- and the loud atoms (the multi-egress @port_out@, malformed comparisons) have a
-- 'Mergeable' error to throw into.
type AtomM = ExceptT Error Union

-- | Evaluate a spec atom against one epoch's observation. Binder names are
-- rewritten to 'Core.ESnap' reads first (so they never hit the 'Term' miss
-- path); the result is the merged symbolic boolean over all branches, or 'Left'
-- if a loud atom fired on some reachable branch.
--
-- @base@ is the atom's global snapshot-id offset: its @i@-th 'Term' capture
-- reads @genSnapName (base + i)@. The verifier assigns each distinct atom a
-- disjoint id range (so two atoms' captures never collide on one snapshot name)
-- and instruments the program with the matching 'Verify.Spec.genSnapName's; a
-- single-atom caller passes @0@.
evalAtom :: [Binder] -> Int -> StepObs 'S -> E -> Either Error (U.GetBool 'S)
evalAtom binders base obs e0 =
  let e = rewriteBindersE (map binderName binders) e0
      result :: Union (Either Error (U.GetBool 'S))
      result = runExceptT (snd <$> go base e >>= observedAsBool)
  in case [err | (_g, Left err) <- toGuardedList result] of
       err : _ -> Left err
       []      -> Right (foldr mergeBranch (con False) (toGuardedList result))
  where
    mergeBranch (g, Right b) acc = symIte g b acc
    mergeBranch (_, Left _)  acc = acc

    -- Thread the left-to-right snapshot index (matches 'collectAtoms'); return
    -- the observed value of the sub-formula.
    go :: Int -> E -> AtomM (Int, ObservedValue)
    go i = \case
      Term _e _loc ->
        pure (i + 1, lookupTerm (genSnapName i))

      Constant v ->
        pure (i, ObservedValue (con True) (constValue v))

      Hit name ->
        -- The instrumenter drops a sentinel snapshot when the action/table is
        -- reached; presence ⇒ hit.
        pure (i, case lookup (genHitName name) (soSnapshots obs) of
                   Just _  -> observedBool (con True) (con True)
                   Nothing -> observedBool (con True) (con False))

      Drop ->
        -- Dropped iff no egress copy is emitted (per-slot 'ocPresent'); an empty
        -- copy set is vacuously a drop.
        pure (i, observedBool (con True)
                   (foldr (\c acc -> symNot (ocPresent c) .&& acc) (con True) (soEgress obs)))

      PortOut ->
        case soEgress obs of
          []  -> pure (i, unobserved)
          [c] -> case ocPort c of
                   Just p  -> pure (i, ObservedValue (ocPresent c) (VBits (con True) p))
                   Nothing -> pure (i, unobserved)
          _   -> throwError (Right (InterpError "PortOut: multiple egress copies are not supported"))

      PortIn ->
        -- The ingress port is an intrinsic per-packet input ('StepObs.soIngress'),
        -- always present, so unconditionally reached. The "is it port N?" check is
        -- the surrounding comparison (@port_in == N@), exactly as for 'PortOut'.
        pure (i, ObservedValue (con True) (VBits (con True) (soIngress obs)))

      Not child -> do
        (i', cv) <- go i child
        (reached, b) <- observedBoolParts cv
        pure (i', observedBool reached (symNot b))

      Binop op lhs rhs -> do
        (i', lv)  <- go i lhs
        (i'', rv) <- go i' rhs
        r <- evalObservedBinop op lv rv
        pure (i'', r)

      If c t Nothing -> do
        (i', cv)  <- go i c
        (i'', tv) <- go i' t
        (cReached, cBool) <- observedBoolParts cv
        (tReached, tBool) <- observedBoolParts tv
        pure (i'', observedBool (cReached .&& tReached) (symNot cBool .|| tBool))

      If c t (Just f) -> do
        (i', cv)   <- go i c
        (i'', tv)  <- go i' t
        (i''', fv) <- go i'' f
        (cReached, cBool) <- observedBoolParts cv
        selected <- U.mrgIf @'S cBool (pure (observedValue tv)) (pure (observedValue fv))
        let reached = cReached .&& U.symIte @'S cBool (observedReached tv) (observedReached fv)
        pure (i''', ObservedValue reached selected)

    lookupTerm name =
      case lookup name (soSnapshots obs) of
        Just v  -> ObservedValue (con True) v
        Nothing -> unobserved

evalObservedBinop :: P4.BinaryOperation -> ObservedValue -> ObservedValue -> AtomM ObservedValue
evalObservedBinop P4.And lhs rhs = do
  (lr, lb) <- observedBoolParts lhs
  (rr, rb) <- observedBoolParts rhs
  pure (observedBool (lr .&& rr) (lb .&& rb))
evalObservedBinop P4.Or lhs rhs = do
  (lr, lb) <- observedBoolParts lhs
  (rr, rb) <- observedBoolParts rhs
  pure (observedBool (lr .&& rr) (lb .|| rb))
evalObservedBinop op lhs rhs
  | isComparison op = do
      (lv, rv) <- reconcileNumeric (observedValue lhs) (observedValue rhs)
      let reached = observedReached lhs .&& observedReached rhs
      case toCon reached of
        Just False -> pure (boolConst (con False))
        _ -> do
          v <- VO.binOp throw op lv rv
          case v of
            VBool _ r -> pure (boolConst (reached .&& r))
            _         -> throwError (Right (InterpError "evalObservedBinop: comparison did not produce a boolean"))
  | otherwise = do
      (lv, rv) <- reconcileNumeric (observedValue lhs) (observedValue rhs)
      let reached = observedReached lhs .&& observedReached rhs
      case toCon reached of
        Just False -> pure unobserved
        _ -> do
          v <- VO.binOp throw op lv rv
          pure (ObservedValue reached v)
  where
    -- P4's implicit cast for a mixed unsized-int / fixed-width operand pair. For
    -- program expressions the elaborator inserts this; spec-atom binops (e.g.
    -- @port_in == 0@, where 'PortIn' is a @bit<W>@ and @0@ an unsized int) reach
    -- the value kernel uncast, and the kernel deliberately rejects mixed
    -- int\/fixed-width operands, so reconcile the literal to the sibling width here.
    reconcileNumeric :: Value 'S -> Value 'S -> AtomM (Value 'S, Value 'S)
    reconcileNumeric a b = case (a, b) of
      (VInteger{}, VBits _ bits) -> (,)   <$> VO.castValue throw a (TBits (toInteger (someBVWidth bits))) <*> pure b
      (VBits _ bits, VInteger{}) -> (,) a <$> VO.castValue throw b (TBits (toInteger (someBVWidth bits)))
      (VInteger{}, VInt _ w _)   -> (,)   <$> VO.castValue throw a (TInt w) <*> pure b
      (VInt _ w _, VInteger{})   -> (,) a <$> VO.castValue throw b (TInt w)
      _                          -> pure (a, b)

throw :: VO.KThrow AtomM
throw = VO.KThrow (throwError . Right . InterpError)

observedAsBool :: ObservedValue -> AtomM (U.GetBool 'S)
observedAsBool o = uncurry (.&&) <$> observedBoolParts o

observedBoolParts :: ObservedValue -> AtomM (U.GetBool 'S, U.GetBool 'S)
observedBoolParts o = case observedValue o of
  VBool _ v -> pure (observedReached o, v)
  _         -> pure (con False, con False)

-- | A fully-observed boolean atom value.
boolConst :: U.GetBool 'S -> ObservedValue
boolConst v = ObservedValue (con True) (VBool (con True) v)

-- | A boolean value with an explicit reached guard.
observedBool :: U.GetBool 'S -> U.GetBool 'S -> ObservedValue
observedBool reached v = ObservedValue reached (VBool (con True) v)

-- | The unobserved value: not reached, false.
unobserved :: ObservedValue
unobserved = ObservedValue (con False) (VBool (con True) (con False))

-- | Convert a surface literal to a runtime value (the pure subset of
-- 'Runtime.Cast.literalToValue' the spec constants use).
constValue :: P4.Value -> Value 'S
constValue = \case
  P4.VBool b -> VBool (con True) (con b)
  P4.VInt lit -> case P4.p4IntWidth lit of
    Just (P4.Unsigned w) -> VBits (con True) (bv (fromInteger w) (P4.p4IntValue lit))
    Just (P4.Signed w)   -> VInt (con True) w (fromInteger (P4.p4IntValue lit))
    Nothing              -> VInteger (con True) (fromInteger (P4.p4IntValue lit))
  _ -> VVoid

isComparison :: P4.BinaryOperation -> Bool
isComparison = \case
  P4.LE -> True; P4.GE -> True; P4.LEQ -> True
  P4.GEQ -> True; P4.NEQ -> True; P4.Eq -> True
  _ -> False
