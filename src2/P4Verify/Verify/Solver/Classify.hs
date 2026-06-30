{-# LANGUAGE GHC2024 #-}

-- | Classify an 'Obligation' along the three routing axes the portfolio cares
-- about: the property 'Fragment' (computed from the LTL structure), the
-- 'SystemClass' (finite vs unbounded state), and the 'TheoryNeed' (pure
-- bit-vector\/array vs needing integer arithmetic). The router
-- ('Verify.Solver.Backend.route') consumes the resulting 'ObClass'.
--
-- The fragment lattice is decided syntactically: an 'Invariant' is what
-- 'Verify.Solver.Safety.safetyInvariant' already recognises (@G p@\/@X G p@);
-- otherwise a formula whose negation-normal form contains no positive
-- eventuality (@F@\/@U@) is 'GeneralSafety' (only @G@\/@X@\/@R@ temporal
-- operators survive — the syntactic safety class); anything else is 'Liveness'.
module Verify.Solver.Classify
  ( classify
  , fragmentOf
  ) where

import Data.Maybe (isJust)

import Verify.Temporal.Logic (LTL(..))
import Verify.Solver.Backend
  ( Obligation(..), ObClass(..), Fragment(..)
  , classifySystem, theoryOf )
import Verify.Solver.Safety (safetyInvariant)

classify :: Obligation -> ObClass
classify obl =
  ObClass
    { ocFragment = fragmentOf (obSpec obl)
    , ocState    = classifySystem (obSystem obl)
    , ocTheory   = theoryOf (obSystem obl)
    }

-- | Place a property in the fragment lattice. 'Invariant' is the CHC\/BTOR2
-- invariant fragment ('safetyInvariant'); 'GeneralSafety' is the wider
-- syntactic-safety class (NNF free of positive @F@\/@U@); else 'Liveness'.
fragmentOf :: LTL String -> Fragment
fragmentOf p
  | isJust (safetyInvariant p) = Invariant
  | noEventuality (toNNF p)    = GeneralSafety
  | otherwise                  = Liveness

-- | True if the negation-normal form contains no positive eventuality. After
-- 'toNNF', @LTLNot@ wraps only atoms, and @F@\/@U@ appear only where the
-- formula genuinely asserts an eventuality.
noEventuality :: LTL a -> Bool
noEventuality = \case
  LTLFinally _   -> False
  LTLUntil _ _   -> False
  LTLTrue        -> True
  LTLFalse       -> True
  LTLAtom _      -> True
  LTLNot q       -> noEventuality q
  LTLAnd a b     -> noEventuality a && noEventuality b
  LTLOr a b      -> noEventuality a && noEventuality b
  LTLNext q      -> noEventuality q
  LTLGlobally q  -> noEventuality q
  LTLRelease a b -> noEventuality a && noEventuality b

-- | Negation-normal form: push every @LTLNot@ down to the atoms, dualising the
-- temporal and boolean operators (@F@↔@G@, @U@↔@R@, @∧@↔@∨@, @X@ self-dual).
toNNF :: LTL a -> LTL a
toNNF = \case
  LTLNot p       -> pushNot p
  LTLAnd a b     -> LTLAnd (toNNF a) (toNNF b)
  LTLOr a b      -> LTLOr (toNNF a) (toNNF b)
  LTLNext p      -> LTLNext (toNNF p)
  LTLFinally p   -> LTLFinally (toNNF p)
  LTLGlobally p  -> LTLGlobally (toNNF p)
  LTLUntil a b   -> LTLUntil (toNNF a) (toNNF b)
  LTLRelease a b -> LTLRelease (toNNF a) (toNNF b)
  leaf           -> leaf
  where
    pushNot = \case
      LTLTrue        -> LTLFalse
      LTLFalse       -> LTLTrue
      LTLAtom a      -> LTLNot (LTLAtom a)
      LTLNot p       -> toNNF p
      LTLAnd a b     -> LTLOr (pushNot a) (pushNot b)
      LTLOr a b      -> LTLAnd (pushNot a) (pushNot b)
      LTLNext p      -> LTLNext (pushNot p)
      LTLFinally p   -> LTLGlobally (pushNot p)
      LTLGlobally p  -> LTLFinally (pushNot p)
      LTLUntil a b   -> LTLRelease (pushNot a) (pushNot b)
      LTLRelease a b -> LTLUntil (pushNot a) (pushNot b)
