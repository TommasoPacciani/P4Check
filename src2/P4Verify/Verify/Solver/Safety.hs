{-# LANGUAGE GHC2024 #-}

-- | The safety fragment of the neutral property language. A CHC\/BTOR2 backend
-- can only discharge an invariant; this module recognises the obligations that
-- reduce to one — @G p@ (optionally under a single leading @X@, matching the
-- extract's label off-by-one) where @p@ is a pure boolean combination of latched
-- labels — and returns the @good@ state predicate over the label variables.
-- Anything outside the fragment yields 'Nothing', so the backend declines it
-- and the portfolio falls back to nuXmv.
module Verify.Solver.Safety
  ( safetyInvariant
  , isSafety
  ) where

import Data.Maybe (isJust)

import Verify.NuXmv.Syntax (SmvExpr(..), andE, notE, orE)
import Verify.Solver.Backend (Obligation(..))
import Verify.Temporal.Logic (LTL(..))

-- | The @good@ state invariant of a safety obligation, or 'Nothing' if the
-- formula is not in the safety fragment.
safetyInvariant :: LTL String -> Maybe SmvExpr
safetyInvariant = \case
  LTLGlobally p           -> statePredicate p
  LTLNext (LTLGlobally p) -> statePredicate p
  _                       -> Nothing

-- | A purely propositional (temporal-operator-free) predicate over latched
-- labels lowered to an 'SmvExpr'. Labels are boolean SMV state variables.
statePredicate :: LTL String -> Maybe SmvExpr
statePredicate = \case
  LTLTrue    -> Just (SmvBool True)
  LTLFalse   -> Just (SmvBool False)
  LTLAtom a  -> Just (SmvVar a)
  LTLNot p   -> notE <$> statePredicate p
  LTLAnd a b -> (\x y -> andE [x, y]) <$> statePredicate a <*> statePredicate b
  LTLOr a b  -> (\x y -> orE [x, y]) <$> statePredicate a <*> statePredicate b
  _          -> Nothing

isSafety :: Obligation -> Bool
isSafety = isJust . safetyInvariant . obSpec
