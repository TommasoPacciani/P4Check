{-# LANGUAGE GHC2024 #-}

-- | Render an LTL formula whose atoms are already resolved to latched-label
-- names into a nuXmv 'SmvSpec'. Atoms are emitted with 'smvIdent' so they match
-- the boolean state variables declared for those labels.
--
-- The @forall@ value binders of a property are realised as @FROZENVAR@s by
-- 'Verify.NuXmv.Extract' (which creates the frozen symbols and the label terms);
-- by the time a formula reaches here its atoms are plain label names. CTL
-- rendering is added in S4.
module Verify.NuXmv.Spec
  ( temporalSpecLtl
  , renderLtl
  ) where

import Verify.Temporal.Logic (LTL(..))
import Verify.NuXmv.Syntax (SmvSpec(..), SmvSpecKind(..), smvIdent)

-- | A named LTL property over latched-label names becomes an @LTLSPEC@. The
-- label variables are latched step observations: the initial SMV state is the
-- artificial pre-packet device-seed state, and the first packet's observations
-- appear only in the next state, so temporal evaluation starts after that first
-- transition — hence the single @X@ wrapper (the label off-by-one, see
-- 'Verify.NuXmv.Extract').
temporalSpecLtl :: String -> LTL String -> SmvSpec
temporalSpecLtl name formula =
  SmvSpec name SmvLtlSpec (renderLtl (LTLNext formula))

renderLtl :: LTL String -> String
renderLtl = \case
  LTLTrue        -> "TRUE"
  LTLFalse       -> "FALSE"
  LTLAtom atom   -> smvIdent atom
  LTLNot p       -> "!" ++ paren (renderLtl p)
  LTLAnd p q     -> binary "&" (renderLtl p) (renderLtl q)
  LTLOr p q      -> binary "|" (renderLtl p) (renderLtl q)
  LTLNext p      -> "X " ++ paren (renderLtl p)
  LTLFinally p   -> "F " ++ paren (renderLtl p)
  LTLGlobally p  -> "G " ++ paren (renderLtl p)
  LTLUntil p q   -> binary "U" (renderLtl p) (renderLtl q)
  LTLRelease p q -> binary "V" (renderLtl p) (renderLtl q)
  where
    paren body = "(" ++ body ++ ")"
    binary op lhs rhs = "(" ++ lhs ++ " " ++ op ++ " " ++ rhs ++ ")"
