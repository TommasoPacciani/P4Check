{-# LANGUAGE GHC2024 #-}

-- | Synthesize a concrete nuXmv module from the extracted packet-step system
-- ('Verify.NuXmv.Extract'). The input is already the paper-level object: finite
-- P4 state arrays, symbolic inputs, latched labels, domain constraints, specs,
-- and the error policy. This module performs no P4 interpretation; it only
-- renders the equations carried by the 'SymbolicStepSystem' into nuXmv syntax.
module Verify.NuXmv.Assemble
  ( synthesizeNuXmvModule
  ) where

import Verify.NuXmv.Model
  ( SymbolicStepSystem
  , stepInitAssignments
  , stepSpecs
  , stepTransitionConjuncts
  , stepVariableDecls
  )
import Verify.NuXmv.Syntax (SmvModule(..), andE)

-- | Render a step system as the @main@ SMV module (nuXmv requires the top-level
-- module to be named @main@). The spec section is whatever the system carries in
-- 'stepSpecs'; the caller appends the temporal spec before assembling.
synthesizeNuXmvModule :: SymbolicStepSystem -> SmvModule
synthesizeNuXmvModule system =
  SmvModule
    { smName        = "main"
    , smVars        = stepVariableDecls system
    , smDefines     = []
    , smInitAssigns = stepInitAssignments system
    , smTrans       = andE (stepTransitionConjuncts system)
    , smSpecs       = stepSpecs system
    }
