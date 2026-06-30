{-# LANGUAGE GHC2024 #-}

-- | Translate an nuXmv counterexample trace back into a concrete src2
-- 'Counterexample', reusing the semantics' own extraction
-- ('Verify.Counterexample.concretizeCounterexample') rather than reimplementing
-- it. 'Verify.NuXmv.Decode.decodeTrace' turns the trace into one Grisette
-- 'Model' per state; the single-epoch step system has one epoch, so the source
-- state of the violating transition (the head model) carries the pre-state and
-- the transition's symbolic inputs/witnesses. That model concretizes the
-- epoch's packet inputs and (for 'CPByActions') synthesizes the table entries.
module Verify.NuXmv.Translate
  ( traceToCounterexample
  ) where

import Data.Maybe (listToMaybe)

import Verify.Counterexample (Counterexample, concretizeCounterexample)
import Verify.NuXmv.Decode (decodeTrace)
import Verify.NuXmv.Extract (DecodeContext(..))
import Verify.NuXmv.Model (SymbolTable)
import Verify.NuXmv.Runner (NuXmvTrace)

-- | Decode the refutation trace and concretize the one-epoch counterexample. The
-- lifetime, schemas, observations, and packet inputs all ride on the
-- 'DecodeContext' that 'Verify.NuXmv.Extract' produced for this property.
traceToCounterexample
  :: SymbolTable -> DecodeContext -> NuXmvTrace -> Either String Counterexample
traceToCounterexample table ctx trace = do
  models <- decodeTrace table trace
  model  <- maybe (Left "traceToCounterexample: nuXmv trace has no states to decode")
                  Right (listToMaybe models)
  concretizeCounterexample model (dcLifetime ctx) (dcSchemas ctx) (dcObs ctx) (dcPins ctx)
