{-# LANGUAGE GHC2024 #-}

-- | The verify→debug bridge (Slice 2): lower a refutation's 'Counterexample'
-- into a replayable, per-epoch concrete execution trace plus the static
-- evaluation context a debugger breakpoint pairs with a step node's
-- 'RuntimeState' to evaluate an expression.
--
-- The whole counterexample replays as ONE concrete run over 'cePackets' (so
-- switch-lifetime register\/counter state threads across epochs), seeded
-- 'SeedInitial': every 'Verify.Engine' counterexample is a BASE-trace witness
-- (the @deepen@ refutation site reads the @SeedInitial@ base VC), so the run-level
-- knobs are forced by concreteness — 'CPByEntries' (the per-epoch 'piControl' in
-- 'cePackets' drives the entries) and 'SeedInitial' — and need no field on the
-- 'Counterexample'.
module Verify.Replay
  ( ReplayEpoch(..)
  , ReplayTrace(..)
  , replayCounterexample
  ) where

import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import Driver (replayTracedPrepared)
import Runtime.Env
  ( EvalContext, RuntimeState, RunConfig(..), MissingInputPolicy(..)
  , emptyControlPlaneInput )
import Runtime.Input (RunInput(..), SeedMode(..))
import Runtime.Monad (Step)
import Runtime.Value (OutCopy)
import Verify.Counterexample (Counterexample(..))
import Verify.DebugExpr (NodeExprEval)

-- | One replayed epoch: the egress copies the packet produced, paired with the
-- epoch's execution-trace tree.
data ReplayEpoch = ReplayEpoch
  { reOutputs :: [OutCopy 'C]
  , reTrace   :: Step 'C (RuntimeState 'C)
  }

-- | A replayed counterexample: one 'ReplayEpoch' per epoch (in order; length is
-- 'ceDepth'), the run-static evaluation context, and the breakpoint expression
-- evaluator (S3.1: elaborate + evaluate a surface expression at a node's
-- 'RuntimeState', reusing the real elaborator + evaluator).
data ReplayTrace = ReplayTrace
  { rtEpochs   :: [ReplayEpoch]
  , rtContext  :: EvalContext 'C
  , rtEvalExpr :: NodeExprEval
  }

-- | Replay a counterexample concretely. 'Left' on a prepare\/interpreter failure
-- or an epoch-count mismatch (loud, never a silent truncation).
replayCounterexample :: P4.Program -> Counterexample -> Either String ReplayTrace
replayCounterexample prog ce = do
  (ctx, nodeEval, pairs) <- replayTracedPrepared prog replayRunInput (cePackets ce)
  let epochs = [ ReplayEpoch outs tree | (outs, tree) <- pairs ]
  if length epochs == ceDepth ce
    then Right (ReplayTrace epochs ctx nodeEval)
    else Left ("replayCounterexample: produced " ++ show (length epochs)
               ++ " epoch trees for a depth-" ++ show (ceDepth ce)
               ++ " counterexample")
  where
    replayRunInput = RunInput
      { riControl     = emptyControlPlaneInput   -- CPByEntries / FanoutConcrete default
      , riSeed        = SeedInitial              -- base-trace invariant (see module head)
      , riRunConfig   = RunConfig
          { rcRecircBound     = 8
          , rcSymbolNamespace = "replay"
          , rcMissingPolicy   = Permissive
          }
      , riConstraints = []
      , riBinders     = []
      }
