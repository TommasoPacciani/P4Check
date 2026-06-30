{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TemplateHaskell #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

-- | The unified interpreter monad for P4.
-- This module provides a monad stack that works in both concrete (C) and symbolic (S) modes.
module Runtime.Monad
  ( -- * The Interpreter Monad
    I  -- Abstract: constructor not exported
  , ControlAbort(..)
  , TraceT
    -- * Execution Step Tree
  , Step(..)
  , StepLabel(..)
  , TraceForest
  , TraceC
  , HasTrace(..)
  , tellTrace
  , captureTrace
  , traceNode
  , traceNodeLabeled
    -- * Diagnostic Types
  , Warning(..)
  , DiagnosticKey
  , Warnings(..)
  , LogEntry(..)
  , Logs(..)
  , realWarnings
    -- * Mode Constraint
  , EvalMode
  , EvalModeFull
  , EvalModeStateful
  , StatefulFunMode
    -- * Running the Monad
  , runI
  , runIWithContext
  , runIWithTrace
  , runIWithContextAndTrace
  , askEvalContext
  , localEvalContext
    -- * Monad Operations
  , (<?>)
  , mrgModify'
  , tellWarnings
  , tellLogs
  , emitUndefinedBehavior
  , emitArrayOOB
  , emitHeaderStackOOB
  , emitLog
  , throwControl
  , catchControl
  , throwRealError
  , catchRealError
    -- * Re-exports
  , module Control.Monad.State.Strict
  , module Control.Monad.Except
  ) where

import Control.Monad (filterM)
import Control.Monad.Except (ExceptT(..), MonadError(..), runExceptT)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Control.Monad.Reader (ReaderT(..), ask, local, runReaderT)
import Control.Monad.State.Strict (StateT(..), MonadState(..), get, lift, modify, runStateT)
import Control.Monad.Writer.Strict (WriterT, censor, listen, runWriterT, tell)
import GHC.Generics (Generic)
import Grisette
import qualified Grisette.Lib.Control.Monad.State.Class as GState
import qualified Grisette.Unified as U

import qualified Surface.Ast as P4
import Foundation.Type (Error, InterpError(..), P4Error)
import Runtime.Value ( Value, Bound)

--------------------------------------------------------------------------------
-- Diagnostic Types
--------------------------------------------------------------------------------

-- | Non-fatal warnings produced by P4 execution.
data Warning
  = UndefinedHeaderRead String
    -- ^ Read of a field from a header that may be invalid.
  | HeaderStackOutOfBounds String
    -- ^ Header stack read/update through an out-of-range index.
  | ArrayIndexOutOfBounds String
    -- ^ Non-header-stack array/object index is out of range.
  deriving (Eq, Ord, Show)

-- | Key for diagnostic map: location + warning kind.
type DiagnosticKey = (Maybe P4.Location, Warning)

-- | Warnings as a map from (location, warning) to the SymBool condition
-- under which the warning fires. This representation supports correct merging:
-- when branches merge, conditions are combined with symIte rather than dropped.
newtype Warnings mode = Warnings
  { getWarnings :: Map.Map DiagnosticKey (U.GetBool mode)
  }

instance U.EvalModeBase mode => Semigroup (Warnings mode) where
  Warnings a <> Warnings b = Warnings (Map.unionWith (.||) a b)

instance U.EvalModeBase mode => Monoid (Warnings mode) where
  mempty = Warnings Map.empty

-- | Concrete mode: no merging needed (no symbolic branching).
instance Mergeable (Warnings 'U.C) where
  rootStrategy = NoStrategy

-- | Symbolic mode: key-union with symIte per key, missing key = con False.
-- This is the §3.2.5 "complex non-ADT type → own strategy" pattern.
instance Mergeable (Warnings 'U.S) where
  rootStrategy = SimpleStrategy $ \c (Warnings a) (Warnings b) ->
    let allKeys = Set.union (Map.keysSet a) (Map.keysSet b)
        mergeK k = symIte c (Map.findWithDefault (con False) k a)
                            (Map.findWithDefault (con False) k b)
    in Warnings $ Map.fromSet mergeK allKeys

-- | One P4/v1model log_msg output event.
--
-- Logs are ordered output events, not warning facts. They deliberately do not
-- carry their own branch guard; path sensitivity is represented by Grisette's
-- surrounding Union when log streams cannot be structurally merged.
data LogEntry mode = LogEntry
  { logLoc :: Maybe P4.Location
  , logMessage :: U.GetData mode String
  , logPayload :: Maybe (Value mode)
  }

newtype Logs mode = Logs
  { getLogs :: [LogEntry mode]
  }

instance Semigroup (Logs mode) where
  Logs a <> Logs b = Logs (a <> b)

instance Monoid (Logs mode) where
  mempty = Logs []

instance Mergeable (Logs 'U.C) where
  rootStrategy = NoStrategy

-- | Symbolic mode: logs MUST be mergeable with a 'SimpleStrategy'.
--
-- WARNING: do NOT use 'NoStrategy' here. 'Logs' is threaded through the merged
-- interpreter monad and lives in every result-'Union' leaf. 'NoStrategy' forbids
-- merging the 'Logs' component, which poisons merging of the ENTIRE leaf: no two
-- execution paths can ever coalesce — even identical ones — so the result Union
-- grows one leaf per explored path and blows up exponentially (e.g. the DFS
-- benchmark went from OOM at ~7 GB to 117 MB once this became a SimpleStrategy).
--
-- Logs are currently write-only (unused downstream; only 'Warnings' are read via
-- 'realWarnings'), so the merge content is irrelevant for correctness — we just
-- concatenate. If logs are ever consumed path-sensitively, give each entry a
-- branch guard (as 'Warnings' does) rather than reverting to 'NoStrategy'.
instance Mergeable (Logs 'U.S) where
  rootStrategy = SimpleStrategy $ \_ (Logs a) (Logs b) -> Logs (a <> b)

-- | Concrete, reachable warnings across all valid (Right) universes of a
-- symbolic run.
--
-- 'toGuardedList' assigns every universe i a fully path-qualified, mutually
-- exclusive guard gᵢ. A warning key k fires under @gᵢ .&& cond@ where @cond@ is
-- its per-key condition in that universe; conditions for the same key are
-- OR-combined across universes. A key is real iff that disjunction is
-- satisfiable. Error (Left) universes carry no warnings: the warning writer
-- sits above the bottom error layer, so its output is discarded on a thrown
-- error.
realWarnings :: Union (Either e (Warnings 'U.S)) -> IO [DiagnosticKey]
realWarnings result =
  let firing = Map.toList $ Map.fromListWith (.||)
        [ (key, g .&& cond)
        | (g, Right (Warnings w)) <- toGuardedList result
        , (key, cond) <- Map.toList w
        ]
      sat cond = do
        outcome <- solve z3 cond
        pure $ case outcome of
          Left Unsat -> False
          _          -> True
  in map fst <$> filterM (sat . snd) firing

--------------------------------------------------------------------------------
-- Execution Step Tree
--------------------------------------------------------------------------------

-- | Semantic label for execution trace nodes.
data StepLabel
  = StepProgram
  | StepControl String
  | StepAction String
  | StepTable String
  | StepParserState String
  | StepStatement
  deriving (Eq, Show, Generic)

-- | Execution step tree for tracing control flow.
-- Records source location, child steps, optional pre-state, post-state, and an
-- optional semantic label for begin/end localization.
data Step mode a = Step
  { stepLoc :: Maybe P4.Location
  , stepChildren :: [Step mode a]
  , stepBefore :: Maybe a
  , stepAfter :: a
  , stepLabel :: Maybe StepLabel
  }

-- | Mergeable instance for Step in concrete mode.
-- In concrete mode, there's no symbolic branching, so we use NoStrategy.
instance Mergeable (Step 'U.C a) where
  rootStrategy = NoStrategy

-- | Mode-dependent trace forest accumulated by 'TraceT'.
--
-- Concrete execution records top-level step trees. Symbolic execution records
-- no trace data.
type family TraceForest (mode :: U.EvalModeTag) cfg where
  TraceForest 'U.C cfg = [Step 'U.C cfg]
  TraceForest 'U.S cfg = ()

-- | Trace collection layer.
--
-- This is intentionally just 'WriterT' specialized to the mode-dependent trace
-- forest so Grisette's existing transformer instances are reused directly.
type TraceT mode cfg = WriterT (TraceForest mode cfg)

-- | Minimal constraints needed for using the trace writer in the interpreter
-- stack. 'HasTrace' adds the operations for constructing concrete trace nodes.
class
  ( Monoid (TraceForest mode cfg)
  , Mergeable (TraceForest mode cfg)
  ) => TraceC mode cfg

instance TraceC 'U.C cfg
instance TraceC 'U.S cfg

class
  ( forall cfg. TraceC mode cfg
  ) => TraceMode mode

instance TraceMode 'U.C
instance TraceMode 'U.S

--------------------------------------------------------------------------------
-- Mode Constraint
--------------------------------------------------------------------------------

$(U.genUnifiedFunInstance "StatefulFunMode" [U.UInteger, U.UBool])
$(U.genUnifiedFunInstance "StatefulFunMode" [U.UInteger, U.UInteger])

class
  ( U.EvalModeBase mode
  , U.EvalModeInteger mode
  , U.EvalModeBV mode
  , StatefulFunModeFunUIntegerUBool mode
  , StatefulFunModeFunUIntegerUInteger mode
  ) => StatefulFunMode mode

instance StatefulFunMode 'U.C
instance StatefulFunMode 'U.S

-- | Base constraint for evaluation mode.
-- Provides mode dispatch and basic symbolic types.
-- Does NOT include EvalModeBV/EvalModeInteger which have quantified constraints
-- that require SafeDiv etc. to hold for ALL suitable monads.
type EvalMode mode =
  ( U.EvalModeBase mode
  , StatefulFunMode mode
  , TraceMode mode
  , Mergeable (Value mode)
  , Mergeable (Bound mode)
  , Mergeable (Warnings mode)
  , Mergeable (Logs mode)
  )

-- | Full constraint including BV and Integer operations.
-- Use this in code that performs arithmetic that can fail (division, etc.)
-- The quantified constraints in EvalModeBV/EvalModeInteger require a monadic context.
type EvalModeFull mode =
  ( EvalMode mode
  , U.EvalModeBV mode
  , U.EvalModeInteger mode
  )

type EvalModeStateful mode = EvalModeFull mode

-- | Mode-dependent trace type.
--
-- Concrete execution keeps a full 'Step' tree. Symbolic execution uses unit so
-- proof paths do not allocate or merge traces.
class (TraceC mode cfg, Mergeable (TraceOf mode cfg)) => HasTrace mode cfg where
  type TraceOf mode cfg

  mkTraceNode ::
    Maybe StepLabel ->
    Maybe P4.Location ->
    TraceForest mode cfg ->
    Maybe cfg ->
    cfg ->
    TraceForest mode cfg

  emptyTraceRoot ::
    Maybe P4.Location ->
    cfg ->
    TraceOf mode cfg

  selectTraceRoot ::
    TraceForest mode cfg ->
    TraceOf mode cfg ->
    TraceOf mode cfg

instance HasTrace 'U.C cfg where
  type TraceOf 'U.C cfg = Step 'U.C cfg

  mkTraceNode label loc children before cfg = [Step loc children before cfg label]

  emptyTraceRoot loc cfg = Step loc [] (Just cfg) cfg Nothing

  -- The execution-trace root is the program node. Control-plane configuration
  -- replayed before the packet (an STF @add@ run via @evalBlock \@CPExt@) emits
  -- its own top-level statement siblings, so the forest is not in general a
  -- singleton; pick the 'StepProgram' node and fall back only if none ran.
  selectTraceRoot forest fallback =
    case filter ((== Just StepProgram) . stepLabel) forest of
      (step : _) -> step
      []         -> fallback

instance HasTrace 'U.S cfg where
  type TraceOf 'U.S cfg = ()

  mkTraceNode _ _ _ _ _ = ()

  emptyTraceRoot _ _ = ()

  selectTraceRoot _ fallback = fallback

-- EvalSym Instances (for collapsing Union after symbolic execution)
--------------------------------------------------------------------------------

--------------------------------------------------------------------------------
-- The Interpreter Monad
--------------------------------------------------------------------------------

-- | Non-error control-flow aborts in P4.
--
-- This layer is separate from real interpreter/P4 failures so normal control
-- flow like return/break/continue can preserve state while real errors still
-- use the rollback-style error layer at the bottom of the stack.
data ControlAbort mode
  = AbortReturn (Maybe (Value mode))
  | AbortExit
  | AbortBreak
  | AbortContinue
  | AbortReject P4Error                 -- ^ parser 'reject' / verify failure (§13.5–13.7)
  deriving (Generic)

deriving via (Default (ControlAbort mode))
  instance Mergeable (Value mode) => Mergeable (ControlAbort mode)

-- | The interpreter monad stack.
-- The comments below are intentionally line-by-line because the trace-capture
-- helpers later in this file depend on the exact transformer ordering.
type I (mode :: U.EvalModeTag) context state a = -- Define the main interpreter monad alias parameterized by mode, read-only context, mutable state, and result type.
  ExceptT (ControlAbort mode) -- Outermost layer for structured P4 control-flow aborts such as return, exit, break, and continue.
    (ReaderT context -- Immutable execution context shared by the whole run, such as prepared static information and control-plane configuration.
      (StateT state -- Mutable interpreter state that changes as statements execute and that gets snapshotted into stepBefore and stepAfter.
        (TraceT mode state -- Trace writer layer that accumulates execution-step trees while still sitting below StateT so child state updates survive tracing.
          (WriterT (Warnings mode) -- Warning writer: compact non-fatal warning facts with branch-condition-aware merging.
            (WriterT (Logs mode) -- Log writer: ordered log_msg output events with conservative merging.
              (FreshT -- Fresh-name generation layer used when symbolic execution needs new symbolic identifiers.
                (ExceptT Error (U.BaseMonad mode)))))))) a -- Innermost real-failure layer over the concrete or symbolic base monad; a is the final result type.


--------------------------------------------------------------------------------
-- Running the Monad
--------------------------------------------------------------------------------

-- | Run the interpreter monad with the same value as immutable context and mutable state.
runI :: forall mode state a. EvalMode mode
     => I mode state state a
     -> state
     -> Identifier  -- ^ Identifier prefix for fresh symbolic variables
     -> U.BaseMonad mode (Either Error ((a, state), Warnings mode, Logs mode))
runI action st0 ident =
  runIWithContext @mode action st0 st0 ident

-- | Run the interpreter with an explicit immutable context and mutable state.
runIWithContext :: forall mode context state a. EvalMode mode
     => I mode context state a
     -> context
     -> state
     -> Identifier
     -> U.BaseMonad mode (Either Error ((a, state), Warnings mode, Logs mode))
runIWithContext action context st0 ident =
  fmap
    (fmap (\(((a, state'), _trace), warnings, logs) -> ((a, state'), warnings, logs)))
    (runIWithContextAndTrace @mode action context st0 ident)

-- | Run the interpreter monad and keep the top-level trace forest.
runIWithTrace :: forall mode state a. EvalMode mode
              => I mode state state a
              -> state
              -> Identifier
              -> U.BaseMonad mode (Either Error (((a, state), TraceForest mode state), Warnings mode, Logs mode))
runIWithTrace action st0 ident =
  runIWithContextAndTrace @mode action st0 st0 ident

-- | Run the interpreter with an explicit immutable context and keep trace data.
runIWithContextAndTrace :: forall mode context state a. EvalMode mode
              => I mode context state a
              -> context
              -> state
              -> Identifier
              -> U.BaseMonad mode (Either Error (((a, state), TraceForest mode state), Warnings mode, Logs mode))
runIWithContextAndTrace action context st0 ident =
  fmap
    (\case
      Left err ->
        Left err
      Right ((((Left abort, _state'), _trace), _warnings), _logs) ->
        Left . Right $
          case abort of
            AbortReturn _ ->
              InterpError "return statement escaped its enclosing function/action/control"
            AbortExit ->
              InterpError "exit statement escaped its enclosing control"
            AbortBreak ->
              InterpError "break statement escaped its enclosing loop"
            AbortContinue ->
              InterpError "continue statement escaped its enclosing loop"
            AbortReject p4err ->
              InterpError $ "reject/verify escaped its enclosing parser: " <> show p4err
      Right ((((Right a, state'), traceForest), warnings), logs) ->
        Right (((a, state'), traceForest), warnings, logs)) $
    runExceptT (runFreshT (runWriterT (runWriterT (runWriterT (runStateT (runReaderT (runExceptT action) context) st0)))) ident)

-- | Read the immutable execution context associated with the current run.
askEvalContext :: forall mode context state. EvalMode mode => I mode context state context
askEvalContext = lift ask

-- | Temporarily adjust the immutable execution context for a sub-computation.
localEvalContext :: forall mode context state a. EvalMode mode
                 => (context -> context) -> I mode context state a -> I mode context state a
localEvalContext f action =
  ExceptT $ local f (runExceptT action)

--------------------------------------------------------------------------------
-- Unified Monad Operations
----------------------------------------------------------------------------

-- | Unified modify that works in both modes.
-- Uses Grisette's mrgModify' which applies TryMerge for proper path merging.
-- The @mode type application is accepted but the mode is inferred from context.
mrgModify' :: forall mode context state. (EvalMode mode, Mergeable state, TraceC mode state)
           => (state -> state) -> I mode context state ()
mrgModify' = GState.mrgModify'

throwControl :: EvalMode mode => ControlAbort mode -> I mode context state a
throwControl = throwError

catchControl
  :: EvalMode mode
  => I mode context state a
  -> (ControlAbort mode -> I mode context state a)
  -> I mode context state a
catchControl = catchError

throwRealError :: EvalMode mode => Error -> I mode context state a
throwRealError err =
  ExceptT $ ReaderT $ \_context -> StateT $ \_state -> throwError err

tellTrace :: forall mode context state. (EvalMode mode, HasTrace mode state)
          => TraceForest mode state -> I mode context state ()
tellTrace forest = lift $ lift $ lift $ tell forest

captureTrace :: forall mode context state a. (EvalMode mode, HasTrace mode state)
             => I mode context state a -> I mode context state (a, TraceForest mode state)
captureTrace action = do
  (result, forest) <- captureTraceResult @mode @context @state action -- Run the child action while capturing any trace nodes it emits as a separate forest.
  case result of -- Inspect whether the child finished normally or escaped via structured control flow.
    Left abort -> throwControl abort -- Re-throw return/break/continue/exit instead of hiding it from callers of captureTrace.
    Right a -> return (a, forest) -- On normal completion, expose both the child result and the captured child trace forest.

captureTraceResult
  :: forall mode context state a. (EvalMode mode, HasTrace mode state) -- Require the usual interpreter mode constraints plus the ability to construct mode-specific trace nodes.
  => I mode context state a -- Accept any interpreter computation whose emitted trace we want to intercept.
  -> I mode context state (Either (ControlAbort mode) a, TraceForest mode state) -- Return the child's normal-or-control-abort result alongside the exact trace forest it emitted.
captureTraceResult action = -- Run the child computation while capturing its trace output as data rather than letting it escape directly to the parent writer.
  ExceptT $ ReaderT $ \context -> StateT $ \state0 -> -- Manually unpack the outer transformer layers so we can run the child with explicit context and initial state.
    censor (const mempty) $ do -- Suppress the child's emitted trace from the surrounding writer because we want to reattach it as children of a parent node.
      ((result, state1), forest) <- -- Destructure the listened computation into child result, child final state, and child-written trace forest.
        listen (runStateT (runReaderT (runExceptT action) context) state0) -- Run the child from the supplied context and initial state while listen captures exactly what it told the trace writer.
      return (Right (result, forest), state1) -- Preserve the child's final state in the outer StateT and return the child result plus captured forest as ordinary data.

traceNode :: forall mode context state a. (EvalMode mode, HasTrace mode state)
          => Maybe P4.Location -> I mode context state a -> I mode context state a
traceNode = traceNodeLabeled Nothing

traceNodeLabeled :: forall mode context state a. (EvalMode mode, HasTrace mode state)
          => Maybe StepLabel -> Maybe P4.Location -> I mode context state a -> I mode context state a -- Wrap a computation in one trace node, optionally giving that node a semantic label.
traceNodeLabeled label loc action = do
  state0 <- get -- Snapshot the pre-state that will become stepBefore for the node we are about to build.
  (result, children) <- captureTraceResult @mode @context @state action -- Run the child, keep its final state in StateT, and collect every trace node it emitted as this node's children.
  stAfter <- get -- Read the post-state after the child has run; this becomes stepAfter for the node.
  tellTrace @mode @context @state (mkTraceNode @mode label loc children (Just state0) stAfter) -- Emit exactly one wrapper trace node with this location, label, captured children, and before/after states.
  case result of -- Only after emitting the wrapper node do we decide whether the child returned normally or escaped via control flow.
    Left abort -> throwControl abort -- Re-throw structured control flow so callers observe the same semantics while still retaining the emitted trace node.
    Right a -> return a -- If the child completed normally, return its value unchanged after recording the wrapper step.

tellWarnings
  :: forall mode context state. EvalMode mode
  => Warnings mode -> I mode context state ()
tellWarnings warnings = lift $ lift $ lift $ lift $ tell warnings

tellLogs
  :: forall mode context state. EvalMode mode
  => Logs mode -> I mode context state ()
tellLogs logs = lift $ lift $ lift $ lift $ lift $ tell logs

emitUndefinedBehavior
  :: forall mode context state. EvalMode mode
  => String -> Maybe P4.Location -> U.GetBool mode -> I mode context state ()
emitUndefinedBehavior field loc cond =
  tellWarnings @mode @context @state $ Warnings $
    Map.singleton (loc, UndefinedHeaderRead field) cond

emitArrayOOB
  :: forall mode context state. EvalMode mode
  => String -> Maybe P4.Location -> U.GetBool mode -> I mode context state ()
emitArrayOOB name loc cond =
  tellWarnings @mode @context @state $ Warnings $
    Map.singleton (loc, ArrayIndexOutOfBounds name) cond

emitHeaderStackOOB
  :: forall mode context state. EvalMode mode
  => String -> Maybe P4.Location -> U.GetBool mode -> I mode context state ()
emitHeaderStackOOB name loc cond =
  tellWarnings @mode @context @state $ Warnings $
    Map.singleton (loc, HeaderStackOutOfBounds name) cond

emitLog
  :: forall mode context state. EvalMode mode
  => Maybe P4.Location -> U.GetData mode String -> Maybe (Value mode) -> I mode context state ()
emitLog loc msg payload =
  tellLogs @mode @context @state $ Logs [LogEntry loc msg payload]


--------------------------------------------------------------------------------
-- Error Context Annotation
--------------------------------------------------------------------------------

-- | Error context annotation operator (like Parsec's <?>)
-- Wraps errors with additional context information for better error messages.
(<?>) :: forall mode context state a. (EvalMode mode, TraceC mode state)
      => I mode context state a -> String -> I mode context state a
m <?> ctx = ExceptT $ ReaderT $ \context -> StateT $ \state0 ->
    runStateT (runReaderT (runExceptT m) context) state0 `catchError` \err ->
      throwError $ case err of
        Right interpErr -> Right (ErrorContext ctx interpErr)
        Left p4Err -> Left p4Err  -- P4 errors pass through unchanged

infixl 0 <?>

-- | Catch a real ('Error'-layer) failure at the innermost 'ExceptT' and reify it
-- as a value, recovering the pre-state. This is the dual of 'throwRealError'\/the
-- '<?>' unwrap pattern: instead of re-throwing, a thrown 'Error' on a symbolic
-- leaf is converted to @Left err@ and that leaf resumes from @state0@ (the state
-- before @m@ ran), so the surrounding computation never collapses to a bottom
-- 'Left'. Success leaves yield @Right a@ with their advanced state; structured
-- 'ControlAbort's pass through untouched. Catching is per-leaf (the bottom
-- @ExceptT Error (BaseMonad)@ short-circuits per 'Union' branch), so on a mixed
-- union the error branches recover to @state0@ while the success branches keep
-- their post-state.
catchRealError
  :: forall mode context state a. (EvalMode mode, TraceC mode state)
  => I mode context state a
  -> I mode context state (Either Error a)
catchRealError m = ExceptT $ ReaderT $ \context -> StateT $ \state0 ->
    fmap (\(ctlOrA, state1) -> (fmap Right ctlOrA, state1))
         (runStateT (runReaderT (runExceptT m) context) state0)
      `catchError` \err -> pure (Right (Left err), state0)
