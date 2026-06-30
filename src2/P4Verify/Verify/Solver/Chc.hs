{-# LANGUAGE GHC2024 #-}

-- | Lower a single-step transition system + a safety invariant to a constrained
-- Horn problem in the SMT-LIB @HORN@ logic, for z3\/Spacer.
--
-- One uninterpreted relation @Inv@ ranges over the latched state — state lanes,
-- observation labels, and the (constant) frozen variables — and three clauses
-- constrain it: initiation pins the seeded lanes and initial labels; consecution
-- threads @ssvNext@\/@slNext@ and the domain conjuncts from the pre-state to the
-- primed post-state; the query asserts that @Inv@ never meets @!good@.
--
-- Decode convention (standard SMT-LIB HORN, not z3's @(query)@ form):
-- @check-sat@ = @sat@ means an inductive invariant interpreting @Inv@ exists, so
-- the property HOLDS; @unsat@ means none exists, so it FAILS.
module Verify.Solver.Chc
  ( encodeChc
  , renderChcScript
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Verify.NuXmv.Model
  ( SymbolicStepSystem(..)
  , StepConstraint(..)
  , StepDomain(..)
  , StepFrozenVar(..)
  , StepInputVar(..)
  , StepLabel(..)
  , StepStateVar(..)
  )
import Verify.NuXmv.Syntax (SmvExpr(..), SmvType(..), notE, smvIdent)
import Verify.Solver.Backend (Budget(..), Obligation(..))
import Verify.Solver.SmtLib (renderTerm, sortOf)
import Verify.Solver.Tool (Invocation(..))

-- | Build the z3 invocation: feed the rendered Horn script on stdin, honour the
-- obligation's wall-clock budget. The verdict is read from z3's stdout.
encodeChc :: SmvExpr -> Obligation -> Either String Invocation
encodeChc good obl = do
  script <- renderChcScript good (obSystem obl)
  Right
    Invocation
      { invFiles = []
      , invArgs = const ["-smt2", "-in"]
      , invStdin = Just script
      , invTimeout = bSeconds (obBudget obl)
      , invArtifact = Nothing
      }

-- | The pure Horn script. @good@ is the safety invariant over label variables
-- (see "Verify.Solver.Safety"); the query negates it.
renderChcScript :: SmvExpr -> SymbolicStepSystem -> Either String String
renderChcScript good system = do
  let states = sssStateVars system
      labels = sssLabels system
      frozen = sssFrozenVars system
      inputs = sssInputVars system

      -- Inv's columns, in a fixed order: latched state lanes, labels, then the
      -- (unchanging) frozen variables. The Bool flag marks the latched columns,
      -- which get a primed copy in the post-state.
      invCols :: [(String, SmvType, Bool)]
      invCols =
        [ (ssvName s, ssvType s, True) | s <- states ]
          ++ [ (slName l, SmvBoolean, True) | l <- labels ]
          ++ [ (sfvName f, sfvType f, False) | f <- frozen ]

      sorts :: Map String SmvType
      sorts =
        Map.fromList $
          [ (n, t) | (n, t, _) <- invCols ]
            ++ [ (sivName i, sivType i) | i <- inputs ]
      env n = Map.lookup n sorts

      curArgs = [ smvIdent n | (n, _, _) <- invCols ]
      nextArgs = [ if latched then prime n else smvIdent n | (n, _, latched) <- invCols ]
      invApp args = "(Inv " <> unwords args <> ")"

      -- binder groups
      baseBinders = [ (smvIdent n, t) | (n, t) <- Map.toList sorts ]
      primedBinders =
        [ (prime (ssvName s), ssvType s) | s <- states ]
          ++ [ (prime (slName l), SmvBoolean) | l <- labels ]

      renderBool what e = do
        (s, t) <- renderTerm env e
        if t == SmvBoolean
          then Right s
          else Left (what <> ": expected Bool, got " <> show t)
      -- Equality of a declared variable (already an SMT symbol) to an expression
      -- of the matching SMT sort.
      assignEq declName declTy e = do
        (s, t) <- renderTerm env e
        if sortOf t == sortOf declTy
          then Right (eqStr declName s)
          else Left ("assignment to " <> declName <> ": sort " <> show t <> " /= " <> show declTy)

  initEqs <-
    sequence $
      [ assignEq (smvIdent (ssvName s)) (ssvType s) e
      | s <- states
      , Just e <- [ssvInit s]
      ]
        ++ [ Right (eqStr (smvIdent (slName l)) (boolLit (slInitial l))) | l <- labels ]
  let initClause = assertForall baseBinders (implyStr (andStr initEqs) (invApp curArgs))

  stateNext <- sequence [ assignEq (prime (ssvName s)) (ssvType s) (ssvNext s) | s <- states ]
  labelNext <-
    sequence
      [ (\rhs -> eqStr (prime (slName l)) rhs) <$> renderBool "label-next" (slNext l)
      | l <- labels
      ]
  domain <- traverse (renderBool "domain") (map scExpr (sdConstraints (sssDomain system)))
  let transBody = andStr ([invApp curArgs] ++ stateNext ++ labelNext ++ domain)
      transClause = assertForall (baseBinders ++ primedBinders) (implyStr transBody (invApp nextArgs))

  badStr <- renderBool "query" (notE good)
  let queryClause = assertForall baseBinders (implyStr (andStr [invApp curArgs, badStr]) "false")
      invDecl = "(declare-fun Inv (" <> unwords [ sortOf t | (_, t, _) <- invCols ] <> ") Bool)"

  Right $
    unlines
      [ "(set-logic HORN)"
      , "(set-option :fp.engine spacer)"
      , invDecl
      , initClause
      , transClause
      , queryClause
      , "(check-sat)"
      ]
  where
    prime n = smvIdent n <> "!"
    eqStr a b = "(= " <> a <> " " <> b <> ")"
    implyStr a b = "(=> " <> a <> " " <> b <> ")"
    boolLit b = if b then "true" else "false"
    andStr = \case
      []  -> "true"
      [x] -> x
      xs  -> "(and " <> unwords xs <> ")"
    assertForall binders body = case binders of
      [] -> "(assert " <> body <> ")"
      _ ->
        "(assert (forall ("
          <> unwords [ "(" <> name <> " " <> sortOf t <> ")" | (name, t) <- binders ]
          <> ") "
          <> body
          <> "))"
