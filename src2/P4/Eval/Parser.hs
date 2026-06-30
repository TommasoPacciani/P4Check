{-# LANGUAGE GHC2024 #-}

module Eval.Parser
  ( mkParserCalleeWith
  , runParserStateMachineWith
  ) where

import Control.Monad (zipWithM)

import Grisette (mrgReturn, toSym, (.&&), (.||))
import qualified Grisette.Unified as U

import qualified Core as C
import qualified Core as D
import qualified Surface.Ast as CA
import Eval.Bind (BoundScope, installScope)
import Eval.ParserFuel (ParserBound(..), parserBound)
import Eval.Types (EvalOps(..))
import Runtime.BinOp (evalBinOp)
import Runtime.Env
  ( ActionChoice(..), Callable, CallExit(..), ColPattern(..), CPTables(..)
  , ControlPlaneState(..), EvalCStep, EvalI, InstalledEntry(..)
  , TableRules(..), ValueSetEntry(..), ValueSetRules(..), interpError
  , popScope, pushScope, rtControlPlane, rtParserError )
import Runtime.Monad
  ( ControlAbort(..), StepLabel(..), catchControl, get, localEvalContext, mrgModify'
  , throwControl, traceNodeLabeled )
import Foundation.Type (P4Error(..), P4ErrorName(..))
import Runtime.Value (Value(..), Bound, defaultPacketCapacityBytes)

-- | Build a parser-instance callee: bind the apply parameters in a fresh scope,
-- run the state machine with the parser's locals visible (static scoping), and
-- copy out @out@/@inout@ parameters on every exit path. A parser @reject@ (an
-- 'AbortReject' thrown by @verify@, a failed @extract@, or an unmatched @select@)
-- is recorded in the architecture-neutral 'rtParserError' slot and reported as a
-- 'Rejected' termination: the invoker ('callWithArgs') copies out the
-- partially-extracted state and re-raises, so a SUB-parser reject propagates up
-- to the top-level parser stage rather than being swallowed at this boundary.
-- Mapping 'rtParserError' to the arch's @parser_error@ metadata field and
-- applying the reject disposition is the arch entry's job (Phase B). Parallel to
-- 'mkCallee', but its body is a 'D.PState' machine rather than a 'S.Block'.
mkParserCalleeWith :: forall x mode. EvalCStep mode
                   => EvalOps x mode
                   -> ([D.CParam] -> [Bound mode] -> EvalI mode ())
                   -> ([D.Decl x] -> EvalI mode ())
                   -> ([D.CParam] -> EvalI mode [Maybe (Value mode)])
                   -> BoundScope mode             -- ^ defining scope to reinstate
                   -> [(String, D.Decl x)]                  -- ^ decls by name (locals ++ top-level)
                   -> [D.CParam]                            -- ^ apply parameters
                   -> D.ParserDef x
                   -> Callable mode
mkParserCalleeWith ops bindParams evalRuntimeLocals readWritebacks defScope byName params pd argVals = do
  pushScope @mode
  bindParams params argVals
  mrgModify' @mode (\c -> c { rtParserError = Nothing })   -- seed: accepted until a reject says otherwise
  outcome <- (Right <$> localEvalContext (installScope defScope) (do
               evalRuntimeLocals (D.prsLocals pd)
               runParserStateMachineWith ops resolveSub pd))
               `catchControl` (mrgReturn . Left)
  case outcome of
    Right ()             -> finish (Returned VVoid)
    Left (AbortReject e) -> do mrgModify' @mode (\c -> c { rtParserError = Just e })
                               finish (Rejected e)
    Left ab              -> popScope @mode >> throwControl ab
  where
    finish tag = do
      wbs <- readWritebacks params
      popScope @mode
      mrgReturn (tag, wbs)
    -- Resolve a sub-parser apply (now an FQN-named flat parser) to its
    -- definition, for the inter-procedural fuel analysis.
    resolveSub nm = case lookup nm byName of
      Just (D.DParser sub) -> Just sub
      _                    -> Nothing

-- | Drive a parser's state machine from @start@ until @accept@/@reject@, bounded
-- by the statically-computed fuel ('Eval.ParserFuel.parserBound'); an unbounded
-- parser loop is invalid P4 and aborts via 'interpError'. @select@ chooses the
-- next state by symbolic branching ('U.mrgIf') over its cases; @reject@ and an
-- unmatched @select@ throw 'AbortReject' (caught by the parser callee).
runParserStateMachineWith :: forall x mode. EvalCStep mode
                          => EvalOps x mode
                          -> (CA.Name -> Maybe (D.ParserDef x))
                          -> D.ParserDef x
                          -> EvalI mode ()
runParserStateMachineWith ops resolveSub pd = do
  fuel0 <- either interpError (mrgReturn . pbFuel)
             (parserBound (defaultPacketCapacityBytes * 8) resolveSub pd)
  step fuel0 "start"
  where
    evalExpr = eoExpr ops
    evalBlock = eoBlock ops
    demand = eoDemand ops

    findState n = lookup n [ (D.psName s, s) | s <- D.prsStates pd ]

    step :: Int -> CA.Name -> EvalI mode ()
    step f n
      | n == "accept" = mrgReturn ()
      | n == "reject" = throwControl (AbortReject (NamedP4Error (P4ErrorName "NoMatch")))
      | f <= 0        = interpError ("Eval: parser fuel exhausted at state '" ++ n ++ "'")
      | otherwise = case findState n of
          Nothing -> interpError ("Eval: parser has no state '" ++ n ++ "'")
          Just s  -> traceNodeLabeled (Just (StepParserState (D.psName s))) (Just (D.psLoc s)) $ do
            evalBlock (D.psStmts s)
            case D.psTrans s of
              D.TDirect m        -> step (f - 1) m
              D.TSelect keyEs cs -> do keyVals <- mapM (\e -> evalExpr e >>= demand) keyEs
                                       select (f - 1) keyVals cs
              D.TNone            -> interpError ("Eval: parser state '" ++ n ++ "' has no transition")

    -- Try each select case in order; the first whose key-set matches wins
    -- (symbolic branch). No matching case is a reject with error.NoMatch (§13.6).
    select :: Int -> [Value mode] -> [D.SelectCase x] -> EvalI mode ()
    select _ _ [] = throwControl (AbortReject (NamedP4Error (P4ErrorName "NoMatch")))
    select f keyVals (D.SelectCase pats tgt : rest) = do
      cond <- caseCond keyVals pats
      U.mrgIf @mode cond (step f tgt) (select f keyVals rest)

    -- A case matches when every key matches its pattern; a whole-tuple
    -- @default@/@_@ (arity mismatch) matches unconditionally.
    caseCond :: [Value mode] -> [C.KeysetPattern x] -> EvalI mode (U.GetBool mode)
    caseCond keyVals pats
      -- §13.6: a lone value_set spanning the columns matches the column TUPLE
      -- against the set (the non-product set<tuple> case); a per-column value_set
      -- is handled by 'matchKey' in the equal-arity branch below.
      | [C.KSetRef vsName] <- pats, length keyVals /= 1 =
          valueSetMember (C.refName vsName) (VTuple keyVals)
      | length pats == length keyVals =
          foldr (.&&) (toSym True) <$> zipWithM matchKey keyVals pats
      | otherwise = mrgReturn (toSym True)

    matchKey :: Value mode -> C.KeysetPattern x -> EvalI mode (U.GetBool mode)
    matchKey keyVal = \case
      C.KDefault       -> mrgReturn (toSym True)
      C.KDontCare      -> mrgReturn (toSym True)
      C.KValue e       -> evalExpr e >>= comparePattern keyVal
      C.KMask v m      -> do vv <- evalExpr v; mv <- evalExpr m
                             comparePattern keyVal (VTuple [vv, mv])
      C.KRange lo hi   -> do lv <- evalExpr lo; hv <- evalExpr hi
                             comparePattern keyVal (VRange lv hv)
      C.KSetRef vsName -> valueSetMember (C.refName vsName) keyVal

    -- §13.6 value_set membership: the control plane installs up to the set's
    -- capacity of members (minted into 'cpsValueSets' by the control-plane havoc,
    -- the §13.6 dual of a table row). Membership is the disjunction over installed
    -- slots; each slot is matched per column with its 'ColPattern' (exact\/
    -- ternary\/range\/wildcard), so a @match(ternary) member matches as a mask.
    -- An unprogrammed set (no carried members) is empty ⇒ matches nothing.
    valueSetMember :: CA.Name -> Value mode -> EvalI mode (U.GetBool mode)
    valueSetMember vsName keyVal = do
      rt <- get
      case lookup vsName (cpsValueSets (rtControlPlane rt)) of
        Nothing -> mrgReturn (toSym False)
        Just (ValueSetRules es) -> do
          let comps = case keyVal of VTuple vs -> vs; v -> [v]
              slot (ValueSetEntry inst pat)
                | length pat /= length comps = mrgReturn (toSym False)
                | otherwise = do cs <- zipWithM colMatch comps pat
                                 mrgReturn (inst .&& foldr (.&&) (toSym True) cs)
          conds <- mapM slot es
          mrgReturn (foldr (.||) (toSym False) conds)
      where
        colMatch :: Value mode -> ColPattern mode -> EvalI mode (U.GetBool mode)
        colMatch k = \case
          CExact m     -> evalBinOp CA.Eq k m >>= expectBool
          CMask v m    -> do km <- evalBinOp CA.BAnd k m
                             vm <- evalBinOp CA.BAnd v m
                             evalBinOp CA.Eq km vm >>= expectBool
          CRange lo hi -> do a <- evalBinOp CA.GEQ k lo >>= expectBool
                             b <- evalBinOp CA.LEQ k hi >>= expectBool
                             mrgReturn (a .&& b)
          CWild        -> mrgReturn (toSym True)

    -- Parser-specific key/pattern matching (P4 §13.6): exact, range (@a..b@),
    -- ternary mask (@v &&& m@), and finite-set patterns; not shared with table
    -- key matching (P3). Equality/relational checks reuse 'evalBinOp'.
    comparePattern :: Value mode -> Value mode -> EvalI mode (U.GetBool mode)
    comparePattern key patVal = case patVal of
      VDontCare     -> mrgReturn (toSym True)
      VRange lo hi  -> do a <- evalBinOp CA.GEQ key lo >>= expectBool
                          b <- evalBinOp CA.LEQ key hi >>= expectBool
                          mrgReturn (a .&& b)
      VTuple [v, m] -> do km <- evalBinOp CA.BAnd key m
                          vm <- evalBinOp CA.BAnd v m
                          evalBinOp CA.Eq km vm >>= expectBool
      VList vals    -> foldr (.||) (toSym False) <$> mapM (comparePattern key) vals
      _             -> evalBinOp CA.Eq key patVal >>= expectBool

    expectBool :: Value mode -> EvalI mode (U.GetBool mode)
    expectBool (VBool _ b) = mrgReturn b
    expectBool _ = interpError "Eval: parser select comparison did not yield a boolean"
