{-# LANGUAGE GHC2024 #-}

-- | VMT (vmt-lib) printer over 'SymbolicStepSystem', for the IC3ia backend.
--
-- Unlike the BTOR2 path (which builds the negation GBA itself and feeds a
-- @justice@\/@bad@ problem), IC3ia consumes the LTL property /natively/ via a
-- @:ltl-property@ annotation whose temporal operators are the predefined
-- @ltl.G@\/@ltl.F@\/@ltl.X@\/@ltl.U@\/@ltl.V@ functions. So this printer emits the
-- transition system plus the LTL formula directly; no automaton product on our
-- side.
--
-- Encoding (vmt-lib: SMT-LIB2 + annotations):
--
--   * each persistent lane ('StepStateVar') and latched label ('StepLabel',
--     boolean) is a state variable: declare @id@ and the primed @id!@, plus
--     @(define-fun .sv_id () S (! id :next id!))@. The current\/next symbol names
--     match "Verify.Solver.SmtLib" exactly (@smvIdent n@ and @smvIdent n ++ "!"@),
--     so 'renderTerm' output drops straight in;
--   * a frozen var ('StepFrozenVar') is a state var pinned by @id! = id@ with no
--     init constraint (free-but-fixed initial value);
--   * an input var ('StepInputVar') is a bare @(declare-fun id () S)@ — IC3ia
--     treats every non-state symbol as a fresh-each-step input;
--   * @init@ conjoins @(= id <ssvInit>)@ over seeded lanes and
--     @(= label <slInitial>)@ over labels;
--   * @trans@ conjoins @(= id! <ssvNext>)@, @(= label! <slNext>)@,
--     @(= frozen! frozen)@, and the domain conjuncts — every RHS is over the
--     pre-step state, matching the IR's simultaneity invariant;
--   * @prop@ is the LTL obligation, atoms being label names, annotated
--     @:ltl-property 0@.
module Verify.Solver.Vmt
  ( encodeVmt
  ) where

import qualified Data.Map.Strict as Map

import Verify.NuXmv.Model
  ( SymbolicStepSystem(..)
  , StepStateVar(..)
  , StepInputVar(..)
  , StepFrozenVar(..)
  , StepLabel(..)
  , stepDomainConjuncts
  )
import Verify.NuXmv.Syntax (SmvExpr(..), SmvType(..), smvIdent)
import Verify.Solver.Backend (Obligation(..))
import Verify.Solver.SmtLib (VarSorts, renderTerm, sortOf)
import Verify.Temporal.Logic (LTL(..))

-- | Lower an LTL obligation to a VMT script for IC3ia, or fail loud ('Left') on
-- an unbound name, an ill-sorted conjunct, or an LTL atom that is not a declared
-- label — never emit an unsound script.
encodeVmt :: Obligation -> Either String String
encodeVmt obl = do
  let sys = obSystem obl
      sorts = varSorts sys
  initBody  <- conj <$> traverse (renderBool sorts . elimToInt sorts) (initConjuncts sys)
  transBody <- conj <$> traverse (renderBool sorts . elimToInt sorts) (transConjuncts sys)
  propBody  <- ltlTerm (labelNames sys) (obSpec obl)
  pure $ unlines $
    concatMap (stateDecl sorts) (stateNames sys)
      ++ map (inputDecl sorts) (sivName <$> sssInputVars sys)
      ++ [ "(define-fun .init () Bool (! " <> initBody <> " :init true))"
         , "(define-fun .trans () Bool (! " <> transBody <> " :trans true))"
         , "(define-fun .prop () Bool (! " <> propBody <> " :ltl-property 0))"
         ]

-- | Names that become VMT state variables (persistent lanes, latched labels,
-- and frozen vars), each declared with a primed companion and a @:next@ binder.
stateNames :: SymbolicStepSystem -> [String]
stateNames sys =
  (ssvName <$> sssStateVars sys)
    ++ (slName <$> sssLabels sys)
    ++ (sfvName <$> sssFrozenVars sys)

labelNames :: SymbolicStepSystem -> [String]
labelNames sys = slName <$> sssLabels sys

-- | Sorts of every free symbol, by raw (pre-'smvIdent') name: lanes, labels
-- (boolean), inputs, frozen.
varSorts :: SymbolicStepSystem -> VarSorts
varSorts sys name = Map.lookup name table
  where
    table =
      Map.fromList $
        [ (ssvName v, ssvType v) | v <- sssStateVars sys ]
          ++ [ (slName l, SmvBoolean) | l <- sssLabels sys ]
          ++ [ (sivName v, sivType v) | v <- sssInputVars sys ]
          ++ [ (sfvName v, sfvType v) | v <- sssFrozenVars sys ]

initConjuncts :: SymbolicStepSystem -> [SmvExpr]
initConjuncts sys =
  [ SmvEq (SmvVar (ssvName v)) e | v <- sssStateVars sys, Just e <- [ssvInit v] ]
    ++ [ SmvEq (SmvVar (slName l)) (SmvBool (slInitial l)) | l <- sssLabels sys ]

transConjuncts :: SymbolicStepSystem -> [SmvExpr]
transConjuncts sys =
  [ SmvEq (SmvNext (ssvName v)) (ssvNext v) | v <- sssStateVars sys ]
    ++ [ SmvEq (SmvNext (slName l)) (slNext l) | l <- sssLabels sys ]
    ++ [ SmvEq (SmvNext (sfvName v)) (SmvVar (sfvName v)) | v <- sssFrozenVars sys ]
    ++ stepDomainConjuncts sys

-- | A state variable: the current symbol, its primed companion, and the
-- @:next@ binder tying them.
stateDecl :: VarSorts -> String -> [String]
stateDecl sorts name =
  let s = sortFor sorts name
      cur = smvIdent name
      nxt = smvIdent name <> "!"
  in [ "(declare-fun " <> cur <> " () " <> s <> ")"
     , "(declare-fun " <> nxt <> " () " <> s <> ")"
     , "(define-fun .sv_" <> cur <> " () " <> s <> " (! " <> cur <> " :next " <> nxt <> "))"
     ]

inputDecl :: VarSorts -> String -> String
inputDecl sorts name =
  "(declare-fun " <> smvIdent name <> " () " <> sortFor sorts name <> ")"

sortFor :: VarSorts -> String -> String
sortFor sorts name = maybe "Bool" sortOf (sorts name)

renderBool :: VarSorts -> SmvExpr -> Either String String
renderBool sorts e = do
  (s, t) <- renderTerm sorts e
  case t of
    SmvBoolean -> Right s
    _          -> Left ("vmt: non-boolean conjunct of sort " <> show t)

-- | LTL over label-name atoms to a VMT term. IC3ia predeclares @ltl.*@.
ltlTerm :: [String] -> LTL String -> Either String String
ltlTerm labels = go
  where
    go = \case
      LTLTrue        -> Right "true"
      LTLFalse       -> Right "false"
      LTLAtom a
        | a `elem` labels -> Right (smvIdent a)
        | otherwise       -> Left ("vmt: LTL atom is not a declared label: " <> a)
      LTLNot a       -> un "not" a
      LTLAnd a b     -> bin "and" a b
      LTLOr a b      -> bin "or" a b
      LTLNext a      -> un "ltl.X" a
      LTLFinally a   -> un "ltl.F" a
      LTLGlobally a  -> un "ltl.G" a
      LTLUntil a b   -> bin "ltl.U" a b
      LTLRelease a b -> bin "ltl.V" a b
    un op a   = (\x -> "(" <> op <> " " <> x <> ")") <$> go a
    bin op a b = (\x y -> "(" <> op <> " " <> x <> " " <> y <> ")") <$> go a <*> go b

conj :: [String] -> String
conj [] = "true"
conj [x] = x
conj xs = "(and " <> unwords xs <> ")"

-- | The integer relation @nat(e) `rel` k@, with the bit-vector operand on the
-- left (so @flipRel@ moves a left-hand constant to the right).
data IntRel = Le | Lt | Ge | Gt | EqR | NeR

-- | Eliminate @SmvToInt@ over an /unsigned bit-vector/ inside (in)equalities by
-- pushing the comparison into the bit-vector domain. MathSAT (IC3ia's backend)
-- has no @bv2nat@, so a surviving @SmvToInt@ over a word would render to an
-- unparseable VMT; this rewrite turns the @nat(e) rel k@, @k rel nat(e)@, and
-- @nat(e1) rel nat(e2)@ shapes (the only ones a @fromIntegral@-of-word produces)
-- into sound bit-vector comparisons. The natural value of a @w@-bit unsigned
-- word lies in @[0, 2^w-1]@, which fixes the saturating cases. Any @SmvToInt@
-- this cannot place in the BV domain is left intact, and the encode then fails
-- loud downstream rather than emitting an unsound term.
elimToInt :: VarSorts -> SmvExpr -> SmvExpr
elimToInt sorts = go
  where
    go e = rewrite (descend e)

    rewrite = \case
      SmvLe a b  -> cmp Le a b
      SmvLt a b  -> cmp Lt a b
      SmvEq a b  -> cmp EqR a b
      SmvNeq a b -> cmp NeR a b
      other      -> other

    cmp rel a b = case (asNat a, asNat b) of
      (Just (e1, w1), Just (e2, w2))
        | w1 == w2  -> bvBoth rel e1 e2
        | otherwise -> rebuild rel a b
      (Just (e, w), Nothing)
        | Just k <- asIntConst b -> natRelConst rel e w k
      (Nothing, Just (e, w))
        | Just k <- asIntConst a -> natRelConst (flipRel rel) e w k
      _ -> rebuild rel a b

    -- nat(e1) rel nat(e2), e1,e2 unsigned same width: unsigned BV comparison
    bvBoth rel e1 e2 = case rel of
      Le  -> SmvLe e1 e2
      Lt  -> SmvLt e1 e2
      Ge  -> SmvLe e2 e1
      Gt  -> SmvLt e2 e1
      EqR -> SmvEq e1 e2
      NeR -> SmvNeq e1 e2

    -- nat(e) rel k, e unsigned w-bit, k an integer constant
    natRelConst rel e w k =
      let hi = 2 ^ w - 1
          bvK = SmvUnsignedWordConst w k
      in case rel of
           Ge | k <= 0    -> SmvBool True
              | k > hi    -> SmvBool False
              | otherwise -> SmvLe bvK e
           Gt | k < 0     -> SmvBool True
              | k >= hi   -> SmvBool False
              | otherwise -> SmvLt bvK e
           Le | k < 0     -> SmvBool False
              | k >= hi   -> SmvBool True
              | otherwise -> SmvLe e bvK
           Lt | k <= 0    -> SmvBool False
              | k > hi    -> SmvBool True
              | otherwise -> SmvLt e bvK
           EqR | k < 0 || k > hi -> SmvBool False
               | otherwise       -> SmvEq e bvK
           NeR | k < 0 || k > hi -> SmvBool True
               | otherwise       -> SmvNeq e bvK

    flipRel = \case Le -> Ge; Lt -> Gt; Ge -> Le; Gt -> Lt; EqR -> EqR; NeR -> NeR
    rebuild rel a b = case rel of
      Le -> SmvLe a b; Lt -> SmvLt a b; Ge -> SmvLe b a; Gt -> SmvLt b a
      EqR -> SmvEq a b; NeR -> SmvNeq a b

    asNat (SmvToInt inner) = case either (const Nothing) (Just . snd) (renderTerm sorts inner) of
      Just (SmvUnsignedWord w) -> Just (inner, w)
      _                        -> Nothing
    asNat _ = Nothing
    asIntConst (SmvInt k) = Just k
    asIntConst _          = Nothing

    -- apply 'go' to immediate sub-expressions
    descend = \case
      SmvNot e            -> SmvNot (go e)
      SmvAnd es           -> SmvAnd (go <$> es)
      SmvOr es            -> SmvOr (go <$> es)
      SmvEq a b           -> SmvEq (go a) (go b)
      SmvNeq a b          -> SmvNeq (go a) (go b)
      SmvLt a b           -> SmvLt (go a) (go b)
      SmvLe a b           -> SmvLe (go a) (go b)
      SmvAdd a b          -> SmvAdd (go a) (go b)
      SmvSub a b          -> SmvSub (go a) (go b)
      SmvMul a b          -> SmvMul (go a) (go b)
      SmvDiv a b          -> SmvDiv (go a) (go b)
      SmvMod a b          -> SmvMod (go a) (go b)
      SmvShiftLeft a b    -> SmvShiftLeft (go a) (go b)
      SmvShiftRight a b   -> SmvShiftRight (go a) (go b)
      SmvNeg e            -> SmvNeg (go e)
      SmvBvAnd a b        -> SmvBvAnd (go a) (go b)
      SmvBvOr a b         -> SmvBvOr (go a) (go b)
      SmvBvXor a b        -> SmvBvXor (go a) (go b)
      SmvBvNot e          -> SmvBvNot (go e)
      SmvConcat a b       -> SmvConcat (go a) (go b)
      SmvSelect e hi lo   -> SmvSelect (go e) hi lo
      SmvResize e w       -> SmvResize (go e) w
      SmvSigned e         -> SmvSigned (go e)
      SmvUnsigned e       -> SmvUnsigned (go e)
      SmvSignedWordCast w e   -> SmvSignedWordCast w (go e)
      SmvUnsignedWordCast w e -> SmvUnsignedWordCast w (go e)
      SmvToInt e          -> SmvToInt (go e)
      SmvBoolCast e       -> SmvBoolCast (go e)
      SmvWord1 e          -> SmvWord1 (go e)
      SmvIte c t f        -> SmvIte (go c) (go t) (go f)
      SmvRead a b         -> SmvRead (go a) (go b)
      SmvWrite a b c      -> SmvWrite (go a) (go b) (go c)
      SmvConstArray ty v  -> SmvConstArray ty (go v)
      leaf                -> leaf
