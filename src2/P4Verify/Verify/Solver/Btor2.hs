{-# LANGUAGE GHC2024 #-}

-- | Lower a single-step transition system + a safety invariant to the BTOR2
-- word-level format, for Pono (and any other BTOR2 model checker).
--
-- BTOR2 is a line-based SSA graph over bit-vectors and bit-vector arrays only:
-- there is no unbounded @Int@ sort and no constant-array node. The encoder is
-- therefore total over 'SmvExpr' but FAILS LOUD ('Left') on anything outside the
-- bit-vector\/array fragment (an @Int@-sorted lane, a @toint@, a free constant
-- array) — the portfolio then falls back to the CHC\/nuXmv routes, which do have
-- a theory of integers.
--
-- Each latched lane (state, label, frozen) becomes a @state@ node; its @init@
-- and @next@ are emitted as separate lines over the current-state graph; a
-- frozen lane gets @next S S@ (held constant). The safety property @good@ over
-- the label lanes is negated into a single @bad@ node — BTOR2 is safety-native,
-- so @bad@ unreachable ⇔ the property holds.
module Verify.Solver.Btor2
  ( encodeBtor2
  , encodeBtor2Gba
  , renderBtor2
  , renderBtor2Gba
  ) where

import Control.Monad (foldM, replicateM, unless)
import Control.Monad.State.Strict (StateT, gets, lift, modify', runStateT)
import Data.List (nub)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Verify.Buchi (Gba(..), Lit(..))
import Verify.NuXmv.Model
  ( StepConstraint(..)
  , StepDomain(..)
  , StepFrozenVar(..)
  , StepInputVar(..)
  , StepLabel(..)
  , StepStateVar(..)
  , SymbolicStepSystem(..)
  )
import Verify.NuXmv.Syntax (SmvExpr(..), SmvType(..))
import Verify.Solver.Backend (Budget(..), Obligation(..))
import Verify.Solver.Tool (Invocation(..))

-- | Build the Pono invocation: write the BTOR2 model to a scratch file and pass
-- it positionally. The engine flag is the backend's policy (see
-- "Verify.Backend.Pono"); here we just name the file.
encodeBtor2 :: SmvExpr -> Obligation -> Either String Invocation
encodeBtor2 good obl = do
  txt <- renderBtor2 good (obSystem obl)
  Right
    Invocation
      { invFiles = [("model.btor2", const txt)]
      , invArgs = \scratch -> ["-e", "ic3sa", scratch "model.btor2"]
      , invStdin = Nothing
      , invTimeout = bSeconds (obBudget obl)
      , invArtifact = Nothing
      }

-- | Build the Pono invocation for the general LTL fallback: encode the product
-- of the step system with the negation GBA of the property, and check its single
-- @justice@ property under Pono's liveness-to-safety reduction (@l2s@) with the
-- array-capable @ic3sa@ safety backend. A fair product lasso refutes the
-- property (@sat@); its absence proves it (@unsat@).
encodeBtor2Gba :: Gba String -> Obligation -> Either String Invocation
encodeBtor2Gba gba obl = do
  txt <- renderBtor2Gba gba (obSystem obl)
  Right
    Invocation
      { invFiles = [("model.btor2", const txt)]
      , invArgs = \scratch ->
          ["-j", "-p", "0", "--justice-translator", "l2s", "-e", "ic3sa", scratch "model.btor2"]
      , invStdin = Nothing
      , invTimeout = bSeconds (obBudget obl)
      , invArtifact = Nothing
      }

--------------------------------------------------------------------------------
-- The BTOR2 builder
--------------------------------------------------------------------------------

-- | An SSA builder: a monotone node counter, the emitted lines (reversed), and
-- dedup tables for sorts and constants. Failure is a loud 'Left'.
type B = StateT BtorState (Either String)

data BtorState = BtorState
  { bsNext   :: !Int                  -- ^ next node id (BTOR2 ids start at 1)
  , bsLines  :: [String]              -- ^ emitted lines, newest first
  , bsSorts  :: Map String Int        -- ^ sort key -> sort node id
  , bsConsts :: Map (Int, Integer) Int -- ^ (sort id, value) -> const node id
  }

-- | Variable environment: lane name -> (its @state@\/@input@ node, its type).
type Env = Map String (Int, SmvType)

bail :: String -> B a
bail = lift . Left

-- | Allocate a node id, prepend it to the line body, record it.
emit :: String -> B Int
emit body = do
  i <- gets bsNext
  modify' $ \s -> s { bsNext = i + 1, bsLines = (show i <> " " <> body) : bsLines s }
  pure i

-- | The dedup key + representability check for a type's BTOR2 sort.
sortKey :: SmvType -> Either String String
sortKey = \case
  SmvBoolean        -> Right "bv1"
  SmvUnsignedWord w -> Right ("bv" <> show w)
  SmvSignedWord w   -> Right ("bv" <> show w)
  SmvWordArray iw e -> (\k -> "arr(bv" <> show iw <> "," <> k <> ")") <$> sortKey e
  SmvInteger        -> Left "btor2: unbounded Int sort is not representable"
  SmvSubrange _ _   -> Left "btor2: subrange/Int sort is not representable"
  SmvRangeArray{}   -> Left "btor2: Int-indexed array is not representable"

-- | The bit-width of a (non-array) bit-vector sort.
wordWidth :: SmvType -> Either String Int
wordWidth = \case
  SmvBoolean        -> Right 1
  SmvUnsignedWord w -> Right w
  SmvSignedWord w   -> Right w
  t                 -> Left ("btor2: expected a bit-vector, got " <> show t)

-- | Resolve (memoised) the sort node id for a type.
sortId :: SmvType -> B Int
sortId ty = do
  key <- lift (sortKey ty)
  cached <- gets (Map.lookup key . bsSorts)
  case cached of
    Just i -> pure i
    Nothing -> do
      i <- case ty of
        SmvWordArray iw e -> do
          ii <- sortId (SmvUnsignedWord iw)
          ei <- sortId e
          emit ("sort array " <> show ii <> " " <> show ei)
        _ -> do
          w <- lift (wordWidth ty)
          emit ("sort bitvec " <> show w)
      modify' $ \s -> s { bsSorts = Map.insert key i (bsSorts s) }
      pure i

-- | A (memoised) decimal bit-vector constant, value reduced into the width.
constWord :: Int -> Integer -> B Int
constWord w v = do
  sid <- sortId (SmvUnsignedWord w)
  let val = v `mod` (2 ^ w)
  cached <- gets (Map.lookup (sid, val) . bsConsts)
  case cached of
    Just i -> pure i
    Nothing -> do
      i <- emit ("constd " <> show sid <> " " <> show val)
      modify' $ \s -> s { bsConsts = Map.insert (sid, val) i (bsConsts s) }
      pure i

constBool :: Bool -> B Int
constBool b = constWord 1 (if b then 1 else 0)

-- | Assert two types share a BTOR2 sort.
checkSort :: String -> SmvType -> SmvType -> B ()
checkSort what a b = do
  ka <- lift (sortKey a)
  kb <- lift (sortKey b)
  unless (ka == kb) $ bail (what <> ": sort mismatch " <> show a <> " vs " <> show b)

-- | Project a rendered term to a 1-bit node, or fail.
asBit1 :: String -> (Int, SmvType) -> B Int
asBit1 what (s, t) = do
  w <- lift (wordWidth t)
  if w == 1 then pure s else bail (what <> ": expected a 1-bit value, got width " <> show w)

-- | Render an 'SmvExpr' over the current-state graph, returning its node id and
-- inferred type. Type-directed exactly as the SMT-LIB renderer, but emitting
-- BTOR2 nodes: signedness picks @ult@\/@slt@, @udiv@\/@sdiv@, @srl@\/@sra@.
term :: Env -> SmvExpr -> B (Int, SmvType)
term env = go
  where
    go :: SmvExpr -> B (Int, SmvType)
    go = \case
      SmvVar n  -> maybe (bail ("btor2: unbound variable " <> n)) pure (Map.lookup n env)
      SmvNext n -> bail ("btor2: unexpected next-state reference to " <> n)
      SmvBool b -> (\i -> (i, SmvBoolean)) <$> constBool b
      SmvInt _  -> bail "btor2: unbounded Int literal is not representable"
      SmvUnsignedWordConst w v -> (\i -> (i, SmvUnsignedWord w)) <$> constWord w v
      SmvSignedWordConst w v   -> (\i -> (i, SmvSignedWord w)) <$> constWord w v

      SmvNot e  -> do s <- bit1 "not" e; opNode SmvBoolean "not" [s]
      SmvAnd es -> naryBool "and" True es
      SmvOr es  -> naryBool "or" False es

      SmvEq a b  -> cmpEq "eq" a b
      SmvNeq a b -> cmpEq "neq" a b
      SmvLt a b  -> ordCmp "ult" "slt" a b
      SmvLe a b  -> ordCmp "ulte" "slte" a b

      SmvAdd a b -> arith "add" a b
      SmvSub a b -> arith "sub" a b
      SmvMul a b -> arith "mul" a b
      SmvDiv a b -> arithSigned "udiv" "sdiv" a b
      SmvMod a b -> arithSigned "urem" "srem" a b
      SmvNeg e   -> do (s, t) <- go e; _ <- lift (wordWidth t); opNode t "neg" [s]

      SmvShiftLeft a b  -> bvBin "sll" a b
      SmvShiftRight a b -> do
        (sa, ta) <- go a
        (sb, tb) <- go b
        _ <- lift (wordWidth ta)
        checkSort ">>" ta tb
        opNode ta (if isSigned ta then "sra" else "srl") [sa, sb]
      SmvBvAnd a b -> bvBin "and" a b
      SmvBvOr a b  -> bvBin "or" a b
      SmvBvXor a b -> bvBin "xor" a b
      SmvBvNot e   -> do (s, t) <- go e; _ <- lift (wordWidth t); opNode t "not" [s]

      SmvConcat a b -> do
        (sa, ta) <- go a
        (sb, tb) <- go b
        wa <- lift (wordWidth ta)
        wb <- lift (wordWidth tb)
        opNode (SmvUnsignedWord (wa + wb)) "concat" [sa, sb]
      SmvSelect e hi lo -> do
        (s, t) <- go e
        _ <- lift (wordWidth t)
        let ty = SmvUnsignedWord (hi - lo + 1)
        sid <- sortId ty
        i <- emit ("slice " <> show sid <> " " <> show s <> " " <> show hi <> " " <> show lo)
        pure (i, ty)
      SmvResize e w -> do
        (s, t) <- go e
        resizeTo (if isSigned t then SmvSignedWord w else SmvUnsignedWord w) (s, t)
      SmvSigned e   -> do (s, t) <- go e; w <- lift (wordWidth t); pure (s, SmvSignedWord w)
      SmvUnsigned e -> do (s, t) <- go e; w <- lift (wordWidth t); pure (s, SmvUnsignedWord w)
      SmvSignedWordCast w e   -> do (s, t) <- go e; resizeTo (SmvSignedWord w) (s, t)
      SmvUnsignedWordCast w e -> do (s, t) <- go e; resizeTo (SmvUnsignedWord w) (s, t)

      SmvToInt _ -> bail "btor2: toint (bit-vector to Int) is not representable"
      SmvBoolCast e -> do
        (s, t) <- go e
        case t of
          SmvBoolean        -> pure (s, SmvBoolean)
          SmvUnsignedWord 1 -> pure (s, SmvBoolean)
          SmvSignedWord 1   -> pure (s, SmvBoolean)
          _                 -> bail "btor2 bool(): operand is not a 1-bit word"
      SmvWord1 e -> do s <- bit1 "word1" e; pure (s, SmvUnsignedWord 1)

      SmvIte c t f -> do
        sc <- bit1 "ite" c
        (st, tt) <- go t
        (sf, tf) <- go f
        checkSort "ite" tt tf
        opNode tt "ite" [sc, st, sf]

      SmvRead arr idx -> do
        (sa, ta) <- go arr
        (si, ti) <- go idx
        (elemTy, idxTy) <- arrayParts ta
        checkSort "read-index" idxTy ti
        opNode elemTy "read" [sa, si]
      SmvWrite arr idx v -> do
        (sa, ta) <- go arr
        (si, ti) <- go idx
        (sv, tv) <- go v
        (elemTy, idxTy) <- arrayParts ta
        checkSort "write-index" idxTy ti
        checkSort "write-value" elemTy tv
        opNode ta "write" [sa, si, sv]
      SmvConstArray _ _ -> bail "btor2: a constant array is only allowed as a state initialiser"

    -- emit one operation node with an explicit result sort
    opNode :: SmvType -> String -> [Int] -> B (Int, SmvType)
    opNode ty op args = do
      sid <- sortId ty
      i <- emit (unwords (op : show sid : map show args))
      pure (i, ty)

    bit1 :: String -> SmvExpr -> B Int
    bit1 what e = asBit1 what =<< go e

    isSigned = \case SmvSignedWord _ -> True; _ -> False

    arrayParts = \case
      SmvWordArray iw e -> pure (e, SmvUnsignedWord iw)
      t                 -> bail ("btor2: expected an array sort, got " <> show t)

    -- adjust a bit-vector's width: identity / slice down / (s)ext up
    resizeTo outTy (s, t) = do
      cw <- lift (wordWidth t)
      tw <- lift (wordWidth outTy)
      if tw == cw
        then pure (s, outTy)
        else do
          sid <- sortId outTy
          i <-
            if tw < cw
              then emit ("slice " <> show sid <> " " <> show s <> " " <> show (tw - 1) <> " 0")
              else emit ((if isSigned t then "sext" else "uext") <> " " <> show sid <> " " <> show s <> " " <> show (tw - cw))
          pure (i, outTy)

    -- same-op, same-sort word arithmetic (add/sub/mul)
    arith op a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      _ <- lift (wordWidth ta)
      checkSort op ta tb
      opNode ta op [sa, sb]

    -- signed/unsigned-split arithmetic (div/mod)
    arithSigned uOp sOp a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      checkSort "arith" ta tb
      op <- case ta of
        SmvUnsignedWord _ -> pure uOp
        SmvSignedWord _   -> pure sOp
        _                 -> bail ("btor2: arithmetic on unsupported sort " <> show ta)
      opNode ta op [sa, sb]

    -- signed/unsigned-split comparison (-> 1-bit)
    ordCmp uOp sOp a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      checkSort "ord" ta tb
      op <- case ta of
        SmvUnsignedWord _ -> pure uOp
        SmvSignedWord _   -> pure sOp
        SmvBoolean        -> pure uOp
        _                 -> bail ("btor2: comparison on unsupported sort " <> show ta)
      opNode SmvBoolean op [sa, sb]

    cmpEq op a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      checkSort op ta tb
      opNode SmvBoolean op [sa, sb]

    -- same-sort bit-vector binary op, result same sort (sll/and/or/xor)
    bvBin op a b = do
      (sa, ta) <- go a
      (sb, tb) <- go b
      _ <- lift (wordWidth ta)
      checkSort op ta tb
      opNode ta op [sa, sb]

    naryBool op emptyVal es = case es of
      [] -> (\i -> (i, SmvBoolean)) <$> constBool emptyVal
      _ -> do
        ids <- traverse (bit1 op) es
        case ids of
          (x : xs) -> (\i -> (i, SmvBoolean)) <$> foldM (\acc y -> fst <$> opNode SmvBoolean op [acc, y]) x xs
          []       -> bail "btor2: empty n-ary boolean"

--------------------------------------------------------------------------------
-- Whole-system rendering
--------------------------------------------------------------------------------

-- | Run a BTOR2 builder: declare the whole step system, then let the caller
-- emit the property tail (@bad@ for safety, @justice@ for the automaton
-- product) over the resulting environment.
runBuild :: SymbolicStepSystem -> (Env -> B ()) -> Either String String
runBuild system k =
  (\(_, st) -> unlines (reverse (bsLines st)))
    <$> runStateT (emitSystem system >>= k) (BtorState 1 [] Map.empty Map.empty)

-- | Declare every lane (state\/label\/frozen\/input), emit each lane's @init@ and
-- @next@ and the domain constraints, and return the name→node environment. The
-- property tail is the caller's: 'renderBtor2' adds a @bad@ node, 'renderBtor2Gba'
-- the automaton product and a @justice@ node.
emitSystem :: SymbolicStepSystem -> B Env
emitSystem system = do
  stateNodes <- traverse declStateWithInit states
  labelNodes <- traverse declLabelWithInit labels
  frozenNodes <- traverse (\f -> declare "state" (sfvType f)) frozen
  inputNodes <- traverse (\i -> declare "input" (sivType i)) inputs
  let env =
        Map.fromList $
          [ (ssvName s, n) | (s, n) <- zip states stateNodes ]
            ++ [ (slName l, n) | (l, n) <- zip labels labelNodes ]
            ++ [ (sfvName f, n) | (f, n) <- zip frozen frozenNodes ]
            ++ [ (sivName i, n) | (i, n) <- zip inputs inputNodes ]

  sequence_ [ nextState env s n | (s, n) <- zip states stateNodes ]
  sequence_ [ nextLabel env l n | (l, n) <- zip labels labelNodes ]
  sequence_ [ holdConstant f n | (f, n) <- zip frozen frozenNodes ]
  mapM_ (constrain env) (sdConstraints (sssDomain system))
  pure env
  where
    states = sssStateVars system
    labels = sssLabels system
    frozen = sssFrozenVars system
    inputs = sssInputVars system

    declare kind ty = do
      sid <- sortId ty
      n <- emit (kind <> " " <> show sid)
      pure (n, ty)

    -- BTOR2 requires a state's id to exceed its init value's id, so the init
    -- constant must be emitted *before* the @state@ node. Inits are constants
    -- (P4 lane seeds); a non-constant initialiser fails loud.
    declStateWithInit s = do
      sid <- sortId (ssvType s)
      case ssvInit s of
        Nothing -> do
          n <- emit ("state " <> show sid)
          pure (n, ssvType s)
        Just e -> do
          v <- initConst (ssvType s) e
          n <- emit ("state " <> show sid)
          _ <- emit ("init " <> show sid <> " " <> show n <> " " <> show v)
          pure (n, ssvType s)

    declLabelWithInit l = do
      sid <- sortId SmvBoolean
      v <- constBool (slInitial l)
      n <- emit ("state " <> show sid)
      _ <- emit ("init " <> show sid <> " " <> show n <> " " <> show v)
      pure (n, SmvBoolean)

    -- a literal lane seed; an array seeded to a constant uses the all-cells form
    initConst ty e = case (ty, e) of
      (SmvWordArray _ elemTy, SmvConstArray _ cell) -> litConst elemTy cell
      _                                             -> litConst ty e

    litConst ty e = case e of
      SmvUnsignedWordConst w v -> checkSort "init" ty (SmvUnsignedWord w) >> constWord w v
      SmvSignedWordConst w v   -> checkSort "init" ty (SmvSignedWord w) >> constWord w v
      SmvBool b                -> checkSort "init" ty SmvBoolean >> constBool b
      _                        -> bail "btor2: only constant state initialisers are supported"

    nextState env s (n, ty) = do
      sid <- sortId ty
      (v, tv) <- term env (ssvNext s)
      checkSort ("next " <> ssvName s) ty tv
      _ <- emit ("next " <> show sid <> " " <> show n <> " " <> show v)
      pure ()

    nextLabel env l (n, _) = do
      sid <- sortId SmvBoolean
      v <- asBit1 ("label-next " <> slName l) =<< term env (slNext l)
      _ <- emit ("next " <> show sid <> " " <> show n <> " " <> show v)
      pure ()

    holdConstant _ (n, ty) = do
      sid <- sortId ty
      _ <- emit ("next " <> show sid <> " " <> show n <> " " <> show n)
      pure ()

    constrain env c = do
      v <- asBit1 ("constraint " <> scName c) =<< term env (scExpr c)
      _ <- emit ("constraint " <> show v)
      pure ()

-- | The pure BTOR2 text for a step system and its safety invariant @good@ (over
-- the label lanes; see "Verify.Solver.Safety"). The property is the @bad@ node
-- @¬good@.
renderBtor2 :: SmvExpr -> SymbolicStepSystem -> Either String String
renderBtor2 good system = runBuild system $ \env -> do
  g <- asBit1 "property" =<< term env good
  sidB <- sortId SmvBoolean
  ng <- emit ("not " <> show sidB <> " " <> show g)
  _ <- emit ("bad " <> show ng)
  pure ()

-- | The pure BTOR2 text for the product of a step system with the negation GBA
-- @gba@ of a property (@gba@ accepts exactly the violating runs). The automaton
-- state is a one-hot bank of @state@ latches whose @next@ is a guessed @input@
-- bank, constrained to a single legal accepting run: exactly-one current state,
-- step-0 membership in the initial set (gated by a one-shot @firstStep@ latch),
-- the Baier–Katoen observation guard (the current state's atom literals must
-- equal the live atom valuation), and edge legality of the guessed successor.
-- The GBA's generalized-Büchi acceptance becomes one @justice@ node (one
-- condition per acceptance class). Empty acceptance ⇒ every state accepting.
renderBtor2Gba :: Gba String -> SymbolicStepSystem -> Either String String
renderBtor2Gba gba system = runBuild system $ \env -> do
  bsort <- sortId SmvBoolean
  one  <- constBool True
  zero <- constBool False

  let n     = gbaStateCount gba
      atoms = nub [ a | lits <- gbaLabel gba, Lit _ a <- lits ]

      andN a b = emit ("and " <> show bsort <> " " <> show a <> " " <> show b)
      orN  a b = emit ("or " <> show bsort <> " " <> show a <> " " <> show b)
      notN a   = emit ("not " <> show bsort <> " " <> show a)
      anyOf xs = case xs of { [] -> pure zero; (x : ys) -> foldM orN x ys }
      allOf xs = case xs of { [] -> pure one;  (x : ys) -> foldM andN x ys }
      constrainN v = emit ("constraint " <> show v) >> pure ()
      preds i  = [ j | j <- [0 .. n - 1], i `elem` (gbaTrans gba !! j) ]

  -- the live valuation of each closure atom, as a 1-bit node
  atomIds <- Map.fromList <$> traverse (\a -> (,) a <$> (asBit1 "atom" =<< term env (SmvVar a))) atoms
  let atomNode a = maybe (bail ("btor2 gba: unknown atom " <> a)) pure (Map.lookup a atomIds)
      litMatch (Lit pol a) = do s <- atomNode a; if pol then pure s else notN s

  -- one-hot current automaton state (nondeterministic init) + guessed next state
  qs  <- replicateM n (emit ("state " <> show bsort))
  qsN <- replicateM n (emit ("input " <> show bsort))
  sequence_ [ emit ("next " <> show bsort <> " " <> show q <> " " <> show qn) | (q, qn) <- zip qs qsN ]

  -- step-0 ⇒ initial membership, gated by a one-shot firstStep latch (init 1, next 0)
  fs <- emit ("state " <> show bsort)
  _  <- emit ("init " <> show bsort <> " " <> show fs <> " " <> show one)
  _  <- emit ("next " <> show bsort <> " " <> show fs <> " " <> show zero)
  initMember <- anyOf [ qs !! i | i <- gbaInit gba ]
  nfs <- notN fs
  constrainN =<< orN nfs initMember

  -- exactly-one current state: at-least-one ∧ pairwise-at-most-one
  atLeast <- anyOf qs
  atMost  <- allOf =<< sequence [ andN (qs !! i) (qs !! j) >>= notN | i <- [0 .. n - 1], j <- [i + 1 .. n - 1] ]
  constrainN =<< andN atLeast atMost

  -- observation guard: qs_i ⇒ (atoms = ℓ(B_i))
  sequence_
    [ do g  <- allOf =<< traverse litMatch (gbaLabel gba !! i)
         ni <- notN (qs !! i)
         constrainN =<< orN ni g
    | i <- [0 .. n - 1] ]

  -- edge legality: a true guessed successor must have a true current predecessor
  sequence_
    [ do p  <- anyOf [ qs !! j | j <- preds i ]
         ni <- notN (qsN !! i)
         constrainN =<< orN ni p
    | i <- [0 .. n - 1] ]

  -- generalized-Büchi acceptance ⇒ one justice node (empty ⇒ all states accept)
  let classes = case gbaAccept gba of { [] -> [[0 .. n - 1]]; cs -> cs }
  conds <- traverse (\fk -> anyOf [ qs !! i | i <- fk ]) classes
  _ <- emit ("justice " <> show (length conds) <> " " <> unwords (map show conds))
  pure ()
