{-# LANGUAGE GHC2021 #-}

module Main (main) where

import qualified Data.Map.Strict as M
import Data.Map.Strict (Map)
import Data.Maybe (fromMaybe)
import qualified Data.Set as S
import Data.Set (Set)
import Test.Tasty
import Test.Tasty.HUnit

import CTL.CTLStar
import Verify.BDD.Manager
import Verify.BDD.RelProd
import Verify.BDD.Types
import Verify.CTL.BDD
import Verify.Types (VerificationError(..))

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "BDD"
    [ testCase "primitive operations match exhaustive truth-table semantics" testPrimitiveTruthTables
    , testCase "rename and compose match exhaustive substitution semantics" testSubstitutionTruthTables
    , testCase "relational image/preimage match explicit transition semantics" testRelationalProductTruthTables
    , testCase "CTL BDD evaluator matches explicit CTL semantics on a finite graph" testCtlTruthTables
    , testCase "direct greatest fixpoint converges by BDD equality" testGreatestFixpoint
    ]

data Env = Env
  { envX  :: Bool
  , envY  :: Bool
  , envZ  :: Bool
  , envXP :: Bool
  , envYP :: Bool
  , envL  :: Bool
  }
  deriving (Eq, Ord, Show)

data State2 = State2
  { stateX :: Bool
  , stateY :: Bool
  }
  deriving (Eq, Ord, Show)

x, y, z, xp, yp, l :: AbsVar
x = AbsVar 0
y = AbsVar 1
z = AbsVar 2
xp = AbsVar 3
yp = AbsVar 4
l = AbsVar 5

allVars :: [AbsVar]
allVars = [x, y, z, xp, yp, l]

preVars :: [AbsVar]
preVars = [x, y]

postVars :: [AbsVar]
postVars = [xp, yp]

allEnvs :: [Env]
allEnvs =
  [ Env xv yv zv xpv ypv lv
  | xv <- bools
  , yv <- bools
  , zv <- bools
  , xpv <- bools
  , ypv <- bools
  , lv <- bools
  ]

allStates :: [State2]
allStates =
  [State2 xv yv | xv <- bools, yv <- bools]

bools :: [Bool]
bools = [False, True]

newTestManager :: IO BddManager
newTestManager = do
  order <-
    case mkVarOrder [VarBlock "pre" preVars, VarBlock "aux" [z, l], VarBlock "post" postVars] of
      Left err -> assertFailure ("bad BDD order: " ++ show err)
      Right value -> pure value
  managerResult <- newBddManager defaultBddConfig order
  case managerResult of
    Left err -> assertFailure ("could not create BDD manager: " ++ show err)
    Right manager -> pure manager

testPrimitiveTruthTables :: Assertion
testPrimitiveTruthTables = do
  manager <- newTestManager
  xSet <- bddVarMust manager x
  ySet <- bddVarMust manager y
  zSet <- bddVarMust manager z
  notX <- mustBdd "not x" (bddNot manager xSet)
  xAndY <- mustBdd "x && y" (bddAnd manager xSet ySet)
  xOrY <- mustBdd "x || y" (bddOr manager xSet ySet)
  xXorY <- mustBdd "x xor y" (bddApply manager BddXor xSet ySet)
  xImpY <- mustBdd "x -> y" (bddApply manager BddImp xSet ySet)
  xIffY <- mustBdd "x <-> y" (bddApply manager BddIff xSet ySet)
  xDiffY <- mustBdd "x \\ y" (bddDifference manager xSet ySet)
  iteXYZ <- mustBdd "ite x y z" (bddIte manager xSet ySet zSet)
  existsX <- mustBdd "exists x. x && y" (bddExists manager [x] xAndY)
  forallX <- mustBdd "forall x. x || y" (bddForall manager [x] xOrY)
  restrictedTrue <- mustBdd "restrict x true" (bddRestrict manager x True xAndY)
  restrictedFalse <- mustBdd "restrict x false" (bddRestrict manager x False xOrY)
  assertSetSemantics manager "not x" notX (not . envX)
  assertSetSemantics manager "x && y" xAndY (\e -> envX e && envY e)
  assertSetSemantics manager "x || y" xOrY (\e -> envX e || envY e)
  assertSetSemantics manager "x xor y" xXorY (\e -> envX e /= envY e)
  assertSetSemantics manager "x -> y" xImpY (\e -> not (envX e) || envY e)
  assertSetSemantics manager "x <-> y" xIffY (\e -> envX e == envY e)
  assertSetSemantics manager "x \\ y" xDiffY (\e -> envX e && not (envY e))
  assertSetSemantics manager "ite x y z" iteXYZ (\e -> if envX e then envY e else envZ e)
  assertSetSemantics manager "exists x. x && y" existsX envY
  assertSetSemantics manager "forall x. x || y" forallX envY
  assertSetSemantics manager "restrict x true in x && y" restrictedTrue envY
  assertSetSemantics manager "restrict x false in x || y" restrictedFalse envY

testSubstitutionTruthTables :: Assertion
testSubstitutionTruthTables = do
  manager <- newTestManager
  xSet <- bddVarMust manager x
  ySet <- bddVarMust manager y
  zSet <- bddVarMust manager z
  xpSet <- bddVarMust manager xp
  ypSet <- bddVarMust manager yp
  source <- mustBdd "x && !y" $ do
    notY <- bddNot manager ySet
    case notY of
      Left err -> pure (Left err)
      Right set -> bddAnd manager xSet set
  renamed <- mustBdd "rename x->xp y->yp" (bddRename manager [(x, xp), (y, yp)] source)
  composed <- mustBdd "compose x=(z||yp), y=xp" $ do
    zOrYP <- bddOr manager zSet ypSet
    case zOrYP of
      Left err -> pure (Left err)
      Right replacement -> bddCompose manager [(x, replacement), (y, xpSet)] source
  assertSetSemantics manager "rename x->xp y->yp" renamed (\e -> envXP e && not (envYP e))
  assertSetSemantics manager "compose x=(z||yp), y=xp" composed (\e -> (envZ e || envYP e) && not (envXP e))

testRelationalProductTruthTables :: Assertion
testRelationalProductTruthTables = do
  manager <- newTestManager
  relation <- toggleRelation manager
  target <- statesToSet manager (S.fromList [State2 True True, State2 True False])
  source <- statesToSet manager (S.fromList [State2 False True])
  pre <- mustBdd "preImage target" (preImage manager defaultRelProductConfig relation target)
  img <- mustBdd "image source" (image manager defaultRelProductConfig relation source)
  let targetStates = S.fromList [State2 True True, State2 True False]
      expectedPre =
        S.fromList
          [ s
          | s <- allStates
          , any (`S.member` targetStates) (successors s)
          ]
      expectedImage = S.fromList (concatMap successors [State2 False True])
  assertStateSetEq manager "preImage matches explicit predecessors" expectedPre pre
  assertStateSetEq manager "image matches explicit successors" expectedImage img

testCtlTruthTables :: Assertion
testCtlTruthTables = do
  manager <- newTestManager
  relation <- toggleRelation manager
  xSet <- bddVarMust manager x
  ySet <- bddVarMust manager y
  let preE target = mapBddError "test preE" (preImage manager defaultRelProductConfig relation target)
      preA target = do
        universeMinusTarget <- mapBddError "preA complement" (bddDifference manager (bddTrue manager) target)
        case universeMinusTarget of
          Left err -> pure (Left err)
          Right outside -> do
            mayOutside <- preE outside
            case mayOutside of
              Left err -> pure (Left err)
              Right bad -> mapBddError "preA result" (bddDifference manager (bddTrue manager) bad)
      model =
        BddCTLModel
          { bctlManager = manager
          , bctlUniverse = bddTrue manager
          , bctlInitial = bddTrue manager
          , bctlLabel = \atom ->
              pure $
                case atom of
                  "x" -> Right xSet
                  "y" -> Right ySet
                  _ -> Left (VerificationError "test label" ("unknown atom " ++ atom))
          , bctlPreE = preE
          , bctlPreA = preA
          }
  checkCtlFormula manager model "EX x" (CTLStarExistsSucc (CTLStarAtom "x"))
    (explicitEx (S.fromList [s | s <- allStates, stateX s]))
  checkCtlFormula manager model "AX x" (CTLStarAllSucc (CTLStarAtom "x"))
    (explicitAx (S.fromList [s | s <- allStates, stateX s]))
  checkCtlFormula manager model "E y U x" (CTLStarExistsUntil (CTLStarAtom "y") (CTLStarAtom "x"))
    (leastFixpoint S.empty (\cur -> S.union xStates (S.intersection yStates (explicitEx cur))))
  checkCtlFormula manager model "A y U x" (CTLStarAllUntil (CTLStarAtom "y") (CTLStarAtom "x"))
    (leastFixpoint S.empty (\cur -> S.union xStates (S.intersection yStates (explicitAx cur))))
  where
    xStates = S.fromList [s | s <- allStates, stateX s]
    yStates = S.fromList [s | s <- allStates, stateY s]

testGreatestFixpoint :: Assertion
testGreatestFixpoint = do
  manager <- newTestManager
  xSet <- bddVarMust manager x
  ySet <- bddVarMust manager y
  result <-
    mustVerify "greatest fixpoint" $
      bddGreatestFixpoint manager "x && current" (bddTrue manager) $ \current ->
        mapBddError "x && current" (bddAnd manager xSet current)
  case result of
    (set, iterations) -> do
      assertSetSemantics manager "greatest fixpoint x && current == x" set stateXFromEnv
      assertBool "greatest fixpoint should take at least one iteration" (iterations >= 1)
      xAndY <- mustBdd "x && y" (bddAnd manager xSet ySet)
      least <-
        mustVerify "least fixpoint" $
          bddLeastFixpoint manager "y || (x && current)" (bddFalse manager) $ \current -> do
            guarded <- mapBddError "x && current" (bddAnd manager xSet current)
            case guarded of
              Left err -> pure (Left err)
              Right guardedSet -> mapBddError "y || guarded" (bddOr manager ySet guardedSet)
      case least of
        (leastSet, leastIterations) -> do
          assertSetEq manager "least fixpoint y || (x && current) == y" leastSet ySet
          assertBool "least fixpoint should converge" (leastIterations >= 1)
          assertSetSemantics manager "sanity x && y" xAndY (\e -> envX e && envY e)

toggleRelation :: BddManager -> IO PartitionedRelation
toggleRelation manager = do
  xSet <- bddVarMust manager x
  ySet <- bddVarMust manager y
  xpSet <- bddVarMust manager xp
  ypSet <- bddVarMust manager yp
  notX <- mustBdd "not x" (bddNot manager xSet)
  xpIffNotX <- mustBdd "xp <-> !x" (bddApply manager BddIff xpSet notX)
  ypIffY <- mustBdd "yp <-> y" (bddApply manager BddIff ypSet ySet)
  relationSet <- mustBdd "toggle relation" (bddAnd manager xpIffNotX ypIffY)
  pairing <-
    case mkVarPairing preVars postVars of
      Left err -> assertFailure ("bad variable pairing: " ++ show err)
      Right value -> pure value
  case partitionedRelationFromParts manager pairing [] [xpIffNotX, ypIffY, relationSet] of
    Left err -> assertFailure ("bad relation: " ++ show err)
    Right relation -> pure relation

successors :: State2 -> [State2]
successors state =
  [State2 (not (stateX state)) (stateY state)]

explicitEx :: Set State2 -> Set State2
explicitEx target =
  S.fromList [s | s <- allStates, any (`S.member` target) (successors s)]

explicitAx :: Set State2 -> Set State2
explicitAx target =
  S.fromList [s | s <- allStates, all (`S.member` target) (successors s)]

leastFixpoint :: Ord a => Set a -> (Set a -> Set a) -> Set a
leastFixpoint seed step =
  let next = step seed
  in if next == seed then seed else leastFixpoint next step

checkCtlFormula
  :: BddManager
  -> BddCTLModel String
  -> String
  -> CTLStar String
  -> Set State2
  -> Assertion
checkCtlFormula manager model label formula expected = do
  result <- mustVerify label (fmap fst <$> bddSat model formula)
  assertStateSetEq manager label expected result

statesToSet :: BddManager -> Set State2 -> IO AbsSet
statesToSet manager states = do
  cubes <- traverse (stateCube manager) (S.toList states)
  mustBdd "statesToSet" (bddOrMany manager cubes)

stateCube :: BddManager -> State2 -> IO AbsSet
stateCube manager state = do
  xSet <- literal manager x (stateX state)
  ySet <- literal manager y (stateY state)
  mustBdd "stateCube" (bddAnd manager xSet ySet)

literal :: BddManager -> AbsVar -> Bool -> IO AbsSet
literal manager var value = do
  varSet <- bddVarMust manager var
  if value then pure varSet else mustBdd ("not " ++ show var) (bddNot manager varSet)

assertStateSetEq :: BddManager -> String -> Set State2 -> AbsSet -> Assertion
assertStateSetEq manager label expected actual =
  assertSetSemantics manager label actual (\env -> State2 (envX env) (envY env) `S.member` expected)

assertSetEq :: BddManager -> String -> AbsSet -> AbsSet -> Assertion
assertSetEq manager label lhs rhs = do
  lhsSubset <- mustBdd (label ++ " lhs subset rhs") (bddSubsetOf manager lhs rhs)
  rhsSubset <- mustBdd (label ++ " rhs subset lhs") (bddSubsetOf manager rhs lhs)
  assertBool label (lhsSubset && rhsSubset)

assertSetSemantics :: BddManager -> String -> AbsSet -> (Env -> Bool) -> Assertion
assertSetSemantics manager label set expected =
  mapM_ checkEnv allEnvs
  where
    checkEnv env = do
      actual <- evalSet manager set env
      assertEqual (label ++ " at " ++ show env) (expected env) actual

evalSet :: BddManager -> AbsSet -> Env -> IO Bool
evalSet manager set env = do
  restricted <-
    foldl
      ( \current var -> do
          currentSet <- current
          mustBdd ("restrict " ++ show var) (bddRestrict manager var (lookupEnv var env) currentSet)
      )
      (pure set)
      allVars
  if bddIsTrue restricted
    then pure True
    else
      if bddIsFalse restricted
        then pure False
        else assertFailure ("BDD did not reduce to terminal under " ++ show env ++ ": " ++ show restricted)

lookupEnv :: AbsVar -> Env -> Bool
lookupEnv var env =
  fromMaybe
    (error ("unknown test var " ++ show var))
    (M.lookup var (envMap env))

envMap :: Env -> Map AbsVar Bool
envMap env =
  M.fromList
    [ (x, envX env)
    , (y, envY env)
    , (z, envZ env)
    , (xp, envXP env)
    , (yp, envYP env)
    , (l, envL env)
    ]

stateXFromEnv :: Env -> Bool
stateXFromEnv =
  envX

bddVarMust :: BddManager -> AbsVar -> IO AbsSet
bddVarMust manager var =
  mustBdd (show var) (bddVar manager var)

mustBdd :: String -> IO (Either BddError a) -> IO a
mustBdd label action = do
  result <- action
  case result of
    Left err -> assertFailure (label ++ ": " ++ show err)
    Right value -> pure value

mustVerify :: String -> IO (Either VerificationError a) -> IO a
mustVerify label action = do
  result <- action
  case result of
    Left err -> assertFailure (label ++ ": " ++ veContext err ++ ": " ++ veMessage err)
    Right value -> pure value

mapBddError :: String -> IO (Either BddError a) -> IO (Either VerificationError a)
mapBddError context action = do
  result <- action
  pure $ case result of
    Left err -> Left (VerificationError context (show err))
    Right value -> Right value
