{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE LambdaCase #-}

module Main (main) where

import qualified Data.Map.Strict as M
import Data.Maybe (fromMaybe)
import qualified Data.Set as S
import Test.Tasty
import Test.Tasty.HUnit

import Verify.BDD.Manager
import Verify.BDD.RelProd
import Verify.BDD.Types
import Verify.CTLStar.BDDFair
import Verify.CTLStar.GBA
import Verify.Types (VerificationError(..))

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "CTL* BDD fair product"
    [ testCase "F bad over edge labels reaches accepting product states" testFutureEdge
    , testCase "G safe over state labels keeps only states with a safe infinite path" testGlobalState
    , testCase "p U q over state labels matches explicit reachability" testUntilState
    , testCase "multiple acceptance sets require all Emerson-Lei obligations" testGeneralizedFairness
    ]

data AP
  = APBad
  | APSafe
  | APP
  | APQ
  | APA
  | APB
  deriving (Eq, Ord, Show)

data Env = Env
  { envX  :: Bool
  , envXP :: Bool
  }
  deriving (Eq, Ord, Show)

x, xp :: AbsVar
x = AbsVar 0
xp = AbsVar 1

allEnvs :: [Env]
allEnvs =
  [ Env xv xpv
  | xv <- bools
  , xpv <- bools
  ]

bools :: [Bool]
bools = [False, True]

testFutureEdge :: Assertion
testFutureEdge = do
  manager <- newTestManager
  relation <- toggleRelation manager
  xSet <- bddVarMust manager x
  let model =
        BddLTLModel
          { blmManager = manager
          , blmUniverse = bddTrue manager
          , blmRelation = relation
          , blmRelConfig = defaultRelProductConfig
          , blmPathAP = \case
              APBad -> Right (BddEdgeAP xSet)
              other -> Left (VerificationError "test AP" ("unexpected AP " ++ show other))
          }
  result <- mustVerify "F bad" (satExistsGBA model futureBadGBA)
  assertStateSetEq manager "F bad" [False, True] result

testGlobalState :: Assertion
testGlobalState = do
  manager <- newTestManager
  relation <- stableOrRaiseRelation manager
  xSet <- bddVarMust manager x
  safeSet <- mustBdd "safe" (bddNot manager xSet)
  let model =
        BddLTLModel
          { blmManager = manager
          , blmUniverse = bddTrue manager
          , blmRelation = relation
          , blmRelConfig = defaultRelProductConfig
          , blmPathAP = \case
              APSafe -> Right (BddStateAP safeSet)
              other -> Left (VerificationError "test AP" ("unexpected AP " ++ show other))
          }
  result <- mustVerify "G safe" (satExistsGBA model globalSafeGBA)
  assertStateSetEq manager "G safe" [False] result

testUntilState :: Assertion
testUntilState = do
  manager <- newTestManager
  relation <- stableOrRaiseRelation manager
  xSet <- bddVarMust manager x
  pSet <- mustBdd "p" (bddNot manager xSet)
  let model =
        BddLTLModel
          { blmManager = manager
          , blmUniverse = bddTrue manager
          , blmRelation = relation
          , blmRelConfig = defaultRelProductConfig
          , blmPathAP = \case
              APP -> Right (BddStateAP pSet)
              APQ -> Right (BddStateAP xSet)
              other -> Left (VerificationError "test AP" ("unexpected AP " ++ show other))
          }
  result <- mustVerify "p U q" (satExistsGBA model pUntilQGBA)
  assertStateSetEq manager "p U q" [False, True] result

testGeneralizedFairness :: Assertion
testGeneralizedFairness = do
  manager <- newTestManager
  relation <- toggleRelation manager
  xSet <- bddVarMust manager x
  notX <- mustBdd "not x" (bddNot manager xSet)
  let model =
        BddLTLModel
          { blmManager = manager
          , blmUniverse = bddTrue manager
          , blmRelation = relation
          , blmRelConfig = defaultRelProductConfig
          , blmPathAP = \case
              APA -> Right (BddEdgeAP notX)
              APB -> Right (BddEdgeAP xSet)
              other -> Left (VerificationError "test AP" ("unexpected AP " ++ show other))
          }
  result <- mustVerify "GF a && GF b" (satExistsGBA model fairnessGBA)
  assertStateSetEq manager "GF a && GF b" [False, True] result

futureBadGBA :: GBA AP
futureBadGBA =
  GBA
    { gbaInitial = S.singleton q0
    , gbaLocations = S.fromList [q0, q1]
    , gbaEdges =
        S.fromList
          [ GBAEdge q0 (guardPos APBad) q1
          , GBAEdge q0 (guardNeg APBad) q0
          , GBAEdge q1 guardTrue q1
          ]
    , gbaAcceptSets = [S.singleton q1]
    }
  where
    q0 = AutLoc 0
    q1 = AutLoc 1

globalSafeGBA :: GBA AP
globalSafeGBA =
  GBA
    { gbaInitial = S.singleton q
    , gbaLocations = S.singleton q
    , gbaEdges = S.singleton (GBAEdge q (guardPos APSafe) q)
    , gbaAcceptSets = [S.singleton q]
    }
  where
    q = AutLoc 0

pUntilQGBA :: GBA AP
pUntilQGBA =
  GBA
    { gbaInitial = S.singleton q0
    , gbaLocations = S.fromList [q0, q1]
    , gbaEdges =
        S.fromList
          [ GBAEdge q0 (guardPos APQ) q1
          , GBAEdge q0 (guardAnd [APP] [APQ]) q0
          , GBAEdge q1 guardTrue q1
          ]
    , gbaAcceptSets = [S.singleton q1]
    }
  where
    q0 = AutLoc 0
    q1 = AutLoc 1

fairnessGBA :: GBA AP
fairnessGBA =
  GBA
    { gbaInitial = S.singleton q
    , gbaLocations = S.fromList [q, qa, qb]
    , gbaEdges =
        S.fromList
          [ GBAEdge from (guardPos APA) qa
          | from <- [q, qa, qb]
          ]
          <> S.fromList
          [ GBAEdge from (guardPos APB) qb
          | from <- [q, qa, qb]
          ]
    , gbaAcceptSets = [S.singleton qa, S.singleton qb]
    }
  where
    q = AutLoc 0
    qa = AutLoc 1
    qb = AutLoc 2

guardTrue :: APGuard AP
guardTrue =
  APGuard S.empty S.empty

guardPos :: AP -> APGuard AP
guardPos ap =
  APGuard (S.singleton ap) S.empty

guardNeg :: AP -> APGuard AP
guardNeg ap =
  APGuard S.empty (S.singleton ap)

guardAnd :: [AP] -> [AP] -> APGuard AP
guardAnd positive negative =
  APGuard (S.fromList positive) (S.fromList negative)

newTestManager :: IO BddManager
newTestManager = do
  order <-
    case mkVarOrder [VarBlock "pre" [x], VarBlock "post" [xp]] of
      Left err -> assertFailure ("bad BDD order: " ++ show err)
      Right value -> pure value
  managerResult <- newBddManager defaultBddConfig order
  case managerResult of
    Left err -> assertFailure ("could not create BDD manager: " ++ show err)
    Right manager -> pure manager

toggleRelation :: BddManager -> IO PartitionedRelation
toggleRelation manager = do
  xSet <- bddVarMust manager x
  xpSet <- bddVarMust manager xp
  notX <- mustBdd "not x" (bddNot manager xSet)
  xpIffNotX <- mustBdd "xp <-> !x" (bddApply manager BddIff xpSet notX)
  relationFromParts manager [xpIffNotX]

stableOrRaiseRelation :: BddManager -> IO PartitionedRelation
stableOrRaiseRelation manager = do
  xSet <- bddVarMust manager x
  xpSet <- bddVarMust manager xp
  notX <- mustBdd "not x" (bddNot manager xSet)
  notXOrXP <- mustBdd "!x || xp" (bddOr manager notX xpSet)
  relationFromParts manager [notXOrXP]

relationFromParts :: BddManager -> [AbsSet] -> IO PartitionedRelation
relationFromParts manager parts = do
  pairing <-
    case mkVarPairing [x] [xp] of
      Left err -> assertFailure ("bad variable pairing: " ++ show err)
      Right value -> pure value
  case partitionedRelationFromParts manager pairing [] parts of
    Left err -> assertFailure ("bad relation: " ++ show err)
    Right relation -> pure relation

assertStateSetEq :: BddManager -> String -> [Bool] -> AbsSet -> Assertion
assertStateSetEq manager label expected actual =
  mapM_ checkEnv allEnvs
  where
    expectedSet = S.fromList expected
    checkEnv env = do
      actualValue <- evalSet manager actual env
      assertEqual (label ++ " at " ++ show env) (envX env `S.member` expectedSet) actualValue

evalSet :: BddManager -> AbsSet -> Env -> IO Bool
evalSet manager set env = do
  restricted <-
    foldl
      ( \current var -> do
          currentSet <- current
          mustBdd ("restrict " ++ show var) (bddRestrict manager var (lookupEnv var env) currentSet)
      )
      (pure set)
      [x, xp]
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
    (M.lookup var (M.fromList [(x, envX env), (xp, envXP env)]))

bddVarMust :: BddManager -> AbsVar -> IO AbsSet
bddVarMust manager var =
  mustBdd ("var " ++ show var) (bddVar manager var)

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
    Left err -> assertFailure (label ++ ": " ++ show err)
    Right value -> pure value
