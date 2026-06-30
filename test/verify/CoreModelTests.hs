{-# LANGUAGE GHC2024 #-}

-- | Check (2) for unified-verification-ir Slice 2: 'theory' reports 'ThInt' iff
-- an integer node appears anywhere in the Model — including in a next relation,
-- the case the old declaration-only classifier missed — and 'combine' pairs the
-- model with a property only when every referenced atom label is latched,
-- failing loud otherwise.
module CoreModelTests (tests) where

import Test.Tasty
import Test.Tasty.HUnit
import qualified Data.Set as Set

import Verify.Core.Term
import Verify.Core.Model
import Verify.Temporal.Logic (LTL (..))

right :: Show e => Either e a -> a
right = either (error . show) id

policy :: ErrorPolicy
policy =
  ErrorPolicy
    (FatalSetsBadLabel (Label "bad"))
    UndefinedBehaviorExcludedByDomain
    AtomFalseUnlessBadLabel

-- | A state variable whose next relation is a bitvector term.
bvState :: StateVar
bvState = StateVar (VarId 0) (GrisetteRef "y") Nothing (right (bvLit 8 0))

-- | A state variable whose next relation is an integer term (a toInt coercion).
intState :: StateVar
intState = StateVar (VarId 1) (GrisetteRef "x") Nothing (toInt (right (bvLit 8 0)))

mk :: [StateVar] -> [(Label, Term 'BoolK)] -> Model
mk svs obs = Model svs [] [] [] policy obs

tests :: TestTree
tests = testGroup "Core.Model"
  [ testGroup "theory (total fold)"
      [ testCase "pure-BV model: no ThInt, has ThBV" $ do
          let t = theory (mk [bvState] [])
          Set.member ThInt t @?= False
          Set.member ThBV t @?= True
      , testCase "Int in a NEXT relation is detected (the theoryOf miss)" $
          Set.member ThInt (theory (mk [intState] [])) @?= True
      , testCase "Int hidden in an observable term is detected" $
          let obsTerm = right (eqT (toInt (right (bvLit 8 0))) (intLit 0))
          in Set.member ThInt (theory (mk [bvState] [(Label "ap_0", obsTerm)])) @?= True
      ]
  , testGroup "combine"
      [ testCase "accepts a property over a latched observable" $
          case combine (mk [bvState] [(Label "ap_0", bool True)]) (LTLAtom (Label "ap_0")) of
            Right _ -> pure ()
            Left e  -> assertFailure ("expected Right, got " ++ show e)
      , testCase "rejects a property over an unlatched observable (loud)" $
          case combine (mk [bvState] [(Label "ap_0", bool True)])
                       (LTLGlobally (LTLAtom (Label "ap_9"))) of
            Left (MissingObservables ls) -> ls @?= [Label "ap_9"]
            Right _ -> assertFailure "expected Left MissingObservables"
      ]
  ]
