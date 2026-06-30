{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}

module Main (main) where

import qualified Grisette.Unified as U
import Grisette (SolvingFailure(..), con, solve, symNot, z3, (.&&))
import Test.Tasty
import Test.Tasty.HUnit

import P4semantics.Env (PersistentState(..))
import P4semantics.Stateful
  ( constantStatefulObject
  , freshStatefulObject
  , statefulObjectExtEq
  , statefulPostPredicate
  , statefulSchemaId
  )
import P4semantics.Stateful.Types
  ( FieldPath(..)
  , LaneId(..)
  , LaneSchema(..)
  , StatefulKind(..)
  , StatefulSchema(..)
  )
import P4semantics.Types (Type(..))
import P4semantics.Value (Value(..))
import Verify.Types (boundaryStateFromPersistent)

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup "BoundaryState"
    [ testCase "accepts persistent state" $
        case boundaryStateFromPersistent "test" cleanPersistentState of
          Right _ -> pure ()
          Left err -> assertFailure ("unexpected boundary rejection: " ++ show err)
    , testCase "commits executed register write into normalized post boundary" $
        testCommittedRegisterWritePostBoundary
    ]

testCommittedRegisterWritePostBoundary :: Assertion
testCommittedRegisterWritePostBoundary = do
  expectedPostObject <-
    case constantStatefulObject @'U.S testSchema (VBool (con True) (con True)) of
      Right object -> pure object
      Left err -> assertFailure err
  let preObject = freshStatefulObject "boundary.commit.pre" testSchema
      executedObject = expectedPostObject
      postObject = freshStatefulObject "boundary.commit.post" testSchema
      commitPredicate =
        statefulPostPredicate testSchema preObject executedObject postObject
      postMismatch =
        symNot (statefulObjectExtEq testSchema postObject expectedPostObject)
  solve z3 (commitPredicate .&& postMismatch) >>= \case
    Left Unsat -> pure ()
    Left failure -> assertFailure ("solver failed: " ++ show failure)
    Right _ -> assertFailure "committed post boundary can differ from executed write"

cleanPersistentState :: PersistentState 'U.S
cleanPersistentState =
  PersistentState [(ssId testSchema, freshStatefulObject "boundary.clean" testSchema)]

testSchema :: StatefulSchema
testSchema =
  StatefulSchema
    { ssId = statefulSchemaId StatefulRegister "r"
    , ssKind = StatefulRegister
    , ssName = "r"
    , ssSize = 1
    , ssElemType = TBool
    , ssLanes = [BoolLaneSchema testLaneId (FieldPath [])]
    }

testLaneId :: LaneId
testLaneId =
  LaneId "value"
