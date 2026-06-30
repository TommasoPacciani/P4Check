{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Test.Tasty
import Test.Tasty.HUnit

import Data.Aeson           (eitherDecode)
import qualified Data.ByteString.Lazy as LBS
import qualified Data.Map.Strict as Map
import Data.Text             (Text)

import Network

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Network"
  [ testGroup "JSON parsing"
      [ testCase "parses two-node topology" testParseTwoNodes
      ]
  , testGroup "Validation"
      [ testCase "valid topology has no errors" testValidTopology
      ]
  ]

-- The sample JSON from the spec.
sampleJSON :: LBS.ByteString
sampleJSON = "{\
  \\"nodes\": [\
    \{\"id\": \"s1\",\
     \\"program\": \"programs/l2_switch.p4\",\
     \\"ports\": [\"p0\", \"p1\", \"p2\"]},\
    \{\"id\": \"s2\",\
     \\"program\": \"programs/router.p4\",\
     \\"ports\": [\"p0\", \"p1\"]}\
  \],\
  \\"connections\": [\
    \{\"from\": {\"node\": \"s1\", \"port\": \"p2\"},\
     \\"to\":   {\"node\": \"s2\", \"port\": \"p0\"}}\
  \]\
\}"

parseNetwork :: Either String (Network Text)
parseNetwork = eitherDecode sampleJSON

-- | The JSON should decode to the expected Network structure.
testParseTwoNodes :: Assertion
testParseTwoNodes = do
  let Right net = parseNetwork

  -- Two nodes present
  Map.size (netNodes net) @?= 2

  -- Node s1
  let Just s1 = lookupNode (NodeId "s1") net
  nodeProg s1 @?= ("programs/l2_switch.p4" :: Text)
  nodePortIds s1 @?= [PortId "p0", PortId "p1", PortId "p2"]

  -- Node s2
  let Just s2 = lookupNode (NodeId "s2") net
  nodeProg s2 @?= ("programs/router.p4" :: Text)
  nodePortIds s2 @?= [PortId "p0", PortId "p1"]

  -- One connection: s1:p2 -> s2:p0
  length (netConnections net) @?= 1
  let [conn] = netConnections net
  connFrom conn @?= QualifiedPort (NodeId "s1") (PortId "p2")
  connTo   conn @?= QualifiedPort (NodeId "s2") (PortId "p0")

-- | A well-formed topology should pass validation with no errors.
testValidTopology :: Assertion
testValidTopology = do
  let Right net = parseNetwork
  validateNetwork net @?= []
