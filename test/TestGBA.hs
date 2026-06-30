{-# LANGUAGE GHC2021 #-}
{-# LANGUAGE LambdaCase #-}

module Main (main) where

import Control.Monad (forM_)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import Test.Tasty
import Test.Tasty.HUnit

import Verify.CTLStar.GBA
import Verify.CTLStar.LTL

main :: IO ()
main = defaultMain tests

tests :: TestTree
tests =
  testGroup
    "LTL to GBA"
    [ testCase "GBA acceptance matches direct LTL semantics on small lassos" testSmallLassos
    ]

data AP = A | B
  deriving (Eq, Ord, Show)

data Lasso ap = Lasso
  { lassoPrefix :: [S.Set ap]
  , lassoLoop   :: [S.Set ap]
  }
  deriving (Eq, Show)

testSmallLassos :: Assertion
testSmallLassos =
  forM_ formulas $ \(label, formula) -> do
    gba <-
      case ltlToGBA formula of
        Left err -> assertFailure (label ++ ": " ++ show err)
        Right value -> pure value
    forM_ smallLassos $ \lasso -> do
      let expected = evalLTLAt0 formula lasso
          actual = acceptsGBA gba lasso
      assertEqual (label ++ " on " ++ show lasso) expected actual

formulas :: [(String, LTL AP)]
formulas =
  [ ("a", LTLAtom A)
  , ("!a", LTLNot (LTLAtom A))
  , ("X a", LTLNext (LTLAtom A))
  , ("F a", ltlFuture (LTLAtom A))
  , ("G a", ltlGlobal (LTLAtom A))
  , ("a U b", LTLUntil (LTLAtom A) (LTLAtom B))
  , ("a R b", LTLRelease (LTLAtom A) (LTLAtom B))
  , ("!(a U b)", LTLNot (LTLUntil (LTLAtom A) (LTLAtom B)))
  , ("!(a R b)", LTLNot (LTLRelease (LTLAtom A) (LTLAtom B)))
  , ("F(a && X b)", ltlFuture (LTLAnd (LTLAtom A) (LTLNext (LTLAtom B))))
  , ("G(!a || F b)", ltlGlobal (LTLOr (LTLNot (LTLAtom A)) (ltlFuture (LTLAtom B))))
  , ("X(a U b)", LTLNext (LTLUntil (LTLAtom A) (LTLAtom B)))
  ]

smallLassos :: [Lasso AP]
smallLassos =
  [ Lasso prefix loop
  | prefixLen <- [0 .. 2]
  , loopLen <- [1 .. 2]
  , prefix <- wordsOfLength prefixLen valuations
  , loop <- wordsOfLength loopLen valuations
  ]

valuations :: [S.Set AP]
valuations =
  [ S.fromList aps
  | includeA <- [False, True]
  , includeB <- [False, True]
  , let aps = [ap | (ap, include) <- [(A, includeA), (B, includeB)], include]
  ]

wordsOfLength :: Int -> [a] -> [[a]]
wordsOfLength 0 _ =
  [[]]
wordsOfLength n alphabet =
  [ value : rest
  | value <- alphabet
  , rest <- wordsOfLength (n - 1) alphabet
  ]

evalLTLAt0 :: Ord ap => LTL ap -> Lasso ap -> Bool
evalLTLAt0 formula lasso =
  0 `S.member` evalFormula lasso formula

evalFormula :: Ord ap => Lasso ap -> LTL ap -> S.Set Int
evalFormula lasso = \case
  LTLTrue ->
    positions lasso
  LTLFalse ->
    S.empty
  LTLAtom ap ->
    S.fromList [pos | pos <- S.toList (positions lasso), ap `S.member` valuationAt lasso pos]
  LTLNot child ->
    positions lasso `S.difference` evalFormula lasso child
  LTLAnd lhs rhs ->
    evalFormula lasso lhs `S.intersection` evalFormula lasso rhs
  LTLOr lhs rhs ->
    evalFormula lasso lhs `S.union` evalFormula lasso rhs
  LTLNext child ->
    preNext lasso (evalFormula lasso child)
  LTLUntil lhs rhs ->
    leastFixpoint S.empty $ \current ->
      evalFormula lasso rhs
        `S.union` (evalFormula lasso lhs `S.intersection` preNext lasso current)
  LTLRelease lhs rhs ->
    greatestFixpoint (positions lasso) $ \current ->
      evalFormula lasso rhs
        `S.intersection` (evalFormula lasso lhs `S.union` preNext lasso current)

acceptsGBA :: Ord ap => GBA ap -> Lasso ap -> Bool
acceptsGBA gba lasso =
  any acceptingScc (sccs graph reachable)
  where
    graph =
      M.fromList
        [ (node, successors node)
        | pos <- S.toList (positions lasso)
        , loc <- S.toList (gbaLocations gba)
        , let node = (pos, loc)
        ]
    initialNodes =
      S.fromList [(0, loc) | loc <- S.toList (gbaInitial gba)]
    reachable =
      reachableFrom graph initialNodes

    successors (pos, loc) =
      S.fromList
        [ (nextPosition lasso pos, edgeTo edge)
        | edge <- S.toList (gbaEdges gba)
        , edgeFrom edge == loc
        , guardMatches (edgeGuard edge) (valuationAt lasso pos)
        ]

    acceptingScc component =
      hasCycle component
        && all
          (\acceptSet ->
              any
                (\(_, loc) -> loc `S.member` acceptSet)
                (S.toList component))
          normalizedAcceptSets

    normalizedAcceptSets =
      case gbaAcceptSets gba of
        [] -> [gbaLocations gba]
        sets -> sets

    hasCycle component =
      S.size component > 1
        || any
          (\node -> node `S.member` M.findWithDefault S.empty node graph)
          (S.toList component)

guardMatches :: Ord ap => APGuard ap -> S.Set ap -> Bool
guardMatches guard valuation =
  guardPositive guard `S.isSubsetOf` valuation
    && S.null (guardNegative guard `S.intersection` valuation)

positions :: Lasso ap -> S.Set Int
positions lasso =
  S.fromList [0 .. lassoSize lasso - 1]

valuationAt :: Lasso ap -> Int -> S.Set ap
valuationAt lasso pos =
  word !! pos
  where
    word = lassoPrefix lasso ++ lassoLoop lasso

nextPosition :: Lasso ap -> Int -> Int
nextPosition lasso pos
  | pos + 1 < lassoSize lasso = pos + 1
  | otherwise = length (lassoPrefix lasso)

lassoSize :: Lasso ap -> Int
lassoSize lasso =
  length (lassoPrefix lasso) + length (lassoLoop lasso)

preNext :: Lasso ap -> S.Set Int -> S.Set Int
preNext lasso target =
  S.fromList [pos | pos <- S.toList (positions lasso), nextPosition lasso pos `S.member` target]

leastFixpoint :: Ord a => S.Set a -> (S.Set a -> S.Set a) -> S.Set a
leastFixpoint current step =
  let next = step current
  in if next == current then current else leastFixpoint next step

greatestFixpoint :: Ord a => S.Set a -> (S.Set a -> S.Set a) -> S.Set a
greatestFixpoint current step =
  let next = step current
  in if next == current then current else greatestFixpoint next step

reachableFrom :: Ord a => M.Map a (S.Set a) -> S.Set a -> S.Set a
reachableFrom graph starts =
  go S.empty (S.toList starts)
  where
    go seen [] =
      seen
    go seen (node : rest)
      | node `S.member` seen =
          go seen rest
      | otherwise =
          go (S.insert node seen) (S.toList (M.findWithDefault S.empty node graph) ++ rest)

sccs :: Ord a => M.Map a (S.Set a) -> S.Set a -> [S.Set a]
sccs graph allowed =
  reverse (fst (foldl collect ([], S.empty) (S.toList allowed)))
  where
    collect (components, seen) node
      | node `S.member` seen =
          (components, seen)
      | otherwise =
          let forward = reachableWithin node
              component =
                S.filter
                  (\candidate -> candidate `S.member` forward && node `S.member` reachableWithin candidate)
                  allowed
          in (component : components, seen `S.union` component)

    reachableWithin start =
      reachableFrom restrictedGraph (S.singleton start)

    restrictedGraph =
      M.map (`S.intersection` allowed) graph
