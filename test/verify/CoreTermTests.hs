{-# LANGUAGE GHC2024 #-}

-- | Check (1) for unified-verification-ir Slice 1: every fallible smart
-- constructor of 'Verify.Core.Term' rejects a kind\/width\/sort mismatch, and
-- 'sortOf' agrees with the sort the constructor is meant to produce. (The
-- "toInt only from a bitvector" obligation is enforced by the kind index at
-- compile time, so it cannot be written as a runtime case.)
module CoreTermTests (tests) where

import Test.Tasty
import Test.Tasty.HUnit

import Verify.Core.Term

-- | Force a 'Right'; test-local, partial by design.
right :: Show e => Either e a -> a
right = either (error . show) id

isLeft :: Either e a -> Bool
isLeft = either (const True) (const False)

bv8, bv16 :: Term 'BVK
bv8 = right (bvLit 8 1)
bv16 = right (bvLit 16 1)

-- | An array @bit<8> -> bit<16>@.
arr :: Term 'ArrK
arr = right (constArray (TBitVec 8) bv16)

tests :: TestTree
tests = testGroup "Core.Term"
  [ testGroup "rejects mismatches"
      [ testCase "add unequal widths -> Left" $ assertBool "" (isLeft (add bv8 bv16))
      , testCase "eqT unequal widths -> Left" $ assertBool "" (isLeft (eqT bv8 bv16))
      , testCase "iteT unequal branch widths -> Left" $
          assertBool "" (isLeft (iteT (bool True) bv8 bv16))
      , testCase "ult unequal widths -> Left" $ assertBool "" (isLeft (ult bv8 bv16))
      , testCase "extract out of range -> Left" $ assertBool "" (isLeft (extract 8 0 bv8))
      , testCase "zext narrower -> Left" $ assertBool "" (isLeft (zext 4 bv8))
      , testCase "bvLit value out of range -> Left" $ assertBool "" (isLeft (bvLit 4 16))
      , testCase "bvLit negative value -> Left" $ assertBool "" (isLeft (bvLit 4 (-1)))
      , testCase "bvLit non-positive width -> Left" $ assertBool "" (isLeft (bvLit 0 0))
      , testCase "constArray non-bitvector index -> Left" $
          assertBool "" (isLeft (constArray TBool bv16))
      , testCase "select wrong index width -> Left" $
          assertBool "" (isLeft (select arr (right (bvLit 4 3))))
      , testCase "store wrong element sort -> Left" $
          assertBool "" (isLeft (store arr bv8 (SomeTerm bv8)))
      ]
  , testGroup "sortOf agrees with the constructed sort"
      [ testCase "add same width" $ sortOf (right (add bv8 bv8)) @?= TBitVec 8
      , testCase "eqT same width -> Bool" $ sortOf (right (eqT bv8 bv8)) @?= TBool
      , testCase "iteT matching branches" $
          sortOf (right (iteT (bool True) bv8 bv8)) @?= TBitVec 8
      , testCase "ult -> Bool" $ sortOf (right (ult bv8 bv8)) @?= TBool
      , testCase "extract [5:2] -> bit4" $ sortOf (right (extract 5 2 bv8)) @?= TBitVec 4
      , testCase "zext equal width is identity" $ sortOf (right (zext 8 bv8)) @?= TBitVec 8
      , testCase "zext wider -> target width" $ sortOf (right (zext 16 bv8)) @?= TBitVec 16
      , testCase "concatT widths add" $ sortOf (concatT bv8 bv16) @?= TBitVec 24
      , testCase "fromBool -> bit1" $ sortOf (fromBool (bool True)) @?= TBitVec 1
      , testCase "toInt -> Int" $ sortOf (toInt bv8) @?= TInt
      , testCase "intLt -> Bool" $ sortOf (intLt (intLit 0) (intLit 1)) @?= TBool
      , testCase "bvLit -> width" $ sortOf (right (bvLit 4 15)) @?= TBitVec 4
      , testCase "constArray -> TArray index element" $
          sortOf arr @?= TArray (TBitVec 8) (TBitVec 16)
      , testCase "select element sort" $
          someSort (right (select arr bv8)) @?= TBitVec 16
      , testCase "store preserves array sort" $
          sortOf (right (store arr bv8 (SomeTerm bv16))) @?= TArray (TBitVec 8) (TBitVec 16)
      ]
  ]
