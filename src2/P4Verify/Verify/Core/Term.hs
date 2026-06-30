{-# LANGUAGE GHC2024 #-}

-- | The well-sorted term IR for the unified verification Model: a kind-tagged
-- GADT ('Term') whose type index ('SortK') fixes a term's theory category
-- (bool, bitvector, array, integer) while widths and array index/element sorts
-- live in the value-level 'Sort' and are checked by the fallible smart
-- constructors. This is the project-controlled "what verification can encode"
-- vocabulary: the raw constructors are hidden, so the only way to build a term
-- is through a smart constructor that fails loud on a width or sort mismatch.
module Verify.Core.Term
  ( -- * Sorts
    SortK (..)
  , Sort (..)
  , kindOf
    -- * Variables
  , VarId (..)
    -- * Terms
  , Term
  , SomeTerm (..)
  , sortOf
  , someSort
    -- * Traversal
  , foldTerm
  , freeVars
  , kindsIn
    -- * Construction errors
  , TermError (..)
    -- * Smart constructors
  , bool, bvLit, intLit
  , notT, andT, orT, eqT, iteT
  , ult, ule, slt, sle, intLt, intLe
  , add, sub, mul, udiv, urem, sdiv, srem, neg, bvnot
  , band, bor, bxor, shl, lshr, ashr
  , concatT, extract, zext, sext, fromBool
  , intAdd, intSub, intMul, toInt
  , var, constArray, select, store
  ) where

import Data.Bits (bit)
import Data.Hashable (Hashable)
import Data.Set (Set)
import qualified Data.Set as Set

--------------------------------------------------------------------------------
-- Sorts
--------------------------------------------------------------------------------

-- | The theory category of a term, used as the GADT's type index. Flat by
-- design (Design A): an array's index/element sorts are NOT reflected here —
-- they live in the value-level 'Sort'.
data SortK = BoolK | BVK | ArrK | IntK
  deriving stock (Eq, Ord, Show)

-- | A fully-resolved sort: the value-level companion of 'SortK', carrying
-- bitvector widths and array index/element sorts.
data Sort = TBool | TBitVec !Int | TArray !Sort !Sort | TInt
  deriving stock (Eq, Ord, Show)

-- | The category ('SortK') of a 'Sort'.
kindOf :: Sort -> SortK
kindOf = \case
  TBool      -> BoolK
  TBitVec _  -> BVK
  TArray _ _ -> ArrK
  TInt       -> IntK

-- | An opaque, interned variable identity (state \/ input \/ frozen). The decode
-- reference (back to a Grisette symbol) lives in the Model's variable tables
-- keyed by this id, not in the term, so terms stay cheap to compare and hash.
newtype VarId = VarId Word
  deriving newtype (Eq, Ord, Show, Hashable)

--------------------------------------------------------------------------------
-- Terms
--------------------------------------------------------------------------------

-- | A well-sorted term. The kind index pins the theory category; widths and
-- array sorts are recovered by 'sortOf'. Build only via the smart constructors.
data Term (k :: SortK) where
  -- BoolK
  EBool  :: !Bool -> Term 'BoolK
  ENot   :: !(Term 'BoolK) -> Term 'BoolK
  EAnd   :: !(Term 'BoolK) -> !(Term 'BoolK) -> Term 'BoolK
  EOr    :: !(Term 'BoolK) -> !(Term 'BoolK) -> Term 'BoolK
  EEq    :: !(Term k) -> !(Term k) -> Term 'BoolK
  EIte   :: !(Term 'BoolK) -> !(Term k) -> !(Term k) -> Term k
  EBvUlt :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BoolK
  EBvUle :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BoolK
  EBvSlt :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BoolK
  EBvSle :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BoolK
  EIntLt :: !(Term 'IntK) -> !(Term 'IntK) -> Term 'BoolK
  EIntLe :: !(Term 'IntK) -> !(Term 'IntK) -> Term 'BoolK
  -- BVK (wrapping arithmetic)
  EBV    :: !Int -> !Integer -> Term 'BVK
  EBvAdd :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvSub :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvMul :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvUdiv :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvUrem :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvSdiv :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvSrem :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvNeg :: !(Term 'BVK) -> Term 'BVK
  EBvNot :: !(Term 'BVK) -> Term 'BVK
  EBvAnd :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvOr  :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvXor :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvShl :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvLShr :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EBvAShr :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EConcat :: !(Term 'BVK) -> !(Term 'BVK) -> Term 'BVK
  EExtract :: !Int -> !Int -> !(Term 'BVK) -> Term 'BVK
  EZext  :: !Int -> !(Term 'BVK) -> Term 'BVK
  ESext  :: !Int -> !(Term 'BVK) -> Term 'BVK
  EFromBool :: !(Term 'BoolK) -> Term 'BVK
  -- IntK (time \/ meter spine only)
  EInt   :: !Integer -> Term 'IntK
  EIntAdd :: !(Term 'IntK) -> !(Term 'IntK) -> Term 'IntK
  EIntSub :: !(Term 'IntK) -> !(Term 'IntK) -> Term 'IntK
  EIntMul :: !(Term 'IntK) -> !(Term 'IntK) -> Term 'IntK
  EToInt :: !(Term 'BVK) -> Term 'IntK
  -- arrays (Design A: index \/ element sorts live in the value-level 'Sort')
  ESelect :: !(Term 'ArrK) -> !(Term 'BVK) -> Term k
  EStore :: !(Term 'ArrK) -> !(Term 'BVK) -> !(Term k) -> Term 'ArrK
  EConstArray :: !Sort -> !(Term k) -> Term 'ArrK
  EVar   :: !Sort -> !VarId -> Term k

-- | A term of an existentially-hidden kind: the result of kind-erasing
-- operations (array 'select', variable construction) and the carrier the
-- Grisette translation threads.
data SomeTerm where
  SomeTerm :: !(Term k) -> SomeTerm

-- | The fully-resolved sort of a term. Total: the catch-all branches below are
-- unreachable given the smart constructors and fail loud if ever hit.
sortOf :: Term k -> Sort
sortOf = \case
  EBool{}   -> TBool
  ENot{}    -> TBool
  EAnd{}    -> TBool
  EOr{}     -> TBool
  EEq{}     -> TBool
  EIte _ t _ -> sortOf t
  EBvUlt{}  -> TBool
  EBvUle{}  -> TBool
  EBvSlt{}  -> TBool
  EBvSle{}  -> TBool
  EIntLt{}  -> TBool
  EIntLe{}  -> TBool
  EBV w _   -> TBitVec w
  EBvAdd a _ -> sortOf a
  EBvSub a _ -> sortOf a
  EBvMul a _ -> sortOf a
  EBvUdiv a _ -> sortOf a
  EBvUrem a _ -> sortOf a
  EBvSdiv a _ -> sortOf a
  EBvSrem a _ -> sortOf a
  EBvNeg a  -> sortOf a
  EBvNot a  -> sortOf a
  EBvAnd a _ -> sortOf a
  EBvOr a _ -> sortOf a
  EBvXor a _ -> sortOf a
  EBvShl a _ -> sortOf a
  EBvLShr a _ -> sortOf a
  EBvAShr a _ -> sortOf a
  EConcat a b -> TBitVec (bvWidth a + bvWidth b)
  EExtract hi lo _ -> TBitVec (hi - lo + 1)
  EZext w _ -> TBitVec w
  ESext w _ -> TBitVec w
  EFromBool{} -> TBitVec 1
  EInt{}    -> TInt
  EIntAdd{} -> TInt
  EIntSub{} -> TInt
  EIntMul{} -> TInt
  EToInt{}  -> TInt
  ESelect arr _ -> snd (arrSorts arr)
  EStore arr _ _ -> sortOf arr
  EConstArray ix v -> TArray ix (sortOf v)
  EVar s _  -> s

-- | The sort of a kind-erased term.
someSort :: SomeTerm -> Sort
someSort (SomeTerm t) = sortOf t

-- | The width of a bitvector term (its sort is always 'TBitVec' by construction).
bvWidth :: Term 'BVK -> Int
bvWidth t = case sortOf t of
  TBitVec w -> w
  s -> error ("Verify.Core.Term.bvWidth: non-bitvector sort " <> show s)

-- | The (index, element) sorts of an array term (always 'TArray' by construction).
arrSorts :: Term 'ArrK -> (Sort, Sort)
arrSorts t = case sortOf t of
  TArray ix el -> (ix, el)
  s -> error ("Verify.Core.Term.arrSorts: non-array sort " <> show s)

--------------------------------------------------------------------------------
-- Traversal
--------------------------------------------------------------------------------

-- | Bottom-up monoidal fold: combine @f@ applied at this node with @f@ applied
-- at every (transitive) subterm. The single structural recursion the term
-- collectors share.
foldTerm :: Monoid m => (forall j. Term j -> m) -> Term k -> m
foldTerm f = go
  where
    go :: forall i. Term i -> m
    go t = f t <> children t
    children :: forall i. Term i -> m
    children = \case
      EBool{}        -> mempty
      ENot a         -> go a
      EAnd a b       -> go a <> go b
      EOr a b        -> go a <> go b
      EEq a b        -> go a <> go b
      EIte c a b     -> go c <> go a <> go b
      EBvUlt a b     -> go a <> go b
      EBvUle a b     -> go a <> go b
      EBvSlt a b     -> go a <> go b
      EBvSle a b     -> go a <> go b
      EIntLt a b     -> go a <> go b
      EIntLe a b     -> go a <> go b
      EBV{}          -> mempty
      EBvAdd a b     -> go a <> go b
      EBvSub a b     -> go a <> go b
      EBvMul a b     -> go a <> go b
      EBvUdiv a b    -> go a <> go b
      EBvUrem a b    -> go a <> go b
      EBvSdiv a b    -> go a <> go b
      EBvSrem a b    -> go a <> go b
      EBvNeg a       -> go a
      EBvNot a       -> go a
      EBvAnd a b     -> go a <> go b
      EBvOr a b      -> go a <> go b
      EBvXor a b     -> go a <> go b
      EBvShl a b     -> go a <> go b
      EBvLShr a b    -> go a <> go b
      EBvAShr a b    -> go a <> go b
      EConcat a b    -> go a <> go b
      EExtract _ _ a -> go a
      EZext _ a      -> go a
      ESext _ a      -> go a
      EFromBool a    -> go a
      EInt{}         -> mempty
      EIntAdd a b    -> go a <> go b
      EIntSub a b    -> go a <> go b
      EIntMul a b    -> go a <> go b
      EToInt a       -> go a
      ESelect arr ix -> go arr <> go ix
      EStore arr ix v -> go arr <> go ix <> go v
      EConstArray _ v -> go v
      EVar{}         -> mempty

-- | The free variables of a term.
freeVars :: Term k -> Set VarId
freeVars = foldTerm $ \case
  EVar _ v -> Set.singleton v
  _        -> Set.empty

-- | The set of node categories occurring anywhere in a term — used by the
-- Model's @theory@ fold. @'IntK' \`Set.member\`@ holds iff the term contains an
-- integer node (literal, integer arithmetic\/comparison, or a 'toInt'
-- coercion), which is precisely the unsound case @Backend.theoryOf@ missed.
kindsIn :: Term k -> Set SortK
kindsIn = foldTerm (Set.singleton . kindOf . sortOf)

--------------------------------------------------------------------------------
-- Construction errors
--------------------------------------------------------------------------------

-- | Why a smart constructor rejected its operands.
data TermError
  = BadWidth !Int                    -- ^ non-positive bitvector width
  | LitOutOfRange !Int !Integer      -- ^ literal does not fit the given width
  | SortMismatch !Sort !Sort         -- ^ operands\/branches\/index\/element disagree
  | ExtractOutOfRange !Int !Int !Int -- ^ @hi lo width@: slice bounds invalid
  | ExtendNarrower !Int !Int         -- ^ @target source@: extend target below source width
  | NotBitVecIndex !Sort             -- ^ array index sort is not a bitvector
  deriving stock (Eq, Show)

--------------------------------------------------------------------------------
-- Smart constructors
--------------------------------------------------------------------------------

-- | Require two same-kind terms to have identical sorts (i.e. equal widths, or
-- equal array index\/element sorts).
requireSame :: Term k -> Term k -> Either TermError ()
requireSame a b =
  let (sa, sb) = (sortOf a, sortOf b)
  in if sa == sb then Right () else Left (SortMismatch sa sb)

-- | A width-checked bitvector binary operation.
bvBin :: (Term 'BVK -> Term 'BVK -> Term 'BVK) -> Term 'BVK -> Term 'BVK -> Either TermError (Term 'BVK)
bvBin f a b = f a b <$ requireSame a b

-- | A width-checked bitvector comparison.
bvCmp :: (Term 'BVK -> Term 'BVK -> Term 'BoolK) -> Term 'BVK -> Term 'BVK -> Either TermError (Term 'BoolK)
bvCmp f a b = f a b <$ requireSame a b

bool :: Bool -> Term 'BoolK
bool = EBool

-- | A bitvector literal; rejects non-positive widths and out-of-range values.
bvLit :: Int -> Integer -> Either TermError (Term 'BVK)
bvLit w v
  | w <= 0               = Left (BadWidth w)
  | v < 0 || v >= bit w  = Left (LitOutOfRange w v)
  | otherwise            = Right (EBV w v)

intLit :: Integer -> Term 'IntK
intLit = EInt

notT :: Term 'BoolK -> Term 'BoolK
notT = ENot

andT, orT :: Term 'BoolK -> Term 'BoolK -> Term 'BoolK
andT = EAnd
orT = EOr

-- | Homogeneous equality; rejects sort\/width mismatch (caught by the type index
-- for distinct categories, by 'requireSame' for distinct widths\/array sorts).
eqT :: Term k -> Term k -> Either TermError (Term 'BoolK)
eqT a b = EEq a b <$ requireSame a b

-- | If-then-else; the two branches must have identical sorts.
iteT :: Term 'BoolK -> Term k -> Term k -> Either TermError (Term k)
iteT c t f = EIte c t f <$ requireSame t f

ult, ule, slt, sle :: Term 'BVK -> Term 'BVK -> Either TermError (Term 'BoolK)
ult = bvCmp EBvUlt
ule = bvCmp EBvUle
slt = bvCmp EBvSlt
sle = bvCmp EBvSle

intLt, intLe :: Term 'IntK -> Term 'IntK -> Term 'BoolK
intLt = EIntLt
intLe = EIntLe

add, sub, mul, udiv, urem, sdiv, srem :: Term 'BVK -> Term 'BVK -> Either TermError (Term 'BVK)
add = bvBin EBvAdd
sub = bvBin EBvSub
mul = bvBin EBvMul
udiv = bvBin EBvUdiv
urem = bvBin EBvUrem
sdiv = bvBin EBvSdiv
srem = bvBin EBvSrem

band, bor, bxor, shl, lshr, ashr :: Term 'BVK -> Term 'BVK -> Either TermError (Term 'BVK)
band = bvBin EBvAnd
bor = bvBin EBvOr
bxor = bvBin EBvXor
shl = bvBin EBvShl
lshr = bvBin EBvLShr
ashr = bvBin EBvAShr

neg, bvnot :: Term 'BVK -> Term 'BVK
neg = EBvNeg
bvnot = EBvNot

-- | Bitvector concatenation; the result width is the sum of the operand widths,
-- so it never fails.
concatT :: Term 'BVK -> Term 'BVK -> Term 'BVK
concatT = EConcat

-- | Extract bits @[hi:lo]@ (inclusive); rejects out-of-range slices.
extract :: Int -> Int -> Term 'BVK -> Either TermError (Term 'BVK)
extract hi lo t
  | lo < 0 || hi < lo || hi >= bvWidth t = Left (ExtractOutOfRange hi lo (bvWidth t))
  | otherwise                            = Right (EExtract hi lo t)

-- | Zero-extend to total width @w@; identity when @w@ already matches (so a
-- no-op widening cast is unrepresentable), rejects narrowing.
zext :: Int -> Term 'BVK -> Either TermError (Term 'BVK)
zext w t = case compare w (bvWidth t) of
  LT -> Left (ExtendNarrower w (bvWidth t))
  EQ -> Right t
  GT -> Right (EZext w t)

-- | Sign-extend to total width @w@; identity when @w@ already matches, rejects
-- narrowing.
sext :: Int -> Term 'BVK -> Either TermError (Term 'BVK)
sext w t = case compare w (bvWidth t) of
  LT -> Left (ExtendNarrower w (bvWidth t))
  EQ -> Right t
  GT -> Right (ESext w t)

-- | The 1-bit bitvector @word1(b)@ of a boolean.
fromBool :: Term 'BoolK -> Term 'BVK
fromBool = EFromBool

intAdd, intSub, intMul :: Term 'IntK -> Term 'IntK -> Term 'IntK
intAdd = EIntAdd
intSub = EIntSub
intMul = EIntMul

-- | The sole bitvector-to-integer coercion.
toInt :: Term 'BVK -> Term 'IntK
toInt = EToInt

-- | A variable of a given sort. Its kind is erased to 'SomeTerm'; recovering a
-- typed term is the translation's job (Slice 2).
var :: Sort -> VarId -> SomeTerm
var s v = SomeTerm (EVar s v)

-- | A constant array @[ix |-> v]@; the index sort must be a bitvector.
constArray :: Sort -> Term k -> Either TermError (Term 'ArrK)
constArray ix v
  | kindOf ix == BVK = Right (EConstArray ix v)
  | otherwise        = Left (NotBitVecIndex ix)

-- | Array read; the index sort must match the array's index sort. The result
-- kind is the (value-level) element sort, hence 'SomeTerm'.
select :: Term 'ArrK -> Term 'BVK -> Either TermError SomeTerm
select arr ix =
  let (ixS, _) = arrSorts arr
  in if sortOf ix == ixS
       then Right (SomeTerm (ESelect arr ix))
       else Left (SortMismatch ixS (sortOf ix))

-- | Array write; the index and value sorts must match the array's.
store :: Term 'ArrK -> Term 'BVK -> SomeTerm -> Either TermError (Term 'ArrK)
store arr ix (SomeTerm v) =
  let (ixS, elS) = arrSorts arr
  in if sortOf ix /= ixS    then Left (SortMismatch ixS (sortOf ix))
     else if sortOf v /= elS then Left (SortMismatch elS (sortOf v))
     else Right (EStore arr ix v)
