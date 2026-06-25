{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}

-- | Mode-agnostic P4 value-operation kernel (the §18.1 value-op surface).
--
-- Single source of truth for the value semantics shared between the runtime
-- interpreter (its value-ops) and the elaboration-time compile-time fold
-- (@Elaborate.CompileTime@, lands with §18 Step 4), so the two phases cannot
-- drift. Functions here are mode-agnostic (one body for concrete and symbolic,
-- via Grisette Unified) and polymorphic in the result monad @m@ for merging.
--
-- Error raising is supplied by the caller as a 'KThrow' handler rather than a
-- monad/error class: the runtime monad 'Runtime.Monad.I' is a type synonym over
-- a transformer stack ending in a @BaseMonad@-family base, so it cannot carry a
-- bespoke error-class instance (the family is illegal in an instance head, and
-- its real-error layer is reached via the free @interpError@/@throwRealError@,
-- not mtl @throwError@). The runtime passes its @interpError@; the elaborator
-- passes a thrower into its compile-time-eval error.
module Runtime.ValueOps
  ( KThrow(..)
  , unOp
  , castValue
  , binOp
  , shiftByKnownInteger
  , slice
  , ternary
  , projectField
  , indexTuple
  , sizeInBitsOfType
  , SizeBound(..)
  ) where

import Control.Monad (foldM)
import Data.Bits (complement, (.&.), (.|.), xor)
import Grisette hiding ((.==), (./=), width)
import Grisette.Unified
import qualified Grisette.Unified as U
import Runtime.Monad (EvalModeFull)
import Runtime.Type
import Runtime.Value
import Runtime.Ops
import Runtime.Numeric (widenToMatch)
import qualified Surface.Ast as P4

-- | A caller-supplied error raiser for the kernel. The rank-2 field lets one
-- handler serve every result type. The runtime supplies its @interpError@; the
-- elaborator supplies a thrower into its compile-time-eval error.
newtype KThrow m = KThrow { kThrow :: forall a. String -> m a }

-- | Signed wraparound of an unbounded integer into the @W@-bit signed range
-- [-2^(W-1), 2^(W-1)-1], mode-agnostic over 'GetInteger'. @int<W>@ values are
-- stored as width-tagged unbounded integers, so truncation and left-shift must
-- re-wrap. Uses the total 'modOr' (the divisor is the nonzero constant @2^W@,
-- so its default is dead) and the unified comparison / 'symIte'.
wrapSignedG :: forall mode. (EvalModeFull mode, DivOr (U.GetInteger mode))
            => Integer -> U.GetInteger mode -> U.GetInteger mode
wrapSignedG w val =
  let range   = fromInteger (2 ^ w)
      half    = fromInteger (2 ^ (w - 1))
      wrapped = modOr val val range
  in U.symIte @mode (wrapped U..>= half) (wrapped - range) wrapped

-- | Unary operators (§18.1): logical @!@, bitwise @~@, arithmetic @-@, and the
-- identity @+@. Semantics mirror the runtime's prior inline behaviour exactly
-- (definedness bit preserved; @bit<W>@ negation wraps mod 2^W).
unOp :: forall mode m. (EvalModeFull mode, Monad m, TryMerge m)
     => KThrow m -> P4.UnaryOperation -> Value mode -> m (Value mode)
unOp throw op val = case (op, val) of
  (P4.Not,    VBool d b)             -> mrgReturn (VBool d (symNot b))
  (P4.Not,    _)                     -> kThrow throw "Eval: '!' applied to a non-boolean value"
  (P4.Uplus,  _)                     -> mrgReturn val
  (P4.Uminus, VBits d (SomeBV bits)) -> mrgReturn (VBits d (SomeBV (0 - bits)))
  (P4.Uminus, VInt d w i)            -> mrgReturn (VInt d w (negate i))
  (P4.Uminus, VInteger d i)          -> mrgReturn (VInteger d (negate i))
  (P4.Uminus, _)                     -> kThrow throw "Eval: unary minus on a non-numeric value"
  (P4.BNot,   VBits d (SomeBV bits)) -> mrgReturn (VBits d (SomeBV (complement bits)))
  (P4.BNot,   _)                     -> kThrow throw "Eval: '~' on a non-bitvector value"

-- | Cast a 'Value' to a target 'Type' (§18.1). Mode-agnostic; mirrors the
-- runtime's prior inline cast semantics exactly (definedness bit preserved;
-- @bit<W>@ extend zero-extends, truncate keeps the low bits; @int<W>@ widen
-- sign-extends, truncate wraps via 'wrapSigned').
castValue :: forall mode m. (EvalModeFull mode, DivOr (U.GetInteger mode), Monad m, TryMerge m)
          => KThrow m -> Value mode -> ValType -> m (Value mode)
castValue throw val targetType = case (val, targetType) of
  -- Cast bitvector to bitvector (extend or truncate)
  (VBits d bits, TBits targetWidth) -> do
    let srcWidth = someBVWidth bits
        tgtWidth = fromIntegral targetWidth
    if srcWidth == tgtWidth
      then mrgReturn val
      else if srcWidth < tgtWidth
        then mrgReturn $ VBits d (bvZext tgtWidth bits)
        else mrgReturn $ VBits d (bvSelect 0 tgtWidth bits)

  -- Cast integer to bitvector using unified bv function
  (VInteger d symInt, TBits targetWidth) -> do
    let tgtWidth = fromIntegral targetWidth
    -- Convert integer to bitvector - requires the integer to be concrete
    case toCon symInt of
      Just intVal -> mrgReturn $ VBits d (bv tgtWidth (intVal :: Integer))
      Nothing -> kThrow throw "castValue: cannot cast symbolic integer to bitvector"

  -- Cast unbounded integer to fixed-width signed integer.
  (VInteger d symInt, TInt targetWidth) ->
    mrgReturn $ VInt d targetWidth symInt

  -- Cast bool to bitvector using unified operations
  (VBool d b, TBits targetWidth) -> do
    let tgtWidth = fromIntegral targetWidth
    -- Create a 1-bit bitvector from the bool using symIte
    let oneBit = U.symIte @mode b (bv 1 (1 :: Integer)) (bv 1 (0 :: Integer))
    if tgtWidth == 1
      then mrgReturn $ VBits d oneBit
      else mrgReturn $ VBits d (bvZext tgtWidth oneBit)

  -- Cast bitvector to bool: 0 = false, non-zero = true
  (VBits d bits, TBool) ->
    mrgReturn $ VBool d (bits U../= (bits - bits))

  -- Cast signed int to signed int (with sign extension or truncation)
  (VInt d srcWidth srcVal, TInt tgtWidth) ->
    if srcWidth == tgtWidth
      then mrgReturn val  -- Same width, no change
      else if srcWidth < tgtWidth
        then mrgReturn $ VInt d tgtWidth srcVal  -- Sign extension: value already represents signed, just widen
        else mrgReturn $ VInt d tgtWidth (wrapSignedG @mode tgtWidth srcVal)  -- Truncation: wrap to target width

  -- Same type, no cast needed
  _ | typeMatches val targetType -> mrgReturn val

  -- Unsupported cast
  _ -> kThrow throw $ "castValue: unsupported cast from " ++ showValType val ++ " to " ++ show targetType
  where
    typeMatches (VBool _ _) TBool = True
    typeMatches (VBits _ _) (TBits _) = True
    typeMatches (VInt _ _ _) (TInt _) = True
    typeMatches (VInteger _ _) (TInt _) = True
    typeMatches (VError _ _) TError = True
    typeMatches _ _ = False

    showValType :: Value mode -> String
    showValType (VBool _ _) = "VBool"
    showValType (VBits _ _) = "VBits"
    showValType (VInt _ w _) = "VInt<" ++ show w ++ ">"
    showValType (VInteger _ _) = "VInteger"
    showValType (VError _ _) = "VError"
    showValType (VStruct fs) = "VStruct{" ++ show (map fst fs) ++ "}"
    showValType (VHeader hdr) = "VHeader(" ++ hdrName hdr ++ ")"
    showValType (VHeaderUnion name _) = "VHeaderUnion(" ++ name ++ ")"
    showValType (VHeaderStack n _ _ _) = "VHeaderStack[" ++ show n ++ "]"
    showValType (VTuple vs) = "VTuple(" ++ show (length vs) ++ ")"
    showValType (VRange _ _) = "VRange"
    showValType (VList vs) = "VList(" ++ show (length vs) ++ ")"
    showValType VVoid = "VVoid"
    showValType VDontCare = "VDontCare"
    showValType VInf = "VInf"
    showValType (VString _ _) = "VString"
    showValType (VVarbit _ _ _ _) = "VVarbit"
    showValType (VPacketTail _) = "VPacketTail"
    showValType (VMissingInput _ _) = "VMissingInput"

-- | Constraint bundle for the monadic value-ops kernel: a mode-agnostic value
-- semantics (one body for concrete and symbolic via Grisette Unified),
-- polymorphic in the result monad @m@. @m@ supplies branching
-- ('U.UnifiedBranching') for the symbolic divergence points (e.g. the symbolic
-- division-by-zero guard) and 'TryMerge' for 'mrgReturn'. The runtime
-- instantiates @m@ at 'EvalI'; the compile-time fold at its own monad.
type KOp mode m =
  ( EvalModeFull mode
  , BV (U.GetSomeWordN mode)
  , DivOr (U.GetInteger mode)
  , U.UnifiedBranching mode m
  , Monad m
  , TryMerge m
  )

-- | Binary operators (§18.1). Mode-agnostic; mirrors the runtime's prior inline
-- @evalBinOp@ semantics exactly. Errors are raised through the supplied
-- 'KThrow'; the symbolic division-by-zero guard branches with 'U.mrgIf'. Mixed
-- @bit@/@bool@ bitwise cases delegate to the kernel 'castValue'; the equality
-- family (header/stack/varbit/struct/tuple/list) recurses through 'binOp'.
binOp :: forall mode m. KOp mode m
      => KThrow m -> P4.BinaryOperation -> Value mode -> Value mode -> m (Value mode)
binOp throw op left right = restampDef <$> case (op, left, right) of
  -- Logical && / || over already-evaluated values. The side-effecting
  -- short-circuit form lives in the Core evaluator; these eager cases serve the
  -- compile-time constant fold and the spec-atom evaluator, where both operands
  -- are values with no side effects. Result definedness is set by 'restampDef'.
  (P4.And, VBool _ a, VBool _ b) -> mrgReturn $ VBool (toSym True) (a .&& b)
  (P4.Or, VBool _ a, VBool _ b) -> mrgReturn $ VBool (toSym True) (a .|| b)

  -- Comparison operations on booleans
  (P4.Eq, VBool _ a, VBool _ b) -> mrgReturn $ VBool (toSym True) (a U..== b)
  (P4.NEQ, VBool _ a, VBool _ b) -> mrgReturn $ VBool (toSym True) (a U../= b)

  -- Comparison operations on P4 error values
  (P4.Eq, VError _ a, VError _ b) ->
    mrgReturn $ VBool (toSym True) (errorNameEq @mode a b)
  (P4.NEQ, VError _ a, VError _ b) ->
    mrgReturn $ VBool (toSym True) (errorNameNeq @mode a b)

  -- Header equality: invalid headers compare equal to invalid headers; valid
  -- headers compare field-wise.
  (P4.Eq, VHeader h1, VHeader h2) | hdrName h1 == hdrName h2 -> do
    (eq, def) <- headerEq throw h1 h2
    mrgReturn $ VBool def eq
  (P4.NEQ, VHeader h1, VHeader h2) | hdrName h1 == hdrName h2 -> do
    (eq, def) <- headerEq throw h1 h2
    mrgReturn $ VBool def (symNot eq)

  -- Header union equality (P4-16 spec §8.18): two unions are equal iff all
  -- corresponding member headers are equal — either all members invalid in
  -- both, or the same member valid in both with equal header values. Reduces to
  -- member-wise 'headerEq'.
  (P4.Eq, VHeaderUnion n1 ms1, VHeaderUnion n2 ms2)
    | n1 == n2 && map fst ms1 == map fst ms2 -> do
      (eq, def) <- headerUnionEq throw ms1 ms2
      mrgReturn $ VBool def eq
  (P4.NEQ, VHeaderUnion n1 ms1, VHeaderUnion n2 ms2)
    | n1 == n2 && map fst ms1 == map fst ms2 -> do
      (eq, def) <- headerUnionEq throw ms1 ms2
      mrgReturn $ VBool def (symNot eq)

  -- Varbit equality compares the actual extracted length and the normalized
  -- max-width backing bits.
  (P4.Eq, VVarbit _ maxW1 bits1 len1, VVarbit _ maxW2 bits2 len2) | maxW1 == maxW2 ->
    case compareVarbits @mode bits1 len1 bits2 len2 of
      Just result -> mrgReturn $ VBool (toSym True) result
      Nothing -> kThrow throw "evalBinOp: varbit width mismatch in Eq"
  (P4.NEQ, VVarbit _ maxW1 bits1 len1, VVarbit _ maxW2 bits2 len2) | maxW1 == maxW2 ->
    case compareVarbits @mode bits1 len1 bits2 len2 of
      Just result -> mrgReturn $ VBool (toSym True) (symNot result)
      Nothing -> kThrow throw "evalBinOp: varbit width mismatch in NEQ"

  -- Header stack equality compares stack elements. The runtime nextIndex is
  -- parser state, not part of the stack's value equality.
  (P4.Eq, VHeaderStack size1 _ elemType1 elems1, VHeaderStack size2 _ elemType2 elems2)
    | size1 == size2 && elemType1 == elemType2 -> do
      (eq, def) <- headerStackEq throw elems1 elems2
      mrgReturn $ VBool def eq
  (P4.NEQ, VHeaderStack size1 _ elemType1 elems1, VHeaderStack size2 _ elemType2 elems2)
    | size1 == size2 && elemType1 == elemType2 -> do
      (eq, def) <- headerStackEq throw elems1 elems2
      mrgReturn $ VBool def (symNot eq)

  -- Struct/tuple/list equality (P4-16 spec §8): two aggregates are equal iff
  -- they have the same shape and all corresponding components are recursively
  -- equal. Structs additionally require matching field names.
  (P4.Eq, VStruct fs1, VStruct fs2) | map fst fs1 == map fst fs2 -> do
    (eq, def) <- structEq throw (map snd fs1) (map snd fs2)
    mrgReturn $ VBool def eq
  (P4.NEQ, VStruct fs1, VStruct fs2) | map fst fs1 == map fst fs2 -> do
    (eq, def) <- structEq throw (map snd fs1) (map snd fs2)
    mrgReturn $ VBool def (symNot eq)
  (P4.Eq, VTuple vs1, VTuple vs2) | length vs1 == length vs2 -> do
    (eq, def) <- structEq throw vs1 vs2
    mrgReturn $ VBool def eq
  (P4.NEQ, VTuple vs1, VTuple vs2) | length vs1 == length vs2 -> do
    (eq, def) <- structEq throw vs1 vs2
    mrgReturn $ VBool def (symNot eq)
  (P4.Eq, VList vs1, VList vs2) | length vs1 == length vs2 -> do
    (eq, def) <- structEq throw vs1 vs2
    mrgReturn $ VBool def eq
  (P4.NEQ, VList vs1, VList vs2) | length vs1 == length vs2 -> do
    (eq, def) <- structEq throw vs1 vs2
    mrgReturn $ VBool def (symNot eq)

  -- Bitvector arithmetic (mode-polymorphic)
  -- When widths differ, zero-extend the narrower operand to the wider width first (P4 implicit cast)
  (P4.Plus, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (a' + b')

  (P4.Minus, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (a' - b')

  (P4.Times, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (a' * b')

  (P4.Div, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in U.mrgIf @mode (b' U..== (b' - b'))
         (kThrow throw "evalBinOp: division by zero in Div")
         (mrgReturn $ VBits (toSym True) (divOr (a' - a') a' b'))

  (P4.Mod, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in U.mrgIf @mode (b' U..== (b' - b'))
         (kThrow throw "evalBinOp: division by zero in Mod")
         (mrgReturn $ VBits (toSym True) (modOr (a' - a') a' b'))

  -- Saturating arithmetic on bitvectors
  (P4.SatPlus, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in satBinOp throw SatAdd a' b'

  (P4.SatMinus, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in satBinOp throw SatSub a' b'

  -- Saturating arithmetic on signed int<W>: clamp to [-2^(W-1), 2^(W-1)-1]
  (P4.SatPlus, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> satClampInt w1 (a + b)
  (P4.SatMinus, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> satClampInt w1 (a - b)

  -- Bitwise operations on bitvectors
  (P4.BAnd, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (a' .&. b')

  (P4.BOr, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (a' .|. b')

  (P4.BXor, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBits (toSym True) (xor a' b')

  -- Mixed bitvector/bool bitwise ops: cast bool to same-width bitvector then apply.
  -- Arises from P4 precedence: `x & (a != b)` where `!=` binds tighter than `&`.
  (P4.BAnd, VBits d bits, VBool _ b) -> do
    rhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BAnd (VBits d bits) rhs
  (P4.BAnd, VBool _ b, VBits d bits) -> do
    lhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BAnd lhs (VBits d bits)
  (P4.BOr, VBits d bits, VBool _ b) -> do
    rhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BOr (VBits d bits) rhs
  (P4.BOr, VBool _ b, VBits d bits) -> do
    lhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BOr lhs (VBits d bits)
  (P4.BXor, VBits d bits, VBool _ b) -> do
    rhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BXor (VBits d bits) rhs
  (P4.BXor, VBool _ b, VBits d bits) -> do
    lhs <- castValue throw (VBool (toSym True) b) (TBits (fromIntegral (someBVWidth bits)))
    binOp throw P4.BXor lhs (VBits d bits)

  -- Bitvector comparisons (mode-agnostic via Grisette Unified SymEq/SymOrd).
  -- When widths differ, zero-extend the narrower operand first (P4 implicit cast)
  (P4.Eq, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U..== b')

  (P4.NEQ, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U../= b')

  (P4.LE, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U..< b')

  (P4.LEQ, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U..<= b')

  (P4.GE, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U..> b')

  (P4.GEQ, VBits _ a, VBits _ b) ->
    let (a', b') = widenToMatch a b
    in mrgReturn $ VBool (toSym True) (a' U..>= b')

  -- Signed integer (int<N>) comparisons - use Grisette Unified operators
  (P4.LE, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U..< b)
  (P4.LEQ, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U..<= b)
  (P4.GE, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U..> b)
  (P4.GEQ, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U..>= b)
  (P4.Eq, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U..== b)
  (P4.NEQ, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VBool (toSym True) (a U../= b)

  -- Signed integer (int<N>) arithmetic - use Num instance
  (P4.Plus, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VInt (toSym True) w1 (a + b)
  (P4.Minus, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VInt (toSym True) w1 (a - b)
  (P4.Times, VInt _ w1 a, VInt _ w2 b) | w1 == w2 -> mrgReturn $ VInt (toSym True) w1 (a * b)

  -- Signed integer shift operations (arithmetic shift; amount is compile-time known)
  (P4.ShiftRight, VInt _ w a, VBits _ b) -> do
    shiftAmt <- bitsToShiftAmount throw b
    -- Arithmetic right shift = floor division by 2^shiftAmt (preserves sign).
    let divisor = fromInteger (2 ^ shiftAmt) :: U.GetInteger mode
    mrgReturn $ VInt (toSym True) w (divOr a a divisor)

  (P4.ShiftLeft, VInt _ w a, VBits _ b) -> do
    shiftAmt <- bitsToShiftAmount throw b
    -- Left shift = a * 2^shiftAmt, re-wrapped to the signed width.
    mrgReturn $ VInt (toSym True) w (wrapSignedG @mode w (a * fromInteger (2 ^ shiftAmt)))

  -- Shift operations on bitvectors
  -- P4 shift: result has same width as left operand, shift amount from right operand
  (P4.ShiftLeft, VBits _ a, VBits _ b) ->
    bvShift symShift a b

  (P4.ShiftRight, VBits _ a, VBits _ b) ->
    bvShift symShiftNegated a b

  -- Arbitrary-precision integer (`int`) arithmetic and comparisons (P4 spec
  -- "Operations on arbitrary-precision integers"). Computations are carried out
  -- without loss of information; division/modulo truncate toward zero and are
  -- illegal on a negative operand (raised here), mirroring p4c's both-Type_InfInt
  -- constant-folding branch. Bitwise ops on `int` are absent by design (the spec
  -- forbids them); a mixed `int`/fixed-width operation is reconciled by the
  -- caller's implicit cast, never here.
  (P4.Plus,  VInteger _ a, VInteger _ b) -> mrgReturn $ VInteger (toSym True) (a + b)
  (P4.Minus, VInteger _ a, VInteger _ b) -> mrgReturn $ VInteger (toSym True) (a - b)
  (P4.Times, VInteger _ a, VInteger _ b) -> mrgReturn $ VInteger (toSym True) (a * b)

  (P4.ShiftLeft, lhs, rhs) ->
    kThrow throw $ "evalBinOp: unsupported ShiftLeft types: left=" ++ showValueType lhs ++ " right=" ++ showValueType rhs

  -- Concatenation: high ++ low
  (P4.Concat, VBits d1 bv1, VBits d2 bv2) ->
    mrgReturn $ VBits (d1 .&& d2) (bvConcat bv1 bv2)

  -- Member should not reach here
  (P4.Member, _, _) ->
    kThrow throw "evalBinOp: Member should be handled in expression"

  (P4.Div, VInteger _ a, VInteger _ b) ->
    let z = a - a
    in U.mrgIf @mode (b U..== z)
         (kThrow throw "evalBinOp: division by zero in Div on int")
         (U.mrgIf @mode ((a U..< z) .|| (b U..< z))
            (kThrow throw "evalBinOp: division by a negative int is illegal in P4 (arbitrary-precision integers)")
            (mrgReturn $ VInteger (toSym True) (divOr z a b)))

  (P4.Mod, VInteger _ a, VInteger _ b) ->
    let z = a - a
    in U.mrgIf @mode (b U..== z)
         (kThrow throw "evalBinOp: division by zero in Mod on int")
         (U.mrgIf @mode ((a U..< z) .|| (b U..< z))
            (kThrow throw "evalBinOp: modulo by a negative int is illegal in P4 (arbitrary-precision integers)")
            (mrgReturn $ VInteger (toSym True) (modOr z a b)))

  (P4.Eq,  VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U..== b)
  (P4.NEQ, VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U../= b)
  (P4.LE,  VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U..< b)
  (P4.LEQ, VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U..<= b)
  (P4.GE,  VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U..> b)
  (P4.GEQ, VInteger _ a, VInteger _ b) -> mrgReturn $ VBool (toSym True) (a U..>= b)

  _ -> kThrow throw $ "evalBinOp: unsupported operation or type mismatch: " ++ show op
         ++ " with lhs=" ++ showValueType left ++ " rhs=" ++ showValueType right
         ++ " (lhs_width=" ++ showWidth left ++ ", rhs_width=" ++ showWidth right ++ ")"
  where
    -- A binary result's definedness is the meet of its operands' definedness: a
    -- value computed from an uninitialized operand is itself uninitialized (the
    -- §"Reading uninitialized values" taint, consumed by
    -- 'Runtime.Fresh.realizeLeafRead'). Re-stamped uniformly here so the cases
    -- need not thread it. The meet is taken ONLY when both operands are scalar
    -- leaves carrying a single definedness flag; composite operands
    -- (header/struct/tuple/list/stack equality) carry per-leaf definedness, so
    -- 'scalarDef' returns 'Nothing' and the result is left exactly as the case
    -- produced it — no definedness is fabricated for them here.
    restampDef :: Value mode -> Value mode
    restampDef v = case (scalarDef left, scalarDef right) of
      (Just dl, Just dr) -> setScalarDef (dl .&& dr) v
      _                  -> v

    scalarDef :: Value mode -> Maybe (GetBool mode)
    scalarDef (VBool d _)       = Just d
    scalarDef (VBits d _)       = Just d
    scalarDef (VInt d _ _)      = Just d
    scalarDef (VInteger d _)    = Just d
    scalarDef (VError d _)      = Just d
    scalarDef (VVarbit d _ _ _) = Just d
    scalarDef _                 = Nothing

    setScalarDef :: GetBool mode -> Value mode -> Value mode
    setScalarDef d v = case v of
      VBool _ x       -> VBool d x
      VBits _ x       -> VBits d x
      VInt _ w x      -> VInt d w x
      VInteger _ x    -> VInteger d x
      VError _ x      -> VError d x
      VVarbit _ w b l -> VVarbit d w b l
      _               -> v

    -- | Bitvector shift: result width = the value operand's width; the shift
    -- amount is reconciled to that width, then applied with the unified
    -- 'symShift' (left) / 'symShiftNegated' (right). Mode-agnostic; over-width
    -- shift amounts saturate to zero (Grisette 'SymShift' semantics).
    bvShift :: (GetSomeWordN mode -> GetSomeWordN mode -> GetSomeWordN mode)
            -> GetSomeWordN mode -> GetSomeWordN mode -> m (Value mode)
    bvShift sh val amt =
      let vw   = someBVWidth val
          aw   = someBVWidth amt
          w    = max vw aw
          valE = if vw == w then val else bvZext w val
          amtE = if aw == w then amt else bvZext w amt
          res  = sh valE amtE
      in mrgReturn $ VBits (toSym True) (if vw == w then res else bvSelect 0 vw res)

    showValueType :: Value mode -> String
    showValueType (VBool _ _) = "VBool"
    showValueType (VBits _ _) = "VBits"
    showValueType (VInt _ w _) = "VInt<" ++ show w ++ ">"
    showValueType (VInteger _ _) = "VInteger"
    showValueType (VError _ _) = "VError"
    showValueType VVoid = "VVoid"
    showValueType (VRange _ _) = "VRange"
    showValueType (VList vs) = "VList<" ++ show (length vs) ++ ">"
    showValueType (VStruct _) = "VStruct"
    showValueType (VHeader h) = "VHeader<" ++ hdrName h ++ ">"
    showValueType (VHeaderUnion name _) = "VHeaderUnion<" ++ name ++ ">"
    showValueType (VHeaderStack sz _ _ _) = "VHeaderStack<" ++ show sz ++ ">"
    showValueType (VTuple vs) = "VTuple<" ++ show (length vs) ++ ">"
    showValueType VDontCare = "VDontCare"
    showValueType VInf = "VInf"
    showValueType (VString _ _) = "VString"
    showValueType (VVarbit _ _ _ _) = "VVarbit"
    showValueType (VPacketTail _) = "VPacketTail"
    showValueType (VMissingInput _ _) = "VMissingInput"

    showWidth :: Value mode -> String
    showWidth (VBits _ bits) = show (someBVWidth bits)
    showWidth (VInt _ w _) = show w
    showWidth _ = "N/A"

-- | Compare two varbit values: equal extracted lengths and equal normalized
-- max-width backing bits (pure; mode-polymorphic).
compareVarbits :: forall mode. EvalModeFull mode
               => GetSomeWordN mode -> GetInteger mode
               -> GetSomeWordN mode -> GetInteger mode
               -> Maybe (GetBool mode)
compareVarbits bits1 len1 bits2 len2 =
  Just $ (len1 U..== len2) .&& (bits1 U..== bits2)

-- | Compare headers according to the P4 header equality rule: invalid headers
-- compare equal, valid headers compare field-wise. Returns @(equal, defined)@:
-- the validity bits are always defined, so the result is undefined only in the
-- both-valid branch when a compared field is itself undefined — hence
-- @def = not validBoth || fieldsDef@ (fields are read only when both valid).
headerEq :: forall mode m. KOp mode m
         => KThrow m -> Header mode -> Header mode -> m (GetBool mode, GetBool mode)
headerEq throw h1 h2
  | map fst (hdrFields h1) /= map fst (hdrFields h2) =
      kThrow throw $ "headerEq: field mismatch between " ++ hdrName h1 ++ " and " ++ hdrName h2
  | otherwise = do
      (fieldsEqual, fieldsDef) <-
        foldM compareField (toSym True, toSym True) (zip (hdrFields h1) (hdrFields h2))
      let validBoth   = hdrValid h1 .&& hdrValid h2
          invalidBoth = symNot (hdrValid h1) .&& symNot (hdrValid h2)
      mrgReturn ( invalidBoth .|| (validBoth .&& fieldsEqual)
                , symNot validBoth .|| fieldsDef )
  where
    compareField (accEq, accDef) ((_, leftVal), (_, rightVal)) = do
      result <- binOp throw P4.Eq leftVal rightVal
      case result of
        VBool def equal -> mrgReturn (accEq .&& equal, accDef .&& def)
        _ -> kThrow throw "headerEq: field equality did not produce a bool"

-- | Compare header unions (P4-16 spec §8.18): member-wise 'headerEq'. Returns
-- @(equal, defined)@; definedness is the meet of the member comparisons'.
headerUnionEq :: forall mode m. KOp mode m
              => KThrow m -> [(String, Header mode)] -> [(String, Header mode)]
              -> m (GetBool mode, GetBool mode)
headerUnionEq throw ms1 ms2 = foldM compareMember (toSym True, toSym True) (zip ms1 ms2)
  where
    compareMember (accEq, accDef) ((_, h1), (_, h2)) = do
      (eq, def) <- headerEq throw h1 h2
      mrgReturn (accEq .&& eq, accDef .&& def)

-- | Compare header stacks element-by-element. Returns @(equal, defined)@.
headerStackEq :: forall mode m. KOp mode m
              => KThrow m -> [Value mode] -> [Value mode] -> m (GetBool mode, GetBool mode)
headerStackEq throw elems1 elems2
  | length elems1 /= length elems2 =
      kThrow throw "headerStackEq: stack size mismatch"
  | otherwise =
      foldM compareElem (toSym True, toSym True) (zip elems1 elems2)
  where
    compareElem (accEq, accDef) (leftVal, rightVal) = do
      result <- binOp throw P4.Eq leftVal rightVal
      case result of
        VBool def equal -> mrgReturn (accEq .&& equal, accDef .&& def)
        _ -> kThrow throw "headerStackEq: element equality did not produce a bool"

-- | Element-wise equality fold for aggregate values (structs/tuples/lists), per
-- P4-16 spec §8: two aggregates are equal iff all corresponding components are
-- recursively equal. The shape check (struct field names, tuple/list length) is
-- performed by the caller's pattern guard. Returns @(equal, defined)@: every
-- component is always read, so definedness is the meet of the components'.
structEq :: forall mode m. KOp mode m
         => KThrow m -> [Value mode] -> [Value mode] -> m (GetBool mode, GetBool mode)
structEq throw xs ys = foldM compareComponent (toSym True, toSym True) (zip xs ys)
  where
    compareComponent (accEq, accDef) (leftVal, rightVal) = do
      result <- binOp throw P4.Eq leftVal rightVal
      case result of
        VBool def equal -> mrgReturn (accEq .&& equal, accDef .&& def)
        _ -> kThrow throw "structEq: component equality did not produce a bool"

-- | Convert a bitvector to an Int shift amount. The shift amount must be
-- concrete (compile-time known) for shifts.
bitsToShiftAmount :: forall mode m. KOp mode m
                  => KThrow m -> GetSomeWordN mode -> m Int
bitsToShiftAmount throw bits = withMode @mode
  (case bits of
     SomeBV w -> mrgReturn (fromIntegral (toInteger w))
     SomeBVLit _ -> kThrow throw "bitsToShiftAmount: SomeBVLit is not supported")
  (case bits of
     SomeBV (w :: SymWordN n) ->
       -- Try toCon directly on the bitvector first (works for concrete symbolic values)
       case (toCon w :: Maybe (WordN n)) of
         Just concreteW -> mrgReturn (fromIntegral (toInteger concreteW))
         Nothing ->
           -- Fallback: try converting to SymInteger (rarely works but keep for completeness)
           let symInt :: SymInteger = Grisette.symFromIntegral w
           in case toCon symInt of
                Just (concreteVal :: Integer) -> mrgReturn (fromIntegral concreteVal)
                Nothing -> kThrow throw $ "shift amount must be compile-time known (got symbolic value: " ++ show w ++ ")"
     SomeBVLit _ -> kThrow throw "bitsToShiftAmount: SomeBVLit is not supported")

-- | Shift by an amount that the elaborator has already proven to be a
-- non-negative compile-time integer. Keeping this as a distinct operation avoids
-- treating a generic runtime 'VInteger' operand as a shift amount.
shiftByKnownInteger :: forall mode m. KOp mode m
                    => KThrow m -> P4.BinaryOperation -> Value mode -> Integer -> m (Value mode)
shiftByKnownInteger throw op val amt
  | amt < 0 = kThrow throw "shift amount must be non-negative"
  | otherwise = case (op, val) of
      (P4.ShiftRight, VInt _ w a) ->
        let divisor = fromInteger (2 ^ amt) :: U.GetInteger mode
        in mrgReturn $ VInt (toSym True) w (divOr a a divisor)
      (P4.ShiftLeft, VInt _ w a) ->
        mrgReturn $ VInt (toSym True) w (wrapSignedG @mode w (a * fromInteger (2 ^ amt)))
      (P4.ShiftLeft, VBits _ a) ->
        bvShiftKnown symShift a amt
      (P4.ShiftRight, VBits _ a) ->
        bvShiftKnown symShiftNegated a amt
      (P4.ShiftLeft, VInteger _ a) ->
        mrgReturn $ VInteger (toSym True) (a * fromInteger (2 ^ amt))
      (P4.ShiftRight, VInteger _ a) ->
        let z = a - a
            divisor = fromInteger (2 ^ amt) :: U.GetInteger mode
        in mrgReturn $ VInteger (toSym True) (divOr z a divisor)
      _ ->
        kThrow throw "shiftByKnownInteger: unsupported operation or value type"
  where
    bvShiftKnown :: (GetSomeWordN mode -> GetSomeWordN mode -> GetSomeWordN mode)
                 -> GetSomeWordN mode -> Integer -> m (Value mode)
    bvShiftKnown sh bits shiftAmt =
      let vw   = someBVWidth bits
          aw   = max 1 (integerBitWidth shiftAmt)
          w    = max vw aw
          valE = if vw == w then bits else bvZext w bits
          amtE = bv w shiftAmt
          res  = sh valE amtE
      in mrgReturn $ VBits (toSym True) (if vw == w then res else bvSelect 0 vw res)

    integerBitWidth :: Integer -> Int
    integerBitWidth n
      | n <= 0    = 1
      | otherwise = go n
      where
        go 0 = 0
        go k = 1 + go (k `div` 2)

-- | Saturating operation direction.
data SatOp = SatAdd | SatSub

-- | Saturating arithmetic on unsigned bitvectors: clamps to [0, allOnes].
-- Mode-agnostic — overflow/underflow is detected with the unified comparison
-- and selected with the unified 'symIte'; the bounds (0 = @a-a@, allOnes =
-- @complement (a-a)@) are derived from the operand width without unwrapping.
satBinOp :: forall mode m. KOp mode m
         => KThrow m -> SatOp -> GetSomeWordN mode -> GetSomeWordN mode -> m (Value mode)
satBinOp _ op a b =
  let zero    = a - a
      allOnes = complement zero
  in mrgReturn $ VBits (toSym True) $ case op of
       -- unsigned add overflow iff the sum wraps below an operand
       SatAdd -> let s = a + b in U.symIte @mode (s U..< a) allOnes s
       -- unsigned sub underflow iff a < b
       SatSub -> U.symIte @mode (a U..< b) zero (a - b)

-- | Signed saturating result for int<W>: clamps an unbounded integer result to
-- the signed range [-2^(W-1), 2^(W-1)-1]. Mode-polymorphic; only the clamp
-- selection diverges, expressed with the unified symIte.
satClampInt :: forall mode m. KOp mode m
            => Integer -> GetInteger mode -> m (Value mode)
satClampInt w raw =
  let maxV = fromInteger (2 ^ (w - 1) - 1)
      minV = fromInteger (negate (2 ^ (w - 1)))
  in mrgReturn $ VInt (toSym True) w
       (U.symIte @mode (raw U..> maxV) maxV (U.symIte @mode (raw U..< minV) minV raw))

-- | Bit slice @e[hi:lo]@ (§8.5 / §18.1). The bounds are compile-time @Int@s.
-- Only bitvectors are sliceable (int<W> slicing is unimplemented, matching the
-- runtime). Faithful relocation of the prior @Eval@ @ESlice@ value-op.
slice :: forall mode m. KOp mode m
      => KThrow m -> Value mode -> Int -> Int -> m (Value mode)
slice throw bval hi lo = case bval of
  VBits d bits -> mrgReturn (VBits d (bvExtract hi lo bits))
  _            -> kThrow throw "Eval: slice of a non-bitvector value"


-- | Conditional @c ? t : e@ (§18.1) as a pure value-op over already-evaluated
-- operands. The runtime's own @ETernary@ stays lazy/monadic (it evaluates only
-- the taken branch / merges sub-expression evaluations); this kernel form selects
-- between two computed values and serves the compile-time fold. Mode-agnostic via
-- the unified branch.
ternary :: forall mode m. (KOp mode m)
        => KThrow m -> Value mode -> Value mode -> Value mode -> m (Value mode)
ternary throw cond t e = case cond of
  VBool _ b -> U.mrgIf @mode b (mrgReturn t) (mrgReturn e)
  _         -> kThrow throw "Eval: ternary condition is not boolean"


-- | Field access on a compile-time-known aggregate (§18.1: "field of a
-- struct, header, or header union value"). Pure lookup; the runtime's
-- 'Runtime.FieldAccess.evalFieldAccess' keeps the header-validity warning and
-- the parser-state stack pseudo-fields (@.next@/@.last@), which are effects and
-- stay out of the kernel. Error strings match the runtime exactly.
projectField :: forall mode m. KOp mode m
             => KThrow m -> Value mode -> String -> m (Value mode)
projectField throw baseVal fieldName = case baseVal of
  VStruct fields -> case lookup fieldName fields of
    Just v  -> mrgReturn v
    Nothing -> kThrow throw $ "evalFieldAccess: field not found in struct: " ++ fieldName
  VHeader hdr -> case lookup fieldName (hdrFields hdr) of
    Just v  -> mrgReturn v
    Nothing -> kThrow throw $ "evalFieldAccess: field not found in header: " ++ fieldName
  VHeaderUnion _ members -> case lookup fieldName members of
    Just hdr -> mrgReturn (VHeader hdr)
    Nothing  -> kThrow throw $ "evalFieldAccess: field not found in header_union: " ++ fieldName
  _ -> kThrow throw "evalFieldAccess: expected struct or header, got value"


-- | Indexing a compile-time-known tuple value by a compile-time-known index
-- (§18.1). Header-stack indexing is NOT a compile-time op (stack contents are
-- runtime/parser state), so it stays in the runtime's store-backed @EIndex@;
-- only CTK tuples reach the fold.
indexTuple :: forall mode m. Monad m => KThrow m -> Value mode -> Integer -> m (Value mode)
indexTuple throw aggVal i = case aggVal of
  VTuple vs
    | i >= 0 && i < toInteger (length vs) -> pure (vs !! fromInteger i)
    | otherwise -> kThrow throw ("indexTuple: index out of bounds: " ++ show i)
  _ -> kThrow throw "indexTuple: expected a tuple value"

-- | Which bound of the @minSizeInBits@/@maxSizeInBits@ family (§18,
-- sec-minsizeinbits) to compute. The two agree except on @varbit@.
data SizeBound = SizeMin | SizeMax

-- | Size in bits of a serializable type (§18 "Compile-time size determination"),
-- recursive on the type per the spec table. min and max differ only for
-- @varbit<N>@ (min 0, max N). Non-serializable / undeterminable types (incl.
-- type variables) are a compile-time error, per the spec. The @...InBytes@
-- variants are @(bits + 7) >> 3@ at the call site. (Structurally mirrors the
-- pure @typeWidthBits@ in @Eval.ParserFuel@; kept separate for now.)
sizeInBitsOfType :: forall m. Monad m => KThrow m -> SizeBound -> ValType -> m Integer
sizeInBitsOfType throw bound = go
  where
    go :: ValType -> m Integer
    go ty = case ty of
      TBool              -> pure 1
      TBits w            -> pure w
      TInt w             -> pure w
      TVarbit w          -> pure (case bound of SizeMin -> 0; SizeMax -> w)
      TStruct _ fs       -> sum         <$> traverse (go . snd) fs
      THeader _ fs       -> sum         <$> traverse (go . snd) fs
      THeaderUnion _ fs  -> foldr max 0 <$> traverse (go . snd) fs
      THeaderStack e n   -> (n *)       <$> go e
      TEnum _ _ (Just u) -> go u
      _                  -> kThrow throw ("sizeInBitsOfType: undefined for type: " ++ show ty)
