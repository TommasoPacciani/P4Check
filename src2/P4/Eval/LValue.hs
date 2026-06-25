{-# LANGUAGE GHC2024 #-}

module Eval.LValue
  ( assignLValueWith
  , resolveLValueWith
  , readLRef
  , writeLRefWith
  , readCell
  , writeCellWith
  , readValueSteps
  , writeValueSteps
  , liftCell
  , stackFieldName
  , stackLValueName
  ) where

import Grisette
  ( Mergeable, bvExtract, mrgReturn, symNot, toSym )
import qualified Grisette.Unified as U

import qualified Core as C
import qualified Surface.Ast as CA
import Eval.Types (EvalOps(..), LRef(..), LStep(..))
import Runtime.Cell
  ( cellToValue, readObjectPath, valueToCell, writeObjectPath )
import Runtime.Env
  ( Cell(..), EvalCStep, EvalContext(..), EvalI, RuntimeState
  , envVarScopes, interpError, lookupMaybe, rtEnv, rtStore, storeCells
  , updateLoc )
import Runtime.FieldAccess (evalFieldAccess)
import Runtime.Fresh (undefinedRead)
import Runtime.LValue (updateFieldInValue, updateSliceInValue)
import Runtime.Monad
  ( ControlAbort(..), emitHeaderStackOOB, get, throwControl )
import Runtime.Ops (someBVWidth)
import Runtime.Stateful
  ( appendStatefulWrite, readStatefulObject, statefulIndexInBounds )
import Runtime.Stateful.Lane (StatefulObject)
import Runtime.Stateful.Types (Carrier, cElemType)
import Runtime.Target (UndefSite(..))
import Runtime.Type (P4Error(..), VType(..), ValType)
import Runtime.Value (Value(..))
import Runtime.Value.Conversion (vBitsToSymInteger)

-- | Resolve and write a Core l-value. Variable, struct/header field, and
-- header-stack pseudo-field (@.next@) l-values update the base functionally
-- | Assign to a Core l-value via the P3 location model: resolve the l-value to
-- its cell + frozen access path once, then write through the cell (a direct
-- lane store for fields; a carrier select/store for header-stack indices). No
-- functional spine rebuild.
assignLValueWith :: forall x mode. EvalCStep mode
                 => EvalOps x mode -> C.Expr x -> Value mode -> EvalI mode ()
assignLValueWith ops lhs val = do
  -- Defense-in-depth: the written value must match the WIDTH of the l-value's
  -- elaborated type. The elaborator already forces source assignments to that
  -- type, so a mismatch can only be an evaluator/extern bug (e.g. an extern
  -- out-parameter producing a wrong-width value) — fail loud, never mis-store.
  checkWidth (C.exprValType lhs) val
  ref <- resolveLValueWith ops lhs
  writeLRefWith (eoDemand ops) ref val
  where
    checkWidth :: Maybe ValType -> Value mode -> EvalI mode ()
    checkWidth (Just (TBits w)) (VBits _ b)   = same "bit" w (toInteger (someBVWidth b))
    checkWidth (Just (TInt  w)) (VInt _ vw _) = same "int" w vw
    checkWidth _                _             = mrgReturn ()

    same :: String -> Integer -> Integer -> EvalI mode ()
    same kind want got
      | want == got = mrgReturn ()
      | otherwise   = interpError $ "assignLValue: width mismatch — writing "
          ++ kind ++ "<" ++ show got ++ "> into an l-value of type "
          ++ kind ++ "<" ++ show want ++ ">"

-- | Surface name of a header-stack pseudo-field.
stackFieldName :: C.StackField -> String
stackFieldName = \case
  C.SFNext -> "next"; C.SFLast -> "last"; C.SFSize -> "size"; C.SFLastIndex -> "lastIndex"

-- | A readable access-path name for the base of a header-stack index, used as
-- the subject of an out-of-bounds diagnostic (e.g. @hdr.stack@). Falls back to
-- the generic @"header stack"@ for l-value shapes that carry no name.
stackLValueName :: C.Expr x -> String
stackLValueName (C.Expr _ node) = case node of
  C.EName (C.BVar n)    -> n
  C.EField base f       -> stackLValueName base ++ "." ++ f
  C.EStackField sf base -> stackLValueName base ++ "." ++ stackFieldName sf
  C.ECoerce inner       -> stackLValueName inner
  C.EIndex base _       -> stackLValueName base ++ "[]"
  _                     -> "header stack"

-- | Resolve a Core l-value to an 'LRef', evaluating only the index
-- sub-expressions (exactly once) and looking up the root location once.
resolveLValueWith :: forall x mode. EvalCStep mode
                  => EvalOps x mode -> C.Expr x -> EvalI mode (LRef mode)
resolveLValueWith ops = go []
  where
    evalExpr = eoExpr ops
    notYetEval = eoNotYetEval ops

    go :: [LStep mode] -> C.Expr x -> EvalI mode (LRef mode)
    go steps (C.Expr ann node) = case node of
      C.EName (C.BVar n)    -> do
        cfg <- get
        case lookupMaybe (envVarScopes (rtEnv cfg)) n of
          Just loc -> pure (LRef loc steps)
          Nothing  -> interpError ("resolveLValue: unbound variable '" ++ n ++ "'")
      C.EDontCare           -> pure LDiscard
      C.EField base f       -> go (LField (C.aLoc ann) f : steps) base
      C.EStackField sf base -> go (LField (C.aLoc ann) (stackFieldName sf) : steps) base
      C.EIndex base idx     -> do
        idxVal <- evalExpr idx
        symIdx <- vBitsToSymInteger idxVal
        go (LIndex symIdx (C.aLoc ann) (stackLValueName base) : steps) base
      C.ESlice base hi lo   -> go (LSlice (toInteger hi) (toInteger lo) : steps) base
      C.ECoerce inner       -> go steps inner
      _                     -> notYetEval "resolve of this l-value form" (C.aLoc ann)

-- | Read the value currently stored at a resolved reference (the P3 location
-- model): navigate the resolved steps over the root cell.
readLRef :: forall mode. EvalCStep mode
         => LRef mode -> EvalI mode (Value mode)
readLRef LDiscard = mrgReturn VDontCare
readLRef (LRef loc steps) = do
  cfg  <- get
  cell <- maybe (interpError ("readLRef: dangling location " ++ show loc)) mrgReturn
                (lookupMaybe (storeCells (rtStore cfg)) loc)
  readCell cell steps

-- | Read a value out of a cell following resolved steps. 'Record' descends a
-- field step to a sub-cell; 'Object' addresses by field path (+ optional leaf
-- slice); 'Stack' selects an element via the carrier (bounds-checked, D4 OOB =
-- undefined value + warning; @.next@/@.last@ reject); 'Scalar' navigates the
-- value directly.
readCell :: forall mode. EvalCStep mode
         => Cell mode -> [LStep mode] -> EvalI mode (Value mode)
readCell cell [] = liftCell (cellToValue cell)
readCell (Record fs) (LField _ f : rest) =
  maybe (interpError ("readCell: no field " ++ f)) (`readCell` rest) (lookup f fs)
readCell (Object carrier obj) steps = do
  let (fields, sliceSteps) = span isFieldStep steps
  v <- liftCell (readObjectPath carrier obj (map fieldName fields))
  readValueSteps v sliceSteps
readCell (Stack cap _nextIdx carrier obj) (LIndex i loc nm : rest) = do
  elemV <- stackSelect nm (Just loc) cap carrier obj i
  readValueSteps elemV rest
readCell (Stack cap nextIdx carrier obj) (LField _ f : rest) = case f of
  "size"      -> mrgReturn (VInteger (toSym True) (toSym cap))
  "lastIndex" -> mrgReturn (VInteger (toSym True) (nextIdx - toSym (1 :: Integer)))
  "next"      -> stackSelectChecked cap carrier obj nextIdx >>= (`readValueSteps` rest)
  "last"      -> stackSelectChecked cap carrier obj (nextIdx - toSym (1 :: Integer)) >>= (`readValueSteps` rest)
  _           -> interpError ("readCell: unknown header-stack field " ++ f)
readCell (Scalar v) steps = readValueSteps v steps
readCell _ _ = interpError "readCell: ill-formed access path for this cell"

-- | Write a value at a resolved reference, returning unit; the updated cell is
-- stored back. The dual of 'readCell'.
writeLRefWith :: forall mode. EvalCStep mode
              => (Value mode -> EvalI mode (Value mode))
              -> LRef mode -> Value mode -> EvalI mode ()
writeLRefWith demand LDiscard _ = mrgReturn ()
writeLRefWith demand (LRef loc steps) val = do
  cfg  <- get
  cell <- maybe (interpError ("writeLRef: dangling location " ++ show loc)) mrgReturn
                (lookupMaybe (storeCells (rtStore cfg)) loc)
  cell' <- writeCellWith demand cell steps val
  updateLoc @mode loc cell'

-- | Write @val@ into a cell following resolved steps, returning the new cell.
writeCellWith :: forall mode. EvalCStep mode
              => (Value mode -> EvalI mode (Value mode))
              -> Cell mode -> [LStep mode] -> Value mode -> EvalI mode (Cell mode)
writeCellWith demand _ [] val = liftCell (valueToCell val)
writeCellWith demand (Record fs) (LField _ f : rest) val =
  case lookup f fs of
    Just sub -> do sub' <- writeCellWith demand sub rest val
                   mrgReturn (Record [ (n, if n == f then sub' else c) | (n, c) <- fs ])
    Nothing  -> interpError ("writeCell: no field " ++ f)
writeCellWith demand (Object carrier obj) steps val = do
  let (fields, sliceSteps) = span isFieldStep steps
      path                 = map fieldName fields
  obj' <- case sliceSteps of
    [] -> liftCell (writeObjectPath carrier obj path val)
    _  -> do
      leaf  <- liftCell (readObjectPath carrier obj path)
      leaf' <- writeValueSteps leaf sliceSteps val
      liftCell (writeObjectPath carrier obj path leaf')
  mrgReturn (Object carrier obj')
writeCellWith demand (Stack cap nextIdx carrier obj) (LIndex i loc nm : rest) val = do
  val' <- demand val   -- storing into a stack element lane-encodes the value (a use)
  obj' <- case rest of
    [] -> stackStore nm (Just loc) cap carrier obj i val'
    _  -> do elemV  <- stackSelect nm (Just loc) cap carrier obj i
             elemV' <- writeValueSteps elemV rest val'
             stackStore nm (Just loc) cap carrier obj i elemV'
  mrgReturn (Stack cap nextIdx carrier obj')
writeCellWith demand (Stack cap nextIdx carrier obj) (LField _ f : rest) val = case f of
  -- Writing @hs.next@ is the parser frontier write: write at nextIndex (reject
  -- when full, §sec-expr-hs) and advance nextIndex.
  "next" -> do
    val' <- demand val   -- the parser-frontier write lane-encodes the value (a use)
    let inB = statefulIndexInBounds @mode cap nextIdx
    U.mrgIf @mode inB
      (do obj' <- case rest of
                    [] -> appendStatefulWrite @mode carrier obj nextIdx val'
                    _  -> do e  <- readStatefulObject @mode carrier obj nextIdx
                             e' <- writeValueSteps e rest val'
                             appendStatefulWrite @mode carrier obj nextIdx e'
          mrgReturn (Stack cap (nextIdx + toSym (1 :: Integer)) carrier obj'))
      (throwControl (AbortReject StackOutOfBounds))
  "last"      -> interpError "writeCell: hs.last is read-only"
  "size"      -> interpError "writeCell: hs.size is read-only"
  "lastIndex" -> interpError "writeCell: hs.lastIndex is read-only"
  _           -> interpError ("writeCell: unknown header-stack field " ++ f)
writeCellWith demand (Scalar v) steps val = Scalar <$> writeValueSteps v steps val
writeCellWith _ _ _ _ = interpError "writeCell: ill-formed access path for this cell"

-- | Lift a pure cell-seam result into 'EvalI'.
liftCell :: (EvalCStep mode, Mergeable a) => Either String a -> EvalI mode a
liftCell = either interpError mrgReturn

fieldName :: LStep mode -> String
fieldName (LField _ f) = f
fieldName _            = ""

-- | Is this step a field-path step (as opposed to a trailing bit-slice)? Used
-- to split an 'Object' access path into its field prefix and slice suffix.
isFieldStep :: LStep mode -> Bool
isFieldStep LField{} = True
isFieldStep _        = False

applyReadSlice :: EvalCStep mode
               => Maybe (Integer, Integer) -> Value mode -> EvalI mode (Value mode)
applyReadSlice Nothing v = mrgReturn v
applyReadSlice (Just (hi, lo)) v = case v of
  VBits _ bits -> mrgReturn (VBits (toSym True) (bvExtract (fromInteger hi) (fromInteger lo) bits))
  _            -> interpError "readCell: slice of a non-bitvector value"

-- | Navigate a plain 'Value' by resolved steps (within a header element / a
-- scalar leaf): field access, leaf slice. Stack indices never appear here
-- (stacks do not nest).
readValueSteps :: forall mode. EvalCStep mode
               => Value mode -> [LStep mode] -> EvalI mode (Value mode)
readValueSteps v []                     = mrgReturn v
readValueSteps v (LField mloc f : rest) = evalFieldAccess (Just mloc) v f >>= (`readValueSteps` rest)
readValueSteps v (LSlice hi lo : rest) = applyReadSlice (Just (hi, lo)) v >>= (`readValueSteps` rest)
readValueSteps _ (LIndex{} : _)         = interpError "readCell: index into a non-stack value"

-- | Functional update of a plain 'Value' by resolved steps (within a header
-- element / a scalar leaf).
writeValueSteps :: forall mode. EvalCStep mode
                => Value mode -> [LStep mode] -> Value mode -> EvalI mode (Value mode)
writeValueSteps _ [] val = mrgReturn val
writeValueSteps v (LField _ f : rest) val = do
  -- A terminal field write (rest == []) fully overwrites the child, so the old
  -- child must NOT be read: realizing it here would trap on an undefined leaf
  -- (e.g. an arch bus field with no default — TNA's @ucast_egress_port@) for a
  -- pure write. Read (descend) only when further steps address a sub-part of the
  -- child that has to be preserved.
  child' <- case rest of
    [] -> mrgReturn val
    _  -> do child <- evalFieldAccess Nothing v f
             writeValueSteps child rest val
  updateFieldInValue v f child'
writeValueSteps v allSteps@(LSlice{} : _) val =
  -- Nested bit-slices (@x[hi0:lo0][hi1:lo1]…@) compose: each step selects bits
  -- [off+lo .. off+hi] of the current window, so the absolute write range is the
  -- sum of the los offset by the innermost slice's width. Collapsing to a single
  -- 'updateSliceInValue' touches only the addressed bits, preserving the
  -- definedness of every other bit (a read-modify-write round-trip would not).
  case span isLSlice allSteps of
    (slices, []) ->
      let bounds         = [(hi, lo) | LSlice hi lo <- slices]
          (absLo, width) = foldl (\(off, _) (hi, lo) -> (off + lo, hi - lo + 1)) (0, 0) bounds
      in updateSliceInValue v (absLo + width - 1) absLo width val
    _ -> interpError "writeCell: a bit-slice sub-l-value must itself be a bit-slice"
  where isLSlice LSlice{} = True
        isLSlice _         = False
writeValueSteps _ (LIndex{} : _) _ = interpError "writeCell: index into a non-stack value"

-- | Select a stack element at a (possibly symbolic) index via the carrier,
-- bounds-checked. D4: an out-of-bounds @hs[i]@ read yields an undefined value
-- and a warning, and execution continues (spec §sec-expr-hs).
stackSelect :: forall mode. EvalCStep mode
            => String -> Maybe CA.Location -> Integer -> Carrier -> StatefulObject mode -> U.GetInteger mode
            -> EvalI mode (Value mode)
stackSelect name loc cap carrier obj i = do
  let inB = statefulIndexInBounds @mode cap i
  U.mrgIf @mode inB
    (readStatefulObject @mode carrier obj i)
    (do emitHeaderStackOOB @mode @(EvalContext mode) @(RuntimeState mode)
          name loc (symNot inB)
        case cElemType carrier of
          Just et -> undefinedRead @mode OOBStackRead "header stack" et Nothing
          Nothing -> interpError "Eval: header stack carrier has no element type")

-- | @hs.next@/@hs.last@ read: bounds-checked via the carrier's @[0, cap)@
-- predicate; OOB rejects with StackOutOfBounds (parser frontier rule).
stackSelectChecked :: forall mode. EvalCStep mode
                   => Integer -> Carrier -> StatefulObject mode -> U.GetInteger mode
                   -> EvalI mode (Value mode)
stackSelectChecked cap carrier obj idx =
  U.mrgIf @mode (statefulIndexInBounds @mode cap idx)
    (readStatefulObject @mode carrier obj idx)
    (throwControl (AbortReject StackOutOfBounds))

-- | Store a stack element at a (possibly symbolic) index via the carrier,
-- bounds-checked. D4: an out-of-bounds write is a no-op + warning, continue.
stackStore :: forall mode. EvalCStep mode
           => String -> Maybe CA.Location -> Integer -> Carrier -> StatefulObject mode -> U.GetInteger mode -> Value mode
           -> EvalI mode (StatefulObject mode)
stackStore name loc cap carrier obj i val = do
  let inB = statefulIndexInBounds @mode cap i
  U.mrgIf @mode inB
    (appendStatefulWrite @mode carrier obj i val)
    (do emitHeaderStackOOB @mode @(EvalContext mode) @(RuntimeState mode)
          name loc (symNot inB)
        mrgReturn obj)
