{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TupleSections #-}

-- | The P3 location-model seam: the (pure) conversion between a 'Value' and a
-- store 'Cell', and direct lane-addressed field read/write into an 'Object'
-- cell. Layering: above 'Runtime.Stateful' (carrier primitives) and
-- 'Runtime.Env' (the 'Cell' type), below 'Eval' (the place layer). Pure
-- ('Either' 'String'); @EvalI@ call sites lift with @either interpError mrgReturn@.
--
-- An 'Object' cell is a 0-dimensional shredded aggregate (header/struct/union),
-- addressed by its dotted field path at cell index 0; a field write touches
-- only the lanes under that path (no spine rebuild). A 'Stack' cell is a
-- depth-indexed element object plus a 'nextIndex' scalar; symbolic @stk[i]@
-- access (with bounds) is done in 'Eval' via the carrier's
-- @readStatefulObject@/@appendStatefulWrite@, so it is not duplicated here.
-- 'VHeaderStack' remains the unshredded /Value view/ of a 'Stack' cell.
module Runtime.Cell
  ( valueToCell
  , cellToValue
  , readObjectPath
  , writeObjectPath
  , readElemAt
  , writeElemAt
  ) where

import Control.Monad (foldM)
import Data.List (isPrefixOf)

import Grisette (con)
import qualified Grisette.Unified as U

import Runtime.Env (Cell(..))
import Runtime.Monad (EvalModeStateful)
import Runtime.Type (VType(..), ValType)
import Runtime.Value (Value(..))
import Runtime.Value.Conversion (valueToType)
import Runtime.Stateful
  ( constantStatefulObject
  , reconstructValue
  , valueAtPath
  , encodeLaneValue
  , selectLaneValue
  , storeLaneValue
  , laneIdOf
  , statefulLaneId
  , laneFieldPath
  , LaneValue
  )
import Runtime.Stateful.Lane (StatefulLane, StatefulObject(..))
import Runtime.Stateful.Types

-- | A concrete cell index as a 'GetInteger'.
cellIndex :: forall mode. EvalModeStateful mode => Integer -> U.GetInteger mode
cellIndex i = U.withMode @mode i (con i)

-- | Build the carrier for an aggregate of the given element type and depth.
elemSchema :: ValType -> Integer -> Either String Carrier
elemSchema ty size = do
  lanes <- lanesOfType ty
  Right Carrier
    { cId       = StatefulSchemaId "$cell"
    , cKeyWidth = keyWidthForSize size
    , cElemType = Just ty
    , cLanes    = lanes
    }

-- | Shred a 'Value' into a store 'Cell'.
-- | Build a store 'Cell' from a 'Value'. Shredding into the lane carrier
-- ('Object'/'Stack') happens ONLY where a genuine symbolic ARRAY dimension
-- exists — i.e. a header stack (and a struct that contains one) — because a
-- symbolic index demands scalar-typed lane arrays. Every non-indexed aggregate
-- (scalars, headers, header-unions, stack-free structs) is stored verbatim as a
-- whole 'Scalar' value: there is nothing to index, so there is nothing to shred.
-- Registers/counters/meters are NOT built here — they are constructed directly
-- on the stateful path ('constantStatefulObject') from their element type, and a
-- value written into one is shredded at THAT boundary, against the register's
-- own carrier.
valueToCell
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Value mode -> Either String (Cell mode)
valueToCell val = case val of
  VHeader{}      -> Right (Scalar val)
  VHeaderUnion{} -> Right (Scalar val)
  VStruct fields -> case lanesOfType (valueToType val) of
    Right _ -> Right (Scalar val)                       -- stack-free struct: a whole Scalar value
    Left _  -> Record <$> mapM (\(n, v) -> (n,) <$> valueToCell v) fields  -- contains a stack
  VHeaderStack cap nextIdx elemType elems -> do
    carrier <- elemSchema elemType cap
    seed    <- case elems of
                 (e0 : _) -> Right e0
                 []       -> Left "valueToCell: empty header stack"
    base    <- constantStatefulObject carrier seed
    obj     <- foldM (\o (i, e) -> writeElemAt carrier o (cellIndex @mode i) e)
                     base (zip [0 ..] elems)
    Right (Stack cap nextIdx carrier obj)
  _ -> Right (Scalar val)

-- | Reassemble the whole 'Value' held by a cell.
cellToValue
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Cell mode -> Either String (Value mode)
cellToValue (Scalar v)           = Right v
cellToValue (Record fs)          = VStruct <$> mapM (\(n, c) -> (n,) <$> cellToValue c) fs
cellToValue (Object carrier obj) = readElemAt carrier obj (cellIndex @mode 0)
cellToValue (Stack cap nextIdx carrier obj) = do
  elems <- mapM (\i -> readElemAt carrier obj (cellIndex @mode i)) [0 .. cap - 1]
  et    <- maybe (Left "cellToValue: header-stack carrier has no element type") Right (cElemType carrier)
  Right (VHeaderStack cap nextIdx et elems)

-- | Read the whole element at a cell index (the inverse of 'writeElemAt').
readElemAt
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> U.GetInteger mode -> Either String (Value mode)
readElemAt carrier obj idx = do
  laneVals <- mapM (\ls -> (ls,) <$> selectLane obj ls idx) (cLanes carrier)
  et       <- maybe (Left "readElemAt: carrier has no element type") Right (cElemType carrier)
  reconstructValue carrier et [] laneVals

-- | Write the whole element at a cell index: encode each lane out of @val@ and
-- store it. Touches every lane of the element (a whole-element write).
writeElemAt
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> U.GetInteger mode -> Value mode
  -> Either String (StatefulObject mode)
writeElemAt carrier obj idx val = writeLanes obj idx [ (ls, fieldPathList ls) | ls <- cLanes carrier ] val

-- | Read the sub-value at a dotted field path within an 'Object' cell (index 0).
readObjectPath
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> [String] -> Either String (Value mode)
readObjectPath carrier obj path =
  readElemAt carrier obj (cellIndex @mode 0) >>= valueAtPath path

-- | Write @newVal@ into the subtree at a dotted field path within an 'Object'
-- cell (index 0), touching only the lanes under that path — the fold-free
-- write. A leaf write is the single-lane special case; a subtree write projects
-- each affected lane out of @newVal@.
writeObjectPath
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => Carrier -> StatefulObject mode -> [String] -> Value mode
  -> Either String (StatefulObject mode)
writeObjectPath carrier obj path newVal =
  writeLanes obj (cellIndex @mode 0)
    [ (ls, drop (length path) (fieldPathList ls))
    | ls <- cLanes carrier, path `isPrefixOf` fieldPathList ls ]
    newVal

-- | Store the given lanes at a cell index, projecting each lane's (relative)
-- field path out of @src@.
writeLanes
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => StatefulObject mode -> U.GetInteger mode -> [(LaneSchema, [String])] -> Value mode
  -> Either String (StatefulObject mode)
writeLanes obj idx lanes src = foldM storeOne obj lanes
  where
    storeOne o (ls, rel) = do
      laneVal <- encodeLaneValue (withFieldPath rel ls) src
      l       <- findLane o (laneIdOf ls)
      l'      <- storeLaneValue idx laneVal l
      Right o { soBase = map (\x -> if statefulLaneId x == laneIdOf ls then l' else x) (soBase o) }

-- | Project one lane's cell value at a cell index.
selectLane
  :: forall mode. (EvalModeStateful mode, U.EvalModeArray mode)
  => StatefulObject mode -> LaneSchema -> U.GetInteger mode -> Either String (LaneValue mode)
selectLane obj ls idx = (\l -> selectLaneValue idx l) <$> findLane obj (laneIdOf ls)

findLane :: StatefulObject mode -> LaneId -> Either String (StatefulLane mode)
findLane obj laneId = case [ l | l <- soBase obj, statefulLaneId l == laneId ] of
  [l] -> Right l
  _   -> Left ("Runtime.Cell: missing lane " ++ show laneId)

fieldPathList :: LaneSchema -> [String]
fieldPathList ls = let FieldPath p = laneFieldPath ls in p

-- | Rebuild a lane schema with a new (relative) field path, same kind/role.
withFieldPath :: [String] -> LaneSchema -> LaneSchema
withFieldPath p = \case
  BoolLaneSchema    laneId _ role   -> BoolLaneSchema    laneId (FieldPath p) role
  IntegerLaneSchema laneId _ role   -> IntegerLaneSchema laneId (FieldPath p) role
  BitsLaneSchema    laneId _ w role -> BitsLaneSchema    laneId (FieldPath p) w role
  IntLaneSchema     laneId _ w role -> IntLaneSchema     laneId (FieldPath p) w role
