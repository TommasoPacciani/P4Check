{-# LANGUAGE GHC2024 #-}

-- | Decode an nuXmv counterexample trace into one Grisette 'Model' per state,
-- using the bidirectional symbol table. Each trace assignment name is already
-- decoded to its raw symbol name (with an optional @[idx]@ array-cell suffix),
-- so we group assignments by base name and apply the matching binding's
-- 'sbBind', which binds the decoded value(s) to the original Grisette symbol.
--
-- Assignment names not in the table (latched labels, nuXmv internals) are not
-- Grisette symbols and are skipped.
module Verify.NuXmv.Decode
  ( decodeTrace
  , decodeTraceState
  ) where

import Control.Monad (foldM)
import Data.List (intercalate, nub)
import qualified Data.Map.Strict as Map

import Grisette (Model, emptyModel)

import Verify.NuXmv.Model (SymBinding(..), SymbolTable)
import Verify.NuXmv.Runner (NuXmvTrace(..), NuXmvTraceState(..))

-- | One Grisette model per trace state.
decodeTrace :: SymbolTable -> NuXmvTrace -> Either String [Model]
decodeTrace table trace = do
  models <- traverse (decodeTraceState bindings) (ntStates trace)
  -- Completeness: every declared symbol must be bound somewhere in the trace
  -- (state vars per state, FROZENVARs once, IVARs per transition). A required
  -- symbol that never appears was omitted/renamed by nuXmv, so replay would be
  -- silently partial — fail loud instead.
  let decodedBases =
        nub (concatMap (map fst . groupByBase . ntsAssignments) (ntStates trace))
      missing = [ sbName binding | binding <- table, sbName binding `notElem` decodedBases ]
  if null missing
    then Right models
    else Left ("decodeTrace: nuXmv trace omitted required symbol bindings: "
               ++ intercalate ", " missing)
  where
    bindings = Map.fromList [(sbName binding, binding) | binding <- table]

decodeTraceState :: Map.Map String SymBinding -> NuXmvTraceState -> Either String Model
decodeTraceState bindings state =
  foldM bindGroup emptyModel (groupByBase (ntsAssignments state))
  where
    bindGroup model (base, cells) =
      case Map.lookup base bindings of
        Just binding -> sbBind binding cells model
        Nothing -> Right model  -- label / internal variable: not a Grisette symbol

-- | Group @(name, value)@ assignments by base name, splitting an array-cell
-- name @base[idx]@ into @(base, Just idx)@ and a scalar @name@ into
-- @(name, Nothing)@.
groupByBase :: [(String, String)] -> [(String, [(Maybe Integer, String)])]
groupByBase assignments =
  Map.toList (Map.fromListWith (flip (++)) [(base, [(idx, value)]) | (name, value) <- assignments, let (base, idx) = splitIndex name])

splitIndex :: String -> (String, Maybe Integer)
splitIndex name =
  -- Only a TRAILING @[idx]@ whose contents parse as an array index is an
  -- array-cell suffix. A symbol name may itself contain brackets (e.g.
  -- @register:MyIngress.alarm:[lane value]@, @verify.step:[step 1]@1[..]_hit@),
  -- so splitting on an interior '[' would truncate the base name and make
  -- whole-array (CONSTARRAY) and witness symbols look unbound.
  case reverse name of
    ']' : revRest ->
      let (revIdx, revAfter) = break (== '[') revRest
      in case revAfter of
           '[' : revPrefix
             | Just idx <- parseIndex (reverse revIdx) -> (reverse revPrefix, Just idx)
           _ -> (name, Nothing)
    _ -> (name, Nothing)
  where
    parseIndex text =
      case reads text of
        [(value, "")] -> Just value
        _ -> parseWordIndex text

    parseWordIndex text =
      case break (== '_') text of
        (prefix, '_' : valueText)
          | take 3 prefix == "0ud" ->
              case reads valueText of
                [(value, "")] -> Just value
                _ -> Nothing
        _ -> Nothing
