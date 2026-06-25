{-# LANGUAGE GHC2024 #-}

module Eval.TableShape
  ( RankSource(..)
  , tableRegime
  , resolveEntryPriorities
  ) where

import Data.Maybe (fromMaybe, isNothing)

import qualified Core as C
import qualified Core as D
import Runtime.Env (TableShape(..))

-- | A table's ranking regime — how the winner among several matching entries is
-- determined (PSA "Match kinds"; P4-16 §14.2.1.4.1). A @range@/@ternary@/
-- @optional@ field ⇒ 'NumericPriority' (the control plane assigns a numeric
-- priority; any @lpm@ field is match-only). Otherwise an @lpm@ field ⇒
-- 'PrefixLength' (longest prefix wins). Otherwise (all @exact@, or no key) ⇒
-- 'NoRank' (uniqueness gives ≤1 match, so no tiebreaker is needed).
data RankSource = NoRank | PrefixLength | NumericPriority
  deriving (Eq, Show)

-- | The control-plane ranking regime derived from a table's shape — the single
-- source of truth shared by the data-plane apply and the control-plane mint.
tableRegime :: TableShape -> RankSource
tableRegime ts =
  let mks = [ mk | (D.ValueMatch mk, _) <- tsKeys ts ]
  in if any (`elem` [D.MKRange, D.MKTernary, D.MKOptional]) mks
       then NumericPriority
       else if D.MKLpm `elem` mks
              then PrefixLength
              else NoRank

-- | §14.2.1.4.1 initial-entry priority assignment, returned as a "winner rank"
-- (larger always wins, so the largest-wins arbiter is correct under either
-- 'largest_priority_wins' convention). With no explicit priorities, earlier
-- entries win (program order). Otherwise the first entry's priority is explicit
-- (compiler-enforced) and each later unspecified entry sits one step below the
-- previous. priority_delta is not modelled: it changes only the gaps, never the
-- relative order, and a between-neighbours gap never changes which entry wins (a
-- higher immutable entry, if any, always wins). @lpw@ is the table's
-- 'largest_priority_wins' property; it is shared by the data-plane apply (const
-- and concrete rows) and the control-plane seeding of program @entries@.
resolveEntryPriorities :: forall x. Bool -> [D.Entry x] -> [Integer]
resolveEntryPriorities lpw entries =
  let n = length entries
      specified = [ D.enPriority e >>= constIntOf | e <- entries ]
      constIntOf e = case C.eNode e of
        C.ELit (C.LInt v) -> Just v
        C.ECoerce inner   -> constIntOf inner
        _                 -> Nothing
      fillRest _ [] = []
      fillRest p (s : ss) =
        let p' = case s of
              Just v  -> v
              Nothing -> p + (if lpw then -1 else 1)
        in p' : fillRest p' ss
      prio
        | all isNothing specified =
            if lpw then map fromIntegral [n, n - 1 .. 1]
                   else map fromIntegral [1 .. n]
        | otherwise = case specified of
            []        -> []
            (s0 : ss) -> let p0 = fromMaybe 1 s0 in p0 : fillRest p0 ss
  in if lpw then prio else map negate prio
