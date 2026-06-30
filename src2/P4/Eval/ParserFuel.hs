{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Static parser-bound analysis (driver P2; see @.plans/p4c/driver-plan.md@
-- §7.7). A pure abstract interpreter over a parser's control-flow graph that,
-- for one parser, computes a state-visit fuel that bounds the symbolic state
-- machine, and rejects parsers whose loops can run forever.
--
-- It is pure — no Grisette, no @EvalI@ — so it can run before (and to bound) the
-- symbolic state machine. Control flow is taken nondeterministically: @select@
-- arms and @value_set@ are all possible successors, and @verify@ only prunes a
-- path (never extends one), so neither is value-reasoned.
--
-- == Termination resource
--
-- Two finite resources force a parser loop to terminate, per the P4-16 spec
-- (intro: /"provided some header is extracted on each cycle, the packet itself
-- provides a bound on the total execution of the parser"/):
--
-- (1) Header-stack capacity: @extract(stk.next)@ / @extract(stk[i])@ each consume
--     one slot of a fixed-size stack; overflow rejects.
-- (2) Input length: every fixed-width @extract@ / compile-time-positive @advance@
--     consumes packet bits; past the end is @PacketTooShort@ (the runtime
--     @canRead@/@wireLen@ gate). The packet is bounded by @maxPacketBits@ (the MTU
--     modelling parameter), so such a cycle runs at most
--     @maxPacketBits / min-bits-per-iteration@ times.
--
-- A loop is therefore rejected — invalid P4, surfaced as 'Left' (the caller
-- raises @interpError@) — only when a cycle can recur making NO progress of either
-- kind: it neither pushes a header stack nor is guaranteed to consume input (the
-- subgraph of such no-progress states in a strongly-connected component is itself
-- cyclic). This is exactly the spec's /"a compiler may reject a cycle that does
-- not advance the cursor"/ (P4 parsers are Turing-complete, so general
-- termination is undecidable; #46). A runtime-amount @advance@ may be zero, so it
-- is not guaranteed progress.
module Eval.ParserFuel
  ( ParserBound(..)
  , parserBound
  , deparserEmitBound
  , typeWidthBits
  ) where

import Control.Monad (foldM)
import Data.Graph (SCC(..), stronglyConnComp)

import Surface.Ast (Name)
import Foundation.Type (VType(..), ValType)
import qualified Core as C
import qualified Core as S
import qualified Core as D

-- | The static bound for one parser: the symbolic-unroll fuel.
newtype ParserBound = ParserBound
  { pbFuel :: Int          -- ^ state-visit budget for @runParserStateMachine@
  } deriving (Eq, Show)

-- | A statically-derived upper bound that may be unbounded.
data Bound = Fin !Int | Unbounded
  deriving (Eq, Show)

-- | Compute one parser's fuel bound. @maxPacketBits@ is the packet-size
-- modelling parameter (MTU, in bits): the spec's /"the packet itself provides a
-- bound"/ instantiated at its maximum, so a cursor-advancing loop unrolls at most
-- @maxPacketBits / min-bits-per-iteration@ times. @resolveSub@ maps a
-- parser-instance name (as it appears in a sub-parser @apply@, i.e.
-- 'S.SControlApply') to its definition; P4 parsers are non-recursive, so a
-- back-reference is reported as 'Left'.
parserBound
  :: forall x. Int
  -> (Name -> Maybe (D.ParserDef x))
  -> D.ParserDef x
  -> Either String ParserBound
parserBound maxPacketBits _resolveSub = go []
  where
    -- One parser, with the in-progress instantiation stack for recursion detection.
    go :: [Name] -> D.ParserDef x -> Either String ParserBound
    go visited p
      | D.prsName p `elem` visited =
          Left ("recursive parser instantiation: " ++ D.prsName p)
      | "start" `notElem` map D.psName states =
          Left ("parser " ++ D.prsName p ++ " has no 'start' state")
      | otherwise = do
          infos <- traverse summarise reachStates
          let guaranteedOf n = maybe 0  (\(_,g,_) -> g)  (find1 n infos)
              pushesOf n     = maybe [] (\(_,_,ps) -> ps) (find1 n infos)
              nodes          = [ (n, n, filter (`elem` reach) (succsAt n)) | (n,_,_) <- infos ]
          fuel <- foldM (accSCC guaranteedOf pushesOf) 0 (stronglyConnComp nodes)
          pure (ParserBound fuel)
      where
        visited'   = D.prsName p : visited
        states     = D.prsStates p
        succsMap   = [ (D.psName s, transSuccs (D.psTrans s)) | s <- states ]
        succsAt n  = maybe [] id (lookup n succsMap)
        reach      = reachable "start" succsAt
        reachStates = [ s | s <- states, D.psName s `elem` reach ]

        -- Per-state guaranteed bit consumption (bits the state eats on every
        -- execution) + header-stack pushes.
        summarise :: D.PState x -> Either String (Name, Int, [(String, Int)])
        summarise s = do
          (g, ps) <- blockDelta visited' (D.psStmts s)
          pure (D.psName s, g, ps)

        -- Fold one SCC into the running fuel. An acyclic state runs once; a cyclic
        -- SCC must first pass 'checkProgress', then iterates at most the sum of the
        -- two sound resource bounds (a resource that does not apply contributes 0,
        -- and 'checkProgress' guarantees at least one applies on every cycle).
        accSCC guaranteedOf pushesOf fuel = \case
          AcyclicSCC _ -> Right (fuel + 1)
          CyclicSCC ns -> do
            checkProgress ns guaranteedOf pushesOf
            let stackIters  = sum (map snd (nubFst (concatMap pushesOf ns)))
                bitsPerIter = [ g | n <- ns, let g = guaranteedOf n, g > 0 ]
                packetIters = case bitsPerIter of
                                [] -> 0
                                _  -> ceilDiv maxPacketBits (minimum bitsPerIter)
                iters = stackIters + packetIters
            Right (fuel + iters * length ns)
          where ceilDiv a b = (a + b - 1) `div` b

        -- Reject a cycle that can recur making no progress: the subgraph induced
        -- by the SCC's no-progress states (consume no guaranteed bits AND push no
        -- stack) must be acyclic.
        checkProgress ns guaranteedOf pushesOf =
          let noProgress = [ n | n <- ns, guaranteedOf n == 0, null (pushesOf n) ]
              sub = [ (n, n, [ m | m <- succsAt n, m `elem` noProgress ]) | n <- noProgress ]
          in if any isCyclic (stronglyConnComp sub)
               then Left ("unbounded parser loop in " ++ D.prsName p
                          ++ ": a cycle through " ++ show noProgress
                          ++ " neither extracts/advances nor pushes a header stack")
               else Right ()

        isCyclic = \case CyclicSCC _ -> True; _ -> False

    -- A straight-line (or, defensively, nested) block's guaranteed bit
    -- consumption + header-stack pushes.
    blockDelta :: [Name] -> S.Block x -> Either String (Int, [(String, Int)])
    blockDelta visited = foldM step (0, [])
      where
        step (g, ps) s = do (g', ps') <- stmtDelta visited s
                            pure (g + g', ps ++ ps')

    stmtDelta :: [Name] -> S.Stmt x -> Either String (Int, [(String, Int)])
    stmtDelta visited (S.Stmt _ node) = case node of
      S.SExpr e            -> pure (exprDelta e)
      S.SBlock blk         -> blockDelta visited blk
      S.SIf _ t me         -> do (gt, pt) <- stmtDelta visited t
                                 (ge, pe) <- maybe (pure (0, [])) (stmtDelta visited) me
                                 pure (min gt ge, pt ++ pe)   -- only one arm runs ⇒ guaranteed = min
      -- A sub-parser apply conservatively contributes NO guaranteed progress to
      -- THIS parser's cycles (== prior behaviour: it pushes none of this parser's
      -- stacks, so a sub-apply-only cycle was, and stays, rejected). Proving a
      -- sub-parser always consumes >=1 bit is a future tightening.
      _                    -> pure (0, [])

    -- Guaranteed bit consumption of a statement-level expression. Only
    -- extract/advance consume the cursor; they return void, so they never nest.
    exprDelta :: C.Expr x -> (Int, [(String, Int)])
    exprDelta (C.Expr _ node) = case node of
      C.EExtract dst _      -> extractDelta dst
      C.EExtractDiscard t _ -> (maybe 0 id (typeWidthBits t), [])
      C.EAdvance amt        -> (advanceGuaranteed amt, [])
      _                     -> (0, [])

    -- A header-stack push is progress-by-push (counted in @stackIters@), so it
    -- contributes 0 guaranteed bits here to avoid double-counting; a plain-header
    -- extract guarantees the header's (statically positive) width.
    extractDelta :: C.Expr x -> (Int, [(String, Int)])
    extractDelta dst = case stackOf dst of
      Just (path, size, _) -> (0, [(path, size)])
      Nothing              -> (maybe 0 id (typeWidthBits =<< C.exprValType dst), [])

    -- If @dst@ is a header-stack push, its (path, declared size, element type).
    stackOf :: C.Expr x -> Maybe (String, Int, ValType)
    stackOf = \case
      C.Expr _ (C.EStackField C.SFNext base) -> stk base
      C.Expr _ (C.EIndex base _)             -> stk base
      _                                      -> Nothing
      where
        stk base = case C.exprValType base of
          Just (THeaderStack elemT n) -> Just (pathOf base, fromInteger n, elemT)
          _                           -> Nothing

    -- A structural l-value key for stack identity.
    pathOf :: C.Expr x -> String
    pathOf (C.Expr _ node) = case node of
      C.EName (C.BVar n)    -> n
      C.EName (C.BConst n)  -> n
      C.EField b f          -> pathOf b ++ "." ++ f
      C.EStackField sf b    -> pathOf b ++ "." ++ show sf
      C.EIndex b _          -> pathOf b ++ "[]"
      C.ECoerce e           -> pathOf e
      C.ECast e             -> pathOf e
      _                     -> "?"

    -- advance(n): a compile-time positive amount is guaranteed progress; a runtime
    -- amount may be 0 ⇒ no guarantee (a cycle bounded only by it is rejected).
    advanceGuaranteed :: C.Expr x -> Int
    advanceGuaranteed e = case constInt e of Just v | v > 0 -> fromInteger v; _ -> 0

    constInt :: C.Expr x -> Maybe Integer
    constInt = \case
      C.Expr _ (C.ELit (C.LInt v)) -> Just v
      C.Expr _ (C.ECoerce e)       -> constInt e
      C.Expr _ (C.ECast e)         -> constInt e
      _                            -> Nothing

-- | Static output-packet width (bits) for a deparser, used to size the optional
-- emitted-header packet buffer. This round only
-- | The static upper bound, in bits, on the output a deparser can emit — the
-- fixed width of the deparse output buffer ('Arch.Model.seedDeparseBuffer'). The
-- buffer is capacity only: the live emitted length is tracked by the header
-- packet's 'Runtime.Value.wireLen' (invalid headers and varbit lengths gate it down), so
-- an over-estimate is invisible and only a sound /upper/ bound is required.
--
-- The analysis recurses over the full statement grammar: an @packet.emit(e)@
-- contributes @e@'s serialized width (headers/structs/stacks sum, a varbit its
-- declared maximum, via 'typeWidthBits'); a sequence/block sums; an @if@ or
-- @switch@ takes the max over its mutually-exclusive arms (the tight, sound
-- capacity); every non-emit statement (assignments, var decls, logs, extern
-- calls, …) contributes zero. The only genuinely unboundable shapes — an emit
-- inside a data-dependent loop, an emitted type of non-static width, or a
-- sub-control @.apply()@ whose target cannot be resolved — are rejected with
-- 'Left' rather than guessed. Monomorphized control applications are statically
-- resolved FQNs, so their finite emission bounds are summed transitively.
deparserEmitBound
  :: forall x.
     (Name -> Maybe (D.Control x))
  -> D.Control x
  -> Either String Int
deparserEmitBound resolveControl = go []
  where
    go :: [Name] -> D.Control x -> Either String Int
    go active dp
      | D.ctrlName dp `elem` active =
          Left ("deparserEmitBound: recursive control apply: "
                ++ show (reverse (D.ctrlName dp : active)))
      | otherwise = do
          bound <- stmtsBound (D.ctrlName dp) (D.ctrlName dp : active) (D.ctrlApply dp)
          case bound of
            Fin n -> Right n
            Unbounded ->
              Left ("deparserEmitBound: deparser '" ++ D.ctrlName dp
                    ++ "' emits an unbounded amount (an emit inside a "
                    ++ "data-dependent loop or an emitted value of "
                    ++ "non-static width)")

    stmtsBound :: Name -> [Name] -> D.Block x -> Either String Bound
    stmtsBound owner active =
      foldM (\total stmt -> addB total <$> stmtBound owner active stmt) (Fin 0)

    stmtBound :: Name -> [Name] -> S.Stmt x -> Either String Bound
    stmtBound owner active (S.Stmt _ node) = case node of
      S.SExpr (C.Expr _ (C.EEmit e)) ->
        pure (maybe Unbounded widthB (C.exprValType e))
      S.SBlock ss ->
        stmtsBound owner active ss
      S.SIf _ t me ->
        maxB <$> stmtBound owner active t
             <*> maybe (pure (Fin 0)) (stmtBound owner active) me
      S.SSwitch _ cs ->
        foldM (\total c -> maxB total <$> caseBound owner active c) (Fin 0) cs
      S.SFor _ _ _ body ->
        loopBound owner active body
      S.SForIn _ _ _ body ->
        loopBound owner active body
      S.SControlApply calleeRef _ ->
        let callee = S.refName calleeRef in
        case resolveControl callee of
          Nothing ->
            Left ("deparserEmitBound: control '" ++ owner
                  ++ "' applies unknown control '" ++ callee ++ "'")
          Just sub ->
            Fin <$> go active sub
      _ ->
        pure (Fin 0)

    caseBound :: Name -> [Name] -> S.SwitchCase x -> Either String Bound
    caseBound owner active (S.SwitchCase _ mb) =
      maybe (pure (Fin 0)) (stmtsBound owner active) mb

    -- A loop whose body emits nothing contributes nothing; any emit inside a
    -- loop with a non-static trip count is unboundable.
    loopBound :: Name -> [Name] -> S.Stmt x -> Either String Bound
    loopBound owner active body = do
      bodyBound <- stmtBound owner active body
      pure $ case bodyBound of
        Fin 0 -> Fin 0
        _     -> Unbounded

--------------------------------------------------------------------------------
-- Pure helpers (no @x@; module-local).
--------------------------------------------------------------------------------

-- | Static serialized width of a type in bits, as a 'Bound' (varbit counts its
-- declared maximum; an undeterminable width is 'Unbounded').
widthB :: ValType -> Bound
widthB = maybe Unbounded Fin . typeWidthBits

typeWidthBits :: ValType -> Maybe Int
typeWidthBits = \case
  TBool               -> Just 1
  TBits w             -> Just (fromInteger w)
  TInt w              -> Just (fromInteger w)
  TVarbit w           -> Just (fromInteger w)
  TStruct _ fs        -> sumW fs
  THeader _ fs        -> sumW fs
  THeaderUnion _ fs   -> maxW fs
  THeaderStack e n    -> (fromInteger n *) <$> typeWidthBits e
  TEnum _ _ (Just u)  -> typeWidthBits u
  _                   -> Nothing
  where
    sumW fs = sum <$> traverse (typeWidthBits . snd) fs
    maxW fs = foldr max 0 <$> traverse (typeWidthBits . snd) fs

addB :: Bound -> Bound -> Bound
addB (Fin a) (Fin b) = Fin (a + b)
addB _ _             = Unbounded

maxB :: Bound -> Bound -> Bound
maxB (Fin a) (Fin b) = Fin (max a b)
maxB _ _             = Unbounded

-- | Successor states of a transition (accept/reject are sinks).
transSuccs :: D.Transition x -> [Name]
transSuccs = \case
  D.TDirect n    -> term n
  D.TSelect _ cs -> concatMap (term . D.scNext) cs
  D.TNone        -> []
  where term n | n == "accept" || n == "reject" = []
               | otherwise                      = [n]

-- | States reachable from a root via the successor function.
reachable :: Name -> (Name -> [Name]) -> [Name]
reachable root succs = bfs [root] []
  where
    bfs []       seen = seen
    bfs (x : xs) seen
      | x `elem` seen = bfs xs seen
      | otherwise     = bfs (succs x ++ xs) (x : seen)

find1 :: Eq k => k -> [(k, a, b)] -> Maybe (k, a, b)
find1 k = foldr (\t acc -> let (k', _, _) = t in if k' == k then Just t else acc) Nothing

-- | Keep the first occurrence of each key.
nubFst :: Eq k => [(k, a)] -> [(k, a)]
nubFst = go []
  where
    go _ [] = []
    go seen ((k, v) : r)
      | k `elem` seen = go seen r
      | otherwise     = (k, v) : go (k : seen) r
