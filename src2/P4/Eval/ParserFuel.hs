{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Static parser-bound analysis (driver P2; see @.plans/p4c/driver-plan.md@
-- §7.7). A pure abstract interpreter over a parser's control-flow graph that
-- over-approximates, for one parser, both the maximum parse depth (bits) and the
-- maximum state-visit fuel, and rejects parsers whose loops are not bounded by
-- finite header-stack capacity.
--
-- It is pure — no Grisette, no @EvalI@ — so it can run before (and to bound) the
-- symbolic state machine. Control flow is taken nondeterministically: @select@
-- arms and @value_set@ are all possible successors, and @verify@ only prunes a
-- path (never extends one), so neither is value-reasoned.
--
-- == Termination resource
--
-- The only finite static resource that forces a parser loop to terminate is
-- header-stack capacity: @extract(stk.next)@ / @extract(stk[i])@ each consume one
-- slot of a fixed-size stack, and an out-of-bounds access rejects. So the fuel is
-- unbounded — invalid P4, surfaced as 'Left' (the caller raises @interpError@) —
-- exactly when some cycle makes no header-stack progress (the subgraph of
-- no-push states in a strongly-connected component is itself cyclic). A non-stack
-- @extract@ or an @advance@ inside an otherwise stack-bounded loop runs a bounded
-- number of times, so it affects parse /depth/, never fuel.
--
-- A non-compile-time @advance@ (or a width that is not statically determinable)
-- makes the parse /depth/ unbounded ('pbDepthBits' = 'Nothing', the MTU-fallback
-- case) without making the /fuel/ unbounded — it adds no state visits.
module Eval.ParserFuel
  ( ParserBound(..)
  , parserBound
  , deparserEmitBound
  , typeWidthBits
  ) where

import Control.Monad (foldM)
import Data.Graph (SCC(..), stronglyConnComp)

import Surface.Ast (Name)
import Runtime.Type (VType(..), ValType)
import qualified Core as C
import qualified Core as S
import qualified Core as D

-- | The static bound for one parser.
data ParserBound = ParserBound
  { pbFuel      :: !Int          -- ^ state-visit budget for @runParserStateMachine@
  , pbDepthBits :: !(Maybe Int)  -- ^ max parse depth in bits; 'Nothing' if not statically bounded
  } deriving (Eq, Show)

-- | A statically-derived upper bound that may be unbounded.
data Bound = Fin !Int | Unbounded
  deriving (Eq, Show)

-- | Compute one parser's bound. @resolveSub@ maps a parser-instance name (as it
-- appears in a sub-parser @apply@, i.e. 'S.SControlApply') to its definition, so
-- inter-procedural sub-parser depth can be inlined; P4 parsers are non-recursive,
-- so a back-reference is reported as 'Left'.
parserBound
  :: forall x. (Name -> Maybe (D.ParserDef x))
  -> D.ParserDef x
  -> Either String ParserBound
parserBound resolveSub = go []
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
          let cursorOf n = maybe (Fin 0) (\(_,c,_) -> c) (find1 n infos)
              pushesOf n  = maybe []      (\(_,_,ps) -> ps) (find1 n infos)
              nodes       = [ (n, n, filter (`elem` reach) (succsAt n)) | (n,_,_) <- infos ]
          (fuel, depth) <- foldM (accSCC cursorOf pushesOf) (0, Fin 0) (stronglyConnComp nodes)
          pure (ParserBound fuel (toMaybe depth))
      where
        visited'   = D.prsName p : visited
        states     = D.prsStates p
        succsMap   = [ (D.psName s, transSuccs (D.psTrans s)) | s <- states ]
        succsAt n  = maybe [] id (lookup n succsMap)
        reach      = reachable "start" succsAt
        reachStates = [ s | s <- states, D.psName s `elem` reach ]

        -- Per-state cursor advance + header-stack pushes (recurses into
        -- sub-parser applies for their depth).
        summarise :: D.PState x -> Either String (Name, Bound, [(String, Int)])
        summarise s = do
          (c, ps) <- blockDelta visited' (D.psStmts s)
          pure (D.psName s, c, ps)

        -- Fold one SCC into the running (fuel, depth). An acyclic state runs once;
        -- a cyclic SCC must make header-stack progress on every cycle, and then
        -- iterates at most the total slots available to it.
        accSCC cursorOf pushesOf (fuel, depth) = \case
          AcyclicSCC n -> Right (fuel + 1, depth `addB` cursorOf n)
          CyclicSCC ns -> do
            checkProgress ns pushesOf
            let iters      = sum (map snd (nubFst (concatMap pushesOf ns)))
                loopCursor = foldr (addB . cursorOf) (Fin 0) ns
            Right ( fuel + iters * length ns
                  , depth `addB` mulI iters loopCursor )

        -- Reject a cycle that makes no header-stack progress: the subgraph
        -- induced by the SCC's no-push states must be acyclic.
        checkProgress ns pushesOf =
          let zeroPush = [ n | n <- ns, null (pushesOf n) ]
              sub      = [ (n, n, [ m | m <- succsAt n, m `elem` zeroPush ]) | n <- zeroPush ]
          in if any isCyclic (stronglyConnComp sub)
               then Left ("unbounded parser loop in " ++ D.prsName p
                          ++ ": a cycle through " ++ show zeroPush
                          ++ " makes no header-stack progress")
               else Right ()

        isCyclic = \case CyclicSCC _ -> True; _ -> False

    -- A straight-line (or, defensively, nested) block's cursor advance + pushes.
    blockDelta :: [Name] -> S.Block x -> Either String (Bound, [(String, Int)])
    blockDelta visited = foldM step (Fin 0, [])
      where
        step (c, ps) s = do (c', ps') <- stmtDelta visited s
                            pure (addB c c', ps ++ ps')

    stmtDelta :: [Name] -> S.Stmt x -> Either String (Bound, [(String, Int)])
    stmtDelta visited (S.Stmt _ node) = case node of
      S.SExpr e            -> pure (exprDelta e)
      S.SAssign _ rhs      -> pure (exprDelta rhs)
      S.SAssignOp _ lhs rhs -> do
        let (cl, pl) = exprDelta lhs
            (cr, pr) = exprDelta rhs
        pure (addB cl cr, pl ++ pr)
      S.SVarDecl _ _ me    -> pure (maybe (Fin 0, []) exprDelta me)
      S.SStore _ e         -> pure (exprDelta e)
      S.SLog _ me          -> pure (maybe (Fin 0, []) exprDelta me)
      S.SBlock blk         -> blockDelta visited blk
      S.SIf _ t me         -> do (ct, pt) <- stmtDelta visited t
                                 (ce, pe) <- maybe (pure (Fin 0, [])) (stmtDelta visited) me
                                 pure (maxB ct ce, pt ++ pe)
      -- A sub-parser apply advances the shared cursor by the callee's parse depth
      -- and consumes none of *this* parser's stacks (so a caller loop whose only
      -- progress is a sub-apply is correctly unbounded).
      S.SControlApply nm _ -> case resolveSub (S.refName nm) of
        Just sub -> do r <- go visited sub
                       pure (maybe Unbounded Fin (pbDepthBits r), [])
        Nothing  -> pure (Fin 0, [])
      _                    -> pure (Fin 0, [])

    -- Cursor effect of a statement-level expression. Packet methods that advance
    -- the cursor (extract/advance) are the only contributors; extract/advance
    -- return void, so they never nest inside other expressions.
    exprDelta :: C.Expr x -> (Bound, [(String, Int)])
    exprDelta (C.Expr _ node) = case node of
      C.EExtract dst _      -> extractDelta dst
      C.EExtractDiscard t _ -> (widthB t, [])
      C.EAdvance amt        -> (advanceB amt, [])
      _                     -> (Fin 0, [])

    -- An extract into a header-stack slot is a bounded push; an extract into a
    -- plain header advances the cursor by the header width (and, being non-stack,
    -- cannot bound a loop — but is fine off any cycle).
    extractDelta :: C.Expr x -> (Bound, [(String, Int)])
    extractDelta dst = case stackOf dst of
      Just (path, size, elemT) -> (widthB elemT, [(path, size)])
      Nothing                  -> (maybe Unbounded widthB (C.exprValType dst), [])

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

    -- advance(n): a compile-time constant amount is bounded; a runtime amount
    -- makes the depth unbounded (not the fuel — advance pushes no stack).
    advanceB :: C.Expr x -> Bound
    advanceB e = case constInt e of Just v -> Fin (fromInteger v); Nothing -> Unbounded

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

mulI :: Int -> Bound -> Bound
mulI k (Fin a) = Fin (k * a)
mulI _ Unbounded = Unbounded

toMaybe :: Bound -> Maybe Int
toMaybe = \case Fin n -> Just n; Unbounded -> Nothing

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
