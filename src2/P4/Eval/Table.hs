{-# LANGUAGE GHC2024 #-}

module Eval.Table
  ( applyTableWith
  , Row(..)
  ) where

import Control.Monad (forM, zipWithM)
import Data.Bits (popCount)
import Data.List (elemIndex)
import Data.Maybe (fromMaybe, isNothing)

import Grisette
  ( Identifier, Mergeable, SExpr(Atom, List, NumberAtom), freshString, mrgReturn
  , symNot, toSym, withMetadata, (.&&), (.||) )
import qualified Data.Text as T
import qualified Grisette.Unified as U

import qualified Core as C
import qualified Core as D
import qualified Surface.Ast as CA
import Eval.TableShape (RankSource(..), resolveEntryPriorities)
import Eval.Types (EvalOps(..), LRef)
import Runtime.BinOp (evalBinOp)
import Runtime.Env
  ( ActionChoice(..), ApplyWitness(..), WitnessId(..), Callable, ColPattern(..), CPTables(..)
  , ControlPlaneState(..), EntryAction(..), EvalCStep, EvalContext(..), EvalI
  , InstalledEntry(..), TableRules(..), ValueSetEntry(..), ValueSetRules(..)
  , cpsTables, ecDirectCounterSlot, interpError, isNoActionName, rtControlPlane
  , rtStepIndex, scCallables, scTables, scTarget, tdShape, trDefault, trEntries
  , tsActions, tsInstallable, taIdentity, taParamTypes )
import Runtime.Context (currentStaticEnv)
import Runtime.Fresh (freshDefinedValueFromType)
import Runtime.Monad (get, localEvalContext, mrgModify', throwRealError)
import Runtime.Ops (someBVWidth, toIdent)
import Runtime.Target (EntryTieBreak(..), EntryAnnPriority, idEntryAnnPriority, idTieBreak, tmImpl)
import Foundation.Type (InterpError(AssumptionViolated), ValType, VType(..))
import Runtime.Value (Value(..), Bound(..))
import Runtime.Value.Conversion (intToSomeBV)

-- | The control-plane symbol namespace for a named control-plane object (a table
-- or a @value_set@), keyed by the object name with @nm@ carried as a metadata
-- atom (so distinct tags never alias via string concatenation) and stamped with
-- the current step index. Every control-plane mint is therefore unique per step
-- by construction; the 'Fixed' vs 'Fresh' lifetime is realized by the havoc
-- CADENCE (mint-once-and-carry vs re-mint-per-epoch), not by this naming. Used by
-- the havoc mint and by value_set membership.
controlPlaneSymNamespace :: forall mode. EvalCStep mode => String -> String -> EvalI mode Identifier
controlPlaneSymNamespace obj nm = do
  i <- rtStepIndex <$> get
  let stepAtoms = [Atom (T.pack "step"), NumberAtom (toInteger i)]
  pure (withMetadata (T.pack obj) (List (Atom (T.pack "cp") : stepAtoms ++ [Atom (T.pack nm)])))

-- | The @table.apply()@ result struct (§14.2.2): @{ bool hit; bool miss;
-- <action enum> action_run }@. @action_run@ is the executed action's value in
-- the synthesized @"<tbl>.action_list"@ enum (underlying 'Nothing' ⇒ a plain
-- integer enum value, matching 'evalExpr' on 'C.EEnum'), so a
-- @switch (t.apply().action_run)@ compares equal to its 'C.EEnum' labels.
mkTableResult :: forall mode. U.EvalModeBase mode
              => U.GetBool mode -> Value mode -> Value mode
mkTableResult hitB actionRun = VStruct
  [ ("hit",        VBool (toSym True) hitB)
  , ("miss",       VBool (toSym True) (symNot hitB))
  , ("action_run", actionRun)
  ]

-- | Apply a control-local table. Concrete and symbolic apply differ
-- fundamentally, so the two modes split here.
--
-- The concrete path matches the table's (Core) entries and runs the matched (or
-- default) action — fully Core-native. The symbolic path (the abstract
-- 'CPByActions' control-plane model and the bounded 'CPByEntries' model,
-- selected by 'ecTablePolicy') is handled by 'symbolicApply': it builds
-- fresh-defined-symbolic-'Value's from 'Type' for symbolic action data and the
-- 'CPByEntries' row semantics, both feeding the shared 'applyRows'.
--
-- DESIGN NOTE (P3 scope): concrete matching covers the table's Core @entries@
-- (const and non-const) and @default_action@. Control-plane / STF entries
-- (surface-level, supplied by the harness) are not matched here; that wiring
-- lands with the harness (P6), where the control-plane inputs are populated.
applyTableWith :: forall x mode. EvalCStep mode
               => EvalOps x mode -> [(String, D.Decl x)] -> D.Table x -> String
               -> EvalI mode (Value mode)
applyTableWith ops byName tbl siteId = do
  keyVals <- mapM (\k -> evalExpr (D.tkExpr k) >>= demand) keys
  annPol  <- idEntryAnnPriority . tmImpl . scTarget <$> currentStaticEnv @mode
  if D.tblConst tbl
    -- 'const entries': a closed, immutable table — exactly the listed entries;
    -- the control plane may not add/remove/modify (§14.2.1.4).
    then do rows <- concreteRows annPol keyVals
            applyRows rows runDefault
    -- An open table: its immutable (per-entry 'const') initial entries are fixed
    -- rows; its mutable contents are READ from the control-plane state (populated
    -- by 'runCP'), never fabricated. One mode-uniform path.
    else do
      let constWithPrio = [ rpe | rpe@(_, e) <- zip (resolveEntryPriorities (D.tblLargestPriorityWins tbl) annPol es) es, D.enConst e ]
      constRows <- mapM (concreteRow keyVals) constWithPrio
      cpRows    <- controlPlaneRows keyVals
      let allRows = constRows ++ cpRows
      assumeRankUniqueness allRows
      applyRows allRows runDefault
  where
    evalExpr = eoExpr ops
    demand = eoDemand ops
    resolveArg = eoResolveArg ops
    callWithArgs = eoCallWithArgs ops

    keys       = D.tblKeys tbl
    matchKinds = map D.tkMatchKind keys
    es         = D.tblEntries tbl

    -- The table's listed (Core) entries as concrete 'Row's, in program order:
    -- the §14.2.1.4.1-resolved priority assignment feeds each row's regime rank.
    -- Shared by the @const entries@ path, the concrete-mode path, and (for the
    -- immutable @const@ entries) the 'CPByEntries' model.
    concreteRows :: EntryAnnPriority -> [Value mode] -> EvalI mode [Row mode]
    concreteRows annPol keyVals =
      mapM (concreteRow keyVals) (zip (resolveEntryPriorities (D.tblLargestPriorityWins tbl) annPol es) es)

    -- One concrete 'Row' from a listed entry and its resolved priority: the
    -- conjoined per-key match predicate, the regime rank (prefix length in the
    -- lpm regime, the resolved numeric priority in the priority regime, else 0 —
    -- exact tables lean on uniqueness), and the deferred action run.
    concreteRow :: [Value mode] -> (Integer, D.Entry x) -> EvalI mode (Row mode)
    concreteRow keyVals (resolvedPrio, e) = do
      (matchP, plen) <- matchCols keyVals (D.enKeySet e)
      let rank = case rankSrc of
                   PrefixLength    -> intVal plen
                   NumericPriority -> VInteger (toSym True) (toSym resolvedPrio)
                   NoRank          -> intVal 0
      pure Row { rowMatch = matchP, rowRank = rank
               , rowRun = runAction constArg (D.enAction e) }

    -- The miss outcome: a @const@ default is the program's fixed action; otherwise
    -- the control-plane-set default (if any) overrides the program's initial
    -- default, and with neither set the miss runs nothing.
    runDefault :: EvalI mode (Value mode)
    runDefault
      | D.tblDefaultConst tbl = progDefault
      | otherwise = get >>= \rt -> case cpDefault rt of
          Just ac -> runChoice ac
          Nothing -> progDefault
      where
        progDefault = case D.tblDefault tbl of
          Just ar -> runAction constArg ar
          Nothing -> mrgReturn (actionRunValue Nothing)
        cpDefault rt = case cpsTables (rtControlPlane rt) of
          ByEntries m _ -> trDefault =<< lookup (D.tblName tbl) m
          ByActions _   -> Nothing

    -- A table action reference is a call (§6.8/§13.1): resolve its arguments via
    -- the supplied resolver (control-plane data holes resolve differently for a
    -- listed/@const@ entry vs a control-plane choice), then copy-in/run/copy-out
    -- via the shared call core, and report the action's @action_run@ enum.
    runAction :: (C.Expr x -> EvalI mode (Either (Bound mode) (LRef mode)))
              -> D.ActionRef x -> EvalI mode (Value mode)
    runAction resolve (D.ActionRef aref arArgs) = do
      let aname = C.refName aref
      sc <- currentStaticEnv @mode
      case lookup aname (scCallables sc) of
        Just callee -> do args <- mapM resolve arArgs
                          _    <- callWithArgs callee args
                          mrgReturn (actionRunValue (Just aname))
        Nothing | isNoActionName aname -> mrgReturn (actionRunValue (Just aname))
        Nothing                        -> interpError ("Eval: table action not found: " ++ aname)

    -- A listed/@const@ entry supplies every action argument (P4 §14.2.1.3), so a
    -- control-plane data hole ('C.ECPData') here can only be a control-plane-
    -- settable @default_action@'s directionless data — which is not yet modelled
    -- (deferred with the settable-default work). Fail loud rather than fabricate a
    -- controller decision.
    constArg :: C.Expr x -> EvalI mode (Either (Bound mode) (LRef mode))
    constArg (C.Expr _ (C.ECPData act prm)) =
      interpError ("Eval: control-plane-settable default action data not yet modelled: "
                     ++ C.refName act ++ "." ++ prm)
    constArg ae = resolveArg ae

    -- The live control-plane contents of this table as rows. 'ByEntries' is the
    -- match-action rule set; 'ByActions' is the abstract one-row model: each apply
    -- mints its own (hit, action choice) and records the full resolved entry as a
    -- per-apply 'ApplyWitness', the functional-consistency constraint's subject.
    controlPlaneRows :: [Value mode] -> EvalI mode [Row mode]
    controlPlaneRows keyVals = get >>= \rt -> case cpsTables (rtControlPlane rt) of
      ByEntries m pools ->
        let pool = case D.tblImplementation tbl of
              Just (D.ImplActionProfile p)  -> fromMaybe [] (lookup (C.refName p) pools)
              Just (D.ImplActionSelector s) -> fromMaybe [] (lookup (C.refName s) pools)
              Nothing                       -> []
        in mapM (installedRow pool keyVals) (maybe [] trEntries (lookup (D.tblName tbl) m))
      ByActions wmap -> do
        sc      <- currentStaticEnv @mode
        (actSpec, installable) <- case lookup (D.tblName tbl) (scTables sc) of
          Just td -> let sh = tdShape td
                     in mrgReturn (tsActions sh, [ i | (i, ok) <- zip [0 :: Int ..] (tsInstallable sh), ok ])
          Nothing -> interpError ("ByActions apply: no table shape for " ++ D.tblName tbl)
        adata <- forM actSpec $ \ta ->
          (,) (taIdentity ta) <$> zipWithM
            (\i pty -> freshVal (siteId ++ "_" ++ taIdentity ta ++ "_" ++ show (i :: Int)) pty)
            [0 ..] (taParamTypes ta)
        -- The abstract choice ranges over exactly the INSTALLABLE actions (those
        -- not @defaultonly). Both the recorded 'awWhich' and the action that runs
        -- are selected from those indices by one free selector whose last index is
        -- the unconditional else, so the choice is total by construction — no
        -- 'acWhich'-equality fallthrough remains for symbolic execution to retain.
        -- An empty installable set means a hit is impossible: the table can only
        -- miss and run its default, so there is no abstract entry and no witness.
        case installable of
          []        -> pure []
          (i0 : is) -> do
            hitB <- freshBool (siteId ++ "_hit")
            -- The abstract action choice indexes the COMPACTED installable list, so
            -- its domain is the contiguous range [0, N-1] (N = #installable). Modeled
            -- as a finite bitvector rather than an unbounded integer, the choice is
            -- finite by construction: a finite-state backend lowers it natively, and
            -- codes above N-1 fold into the unconditional else like any out-of-range
            -- selector. 'awWhich' still records the resolved table-global action index
            -- (via the leaf below), so downstream consumers are unchanged.
            let nInstallable = length (i0 : is)
                selWidth     = max 1 (length (takeWhile (< nInstallable) (iterate (* 2) 1)))
            selV <- freshVal (siteId ++ "_which") (TBits (toInteger selWidth))
            let selectInstallable :: forall a. Mergeable a => (Int -> EvalI mode a) -> EvalI mode a
                selectInstallable leaf = go (zip [0 :: Int ..] (i0 : is))
                  where go ((p, j) : rest@(_ : _)) = do
                          c <- evalBinOp CA.Eq selV
                                 (VBits (toSym True) (intToSomeBV @mode (toInteger selWidth) (toSym (toInteger p))))
                                 >>= asBool
                          U.mrgIf @mode c (leaf j) (go rest)
                        go [(_, j)] = leaf j               -- unconditional else
                        go []       = leaf i0              -- unreachable: list is non-empty
            which <- selectInstallable (\j -> mrgReturn (toSym (toInteger j)))
            let wkey = WitnessId siteId (rtStepIndex rt)
                w    = ApplyWitness (D.tblName tbl) keyVals hitB which adata
            case lookup wkey wmap of
              Just _  -> interpError
                           ("apply witness: site " ++ show wkey
                              ++ " already recorded this epoch (table " ++ D.tblName tbl ++ ")")
              Nothing -> mrgModify' @mode $ \c -> c
                           { rtControlPlane = (rtControlPlane c)
                               { cpsTables = ByActions ((wkey, w) : wmap) } }
            let ac = ActionChoice { acWhich = which, acData = adata }
            pure [ Row { rowMatch = hitB, rowRank = intVal 0
                       , rowRun   = selectInstallable (\j -> runAction (storedArg ac) (D.tblActions tbl !! j)) } ]

    -- One installed entry as a 'Row': (presence ∧ key-match), the stored rank, the
    -- stored action choice. The read-side dual of 4b's freshCol/havocChoice mint.
    installedRow :: [ActionChoice mode] -> [Value mode] -> InstalledEntry mode -> EvalI mode (Row mode)
    installedRow pool keyVals e = do
      matchP <- matchStored keyVals (eKey e)
      pure Row { rowMatch = eInstalled e .&& matchP
               , rowRank  = VInteger (toSym True) (eRank e)
               , rowRun   = runEntryAction pool (eAction e) }

    -- The match predicate of a stored key against the lookup key (value-level dual
    -- of 'symColMatch'): exact equality, masked equality (ternary/lpm/optional),
    -- range containment, or the per-column wildcard.
    matchStored :: [Value mode] -> [ColPattern mode] -> EvalI mode (U.GetBool mode)
    matchStored keyVals cols
      | length keyVals == length cols =
          foldr (.&&) (toSym True) <$> zipWithM colMatch keyVals cols
      | otherwise = mrgReturn (toSym False)
      where
        colMatch _  CWild          = mrgReturn (toSym True)
        colMatch kv (CExact v)     = evalBinOp CA.Eq kv v >>= asBool
        colMatch kv (CMask v m)    = do km <- evalBinOp CA.BAnd kv m
                                        vm <- evalBinOp CA.BAnd v m
                                        evalBinOp CA.Eq km vm >>= asBool
        colMatch kv (CRange lo hi) = do a <- evalBinOp CA.LEQ lo kv >>= asBool
                                        b <- evalBinOp CA.LEQ kv hi >>= asBool
                                        mrgReturn (a .&& b)

    -- Run an installed entry's action: a direct choice, or a member of the shared
    -- action_profile/selector pool selected by the (symbolic) member index. The
    -- member index is constrained at its mint to the pool range, so an out-of-range
    -- index or an empty pool denotes no real controller configuration — prune it
    -- ('AssumptionViolated'), never silently run nothing or the last member.
    runEntryAction :: [ActionChoice mode] -> EntryAction mode -> EvalI mode (Value mode)
    runEntryAction _    (ActDirect ac) = runChoice ac
    runEntryAction pool (ActMember i)  = go (0 :: Int) pool
      where
        go _ []         = throwRealError (Right AssumptionViolated)
        go k (m : rest) = do
          sel <- evalBinOp CA.Eq (VInteger (toSym True) i) (intVal k) >>= asBool
          U.mrgIf @mode sel (runChoice m) (go (k + 1) rest)

    -- Run the control-plane-chosen action of a choice: pick by 'acWhich' (every
    -- index guarded), resolving each data hole from 'acData'.
    -- The read-side dual of 'havocChoice'/'concreteChoice'.
    runChoice :: ActionChoice mode -> EvalI mode (Value mode)
    runChoice ac = go (0 :: Int) (D.tblActions tbl)
      where
        -- Every action index is guarded — there is no last-action-as-unconditional
        -- else. 'acWhich' is constrained at its mint to a valid installable index
        -- (see the 'ByActions' mint / 'havocChoice' / 'concreteChoice'), so a
        -- no-match fallthrough is an internal invariant violation (the constraint
        -- was not applied), not a real controller state — surface it loudly rather
        -- than silently running the last action.
        go _ []          =
          interpError ("runChoice: acWhich matched no action index in table "
                       ++ D.tblName tbl ++ " (mint range-constraint violated)")
        go i (ar : rest) = do
          sel <- evalBinOp CA.Eq (VInteger (toSym True) (acWhich ac)) (intVal i) >>= asBool
          U.mrgIf @mode sel (runAction (storedArg ac) ar) (go (i + 1) rest)

    -- A control-plane data hole reads its value from the choice's per-action
    -- positional data (indexed by the directionless-parameter position); a missing
    -- or unchosen action falls back to the type default.
    storedArg :: ActionChoice mode -> C.Expr x -> EvalI mode (Either (Bound mode) (LRef mode))
    storedArg ac (C.Expr _ (C.ECPData aref prm)) =
      let act = C.refName aref in
      Left . BVal <$> case (lookup act (acData ac), elemIndex prm (dirless act)) of
                 (Just vals, Just i) | i < length vals -> mrgReturn (vals !! i)
                 (mvals, mi) -> interpError
                   ("Eval.storedArg: control-plane action-data hole " ++ act ++ "." ++ prm
                    ++ " did not resolve to minted data"
                    ++ "; acData[" ++ act ++ "]="
                    ++ maybe "MISSING" (\vs -> show (length vs) ++ " val(s)") mvals
                    ++ "; elemIndex " ++ prm ++ " in dirless=" ++ show mi
                    ++ "; dirless(" ++ act ++ ")=" ++ show (dirless act)
                    ++ "; acData keys=" ++ show (map fst (acData ac)))
      where dirless a = [ D.cpName p | Just (D.DAction d) <- [lookup a byName]
                                     , p <- D.actParams d, isNothing (D.cpDir p) ]
    storedArg _ ae = resolveArg ae

    -- The @action_run@ enum value: the action's index in the table's action
    -- list (the encoding the elaborator assigns), or -1 when none/unknown ran
    -- (no @switch@ label matches, so @default@ fires).
    actionRunValue :: Maybe CA.Name -> Value mode
    actionRunValue mName =
      let names = map (D.refName . D.arName) (D.tblActions tbl)
          idx   = case mName >>= (`elemIndex` names) of
                    Just i  -> toInteger i
                    Nothing -> -1
      in VInteger (toSym True) (toSym idx)

    -- Conjoin the per-key predicates of one entry's key-set and sum the lpm
    -- prefix contributions. A whole-tuple wildcard (arity mismatch with a single
    -- @_@/@default@) matches unconditionally; any other arity mismatch fails.
    matchCols :: [Value mode] -> [C.KeysetPattern x] -> EvalI mode (U.GetBool mode, Int)
    matchCols keyVals pats
      | length pats == length keyVals = do
          prs <- mapM (\(mk, kv, p) -> matchKeyCol mk kv p) (zip3 matchKinds keyVals pats)
          mrgReturn (foldr ((.&&) . fst) (toSym True) prs, sum (map snd prs))
      | [p] <- pats, isWild p = mrgReturn (toSym True, 0)
      | otherwise             = mrgReturn (toSym False, 0)

    -- A single key value against a single pattern, per match kind. Returns the
    -- mode-polymorphic match predicate and the lpm prefix length it contributes
    -- (0 for non-lpm kinds). The same code drives concrete and symbolic apply.
    matchKeyCol :: D.KeyMatchKind -> Value mode -> C.KeysetPattern x
                -> EvalI mode (U.GetBool mode, Int)
    matchKeyCol kmk kv pat = case kmk of
      D.SelectorKey   -> mrgReturn (toSym True, 0)   -- non-matching column (action selector)
      D.ValueMatch mk -> case pat of
        C.KDontCare -> mrgReturn (toSym True, 0)
        C.KDefault  -> mrgReturn (toSym True, 0)
        C.KMask vE mE -> do
          matched <- maskedEqual kv vE mE
          mrgReturn (matched, if mk == D.MKLpm then maybe 0 popCount (constIntOf mE) else 0)
        C.KRange loE hiE -> do
          inR <- rangeContains kv loE hiE
          mrgReturn (inR, 0)
        C.KValue e -> do
          matched <- exactEqual kv e
          mrgReturn (matched, if mk == D.MKLpm then valWidth kv else 0)
        C.KSetRef _ -> interpError "Eval: value_set membership not yet wired (Phase 2)"

    exactEqual :: Value mode -> C.Expr x -> EvalI mode (U.GetBool mode)
    exactEqual kv pat = do
      pv <- evalExpr pat
      evalBinOp CA.Eq kv pv >>= asBool

    maskedEqual :: Value mode -> C.Expr x -> C.Expr x -> EvalI mode (U.GetBool mode)
    maskedEqual kv vE mE = do
      vv <- evalExpr vE
      mv <- evalExpr mE
      km <- evalBinOp CA.BAnd kv mv
      vm <- evalBinOp CA.BAnd vv mv
      evalBinOp CA.Eq km vm >>= asBool

    rangeContains :: Value mode -> C.Expr x -> C.Expr x -> EvalI mode (U.GetBool mode)
    rangeContains kv loE hiE = do
      lo   <- evalExpr loE
      hi   <- evalExpr hiE
      geLo <- evalBinOp CA.LEQ lo kv >>= asBool
      leHi <- evalBinOp CA.LEQ kv hi >>= asBool
      mrgReturn (geLo .&& leHi)

    asBool :: Value mode -> EvalI mode (U.GetBool mode)
    asBool = \case
      VBool _ b -> mrgReturn b
      _         -> interpError "Eval: table key comparison did not yield a boolean"

    isWild :: C.KeysetPattern x -> Bool
    isWild = \case
      C.KDontCare -> True
      C.KDefault  -> True
      _           -> False

    -- A pattern's compile-time integer (entry masks and priorities are
    -- compile-time constants), seeing through an inserted coercion.
    constIntOf :: C.Expr x -> Maybe Integer
    constIntOf e = case C.eNode e of
      C.ELit (C.LInt n) -> Just n
      C.ECoerce inner   -> constIntOf inner
      _                 -> Nothing

    valWidth :: Value mode -> Int
    valWidth = \case
      VBits _ bits -> someBVWidth bits
      _            -> 0

    -- The table's ranking regime (see 'RankSource'), the single source of truth
    -- for how a winner is picked and whether key uniqueness is required.
    rankSrc :: RankSource
    rankSrc
      | any (`elem` [D.MKRange, D.MKTernary, D.MKOptional]) mks = NumericPriority
      | D.MKLpm `elem` mks                                      = PrefixLength
      | otherwise                                               = NoRank
      where mks = [ mk | D.ValueMatch mk <- matchKinds ]

    -- Key uniqueness, regime-gated (P4-16 §14.2.1.4.1 / PSA). Where the control
    -- plane assigns numeric priorities (range/ternary/optional), duplicate
    -- priorities are legal and overlaps are allowed — no constraint. Otherwise
    -- the control plane cannot install two entries that the same lookup key
    -- matches with the /same rank/: all-@exact@ forbids duplicate keys outright
    -- (every rank is 0, so any overlap is pruned), and an lpm table allows at
    -- most one entry per prefix length (two equal-length prefixes matching the
    -- same key would be the same key). Prune (assume away) those invalid
    -- configurations through the 'AssumptionViolated' channel (a pruned path, not
    -- a bug) — two installed rows that both match this key with equal rank.
    assumeRankUniqueness :: [Row mode] -> EvalI mode ()
    assumeRankUniqueness rows
      | rankSrc == NumericPriority = mrgReturn ()
      | otherwise = do
          conflicts <- sequence
            [ do eqRank <- evalBinOp CA.Eq (rowRank ri) (rowRank rj) >>= asBool
                 pure (rowMatch ri .&& rowMatch rj .&& eqRank)
            | (k, ri) <- zip [0 :: Int ..] rows, rj <- drop (k + 1) rows ]
          let overlap = foldr (.||) (toSym False) conflicts
          U.mrgIf @mode overlap (throwRealError (Right AssumptionViolated)) (mrgReturn ())

    -- The single table selector, shared by every model (concrete @const@/listed
    -- entries, 'CPByActions', and 'CPByEntries'). A highest-rank-wins
    -- running maximum whose equal-rank tie is resolved by the ambient target's
    -- 'idTieBreak' verdict (P4_16 §14.2.1.4.1 / PSA §400: duplicate priorities are
    -- legal and the winner among equal-rank matches is implementation-specific):
    -- 'TieNondet' (the sound abstract over-approx) takes a fresh tie bit per row,
    -- leaving the winner unspecified; 'LowestIndexWins' (every modeled concrete
    -- device — bmv2 install order) pins the tie bit to 'False', so the lowest-index
    -- (earliest-installed) match wins DETERMINISTICALLY even under symbolic
    -- execution. Row @i@ is "taken" (becomes the new best) when it matches and
    -- either nothing matched yet, it strictly outranks the running best, or it ties
    -- and its tie bit picks it; the winner is the last taken — sound and one-hot.
    -- Each winner's action runs under its row slot ('ecDirectCounterSlot') so direct
    -- counters/meters index by entry; a miss runs @missRun@.
    applyRows :: [Row mode] -> EvalI mode (Value mode) -> EvalI mode (Value mode)
    applyRows rows missRun = do
      tieBreak <- idTieBreak . tmImpl . scTarget <$> currentStaticEnv @mode
      let slotted = zip [0 :: Int ..] rows
      takes <- scanTakes tieBreak (toSym False) (intVal 0) [] slotted
      let winners = snd (foldl (\(later, ws) tk -> (later .|| tk, (tk .&& symNot later) : ws))
                               (toSym False, []) (reverse takes))
          hitB    = foldr ((.||) . rowMatch) (toSym False) rows
      actionRun <- foldr (\(w, (i, r)) acc ->
                            U.mrgIf @mode w
                              (localEvalContext @mode
                                 (\c -> c { ecDirectCounterSlot = Just i }) (rowRun r))
                              acc)
                         missRun
                         (zip winners slotted)
      mrgReturn (mkTableResult @mode hitB actionRun)
      where
        scanTakes _  _ _ acc [] = pure (reverse acc)
        scanTakes tb matchedSoFar bestPri acc ((i, r) : rest) = do
          -- Equal-rank tie resolution per the target verdict: 'TieNondet' lets a
          -- fresh control-plane bit pick any equal-rank match; 'LowestIndexWins'
          -- forbids a later equal-rank row from displacing the running best, so the
          -- lowest-index match wins.
          tie <- case tb of
                   TieNondet       -> freshBool ("e" ++ show i ++ "_tie")
                   LowestIndexWins -> mrgReturn (toSym False)
          let pri = rowRank r
              m   = rowMatch r
          le  <- evalBinOp CA.LEQ pri bestPri >>= asBool   -- pri <= bestPri
          eq  <- evalBinOp CA.Eq  pri bestPri >>= asBool   -- pri == bestPri
          let tk = m .&& (symNot matchedSoFar .|| symNot le .|| (eq .&& tie))
          bestPri' <- U.mrgIf @mode tk (mrgReturn pri) (mrgReturn bestPri)
          scanTakes tb (matchedSoFar .|| m) bestPri' (tk : acc) rest

    -- A fresh per-packet nondeterministic boolean (an abstract-table match hit or
    -- a priority-tie winner), named by role. This is per-packet match
    -- nondeterminism, NOT control-plane config, so it is minted fresh every packet
    -- via the ephemeral namer — independent of the control-plane lifetime.
    freshBool :: String -> EvalI mode (U.GetBool mode)
    freshBool nm = freshDefinedValueFromType @mode (\n -> toIdent <$> freshString n) nm TBool >>= asBool

    freshVal :: String -> ValType -> EvalI mode (Value mode)
    freshVal nm ty = freshDefinedValueFromType @mode (\n -> toIdent <$> freshString n) nm ty

    -- A concrete integer value (a slot index / bound).
    intVal :: Int -> Value mode
    intVal n = VInteger (toSym True) (toSym (toInteger n))

-- | A single match-action row, the shared unit of 'applyRows'. It is
-- architecture-erased (the action effect is captured in 'rowRun'): one row per
-- concrete entry, per symbolic-entry slot, or the single abstract row of the
-- 'CPByActions' model.
data Row mode = Row
  { rowMatch :: U.GetBool mode               -- ^ this row's match predicate
  , rowRank  :: Value mode                   -- ^ ranking key: numeric priority or
                                             --   lpm prefix length (concrete for a
                                             --   listed entry, symbolic for an open
                                             --   row); the highest-rank match wins
  , rowRun   :: EvalI mode (Value mode)      -- ^ run the action, yield @action_run@
  }
