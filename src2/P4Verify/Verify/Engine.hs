{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | The verification engine: one iterative-deepening k-induction prover that
-- both PROVES and REFUTES full LTL over the src2 evaluator. The src2 port of the
-- reference @BMC.KInduction@, rebuilt on the joint-state trace
-- ('Verify.Trace.buildTracePrepared'), the joint equality
-- ('Verify.KInduction.stateEq'), the target-sourced well-formedness predicate
-- ('Verify.WellFormed.wellFormedJoint') and the spec-atom evaluator
-- ('Verify.Atom.evalAtom').
--
-- 'classify' reduces a formula to a safety \/ liveness \/ automaton obligation;
-- 'deepen' is the shared driver (BASE-SAT ⇒ refuted; STEP-UNSAT ⇒ proved; the
-- @soBad@ error-gate downgrades an unsound proof to @Unknown@); the three
-- encoders ('runInvariant' Fig 2, 'runLiveness' Fig 3, 'runAutomaton' Fig 4)
-- differ only in how they build the per-@k@ verification conditions.
--
-- Cell-projection localization (the reference @observed@ cells) is dropped: every
-- STEP is full-state, which is the sound baseline. The k-induction STEP seeds an
-- /arbitrary/ mutable control plane ('buildTracePrepared' @havocCP = True@), an
-- over-approximation that keeps a @Proved@ sound even when a reactive controller
-- mutates tables.
module Verify.Engine
  ( EngineConfig(..)
  , defaultEngineConfig
  , Verdict(..)
  , verifyLTL
  , mkConsistency
  ) where

import Grisette
  ( Model, SymBool, Union, con, simpleMerge, symAnd, symIte, symNot, mrgIf, ssym
  , evalSym, toCon, toGuardedList, (.&&), (.||), (.==), symImplies
  , extractSym, AnySymbolSet, isEmptySet, intersectionSet )
import Grisette.Unified (EvalModeTag(..))

import Data.List (nub, tails)
import Data.Maybe (isNothing)

import qualified Surface.Ast as P4
import Driver (PreparedP4(..), prepareP4)
import Runtime.Ops (toIdent)
import Runtime.Env
  ( EvalContext(..), StaticContext(..)
  , ApplyWitness(..), RunConfig(..)
  , CPInputModel(..), ActionLifetime(..), cpiTables
  , TableDenotation(..), TableShape(..)
  , PersistentState(..) )
import Runtime.Stateful.Instance (eiCarrier)
import Foundation.Stateful (StatefulSchemaId)
import Eval.Input (RunInput(..), SeedMode(..), PacketInput(..))
import Foundation.Type (Error, InterpError(..), benignError)

import Verify.Trace (StepObs(..), JointState, LazyTrace(..), epochStream, witnessBuckets)
import Verify.KInduction (StateProjection(..), stateEq, valueEq, listEq, assocEq)
import Verify.WellFormed (CarrierMap, wellFormedJoint)
import Verify.Atom (evalAtom)
import Verify.Counterexample (Counterexample, concretizeCounterexample)
import Verify.Spec
  ( E(..), Binder, Atom, bindersToRunInput
  , collectAtoms, collectHits, rewriteBindersE, binderName )
import Verify.Instrument (instrumentBoundaries)
import Verify.Temporal.Logic (LTL(..))
import Verify.Buchi (Gba(..), Lit(..), ltlNegationGba)
import Verify.Solver (SolverStatus(..), checkSat)

--------------------------------------------------------------------------------
-- Public surface
--------------------------------------------------------------------------------

-- | Engine bound: the maximum induction depth before giving up with @Unknown@.
newtype EngineConfig = EngineConfig { ecMaxK :: Int }
  deriving (Eq, Show)

defaultEngineConfig :: EngineConfig
defaultEngineConfig = EngineConfig { ecMaxK = 8 }

-- | The verdict for one property. @Proved@ \/ @Refuted@ carry the depth at which
-- the result was established; @Refuted@ carries the concrete counterexample trace
-- (the per-epoch concrete inputs that re-exhibit the violation), @Unknown@ a
-- human reason (bound hit, solver-unknown, or the error-gate block).
data Verdict
  = Proved  Int String
  | Refuted Int (Maybe Counterexample) String
  | Unknown String
  | InternalError String
    -- ^ A true /internal interpreter/ fault (a non-benign 'InterpError', not a
    -- P4-level @error@) is reachable in the BASE or STEP trace. The verification
    -- is unsound and cannot continue; the message carries the trace provenance,
    -- the faulting epoch, and the model-concretized interpreter message.
  deriving (Show)

-- | Verify an LTL property of @prog@ over a packet trace. @baseRun@ supplies the
-- run-level environment (control config, run config, input constraints); its
-- seed and binders are overridden here. @pins@ are the per-epoch symbolic inputs
-- (each @piControl@ carrying that epoch's reactive controller); the engine
-- consumes @ecMaxK + 2@ of them.
verifyLTL
  :: EngineConfig
  -> P4.Program
  -> RunInput 'S
  -> [Binder]
  -> [PacketInput 'S]
  -> LTL E
  -> IO Verdict
verifyLTL cfg prog baseRun binders pins formula =
      case missingAtomOffsets of
        atom : _ -> pure (InternalError ("verifyLTL: atom is absent from its instrumentation plan: " ++ show atom))
        [] -> case instrumentBoundaries prog globalAtoms hits of
          Left e -> pure (Unknown ("verifyLTL: instrumentation failed: " ++ e))
          Right instrumented ->
            case prepareP4 instrumented riInitial of
            Left err -> pure (Unknown ("verifyLTL: prepare failed: " ++ show err))
            Right p ->
              let isDirect tname = case lookup tname (scTables (ecStatic (p4Context p))) of
                    Just td -> Right (isNothing (tsImpl (tdShape td)))
                    Nothing -> Left ("functional-consistency witness names unknown table: " ++ tname)
                  -- Static consistency-validity check (no trace forced): every
                  -- program table resolves under 'isDirect', so 'mkConsistency'
                  -- over real witnesses (whose tables are program tables) can
                  -- never fail. Surface a broken invariant loudly up front.
                  consValidation = [ err | (n, _) <- scTables (ecStatic (p4Context p)), Left err <- [isDirect n] ]
              in case consValidation of
                   err : _ -> pure (InternalError ("verifyLTL: " ++ err))
                   [] ->
                     let carriers  = carrierMapOf p
                         baseLT    = epochStream p riInitial pins
                         stepLT    = epochStream p riFresh   pins
                         shadowLT  = epochStream p riShadow  []
                         baseT     = builtTrace binders offsetOf baseLT
                         stepT     = builtTrace binders offsetOf stepLT
                         shadowU   = fmap (fmap fst) (ltPrefixes shadowLT !! 0)
                         schemas   = [ (n, tdShape td) | (n, td) <- scTables (ecStatic (p4Context p)) ]
                         lifetime  = case cpModel of CPByActions lt -> Just lt; CPByEntries -> Nothing
                         objIds    = map fst carriers   -- static stateful-object domain (never scavenged from a trace leaf)
                         -- Per-k SHARED work (forces only the k-bounded prefix):
                         consBaseAt k = consAt cpModel isDirect baseLT k
                         consStepAt k = consAt cpModel isDirect stepLT k
                         -- Single shared projection (cone of influence): a
                         -- structural property of the program read off the
                         -- FRESH-seeded STEP prefix, applied to 'stateEq' in both
                         -- the base and step VCs. The object domain is static.
                         projAt k = StateProjection
                           { spCompareControl = cmpCtl
                           , spRelevant = (`elem`
                               coneOfInfluence (formulaAtoms formula)
                                 (consBaseAt k) (consStepAt k) (k + 1)
                                 (ltPrefixes stepLT !! (k + 1)) baseT stepT objIds) }
                         availAt k = traceHasDepth (k + 1) baseLT
                                  && (not indProof || traceHasDepth (k + 1) stepLT)
                         -- mkCex at proof horizon @depth@ (the forced base prefix):
                         mkCexAt depth horizon model =
                           case [ os | (g, Right (_, os)) <- toGuardedList (ltPrefixes baseLT !! depth), modelTrue model g ] of
                             (os : _) -> concretizeCounterexample model lifetime schemas (take horizon os) (take horizon pins)
                             []       -> Left "counterexample: BASE trace has no model-satisfied success branch under model"
                         -- A seed\/setup 'Left' is the ONLY outer 'Left' in the
                         -- stream (epoch faults are reified into 'StepObs', never
                         -- collapse the branch). A benign assume-pruning is
                         -- dropped; a NON-benign seed interpreter error must reach
                         -- the error gate loudly rather than be erased as "not
                         -- taken". The STEP seed is gated too when the inductive
                         -- proof is enabled, since an erased STEP-seed fault could
                         -- otherwise yield a false @Proved@ via a degenerate path.
                         seedBad lt = [ (g, e) | (g, Left e) <- toGuardedList (ltPrefixes lt !! 0), not (benignError e) ]
                         seedBads   = seedBad baseLT ++ (if indProof then seedBad stepLT else [])
                         seedErr    = orAll [ g | (g, _) <- seedBads ]
                         seedDescribe model = case [ showFault e | (g, e) <- seedBads, modelTrue model g ] of
                                                (s : _) -> "seed/setup: " ++ s
                                                []      -> "seed/setup error reachable (not localized under model)"
                         withSeed q k =
                           let kq = q k
                           in kq { kqErr           = kqErr kq .|| seedErr
                                 , kqDescribeFault = \model ->
                                     if modelTrue model seedErr then seedDescribe model
                                     else kqDescribeFault kq model }
                     in case classify formula of
                          OSafety body        -> deepen cfg (withSeed (invariantQueries indProof carriers baseT stepT consBaseAt consStepAt projAt availAt mkCexAt body))
                          OLiveness kind body -> deepen cfg (withSeed (livenessQueries  indProof          baseT stepT shadowU consBaseAt consStepAt projAt availAt mkCexAt kind body))
                          OAutomaton f
                            | null (gbaInit (ltlNegationGba f)) ->
                                pure (Proved 0 "negation automaton has no initial state; property holds on all runs")
                            | otherwise ->
                                deepen cfg (withSeed (automatonQueries indProof baseT stepT shadowU consBaseAt consStepAt projAt availAt mkCexAt f))
  where
    -- The control-plane model fixes two engine knobs: whether the control plane is
    -- part of the inductive state ('cmpCtl' — false only for the per-packet
    -- @CPByActions Fresh@ input), and whether the STEP→@Proved@ k-induction rule
    -- is sound to run ('indProof' — false for @CPByEntries@, which proves only
    -- by closure, S8).
    cpModel  = cpiTables (riControl baseRun)
    cmpCtl   = case cpModel of CPByActions Fresh -> False; _ -> True
    indProof = case cpModel of CPByActions _ -> True; CPByEntries -> False

    -- Per-atom snapshot plan: number each DISTINCT atom's 'Term' captures into a
    -- disjoint global id range (so two atoms never collide on one snapshot
    -- name), keyed by the binder-rewritten atom (so the instrumented 'P4.Store'
    -- expression and 'evalAtom' agree, and binder occurrences resolve via
    -- 'Core.ESnap'). Atoms with no 'Term' captures (Drop\/PortOut\/Hit) contribute
    -- nothing to the snapshot plan; 'Hit' contributes a name-keyed sentinel via
    -- @hits@.
    rew         = rewriteBindersE (map binderName binders)
    uniqueAtoms = nub (formulaAtoms formula)
    plans       = [ (a, collectAtoms (rew a)) | a <- uniqueAtoms ]
    offsetList  = scanl (+) 0 (map (length . snd) plans)
    offsets = zip (map fst plans) offsetList
    missingAtomOffsets = [a | a <- formulaAtoms formula, lookup a offsets == Nothing]
    offsetOf a = case lookup a offsets of
      Just offset -> offset
      Nothing -> error ("verifyLTL: atom is absent from its instrumentation plan: " ++ show a)
    globalAtoms :: [Atom]
    globalAtoms =
      [ (gid, expr, loc)
      | ((_a, locals), off) <- zip plans offsetList
      , (gid, (_lid, expr, loc)) <- zip [off ..] locals ]
    hits = nub (concatMap (collectHits . rew) uniqueAtoms)

    riWith ns seed = baseRun
      { riSeed      = seed
      , riBinders   = bindersToRunInput binders
      , riRunConfig = (riRunConfig baseRun) { rcSymbolNamespace = ns }
      }
    base'    = rcSymbolNamespace (riRunConfig baseRun)
    riInitial = riWith (base' ++ ".base")   SeedInitial
    riFresh   = riWith (base' ++ ".step")   SeedFresh
    riShadow  = riWith (base' ++ ".shadow") SeedFresh

-- | The carriers of the device's stateful instances, the bridge a carried
-- object needs to find its element-type schema (registers exact; counters are
-- scalar and contribute no well-formedness constraint, so their re-dimensioning
-- is irrelevant here).
carrierMapOf :: PreparedP4 'S -> CarrierMap
carrierMapOf p =
  [ (sid, eiCarrier ei)
  | (sid, ei) <- scExternInstances (ecStatic (p4Context p)) ]

-- | Whether the lazy trace can supply at least @n@ epochs (so @ltPrefixes !! n@
-- is defined). Lazy: forces only the prefix-list spine to depth @n@, not the
-- per-epoch 'Union' computations — so the deepen loop can bound its horizon
-- before constructing any VC (a finite harness then yields a loud @Unknown@, not
-- a partial-index crash).
traceHasDepth :: Int -> LazyTrace -> Bool
traceHasDepth n lt = not (null (drop n (ltPrefixes lt)))

-- | The functional-consistency constraint over the @k@-bounded prefix: on every
-- feasible path of the first @k+1@ epochs, equal table keys imply equal entries
-- ('mkConsistency'). A @Left@ (seed-pruned) leaf is vacuously consistent (its
-- guard is unsatisfiable); a 'mkConsistency' failure is an established-invariant
-- break (witness tables are always program tables, validated up front in
-- 'verifyLTL'), surfaced loudly. Computed per-@k@ so it forces only the prefix
-- the current depth needs.
consAt :: CPInputModel 'S -> (String -> Either String Bool) -> LazyTrace -> Int -> SymBool
consAt model isDirect lt k = case model of
  CPByEntries    -> con True
  CPByActions lf ->
    andAll [ g `symImplies` leafCons lf leaf
           | (g, leaf) <- toGuardedList (ltPrefixes lt !! (k + 1)) ]
  where
    leafCons lf = either (const (con True)) (\(_, obs) ->
      case mkConsistency lf isDirect obs of
        Right c  -> c
        Left err -> error ("Verify.Engine.consAt: " ++ err))

--------------------------------------------------------------------------------
-- The built trace: per-index symbolic accessors over the lazy trace
--------------------------------------------------------------------------------

-- | The per-index symbolic facts the VC encoders read off a built trace.
-- @btPreAt i@ is the /pre-state/ of epoch @i@ (the seed at 0, else the previous
-- epoch's committed post), threaded as @'Either' Error@ (a @Left@ leaf is one the
-- seed's @assume@ pruned, never a fabricated state) and kept as a 'Union' for
-- pairwise simple-path equality. Each accessor forces only the prefix it indexes.
data BuiltTrace = BuiltTrace
  { btTakenAt :: Int -> SymBool
  , btBadAt   :: Int -> SymBool
  , btPreAt   :: Int -> Union (Either Error (JointState 'S))
  , btBodyAt  :: SafetyBody -> Int -> (SymBool, SymBool)  -- ^ (value, atom-eval error)
  , btAtomAt  :: E -> Int -> (SymBool, SymBool)           -- ^ (value, atom-eval error)
  , btFaultAt :: Int -> Union (Maybe Error)               -- ^ the raw non-benign interp fault at epoch i
  , btEvalFaultAt :: [E] -> Int -> Union (Maybe Error)    -- ^ the first atom-eval 'Error' (loud atom) over the given atoms at epoch i
  }

builtTrace :: [Binder] -> (E -> Int) -> LazyTrace -> BuiltTrace
builtTrace binders offsetOf lt =
  BuiltTrace
    { btTakenAt = \i -> simpleMerge (fmap (obsField (\os -> soTaken (os !! i)) (con False)) (epochU i))
    , btBadAt   = \i -> simpleMerge (fmap (obsField (\os -> soBad   (os !! i)) (con False)) (epochU i))
    , btPreAt   = \i -> fmap (fmap (preStateOf i)) (ltPrefixes lt !! i)
    , btBodyAt  = \body i ->
        ( simpleMerge (fmap (obsField (\os -> fst (evalBody binders offsetOf (os !! i) body)) (con False)) (epochU i))
        , simpleMerge (fmap (obsField (\os -> snd (evalBody binders offsetOf (os !! i) body)) (con False)) (epochU i)) )
    , btAtomAt  = \atom i ->
        let atomAt os = case evalAtom binders (offsetOf atom) (os !! i) atom of
              Right value -> (value, con False)
              Left _      -> (con False, con True)
        in ( simpleMerge (fmap (obsField (fst . atomAt) (con False)) (epochU i))
           , simpleMerge (fmap (obsField (snd . atomAt) (con False)) (epochU i)) )
    , btFaultAt = \i -> fmap (obsField (\os -> soFault (os !! i)) Nothing) (epochU i)
    , btEvalFaultAt = \atoms i ->
        let firstErr os = case [ e | a <- atoms, Left e <- [evalAtom binders (offsetOf a) (os !! i) a] ] of
              (e : _) -> Just e
              []      -> Nothing
        in fmap (obsField firstErr Nothing) (epochU i)
    }
  where
    -- the (i+1)-epoch prefix (its obs list has indices [0..i]); a Left (pruned)
    -- leaf is gated out with the supplied default.
    epochU i = ltPrefixes lt !! (i + 1)
    obsField :: ([StepObs 'S] -> a) -> a -> Either Error (JointState 'S, [StepObs 'S]) -> a
    obsField f dflt = either (const dflt) (\(_, os) -> f os)
    preStateOf i (j0, os)
      | i == 0    = j0
      | otherwise = let o = os !! (i - 1) in (soPersistent o, soControl o)

-- | Joint equality of two pre-states, lifted over the trace 'Union' and aware of
-- the @'Either' Error@ threading: a @Left@ (pruned\/faulted) leaf is never
-- "equal" (so it closes no lasso and never spuriously satisfies a simple-path
-- distinctness). @proj@ threads to 'stateEq'.
jointClosed :: StateProjection -> Union (Either Error (JointState 'S)) -> Union (Either Error (JointState 'S)) -> SymBool
jointClosed proj a b = simpleMerge (eqE <$> a <*> b)
  where
    eqE (Right x) (Right y) = stateEq proj x y
    eqE _         _         = con False

jointEq :: StateProjection -> BuiltTrace -> Int -> Int -> SymBool
jointEq proj t i j = jointClosed proj (btPreAt t i) (btPreAt t j)

-- | Well-formedness of an epoch's pre-state, lifted over the trace 'Union'; a
-- @Left@ leaf is not well-formed ('con' 'False'), so it can satisfy no STEP
-- obligation that requires @wf@ (no fabricated state assumed well-formed).
wfAt :: CarrierMap -> BuiltTrace -> Int -> SymBool
wfAt carriers t i = simpleMerge (fmap (either (const (con False)) (wellFormedJoint carriers)) (btPreAt t i))

-- | The persistent objects in the obligation's cone of influence: the least set
-- of stateful schema ids that contains every object whose FRESH seed symbols
-- occur in the /observed set/ @O@ — the union of symbols over every VC term the
-- obligation constrains EXCEPT the simple-path\/'stateEq' term itself (atom
-- values and atom-error bits, the @taken@\/@bad@ gate bits, and the
-- functional-consistency constraints, across BOTH the base and step traces and
-- ALL epochs) — closed backward under the one-step transition: if object @j@ is
-- in the cone and object @i@ feeds @j@ (i.e. @i@'s seed symbols occur in @j@'s
-- post-state, which via the symbolic terms also captures control-dependence),
-- then @i@ is in the cone.
--
-- The dependency structure is read off the FRESH-seeded STEP prefix, because only
-- there does each object carry distinct seed symbols; the BASE prefix is
-- initial-seeded (concrete) and would reveal no dependencies. The resulting
-- projection is then applied to 'stateEq' in BOTH the base and step VCs — it is a
-- structural property of the program, not of one trace. The object-id DOMAIN is
-- the STATIC stateful-object set (from the carrier map), never scavenged from a
-- successful trace leaf, so an all-pruned prefix can never project every object
-- away (which would unsoundly close a lasso); it simply yields the empty cone.
--
-- 'extractSym' yields a /superset/ of the true semantic dependencies, so the cone
-- is a sound over-approximation: it never drops a live object, only possibly
-- keeps a spurious one (costing reduction, never soundness). The
-- well-formedness precondition is deliberately NOT in @O@: it is a unary
-- constraint on the seed state, not a relation coupling states along the path.
coneOfInfluence
  :: [E]                                  -- ^ the formula's atoms
  -> SymBool -> SymBool                     -- ^ consBase, consStep (the obligation's consistency terms)
  -> Int                                   -- ^ trace length (epochs to scan)
  -> Union (Either Error (JointState 'S, [StepObs 'S]))  -- ^ the FRESH-seeded STEP prefix (the only trace whose objects carry distinct seed symbols)
  -> BuiltTrace -> BuiltTrace              -- ^ base, step built views (the observed-term sources)
  -> [StatefulSchemaId]                    -- ^ the static stateful-object id domain (from the carrier map)
  -> [StatefulSchemaId]
coneOfInfluence atoms consBase consStep len stepU baseT stepT objIds =
  let objAt i mps = mps >>= lookup i . psStatefulObjects
      seedSyms i  = extractSym (fmap (either (const Nothing) (\(j0, _) -> objAt i (fst j0))) stepU) :: AnySymbolSet
      postSyms i  = extractSym (fmap (either (const []) (\(_, os) -> map (objAt i . soPersistent) os)) stepU) :: AnySymbolSet

      epochs  = [0 .. len - 1]
      traces  = [baseT, stepT]
      observed :: AnySymbolSet
      observed = mconcat $
           map extractSym [consBase, consStep]
        ++ [ extractSym (btTakenAt t i) | t <- traces, i <- epochs ]
        ++ [ extractSym (btBadAt   t i) | t <- traces, i <- epochs ]
        ++ [ extractSym v | t <- traces, a <- atoms, i <- epochs
                          , let (val, err) = btAtomAt t a i, v <- [val, err] ]

      overlaps a b = not (isEmptySet (intersectionSet a b))
      readSet  = [ i | i <- objIds, overlaps (seedSyms i) observed ]
      depsOf j = [ i | i <- objIds, overlaps (seedSyms i) (postSyms j) ]
      close seen []             = seen
      close seen (j : frontier) =
        let new = [ i | i <- depsOf j, i `notElem` seen ]
        in close (seen ++ new) (frontier ++ new)
  in close readSet readSet

--------------------------------------------------------------------------------
-- Obligation classification
--------------------------------------------------------------------------------

-- | The temporal-free body of a safety \/ liveness obligation.
data SafetyBody
  = SBTrue | SBFalse | SBAtom E
  | SBNot SafetyBody | SBAnd SafetyBody SafetyBody | SBOr SafetyBody SafetyBody

data LivenessKind = Eventually | Recurrence

data Obligation
  = OSafety SafetyBody
  | OLiveness LivenessKind SafetyBody
  | OAutomaton (LTL E)

-- | Recognise the fast-path fragments @G b@ (safety), @F b@ (eventually) and
-- @G F b@ (recurrence) with temporal-free @b@; everything else routes to the
-- general automaton product. @G F@ is matched before the generic @G@.
classify :: LTL E -> Obligation
classify = \case
  LTLGlobally (LTLFinally body)            | Just sb <- classifyBody body -> OLiveness Recurrence sb
  LTLNot (LTLFinally (LTLGlobally (LTLNot body)))
                                           | Just sb <- classifyBody body -> OLiveness Recurrence sb
  LTLGlobally body                         | Just sb <- classifyBody body -> OSafety sb
  LTLNot (LTLFinally (LTLNot body))        | Just sb <- classifyBody body -> OSafety sb
  LTLRelease LTLFalse body                 | Just sb <- classifyBody body -> OSafety sb
  LTLFinally body                          | Just sb <- classifyBody body -> OLiveness Eventually sb
  LTLNot (LTLGlobally (LTLNot body))       | Just sb <- classifyBody body -> OLiveness Eventually sb
  other -> OAutomaton other

classifyBody :: LTL E -> Maybe SafetyBody
classifyBody = \case
  LTLTrue      -> Just SBTrue
  LTLFalse     -> Just SBFalse
  LTLAtom a    -> Just (SBAtom a)
  LTLNot c     -> SBNot <$> classifyBody c
  LTLAnd l r   -> SBAnd <$> classifyBody l <*> classifyBody r
  LTLOr l r    -> SBOr  <$> classifyBody l <*> classifyBody r
  _            -> Nothing

-- | Every atom occurring in the formula (the snapshot-plan + offset domain).
formulaAtoms :: LTL E -> [E]
formulaAtoms = \case
  LTLAtom a      -> [a]
  LTLNot c       -> formulaAtoms c
  LTLNext c      -> formulaAtoms c
  LTLFinally c   -> formulaAtoms c
  LTLGlobally c  -> formulaAtoms c
  LTLAnd l r     -> formulaAtoms l ++ formulaAtoms r
  LTLOr l r      -> formulaAtoms l ++ formulaAtoms r
  LTLUntil l r   -> formulaAtoms l ++ formulaAtoms r
  LTLRelease l r -> formulaAtoms l ++ formulaAtoms r
  LTLTrue        -> []
  LTLFalse       -> []

-- | Evaluate a temporal-free body at one epoch index: its value and the
-- atom-evaluation error bit (a loud atom firing). @offsetOf@ gives each atom its
-- global snapshot-id base (see 'verifyLTL').
evalBody :: [Binder] -> (E -> Int) -> StepObs 'S -> SafetyBody -> (SymBool, SymBool)
evalBody binders offsetOf obs = \case
  SBTrue    -> (con True, con False)
  SBFalse   -> (con False, con False)
  SBAtom a  -> case evalAtom binders (offsetOf a) obs a of
                 Right v -> (v, con False)
                 Left _  -> (con False, con True)
  SBNot c   -> let (v, e) = go c in (symNot v, e)
  SBAnd l r -> combine (.&&) (go l) (go r)
  SBOr l r  -> combine (.||) (go l) (go r)
  where
    go = evalBody binders offsetOf obs
    combine op (lv, le) (rv, re) = (op lv rv, le .|| re)

--------------------------------------------------------------------------------
-- The deepening driver
--------------------------------------------------------------------------------

-- | The per-@k@ verification queries one obligation produces. Built ONCE per
-- deepen iteration (a single @perK k@ call) so the shared per-@k@ work — the
-- forced @k@-bounded prefix, 'consAt', the cone — is computed once and reused
-- across base\/step\/error\/locate\/cex, never re-traversed per query.
data KQueries = KQueries
  { kqAvailable     :: !Bool   -- ^ the traces can supply this @k@'s horizon
  , kqBase          :: SymBool -- ^ BASE genuine-violation VC
  , kqErr           :: SymBool -- ^ reachable abstraction failure (interp + eval errors), BASE horizon
  , kqStep          :: Maybe SymBool  -- ^ STEP VC ('Nothing' ⇒ inductive proof disabled, @CPByEntries@)
  , kqLocate        :: Model -> Int   -- ^ refuting model → minimal epoch horizon
  , kqCex           :: Int -> Model -> Either String Counterexample
  , kqDescribeFault :: Model -> String  -- ^ localized fault message, bounded to this @k@'s horizon
  }

-- | The shared iterative-deepening k-induction driver. Each @k@: bail with a
-- loud @Unknown@ if the trace cannot reach the horizon ('kqAvailable'); else
-- BASE-SAT ⇒ refuted (with model); STEP-UNSAT ∧ ERR-UNSAT ⇒ proved; STEP-UNSAT ∧
-- ERR-SAT ⇒ a reachable non-benign interpreter\/eval error forbids a sound proof,
-- surfaced as a LOCALIZED 'InternalError' (not @Unknown@); otherwise deepen. When
-- 'kqStep' is 'Nothing' (the @CPByEntries@ model, which proves only by closure —
-- S8) the STEP→@Proved@ rule is skipped: BASE-UNSAT simply deepens.
deepen :: EngineConfig -> (Int -> KQueries) -> IO Verdict
deepen cfg perK = loop 1
  where
    loop k
      | k > ecMaxK cfg =
          pure (Unknown ("neither proved nor refuted within k=" ++ show (ecMaxK cfg)))
      | otherwise =
          let kq = perK k
          in if not (kqAvailable kq)
               then pure (Unknown ("insufficient packet inputs to reach k=" ++ show k))
               else checkSat (kqBase kq) >>= \case
                 SolverSat mm    ->
                   let reason = "counterexample within " ++ show k ++ " step(s)"
                   in pure $ case mm of
                        Nothing -> Refuted k Nothing (reason ++ "; solver returned no model")
                        Just m  -> case kqCex kq (kqLocate kq m) m of
                                     Right ce -> Refuted k (Just ce) reason
                                     Left err -> Refuted k Nothing
                                                   (reason ++ "; counterexample synthesis failed: " ++ err)
                 SolverUnknown   -> pure (Unknown ("solver unknown (base) at k=" ++ show k))
                 SolverUnsat -> case kqStep kq of
                   Nothing   -> loop (k + 1)
                   Just step ->
                     checkSat step >>= \case
                       SolverUnsat   ->
                         checkSat (kqErr kq) >>= \case
                           SolverUnsat   -> pure (Proved k ("k-induction at k=" ++ show k))
                           SolverSat mm  -> pure . InternalError $ case mm of
                                              Just m  -> kqDescribeFault kq m
                                              Nothing -> "k-inductive at k=" ++ show k
                                                ++ " but a non-benign interpreter error is reachable (no model returned)"
                           SolverUnknown -> pure (Unknown ("solver unknown (error gate) at k=" ++ show k))
                       SolverUnknown -> pure (Unknown ("solver unknown (step) at k=" ++ show k))
                       SolverSat _   -> loop (k + 1)

andAll :: [SymBool] -> SymBool
andAll = foldr (.&&) (con True)

orAll :: [SymBool] -> SymBool
orAll = foldr (.||) (con False)

-- | Concrete truth of a 'SymBool' under a solver 'Model' (unbound symbols filled
-- with their type default, so the result is always concrete).
modelTrue :: Model -> SymBool -> Bool
modelTrue m b = toCon (evalSym True m b) == Just True

-- | The minimal counterexample horizon (epoch count) under a refuting model: the
-- first per-epoch violation VC the model satisfies, plus one (epochs @[0..i]@).
-- The BASE VC is @consBase && orAll (map snd indexed)@ and was SAT under this
-- model, so some entry holds and the @head@ fires; the @length@ branch is an
-- unreachable totality guard that keeps the whole unrolled prefix (never drops a
-- violation) should a caller pass a locator that does not mirror its BASE VC.
firstViolation :: Model -> [(Int, SymBool)] -> Int
firstViolation model indexed =
  case [ i | (i, vc) <- indexed, modelTrue model vc ] of
    (i : _) -> i + 1
    []      -> length indexed

-- | The human message for a non-benign interpreter fault. The gate only carries
-- non-benign 'InterpError's here, but 'Left' is handled for totality.
showFault :: Error -> String
showFault = \case
  Left p4e -> "unexpected P4-level error reified as a fault: " ++ show p4e
  Right ie -> go ie
  where
    go = \case
      InterpError msg        -> msg
      ErrorContext ctx inner -> ctx ++ ": " ++ go inner
      other                  -> show other

-- | Build the 'InternalError' message for an error gate that was SAT: find the
-- earliest reachable faulting epoch the model satisfies (over the supplied
-- per-epoch error predicates — interpreter fault ∨ atom\/body-eval error), then
-- concretize the carried 'Error' to its exact message: first the interpreter
-- fault at that epoch ('btFaultAt'), else the first loud atom-evaluation 'Error'
-- over the obligation's @atoms@ at that epoch ('btEvalFaultAt'), falling back to
-- a generic message only when neither is recoverable under the model.
describeFault :: BuiltTrace -> [E] -> [(Int, SymBool)] -> Model -> String
describeFault t atoms indexed model =
  case [ i | (i, p) <- indexed, modelTrue model p ] of
    []      -> "internal error reachable (epoch not localized under model)"
    (i : _) ->
      let interpMsgs = [ showFault err | (g, Just err) <- toGuardedList (btFaultAt t i),            modelTrue model g ]
          evalMsgs   = [ showFault err | (g, Just err) <- toGuardedList (btEvalFaultAt t atoms i),   modelTrue model g ]
      in "epoch " ++ show i ++ ": "
           ++ case interpMsgs ++ evalMsgs of
                (m : _) -> m
                []      -> "atom/body evaluation failed (no interpreter fault recorded)"

-- | The atoms occurring in a temporal-free safety body (the domain to re-evaluate
-- when localizing a loud atom for 'describeFault').
bodyAtoms :: SafetyBody -> [E]
bodyAtoms = \case
  SBAtom a  -> [a]
  SBNot c   -> bodyAtoms c
  SBAnd l r -> bodyAtoms l ++ bodyAtoms r
  SBOr l r  -> bodyAtoms l ++ bodyAtoms r
  SBTrue    -> []
  SBFalse   -> []

--------------------------------------------------------------------------------
-- Functional-consistency constraint (ByActions soundness)
--------------------------------------------------------------------------------

-- | The functional-consistency constraint: equal keys ⇒ equal entry, scoped by
-- 'ActionLifetime'. 'Fixed' compares all witness pairs across the whole trace;
-- 'Fresh' compares pairs within each individual epoch only. Only direct tables
-- (no action_profile/selector implementation) are constrained; profile/selector
-- tables remain the unconstrained per-apply over-approximation (Slice 3).
mkConsistency :: ActionLifetime -> (String -> Either String Bool) -> [StepObs 'S] -> Either String SymBool
mkConsistency lifetime isDirect obs = symAnd <$> traverse pairConstraint (witnessPairs lifetime obs)
  where
    pairConstraint (wi, wj)
      | awTable wi /= awTable wj = Right (con True)
      | otherwise = do
          direct <- isDirect (awTable wi)
          pure $ if direct
            then listEq valueEq (awKey wi) (awKey wj) `symImplies` entryEq wi wj
            else con True

    entryEq a b = (awHit a .== awHit b)
              .&& (awWhich a .== awWhich b)
              .&& assocEq (listEq valueEq) (awData a) (awData b)

-- | The witness pairs the consistency constraint ranges over: every pair within
-- each lifetime bucket ('witnessBuckets' — 'Fixed' one bucket over the trace,
-- 'Fresh' one per epoch).
witnessPairs :: ActionLifetime -> [StepObs 'S] -> [(ApplyWitness 'S, ApplyWitness 'S)]
witnessPairs lifetime obs = concatMap (allPairs . snd) (witnessBuckets lifetime obs)
  where
    allPairs ws = [(wi, wj) | (wi : rest) <- tails ws, wj <- rest]

--------------------------------------------------------------------------------
-- Safety: G p (Fig 2)
--------------------------------------------------------------------------------

-- | Safety @G p@ (Fig 2) as a per-@k@ 'KQueries' builder. BASE: some reachable
-- prefix epoch violates @p@. STEP: a well-formed fresh state, @p@ held for @k@
-- steps along a simple path, violates at @k+1@. The error gate folds reachable
-- interpreter faults AND reachable body-evaluation errors over the BASE horizon.
invariantQueries
  :: Bool -> CarrierMap -> BuiltTrace -> BuiltTrace
  -> (Int -> SymBool) -> (Int -> SymBool) -> (Int -> StateProjection) -> (Int -> Bool)
  -> (Int -> Int -> Model -> Either String Counterexample)
  -> SafetyBody -> Int -> KQueries
invariantQueries indProof carriers baseT stepT consBaseAt consStepAt projAt availAt mkCexAt body = \k ->
  let proj   = projAt k
      consB  = consBaseAt k
      consS  = consStepAt k
      pFals i    = let (v, e) = btBodyAt baseT body i in symNot v .&& symNot e
      pTrue i    = let (v, e) = btBodyAt stepT body i in v .&& symNot e
      pRefuted i = let (v, e) = btBodyAt stepT body i in symNot v .|| e
      reachB i   = andAll [btTakenAt baseT j | j <- [0 .. i]]
      base = consB .&& orAll [ reachB i .&& pFals i | i <- [0 .. k - 1] ]
      reachErr i = andAll [btTakenAt baseT j | j <- [0 .. i - 1]]
      bodyErr i  = snd (btBodyAt baseT body i)
      errAt i    = reachErr i .&& (btBadAt baseT i .|| bodyErr i)
      err = orAll [ errAt i | i <- [0 .. k] ]
      wf     = wfAt carriers stepT 0
      taken  = andAll [btTakenAt stepT i | i <- [0 .. k]]
      assume = andAll [pTrue i | i <- [0 .. k - 1]]
      refute = pRefuted k
      sp     = andAll [ symNot (jointEq proj stepT i j) | i <- [0 .. k], j <- [i + 1 .. k] ]
      step   = wf .&& taken .&& assume .&& refute .&& sp .&& consS
  in KQueries
       { kqAvailable     = availAt k
       , kqBase          = base
       , kqErr           = err
       , kqStep          = if indProof then Just step else Nothing
       , kqLocate        = \model -> firstViolation model [ (i, reachB i .&& pFals i) | i <- [0 .. k - 1] ]
       , kqCex           = mkCexAt (k + 1)
       , kqDescribeFault = describeFault baseT (bodyAtoms body) [ (i, errAt i) | i <- [0 .. k] ]
       }

--------------------------------------------------------------------------------
-- Liveness-to-safety: F p / G F p (Fig 3)
--------------------------------------------------------------------------------

-- | Liveness-to-safety @F p@ \/ @G F p@ (Fig 3) as a per-@k@ 'KQueries' builder.
-- The L2S monitor (guessed save point, @live@ accumulator, @shadow@ freeze) is
-- rebuilt per @k@ since the simple-path projection is per-@k@; the error gate
-- folds reachable interpreter faults AND reachable body-evaluation errors over
-- the BASE horizon.
livenessQueries
  :: Bool -> BuiltTrace -> BuiltTrace -> Union (Either Error (JointState 'S))
  -> (Int -> SymBool) -> (Int -> SymBool) -> (Int -> StateProjection) -> (Int -> Bool)
  -> (Int -> Int -> Model -> Either String Counterexample)
  -> LivenessKind -> SafetyBody -> Int -> KQueries
livenessQueries indProof baseT stepT shadowU consBaseAt consStepAt projAt availAt mkCexAt kind body = \k ->
  let consB = consBaseAt k
      consS = consStepAt k
      closed a b = jointClosed (projAt k) a b
      resetAtSave = case kind of Eventually -> False; Recurrence -> True
      pHeld t i   = let (v, e) = btBodyAt t body i in v .&& symNot e

      -- per-index (bad, augmented-state) over a length-@n@ prefix.
      monitor ns t n s0 l0 sh0 = go 0 s0 l0 sh0 []
        where
          go i saved live shadow acc =
            let s       = btPreAt t i
                bad     = saved .&& symNot live .&& closed s shadow
                augHere = (s, saved, live, shadow)
            in if i >= n
                 then reverse ((bad, augHere) : acc)
                 else
                   let doSave    = ssym (toIdent (ns ++ ".save." ++ show i)) :: SymBool
                       firstSave = doSave .&& symNot saved
                       saved'    = saved .|| doSave
                       shadow'   = mrgIf firstSave s shadow
                       liveBase  = if resetAtSave then symIte firstSave (con False) live else live
                       live'     = liveBase .|| pHeld t i
                   in go (i + 1) saved' live' shadow' ((bad, augHere) : acc)

      augEq (s1, sv1, lv1, sh1) (s2, sv2, lv2, sh2) =
        closed s1 s2 .&& (sv1 .== sv2) .&& (lv1 .== lv2) .&& closed sh1 sh2

      baseEntries = monitor "l2s.base" baseT k (con False) (con False) (btPreAt baseT 0)
      reachable i = andAll [btTakenAt baseT j | j <- [0 .. i - 1]]
      base = consB .&& orAll [ reachable i .&& bad | (i, (bad, _)) <- zip [0 ..] baseEntries ]

      bodyErr i = snd (btBodyAt baseT body i)
      errAt i   = reachable i .&& (btBadAt baseT i .|| bodyErr i)
      err = orAll [ errAt i | i <- [0 .. k] ]

      saved0  = ssym (toIdent "l2s.step.saved0") :: SymBool
      live0   = ssym (toIdent "l2s.step.live0")  :: SymBool
      stepEntries = monitor "l2s.step" stepT (k + 1) saved0 live0 shadowU
      taken   = andAll [btTakenAt stepT i | i <- [0 .. k]]
      assume  = andAll [symNot bad | (bad, _) <- take (k + 1) stepEntries]
      refute  = fst (stepEntries !! (k + 1))
      aug     = map snd stepEntries
      sp      = andAll [ symNot (augEq (aug !! i) (aug !! j))
                       | i <- [0 .. k + 1], j <- [i + 1 .. k + 1] ]
      step    = taken .&& assume .&& refute .&& sp .&& consS
  in KQueries
       { kqAvailable     = availAt k
       , kqBase          = base
       , kqErr           = err
       , kqStep          = if indProof then Just step else Nothing
       , kqLocate        = \model -> firstViolation model [ (i, reachable i .&& bad) | (i, (bad, _)) <- zip [0 ..] baseEntries ]
       , kqCex           = mkCexAt (k + 1)
       , kqDescribeFault = describeFault baseT (bodyAtoms body) [ (i, errAt i) | i <- [0 .. k] ]
       }

--------------------------------------------------------------------------------
-- Full LTL: GBA product (Fig 4)
--------------------------------------------------------------------------------

-- | Full LTL via the GBA product (Fig 4) as a per-@k@ 'KQueries' builder. The
-- one-hot automaton location, degeneralized acceptance, and L2S lasso are rebuilt
-- per @k@ (the simple-path projection is per-@k@). The eager full-depth atom-gate
-- is gone: reachable atom-evaluation errors AND interpreter faults fold into the
-- per-@k@ 'kqErr' over the BASE horizon. The caller ('verifyLTL') handles the
-- vacuous @null gbaInit@ case (property holds on all runs) before deepening.
automatonQueries
  :: Bool -> BuiltTrace -> BuiltTrace -> Union (Either Error (JointState 'S))
  -> (Int -> SymBool) -> (Int -> SymBool) -> (Int -> StateProjection) -> (Int -> Bool)
  -> (Int -> Int -> Model -> Either String Counterexample)
  -> LTL E -> Int -> KQueries
automatonQueries indProof baseT stepT shadowU consBaseAt consStepAt projAt availAt mkCexAt formula = \k ->
  let consB = consBaseAt k
      consS = consStepAt k
      gba = ltlNegationGba formula
      n   = gbaStateCount gba
      m   = length (gbaAccept gba)
      closed a b = jointClosed (projAt k) a b

      guardWith t i a =
        andAll [ if pol then v else symNot v
               | Lit pol atom <- gbaLabel gba !! a, let (v, _) = btAtomAt t atom i ]
      exactlyOne xs =
        orAll [ andAll [ if i == j then x else symNot x | (j, x) <- zip [0 :: Int ..] xs ]
              | (i, _) <- zip [0 :: Int ..] xs ]
      inClass cls qi = orAll [qi !! a | a <- cls]
      autStep t i qi qj =
        orAll [ (qi !! a) .&& guardWith t i a .&& orAll [qj !! b | b <- gbaTrans gba !! a]
              | a <- [0 .. n - 1] ]
      qvec ns i = [ ssym (toIdent (ns ++ ".q." ++ show i ++ "." ++ show a)) :: SymBool
                  | a <- [0 .. n - 1] ]

      augEq (s1, q1, sv1, se1, ss1, sq1) (s2, q2, sv2, se2, ss2, sq2) =
        closed s1 s2
          .&& andAll [a .== b | (a, b) <- zip q1 q2]
          .&& (sv1 .== sv2)
          .&& andAll [a .== b | (a, b) <- zip se1 se2]
          .&& closed ss1 ss2
          .&& andAll [a .== b | (a, b) <- zip sq1 sq2]

      -- per-index (bad, augmented-state) over a length-@nLen@ prefix.
      productRun ns t nLen qs applyInit s0 sn0 ss0 sq0 =
        go 0 (if applyInit then orAll [(qs !! 0) !! a | a <- gbaInit gba] else con True)
             s0 sn0 ss0 sq0 []
        where
          go i valid saved seen shadowS shadowQ acc =
            let qi        = qs !! i
                s         = btPreAt t i
                validHere = valid .&& exactlyOne qi
                loopClosed =
                  closed s shadowS
                    .&& andAll [(qi !! a) .== (shadowQ !! a) | a <- [0 .. n - 1]]
                bad   = validHere .&& saved .&& loopClosed .&& andAll seen
                entry = (bad, (s, qi, saved, seen, shadowS, shadowQ))
            in if i >= nLen
                 then reverse (entry : acc)
                 else
                   let doSave    = ssym (toIdent (ns ++ ".save." ++ show i)) :: SymBool
                       firstSave = doSave .&& symNot saved
                       saved'    = saved .|| doSave
                       shadowS'  = mrgIf firstSave s shadowS
                       shadowQ'  = [symIte firstSave (qi !! a) (shadowQ !! a) | a <- [0 .. n - 1]]
                       seen'     = [ symIte firstSave (con False) (seen !! j) .|| inClass (gbaAccept gba !! j) qi
                                   | j <- [0 .. m - 1] ]
                   in go (i + 1) (validHere .&& autStep t i qi (qs !! (i + 1)))
                         saved' seen' shadowS' shadowQ' (entry : acc)

      baseNs  = "aut.base"
      baseQs  = [qvec baseNs i | i <- [0 .. k]]
      baseEntries = productRun baseNs baseT k baseQs True (con False)
                      (replicate m (con False)) (btPreAt baseT 0) (replicate n (con False))
      reachable i = andAll [btTakenAt baseT j | j <- [0 .. i - 1]]
      base = consB .&& orAll [ reachable i .&& bad | (i, (bad, _)) <- zip [0 ..] baseEntries ]

      atomErr i = orAll [ snd (btAtomAt baseT atom i) | atom <- formulaAtoms formula ]
      errAt i   = reachable i .&& (btBadAt baseT i .|| atomErr i)
      err = orAll [ errAt i | i <- [0 .. k] ]

      stepNs   = "aut.step"
      stepQs   = [qvec stepNs i | i <- [0 .. k + 1]]
      saved0   = ssym (toIdent (stepNs ++ ".saved0")) :: SymBool
      seen0    = [ssym (toIdent (stepNs ++ ".seen0." ++ show j)) :: SymBool | j <- [0 .. m - 1]]
      shadowQ0 = [ssym (toIdent (stepNs ++ ".shadowq0." ++ show a)) :: SymBool | a <- [0 .. n - 1]]
      stepEntries = productRun stepNs stepT (k + 1) stepQs False saved0 seen0 shadowU shadowQ0
      taken    = andAll [btTakenAt stepT i | i <- [0 .. k]]
      assume   = andAll [symNot bad | (bad, _) <- take (k + 1) stepEntries]
      refute   = fst (stepEntries !! (k + 1))
      aug      = map snd stepEntries
      sp       = andAll [ symNot (augEq (aug !! i) (aug !! j))
                        | i <- [0 .. k + 1], j <- [i + 1 .. k + 1] ]
      step     = exactlyOne shadowQ0 .&& taken .&& assume .&& refute .&& sp .&& consS
  in KQueries
       { kqAvailable     = availAt k
       , kqBase          = base
       , kqErr           = err
       , kqStep          = if indProof then Just step else Nothing
       , kqLocate        = \model -> firstViolation model [ (i, reachable i .&& bad) | (i, (bad, _)) <- zip [0 ..] baseEntries ]
       , kqCex           = mkCexAt (k + 1)
       , kqDescribeFault = describeFault baseT (formulaAtoms formula) [ (i, errAt i) | i <- [0 .. k] ]
       }
