{-# LANGUAGE ScopedTypeVariables #-}

-- | §18.2 instance-graph evaluator.
--
-- Walks the instantiation structure from @main@, assigning every
-- control/parser/extern instance a §18.3 fully-qualified name ('FQN') and a
-- fresh 'ObjectId'. The verified naming scheme (see
-- @.plans/section-18-evaluation-plan.md@ §9.8):
--
--   * packages are __transparent__ — they contribute no FQN component (not the
--     outermost @main@, not nested packages, not even a bound package instance);
--   * a control/parser passed as a package argument roots a new FQN at its
--     __type name__;
--   * instances created deeper take their __bound name__ (in-block @T() x@) or
--     their formal constructor-__parameter name__ (inline ctor argument).
--
-- The evaluator runs purely on Core: packages are first-class 'D.Package' decls,
-- so a 'D.DInstance' whose head is a package resolves to a transparent node.
module Elaborate.InstanceGraph
  ( InstKind(..)
  , InstanceNode(..)
  , InstanceGraph(..)
  , evalInstanceGraph
  ) where

import           Control.Monad (zipWithM_)
import           Control.Monad.State.Strict (StateT, runStateT, get, put, lift)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import           Data.Set (Set)
import qualified Data.Set as Set
import           Data.Maybe (mapMaybe)

import           Surface.Ast (Name, Location)
import           Foundation.Type (TArg)
import           Data.Void (Void)
import           Runtime.Object (ObjectId(..))
import qualified Core as C
import           Core
  ( FQN(..), renderFQN, Program(..), Decl(..), Control(..), ParserDef(..), Package(..)
  , Instance(..), CParam(..), StageNode(..), CPName(..) )

-- | The kind of a graph node. Packages are transparent and never become nodes.
data InstKind = IKControl | IKParser | IKExtern
  deriving (Eq, Show)

-- | One instance in the graph: its fully-qualified name and object identity,
-- plus the resolved instantiation (type head, ground type args, constructor
-- args). Child /instances/ are their own nodes; 'inCtorArgs' is retained for
-- later passes (extern ctor values, per-instance schema derivation).
data InstanceNode x = InstanceNode
  { inFQN        :: !FQN
    -- ^ identity FQN (binder path): 'igNodes' key, 'ObjectId' anchor, decl
    -- naming and 'substRefs' prefix.
  , inControlFQN :: !FQN
    -- ^ control-plane FQN (@name path): the control-plane addressing and
    -- collision domain, distinct from the identity path.
  , inObjectId :: !ObjectId
  , inKind     :: !InstKind
  , inTypeHead :: !Name
  , inTypeArgs :: ![TArg Void]
  , inCtorArgs :: ![C.Expr x]
  , inInit     :: ![Decl x]
    -- ^ abstract-method implementations from the instance's object initializer
    -- (empty when absent); carried so the evaluator can invoke them.
  , inLoc      :: !Location
  }

-- | The §18.2 result: every instance keyed by its 'FQN', plus the pipeline
-- structure (a 'StageNode' tree the arch driver interprets).
data InstanceGraph x = InstanceGraph
  { igNodes  :: !(Map FQN (InstanceNode x))
  , igStages :: ![StageNode]
  , igObjects :: !(Map Name ObjectId)
    -- ^ canonical 'ObjectId' per top-level source instance name (the 'Shared'
    -- tier of the runtime object binding): allocated once by the pre-pass, so a
    -- top-level instance referenced from several places has ONE identity.
  }

-- | Walk state: accumulated nodes (keyed by FQN) and the next fresh 'ObjectId'.
type Walk x = StateT (Map FQN (InstanceNode x), Int) (Either String)

-- | The descending position in the instance tree: the two parallel name paths
-- (identity binder path and control-plane @name path) and the cycle frontier
-- (type heads currently expanding). Bundled into one value so the identity and
-- control paths cannot be transposed at a call site.
data Frame = Frame
  { frIdentity :: ![Name]      -- ^ binder path -> 'inFQN'
  , frControl  :: ![Name]      -- ^ @name path  -> 'inControlFQN'
  , frOnPath   :: !(Set Name)  -- ^ type heads currently expanding (cycle guard)
  }

evalInstanceGraph :: forall x. Program x -> Either String (InstanceGraph x)
evalInstanceGraph (Program _ _ decls) = do
    mainI <- maybe (Left "InstanceGraph: program has no 'main' instantiation") Right
               (Map.lookup "main" insts)
    -- Pre-pass: one canonical 'ObjectId' per top-level source instance (the
    -- Shared tier). Allocated BEFORE the walk so a top-level instance referenced
    -- from several arg positions reuses ONE identity; the walk's fresh counter
    -- starts past these so block-local (generative) nodes never collide.
    let topLevelObjects = Map.fromList (zip (Map.keys insts) (map ObjectId [0 ..]))
    (_, (nodes, _)) <- runStateT
                         (mapM_ (walkPkgArg topLevelObjects (Frame [] [] Set.empty)) (instArgs mainI))
                         (Map.empty, Map.size insts)
    assertCanonicalObjects topLevelObjects nodes
    pure (InstanceGraph nodes (mapMaybe stageOf (instArgs mainI)) topLevelObjects)
  where
    controls = Map.fromList [ (ctrlName c, c) | DControl c  <- decls ]
    parsers  = Map.fromList [ (prsName p, p)  | DParser  p  <- decls ]
    packages = Map.fromList [ (pkgName k, k)  | DPackage k  <- decls ]
    insts    = Map.fromList [ (instName i, i) | DInstance i <- decls ]

    -- An instance-valued expression -> (source instance name if named, type
    -- head, ground type args, ctor args, inits, loc). 'EInstance' resolves
    -- through the named top-level instances and carries its name (so the walk
    -- can reuse its canonical id); an inline 'EConstruct' is nameless.
    resolveExpr :: C.Expr x -> Maybe (Maybe Name, Name, [TArg Void], [C.Expr x], [Decl x], Location)
    resolveExpr e = case C.eNode e of
      C.EConstruct th targs args -> Just (Nothing, th, targs, args, [], C.exprLoc e)
      C.EInstance n              -> case Map.lookup n insts of
        Just i  -> Just (Just n, instTypeHead i, instTypeArgs i, instArgs i, instInit i, instLoc i)
        Nothing -> error ("instance graph: reference to undefined top-level instance '" ++ n ++ "'")
      _                          -> Nothing

    fresh :: Walk x ObjectId
    fresh = do (m, n) <- get; put (m, n + 1); pure (ObjectId n)

    -- The id for a resolved instance: a named top-level instance reuses its
    -- canonical pre-pass id (no re-allocation); an inline construct mints fresh.
    -- A named instance missing from the canonical map is a loud invariant
    -- violation, never a silent fresh allocation.
    idFor :: Map Name ObjectId -> Maybe Name -> Walk x ObjectId
    idFor _    Nothing  = fresh
    idFor tlos (Just n) = case Map.lookup n tlos of
      Just oid -> pure oid
      Nothing  -> lift (Left ("instance graph: named top-level instance '" ++ n
                              ++ "' has no canonical object id (pre-pass missed it)"))

    -- Identity uniqueness (no silent overwrite): every node's identity FQN is
    -- unique. Binders are unique by construction (declared locals are
    -- name-checked; synthetic direct-invocation binders are per-site fresh), so
    -- a collision is a synthesis bug, not a program error — fail loud.
    record :: InstanceNode x -> Walk x ()
    record node = do
      (m, n) <- get
      case Map.lookup (inFQN node) m of
        Just _  -> lift (Left ("instance graph: duplicate identity FQN '"
                               ++ renderFQN (inFQN node) ++ "' (binder synthesis bug)"))
        Nothing -> put (Map.insert (inFQN node) node m, n)

    -- Advance into type head 'th': push it onto the cycle frontier, or fail
    -- loud if it is already expanding on this path (an instantiation cycle).
    -- Newly reachable via direct invocation: a control's apply body can
    -- instantiate-and-apply its own type.
    enter :: Name -> Frame -> Walk x Frame
    enter th fr
      | th `Set.member` frOnPath fr =
          lift (Left ("instance graph: recursive instantiation through '" ++ th
                      ++ "' (cycle: " ++ show (Set.toList (frOnPath fr)) ++ ")"))
      | otherwise = pure fr { frOnPath = Set.insert th (frOnPath fr) }

    -- Register an instance (with its already-decided id) at frame 'fr' and
    -- recurse. 'fr' already carries this node's identity/control paths; 'enter'
    -- advances the cycle frontier before descending so children inherit it.
    register :: Map Name ObjectId -> Frame -> ObjectId -> Name -> [TArg Void] -> [C.Expr x] -> [Decl x] -> Location -> Walk x ()
    register tlos fr oid th targs args inits loc =
      let node k = InstanceNode (FQN (frIdentity fr)) (FQN (frControl fr)) oid k th targs args inits loc
      in case (Map.lookup th controls, Map.lookup th parsers) of
        (Just c, _) -> do
          fr' <- enter th fr
          record (node IKControl)
          mapM_ (inBlock tlos fr') (ctrlLocals c)
          zipWithM_ (ctorArg tlos fr') (ctrlCtorParams c) args
        (_, Just p) -> do
          fr' <- enter th fr
          record (node IKParser)
          mapM_ (inBlock tlos fr') (prsLocals p)
          zipWithM_ (ctorArg tlos fr') (prsCtorParams p) args
        _           ->
          record (node IKExtern)   -- extern leaf: no descent

    inBlock :: Map Name ObjectId -> Frame -> Decl x -> Walk x ()
    inBlock tlos fr (DInstance i) = do
      oid <- fresh                                    -- block-local: generative
      let cp  = instCPName i
          fr' = fr { frIdentity = frIdentity fr ++ [instName i]
                   , frControl  = if cpnAbsolute cp then [cpnName cp]
                                  else frControl fr ++ [cpnName cp] }
      register tlos fr' oid (instTypeHead i) (instTypeArgs i) (instArgs i) (instInit i) (instLoc i)
    inBlock _ _ _ = pure ()

    ctorArg :: Map Name ObjectId -> Frame -> CParam -> C.Expr x -> Walk x ()
    ctorArg tlos fr param arg = case resolveExpr arg of
      Just (mname, th, targs, cargs, inits, loc) -> do
        oid <- idFor tlos mname
        let fr' = fr { frIdentity = frIdentity fr ++ [cpName param]
                     , frControl  = frControl fr ++ [cpName param] }
        register tlos fr' oid th targs cargs inits loc
      Nothing                             -> pure ()    -- a value ctor arg (e.g. a register size)

    -- An argument to a package: packages are transparent (no component on
    -- either path); a control/parser/extern argument roots both paths at its
    -- type name.
    walkPkgArg :: Map Name ObjectId -> Frame -> C.Expr x -> Walk x ()
    walkPkgArg tlos fr arg = case resolveExpr arg of
      Nothing -> pure ()
      Just (mname, th, targs, args, inits, loc)
        | Map.member th packages -> mapM_ (walkPkgArg tlos fr) args
        | otherwise              -> do
            oid <- idFor tlos mname
            let fr' = fr { frIdentity = frIdentity fr ++ [th]
                         , frControl  = frControl fr ++ [th] }
            register tlos fr' oid th targs args inits loc

    -- Canonical-identity invariant (fault 2, no silent fallback): no source
    -- instance name maps to two distinct identities. With 'idFor' reusing the
    -- pre-pass id this holds by construction; the check fails loud otherwise.
    assertCanonicalObjects :: Map Name ObjectId -> Map FQN (InstanceNode x) -> Either String ()
    assertCanonicalObjects tlos nodes =
      let byId = Map.fromListWith (++) [ (oid, [n]) | (n, oid) <- Map.toList tlos ]
          clashes = [ ns | ns@(_:_:_) <- Map.elems byId ]
      in if null clashes
           then Right ()
           else Left ("instance graph: canonical object identity violated — distinct top-level "
                      ++ "instances share an ObjectId: " ++ show clashes
                      ++ " (nodes: " ++ show (Map.size nodes) ++ ")")

    -- The pipeline scheduling structure (packages retained as transparent nodes,
    -- control/parser leaves carry their apply params; extern instances are
    -- retained as non-invokable leaves so positional structure is preserved).
    stageOf :: C.Expr x -> Maybe StageNode
    stageOf arg = do
      (_, th, _, args, _, loc) <- resolveExpr arg
      if Map.member th packages
        then Just (StagePackage loc (mapMaybe stageOf args))
        else case (Map.lookup th controls, Map.lookup th parsers) of
               (Just c, _) -> Just (StageBlock (ctrlLoc c) (FQN [th]) (ctrlParams c))
               (_, Just p) -> Just (StageBlock (prsLoc p) (FQN [th]) (prsParams p))
               _           -> Just (StageExtern loc (FQN [th]))
