{-# LANGUAGE GHC2024 #-}

module Eval.Bind
  ( BindOps(..)
  , BoundScope(..)
  , installScope
  , bindProgram
  , bindDecl
  , declTopName
  ) where

import Data.Maybe (isNothing)

import qualified Core as C
import qualified Core as D
import qualified Core as S
import Surface.Ast (Location)
import Runtime.Env
  ( Callable, EvalCStep, EvalContext(..), EvalI, TableDenotation(..), TableShape(..)
  , ecStatic, scCallables, scTables )
import Runtime.Monad (StepLabel(..), traceNodeLabeled)
import Runtime.Type (ExprTy(..), ValType)
import Runtime.Value (Value)

data BindOps x mode = BindOps
  { boCallee :: BoundScope mode -> ExprTy -> [D.CParam] -> [D.Decl x] -> S.Block x
              -> Callable mode
  , boParserCallee :: BoundScope mode -> [(String, D.Decl x)] -> [D.CParam]
                   -> D.ParserDef x -> Callable mode
  , boApplyTable :: [(String, D.Decl x)] -> D.Table x -> String
                 -> EvalI mode (Value mode)
  }

-- | The two denotation maps the binding pass produces: value callables
-- (functions/actions/controls/parsers) and control-local table applies. They
-- are bundled so the static-scope reinstatement — which captures the defining
-- scope and reinstalls it when a callee runs — carries both with one knot.
data BoundScope mode = BoundScope
  { bsCallables :: [(String, Callable mode)]
  , bsTables    :: [(String, TableDenotation mode)]
  }

instance Semigroup (BoundScope mode) where
  BoundScope c1 t1 <> BoundScope c2 t2 = BoundScope (c1 <> c2) (t1 <> t2)

instance Monoid (BoundScope mode) where
  mempty = BoundScope [] []

-- | Reinstall a defining scope's denotations (callables + control-local tables)
-- into the evaluation context — the static-scoping step shared by 'mkCallee' and
-- 'mkParserCallee'. A callee sees exactly the names visible where it was defined.
installScope :: BoundScope mode
             -> EvalContext mode -> EvalContext mode
installScope (BoundScope cs ts) ctx =
  ctx { ecStatic = (ecStatic ctx) { scCallables = cs, scTables = ts } }

-- | Phase-1 static binding: turn a (monomorphized) program's runtime
-- declarations into the @x@-erased denotation maps ('scCallables' + 'scTables').
-- Every control/parser instance is already specialized and FQN-named (see
-- 'Elaborate.Monomorphize'), so binding is FLAT: each control/parser/action/
-- function binds directly by its FQN (or bare, for shared top-level functions/
-- actions) and each FQN-named table binds to its apply closure. All
-- cross-references are pre-resolved FQN strings, so the 'BoundScope' is knot-tied
-- only so every callable can see every other (no nested static scoping).
bindProgram :: forall x mode. EvalCStep mode => BindOps x mode -> D.Program x -> BoundScope mode
bindProgram ops (D.Program _ _ decls) =
  let declsByName :: [(String, D.Decl x)]
      declsByName = [ (nm, d) | d <- decls, Just nm <- [declTopName d] ]

      global :: BoundScope mode
      global = foldMap (bindDecl ops global declsByName) decls
  in global

declTopName :: D.Decl x -> Maybe String
declTopName = \case
  D.DFunction f -> Just (D.fnName f)
  D.DAction   a -> Just (D.actName a)
  D.DControl  c -> Just (D.ctrlName c)
  D.DParser   p -> Just (D.prsName p)
  D.DInstance i -> Just (D.instName i)
  D.DTable    t -> Just (D.tblName t)
  _             -> Nothing

-- | Bind one declaration into the 'BoundScope'. @scope@ is the (knot-tied)
-- defining scope the resulting closures reinstate when run; @byName@ resolves an
-- instance's type head to its control/parser definition and a table's actions to
-- their declarations (top-level plus the enclosing control's locals).
bindDecl :: forall x mode. EvalCStep mode
         => BindOps x mode
         -> BoundScope mode              -- ^ defining scope to reinstate
         -> [(String, D.Decl x)]                  -- ^ decls by name (locals ++ top-level)
         -> D.Decl x
         -> BoundScope mode
bindDecl ops scope _ (D.DFunction f) =
  BoundScope [ (D.fnName f, boCallee ops scope (D.fnReturn f) (D.fnParams f) [] (D.fnBody f)) ] []
bindDecl ops scope _ (D.DAction a) =
  BoundScope [ (D.actName a, traced (StepAction (D.actName a)) (D.actLoc a)
                  (boCallee ops scope TVoid (D.actParams a) [] (D.actBody a))) ] []
bindDecl ops scope _ (D.DControl c) =
  BoundScope [ (D.ctrlName c, traced (StepControl (D.ctrlName c)) (D.ctrlLoc c)
                  (boCallee ops scope TVoid (D.ctrlParams c)
                    (D.ctrlLocals c) (D.ctrlApply c))) ] []
bindDecl ops scope byName (D.DParser p) =
  BoundScope [ (D.prsName p, traced (StepControl (D.prsName p)) (D.prsLoc p)
                  (boParserCallee ops scope byName (D.prsParams p) p)) ] []
bindDecl ops _ byName (D.DTable t) =
  let shape = TableShape
        { tsKeys    = [ (D.tkMatchKind k, exprVT (D.tkExpr k)) | k <- D.tblKeys t ]
        , tsKeyNames = [ keyName k | k <- D.tblKeys t ]
        , tsActions = [ (D.refName (D.arName ar), dataParams (D.refName (D.arName ar))) | ar <- D.tblActions t ]
        , tsInstallable = map not (D.tblActionDefaultOnly t)
        , tsSize    = D.tblSize t
        , tsLpw     = D.tblLargestPriorityWins t
        , tsImpl    = case D.tblImplementation t of
            Just (D.ImplActionProfile p)  -> implPool (D.refName p) 0
            Just (D.ImplActionSelector s) -> implPool (D.refName s) 1
            Nothing                       -> Nothing
        }
      dataParams n = [ ctVT (D.cpType p) | Just (D.DAction a) <- [lookup n byName]
                                  , p <- D.actParams a, isNothing (D.cpDir p) ]
      keyName k = case D.tkControlPlaneName k of
        Just n  -> Just n
        Nothing -> keyPath (D.tkExpr k)
      -- The source dotted-path of a key expression (e.g. @hdr.ipv4.dstAddr@), the
      -- name a control-plane entry references the column by when no @name@
      -- annotation is present. 'Nothing' for non-field expressions (stack
      -- subscripts, slices) — the control-plane key resolver fails loud on those
      -- rather than mis-aligning a column.
      keyPath e = case C.eNode e of
        C.EName (C.BVar n)   -> Just n
        C.EName (C.BConst n) -> Just n
        C.EField b f         -> (\p -> p ++ "." ++ f) <$> keyPath b
        _                    -> Nothing
      implPool impl argIdx
        | Just (D.DInstance inst) <- lookup impl byName
        , let args = D.instArgs inst
        , argIdx < length args
        , Just n <- implConstInt (args !! argIdx)
        , n > 0     = Just (impl, fromIntegral n)
        | otherwise = Nothing
      implConstInt e = case C.eNode e of
        C.ELit (C.LInt n) -> Just n
        C.ECoerce inner   -> implConstInt inner
        _                 -> Nothing
  in BoundScope [] [ (D.tblName t, TableDenotation shape (\siteId -> boApplyTable ops byName t siteId)) ]
bindDecl _ _ _ _ = mempty

-- | Wrap a bound callable so each invocation emits one labelled trace node at the
-- declaration's source location. Identity in symbolic mode ('mkTraceNode' is a
-- no-op for @'S@), so the verifier's symbolic runs are unaffected.
traced :: forall mode. EvalCStep mode => StepLabel -> Location -> Callable mode -> Callable mode
traced lbl loc callee args = traceNodeLabeled (Just lbl) (Just loc) (callee args)

ctVT :: ExprTy -> ValType
ctVT (TVal t) = t
ctVT et       = error ("Eval: expected a value type, got: " ++ show et)

exprVT :: C.Expr x -> ValType
exprVT = ctVT . C.exprType
