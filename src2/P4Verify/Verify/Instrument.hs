{-# LANGUAGE GHC2024 #-}

-- | Surface-AST instrumentation for the verification pipeline: insert the
-- snapshot 'P4.Store' statements a 'Verify.Spec.Atom' plan induces, the hit
-- sentinels a 'Verify.Spec.collectHits' set induces, and resolve bare
-- @\@start@\/@\@end@ boundary atoms against the @main@ instantiation. The pass
-- is pure surface→surface: the instrumented program runs through the normal
-- elaborator, so the injected 'P4.Store' expressions are elaborated and typed
-- for free.
module Verify.Instrument
  ( instrumentProgram
  , instrumentBoundaries
  , resolveBoundaries
  ) where

import Data.Generics (everywhere, listify, mkT)
import Data.List (nub)
import Data.Maybe (listToMaybe)
import Text.Megaparsec.Pos (initialPos)

import qualified Surface.Ast as P4
import Surface.Ast (locVal)
import Verify.Spec (Atom, Loc(..), genHitName, genSnapName, getLocName)

type HitName = String

-- | The declaration sorts a location\/hit name can resolve to. Drives the
-- begin\/end body-wrap pass (control\/action\/function) versus the table
-- apply-site pass.
data DeclKind = KControl | KAction | KFunction | KParser | KTable
  deriving Eq

-- | Insert snapshot stores for 'Atom' captures (begin\/end of the named
-- control\/action\/function) and hit sentinels (begin-of-body for
-- control\/action\/function; apply-site for tables). Fails loud (@Left@) on a
-- hit name that resolves to no instrumentable declaration and on an 'Atom'
-- location that resolves to no instrumentable body: dropping such an obligation
-- would silently fake the snapshot\/sentinel and let a property observe a stale
-- or absent value instead of receiving a diagnostic.
instrumentProgram :: P4.Program -> [Atom] -> [HitName] -> Either String P4.Program
instrumentProgram prog atoms hits =
  let kinds = declKinds prog
      kindOf n = lookup n kinds
      bodyKinds = [Just KControl, Just KAction, Just KFunction]
      -- An 'Atom' is a begin\/end body capture: it is placeable iff its location
      -- is a 'Begin'\/'End' onto a control\/action\/function definition.
      placeable = \case
        Begin inner -> (getLocName inner >>= kindOf) `elem` bodyKinds
        End inner   -> (getLocName inner >>= kindOf) `elem` bodyKinds
        _           -> False
      unresolvedHits =
        [ h | h <- hits, kindOf h `notElem` (Just KTable : bodyKinds) ]
      unplacedAtoms =
        [ (i, l) | (i, _, l) <- atoms, not (placeable l) ]
      bodyHits  = [ h | h <- hits, kindOf h `elem` bodyKinds ]
      tableHits = [ h | h <- hits, kindOf h == Just KTable ]
  in case (unresolvedHits, unplacedAtoms) of
       (h : _, _) ->
         Left ("instrumentProgram: hit target " ++ show h
               ++ " resolves to no instrumentable control/action/function/table")
       (_, (i, l) : _) ->
         Left ("instrumentProgram: atom #" ++ show i ++ " location " ++ show l
               ++ " resolves to no instrumentable control/action/function body")
       ([], []) ->
         Right
           ( everywhere (mkT (instrumentDecl atoms bodyHits))
           . everywhere (mkT (wrapApplyStmt tableHits))
           $ prog )

-- | Body-wrap pass: control\/action\/function. The begin stores carry the
-- 'Begin'-located captures plus any begin-of-body hit sentinel for this name;
-- the end stores carry the 'End'-located captures.
instrumentDecl :: [Atom] -> [HitName] -> P4.Declaration -> P4.Declaration
instrumentDecl atoms bodyHits = \case
  P4.ControlDeclaration t@(P4.ControlTypeDeclaration _ n _ _) cps locals (P4.BlockStatement as body) ->
    P4.ControlDeclaration t cps locals (P4.BlockStatement as (wrap n body))
  P4.ActionDeclaration as n ps (P4.BlockStatement bas body) ->
    P4.ActionDeclaration as n ps (P4.BlockStatement bas (wrap n body))
  P4.FunctionDeclaration as ret n tps ps (P4.BlockStatement bas body) ->
    P4.FunctionDeclaration as ret n tps ps (P4.BlockStatement bas (wrap n body))
  d -> d
  where
    wrap n body = beginStores n ++ body ++ endStores n
    beginStores n =
      [ storeDecl (genSnapName i) e | (i, e, l) <- atoms, isBegin l, getLocName l == Just n ]
        ++ [ storeDecl (genHitName h) trueLit | h <- bodyHits, h == n ]
    endStores n =
      [ storeDecl (genSnapName i) e | (i, e, l) <- atoms, isEnd l, getLocName l == Just n ]
    isBegin = \case Begin _ -> True; _ -> False
    isEnd = \case End _ -> True; _ -> False

-- | Table apply-site pass: wrap any statement that /directly/ applies a targeted
-- table (in its own immediate expressions, not nested sub-statements) so the
-- sentinel fires immediately before the apply, covering @t.apply();@,
-- @switch(t.apply()...)@, @x = t.apply().hit;@ and @if (t.apply().hit) ...@
-- uniformly and precisely.
wrapApplyStmt :: [HitName] -> P4.Statement -> P4.Statement
wrapApplyStmt tableHits s =
  case [ t | t <- tableHits, any (exprAppliesTable t) (immediateExprs s) ] of
    [] -> s
    applied ->
      P4.Block
        ( P4.BlockStatement []
            ( [ storeDecl (genHitName t) trueLit | t <- applied ]
                ++ [ liftDecl s ] ) )
  where
    immediateExprs = \case
      P4.LiftExpression e -> [locVal e]
      P4.Assign l r -> [locVal l, locVal r]
      P4.Return (Just e) -> [locVal e]
      P4.Switch sel _ -> [locVal sel]
      P4.If c _ _ -> [locVal c]
      P4.Store _ e -> [locVal e]
      P4.Log _ me -> maybe [] (pure . locVal) me
      _ -> []

-- | Does the expression apply the named table anywhere within it? Matches the
-- @t.apply(...)@ shape (a 'P4.Member' onto the literal @apply@ method of a
-- name-referenced table), for either an absolute or a relative name reference.
exprAppliesTable :: P4.Name -> P4.Expression -> Bool
exprAppliesTable t = any isApply . listify (const True :: P4.Expression -> Bool)
  where
    isApply
      ( P4.Call
          ( P4.Located _
              ( P4.BinaryOperation P4.Member
                  (P4.Located _ recv)
                  (P4.Located _ (P4.NameUsage (P4.NameRef _ "apply"))) ) )
          _ _ ) =
        recv == P4.NameUsage (P4.NameRef False t)
          || recv == P4.NameUsage (P4.NameRef True t)
    isApply _ = False

-- | Resolve the @main@ instantiation's first\/last non-deparser control-stage callee, purely
-- on the surface (no elaboration): read @main@'s argument list, classify each
-- arg's callee by declaration kind, take the first and penultimate 'KControl'.
-- Flat v1model now; PSA nested packages deferred.
resolveBoundaries :: P4.Program -> Either String (P4.Name, P4.Name)
resolveBoundaries prog@(P4.Program _ _ decls) = do
  args <-
    maybe (Left "resolveBoundaries: no main instantiation") Right
      (listToMaybe [ as | P4.Located _ (P4.Instantiation _ _ as "main" _) <- decls ])
  let kinds = declKinds prog
      stageNm = argCalleeName decls
      controls = [ n | a <- args, Just n <- [stageNm a], lookup n kinds == Just KControl ]
  case controls of
    [] -> Left "resolveBoundaries: main has no control stages"
    [_] -> Left "resolveBoundaries: main has no non-deparser end control stage"
    (firstCtrl : _) ->
      case reverse controls of
        _deparser : endCtrl : _ -> Right (firstCtrl, endCtrl)
        _ -> Left "resolveBoundaries: main has no non-deparser end control stage"

-- | Instrument, first resolving any bare @\@start@\/@\@end@ atom to the begin of
-- the first pipeline control and the /end/ of the last non-deparser control,
-- respectively. Specs with only explicit locations skip resolution.
instrumentBoundaries :: P4.Program -> [Atom] -> [HitName] -> Either String P4.Program
instrumentBoundaries prog atoms hits
  | not (any isBoundary atoms) = instrumentProgram prog atoms hits
  | otherwise = do
      (firstCtrl, endCtrl) <- resolveBoundaries prog
      let rw (n, e, AtStart) = (n, e, Begin (Id firstCtrl))
          rw (n, e, AtEnd) = (n, e, End (Id endCtrl))
          rw a = a
      instrumentProgram prog (map rw atoms) hits
  where
    isBoundary (_, _, AtStart) = True
    isBoundary (_, _, AtEnd) = True
    isBoundary _ = False

-- | A located, snapshot-capturing @Store name e@ declaration.
storeDecl :: String -> P4.Expression -> P4.Located P4.Declaration
storeDecl name e =
  let pos = initialPos ""
  in P4.Located pos (P4.LiftStatement (P4.Located pos (P4.Store name (P4.Located pos e))))

-- | Lift a statement back into a located declaration (for re-embedding a wrapped
-- apply statement inside a fresh block).
liftDecl :: P4.Statement -> P4.Located P4.Declaration
liftDecl st = let pos = initialPos "" in P4.Located pos (P4.LiftStatement (P4.Located pos st))

trueLit :: P4.Expression
trueLit = P4.Literal (P4.VBool True)

-- | Name → kind for every control\/action\/function\/parser\/table definition in
-- the program (deduplicated). Generic descent finds nested definitions too.
declKinds :: P4.Program -> [(P4.Name, DeclKind)]
declKinds = nub . concatMap kindOf . listify (const True :: P4.Declaration -> Bool)
  where
    kindOf = \case
      P4.ControlDeclaration (P4.ControlTypeDeclaration _ n _ _) _ _ _ -> [(n, KControl)]
      P4.ActionDeclaration _ n _ _ -> [(n, KAction)]
      P4.FunctionDeclaration _ _ n _ _ _ -> [(n, KFunction)]
      P4.ParserDeclaration (P4.ParserTypeDeclaration _ n _ _) _ _ _ -> [(n, KParser)]
      P4.TableDeclaration _ n _ _ _ _ -> [(n, KTable)]
      _ -> []

-- | The callee type name of a @main@ argument: an inline ctor @Ctrl()@ gives
-- @Ctrl@; a by-name instance @ig@ is followed through its 'P4.Instantiation' to
-- the instantiated type name. ('Surface.LiftInstantiations' may have hoisted
-- inline args into the by-name form, so both shapes occur.)
argCalleeName :: [P4.Located P4.Declaration] -> P4.Argument -> Maybe P4.Name
argCalleeName decls arg = nameOf (argExpr arg)
  where
    argExpr (P4.Argument _ e) = locVal e
    argExpr (P4.NamedArgument _ _ e) = locVal e
    nameOf = \case
      P4.Call f _ _ -> nameOf (locVal f)
      P4.NameUsage (P4.NameRef _ n) -> Just (resolveInstance n)
      _ -> Nothing
    resolveInstance n =
      case [ tn
           | P4.Located _ (P4.Instantiation _ (P4.Located _ (P4.TypeName (P4.NameRef _ tn))) _ n' _) <- decls
           , n' == n
           ] of
        (tn : _) -> tn
        [] -> n
