{-# LANGUAGE LambdaCase #-}

-- | Hoist nameless instantiations in constructor-argument position into named
-- top-level instances, the surface-level counterpart of p4c's instantiation
-- pass.
--
-- A nameless instantiation is an instantiation written inline as a constructor
-- argument, e.g. the @IngressPipeline(MyIP(), MyIG(), MyID())@ and
-- @PacketReplicationEngine()@ in
--
-- > PSA_Switch(IngressPipeline(MyIP(), MyIG(), MyID()),
-- >            PacketReplicationEngine(), …) main;
--
-- The surface AST has no dedicated node for these — they parse as a generic
-- 'P4.Call' whose callee is a type name. This pass rewrites every such argument
-- into a reference to a freshly-named top-level 'P4.Instantiation' (recursively,
-- so nested package compositions are flattened). After it runs, every
-- instantiation argument is a name reference, which is what
-- 'Driver.resolveMainStages' requires to resolve @main@ to a stage tree.
--
-- Detection is by type name: a @Call (NameUsage n) …@ is a nameless
-- instantiation iff @n@ is the name of a constructable type declared in the
-- program (parser / control / package / extern). A @Call@ to any other name is
-- an ordinary function/method call and is left untouched. (No constructor-
-- argument type-checking is performed here; that lives in the elaborator.)
module Surface.LiftInstantiations (liftNamelessInstantiations) where

import Control.Monad.State.Strict (State, runState, state)
import Data.Set (Set)
import qualified Data.Set as Set

import qualified Surface.Ast as P4

-- | Lift all nameless instantiations in the program's top-level instantiation
-- arguments to named top-level instances. The fresh names follow the scheme
-- @\<typeHead\>_inst_\<n\>@ with a program-wide counter.
liftNamelessInstantiations :: P4.Program -> P4.Program
liftNamelessInstantiations (P4.Program arch tgt decls) =
    P4.Program arch tgt (concat (fst (runState (mapM liftTopDecl decls) 0)))
  where
    -- The constructable type names whose inline application is an instantiation.
    tyNames :: Set P4.Name
    tyNames = Set.fromList (concatMap typeNamesOf (map P4.locVal decls))

    -- Rewrite a top-level declaration, emitting any hoisted instances before the
    -- (rewritten) declaration. Only instantiations carry constructor arguments.
    liftTopDecl :: P4.Located P4.Declaration -> State Int [P4.Located P4.Declaration]
    liftTopDecl (P4.Located loc (P4.Instantiation anns tr args nm mInit)) = do
      (args', hoisted) <- liftArgs args
      pure (hoisted ++ [P4.Located loc (P4.Instantiation anns tr args' nm mInit)])
    liftTopDecl d = pure [d]

    -- Rewrite an argument list, accumulating the instances hoisted out of it.
    liftArgs :: P4.ArgumentList -> State Int (P4.ArgumentList, [P4.Located P4.Declaration])
    liftArgs args = do
      results <- mapM liftArg args
      pure (map fst results, concatMap snd results)

    liftArg :: P4.Argument -> State Int (P4.Argument, [P4.Located P4.Declaration])
    liftArg (P4.Argument loc le) = do
      (le', hoisted) <- liftExprArg loc le
      pure (P4.Argument loc le', hoisted)
    liftArg (P4.NamedArgument loc n le) = do
      (le', hoisted) <- liftExprArg loc le
      pure (P4.NamedArgument loc n le', hoisted)

    -- A nameless instantiation argument becomes a fresh top-level instance plus a
    -- reference to it; its own arguments are lifted first (nested compositions).
    -- Anything else passes through unchanged.
    liftExprArg :: P4.Location -> P4.Located P4.Expression
                -> State Int (P4.Located P4.Expression, [P4.Located P4.Declaration])
    liftExprArg loc le@(P4.Located eloc expr) = case expr of
      P4.Call (P4.Located _ (P4.NameUsage (P4.NameRef _ tyName))) targs callArgs
        | tyName `Set.member` tyNames -> do
            (callArgs', inner) <- liftArgs callArgs
            n <- freshName tyName
            let tref    = if null targs
                            then P4.TypeName (P4.NameRef False tyName)
                            else P4.SpecializedType (P4.NameRef False tyName) targs
                newInst = P4.Located loc
                            (P4.Instantiation [] (P4.Located eloc tref) callArgs' n Nothing)
                ref     = P4.Located eloc (P4.NameUsage (P4.NameRef False n))
            pure (ref, inner ++ [newInst])
      _ -> pure (le, [])

    freshName :: P4.Name -> State Int P4.Name
    freshName tyName = state (\i -> (tyName ++ "_inst_" ++ show i, i + 1))

-- | The names a declaration introduces as a constructable type (parser, control,
-- package, or extern) — the heads whose inline application denotes a nameless
-- instantiation.
typeNamesOf :: P4.Declaration -> [P4.Name]
typeNamesOf = \case
  P4.ParserDeclaration  (P4.ParserTypeDeclaration  _ n _ _) _ _ _ -> [n]
  P4.ControlDeclaration (P4.ControlTypeDeclaration _ n _ _) _ _ _ -> [n]
  P4.ExternObjectDeclaration _ n _ _                              -> [n]
  P4.ExternForwardDeclaration _ n                                 -> [n]
  P4.Declaration_TypeDeclaration td -> case td of
    P4.PackageTypeDeclaration _ n _ _                                              -> [n]
    P4.TypeDeclaration_ControlTypeDeclaration (P4.ControlTypeDeclaration _ n _ _)  -> [n]
    P4.TypeDeclaration_ParserTypeDeclaration (P4.ParserTypeDeclaration _ n _ _)    -> [n]
    _                                                                              -> []
  _ -> []
