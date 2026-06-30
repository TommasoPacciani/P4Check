{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE FlexibleContexts #-}

-- | §18.2 monomorphization (Step 6, "B"): specialize every control/parser
-- instance from the instance graph into its own FQN-named copy.
--
-- Each control/parser instance @F@ gets a specialized copy of its type's code in
-- which every per-instance-distinct reference is rewritten into @F@'s namespace:
--
--   * 'StatefulSchemaId's (@kind:bare@ -> @kind:F.bare@), so two instances of one
--     control no longer share register/counter/meter state (the Step-6 bug);
--   * sub-instance applies ('SControlApply'), table applies ('ETableApply'),
--     local-action calls ('ECall') and table action refs ('ActionRef') -> FQN.
--
-- Local actions/tables/value-sets are hoisted to flat FQN-named top-level decls
-- (cross-references are now pre-resolved FQN strings), so the downstream binder
-- needs no nested scoping. The result keys callables/tables/schemas/objects by
-- FQN throughout.
module Elaborate.Monomorphize
  ( MonoProgram(..)
  , monomorphize
  ) where

import           Data.Data (Data)
import           Data.Generics (listify)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import           Surface.Ast (Name)
import           Runtime.Object (ObjectId)
import           Foundation.Stateful (StatefulSchemaId(..), StatefulKind(..), Carrier(..), statefulSchemaId)
import           Runtime.Stateful.Instance (ExternInstance(..))
import qualified Core as C
import qualified Core as S
import qualified Core as D
import           Core (FQN(..), renderFQN, StageNode, substRefs)
import           Elaborate.Base (DeclScope(..))
import           Elaborate.InstanceGraph
  ( InstanceGraph(..), InstanceNode(..), InstKind(..) )

-- | The monomorphized program: every control/parser/action/table/value-set
-- specialized per instance and named by its §18.3 FQN (flat — all
-- cross-references are pre-resolved FQN strings), the per-instance stateful
-- schemas keyed by FQN id, the FQN->ObjectId identity map, and the pipeline
-- stage tree.
data MonoProgram x = MonoProgram
  { mpDecls           :: ![D.Decl x]
  , mpExternInstances :: ![(StatefulSchemaId, ExternInstance)]
  , mpObjects         :: ![(String, ObjectId)]
  , mpAbstractMethods :: ![(ObjectId, ([D.Decl x], Maybe StatefulSchemaId))]
    -- ^ per-instance object-initializer denotation, FQN-qualified and keyed by
    -- 'ObjectId': the abstract-method implementations plus (T3-A) the
    -- 'StatefulSchemaId' of any @Register@ bound at construction.
  , mpStages          :: ![StageNode]
  }

monomorphize :: forall x. Data x
             => Map (DeclScope, StatefulSchemaId) ExternInstance
             -> D.Program x -> InstanceGraph x -> MonoProgram x
monomorphize instances (D.Program _ _ decls) g =
    assertControlNameUniqueness $
    assertNoGenerative
    MonoProgram
      { mpDecls           = passthrough ++ concatMap fst perNode
      , mpExternInstances = topLevelInsts ++ concatMap snd perNode
      , mpObjects = [ (renderFQN (inFQN n), inObjectId n) | n <- nodes ]
                      ++ Map.toList (igObjects g)
      , mpAbstractMethods =
          [ (inObjectId n, ( map (substRefs (parentFQN (inFQN n))) (inInit n)
                           , boundRegisterOf n ))
          | n <- nodes, not (null (inInit n)) ]
      , mpStages  = igStages g
      }
  where
    nodes    = Map.elems (igNodes g)
    controls = Map.fromList [ (D.ctrlName c, c) | D.DControl c <- decls ]
    parsers  = Map.fromList [ (D.prsName  p, p) | D.DParser  p <- decls ]

    -- Top-level functions and actions are instance-independent (no per-instance
    -- state) and shared by bare name; carried through unspecialized.
    passthrough = [ d | d@(D.DFunction _) <- decls ] ++ [ d | d@(D.DAction _) <- decls ]

    -- Per control/parser instance: the specialized + hoisted decls (every
    -- generative USE rewritten by 'substRefs', every generative BINDER renamed
    -- by 'instantiate*' with the SAME FQN formula) paired with this instance's
    -- block-local stateful seeds.
    perNode :: [([D.Decl x], [(StatefulSchemaId, ExternInstance)])]
    perNode =
      [ res
      | n <- nodes
      , res <- case inKind n of
                 IKControl -> case Map.lookup (inTypeHead n) controls of
                                Just c  -> [(instantiateControl (inFQN n) (inControlFQN n) c, blockSeeds (inTypeHead n) (inFQN n) (inControlFQN n))]
                                Nothing -> error ("monomorphize: control instance '" ++ renderFQN (inFQN n)
                                                  ++ "' references unknown control type '" ++ inTypeHead n ++ "'")
                 IKParser  -> case Map.lookup (inTypeHead n) parsers of
                                Just p  -> [(instantiateParser (inFQN n) (inControlFQN n) p, blockSeeds (inTypeHead n) (inFQN n) (inControlFQN n))]
                                Nothing -> error ("monomorphize: parser instance '" ++ renderFQN (inFQN n)
                                                  ++ "' references unknown parser type '" ++ inTypeHead n ++ "'")
                 IKExtern  -> []
      ]

    -- The shared name formula: FQN-extend a local name to its rendered
    -- control-plane string. Retained (it is 'substRefs'' own rename rule); used
    -- here to rename the matching generative BINDERS so uses and decls agree.
    fqn :: FQN -> Name -> Name
    fqn (FQN xs) nm = renderFQN (FQN (xs ++ [nm]))

    -- Qualify a control-plane name into the enclosing instance's control
    -- namespace: an ABSOLUTE @name (leading-dot) is already fully qualified and
    -- passes through; a relative name (and the source-identifier default) is
    -- prefixed by the control FQN and becomes itself absolute.
    qualCP :: FQN -> C.CPName -> C.CPName
    qualCP base cp
      | C.cpnAbsolute cp = cp
      | otherwise        = cp { C.cpnName = fqn base (C.cpnName cp), C.cpnAbsolute = True }

    -- The parent (enclosing-block-instance) path of a node's FQN: drop the
    -- node's own final component. An extern instance's abstract method is a
    -- closure over its ENCLOSING block, so its generative refs are substituted
    -- under the parent FQN (a top-level extern has an empty parent -> all refs
    -- stay 'Shared', nothing is rewritten).
    parentFQN :: FQN -> FQN
    parentFQN (FQN xs) = FQN (if null xs then [] else init xs)

    -- T3-A: a TNA @RegisterAction@ is constructed over a @Register@; bind its
    -- 'ObjectId' to that register's 'StatefulSchemaId'. The register is a sibling
    -- instance (same enclosing block), so its FQN is @parentFQN(RA) ++ [regName]@
    -- and its schema id is the SAME @statefulSchemaId/fqn@ formula the storage
    -- uses — byte-identical, no cross-reference needed. (A @DirectRegisterAction@'s
    -- per-table-entry register is bound in T5, so it is not matched here.)
    boundRegisterOf :: InstanceNode x -> Maybe StatefulSchemaId
    boundRegisterOf n
      | inTypeHead n == "RegisterAction"
      , (regName : _) <- [ nm | arg <- inCtorArgs n, C.EInstance nm <- [C.eNode arg] ]
      = Just (statefulSchemaId StatefulRegister (fqn (parentFQN (inFQN n)) regName))
      | otherwise = Nothing

    -- (a) Instantiate one control: rewrite all generative uses, rename the
    -- generative binders (control name + hoisted local action/table/value_set
    -- names). Table-owned counter/meter/impl refs live inside the table and are
    -- rewritten by 'substRefs' along with everything else — no special case.
    instantiateControl :: FQN -> FQN -> D.Control x -> [D.Decl x]
    instantiateControl idF cpF c =
      let ctrl' = D.DControl c { D.ctrlName       = renderFQN idF
                               , D.ctrlCtorParams = []
                               , D.ctrlLocals     = [ d | d@D.DVar{}   <- D.ctrlLocals c ]
                                                 ++ [ d | d@D.DConst{} <- D.ctrlLocals c ]
                               , D.ctrlApply      = substRefs idF (D.ctrlApply c) }
          actDs = [ D.DAction (substRefs idF a) { D.actName   = fqn idF (D.actName a)
                                                , D.actCPName = qualCP cpF (D.actCPName a) }
                  | D.DAction a <- D.ctrlLocals c ]
          tblDs = [ D.DTable t' { D.tblName   = fqn idF (D.tblName t')
                                , D.tblCPName = qualCP cpF (D.tblCPName t') }
                  | D.DTable t <- D.ctrlLocals c, let t' = substRefs idF t ]
          vsDs  = [ D.DValueSet loc (fqn idF n) (qualCP cpF cp) cols sz | D.DValueSet loc n cp cols sz <- D.ctrlLocals c ]
      in ctrl' : actDs ++ tblDs ++ vsDs

    instantiateParser :: FQN -> FQN -> D.ParserDef x -> [D.Decl x]
    instantiateParser idF cpF p =
      let prs' = D.DParser p { D.prsName       = renderFQN idF
                             , D.prsCtorParams = []
                             , D.prsLocals     = [ d | d@D.DVar{}   <- D.prsLocals p ]
                                              ++ [ d | d@D.DConst{} <- D.prsLocals p ]
                             , D.prsStates     = substRefs idF (D.prsStates p) }
          vsDs = [ D.DValueSet loc (fqn idF n) (qualCP cpF cp) cols sz | D.DValueSet loc n cp cols sz <- D.prsLocals p ]
      in prs' : vsDs

    -- Top-level stateful seeds: carried through once, bare-keyed (shared tier).
    topLevelInsts :: [(StatefulSchemaId, ExternInstance)]
    topLevelInsts = [ (cId (eiCarrier ei), ei) | ((TopLevel, _), ei) <- Map.toList instances ]

    -- (b) Block-local stateful seeds for type @t@ instantiated as @f@: mint a
    -- per-instance 'ExternInstance' for EVERY @(InBlock t, _)@ entry — seeding is
    -- declaration-driven (control-plane state must exist whether or not any
    -- expression names it), regardless of use-discovery. Re-keyed under @f@:
    -- 'cId' is 'schemaIdOf' of the lowered (now Shared) ref, i.e.
    -- @statefulSchemaId kind (fqn f name)@, byte-identical to what 'substRefs'
    -- makes the body refs resolve to.
    blockSeeds :: Name -> FQN -> FQN -> [(StatefulSchemaId, ExternInstance)]
    blockSeeds t idF cpF =
      [ (newSid, ei { eiCarrier = (eiCarrier ei) { cId = newSid }
                    , eiName    = fqn idF (eiName ei)
                    , eiCPName  = qualCP cpF (eiCPName ei) })
      | ((InBlock t', _), ei) <- Map.toList instances, t' == t
      , let newSid = statefulSchemaId (eiKind ei) (fqn idF (eiName ei)) ]

    -- Post-monomorphization invariant (no silent fallback): every reference is
    -- now 'Shared'. A surviving 'Generative' ref/stateful-ref means a use was
    -- not reached by 'substRefs' (or a binder/use pairing drifted) — fail loud.
    assertNoGenerative :: MonoProgram x -> MonoProgram x
    assertNoGenerative mp =
      let inDecls    = mpDecls mp ++ concatMap (fst . snd) (mpAbstractMethods mp)
          genRefs    = [ C.refName r | r <- listify (\r -> C.refScope r == C.Generative) inDecls ]
          genStatefs = [ C.srName  s | s <- listify (\s -> C.srScope  s == C.Generative) inDecls ]
          stray      = genRefs ++ genStatefs
      in if null stray
           then mp
           else error ("monomorphize: " ++ show (length stray)
                       ++ " unsubstituted generative reference(s) survived: " ++ show stray)

    -- Authoritative control-plane name collision check (P4 spec: each control
    -- plane name refers to at most one controllable entity). Over the fully
    -- stamped program, gather every EXPOSED (non-@hidden) controllable entity's
    -- fully-qualified control name and assert uniqueness — subsuming intra- and
    -- cross-instance @name collisions and illegal repeated direct invocation of
    -- a controllable type. Match-field (key) names are addressed RELATIVE to
    -- their table, not globally, so they are not part of this set (one field
    -- name may key many tables). Fails loud before evaluation.
    assertControlNameUniqueness :: MonoProgram x -> MonoProgram x
    assertControlNameUniqueness mp =
      let ds      = mpDecls mp
          vis cp  = not (C.cpnHidden cp)
          exposed = concat
            [ [ (C.cpnName (D.tblCPName t), "table " ++ D.tblName t)  | D.DTable t  <- ds, vis (D.tblCPName t) ]
            , [ (C.cpnName (D.actCPName a), "action " ++ D.actName a) | D.DAction a <- ds, vis (D.actCPName a) ]
            , [ (C.cpnName cp, "value_set " ++ n)                     | D.DValueSet _ n cp _ _ <- ds, vis cp ]
            , [ (C.cpnName (eiCPName ei), "extern " ++ eiName ei)
              | (_, ei) <- mpExternInstances mp, vis (eiCPName ei) ]
            ]
          grouped = Map.fromListWith (++) [ (cn, [d]) | (cn, d) <- exposed ]
          dups    = [ (cn, es) | (cn, es@(_:_:_)) <- Map.toList grouped ]
      in if null dups
           then mp
           else error ("monomorphize: control-plane name collision — a fully-qualified "
                       ++ "control name identifies multiple exposed entities: " ++ show dups)
