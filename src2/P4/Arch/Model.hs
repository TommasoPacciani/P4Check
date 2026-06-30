{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The per-architecture pipeline + instantiation driver.
--
-- 'ArchDriver' is the device-model counterpart of 'Eval.EvalArchExt': both are
-- keyed on the TTG architecture extension @x@ (the node filling 'Core.EArch').
-- 'EvalArchExt' evaluates the arch's /externs/; 'ArchDriver' owns everything
-- /around/ the controls — the input-metadata seeding, the full packet-management
-- schedule (drop / unicast / multicast / clone / resubmit / recirculate) that
-- turns the final runtime state into the guarded-copy output set, and the
-- register-init policy.
--
-- The @main@ package instantiation is resolved to a 'StageNode' tree by the
-- §18.2 instance-graph pass (@Elaborate.InstanceGraph@) and monomorphized
-- (@Elaborate.Monomorphize@); each arch's driver /interprets/ that tree.
-- 'EvalArchExt' is a superclass so 'adDrivePipeline' can run a stage with
-- 'Eval.invokeCallable' @x.
module Arch.Model
  ( ArchDriver(..)
  , StageNode(..)
  , runStage
  , readBusField, setBusField, busFieldBV, setBusValid
  , recordParserError
  , seedDeparseBuffer, getEmitted
  , bvOfWidth
  , seedMetaFields, computeDerived
  , staticallyDead
  , preservedFieldPaths, snapshotByIndex, snapshotPreserved, restorePreserved
  ) where

import Data.Proxy (Proxy)
import Data.Void (Void)

import qualified Surface.Ast as P4
import Core (CParam(..), StageNode(..), renderFQN)

import Eval (EvalArchExt, readVarCell)
import Runtime.Env (EvalI, EvalCStep, interpError, scCallables, scTypes, updateVar, rtOutputPacket, rtPacket, rtParserError, ecInputMeta, ecInputPort, ecTime, ecRunConfig, rcMissingPolicy, MissingInputPolicy(..))
import Runtime.Context (currentStaticEnv)
import Runtime.Fresh (evalConstExprSimple, freshDefinedValueFromType)
import Runtime.Cast (castValue)
import Runtime.Target (MetaField(..), FieldFill(..), DerivedQuantity(..), ConstFill(..))
import Runtime.ArchState (PreservedMeta(..), PreservedPath, emptyPreservedMeta)
import Runtime.Cell (valueToCell)
import Runtime.Ops (mkConWordN, mkSymWordN, toIdent)
import Runtime.Monad (mrgModify', get, EvalMode, askEvalContext)
import Runtime.Value (OutCopy, Value(..), Header(..), EmittedPacket(..), Packet(..), PacketTail(..), Bound(..), Handle(..))
import Foundation.Type (VType(..), ExprTy(..), ValType, parserErrorMember, BType(..))
import Data.Functor.Identity (Identity(..))
import Grisette (con, mrgReturn, mrgSingle, toCon, toSym, WordN, SymWordN, SomeBV(..), divOrZero, freshString)
import qualified Grisette as G
import qualified Grisette.Unified as U

-- | The per-architecture pipeline + instantiation driver. Methods are
-- mode-polymorphic; the ones that do not take an @x@-typed value carry a
-- 'Proxy' @x@ to fix the architecture (matching the @archMatchKinds@ convention).
class EvalArchExt x => ArchDriver x where
  -- | Run the device-model pipeline over the resolved stages, including the full
  -- packet-management schedule, and produce the fixed-shape guarded-copy output
  -- set. The third argument is the per-stage emit bound (deparser buffer width in
  -- bits) the @Driver@ computed from each emit-only control's body, keyed by
  -- stage instance name — general enough for arches with several deparsers (PSA's
  -- ingress + egress deparsers); v1model reads its single deparser's entry.
  adDrivePipeline :: forall mode. EvalCStep mode
                  => Proxy x -> [StageNode] -> [(P4.Name, Int)] -> EvalI mode [OutCopy mode]

  -- | The device's disposition for a parser outcome (P4-16 §"The Parser abstract
  -- machine": "An architecture must specify the behavior when the @accept@ and
  -- @reject@ states are reached"). The architecture-neutral
  -- @ParserModel.parseError@ is already recorded in 'Runtime.Env.rtParserError'
  -- ('Nothing' on @accept@). The two canonical choices are (a) drop the packet
  -- without further processing, or (b) pass it to the next block recording the
  -- error in the supplied intrinsic-metadata bus. The driver invokes this once after each
  -- parser-stage run. No disposition is correct by default — an architecture that
  -- has not specified one fails loudly rather than silently continuing.
  adParserDisposition :: forall mode. EvalCStep mode => Proxy x -> P4.Name -> EvalI mode ()
  adParserDisposition _ _ =
    interpError "ArchDriver: parser-reject disposition unspecified for this architecture"

-- | Materialize the parser model's recorded outcome in an architecture's
-- intrinsic-metadata @parser_error@ field. Architectures choose whether and
-- where to call this through 'adParserDisposition'.
recordParserError :: forall mode. EvalCStep mode => P4.Name -> EvalI mode ()
recordParserError bus = do
  n <- parserErrorMember . rtParserError <$> get
  setBusField bus "parser_error"
    (U.withMode @mode (VError True (Identity n)) (VError (con True) (mrgSingle n)))

-- | The eBPF family has no architecture externs ('EvalArchExt' 'Void') and no
-- device-model driver: every method is unreachable (no 'Void' value exists), so
-- the effectful ones fail loudly rather than fabricate behavior.
instance ArchDriver Void where
  adDrivePipeline _ _ _ = interpError "ArchDriver Void: no architecture driver"

--------------------------------------------------------------------------------
-- Shared device-model helpers (used by every 'ArchDriver' instance)
--------------------------------------------------------------------------------

-- | A re-entry guard that is *statically* false marks an unreachable pipeline
-- pass: every 'OutCopy' that pass would produce carries 'ocPresent' false and
-- every side effect is gated on the same guard, so descending it is
-- observationally equivalent to skipping it. Pruning a dead pass collapses the
-- otherwise-exponential resubmit/recirculate/clone re-entry tree. This holds in
-- both modes: a concrete guard is always decided, and a symbolic guard that
-- constant-folds to false (e.g. a program with no clone) is pruned too, while a
-- genuinely-symbolic guard is 'Nothing' here and is therefore kept (descended),
-- preserving the path-invariant 'OutCopy' vector.
staticallyDead :: forall mode. EvalMode mode => U.GetBool mode -> Bool
staticallyDead present = toCon present == Just False

-- | Run one control/parser leaf via its bound callee (the "(a)+(b1)"
-- convention): build positional argument values by matching each apply
-- parameter's struct type to the type-keyed bus variable (non-struct params —
-- the packet — get a placeholder the body never reads; extract/emit act on
-- 'rtPacket'), then copy each @out@/@inout@ struct result back to its bus var.
runStage :: forall mode. EvalCStep mode => StageNode -> EvalI mode [Maybe (Value mode)]
runStage (StagePackage _ _) =
  interpError "runStage: a package is not a control/parser stage"
runStage (StageExtern _ _) =
  interpError "runStage: an extern is not a control/parser stage"
runStage (StageBlock _ fqn params) = do
  sc <- currentStaticEnv @mode
  let name = renderFQN fqn
  callee <- maybe (interpError ("runStage: unbound stage '" ++ name ++ "'"))
                  pure (lookup name (scCallables sc))
  argVals  <- mapM argForParam params
  (_, wbs) <- callee argVals
  sequence_ [ writeBus tn v | (CParam _ ty _ _, Just v) <- zip params wbs, tn <- busTypeName ty ]
  mrgReturn wbs
  where
    -- An intrinsic-metadata bus is a struct OR header apply-parameter, keyed by
    -- its type name (TNA's @ingress_intrinsic_metadata_t@ etc. are headers).
    busTypeName :: ExprTy -> [String]
    busTypeName (TVal (TStruct tn _)) = [tn]
    busTypeName (TVal (THeader tn _)) = [tn]
    busTypeName _              = []
    argForParam :: CParam -> EvalI mode (Bound mode)
    argForParam (CParam _ ty _ _) = case ty of
      TBlock (BPacket role) -> mrgReturn (BHandle (HPacket role))
      _ -> case busTypeName ty of
             (tn : _) -> BVal <$> readVarCell tn
             []       -> interpError ("runStage: stage param is neither a bus nor a packet: " ++ show ty)
    writeBus :: String -> Value mode -> EvalI mode ()
    writeBus tn v = do
      cell <- either interpError mrgReturn (valueToCell v)
      updateVar tn cell

-- | Read field @fn@ of the named struct-bus variable @tn@ (a VStruct seeded by
-- 'adInitConfig').
readBusField :: forall mode. EvalCStep mode => String -> String -> EvalI mode (Value mode)
readBusField tn fn = do
  v <- readVarCell tn
  case v of
    VStruct fs -> maybe (interpError ("readBusField: no " ++ tn ++ "." ++ fn))
                        mrgReturn (lookup fn fs)
    VHeader hdr -> maybe (interpError ("readBusField: no " ++ tn ++ "." ++ fn))
                         mrgReturn (lookup fn (hdrFields hdr))
    _          -> interpError ("readBusField: bus " ++ tn ++ " is not a struct or header")

-- | Set field @fn@ of the named struct-bus variable @tn@.
setBusField :: forall mode. EvalCStep mode => String -> String -> Value mode -> EvalI mode ()
setBusField tn fn nv = do
  v <- readVarCell tn
  case v of
    VStruct fs -> do
      let fs' = map (\(n, x) -> (n, if n == fn then nv else x)) fs
      cell <- either interpError mrgReturn (valueToCell (VStruct fs'))
      updateVar tn cell
    VHeader hdr -> do
      let hdr' = hdr { hdrFields = map (\(n, x) -> (n, if n == fn then nv else x)) (hdrFields hdr) }
      cell <- either interpError mrgReturn (valueToCell (VHeader hdr'))
      updateVar tn cell
    _          -> interpError ("setBusField: bus " ++ tn ++ " is not a struct or header")

-- | Mark a header-typed bus valid. Intrinsic-metadata headers (TNA's
-- @ig_intr_md@/@eg_intr_md@) are provided by the architecture, so the driver
-- validates them before seeding — otherwise field reads would gate undefined.
setBusValid :: forall mode. EvalCStep mode => String -> EvalI mode ()
setBusValid tn = do
  v <- readVarCell tn
  case v of
    VHeader hdr -> do
      cell <- either interpError mrgReturn (valueToCell (VHeader hdr { hdrValid = toSym True }))
      updateVar tn cell
    _ -> interpError ("setBusValid: bus " ++ tn ++ " is not a header")

-- | Read field @fn@ of bus @tn@ as a bitvector.
busFieldBV :: forall mode. EvalCStep mode => String -> String -> EvalI mode (U.GetSomeWordN mode)
busFieldBV tn fn = do
  v <- readBusField tn fn
  case v of
    VBits _ b -> mrgReturn b
    _         -> interpError ("busFieldBV: " ++ tn ++ "." ++ fn ++ " is not bit<>")

-- | Seed the deparse output buffer with a zero header buffer of width @w@ (=
-- 'Eval.ParserFuel.deparserEmitBound'), carrying the unparsed payload tail from
-- the current input packet.
seedDeparseBuffer :: forall mode. EvalCStep mode => Int -> EvalI mode ()
seedDeparseBuffer w = do
  pkt <- rtPacket <$> get
  let cursorW :: U.GetWordN mode 32
      cursorW = U.withMode @mode (fromIntegral (cursor pkt)) (G.symFromIntegral (cursor pkt))
      tail = PacketTail
        { ptBits = bits pkt
        , ptCursor = cursor pkt
        , ptBitLen = wireLen pkt - cursorW
        }
      headers
        | w == 0 = Nothing
        | otherwise = Just PacketCursor
            { bits = U.withMode @mode (mkConWordN w 0) (mkSymWordN w 0)
            , cursor = U.withMode @mode 0 (con 0)
            , wireLen = fromInteger 0
            }
      ep = EmittedPacket headers tail
  mrgModify' @mode (\c -> c { rtOutputPacket = Just ep })

-- | Read the deparser's output packet (unseeded ⇒ a driver-ordering bug).
getEmitted :: forall mode. EvalCStep mode => EvalI mode (EmittedPacket mode)
getEmitted = do
  c <- get
  maybe (interpError "getEmitted: deparser produced no output packet")
        pure (rtOutputPacket c)

-- | A mode-polymorphic @bit<width>@ constant from an 'Integer'.
bvOfWidth :: forall mode. EvalCStep mode => Int -> Integer -> U.GetSomeWordN mode
bvOfWidth wdt n = U.withMode @mode (mkConWordN wdt n) (mkSymWordN wdt n)

--------------------------------------------------------------------------------
-- Intrinsic-metadata seeding (the shared interpreter of 'FieldFill')
--------------------------------------------------------------------------------

-- | Seed a subset of an intrinsic-metadata bus by interpreting each field's
-- 'FieldFill'. The arch driver chooses WHICH fields at WHICH pipeline boundary
-- (by handing this kernel the relevant subset); it never decides timing. This
-- kernel owns the uniform interpretation of a fill-class — the cast-port /
-- lookup-or-policy / derive / fresh / init-const boilerplate. Fresh seeds are
-- namespaced by the ambient 'ecSymbolNamespace', so distinct pipeline slots get
-- independent values.
seedMetaFields :: forall mode. EvalCStep mode => P4.Name -> [MetaField] -> EvalI mode ()
seedMetaFields bus = mapM_ seed1
  where
    qname fn = bus ++ "." ++ fn
    seedFresh ty fn =
      freshDefinedValueFromType @mode (\nm -> toIdent <$> freshString nm) (qname fn) ty
        >>= setBusField bus fn
    seed1 (MetaField fn ty fill _unit) = case fill of
      LeaveUndefined -> mrgReturn ()
      FreshSymbolic  -> seedFresh ty fn
      Derived q      -> computeDerived q >>= \v -> castValue v ty >>= setBusField bus fn
      InitConst c    -> either interpError (setBusField bus fn) (constFillValue ty c)
      FromPort       -> do
        ctx <- askEvalContext @mode
        maybe (interpError ("seedMetaFields: " ++ qname fn ++ ": ingress port not supplied by harness"))
              (\p -> castValue (VBits (toSym True) p) ty >>= setBusField bus fn)
              (ecInputPort ctx)
      FromInput      -> do
        ctx <- askEvalContext @mode
        case lookup fn (ecInputMeta ctx) of
          Just v  -> castValue v ty >>= setBusField bus fn
          Nothing -> case rcMissingPolicy (ecRunConfig ctx) of
            Permissive -> seedFresh ty fn
            Strict     -> setBusField bus fn (VMissingInput ty (qname fn))
      FromClock      -> do
        ctx <- askEvalContext @mode
        castValue (VInteger (toSym True) (ecTime ctx)) ty >>= setBusField bus fn

-- | A field derived from the packet/state (the 'Derived' fill). @packet_length@
-- is the input packet's wire length; in 'C it is the concrete count, in 'S the
-- symbolic length divided (saturating to zero on a zero divisor).
computeDerived :: forall mode. EvalCStep mode => DerivedQuantity -> EvalI mode (Value mode)
computeDerived q = do
  pkt <- rtPacket <$> get
  let divisor :: Num a => a
      divisor = case q of PacketLengthBytes -> 8; PacketLengthBits -> 1
      len = U.withMode @mode (SomeBV (wireLen pkt `div` divisor   :: WordN 32))
                             (SomeBV (divOrZero (wireLen pkt) divisor :: SymWordN 32))
  mrgReturn (VBits (toSym True) len)

-- | An 'InitConst' literal as a 'Value' of the field's declared type. Total:
-- an unsupported type/literal pairing is a loud driver/schema error.
constFillValue :: forall mode. EvalCStep mode => ValType -> ConstFill -> Either String (Value mode)
constFillValue ty c = case (ty, c) of
  (TBits w, FillInt n)  -> Right (VBits (toSym True) (bvOfWidth (fromIntegral w) n))
  (TBits w, FillBool b) -> Right (VBits (toSym True) (bvOfWidth (fromIntegral w) (if b then 1 else 0)))
  (TBool,   FillBool b) -> Right (VBool (toSym True) (toSym b))
  (TBool,   FillInt n)  -> Right (VBool (toSym True) (toSym (n /= 0)))
  _ -> Left ("constFillValue: unsupported InitConst " ++ show c ++ " for type " ++ show ty)

--------------------------------------------------------------------------------
-- Preserved-metadata snapshot/restore (resubmit / recirculate / clone)
--------------------------------------------------------------------------------

-- | Resolve a v1model @\@field_list(idx)@ to the set of metadata bus paths it
-- tags, by querying the (wired) 'scTypes': any struct/header field whose
-- 'P4.AnnFieldList' indices (compile-time constants) include @idx@ contributes
-- @(typeName, [fieldName])@ — the field's bus path.
preservedFieldPaths :: forall mode. EvalCStep mode => Integer -> EvalI mode [PreservedPath]
preservedFieldPaths idx = do
  decls <- scTypes <$> currentStaticEnv @mode
  fmap concat $ sequence
    [ taggedPaths tn fs | (tn, td) <- decls, Just fs <- [structFields td] ]
  where
    structFields :: P4.TypeDeclaration -> Maybe [P4.Located P4.StructField]
    structFields td = case td of
      P4.StructTypeDeclaration  _ _ _ fs -> Just fs
      P4.HeaderTypeDeclaration  _ _ _ fs -> Just fs
      P4.HeaderUnionDeclaration _ _ _ fs -> Just fs
      _                                  -> Nothing
    taggedPaths :: String -> [P4.Located P4.StructField] -> EvalI mode [PreservedPath]
    taggedPaths tn fs = fmap concat $ sequence
      [ do tagged <- fieldTaggedWith anns
           pure [ (tn, [fname]) | tagged ]
      | lf <- fs, let P4.StructField anns _ fname = P4.locVal lf ]
    fieldTaggedWith :: [P4.Annotation] -> EvalI mode Bool
    fieldTaggedWith anns = do
      vals <- mapM (evalConstExprSimple @mode . P4.locVal)
                   (concat [ es | P4.AnnFieldList es <- anns ])
      pure (idx `elem` vals)

-- | Read the current value at a bus path (descend the struct selectors).
readBusPath :: forall mode. EvalCStep mode => PreservedPath -> EvalI mode (Value mode)
readBusPath (bus, sels0) = readVarCell bus >>= descend sels0
  where
    descend :: [String] -> Value mode -> EvalI mode (Value mode)
    descend [] v = pure v
    descend (s : ss) (VStruct fs) =
      maybe (interpError ("readBusPath: no field " ++ s)) (descend ss) (lookup s fs)
    descend (s : ss) (VHeader hdr) =
      maybe (interpError ("readBusPath: no field " ++ s)) (descend ss) (lookup s (hdrFields hdr))
    descend _ _ = interpError ("readBusPath: " ++ bus ++ " path through non-struct")

-- | Snapshot the current values at a fixed set of bus paths (a whole-bus entry
-- uses @[]@ selectors). The PSA resolver feeds typed inter-block struct paths here.
snapshotPreserved :: forall mode. EvalCStep mode => [PreservedPath] -> EvalI mode (PreservedMeta mode)
snapshotPreserved paths = do
  fields <- sequence [ (,) p <$> readBusPath p | p <- paths ]
  pure (PreservedMeta Nothing fields)

-- | Snapshot the values of the @\@field_list(idx)@ fields (the v1model resolver).
-- 'Nothing' preserves nothing (plain @clone()@ / a re-entry with no field list).
snapshotByIndex :: forall mode. EvalCStep mode => Maybe Integer -> EvalI mode (PreservedMeta mode)
snapshotByIndex Nothing    = pure emptyPreservedMeta
snapshotByIndex (Just idx) = do
  paths <- preservedFieldPaths idx
  pm    <- snapshotPreserved paths
  pure pm { pmIndex = Just idx }

-- | Overwrite the snapshotted fields back into their buses (after a re-entry's
-- state reset), preserving them across the re-parse.
restorePreserved :: forall mode. EvalCStep mode => PreservedMeta mode -> EvalI mode ()
restorePreserved (PreservedMeta _ fields) = mapM_ (uncurry writeBusPath) fields
  where
    writeBusPath :: PreservedPath -> Value mode -> EvalI mode ()
    writeBusPath (bus, sels0) newV = do
      v    <- readVarCell bus
      v'   <- update sels0 v newV
      cell <- either interpError pure (valueToCell v')
      updateVar bus cell
    update :: [String] -> Value mode -> Value mode -> EvalI mode (Value mode)
    update [] _ newV = pure newV
    update (s : ss) (VStruct fs) newV = case lookup s fs of
      Nothing  -> interpError ("restorePreserved: no field " ++ s)
      Just old -> do new <- update ss old newV
                     pure (VStruct [ (n, if n == s then new else x) | (n, x) <- fs ])
    update (s : ss) (VHeader hdr) newV = case lookup s (hdrFields hdr) of
      Nothing  -> interpError ("restorePreserved: no field " ++ s)
      Just old -> do new <- update ss old newV
                     pure (VHeader hdr { hdrFields = [ (n, if n == s then new else x) | (n, x) <- hdrFields hdr ] })
    update _ _ _ = interpError "restorePreserved: path through non-struct"
