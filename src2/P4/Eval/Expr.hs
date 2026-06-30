{-# LANGUAGE GHC2024 #-}

module Eval.Expr
  ( evalExprWith
  , demand
  , readVarCell
  , constBitWidth
  , meterColorWidth
  , ctVT
  ) where

import Data.Functor.Identity (Identity(..))

import Grisette
  ( SExpr(Atom, List, NumberAtom), bv, con, mrgReturn, mrgSingle, symNot
  , toCon, toSym, withMetadata, (.&&), (.||) )
import qualified Grisette.Unified as U

import qualified Core as C
import Core (Stateful(..))
import qualified Surface.Ast as CA
import Eval.Call (invokeCallableWith)
import Eval.LValue (stackFieldName, stackLValueName)
import Eval.Types (EvalArchExt(..), EvalOps(..), LRef(..), LStep(..))
import Runtime.BinOp (evalBinOp)
import Runtime.Cast (castValue, coerceToType)
import Runtime.Cell (cellToValue)
import Runtime.Context (currentStaticEnv, lookupStaticCompileTimeValue)
import Runtime.Env
  ( EvalCStep, EvalI, interpError, lookupConfig, varValues, rtSnapshots
  , scAfterExtract, scTables, Cell(..), lookupMaybe
  , EvalContext(..), TableDenotation(..) )
import Runtime.Extern
  ( registerReadById, registerWriteById, counterCountById, directCounterCountById
  , meterExecuteById, meterExecuteAwareById, directMeterRead )
import Runtime.FieldAccess (evalFieldAccess)
import Runtime.Fresh (defaultValueFromType, realizeLeafRead)
import Runtime.HeaderStack
  ( headerStackPushFront, headerStackPopFront, headerStackMethodCount, invalidateHeader )
import Runtime.Monad (ControlAbort(..), askEvalContext, get, throwControl)
import Runtime.Packet
  ( emitValue, validateExtractVarbitValue, extractWidth_, canRead, cursorAdd
  , readPacketValueWithVarbit_, advanceWidth_, findVarbitMaxWidth, shiftBitsUp )
import Runtime.Stateful (lookupStatefulSchema)
import Runtime.Stateful.Instance (eiName)
import Foundation.Stateful (unStatefulSchemaId)
import Runtime.Target (UndefSite(..))
import Foundation.Type
  ( ExprTy(..), InterpError(AssumptionViolated), P4Error(..), P4ErrorName(..)
  , VType(..), ValType )
import Runtime.Value (Header(..), Value(..), conjoinLeafDef)
import Runtime.Value.Conversion (someBVToInteger, vBitsToSymInteger, intToSomeBV)
import qualified Runtime.ValueOps as VO

-- | Read a variable's value by unshredding its store cell (the P3 inverse of
-- the shred at declaration/assignment).
readVarCell :: forall mode. EvalCStep mode
            => String -> EvalI mode (Value mode)
readVarCell n = do
  cell <- lookupConfig varValues n
  v    <- either interpError mrgReturn (cellToValue cell)
  -- Realize-at-read (spec §"Reading uninitialized values…"): a scalar leaf whose
  -- definedness bit is (known) False is an uninitialized read, realized through
  -- the target's verdict here, NOT seeded eagerly at the declaration — so a local
  -- assigned before it is read (def-bit True) is returned untouched and never
  -- realizes. Composite vars pass through; their leaves realize at field read.
  realizeLeafRead UninitVar n v

-- | Force an architecture-input value at a USE site. A 'VMissingInput' sentinel
-- (the 'Strict'-policy marker for an unprovided arch-input field, D2/D8) raises
-- a MissingInput error here — at its first real use (an operator operand, a
-- condition, a match/select key) — naming the field. Merely COPYING a value
-- (a field/name read, an assignment, a struct move) does not force it, so an
-- unprovided-but-unused field never errors. Under 'Permissive' no sentinel is
-- ever created, so 'demand' is a no-op there. In 'S the monadic bind has already
-- resolved the union to a single constructor on each path before 'demand'
-- inspects it, so the error is path-qualified like any other 'interpError'.
demand :: forall mode. EvalCStep mode => Value mode -> EvalI mode (Value mode)
demand (VMissingInput ty nm) = interpError ("MissingInput: " ++ nm ++ " : " ++ show ty)
demand v                     = mrgReturn v

evalExprWith :: forall x mode. (EvalArchExt x, EvalCStep mode)
             => EvalOps x mode -> C.Expr x -> EvalI mode (Value mode)
evalExprWith ops (C.Expr ann node) = case node of
  -- Literals: the resolved type lives in the annotation (no width inference).
  C.ELit (C.LBool b)   -> mrgReturn (VBool (toSym True) (toSym b))
  C.ELit (C.LInt v)    -> mrgReturn $ case ty of
    TVal (TBits w)  -> VBits (toSym True) (bv (fromInteger w) v)
    TVal (TInt w)   -> VInt (toSym True) w (toSym v)
    _               -> VInteger (toSym True) (toSym v)
  C.ELit (C.LString s) -> mrgReturn $
    U.withMode @mode (VString True (Identity s)) (VString (con True) (mrgSingle s))

  -- Resolved names: read from the value scope.
  C.EName (C.BVar n)   -> readVarCell n
  -- A top-level @const@ folded at elaboration lives in the static compile-time
  -- value map; a local (block-scoped) @const@ is lowered to 'S.SVarDecl' and so
  -- lives in the runtime value scope — consult the former, then fall back.
  C.EName (C.BConst n) -> lookupStaticCompileTimeValue n >>= maybe (readVarCell n) mrgReturn

  -- Enum / error constants. A serializable enum carries its underlying width in
  -- the annotation; a plain enum falls back to an unbounded integer value.
  C.EEnum _ _ v -> mrgReturn $ case ty of
    TVal (TEnum _ _ (Just (TBits w))) -> VBits (toSym True) (bv (fromInteger w) v)
    TVal (TEnum _ _ (Just (TInt w)))  -> VInt (toSym True) w (toSym v)
    _                                 -> VInteger (toSym True) (toSym v)
  C.EError name -> mrgReturn $
    U.withMode @mode
      (VError True (Identity (P4ErrorName name)))
      (VError (con True) (mrgSingle (P4ErrorName name)))

  -- An instance reference is a compile-time object handle (pipeline wiring),
  -- never a runtime value: the driver consumes it structurally. Reaching it in
  -- value evaluation is a bug, so fail loud rather than fabricate a value.
  C.EInstance n -> interpError ("Eval: EInstance '" ++ n ++ "' is a compile-time object reference, not a runtime value")

  -- A packet reference is a handle, not a value: it is consumed only in argument
  -- position ('resolveArg' -> 'BHandle (HPacket role)'). Reaching value evaluation
  -- means a packet leaked into a value context, which the elaborator prevents.
  C.EPacket role -> interpError ("Eval: a packet handle (" ++ show role ++ ") is not a runtime value")

  -- An inline instantiation is likewise a compile-time object handle, consumed
  -- by the §18.2 instance-graph evaluator; it never reaches value evaluation.
  C.EConstruct t _ _ -> interpError ("Eval: EConstruct '" ++ t ++ "' is a compile-time inline instantiation, not a runtime value")

  -- A control-plane action-data hole appears only as a direct table-action
  -- argument and is resolved there by 'runActionRef'; it never reaches generic
  -- value evaluation. Reaching it is a bug, so fail loud (cf. 'EInstance').
  C.ECPData act prm -> interpError
    ("Eval: ECPData (control-plane data for " ++ C.refName act ++ "." ++ prm
       ++ ") is a table-action argument hole, consumed by runActionRef, not a runtime value")

  -- '&&' / '||' short-circuit (P4-16 §8.6): the RHS is evaluated only when the
  -- LHS does not already decide the result, so side effects in the RHS are
  -- skipped. Definedness follows the lazy-boolean lattice: a defined-false LHS
  -- makes '&&' defined-false regardless of the RHS, a defined-true LHS makes
  -- '||' defined-true; otherwise the result is defined iff both operands are.
  C.EBin CA.And l r -> do
    lv <- evalExpr l >>= demand
    case lv of
      VBool aDef aVal -> U.mrgIf @mode aVal
        (do rv <- evalExpr r >>= demand
            case rv of
              VBool bDef bVal -> mrgReturn (VBool (aDef .&& bDef) bVal)
              _               -> interpError "Eval: && right operand is not boolean")
        (mrgReturn (VBool aDef (toSym False)))
      _ -> interpError "Eval: && left operand is not boolean"
  C.EBin CA.Or l r -> do
    lv <- evalExpr l >>= demand
    case lv of
      VBool aDef aVal -> U.mrgIf @mode aVal
        (mrgReturn (VBool aDef (toSym True)))
        (do rv <- evalExpr r >>= demand
            case rv of
              VBool bDef bVal -> mrgReturn (VBool (aDef .&& bDef) bVal)
              _               -> interpError "Eval: || right operand is not boolean")
      _ -> interpError "Eval: || left operand is not boolean"

  -- Operators: reuse the existing value-level semantics.
  C.EBin op l r -> do
    lv <- evalExpr l >>= demand
    rv <- evalExpr r >>= demand
    evalBinOp op lv rv
  C.EShiftInt op l amt -> do
    lv <- evalExpr l >>= demand
    VO.shiftByKnownInteger (VO.KThrow interpError) op lv amt
  C.EUn CA.Uplus e -> evalExpr e          -- unary plus is the identity (no demand, per prior semantics)
  C.EUn op e -> do                        -- '!', '~', unary '-': delegate to the shared value kernel
    ev <- evalExpr e >>= demand
    VO.unOp (VO.KThrow interpError) op ev

  C.ECast   e -> do ev <- evalExpr e >>= demand
                    case ty of TVal t -> castValue ev t
                               _      -> interpError "Eval: cast target is not a value type"
  C.ECoerce e -> do ev <- evalExpr e >>= demand
                    case ty of TVal t -> coerceToType t ev
                               _      -> interpError "Eval: coercion target is not a value type"
  C.ETernary c t e -> do
    cv <- evalExpr c >>= demand
    case cv of
      VBool _ b -> U.mrgIf @mode b (evalExpr t) (evalExpr e)
      _         -> interpError "Eval: ternary condition is not boolean"
  C.ETuple es -> do vs <- mapM evalExpr es; mrgReturn (VTuple vs)

  -- Bit slice e[hi:lo]; bounds are compile-time (Int in the node).
  C.ESlice base hi lo -> do
    bval <- evalExpr base >>= demand
    VO.slice (VO.KThrow interpError) bval hi lo

  -- Field read (struct / header / union / stack pseudo-field), with the
  -- existing header-validity warning behaviour.
  C.EField base f -> do
    bv' <- evalExpr base
    evalFieldAccess (Just loc) bv' f

  -- Header-stack pseudo-field read (.next/.last/.size/.lastIndex); evalFieldAccess
  -- already implements these over a VHeaderStack.
  C.EStackField sf base -> do
    bv' <- evalExpr base
    evalFieldAccess (Just loc) bv' (stackFieldName sf)

  -- Header-stack index read hs[i]: resolve the stack's location and read the
  -- element via the carrier (a symbolic index is one array select).
  C.EIndex base idx -> do
    ref    <- eoResolveLValue ops base
    idxVal <- evalExpr idx >>= demand
    symIdx <- vBitsToSymInteger idxVal
    case ref of
      LRef bloc bsteps -> eoReadLRef ops (LRef bloc (bsteps ++ [LIndex symIdx loc (stackLValueName base)]))
      LDiscard         -> interpError "Eval: index into don't-care"

  -- Header validity test / set. setValid/setInvalid mutate the header in place,
  -- so the updated header is written back through the receiver l-value.
  C.EIsValid e -> do
    hv <- evalExpr e
    case hv of
      VHeader hdr            -> mrgReturn (VBool (toSym True) (hdrValid hdr))
      VHeaderUnion _ members -> mrgReturn
        (VBool (toSym True) (foldr (.||) (toSym False) [hdrValid h | (_, h) <- members]))
      _ -> interpError "Eval: isValid on a non-header/header-union value"
  C.ESetValid valid e -> do
    hv <- evalExpr e
    case hv of
      VHeader hdr
        -- setValid(): the header becomes valid with UNINITIALIZED fields, but is
        -- idempotent on an already-valid header (assigned fields survive). The
        -- faithful rule is therefore conditional on the PRIOR validity:
        -- new field def = old field def && was-valid.
        | valid     -> do eoAssign ops e (VHeader hdr
                            { hdrValid  = toSym True
                            , hdrFields = [ (n, conjoinLeafDef (hdrValid hdr) v)
                                          | (n, v) <- hdrFields hdr ] })
                          mrgReturn VVoid
        -- setInvalid(): only flips validity; field bits are irrelevant (a field
        -- read of an invalid header gates as undefined via the validity fold).
        | otherwise -> do eoAssign ops e (VHeader hdr { hdrValid = toSym False })
                          mrgReturn VVoid
      -- A header union has no setValid; setInvalid invalidates every member.
      VHeaderUnion name members
        | not valid -> do eoAssign ops e (VHeaderUnion name [(n, invalidateHeader h) | (n, h) <- members])
                          mrgReturn VVoid
        | otherwise -> interpError "Eval: setValid on a header union is not allowed"
      _ -> interpError "Eval: setValid/setInvalid on a non-header value"

  -- Set / match expressions that have a direct value representation.
  C.ERange lo hi -> do lv <- evalExpr lo; hv <- evalExpr hi; mrgReturn (VRange lv hv)
  C.EMask v m    -> do vv <- evalExpr v; mv <- evalExpr m; mrgReturn (VTuple [vv, mv])  -- v &&& m
  C.EDontCare    -> mrgReturn VDontCare

  -- Instrumentation snapshot read. A per-step capture ('rtSnapshots') wins; a
  -- miss falls back to the read-only per-run seeds ('ecSnapshotSeeds' — the
  -- @forall@ binders), which survive the per-step reset. Absent from both is a
  -- harness/elaboration-consistency bug, surfaced loudly.
  C.ESnap n -> do
    cfg <- get
    case lookupMaybe (rtSnapshots cfg) n of
      Just v  -> mrgReturn v
      Nothing -> do
        ctx <- askEvalContext
        case lookupMaybe (ecSnapshotSeeds ctx) n of
          Just v  -> mrgReturn v
          Nothing -> interpError ("ESnap: snapshot not found: " ++ show n)

  -- Header-stack push_front/pop_front: mutate the stack (write back through the
  -- receiver l-value), returning void.
  C.EStackMethod meth stackE countE -> do
    stackVal <- evalExpr stackE
    countVal <- evalExpr countE
    let lbl = case meth of
          C.SMPushFront -> "push_front"
          C.SMPopFront  -> "pop_front"
    count <- headerStackMethodCount lbl countVal
    case stackVal of
      VHeaderStack size nextIdx elemType headers -> do
        updated <- case meth of
          C.SMPushFront -> headerStackPushFront size nextIdx elemType headers count
          C.SMPopFront  -> headerStackPopFront  size nextIdx elemType headers count
        eoAssign ops stackE updated
        mrgReturn VVoid
      _ -> interpError "Eval: push_front/pop_front on a non-header-stack value"

  -- Packet methods (core.p4 packet_in / packet_out). The cursor/extraction
  -- primitives come from Packet.hs; this mirrors Expression.hs's orchestration.
  C.EEmit e -> evalExpr e >>= emitValue @mode

  C.EExtract dstE mSizeE -> do
    dstVal <- evalExpr dstE
    -- The varbit size is a runtime @bit<32>@ (spec): evaluate it to a symbolic
    -- integer ℓ rather than forcing it compile-time-known. ℓ is stored symbolic
    -- in the VVarbit and is the length-as-boundary (lvalue-model.md §6).
    mVarbitSize <- traverse (\se -> evalExpr se >>= vBitsToSymInteger) mSizeE
    let doExtract = do
          let width = extractWidth_ mVarbitSize dstVal
          ok <- canRead @mode width
          U.mrgIf @mode ok
            (do updatedVal <- readPacketValueWithVarbit_ @mode mVarbitSize dstVal
                cursorAdd @mode width
                eoAssign ops dstE updatedVal
                staticEnv <- currentStaticEnv @mode
                case scAfterExtract staticEnv of
                  Just hook -> hook updatedVal
                  Nothing   -> mrgReturn ()
                mrgReturn updatedVal)
            (throwControl (AbortReject PacketTooShort))
    case mVarbitSize of
      Nothing  -> doExtract
      Just ell -> U.withMode @mode
        -- Concrete ℓ: the existing concrete validation (ParserInvalidArgument /
        -- HeaderTooShort) applies unchanged.
        (case validateExtractVarbitValue dstVal ell of
           Just err -> throwControl (AbortReject err)
           Nothing  -> doExtract)
        -- Symbolic ℓ: reject (HeaderTooShort) when ℓ exceeds the declared
        -- maximum W; the byte-alignment check is omitted (a dynamic ℓ from a
        -- field such as IPv4 IHL is byte-aligned by construction).
        (U.mrgIf @mode
           (maybe (toSym False) (\m -> ell U..> fromInteger m) (findVarbitMaxWidth dstVal))
           (throwControl (AbortReject (NamedP4Error (P4ErrorName "HeaderTooShort"))))
           doExtract)

  C.EExtractDiscard t mSizeE -> case mSizeE of
    Just _  -> interpError
      "Eval: packet.extract<T>(_, size): discard varbit extract is not implemented"
    Nothing -> do
      shapeVal <- defaultValueFromType @mode "extract" t
      advanceWidth_ @mode (extractWidth_ Nothing shapeVal)

  C.ELookahead -> do
    shapeVal <- defaultValueFromType @mode "lookahead" (ctVT ty)
    let width = extractWidth_ Nothing shapeVal
    ok <- canRead @mode width
    U.mrgIf @mode ok
      (readPacketValueWithVarbit_ @mode Nothing shapeVal)
      (throwControl (AbortReject PacketTooShort))

  C.EAdvance bitsE -> do
    sizeVal <- evalExpr bitsE
    w <- constBitWidth sizeVal
    advanceWidth_ @mode (fromInteger w)

  -- Shared register/counter/meter grammar (identical across arches). The
  -- StatefulSchemaId-keyed cores live in Extern.hs; Core supplies the schema's
  -- canonical 'ssName' as the diagnostic / fresh-symbol seed (the AST path
  -- threads its own call-site name instead; see TODO(symarray) in Extern.hs).
  C.EState st -> case st of
    SRegisterRead schema idxE -> do
      let sid = C.schemaIdOf schema
      idx  <- evalExpr idxE >>= demand
      seed <- eiName <$> lookupStatefulSchema @mode sid
      registerReadById @mode (Just loc) seed sid idx
    SRegisterWrite schema idxE valE -> do
      let sid = C.schemaIdOf schema
      idx  <- evalExpr idxE >>= demand
      v    <- evalExpr valE >>= demand
      seed <- eiName <$> lookupStatefulSchema @mode sid
      registerWriteById @mode (Just loc) seed sid idx v
      mrgReturn VVoid
    SCounterCount schema mIdxE -> do
      let sid = C.schemaIdOf schema
      case mIdxE of
        Just idxE -> do
          idx <- evalExpr idxE
          counterCountById @mode sid idx
          mrgReturn VVoid
        Nothing -> do
          seed <- eiName <$> lookupStatefulSchema @mode sid
          directCounterCountById @mode seed sid
          mrgReturn VVoid
    SMeterExecute schema mIdxE mColE -> do
      let sid = C.schemaIdOf schema
      case mIdxE of
        Just idxE -> case mColE of
          Nothing -> do
            idx <- evalExpr idxE
            ord <- meterExecuteById @mode sid idx
            meterColorValue @mode ty ord
          Just colE -> do
            idx  <- evalExpr idxE
            colV <- evalExpr colE
            pre  <- ordinalFromColorValue @mode (C.exprType colE) colV
            ord  <- meterExecuteAwareById @mode sid idx pre
            meterColorValue @mode ty ord
        Nothing -> interpError "meter execute: direct (table-owned) meter cells are modeled in a later slice"
    SDirectMeterRead schema -> do
      let sid = C.schemaIdOf schema
      w <- meterColorWidth ty
      directMeterRead @mode (unStatefulSchemaId sid) w

  -- This architecture's extern grammar.
  C.EArch ext -> evalArchExt loc ext

  -- User function / action call (copy-in/out calling convention, §6.8).
  C.ECall name args -> invokeCallableWith ops loc (C.refName name) args

  -- core.p4 empty action: a no-op returning void.
  C.ENoAction -> mrgReturn VVoid

  -- table.apply(): resolve the control-local table denotation (knot-tied into
  -- the current static scope by the binding pass) and run it for this call site.
  C.ETableApply siteId name -> do
    sc <- currentStaticEnv @mode
    case lookup (C.refName name) (scTables sc) of
      Just denote -> tdApply denote siteId
      Nothing     -> interpError ("Eval: unresolved table '" ++ C.refName name ++ "' @ " ++ show loc)

  -- core.p4 parser verify(cond, error): on a false condition, reject the parse
  -- with the named error (§13.7); otherwise a no-op returning void. The reject
  -- propagates as 'AbortReject', caught at the parser-apply boundary.
  C.EVerify condE errName -> do
    cv <- evalExpr condE
    case cv of
      VBool _ b -> U.mrgIf @mode b
        (mrgReturn VVoid)
        (throwControl (AbortReject (NamedP4Error (P4ErrorName errName))))
      _ -> interpError "Eval: verify condition is not boolean"

  -- Deferred (ported next):
  --   ELength (no AST handler to port; fails loud until its semantics are fixed),
  --   ETableApply, EHit.
  --   (EDefault has no value form, as in the AST interpreter.)
  _ -> eoNotYetEval ops "this Core expression node (effectful/env-dependent)" loc
  where
    evalExpr = eoExpr ops
    ty  = C.aType ann
    loc = C.aLoc ann

-- | A compile-time-known bit count from a packet size operand (@advance(n)@ /
-- varbit @extract(hdr, n)@). Mirrors the AST interpreter's size handling: a
-- symbolic size is rejected (must be compile-time known).
constBitWidth :: forall mode. EvalCStep mode
              => Value mode -> EvalI mode Integer
constBitWidth v = case v of
  VInteger _ i -> U.withMode @mode
    (mrgReturn i)
    (maybe (interpError msg) mrgReturn (toCon i))
  VBits _ bits -> U.withMode @mode
    (mrgReturn (someBVToInteger @mode bits))
    (maybe (interpError msg) mrgReturn (toCon (someBVToInteger @mode bits)))
  _ -> interpError "Eval: packet size operand must be an integer"
  where msg = "Eval: packet size must be compile-time known"

-- | Meter color width from the meter op's result l-value type (@bit<W>@, or a
-- serializable enum backed by @bit<W>@); used by SMeterExecute/SDirectMeterRead.
meterColorWidth :: forall mode. EvalCStep mode
                => ExprTy -> EvalI mode Int
meterColorWidth = \case
  TVal (TBits w)                    -> mrgReturn (fromInteger w)
  TVal (TEnum _ _ (Just (TBits w))) -> mrgReturn (fromInteger w)
  t -> interpError $ "Eval: meter color type must be bit<W> or a bit-backed enum, got: " ++ show t

-- | The symbolic value of a named meter-colour enum member (e.g. @GREEN@),
-- failing loud if the colour type's enum lacks it.
meterEnumMember :: forall mode. EvalCStep mode
                => [(String, Integer)] -> String -> EvalI mode (U.GetInteger mode)
meterEnumMember members nm =
  maybe (interpError ("Eval: meter colour enum has no '" ++ nm ++ "' member"))
        (\v -> mrgReturn (toSym v :: U.GetInteger mode))
        (lookup nm members)

-- | Resolve a meter result's colour ordinal (0 = Green, 1 = Yellow, 2 = Red) to
-- the on-the-wire value of its result type. A meter-colour enum (PSA/PNA plain
-- @*_MeterColor_t@, or a Tofino serializable @MeterColor_t@) maps each ordinal to
-- the member's value by name; the value is carried as the same runtime shape the
-- enum literal would take ('VInteger' for a plain enum, 'VBits'/'VInt' for a
-- serializable one). A bare @bit<W>@ result (v1model @execute_meter@) carries the
-- ordinal directly.
meterColorValue :: forall mode. EvalCStep mode
                => ExprTy -> U.GetInteger mode -> EvalI mode (Value mode)
meterColorValue ty ord = case ty of
  TVal (TEnum _ members munder) -> do
    g <- meterEnumMember @mode members "GREEN"
    y <- meterEnumMember @mode members "YELLOW"
    r <- meterEnumMember @mode members "RED"
    let code = U.symIte @mode (ord U..== litI 0) g (U.symIte @mode (ord U..== litI 1) y r)
    case munder of
      Nothing        -> mrgReturn (VInteger (toSym True) code)                              -- plain enum: ordinal value
      Just (TBits w) -> mrgReturn (VBits (toSym True) (intToSomeBV @mode w code))
      Just (TInt w)  -> mrgReturn (VInt (toSym True) w code)
      Just other     -> interpError ("Eval: meter colour enum has an unsupported underlying type: " ++ show other)
  TVal (TBits w) -> mrgReturn (VBits (toSym True) (intToSomeBV @mode w ord))                -- bare bit<W>: ordinal directly
  t              -> interpError ("Eval: meter result type must be a colour enum or bit<W>, got: " ++ show t)
  where litI n = toSym (n :: Integer) :: U.GetInteger mode

-- | Map a meter pre-colour value (the colour-aware @execute@ argument) back to a
-- 'MeterColor' ordinal (0 = Green, 1 = Yellow, 2 = Red): the inverse of
-- 'meterColorValue'. A colour enum matches its member values by name (anything
-- other than Green/Yellow is treated as Red, the catch-all); a bare @bit<W>@
-- colour carries the ordinal directly. The incoming value is the program's own
-- colour shape ('VInteger' for a plain enum, 'VBits'/'VInt' for a serializable
-- one or a bare @bit<W>@).
ordinalFromColorValue :: forall mode. EvalCStep mode
                      => ExprTy -> Value mode -> EvalI mode (U.GetInteger mode)
ordinalFromColorValue cty v = do
  code <- case v of
            VInteger _ i -> mrgReturn i
            VInt _ _ i   -> mrgReturn i
            VBits _ b    -> mrgReturn (someBVToInteger @mode b)
            _            -> interpError "Eval: meter pre-colour is not a scalar colour value"
  case cty of
    TVal (TEnum _ members _) -> do
      g <- meterEnumMember @mode members "GREEN"
      y <- meterEnumMember @mode members "YELLOW"
      mrgReturn (U.symIte @mode (code U..== g) (litI 0) (U.symIte @mode (code U..== y) (litI 1) (litI 2)))
    TVal (TBits _) -> mrgReturn code
    t              -> interpError ("Eval: meter pre-colour type must be a colour enum or bit<W>, got: " ++ show t)
  where litI n = toSym (n :: Integer) :: U.GetInteger mode

-- | The value type carried by a node annotation. Table keys, params, and other
-- value positions are value-typed by elaboration; a non-value here is a broken
-- elaboration invariant (loud, never a silent fallback).
ctVT :: ExprTy -> ValType
ctVT (TVal t) = t
ctVT et       = error ("Eval: expected a value type, got: " ++ show et)
