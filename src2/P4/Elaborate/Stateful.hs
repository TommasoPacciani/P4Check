-- | Shared helpers for elaborating stateful externs (register / counter /
-- meter / direct_counter / direct_meter, plus arch-specific kin like ebpf's
-- @CounterArray@) into 'ExternInstance' records.
--
-- This module sits BELOW the per-architecture 'ArchElab' instances and
-- ABOVE 'Elaborate.Decl' / 'Elaborate' / 'Elaborate.Base'. The 'ArchElab'
-- method 'elabStatefulExtern' (declared on 'Elaborate.ArchElab') is
-- implemented in each architecture module by routing the surface
-- 'P4.Instantiation' through one of the per-shape helpers below.
--
-- Direct counters/meters produce @Indexing.Direct@ with a placeholder
-- 'cKeyWidth'; the actual cell array is dimensioned at instantiate time
-- (Driver.seedOne) from the owner table's runtime mode + 'tblSize'. The
-- owner-table link lives in 'Core.Decl.Table.tblPropertySection.tpsCounter'
-- (where the spec puts it: @psa_direct_counter@ / @counters@ is a TABLE
-- property), not on the 'ExternInstance'. See §3 of
-- @.plans/p4c/extern-instance-refactor.md@ for the spec grounding.
module Elaborate.Stateful
  ( -- * Per-shape elaborators (the typical entry points used by
    --   'Arch/V1Model.hs' / 'Arch/PSA.hs')
    elabRegisterFromArgs
  , elabCounterEnumStyle
  , elabMeterEnumStyle
  , elabDirectCounterEnumStyle
  , elabDirectMeterEnumStyle
  , elabCounterRawCount
    -- * Low-level helpers (exported for arch-specific shapes that don't fit
    --   the canonical four — e.g. ebpf's @CounterArray(max_index, sparse)@).
  , readSizeArg
  , readEnumMemberArg
  , readInitialValueArg
  , registerElemType
  , buildRegisterCarrier
  , buildCounterCarrier
  , buildMeterCarrier
  , directCounterCarrierPlaceholder
  , directMeterCarrierPlaceholder
  ) where

import           Data.Map.Strict (Map)
import           Control.Monad.Except (throwError)
import           Grisette.Unified (EvalModeTag(..))
import qualified Surface.Ast as P4
import           Foundation.Type (VType(..), ValType, resolveCPName)
import           Runtime.Value (Value)
import           Foundation.Stateful
                   ( Carrier(..), CounterRepr(..), MeterMode, Indexing(..)
                   , StatefulKind(..), statefulSchemaId
                   , lanesOfType, keyWidthForSize, meterCellType )
import           Runtime.Stateful.Instance (ExternInstance(..), CellShape(..))
import           Runtime.Env (ExternType)
import           Elaborate (ElabBase, TypeError(..), TypeScope(..), BindingTime(..), requireVal, ensureGround)
import           Elaborate.Decl (resolveType, tsLeafEnv, tsCtkInt, readObjectAnnotations)
import           Elaborate.CompileTime (foldExpr)

--------------------------------------------------------------------------------
-- Argument readers (positional; defaults follow today's 'schemaDepth' style).
--------------------------------------------------------------------------------

-- | Strip an 'Argument'/'NamedArgument' wrapper to its underlying expression.
argExpr :: P4.Argument -> P4.Expression
argExpr (P4.Argument _ e)        = P4.locVal e
argExpr (P4.NamedArgument _ _ e) = P4.locVal e

-- | Read positional arg 0 as a compile-time-known 'Integer' (the universal
-- @size@ slot for indexed registers/counters/meters; spec-required ctk per
-- P4-16 §sec-parameterization).
readSizeArg :: TypeScope -> P4.Name -> [P4.Argument] -> ElabBase Integer
readSizeArg sc instN = \case
  (a : _) -> tsCtkInt sc (argExpr a)
  []      -> throwError (Unsupported ("stateful object '" ++ instN ++ "' has no size argument"))

-- | Read positional arg @n@ as a member-access expression (e.g.
-- @CounterType.PACKETS@), returning the member name. Direct
-- counters/meters use position 0 for the type enum; indexed
-- counters/meters use position 1.
readEnumMemberArg :: P4.Name -> Int -> [P4.Argument] -> ElabBase P4.Name
readEnumMemberArg instN n args = case drop n (map argExpr args) of
  (P4.BinaryOperation P4.Member _ r : _)
    | P4.NameUsage (P4.NameRef _ mem) <- P4.locVal r -> pure mem
  _ -> throwError (Unsupported ("stateful object '" ++ instN
                                 ++ "': missing or non-enum-member argument at position "
                                 ++ show n))

-- | Read positional arg @n@ as a compile-time-known 'Value' (the optional
-- @initial_value@ slot for PSA's two-arg @Register@ overload). 'Nothing' if
-- the slot is absent (one-arg overload). The expected element type is the
-- caller's responsibility to validate against the returned value.
readInitialValueArg :: TypeScope -> P4.Name -> Int -> [P4.Argument] -> ElabBase (Maybe (Value 'C))
readInitialValueArg sc instN n args = case drop n (map argExpr args) of
  []    -> pure Nothing
  (e:_) -> do
    (bt, mv) <- foldExpr (tsLeafEnv sc) e
    case mv of
      Just _ | bt <= Ctk -> pure mv
      _ -> throwError (CompileTimeEvalError
            ("register '" ++ instN ++ "': initial_value not compile-time known: " ++ show e))

--------------------------------------------------------------------------------
-- Type-arg resolution and carrier construction.
--------------------------------------------------------------------------------

-- | Resolve a register's element type from the instantiation's specialized
-- type ref. Both v1model's @register<T>@ and PSA's @Register<T,S>@ put the
-- element type at type-arg position 0.
registerElemType :: TypeScope -> P4.Name -> P4.Located P4.TypeRef -> ElabBase ValType
registerElemType sc instN (P4.Located _ tref) = case tref of
  P4.SpecializedType _ (t : _) -> ensureGround (P4.locPos t) =<< requireVal (P4.locPos t) =<< resolveType sc (P4.locVal t)
  _ -> throwError (Unsupported ("register '" ++ instN
                                 ++ "': missing element-type argument"))

-- | Build a register's 'Carrier'. Lanes come from 'lanesOfType' on the
-- resolved element type; cell-index width is derived from the program-supplied
-- @size@ ctor arg.
buildRegisterCarrier :: P4.Name -> Integer -> ValType -> Either String Carrier
buildRegisterCarrier instN size elemTy = do
  lanes <- lanesOfType elemTy
  pure Carrier
    { cId       = statefulSchemaId StatefulRegister instN
    , cKeyWidth = keyWidthForSize size
    , cElemType = Just elemTy
    , cLanes    = lanes
    }

-- | Build an indexed counter's 'Carrier' (lane-less; cell content is hidden
-- behind 'CounterRepr' which lives on the 'CellShape').
buildCounterCarrier :: P4.Name -> Integer -> Carrier
buildCounterCarrier instN size = Carrier
  { cId       = statefulSchemaId StatefulCounter instN
  , cKeyWidth = keyWidthForSize size
  , cElemType = Nothing
  , cLanes    = []
  }

-- | Build an indexed meter's 'Carrier' (lane-ful: the cell is the colour-marker
-- bucket state, seeded/read through the shared struct cell path).
buildMeterCarrier :: P4.Name -> Integer -> Carrier
buildMeterCarrier instN size = Carrier
  { cId       = statefulSchemaId StatefulMeter instN
  , cKeyWidth = keyWidthForSize size
  , cElemType = Just meterCellType
  , cLanes    = either error id (lanesOfType meterCellType)
  }

-- | Build a direct counter's placeholder 'Carrier'. The cell array is
-- dimensioned at instantiate time (Driver.seedOne) from the owner table's
-- runtime mode + 'tblSize' (§3); 'cKeyWidth' here is a sentinel 1 because
-- the elaborator does not know the owner table's size. The Driver replaces
-- this carrier with one of correct width when seeding the persistent state.
directCounterCarrierPlaceholder :: P4.Name -> Carrier
directCounterCarrierPlaceholder instN = Carrier
  { cId       = statefulSchemaId StatefulCounter instN
  , cKeyWidth = 1                       -- placeholder; corrected at seedOne
  , cElemType = Nothing
  , cLanes    = []
  }

-- | Build a direct meter's placeholder 'Carrier' (same convention as
-- 'directCounterCarrierPlaceholder').
directMeterCarrierPlaceholder :: P4.Name -> Carrier
directMeterCarrierPlaceholder instN = Carrier
  { cId       = statefulSchemaId StatefulMeter instN
  , cKeyWidth = 1                       -- placeholder; corrected at seedOne
  , cElemType = Nothing
  , cLanes    = []
  }

--------------------------------------------------------------------------------
-- Per-shape elaborators (the typical entry points).
--------------------------------------------------------------------------------

-- | Assemble an 'ExternInstance' from a stateful instantiation: the
-- kind-specific carrier, type arguments, and cell shape, plus the instance's
-- identity name and its resolved control-plane name (from its @\@name@).
externInstance
  :: P4.Name -> P4.OptAnnotations -> StatefulKind -> Carrier -> [ValType] -> CellShape
  -> ExternInstance
externInstance instN anns kind carrier tyArgs shape = ExternInstance
  { eiCarrier  = carrier
  , eiKind     = kind
  , eiName     = instN
  , eiCPName   = resolveCPName (readObjectAnnotations anns) instN
  , eiTypeArgs = tyArgs
  , eiShape    = shape
  }

-- | Elaborate a @register<T>(size [, initial_value])@ instantiation. Both
-- v1model's 1-arg form and PSA's 2-arg overload are handled: a missing
-- second arg yields @RegisterCell size Nothing@; a present one yields
-- @RegisterCell size (Just v)@ after a compile-time evaluation.
elabRegisterFromArgs
  :: Map P4.Name ExternType
  -> TypeScope
  -> P4.Declaration
  -> ElabBase ExternInstance
elabRegisterFromArgs _ets sc (P4.Instantiation anns tref args instN _) = do
  elemTy <- registerElemType sc instN tref
  size   <- readSizeArg sc instN args
  mInit  <- readInitialValueArg sc instN 1 args
  carrier <- case buildRegisterCarrier instN size elemTy of
    Right c -> pure c
    Left e  -> throwError (Unsupported e)
  pure (externInstance instN anns StatefulRegister carrier [elemTy] (RegisterCell size mInit))
elabRegisterFromArgs _ _ _ =
  throwError (Unsupported "elabRegisterFromArgs: expected Instantiation declaration")
-- @(size, CounterType.MEMBER)@ in arg positions 0 and 1; the arch's enum
-- table maps the member name to a 'CounterRepr'.
elabCounterEnumStyle
  :: [(P4.Name, CounterRepr)]
  -> Map P4.Name ExternType
  -> TypeScope
  -> P4.Declaration
  -> ElabBase ExternInstance
elabCounterEnumStyle reprTable _ets sc (P4.Instantiation anns _ args instN _) = do
  size    <- readSizeArg sc instN args
  enumMem <- readEnumMemberArg instN 1 args
  repr    <- lookupEnum "counter" instN reprTable enumMem
  pure (externInstance instN anns StatefulCounter (buildCounterCarrier instN size) []
                       (CounterCell (Indexed size) repr))
elabCounterEnumStyle _ _ _ _ =
  throwError (Unsupported "elabCounterEnumStyle: expected Instantiation declaration")

-- | Elaborate an @indexed meter@ instantiation.
elabMeterEnumStyle
  :: [(P4.Name, MeterMode)]
  -> Map P4.Name ExternType
  -> TypeScope
  -> P4.Declaration
  -> ElabBase ExternInstance
elabMeterEnumStyle modeTable _ets sc (P4.Instantiation anns _ args instN _) = do
  size    <- readSizeArg sc instN args
  enumMem <- readEnumMemberArg instN 1 args
  mode    <- lookupEnum "meter" instN modeTable enumMem
  pure (externInstance instN anns StatefulMeter (buildMeterCarrier instN size) []
                       (MeterCell (Indexed size) mode))
elabMeterEnumStyle _ _ _ _ =
  throwError (Unsupported "elabMeterEnumStyle: expected Instantiation declaration")

-- | Elaborate a @direct_counter(CounterType.MEMBER)@ instantiation. The
-- enum-member arg sits at position 0; there is no @size@ ctor arg (cell
-- count is dimensioned at instantiate from the owner table's tblSize).
elabDirectCounterEnumStyle
  :: [(P4.Name, CounterRepr)]
  -> P4.Declaration
  -> ElabBase ExternInstance
elabDirectCounterEnumStyle reprTable (P4.Instantiation anns _ args instN _) = do
  enumMem <- readEnumMemberArg instN 0 args
  repr    <- lookupEnum "direct_counter" instN reprTable enumMem
  pure (externInstance instN anns StatefulCounter (directCounterCarrierPlaceholder instN) []
                       (CounterCell Direct repr))
elabDirectCounterEnumStyle _ _ =
  throwError (Unsupported "elabDirectCounterEnumStyle: expected Instantiation declaration")

-- | Elaborate a @direct_meter<T>(MeterType.MEMBER)@ instantiation.
elabDirectMeterEnumStyle
  :: [(P4.Name, MeterMode)]
  -> P4.Declaration
  -> ElabBase ExternInstance
elabDirectMeterEnumStyle modeTable (P4.Instantiation anns _ args instN _) = do
  enumMem <- readEnumMemberArg instN 0 args
  mode    <- lookupEnum "direct_meter" instN modeTable enumMem
  pure (externInstance instN anns StatefulMeter (directMeterCarrierPlaceholder instN) []
                       (MeterCell Direct mode))
elabDirectMeterEnumStyle _ _ =
  throwError (Unsupported "elabDirectMeterEnumStyle: expected Instantiation declaration")

-- | Look up an enum-member name in the arch's repr/mode table; loud error
-- on miss (the surface name does not denote a known counter type or meter
-- mode for this architecture).
lookupEnum
  :: String                       -- ^ extern kind (for diag, e.g. "counter")
  -> P4.Name                      -- ^ instance name (for diag)
  -> [(P4.Name, a)]               -- ^ arch's enum table
  -> P4.Name                      -- ^ surface enum-member name
  -> ElabBase a
lookupEnum kind instN tbl mem = case lookup mem tbl of
  Just v  -> pure v
  Nothing -> throwError (Unsupported (kind ++ " '" ++ instN
                          ++ "': unrecognised enum-member '" ++ mem ++ "'"))

-- | Elaborate a non-enum counter where the cell width is fixed by the
-- architecture (ebpf's @CounterArray(max_index, sparse)@ — cells are a single
-- @bit<32>@ regardless of ctor args, per counter-model.md CM-CONFIRM-1).
-- Subsequent arg slots beyond @max_index@ (e.g. @sparse@) are not consulted
-- here; the architecture's runtime semantics ignores them.
elabCounterRawCount
  :: Integer        -- ^ cell width (e.g. 32 for ebpf)
  -> TypeScope
  -> P4.Declaration
  -> ElabBase ExternInstance
elabCounterRawCount w sc (P4.Instantiation anns _ args instN _) = do
  size <- readSizeArg sc instN args
  pure (externInstance instN anns StatefulCounter (buildCounterCarrier instN size) []
                       (CounterCell (Indexed size) (RawCount w)))
elabCounterRawCount _ _ _ =
  throwError (Unsupported "elabCounterRawCount: expected Instantiation declaration")
