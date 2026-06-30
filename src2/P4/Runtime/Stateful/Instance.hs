{-# LANGUAGE DataKinds #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE StandaloneDeriving #-}

-- | Elaborated stateful-extern instances (register / counter / meter).
--
-- @ExternInstance@ is the elaborator's product for an extern instantiation: it
-- composes the runtime 'Carrier' (lane storage descriptor) with the
-- arch-resolved 'CellShape' (kind-specific cell metadata: register
-- size + optional initial value, counter / meter indexing + representation).
--
-- Lives in a sibling module to 'Foundation.Stateful' rather than alongside
-- 'Carrier' because @CellShape@ references @Value 'C@ (for the
-- compile-time-evaluated register @initial_value@) and 'Runtime.Value' already
-- depends on 'Foundation.Stateful' — so this is the only direction the
-- import can go without forming a cycle.
module Runtime.Stateful.Instance
  ( ExternInstance(..)
  , CellShape(..)
  , eiStaticSize
  ) where

import GHC.Generics (Generic)
import Grisette.Unified (EvalModeTag(..))

import Foundation.Stateful
  ( Carrier
  , CounterRepr
  , Indexing(..)
  , MeterMode
  , StatefulKind
  )
import Foundation.Type (ValType, CPName(..))
import Runtime.Value (Value)

-- | Arch-resolved kind-specific cell metadata.
--
-- * 'RegisterCell' — 1-arg ctor (@register(size)@) yields @Just size@ + 'Nothing';
--   2-arg ctor (@register(size, initial_value)@) yields @Just size@ + 'Just' the
--   compile-time-evaluated initial value (P4-16 §sec-parameterization mandates
--   constructor arguments evaluate to compile-time-known values, so the @Value 'C@
--   is total here).
-- * 'CounterCell' — 'Direct' for @DirectCounter@ (cells = owner table entries,
--   §sec-direct-counter), 'Indexed n' for the indexed @Counter@ (size from the
--   ctor's first arg).
-- * 'MeterCell'   — same shape as 'CounterCell' but with 'MeterMode'.
data CellShape
  = RegisterCell !Integer !(Maybe (Value 'C))
  | CounterCell  !Indexing !CounterRepr
  | MeterCell    !Indexing !MeterMode
  deriving (Generic)

deriving instance Show CellShape

-- | An elaborated extern instantiation. Static-only — sits inside
-- 'scStatefulSchemas' and is consulted by the runtime via the lookup keyed by
-- 'cId' on its carrier; never merged.
data ExternInstance = ExternInstance
  { eiCarrier  :: !Carrier
  , eiKind     :: !StatefulKind
  , eiName     :: !String       -- P4 surface name (P4.Surface.Ast.Name = String)
  , eiCPName   :: !CPName
  , eiTypeArgs :: ![ValType]       -- saturated type arguments (e.g. register's @<T>@)
  , eiShape    :: !CellShape
  }
  deriving (Generic)

deriving instance Show ExternInstance

-- | The statically-known cell-array size, for the @0 .. size-1@ bounds check on
-- indexed reads/writes/executes. A 'Direct' counter/meter has no
-- program-supplied size (it is dimensioned at 'Driver.instantiate' from its
-- owner table), so it reports 0 here — its dispatch path never indexes.
eiStaticSize :: ExternInstance -> Integer
eiStaticSize ei = case eiShape ei of
  RegisterCell n _          -> n
  CounterCell (Indexed n) _ -> n
  CounterCell Direct _      -> 0
  MeterCell (Indexed n) _   -> n
  MeterCell Direct _        -> 0
