{-# LANGUAGE DeriveDataTypeable #-}

-- | The control-plane program IR: the table-mutation language a controller runs
-- between packets, expressed as Core's 'EArch' extension exactly as each
-- architecture embeds its externs (see 'V1Ext'). A control-plane program is
-- therefore an ordinary Core 'Block' instantiated at this extension
-- ('CPProgram'), reusing Core's imperative control flow (if/for/block/assign)
-- and the whole expression language verbatim; only the table operations are new.
module ControlPlane
  ( CPExt(..)
  , CPProgram
  , havocAll
  ) where

import Data.Data (Data)
import Text.Megaparsec.Pos (initialPos)

import Core (ActionRef, Block, Entry, Expr(..), KeysetPattern, Stmt(..), StmtF(..), ExprF(..), Ann(..))
import Surface.Ast (Name)
import Foundation.Type (ExprTy(..))

-- | The control-plane "architecture" extension: its externs are the table
-- operations. Add\/Remove\/Modify are the entries-model commands; Havoc (re-choose
-- a table's contents) and Skip (no-op) are the model-agnostic ones — the only two
-- available in the actions model. Match keys, entries, and actions reuse the Core
-- entry vocabulary ('Entry'\/'KeysetPattern'\/'ActionRef'), so their payload
-- expressions are ordinary Core 'Expr's evaluated by the shared evaluator.
-- Remove\/Modify carry the optional entry priority (the @largest_priority_wins@
-- numeric priority) so an entry is identified by key + priority, as in P4Runtime.
data CPExt
  = CPAdd    !Name !(Entry CPExt)                            -- ^ install an entry
  | CPRemove !Name ![KeysetPattern CPExt] !(Maybe (Expr CPExt))
                                                             -- ^ remove the entry matching a key (+ priority)
  | CPModify !Name ![KeysetPattern CPExt] !(Maybe (Expr CPExt)) !(ActionRef CPExt)
                                                             -- ^ re-point a matched key (+ priority) to a new action
  | CPSetDefault !Name !(ActionRef CPExt)                    -- ^ set a table's default action (entries model)
  | CPSetMeter !Name ![Expr CPExt]                           -- ^ set a meter instance's rate/burst parameters
  | CPHavoc  !Name                                           -- ^ re-choose a table's contents arbitrarily
  | CPHavocAll                                               -- ^ re-choose every table's contents arbitrarily (symbolic abstraction)
  | CPAddValueSet    !Name !(KeysetPattern CPExt)            -- ^ install a value_set member (NO semantics yet; S8)
  | CPRemoveValueSet !Name !(KeysetPattern CPExt)            -- ^ remove a value_set member (NO semantics yet; S8)
  | CPSkip                                                   -- ^ no-op
  deriving (Eq, Show, Data)

-- | One controller \"epoch\": Core statements over the control-plane extension.
type CPProgram = Block CPExt

-- | The symbolic-abstraction epoch program: re-choose every table's contents
-- arbitrarily ('CPHavocAll'). Run epoch-0-only it pins one symbolic control
-- plane across the trace; run every epoch it refreshes per packet.
havocAll :: CPProgram
havocAll = [ Stmt loc (SExpr (Expr (Ann TVoid loc) (EArch CPHavocAll))) ]
  where loc = initialPos "<control-plane>"
