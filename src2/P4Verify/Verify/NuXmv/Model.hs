{-# LANGUAGE GHC2024 #-}

-- | P4-aware symbolic packet-step system targeted at nuXmv, plus the
-- bidirectional typed symbol table that ties every emitted SMV variable to the
-- Grisette symbol it came from.
--
-- The table is built during lowering (when the Grisette symbol and its type are
-- in scope) and reused for decoding: 'sbBind' parses a trace value string for
-- one variable and binds it to the original Grisette symbol in a 'Model', so a
-- counterexample trace decodes back to Grisette values without string-matching.
module Verify.NuXmv.Model
  ( SymBinding(..)
  , SymbolTable
  , symbolDecls
  , StepStateOrigin(..)
  , StepStateVar(..)
  , StepInputSource(..)
  , StepInputVar(..)
  , StepFrozenSource(..)
  , StepFrozenVar(..)
  , StepLabel(..)
  , StepConstraintKind(..)
  , StepConstraint(..)
  , StepDomain(..)
  , FatalErrorSemantics(..)
  , UndefinedBehaviorSemantics(..)
  , AtomErrorSemantics(..)
  , StepErrorPolicy(..)
  , p4StepErrorPolicy
  , NuXmvEngine(..)
  , soundEngines
  , SymbolicStepSystem(..)
  , StepSystemAnalysis(..)
  , mkSymbolicStepSystem
  , analyzeSymbolicStepSystem
  , stepStateBindings
  , stepInputBindings
  , stepFrozenBindings
  , stepConstraintsByKind
  , stepDomainConjuncts
  , stepVariableDecls
  , stepInitAssignments
  , stepTransitionConjuncts
  , stepSpecs
  ) where

import Data.List (nub)
import qualified Data.Map.Strict as Map
import Grisette (Model)
import Verify.NuXmv.Syntax
  ( SmvAssign(..)
  , SmvExpr
  , SmvSpec
  , SmvType(..)
  , SmvVarClass(..)
  , SmvVarDecl(..)
  , bool
  , eq
  , next
  )

-- | One declared SMV variable tied to the Grisette symbol it was emitted from.
--
-- 'sbBind' receives all trace assignments for this variable and binds the
-- decoded value to its Grisette symbol in a 'Model'. A scalar variable gets a
-- single @(Nothing, valueText)@; an array variable gets one
-- @(Just index, valueText)@ per cell.
data SymBinding = SymBinding
  { sbName :: String                                              -- ^ raw symbol name (pre-'smvIdent')
  , sbType :: SmvType                                             -- ^ SMV type, for the declaration and value parsing
  , sbRole :: SmvVarClass                                         -- ^ state / input / frozen
  , sbBind :: [(Maybe Integer, String)] -> Model -> Either String Model
  }

-- | The bidirectional table: SMV name -> binding (for decode), and the bindings
-- carry their roles/types (for declaration).
type SymbolTable = [SymBinding]

-- | Emit the SMV variable declarations for a symbol table.
symbolDecls :: SymbolTable -> [SmvVarDecl]
symbolDecls =
  map (\binding -> SmvVarDecl (sbRole binding) (sbName binding) (sbType binding))

-- | Origin of an SMV state variable in the P4 machine.
data StepStateOrigin
  = StatefulLane
  deriving (Eq, Ord, Show)

-- | One persistent P4 state lane in the step system.
--
-- In the formal relation @R_P(sigma, q)@, this variable is one finite SMV array
-- encoding one stateful lane of @sigma@. @ssvNext@ gives the post-packet update;
-- @ssvInit@ gives the device-start encoding when the lane is seeded
-- (@initial_value@ / @ZeroInit@), or is 'Nothing' for an @UndefinedInit@ lane,
-- which is left unconstrained at t=0 (no SMV @init()@) and governed by @ssvNext@
-- thereafter.
data StepStateVar = StepStateVar
  { ssvName :: String
  , ssvType :: SmvType
  , ssvOrigin :: StepStateOrigin
  , ssvInit :: Maybe SmvExpr
  , ssvNext :: SmvExpr
  }
  deriving (Eq, Ord, Show)

-- | Where an input variable in @I_P(i, u)@ comes from.
data StepInputSource
  = PacketInputBytes Integer Integer
  | P4RuntimeInput
  deriving (Eq, Ord, Show)

-- | One symbolic input declared as an @IVAR@ in nuXmv.
data StepInputVar = StepInputVar
  { sivName :: String
  , sivType :: SmvType
  , sivSource :: StepInputSource
  }
  deriving (Eq, Ord, Show)

-- | Where a frozen variable comes from.
data StepFrozenSource
  = QuantifiedValueBinder String
  | FrozenRuntimeInput
  deriving (Eq, Ord, Show)

-- | One symbolic value that is fixed for an entire nuXmv run.
data StepFrozenVar = StepFrozenVar
  { sfvName :: String
  , sfvType :: SmvType
  , sfvSource :: StepFrozenSource
  }
  deriving (Eq, Ord, Show)

-- | One latched observation label. Atom labels, @bad@, and monitor labels live
-- in the SMV state and describe the packet transition that just completed.
data StepLabel = StepLabel
  { slName    :: String
  , slInitial :: Bool
  , slNext    :: SmvExpr
  }
  deriving (Eq, Ord, Show)

-- | Why a constraint is part of the packet-step transition relation.
data StepConstraintKind
  = ArrayOobExcluded
  | FiniteIndexBounds
  | RuntimeErrorExcluded
  | StrategySideCondition
  deriving (Eq, Ord, Show)

-- | One named transition-relation conjunct.
data StepConstraint = StepConstraint
  { scName :: String
  , scKind :: StepConstraintKind
  , scExpr :: SmvExpr
  }
  deriving (Eq, Ord, Show)

-- | Domain assumptions for the packet step. These are emitted as @TRANS@
-- conjuncts; for example, array out-of-bounds executions are excluded here.
newtype StepDomain = StepDomain
  { sdConstraints :: [StepConstraint]
  }
  deriving (Eq, Ord, Show)

-- | Fatal interpreter errors are represented by latching the named @bad@ label.
newtype FatalErrorSemantics = FatalSetsBadLabel String
  deriving (Eq, Ord, Show)

-- | Undefined behavior excluded from the transition relation.
data UndefinedBehaviorSemantics = UndefinedBehaviorExcludedByDomain
  deriving (Eq, Ord, Show)

-- | Atom observations on failed/error leaves evaluate to false unless the atom
-- is represented through the explicit @bad@ label.
data AtomErrorSemantics = AtomFalseUnlessBadLabel
  deriving (Eq, Ord, Show)

-- | The error policy attached to the extracted P4 step.
data StepErrorPolicy = StepErrorPolicy
  { sepFatalErrors        :: FatalErrorSemantics
  , sepUndefinedBehavior  :: UndefinedBehaviorSemantics
  , sepAtomOnFailedLeaves :: AtomErrorSemantics
  }
  deriving (Eq, Ord, Show)

p4StepErrorPolicy :: StepErrorPolicy
p4StepErrorPolicy =
  StepErrorPolicy
    { sepFatalErrors = FatalSetsBadLabel "bad"
    , sepUndefinedBehavior = UndefinedBehaviorExcludedByDomain
    , sepAtomOnFailedLeaves = AtomFalseUnlessBadLabel
    }

-- | A nuXmv verification engine. BMC is the only sound engine for a system with
-- unbounded state (SMV @integer@ lanes from counters/meters); the finite-state
-- engines (IC3, BDD) are sound only when the state is finite.
data NuXmvEngine
  = BmcEngine
  | Ic3Engine
  | BddEngine
  deriving (Eq, Ord, Show)

-- | The sound engine set for a system: BMC only when state is unbounded, all
-- three otherwise.
soundEngines :: Bool -> [NuXmvEngine]
soundEngines unbounded =
  if unbounded then [BmcEngine] else [BmcEngine, Ic3Engine, BddEngine]

-- | The explicit intermediate object for the nuXmv backend.
--
-- Extract: the adapter runs the instrumented P4 semantics once from symbolic
-- persistent state and symbolic packet/table inputs, then lowers the resulting
-- symbolic packet step into this object.
--
-- Analyze: callers inspect state/input/frozen bindings, labels, domain
-- variables, frozen variables, labels, domain constraints, specs, and the error
-- policy without re-entering the interpreter.
--
-- Synthesize: 'Verify.NuXmv.Assemble.synthesizeNuXmvModule' renders the finite
-- SMV transition relation:
--
-- @
--   init(ssvName) = ssvInit
--   next(ssvName) = ssvNext
--   init(slName)  = slInitial
--   next(slName)  = slNext
--   TRANS         = and (map scExpr sdConstraints)
-- @
data SymbolicStepSystem = SymbolicStepSystem
  { sssName        :: String
  , sssSymbolTable :: SymbolTable
  , sssStateVars   :: [StepStateVar]
  , sssInputVars   :: [StepInputVar]
  , sssFrozenVars  :: [StepFrozenVar]
  , sssLabels      :: [StepLabel]
  , sssDomain      :: StepDomain
  , sssErrorPolicy :: StepErrorPolicy
  , sssSpecs       :: [SmvSpec]
  }

-- | A compact summary of the extracted step system. This is the backend's
-- explicit Analyze phase: it inspects the paper-level object without running P4
-- semantics or emitting nuXmv syntax. 'ssaUnboundedState' is set when any state
-- variable is an SMV @integer@ (a counter/meter lane), which restricts the sound
-- engines (see 'ssaSoundEngines') to BMC.
data StepSystemAnalysis = StepSystemAnalysis
  { ssaStateVars              :: Int
  , ssaInputVars              :: Int
  , ssaFrozenVars             :: Int
  , ssaLabels                 :: Int
  , ssaDomainConstraints      :: Int
  , ssaArrayOobConstraints    :: Int
  , ssaFiniteIndexConstraints :: Int
  , ssaStrategySideConditions :: Int
  , ssaErrorPolicy            :: StepErrorPolicy
  , ssaSpecs                  :: Int
  , ssaUnboundedState         :: Bool
  , ssaSoundEngines           :: [NuXmvEngine]
  }
  deriving (Eq, Ord, Show)

mkSymbolicStepSystem
  :: String
  -> SymbolTable
  -> Map.Map String StepInputSource
  -> Map.Map String StepFrozenSource
  -> [(String, SmvExpr)]
  -> [(String, SmvExpr)]
  -> [(String, Bool, SmvExpr)]
  -> [StepConstraint]
  -> [SmvSpec]
  -> Either String SymbolicStepSystem
mkSymbolicStepSystem name table inputSources frozenSources initAssignments nextAssignments labelAssignments domainConstraints specs = do
  stateVars <- alignStateVars table initAssignments nextAssignments
  let labels =
        [ StepLabel labelName initialValue nextExpr
        | (labelName, initialValue, nextExpr) <- labelAssignments
        ]
      inputVars =
        [ StepInputVar
            { sivName = sbName binding
            , sivType = sbType binding
            , sivSource = Map.findWithDefault P4RuntimeInput (sbName binding) inputSources
            }
        | binding <- table
        , sbRole binding == SmvInputVar
        ]
      frozenVars =
        [ StepFrozenVar
            { sfvName = sbName binding
            , sfvType = sbType binding
            , sfvSource = Map.findWithDefault FrozenRuntimeInput (sbName binding) frozenSources
            }
        | binding <- table
        , sbRole binding == SmvFrozenVar
        ]
      errorPolicy = p4StepErrorPolicy
  validateStepLabels labels
  validateStepConstraints domainConstraints
  validateErrorPolicy errorPolicy labels
  pure
    SymbolicStepSystem
      { sssName = name
      , sssSymbolTable = table
      , sssStateVars = stateVars
      , sssInputVars = inputVars
      , sssFrozenVars = frozenVars
      , sssLabels = labels
      , sssDomain = StepDomain domainConstraints
      , sssErrorPolicy = errorPolicy
      , sssSpecs = specs
      }

analyzeSymbolicStepSystem :: SymbolicStepSystem -> StepSystemAnalysis
analyzeSymbolicStepSystem system =
  let unbounded = any ((== SmvInteger) . ssvType) (sssStateVars system)
  in StepSystemAnalysis
    { ssaStateVars = length (sssStateVars system)
    , ssaInputVars = length (sssInputVars system)
    , ssaFrozenVars = length (sssFrozenVars system)
    , ssaLabels = length (sssLabels system)
    , ssaDomainConstraints = length (sdConstraints (sssDomain system))
    , ssaArrayOobConstraints = length (stepConstraintsByKind ArrayOobExcluded system)
    , ssaFiniteIndexConstraints = length (stepConstraintsByKind FiniteIndexBounds system)
    , ssaStrategySideConditions = length (stepConstraintsByKind StrategySideCondition system)
    , ssaErrorPolicy = sssErrorPolicy system
    , ssaSpecs = length (sssSpecs system)
    , ssaUnboundedState = unbounded
    , ssaSoundEngines = soundEngines unbounded
    }

validateStepLabels :: [StepLabel] -> Either String ()
validateStepLabels labels =
  case duplicateName (map slName labels) of
    Just name -> Left ("duplicate step label " ++ name)
    Nothing -> Right ()

validateStepConstraints :: [StepConstraint] -> Either String ()
validateStepConstraints constraints =
  case duplicateName (map scName constraints) of
    Just name -> Left ("duplicate step constraint " ++ name)
    Nothing -> Right ()

validateErrorPolicy :: StepErrorPolicy -> [StepLabel] -> Either String ()
validateErrorPolicy policy labels =
  case sepFatalErrors policy of
    FatalSetsBadLabel name
      | name `elem` map slName labels -> Right ()
      | otherwise -> Left ("fatal error policy refers to missing label " ++ name)

alignStateVars :: SymbolTable -> [(String, SmvExpr)] -> [(String, SmvExpr)] -> Either String [StepStateVar]
alignStateVars table initAssignments nextAssignments = do
  let initNames = map fst initAssignments
      nextNames = map fst nextAssignments
      stateBinding name =
        case [binding | binding <- table, sbName binding == name] of
          [binding] | sbRole binding == SmvStateVar -> Right binding
          [_] -> Left ("state variable " ++ name ++ " is not declared as a state binding")
          [] -> Left ("state variable " ++ name ++ " has no symbol binding")
          _ -> Left ("state variable " ++ name ++ " has duplicate symbol bindings")
      missingNext = [name | name <- initNames, name `notElem` nextNames]
  case duplicateName initNames of
    Just name -> Left ("duplicate init assignment for state variable " ++ name)
    Nothing ->
      case duplicateName nextNames of
        Just name -> Left ("duplicate next assignment for state variable " ++ name)
        Nothing ->
          case missingNext of
            name : _ -> Left ("init assignment without next assignment for state variable " ++ name)
            [] ->
              traverse
                (\(name, nextExpr) -> do
                  binding <- stateBinding name
                  Right
                    StepStateVar
                      { ssvName = name
                      , ssvType = sbType binding
                      , ssvOrigin = StatefulLane
                      , ssvInit = lookup name initAssignments
                      , ssvNext = nextExpr
                      })
                nextAssignments

duplicateName :: Eq a => [a] -> Maybe a
duplicateName names =
  case [candidate | candidate <- nub names, length (filter (== candidate) names) > 1] of
    duplicate : _ -> Just duplicate
    [] -> Nothing

stepStateBindings :: SymbolicStepSystem -> SymbolTable
stepStateBindings system =
  [binding | binding <- sssSymbolTable system, sbRole binding == SmvStateVar]

stepInputBindings :: SymbolicStepSystem -> SymbolTable
stepInputBindings system =
  [binding | binding <- sssSymbolTable system, sbRole binding == SmvInputVar]

stepFrozenBindings :: SymbolicStepSystem -> SymbolTable
stepFrozenBindings system =
  [binding | binding <- sssSymbolTable system, sbRole binding == SmvFrozenVar]

stepConstraintsByKind :: StepConstraintKind -> SymbolicStepSystem -> [StepConstraint]
stepConstraintsByKind kind system =
  [constraint | constraint <- sdConstraints (sssDomain system), scKind constraint == kind]

stepDomainConjuncts :: SymbolicStepSystem -> [SmvExpr]
stepDomainConjuncts system =
  map scExpr (sdConstraints (sssDomain system))

stepVariableDecls :: SymbolicStepSystem -> [SmvVarDecl]
stepVariableDecls system =
  symbolDecls (sssSymbolTable system)
    ++ [ SmvVarDecl SmvStateVar (slName label) SmvBoolean
       | label <- sssLabels system
       ]

stepInitAssignments :: SymbolicStepSystem -> [SmvAssign]
stepInitAssignments system =
  [ SmvAssign (ssvName stateVar) initExpr
  | stateVar <- sssStateVars system
  , Just initExpr <- [ssvInit stateVar]
  ]
    ++ [ SmvAssign (slName label) (bool (slInitial label))
       | label <- sssLabels system
       ]

stepTransitionConjuncts :: SymbolicStepSystem -> [SmvExpr]
stepTransitionConjuncts system =
  [ eq (next (ssvName stateVar)) (ssvNext stateVar)
  | stateVar <- sssStateVars system
  ]
    ++ [ eq (next (slName label)) (slNext label)
       | label <- sssLabels system
       ]
    ++ stepDomainConjuncts system

stepSpecs :: SymbolicStepSystem -> [SmvSpec]
stepSpecs = sssSpecs
