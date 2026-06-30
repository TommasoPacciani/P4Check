{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE DeriveFoldable #-}
{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE DeriveDataTypeable #-}

-- | DRAFT: the pervasively-'Located' surface AST consumed by the Core
-- elaborator.
--
-- Reconstructed from @.drafts/Parser.hs@ (the producer, which is the
-- authoritative spec: it wraps every node via @located@ and threads
-- @Located Expression@ through the operator tables) and the old sparsely-located
-- @src\/P4\/Ast.hs@ (the structural base). It lives under the temporary name
-- 'Surface.Ast' to avoid colliding with the real @Ast@ module exposed by the @p4@
-- library; on integration this replaces @Ast@ and the parser is repointed here.
--
-- Difference from the real @Ast@: every sub-node of the primary sorts carries a
-- 'Located' wrapper (the parser bakes a 'Location' into each node), type
-- occurrences are @Located TypeRef@, and declaration/statement collections hold
-- @Located Declaration@ \/ @Located Statement@. The 'Located' \/ 'Location'
-- representation is identical to the real one.
module Surface.Ast where

import Text.Megaparsec (SourcePos)
import Data.Data (Data)
import Data.Typeable (Typeable)

--------------------------------------------------------------------------------
-- Source location
--------------------------------------------------------------------------------

-- | Source location (re-exported from Megaparsec, as in the real AST).
type Location = SourcePos

-- | A value with source location attached. Identical to the real AST's.
data Located a = Located
  { locPos :: Location
  , locVal :: a
  } deriving (Eq, Show, Functor, Foldable, Traversable, Data, Typeable)

--------------------------------------------------------------------------------
-- Program / declarations
--------------------------------------------------------------------------------

type Name = String

data NameRef = NameRef
  { nameRefAbsolute :: Bool
  , nameRefName :: Name
  }
  deriving (Eq, Show, Data, Typeable)

data Program = Program (Maybe Architecture) (Maybe Target) [Located Declaration]
  deriving (Eq, Show, Data, Typeable)

data Architecture = Core | V1Model | PSA | PNA | UBPF | XDP | EBPF | TNA | T2NA
  deriving (Eq, Ord, Show, Data, Typeable)

-- | The concrete device realizing an 'Architecture' (one arch maps to many
-- targets). Injected by a per-target include stub as a @$target@ marker and
-- read back here, beside the @$arch@ marker.
-- NOTE: TNA/T2NA are modeled at the architecture level against their abstract
-- target only (decisions 14–15) — there is no concrete @Tofino1@/@Tofino2@
-- device here. A concrete Tofino device rung returns only when a device-specific
-- quirk + a real STF/PTF grounding corpus justify it.
data Target = Bmv2 | PsaBmv2 | PsaDpdk | PnaBmv2 | PnaDpdk | PnaTc
            | EbpfKernel | Ubpf | Xdp
  deriving (Eq, Ord, Show, Enum, Bounded, Data, Typeable)

-- | What device behavior to model: a concrete 'Target', or the uninterpreted
-- over-approximation of any target conforming to an 'Architecture'. Never parsed
-- from a marker; the @SpecOf@ form is a verification-harness override.
data TargetChoice = Concrete Target | SpecOf Architecture
  deriving (Eq, Show, Data, Typeable)

data Declaration
  = Declaration_TypeDeclaration TypeDeclaration
  | ConstantDeclaration OptAnnotations (Located TypeRef) Name Initializer
  | ParserDeclaration ParserTypeDeclaration OptConstructorParameters ParserLocalElements ParserStates
  | Instantiation OptAnnotations (Located TypeRef) ArgumentList Name (Maybe ObjectInitializer)
  | ControlDeclaration ControlTypeDeclaration OptConstructorParameters ControlLocalDeclarations BlockStatement
  | VariableDeclaration OptAnnotations (Located TypeRef) Name OptInitializer
  | TableDeclaration OptAnnotations Name [KeyElement] [ActionRef] EntriesList [TableInitializer]
  | LiftStatement (Located Statement)
  | ActionDeclaration OptAnnotations Name ParameterList BlockStatement
  | ErrorDeclaration [Name]
  | MatchKindDeclaration [Name]
  | FunctionDeclaration OptAnnotations (Located TypeRef) Name OptTypeParameters ParameterList BlockStatement
  | ValueSetDeclaration OptAnnotations (Located TypeRef) (Located Expression) Name
  -- Extern declarations (user-defined; faithful to p4c externDeclaration).
  | ExternObjectDeclaration   OptAnnotations Name OptTypeParameters [Located MethodPrototype]
  | ExternFunctionDeclaration OptAnnotations FunctionPrototype
  | ExternForwardDeclaration  OptAnnotations Name
  deriving (Eq, Show, Data, Typeable)

-- | A @typeOrVoid name <T..> ( params )@ prototype. The return is carried as a
-- 'TypeRef' (@void@ surfaces as @BaseType VoidType@ via 'typeOrVoid').
data FunctionPrototype
  = FunctionPrototype (Located TypeRef) Name OptTypeParameters ParameterList
  deriving (Eq, Show, Data, Typeable)

-- | An extern object's method prototypes. A 'Constructor' is the prototype whose
-- name equals the extern type name and has no return type; @abstract@ methods
-- carry their body at instantiation (not modelled yet).
data MethodPrototype
  = Method         OptAnnotations FunctionPrototype   -- ^ @pure etc. live here
  | AbstractMethod OptAnnotations FunctionPrototype   -- ^ the @abstract@ form
  | Constructor    OptAnnotations Name ParameterList  -- ^ name == extern type name
  deriving (Eq, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Collections and aliases
--------------------------------------------------------------------------------

type OptAnnotations            = [Annotation]
type Annotations               = [Annotation]
type Initializer               = Located Expression
type OptInitializer            = Maybe (Located Expression)
type IsConstant                = Bool
type OptConstructorParameters  = ParameterList
type OptTypeParameters         = [Name]
type ParameterList             = [Located Parameter]
type ExpressionList            = [Located Expression]
type ArgumentList              = [Argument]
type TypeArgument              = TypeRef
type TypeArgumentList          = [Located TypeArgument]
type ObjectInitializer         = [Located Declaration]
type StructFieldList           = [Located StructField]
type ControlLocalDeclarations  = [Located Declaration]
type ParserLocalElement        = Located Declaration
type ParserLocalElements       = [Located Declaration]
type ParserStates              = [ParserState]
type ParserStatements          = [ParserStatement]
type ForInitStatements         = [ForInitStatement]
type ForUpdateStatements       = [ForUpdateStatement]
type EntryPriority             = Expression

--------------------------------------------------------------------------------
-- Tables
--------------------------------------------------------------------------------

data EntriesList = EntriesList OptAnnotations IsConstant [Entry]
  deriving (Eq, Show, Data, Typeable)

data KeyElement = KeyElement (Located Expression) Name OptAnnotations
  deriving (Eq, Show, Data, Typeable)

data ActionRef = ActionRef OptAnnotations NameRef ArgumentList Location
  deriving (Eq, Show, Data, Typeable)

data Entry = Entry IsConstant (Maybe (Located EntryPriority)) (Located Expression) ActionRef OptAnnotations
  deriving (Eq, Show, Data, Typeable)

data TableInitializer = TableInitializer OptAnnotations IsConstant Name (Located Expression)
  deriving (Eq, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Controls / parsers / blocks
--------------------------------------------------------------------------------

data ControlTypeDeclaration = ControlTypeDeclaration OptAnnotations Name OptTypeParameters ParameterList
  deriving (Eq, Show, Data, Typeable)

data ParserTypeDeclaration = ParserTypeDeclaration OptAnnotations Name OptTypeParameters ParameterList
  deriving (Eq, Show, Data, Typeable)

data BlockStatement = BlockStatement OptAnnotations [Located Declaration]
  deriving (Eq, Show, Data, Typeable)

data ParserState = ParserState OptAnnotations Location Name ParserStatements TransitionStatement
  deriving (Eq, Show, Data, Typeable)

data ParserStatement
  = ParserStatement (Located Statement)
  | DeclarationInsideParser (Located Declaration)
  deriving (Eq, Show, Data, Typeable)

type ParserSelectCase = (Location, [Located Expression], Name)

data TransitionStatement
  = EmptyTransition
  | SingleTransition Location Name
  | SelectTransition Location ExpressionList [ParserSelectCase]
  deriving (Eq, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Statements
--------------------------------------------------------------------------------

data Statement
  = Return (Maybe (Located Expression))
  | Exit
  | Break
  | Continue
  | Switch (Located Expression) [SwitchCase]
  | LiftExpression (Located Expression)
  | Assign (Located Expression) (Located Expression)
  | If (Located Expression) (Located Statement) (Maybe (Located Statement))
  | Block BlockStatement
  | For ForStatement
  | Store String (Located Expression)
  | Log String (Maybe (Located Expression))
  deriving (Eq, Show, Data, Typeable)

data SwitchCase = SwitchCase (Located Expression) (Maybe BlockStatement)
  deriving (Eq, Show, Data, Typeable)

data ForStatement
  = ForStatement OptAnnotations ForInitStatements (Located Expression) ForUpdateStatements (Located Statement)
  | ForInStatement OptAnnotations OptAnnotations (Located TypeRef) Name ForCollectionExpr (Located Statement)
  deriving (Eq, Show, Data, Typeable)

data ForInitStatement
  = ForInitVar OptAnnotations (Located TypeRef) Name OptInitializer
  | ForInitStmt (Located Statement)
  deriving (Eq, Show, Data, Typeable)

data ForUpdateStatement = ForUpdateStmt (Located Statement)
  deriving (Eq, Show, Data, Typeable)

data ForCollectionExpr
  = ForCollectionExpr (Located Expression)
  | ForCollectionRange (Located Expression) (Located Expression)
  deriving (Eq, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

data TypeRef
  = BaseType BaseType
  | TypeName NameRef
  | SpecializedType NameRef [Located TypeArgument]
  | HeaderStack (Located TypeRef) (Located Expression)
  | P4ListType (Located TypeRef)
  | TupleType [Located TypeRef]
  deriving (Eq, Show, Data, Typeable)

data BaseType
  = BoolType
  | VoidType
  | StringType
  | Varbit (Located Expression)
  | Int (Located Expression)
  | InfInt
  | Bit (Located Expression)
  deriving (Eq, Show, Data, Typeable)

data TypeDeclaration
  = HeaderTypeDeclaration OptAnnotations Name OptTypeParameters StructFieldList
  | HeaderUnionDeclaration OptAnnotations Name OptTypeParameters StructFieldList
  | StructTypeDeclaration OptAnnotations Name OptTypeParameters StructFieldList
  | EnumDeclaration OptAnnotations (Maybe (Located TypeRef)) Name [(Name, Maybe (Located Expression))]
  | TypedefDeclaration OptAnnotations (Located TypeRef) Name
  | TypedefDeclaration_nested_derivedTypeDeclaration TypeDeclaration Name
  | TypeDeclaration_ControlTypeDeclaration ControlTypeDeclaration
  | TypeDeclaration_ParserTypeDeclaration ParserTypeDeclaration
  | PackageTypeDeclaration OptAnnotations Name OptTypeParameters ParameterList
  deriving (Eq, Show, Data, Typeable)

data StructField = StructField OptAnnotations (Located TypeRef) Name
  deriving (Eq, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Arguments / parameters / annotations
--------------------------------------------------------------------------------

data Argument
  = Argument Location (Located Expression)
  | NamedArgument Location Name (Located Expression)
  deriving (Eq, Show, Data, Typeable)

data Parameter = Parameter OptAnnotations (Maybe Direction) (Located TypeRef) Name (Maybe (Located Expression))
  deriving (Eq, Show, Data, Typeable)

data Annotation
  = AnnOptional | AnnHidden | AnnPure | AnnNoSideEffects | AnnAtomic
  | AnnTableOnly | AnnDefaultOnly                 -- flags
  | AnnName Name | AnnGlobalName Name             -- string literal arg
  | AnnPriority   (Located Expression)            -- expr arg
  | AnnWeight     (Located Expression)
  | AnnFieldList  [Located Expression]
  | AnnSynchronous [Located Expression]
  | AnnMatch Name                                 -- ^ @match(kind) on a struct field (value_set member match kind, §13.6)
  | AnnOther Name [AnnotationToken]               -- inert passthrough (unmodeled / target pragmas)
  deriving (Eq, Show, Data, Typeable)

data AnnotationToken
  = ATKeyword String
  | ATInteger P4Integer
  | ATString String
  | ATOperator String
  | ATParen [AnnotationToken]
  deriving (Eq, Ord, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Expressions
--------------------------------------------------------------------------------

data Expression
  = Mask (Located Expression) (Located Expression)
  | Range (Located Expression) (Located Expression)
  | Default
  | DontCare
  | Dots
  | Literal Value
  | NameUsage NameRef
  | SpecializedName NameRef [Located TypeArgument]
  | BinaryOperation BinaryOperation (Located Expression) (Located Expression)
  | UnaryOperation UnaryOperation (Located Expression)
  | Cast (Located TypeRef) (Located Expression)
  | Ternary (Located Expression) (Located Expression) (Located Expression)
  | Call (Located Expression) TypeArgumentList ArgumentList
  | AssignWithOperation BinaryOperation (Located Expression) (Located Expression)
  | Tuple [Located Expression]
  | Slice (Located Expression) (Located Expression) (Located Expression)
  | SlicePlus (Located Expression) (Located Expression) (Located Expression)
  | SliceMinus (Located Expression) (Located Expression) (Located Expression)
  | Index (Located Expression) (Located Expression)
  | StructExpr [(Name, Located Expression)] Bool
  | ListExpr [Located Expression] Bool
  | InvalidHeader
  | ESnap String
  | EHit String
  deriving (Eq, Show, Data, Typeable)

data BinaryOperation
  = And | Or
  | Plus | Minus | Times | Div | Mod
  | SatPlus | SatMinus
  | ShiftLeft | ShiftRight
  | BAnd | BOr | BXor
  | LE | GE | LEQ | GEQ | NEQ | Eq
  | Concat | Member
  deriving (Eq, Ord, Show, Data, Typeable)

data UnaryOperation = Uplus | Uminus | Not | BNot
  deriving (Eq, Ord, Show, Data, Typeable)

data Direction = In | Out | InOut
  deriving (Eq, Ord, Show, Data, Typeable)

--------------------------------------------------------------------------------
-- Literals
--------------------------------------------------------------------------------

data P4Integer = P4Integer
  { p4IntWidth :: Maybe Width
  , p4IntBase  :: Base
  , p4IntValue :: Integer
  , p4IntText  :: String
  } deriving (Eq, Ord, Show, Data, Typeable)

data Width = Signed Integer | Unsigned Integer
  deriving (Eq, Ord, Show, Data, Typeable)

data Base = Hexadecimal | Octal | Decimal | Binary
  deriving (Eq, Ord, Show, Data, Typeable)

data Value
  = VBool Bool
  | VInt P4Integer
  | VString String
  deriving (Eq, Ord, Show, Data, Typeable)

-- | Construct a P4 integer literal (parser helper; kept for parser fidelity).
mkP4Integer :: Maybe Width -> Base -> Integer -> String -> P4Integer
mkP4Integer = P4Integer

-- | Construct a generated untyped P4 integer value.
p4IntegerValue :: Integer -> Value
p4IntegerValue value = VInt (mkP4Integer Nothing Decimal value (show value))

-- | Construct a generated untyped P4 integer expression.
p4IntLiteral :: Integer -> Expression
p4IntLiteral = Literal . p4IntegerValue
