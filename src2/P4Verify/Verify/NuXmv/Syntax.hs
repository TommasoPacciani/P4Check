{-# LANGUAGE GHC2024 #-}

-- | The nuXmv (SMV) abstract syntax + renderer for the src2 model-checking
-- backend: SMV types, expressions, variable declarations, and module assembly,
-- plus the bijective identifier escaping that lets a trace be decoded back to
-- the originating Grisette symbol.
module Verify.NuXmv.Syntax
  ( SmvType(..)
  , SmvExpr(..)
  , SmvVarClass(..)
  , SmvVarDecl(..)
  , SmvAssign(..)
  , SmvDefine(..)
  , SmvSpecKind(..)
  , SmvSpec(..)
  , SmvModule(..)
  , bool
  , int
  , word
  , signedWord
  , var
  , next
  , toInt
  , eq
  , neq
  , andE
  , orE
  , notE
  , ite
  , readArray
  , writeArray
  , constArray
  , renderModule
  , renderExpr
  , smvIdent
  , unsmvIdent
  ) where

import Data.Char (chr, isDigit, ord)
import Data.List (intercalate, nub)

data SmvType
  = SmvBoolean
  | SmvInteger
  | SmvSubrange Integer Integer
  | SmvUnsignedWord Int
  | SmvSignedWord Int
  | SmvRangeArray Integer Integer SmvType
  | SmvWordArray Int SmvType
  deriving (Eq, Ord, Show)

data SmvExpr
  = SmvVar String
  | SmvNext String
  | SmvBool Bool
  | SmvInt Integer
  | SmvUnsignedWordConst Int Integer
  | SmvSignedWordConst Int Integer
  | SmvNot SmvExpr
  | SmvAnd [SmvExpr]
  | SmvOr [SmvExpr]
  | SmvEq SmvExpr SmvExpr
  | SmvNeq SmvExpr SmvExpr
  | SmvLt SmvExpr SmvExpr
  | SmvLe SmvExpr SmvExpr
  | SmvAdd SmvExpr SmvExpr
  | SmvSub SmvExpr SmvExpr
  | SmvMul SmvExpr SmvExpr
  | SmvDiv SmvExpr SmvExpr
  | SmvMod SmvExpr SmvExpr
  | SmvShiftLeft SmvExpr SmvExpr
  | SmvShiftRight SmvExpr SmvExpr
  | SmvNeg SmvExpr
  | SmvBvAnd SmvExpr SmvExpr
  | SmvBvOr SmvExpr SmvExpr
  | SmvBvXor SmvExpr SmvExpr
  | SmvBvNot SmvExpr
  | SmvConcat SmvExpr SmvExpr
  | SmvSelect SmvExpr Int Int
  | SmvResize SmvExpr Int
  | SmvSigned SmvExpr
  | SmvUnsigned SmvExpr
  | SmvSignedWordCast Int SmvExpr
  | SmvUnsignedWordCast Int SmvExpr
  | SmvToInt SmvExpr
  | SmvBoolCast SmvExpr
  | SmvWord1 SmvExpr
  | SmvIte SmvExpr SmvExpr SmvExpr
  | SmvRead SmvExpr SmvExpr
  | SmvWrite SmvExpr SmvExpr SmvExpr
  | SmvConstArray SmvType SmvExpr
  deriving (Eq, Ord, Show)

data SmvVarClass
  = SmvStateVar
  | SmvInputVar
  | SmvFrozenVar
  deriving (Eq, Ord, Show)

data SmvVarDecl = SmvVarDecl
  { svdClass :: SmvVarClass
  , svdName  :: String
  , svdType  :: SmvType
  }
  deriving (Eq, Ord, Show)

data SmvAssign = SmvAssign
  { saTarget :: String
  , saExpr   :: SmvExpr
  }
  deriving (Eq, Ord, Show)

data SmvDefine = SmvDefine
  { sdName :: String
  , sdExpr :: SmvExpr
  }
  deriving (Eq, Ord, Show)

data SmvSpecKind
  = SmvCtlSpec
  | SmvLtlSpec
  | SmvInvarSpec
  | SmvInvarProofSpec
  deriving (Eq, Ord, Show)

data SmvSpec = SmvSpec
  { ssName :: String
  , ssKind :: SmvSpecKind
  , ssBody :: String
  }
  deriving (Eq, Ord, Show)

data SmvModule = SmvModule
  { smName        :: String
  , smVars        :: [SmvVarDecl]
  , smDefines     :: [SmvDefine]
  , smInitAssigns :: [SmvAssign]
  , smTrans       :: SmvExpr
  , smSpecs       :: [SmvSpec]
  }
  deriving (Eq, Ord, Show)

bool :: Bool -> SmvExpr
bool = SmvBool

int :: Integer -> SmvExpr
int = SmvInt

word :: Int -> Integer -> SmvExpr
word = SmvUnsignedWordConst

signedWord :: Int -> Integer -> SmvExpr
signedWord = SmvSignedWordConst

var :: String -> SmvExpr
var = SmvVar

next :: String -> SmvExpr
next = SmvNext

toInt :: SmvExpr -> SmvExpr
toInt (SmvToInt expr) = SmvToInt expr
toInt (SmvConcat (SmvUnsignedWordConst _ 0) rhs) = toInt rhs
toInt expr = SmvToInt expr

eq :: SmvExpr -> SmvExpr -> SmvExpr
eq lhs rhs
  | lhs == rhs = SmvBool True
  | otherwise = SmvEq lhs rhs

neq :: SmvExpr -> SmvExpr -> SmvExpr
neq lhs rhs
  | lhs == rhs = SmvBool False
  | otherwise = SmvNeq lhs rhs

andE :: [SmvExpr] -> SmvExpr
andE exprs =
  case filter (/= SmvBool True) exprs of
    [] -> SmvBool True
    [expr] -> expr
    xs | SmvBool False `elem` xs -> SmvBool False
       | otherwise -> SmvAnd xs

orE :: [SmvExpr] -> SmvExpr
orE exprs =
  case filter (/= SmvBool False) exprs of
    [] -> SmvBool False
    [expr] -> expr
    xs | SmvBool True `elem` xs -> SmvBool True
       | otherwise -> SmvOr xs

notE :: SmvExpr -> SmvExpr
notE (SmvBool value) = SmvBool (not value)
notE (SmvNot expr) = expr
notE expr = SmvNot expr

ite :: SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr
ite (SmvBool True) t _ = t
ite (SmvBool False) _ f = f
ite c t f | t == f = t
          | otherwise = SmvIte c t f

readArray :: SmvExpr -> SmvExpr -> SmvExpr
readArray = SmvRead

writeArray :: SmvExpr -> SmvExpr -> SmvExpr -> SmvExpr
writeArray = SmvWrite

constArray :: SmvType -> SmvExpr -> SmvExpr
constArray = SmvConstArray

renderModule :: SmvModule -> String
renderModule modul =
  unlines $
    [ "MODULE " ++ smName modul ]
      ++ renderVarBlock SmvStateVar "VAR" (smVars modul)
      ++ renderVarBlock SmvFrozenVar "FROZENVAR" (smVars modul)
      ++ renderVarBlock SmvInputVar "IVAR" (smVars modul)
      ++ renderDefineBlock (smDefines modul)
      ++ renderAssignBlock (smInitAssigns modul)
      ++ [ "TRANS"
         , indent 2 (renderExpr (smTrans modul))
         ]
      ++ concatMap renderSpec (smSpecs modul)

renderVarBlock :: SmvVarClass -> String -> [SmvVarDecl] -> [String]
renderVarBlock cls header decls =
  case [decl | decl <- nub decls, svdClass decl == cls] of
    [] -> []
    xs ->
      header : [ "  " ++ smvIdent (svdName decl) ++ " : " ++ renderType (svdType decl) ++ ";"
               | decl <- xs
               ]

renderAssignBlock :: [SmvAssign] -> [String]
renderAssignBlock [] = []
renderAssignBlock assigns =
  "ASSIGN" : [ "  init(" ++ smvIdent (saTarget assign) ++ ") := " ++ renderExpr (saExpr assign) ++ ";"
             | assign <- assigns
             ]

renderDefineBlock :: [SmvDefine] -> [String]
renderDefineBlock [] = []
renderDefineBlock defines =
  "DEFINE" : [ "  " ++ smvIdent (sdName define) ++ " := " ++ renderExpr (sdExpr define) ++ ";"
             | define <- nub defines
             ]

renderSpec :: SmvSpec -> [String]
renderSpec spec =
  [ "-- " ++ ssName spec
  , specKeyword (ssKind spec) ++ " " ++ ssBody spec
  ]
  where
    specKeyword SmvCtlSpec = "CTLSPEC"
    specKeyword SmvLtlSpec = "LTLSPEC"
    specKeyword SmvInvarSpec = "INVARSPEC"
    specKeyword SmvInvarProofSpec = "INVARSPEC"

renderType :: SmvType -> String
renderType = \case
  SmvBoolean -> "boolean"
  SmvInteger -> "integer"
  SmvSubrange low high -> show low ++ ".." ++ show high
  SmvUnsignedWord width -> "unsigned word[" ++ show width ++ "]"
  SmvSignedWord width -> "signed word[" ++ show width ++ "]"
  SmvRangeArray low high elemType -> "array " ++ show low ++ ".." ++ show high ++ " of " ++ renderType elemType
  SmvWordArray indexWidth elemType -> "array word[" ++ show indexWidth ++ "] of " ++ renderType elemType

renderExpr :: SmvExpr -> String
renderExpr = \case
  SmvVar name -> smvIdent name
  SmvNext name -> "next(" ++ smvIdent name ++ ")"
  SmvBool True -> "TRUE"
  SmvBool False -> "FALSE"
  SmvInt value -> show value
  SmvUnsignedWordConst width value -> "0ud" ++ show width ++ "_" ++ show value
  SmvSignedWordConst width value
    | value < 0 -> "-0sd" ++ show width ++ "_" ++ show (abs value)
    | otherwise -> "0sd" ++ show width ++ "_" ++ show value
  SmvNot expr -> "!" ++ parens expr
  SmvAnd exprs -> joinInfix "&" exprs
  SmvOr exprs -> joinInfix "|" exprs
  SmvEq lhs rhs -> bin "=" lhs rhs
  SmvNeq lhs rhs -> bin "!=" lhs rhs
  SmvLt lhs rhs -> bin "<" lhs rhs
  SmvLe lhs rhs -> bin "<=" lhs rhs
  SmvAdd lhs rhs -> bin "+" lhs rhs
  SmvSub lhs rhs -> bin "-" lhs rhs
  SmvMul lhs rhs -> bin "*" lhs rhs
  SmvDiv lhs rhs -> bin "/" lhs rhs
  SmvMod lhs rhs -> bin "mod" lhs rhs
  SmvShiftLeft lhs rhs -> bin "<<" lhs rhs
  SmvShiftRight lhs rhs -> bin ">>" lhs rhs
  SmvNeg expr -> "-" ++ parens expr
  SmvBvAnd lhs rhs -> bin "&" lhs rhs
  SmvBvOr lhs rhs -> bin "|" lhs rhs
  SmvBvXor lhs rhs -> bin "xor" lhs rhs
  SmvBvNot expr -> "!" ++ parens expr
  SmvConcat lhs rhs -> bin "::" lhs rhs
  SmvSelect expr high low -> parens expr ++ "[" ++ show high ++ ":" ++ show low ++ "]"
  SmvResize expr targetWidth -> "resize(" ++ renderExpr expr ++ ", " ++ show targetWidth ++ ")"
  SmvSigned expr -> "signed(" ++ renderExpr expr ++ ")"
  SmvUnsigned expr -> "unsigned(" ++ renderExpr expr ++ ")"
  SmvSignedWordCast width expr -> "signed word[" ++ show width ++ "](" ++ renderExpr expr ++ ")"
  SmvUnsignedWordCast width expr -> "unsigned word[" ++ show width ++ "](" ++ renderExpr expr ++ ")"
  SmvToInt expr -> "toint(" ++ renderExpr expr ++ ")"
  SmvBoolCast expr -> "bool(" ++ renderExpr expr ++ ")"
  SmvWord1 expr -> "word1(" ++ renderExpr expr ++ ")"
  SmvIte c t f -> "case " ++ renderExpr c ++ " : " ++ renderExpr t ++ "; TRUE : " ++ renderExpr f ++ "; esac"
  SmvRead array index -> "READ(" ++ renderExpr array ++ ", " ++ renderExpr index ++ ")"
  SmvWrite array index value ->
    "WRITE(" ++ renderExpr array ++ ", " ++ renderExpr index ++ ", " ++ renderExpr value ++ ")"
  SmvConstArray ty value ->
    "CONSTARRAY(" ++ renderType ty ++ ", " ++ renderExpr value ++ ")"
  where
    bin op lhs rhs = parens lhs ++ " " ++ op ++ " " ++ parens rhs
    joinInfix op exprs = intercalate (" " ++ op ++ " ") (map parens exprs)
    parens expr =
      case expr of
        SmvVar {} -> renderExpr expr
        SmvNext {} -> renderExpr expr
        SmvBool {} -> renderExpr expr
        SmvInt {} -> renderExpr expr
        SmvUnsignedWordConst {} -> renderExpr expr
        SmvSignedWordConst {} -> renderExpr expr
        SmvRead {} -> renderExpr expr
        SmvConstArray {} -> renderExpr expr
        SmvSelect {} -> renderExpr expr
        _ -> "(" ++ renderExpr expr ++ ")"

smvIdent :: String -> String
smvIdent raw =
  "v" ++ concatMap encodeChar raw
  where
    encodeChar c =
      "_c" ++ show (ord c)

unsmvIdent :: String -> Maybe String
unsmvIdent ('v':encoded) =
  decode encoded
  where
    decode [] =
      Just []
    decode ('_':'c':rest) =
      let (digits, suffix) = span isDigit rest
      in case digits of
          [] -> Nothing
          _ ->
            (chr (read digits) :) <$> decode suffix
    decode _ =
      Nothing
unsmvIdent _ =
  Nothing

indent :: Int -> String -> String
indent n text =
  unlines [replicate n ' ' ++ line | line <- lines text]
