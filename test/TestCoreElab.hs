{-# LANGUAGE LambdaCase #-}

-- | Sanity tests for the Core bidirectional elaborator (the @coredraft@
-- sublibrary). These are deliberately small, hand-built 'Core.Ast' programs fed
-- through 'elabProgram' (instantiated at the extern-free 'Void' architecture),
-- asserting that valid programs elaborate and that each ill-typed program is
-- rejected with the expected 'TypeError'.
--
-- They lock in the typing/soundness fixes from the QA pass (see
-- @.plans/active/types/progress.md@ "QA review — typing/soundness fix list").
module Main (main) where

import Data.Void (Void)
import Text.Megaparsec (SourcePos, initialPos)

import Test.Tasty
import Test.Tasty.HUnit

import Core.Ast
import Core.Elaborate (TypeError(..))
import Core.ElaborateProgram (elabProgram)
import qualified Core.Decl as D

--------------------------------------------------------------------------------
-- Harness
--------------------------------------------------------------------------------

-- | Elaborate a program at the extern-free (Void) architecture.
runElab :: Program -> Either TypeError (D.Program Void)
runElab = elabProgram

-- | The program must elaborate successfully.
ok :: TestName -> Program -> TestTree
ok name p = testCase name $ case runElab p of
  Right _ -> pure ()
  Left e  -> assertFailure ("expected success, got error: " ++ show e)

-- | The program must be rejected by an error satisfying the predicate.
bad :: TestName -> (TypeError -> Bool) -> Program -> TestTree
bad name predE p = testCase name $ case runElab p of
  Left e | predE e   -> pure ()
         | otherwise -> assertFailure ("rejected, but with the wrong error: " ++ show e)
  Right _            -> assertFailure "expected a type error, but elaboration succeeded"

--------------------------------------------------------------------------------
-- Smart constructors (every Core.Ast node is pervasively Located)
--------------------------------------------------------------------------------

sp :: SourcePos
sp = initialPos "test"

l :: a -> Located a
l = Located sp

-- Expressions ----------------------------------------------------------------

eInt :: Integer -> Located Expression           -- untyped int literal
eInt n = l (Literal (p4IntegerValue n))

eBitLit :: Integer -> Integer -> Located Expression   -- bit<w> literal
eBitLit w n = l (Literal (VInt (mkP4Integer (Just (Unsigned w)) Decimal n (show n))))

eBool :: Bool -> Located Expression
eBool b = l (Literal (VBool b))

eName :: Name -> Located Expression
eName = l . NameUsage

eMember :: Located Expression -> Name -> Located Expression
eMember b f = l (BinaryOperation Member b (eName f))

eBin :: BinaryOperation -> Located Expression -> Located Expression -> Located Expression
eBin op a b = l (BinaryOperation op a b)

eNeg :: Located Expression -> Located Expression
eNeg = l . UnaryOperation Uminus

eCall :: Located Expression -> [Argument] -> Located Expression
eCall callee args = l (Call callee [] args)

eIndex :: Located Expression -> Located Expression -> Located Expression
eIndex b i = l (Index b i)

arg :: Located Expression -> Argument
arg = Argument sp

namedArg :: Name -> Located Expression -> Argument
namedArg = NamedArgument sp

-- Types ----------------------------------------------------------------------

tBit :: Integer -> Located TypeRef
tBit w = l (BaseType (Bit (eInt w)))

tName :: Name -> Located TypeRef
tName = l . TypeName

tVoid :: Located TypeRef
tVoid = l (BaseType VoidType)

tStack :: Located TypeRef -> Integer -> Located TypeRef
tStack et n = l (HeaderStack et (eInt n))

-- Statements -----------------------------------------------------------------

sAssign :: Located Expression -> Located Expression -> Located Declaration
sAssign lhs rhs = liftS (l (Assign lhs rhs))

sExpr :: Located Expression -> Located Declaration
sExpr e = liftS (l (LiftExpression e))

liftS :: Located Statement -> Located Declaration
liftS s = l (LiftStatement s)

-- Declarations ---------------------------------------------------------------

dVar :: Located TypeRef -> Name -> Located Declaration
dVar t n = l (VariableDeclaration [] t n Nothing)

dConst :: Located TypeRef -> Name -> Located Expression -> Located Declaration
dConst t n e = l (ConstantDeclaration [] t n e)

dStruct :: Name -> Located Declaration
dStruct n = l (Declaration_TypeDeclaration (StructTypeDeclaration [] n [] []))

dHeader :: Name -> Located Declaration
dHeader n = l (Declaration_TypeDeclaration (HeaderTypeDeclaration [] n [] []))

dError :: [Name] -> Located Declaration
dError ns = l (ErrorDeclaration ns)

dAction :: Name -> [Located Declaration] -> Located Declaration
dAction n body = l (ActionDeclaration [] n [] (BlockStatement [] body))

-- | @void f(in bit<8> a, in bit<8> b) {}@ — a fixed two-parameter function used
-- by the named-argument tests.
dFunAB :: Located Declaration
dFunAB = l (FunctionDeclaration [] tVoid "f" []
              [ l (Parameter [] (Just In) (tBit 8) "a" Nothing)
              , l (Parameter [] (Just In) (tBit 8) "b" Nothing) ]
              (BlockStatement [] []))

-- | @register<bit<32>>() r;@
dRegister :: Name -> Located Declaration
dRegister n = l (Instantiation [] (l (SpecializedType "register" [tBit 32])) [] n Nothing)

prog :: [Located Declaration] -> Program
prog = Program Nothing

-- Wrap statements in a single action "test".
actProg :: [Located Declaration] -> [Located Declaration] -> Program
actProg tops body = prog (tops ++ [dAction "test" body])

--------------------------------------------------------------------------------
-- Predicates on TypeError
--------------------------------------------------------------------------------

isDuplicateDecl, isNotAnLValue, isBadReceiver, isBadStatefulMethod,
  isBadShiftAmount, isNonNumeric, isBadMember, isDuplicateArgName,
  isUnknownArgName, isBadHeaderStack, isArgCountMismatch :: TypeError -> Bool
isDuplicateDecl      = \case DuplicateDecl{}      -> True; _ -> False
isNotAnLValue        = \case NotAnLValue{}        -> True; _ -> False
isBadReceiver        = \case BadReceiver{}        -> True; _ -> False
isBadStatefulMethod  = \case BadStatefulMethod{}  -> True; _ -> False
isBadShiftAmount     = \case BadShiftAmount{}     -> True; _ -> False
isNonNumeric         = \case NonNumeric{}         -> True; _ -> False
isBadMember          = \case BadMember{}          -> True; _ -> False
isDuplicateArgName   = \case DuplicateArgName{}   -> True; _ -> False
isUnknownArgName     = \case UnknownArgName{}     -> True; _ -> False
isBadHeaderStack     = \case BadHeaderStack{}     -> True; _ -> False
isArgCountMismatch   = \case ArgCountMismatch{}   -> True; _ -> False

--------------------------------------------------------------------------------
-- Tests
--------------------------------------------------------------------------------

main :: IO ()
main = defaultMain $ testGroup "Core elaborator sanity"
  [ testGroup "valid programs elaborate"
      [ ok "empty program" (prog [])
      , ok "error is a first-class type (#19)"
           (actProg [] [ dVar (tName "error") "e" ])
      , ok "constant shift by a literal (#13)"
           (actProg [] [ dVar (tBit 8) "x"
                       , sAssign (eName "x") (eBin ShiftLeft (eName "x") (eInt 2)) ])
      , ok "verify with a declared error member (#11)"
           (actProg [ dError ["Foo"] ]
                    [ sExpr (eCall (eName "verify")
                              [ arg (eBool True), arg (eMember (eName "error") "Foo") ]) ])
      , ok "named arguments, all known (#17)"
           (actProg [ dFunAB ]
                    [ sExpr (eCall (eName "f")
                              [ namedArg "a" (eBitLit 8 1), namedArg "b" (eBitLit 8 2) ]) ])
      ]
  , testGroup "ill-typed programs are rejected"
      [ bad "duplicate type declarations (#18)" isDuplicateDecl
            (prog [ dStruct "S", dStruct "S" ])
      , bad "duplicate top-level constants (#18)" isDuplicateDecl
            (prog [ dConst (tBit 8) "c" (eBitLit 8 1)
                  , dConst (tBit 8) "c" (eBitLit 8 2) ])
      , bad "assignment to a literal is not an l-value (#4)" isNotAnLValue
            (actProg [] [ sAssign (eBitLit 8 1) (eBitLit 8 2) ])
      , bad "isValid on a non-header receiver (#2)" isBadReceiver
            (actProg [] [ dVar (tBit 8) "x"
                        , sExpr (eCall (eMember (eName "x") "isValid") []) ])
      , bad "count() on a register, not a counter (#3)" isBadStatefulMethod
            (actProg [ dRegister "r" ]
                     [ sExpr (eCall (eMember (eName "r") "count") []) ])
      , bad "negative shift amount (#13)" isBadShiftAmount
            (actProg [] [ dVar (tBit 8) "x"
                        , sAssign (eName "x")
                                  (eBin ShiftLeft (eName "x") (eNeg (eInt 1))) ])
      , bad "header-stack index must be numeric (#14)" isNonNumeric
            (actProg [ dHeader "H" ]
                     [ dVar (tStack (tName "H") 4) "hs"
                     , sExpr (eIndex (eName "hs") (eBool True)) ])
      , bad "header stack with a non-header element (#15)" isBadHeaderStack
            (actProg [] [ dVar (tStack (tBit 8) 4) "hs" ])
      , bad "header stack with non-positive size (#15)" isBadHeaderStack
            (actProg [ dHeader "H" ] [ dVar (tStack (tName "H") 0) "hs" ])
      , bad "verify with an undeclared error member (#11)" isBadMember
            (actProg [] [ sExpr (eCall (eName "verify")
                            [ arg (eBool True), arg (eMember (eName "error") "Nope") ]) ])
      , bad "duplicate named argument (#17)" isDuplicateArgName
            (actProg [ dFunAB ]
                     [ sExpr (eCall (eName "f")
                         [ namedArg "a" (eBitLit 8 1), namedArg "a" (eBitLit 8 2) ]) ])
      , bad "unknown named argument (#17)" isUnknownArgName
            (actProg [ dFunAB ]
                     [ sExpr (eCall (eName "f")
                         [ namedArg "a" (eBitLit 8 1), namedArg "c" (eBitLit 8 2) ]) ])
      , bad "generic type-argument arity mismatch (#6)" isArgCountMismatch
            (actProg [ l (Declaration_TypeDeclaration
                           (StructTypeDeclaration [] "Box" ["T"]
                              [ l (StructField [] (tName "T") "v") ])) ]
                     [ dVar (l (SpecializedType "Box" [tBit 8, tBit 16])) "b" ])
      ]
  ]
