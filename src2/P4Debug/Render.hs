{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE TypeApplications #-}

-- | Concrete value + environment rendering for the MVD TUI debugger, ported
-- onto the src2 ('p4-core') runtime ('Runtime.Value' / 'Runtime.Env'). This is
-- the src2 analogue of the old @P4semantics.DebugRepl@ display helpers; only the
-- pieces the TUI consumes ('showVal' \/ 'showEnvVars') are ported — the old
-- standalone REPL\/JSON debugger is not.
module Render
  ( showVal
  , showValIndent
  , showHeaderIndent
  , showEnvVars
  ) where

import Data.Functor.Identity (Identity (..))
import Data.List (intercalate)

import Grisette.Unified (EvalModeTag (..))

import Runtime.Cell (cellToValue)
import Runtime.Env (Env (..), Loc, RuntimeState (..), Store (..), lookupMaybe)
import Runtime.Ops (someBVWidth)
import Foundation.Type (P4ErrorName (..))
import Runtime.Value (Header (..), Value (..))
import Runtime.Value.Conversion (someBVToInteger)

-- | Render a concrete value for display (indentation 0).
showVal :: Value 'C -> String
showVal = showValIndent 0

showValIndent :: Int -> Value 'C -> String
showValIndent indent = \case
  VBool d b              -> undef d ++ show b
  VBits d w              -> undef d ++ show (someBVToInteger @'C w) ++ "w" ++ show (someBVWidth w)
  VInt d _ i             -> undef d ++ show i
  VInteger d i           -> undef d ++ show i
  VString d (Identity s) -> undef d ++ show s
  VError d (Identity (P4ErrorName err)) -> undef d ++ "error." ++ err
  VVoid                  -> "void"
  VDontCare              -> "_"
  VInf                   -> "inf"
  VPacketTail _          -> "packet_tail"
  VMissingInput _ name   -> "<missing:" ++ name ++ ">"
  VRange lo hi           -> showValIndent indent lo ++ " .. " ++ showValIndent indent hi
  VVarbit d _ w len      -> undef d ++ show (someBVToInteger @'C w) ++ "[:" ++ show len ++ "]"
  VStruct fs             -> "{\n" ++ showFields indent fs ++ pad indent ++ "}"
  VHeader h              -> showHeaderIndent indent h
  VHeaderUnion name ms   ->
    name ++ " union {\n"
    ++ unlines [pad (indent + 2) ++ n ++ " = " ++ showHeaderIndent (indent + 2) h | (n, h) <- ms]
    ++ pad indent ++ "}"
  VHeaderStack size _ _ hdrs ->
    "stack[" ++ show size ++ "] [\n"
    ++ intercalate ",\n" [pad (indent + 2) ++ showValIndent (indent + 2) v | v <- hdrs]
    ++ "\n" ++ pad indent ++ "]"
  VTuple vs ->
    "(\n" ++ intercalate ",\n" [pad (indent + 2) ++ showValIndent (indent + 2) v | v <- vs]
    ++ "\n" ++ pad indent ++ ")"
  VList vs ->
    "[\n" ++ intercalate ",\n" [pad (indent + 2) ++ showValIndent (indent + 2) v | v <- vs]
    ++ "\n" ++ pad indent ++ "]"

showHeaderIndent :: Int -> Header 'C -> String
showHeaderIndent indent h =
  hdrName h ++ (if hdrValid h then "(valid)" else "(invalid)")
  ++ " {\n" ++ showFields indent (hdrFields h) ++ pad indent ++ "}"

-- | Render the live variable environment, scope by scope, resolving each name
-- through the store the evaluator reads. A dangling location or an
-- unconvertible cell is surfaced inline (never silently dropped).
showEnvVars :: RuntimeState 'C -> String
showEnvVars st = unlines (zipWith showScope [0 :: Int ..] (envVarScopes (rtEnv st)))
  where
    showScope i vars =
      "  Scope " ++ show i ++ ": "
      ++ unwords [n ++ "=" ++ renderLoc loc | (n, loc) <- vars]
    renderLoc :: Loc -> String
    renderLoc loc = case lookupMaybe (storeCells (rtStore st)) loc of
      Nothing   -> "<dangling@" ++ show loc ++ ">"
      Just cell -> either (\e -> "<cellerr:" ++ e ++ ">") showVal (cellToValue cell)

undef :: Bool -> String
undef d = if d then "" else "undef:"

pad :: Int -> String
pad n = replicate n ' '

showFields :: Int -> [(String, Value 'C)] -> String
showFields indent fs =
  unlines [pad (indent + 2) ++ n ++ " = " ++ showValIndent (indent + 2) v | (n, v) <- fs]
