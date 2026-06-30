{-# LANGUAGE OverloadedStrings #-}
-- | Quick test for toSTF formatting
module Main where

import P4semantics.Counterexample
import qualified STF.Ast as STF
import Data.Word (Word8)

main :: IO ()
main = do
  putStrLn "=== Testing toSTF ==="
  putStrLn ""

  -- Test 1: Simple entry with exact match
  let entry1 = STF.TableEntry
        { STF.teTableName = "MyIngress.ipv4_lpm"
        , STF.tePriority = 100
        , STF.teKeys = [STF.MatchKey (STF.MatchKeyName "hdr.ipv4.dstAddr") (STF.MatchValue 0x0a000001 Nothing)]
        , STF.teAction = "MyIngress.forward"
        , STF.teActionArgs = [STF.ActionArg "port" 2]
        }

  -- Test 2: Entry with LPM mask
  let entry2 = STF.TableEntry
        { STF.teTableName = "MyIngress.ipv4_lpm"
        , STF.tePriority = 50
        , STF.teKeys = [STF.MatchKey (STF.MatchKeyName "hdr.ipv4.dstAddr") (STF.MatchValue 0x0a000000 (Just 0xffffff00))]
        , STF.teAction = "MyIngress.forward"
        , STF.teActionArgs = [STF.ActionArg "port" 1, STF.ActionArg "mac" 0xaabbccdd]
        }

  -- Test 3: Entry with no args
  let entry3 = STF.TableEntry
        { STF.teTableName = "c.t"
        , STF.tePriority = 0
        , STF.teKeys = [STF.MatchKey (STF.MatchKeyName "e") (STF.MatchValue 0 Nothing)]
        , STF.teAction = "c.a"
        , STF.teActionArgs = []
        }

  let testCex = Counterexample
        { cexPacket = [0x45, 0x00, 0x00, 0x28, 0x0a, 0x00, 0x00, 0x01] :: [Word8]
        , cexTableEntries = [entry1, entry2, entry3]
        }

  putStrLn "Generated STF:"
  putStrLn "----------------------------------------"
  putStrLn (toSTF testCex)
  putStrLn "----------------------------------------"
  putStrLn ""
  putStrLn "Expected format (from p4testgen examples):"
  putStrLn "  add <table> <priority> <key>:0x<val>[/<mask>] <action>(<arg>:<val>)"
  putStrLn "  packet <port> <hex>"
