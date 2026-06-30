-- | Slice-1 checkpoint for the differential test generator ('STF.TestGen').
--
-- A forwarding v1model program with one exact-match table is symbolically
-- explored under the open-by-default input + @CPByActions Fixed@ control plane;
-- the generator must emit at least two distinct, self-validating STFs (the
-- hit/forward and the miss/drop behaviours). Each returned STF was already
-- replayed back through 'STF.Run' inside 'generateTests', so a non-empty 'Right'
-- IS the green self-validation; the test additionally asserts the hit+drop split
-- is covered.
module Main (main) where

import System.IO (hClose, hPutStr)
import System.IO.Temp (withSystemTempFile)
import Test.Tasty
import Test.Tasty.HUnit

import qualified Surface.Parser as Parser
import qualified STF.Ast as STF
import STF.TestGen (GenConfig(..), defaultGenInput, generateTests, renderSTF)

includeDir :: FilePath
includeDir = "src2/P4/p4_include"

-- | A one-byte-header forwarding program: table @t@ matches the header byte and
-- either forwards to a control-plane-chosen port or drops; the default is drop.
forwardingP4 :: String
forwardingP4 = unlines
  [ "#include <core.p4>"
  , "#include <v1model.p4>"
  , "header data_t { bit<8> f; }"
  , "struct headers { data_t data; }"
  , "struct metadata { }"
  , "parser MyP(packet_in pk, out headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  state start { pk.extract(hdr.data); transition accept; } }"
  , "control MyVC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyIg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) {"
  , "  action fwd(bit<9> port) { std.egress_spec = port; }"
  , "  action drp() { mark_to_drop(std); }"
  , "  table t {"
  , "    key = { hdr.data.f : exact; }"
  , "    actions = { fwd; drp; }"
  , "    default_action = drp();"
  , "  }"
  , "  apply { t.apply(); } }"
  , "control MyEg(inout headers hdr, inout metadata meta, inout standard_metadata_t std) { apply { } }"
  , "control MyCC(inout headers hdr, inout metadata meta) { apply { } }"
  , "control MyDep(packet_out pk, in headers hdr) { apply { pk.emit(hdr.data); } }"
  , "V1Switch(MyP(), MyVC(), MyIg(), MyEg(), MyCC(), MyDep()) main;"
  ]

main :: IO ()
main = defaultMain $ testGroup "testgen"
  [ testCase "forwarding table emits >=2 self-validating STFs (hit + miss)" tForwarding ]

tForwarding :: Assertion
tForwarding =
  withSystemTempFile "testgen.p4" $ \fp h -> do
    hPutStr h forwardingP4
    hClose h
    pr <- Parser.parseP4File [] [includeDir] fp
    case pr of
      Left e     -> assertFailure ("parse failed:\n" ++ e)
      Right prog -> do
        let cfg = GenConfig { gcInput = defaultGenInput 1, gcMaxTests = 8, gcNamespace = "tg" }
        res <- generateTests cfg prog
        case res of
          Left err   -> assertFailure ("generateTests failed (self-validation or solve):\n" ++ err)
          Right stfs -> do
            assertBool ("expected >= 2 generated STFs, got " ++ show (length stfs)
                        ++ "\n" ++ unlines (map renderSTF stfs))
              (length stfs >= 2)
            -- The forwarding behaviour: at least one STF forwards (has an expect)
            -- and at least one drops (no expect).
            let hasExpect s = any isExpect (STF.stfPackets s)
                isExpect STF.PacketExpect{} = True
                isExpect _                  = False
            assertBool ("expected a forwarding STF (with expect):\n" ++ unlines (map renderSTF stfs))
              (any hasExpect stfs)
            assertBool ("expected a drop STF (no expect):\n" ++ unlines (map renderSTF stfs))
              (any (not . hasExpect) stfs)
