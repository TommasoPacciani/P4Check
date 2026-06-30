{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}

-- | Warning-detection benchmark for the src2 ('p4-core') pipeline.
--
-- Each @test\/warnings2\/fixtures\/<case>.p4@ is parsed, run symbolically through
-- @Driver.runP4 \@'S@ on a single fully-symbolic packet, and the reachable
-- runtime warnings are extracted with @realWarnings@ (one SAT query per
-- candidate diagnostic, across all valid universes). The detected warnings are
-- normalised to message text and diffed against the sibling @<case>.expected@
-- file (sorted, de-duplicated; an empty file means "expect no warnings").
--
-- The three detectable classes are 'UndefinedHeaderRead' (reading a field of a
-- possibly-invalid header), 'HeaderStackOutOfBounds' (an out-of-range @hs[i]@),
-- and 'ArrayIndexOutOfBounds' (an out-of-range register\/extern index).
--
-- A case whose every symbolic path fails is reported as a failure: with no
-- surviving (Right) universe the warning writer is discarded, so the analysis
-- cannot be trusted.
module Main (main) where

import Test.Tasty
import Test.Tasty.HUnit

import Data.List (sort, nub, isSuffixOf)
import System.Directory (listDirectory, doesFileExist)
import System.FilePath ((</>), takeBaseName)

import Grisette (con, toGuardedList, ssym, SymWordN)
import Grisette.Unified (EvalModeTag (..))

import qualified Surface.Parser as Parser

import Driver (runP4)
import Runtime.Env
  ( RunConfig (..), CPInputModel (..), ActionLifetime (..)
  , MissingInputPolicy (..), emptyControlPlaneInput, cpiTables )
import Eval.Input (RunInput (..), PacketInput (..), SeedMode (..))
import Runtime.Value (Packet (..))
import Runtime.Ops (mkFreshSymWordNFromIdent, toIdent)
import Runtime.Monad (Warning (..), DiagnosticKey, realWarnings)

-- | Self-contained P4 include directory, relative to the project root (which is
-- @cabal test@'s working directory).
includeDir :: FilePath
includeDir = "src2/P4/p4_include"

fixturesDir :: FilePath
fixturesDir = "test/warnings2/fixtures"

main :: IO ()
main = do
  ps <- filter (".p4" `isSuffixOf`) <$> listDirectory fixturesDir
  cases <- traverse mkCase (sort ps)
  defaultMain (testGroup "warnings2" cases)

-- | One fixture → one Tasty case: detect the reachable warnings, then assert
-- they equal the normalised @.expected@ set.
mkCase :: FilePath -> IO TestTree
mkCase p4Name = do
  let p4Path  = fixturesDir </> p4Name
      expPath = fixturesDir </> (takeBaseName p4Name ++ ".expected")
  expExists <- doesFileExist expPath
  want <- if expExists
            then normalize <$> readFile expPath
            else pure []
  pure $ testCase (takeBaseName p4Name) $ do
    detected <- detect p4Path
    case detected of
      Left err  -> assertFailure err
      Right got ->
        assertEqual ("warnings for " ++ p4Name) want got

-- | Parse + symbolically run one fixture and return its reachable warnings as a
-- sorted, de-duplicated message-text set, or a diagnostic on a setup failure /
-- an all-paths-failed run.
detect :: FilePath -> IO (Either String [String])
detect p4Path = do
  eprog <- Parser.parseP4File [] [includeDir] p4Path
  case eprog of
    Left err   -> pure (Left ("parse error: " ++ err))
    Right prog -> case runP4 @'S prog runInput symPacket of
      Left e  -> pure (Left ("runP4 setup error: " ++ show e))
      Right u ->
        let branches = toGuardedList u
            okPaths  = length [() | (_, Right{}) <- branches]
        in if okPaths == 0
             then pure (Left "all symbolic paths failed — warnings discarded, analysis untrustworthy")
             else do
               keys <- realWarnings (fmap (fmap (\(_, w, _) -> w)) u)
               pure (Right (sort (nub (map render keys))))

-- | The benchmark run environment: control-plane-independent (ByActions Fixed),
-- fresh-seeded registers, permissive missing-input policy.
runInput :: RunInput 'S
runInput = RunInput
  { riControl     = emptyControlPlaneInput { cpiTables = CPByActions Fixed }
  , riSeed        = SeedInitial
  , riConstraints = []
  , riBinders     = []
  , riRunConfig   = RunConfig
      { rcRecircBound     = 8
      , rcSymbolNamespace = "warn"
      , rcMissingPolicy   = Permissive
      }
  }

-- | A single fully-symbolic packet: 'byteCap' bytes of symbolic content over a
-- /symbolic/ wire length. The symbolic length is deliberate — it makes the
-- packet-too-short path reachable, so extracts that may fail (leaving a header
-- invalid) are exercised rather than assumed to always succeed.
symPacket :: PacketInput 'S
symPacket = PacketInput
  { piPacket   = PacketCursor
      { bits    = mkFreshSymWordNFromIdent (toIdent "pkt0") (8 * byteCap)
      , cursor  = con 0
      , wireLen = ssym (toIdent "warn.wirelen0") :: SymWordN 32
      }
  , piPort     = mkFreshSymWordNFromIdent (toIdent "port0") 9
  , piMetadata = []
  , piControl  = []
  , piTime     = Nothing
  }
  where
    byteCap :: Int
    byteCap = 64

-- | Normalised warning message, matching the original @checkWarnings@ wording so
-- @.expected@ files are portable across the two pipelines. The source location
-- is intentionally dropped: the contract is on the warning class + subject name.
render :: DiagnosticKey -> String
render (_, w) = case w of
  UndefinedHeaderRead f    -> "accessing potentially invalid header field '" ++ f ++ "'"
  HeaderStackOutOfBounds n -> "header stack access out of bounds '" ++ n ++ "'"
  ArrayIndexOutOfBounds n  -> "array index out of bounds '" ++ n ++ "'"

-- | The expected set: non-empty lines, sorted and de-duplicated.
normalize :: String -> [String]
normalize = sort . nub . filter (not . null) . lines
