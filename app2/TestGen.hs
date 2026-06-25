{-# LANGUAGE LambdaCase #-}

-- | CLI front-end for the src2 differential test generator ('STF.TestGen').
-- Parses+elaborates a P4 program, symbolically explores it under the
-- open-by-default input + @CPByActions Fixed@ control plane, and emits
-- self-validating STF tests (each already replayed through 'STF.Run' inside
-- 'generateTests', so a successful run IS the green self-validation).
module Main (main) where

import Control.Monad (forM_, when)
import System.Environment (getArgs, getProgName)
import System.Exit (exitFailure)
import System.FilePath ((</>))
import System.Directory (createDirectoryIfMissing)
import System.IO (hPutStrLn, stderr)
import Text.Printf (printf)

import qualified Surface.Parser as Parser
import qualified STF.Ast as STF
import STF.TestGen (GenConfig(..), defaultGenInput, generateTests, renderSTF)

-- | Parsed command line: program plus the knobs 'GenConfig'/'defaultGenInput' need.
data Options = Options
  { optProgram   :: !FilePath
  , optIncludes  :: ![FilePath]
  , optPacketLen :: !Int
  , optMaxTests  :: !Int
  , optNamespace :: !String
  , optOutDir    :: !(Maybe FilePath)
  }

defaultOptions :: Options
defaultOptions = Options
  { optProgram   = ""
  , optIncludes  = []
  , optPacketLen = 1
  , optMaxTests  = 8
  , optNamespace = "tg"
  , optOutDir    = Nothing
  }

main :: IO ()
main = getArgs >>= \args -> case parseArgs args of
  Left err   -> do pn <- getProgName
                   hPutStrLn stderr err
                   hPutStrLn stderr (usage pn)
                   exitFailure
  Right opts -> run opts

usage :: String -> String
usage pn = unlines
  [ "Usage: " ++ pn ++ " <program.p4> [options]"
  , "  -I DIR          add an include search dir (repeatable; default: src2/P4/p4_include)"
  , "  -n BYTES        symbolic packet length in bytes (default 1)"
  , "  -k N            maximum number of tests to emit (default 8)"
  , "  --namespace NS  fresh-symbol namespace prefix (default tg)"
  , "  -o DIR          write each test to DIR/test_NNN.stf (default: print to stdout)"
  ]

-- | One P4 file plus optional knobs; defaults filled by 'defaultOptions'.
parseArgs :: [String] -> Either String Options
parseArgs = go defaultOptions
  where
    go o [] | null (optProgram o) = Left "Missing P4 program file"
            | otherwise           = Right o { optIncludes = reverse (optIncludes o) }
    go o ("-I" : d : rest)          = go o { optIncludes = d : optIncludes o } rest
    go o ("-n" : x : rest)          = readInt "-n" x >>= \n -> go o { optPacketLen = n } rest
    go o ("-k" : x : rest)          = readInt "-k" x >>= \n -> go o { optMaxTests = n } rest
    go o ("--namespace" : x : rest) = go o { optNamespace = x } rest
    go o ("-o" : d : rest)          = go o { optOutDir = Just d } rest
    go o (f : rest)
      | take 1 f == "-"             = Left ("Unknown or incomplete option: " ++ f)
      | null (optProgram o)         = go o { optProgram = f } rest
      | otherwise                   = Left ("Unexpected argument: " ++ f)

    readInt flag x = case reads x of
      [(n, "")] -> Right n
      _         -> Left ("Expected an integer after " ++ flag ++ ", got: " ++ x)

run :: Options -> IO ()
run opts = do
  let includes = case optIncludes opts of
                   [] -> ["src2/P4/p4_include"]
                   ds -> ds
  Parser.parseP4File [] includes (optProgram opts) >>= \case
    Left err   -> hPutStrLn stderr ("parse error:\n" ++ err) >> exitFailure
    Right prog -> do
      let cfg = GenConfig
            { gcInput     = defaultGenInput (optPacketLen opts)
            , gcMaxTests  = optMaxTests opts
            , gcNamespace = optNamespace opts
            }
      generateTests cfg prog >>= \case
        Left err   -> hPutStrLn stderr ("testgen failed (self-validation or solve):\n" ++ err)
                        >> exitFailure
        Right stfs -> emit opts stfs

-- | Either print the generated, self-validated STFs to stdout, or write one
-- @test_NNN.stf@ per test under @-o DIR@.
emit :: Options -> [STF.STFFile] -> IO ()
emit opts stfs = do
  let n = length stfs
  case optOutDir opts of
    Nothing -> do
      printf "%d self-validating STF test(s):\n" n
      forM_ (zip [1 :: Int ..] stfs) $ \(i, s) -> do
        printf "\n── test %d/%d ──\n" i n
        putStrLn (renderSTF s)
    Just dir -> do
      createDirectoryIfMissing True dir
      forM_ (zip [1 :: Int ..] stfs) $ \(i, s) -> do
        let path = dir </> printf "test_%03d.stf" i
        writeFile path (renderSTF s)
        putStrLn path
      printf "wrote %d self-validating STF test(s) to %s\n" n dir
  when (n == 0) $ hPutStrLn stderr "warning: no tests generated (no reachable behaviours found)"

