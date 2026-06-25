{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}

-- | Command-line option parsers and the concrete load-and-run path for the
-- src2 ('p4-core') MVD TUI debugger.
--
-- 'loadStepTree' parses a P4 program and an STF test, runs the program
-- concretely through the traced driver, and returns the root execution 'Step'
-- tree together with the 'NodeExprEval' closure a breakpoint\/eval needs. It
-- reuses 'Driver.replayTracedPrepared' (the traced concrete run that already
-- builds the per-node expression evaluator); the leading 'prepareP4' is only to
-- resolve the table schemas the STF packet inputs are typed against.
module CLI
  ( loadStepTree
  , loadVerifyReplay
  , LoadResult (..)
  , VerdictView (..)
  , SpecFormat (..)
  , p4FileArg
  , stfFileOption
  , ltlFileArg
  , modelOption
  , specFormatOption
  , includeDirsOption
  ) where

import Data.Bifunctor (first)
import Options.Applicative
import Text.Megaparsec (eof, errorBundlePretty)
import qualified Text.Megaparsec as MP

import Grisette (con)
import Grisette.Unified (EvalModeTag (..))

import qualified Surface.Parser as Parser
import qualified Surface.Preprocessor as PP
import qualified STF.Parser as STF
import STF.Run (stfPacketInputs, stfRunInput, tableSchemas)
import Driver (prepareP4, replayTracedPrepared)
import Runtime.Env
  ( RuntimeState
  , RunConfig (..)
  , CPInputModel (..)
  , ActionLifetime (..)
  , MissingInputPolicy (..)
  , emptyControlPlaneInput
  , cpiTables
  )
import Runtime.Input (RunInput (..), PacketInput (..), SeedMode (..))
import Runtime.Monad (Step)
import Runtime.Ops (mkFreshSymWordNFromIdent, toIdent)
import Runtime.Value (Packet (..), OutCopy (..))
import Verify.DebugExpr (NodeExprEval)
import Verify.Engine (Verdict (..), defaultEngineConfig, verifyLTL)
import Verify.Replay (ReplayEpoch (..), ReplayTrace (..), replayCounterexample)
import Verify.Spec (Binder, E, bindersToRunInput, specification, valueBinder)
import Verify.Temporal.Logic (LTL, ltlFormula)
import qualified Verify.P4TVP4LTL as P4TV

import P4 (eulerEvents)
import Session (Epoch (..))

-- | Positional P4 program file argument.
p4FileArg :: Parser FilePath
p4FileArg = argument str (metavar "P4FILE" <> help "P4 program file")

-- | @--stf@ taking a single STF test file.
stfFileOption :: Parser FilePath
stfFileOption = strOption (long "stf" <> metavar "STFFILE" <> help "STF test file")

-- | @-I@\/@--include@ repeatable include directory; defaults to the bundled
-- self-contained include dir when none is given.
includeDirsOption :: Parser [FilePath]
includeDirsOption =
  fmap orDefault . many $
    strOption (short 'I' <> long "include" <> metavar "DIR" <> help "P4 include directory (repeatable)")
  where
    orDefault [] = ["src2/P4/p4_include"]
    orDefault ds = ds

-- | Load a P4 program and STF test, run the program concretely on the STF's
-- packet sequence, and return the first epoch's root execution 'Step' tree, the
-- breakpoint expression evaluator, and the (preprocessed) source lines.
loadStepTree
  :: [FilePath]
  -> FilePath
  -> FilePath
  -> IO (Either String (Step 'C (RuntimeState 'C), NodeExprEval, [String]))
loadStepTree includeDirs p4File stfFile =
  PP.preprocess [] includeDirs p4File >>= \case
    Left err -> pure (Left ("preprocessor error: " ++ err))
    Right ppText ->
      case Parser.parse Parser.program p4File ppText of
        Left err   -> pure (Left ("parse error: " ++ errorBundlePretty err))
        Right prog ->
          STF.parseStfFilePretty stfFile >>= \case
            Left err  -> pure (Left ("stf parse error:\n" ++ err))
            Right stf -> pure $ do
              let ri = stfRunInput stf
              p <- first show (prepareP4 prog ri)
              pins <- first show (stfPacketInputs (tableSchemas p) stf)
              (_ctx, nodeEval, pairs) <- replayTracedPrepared prog ri pins
              root <- case pairs of
                ((_, r) : _) -> Right r
                []           -> Left "no execution epochs produced"
              Right (root, nodeEval, lines ppText)

-- | Positional P4-LTL property file argument.
ltlFileArg :: Parser FilePath
ltlFileArg = argument str (metavar "LTLFILE" <> help "P4-LTL property file")

-- | @--p4ltl@ selects P4TV's P4LTL surface (translated in-engine); the default
-- is the native src2 LTL spec syntax.
specFormatOption :: Parser SpecFormat
specFormatOption =
  flag NativeLtl P4tvLtl $
    long "p4ltl"
      <> help "parse the property file as P4TV P4LTL (default: native src2 LTL)"

-- | @--model@ control-plane input model. Defaults to @byactions-fresh@ (the
-- only model the engine refutes with a synthesized counterexample today; the
-- UI greys the others out).
modelOption :: Parser (CPInputModel 'S)
modelOption =
  option (eitherReader readModel) $
    long "model"
      <> metavar "MODEL"
      <> value (CPByActions Fresh)
      <> showDefaultWith (const "byactions-fresh")
      <> help "control-plane input model: byactions-fresh | byactions-fixed | byentries"
  where
    readModel = \case
      "byactions-fresh" -> Right (CPByActions Fresh)
      "byactions-fixed" -> Right (CPByActions Fixed)
      "byentries"       -> Right CPByEntries
      other             -> Left ("unknown model: " ++ other)

-- | A rendered verdict: status (@proved@\/@refuted@\/@unknown@\/@error@), the
-- depth (when the engine established one), and the human reason.
data VerdictView = VerdictView
  { vvStatus :: String
  , vvDepth  :: Maybe Int
  , vvReason :: String
  }

-- | The result of the verify→replay load path: the verdict, the per-epoch
-- debugger event streams (non-empty only on a refutation with a counterexample),
-- and the preprocessed source lines.
data LoadResult = LoadResult
  { lrVerdict :: VerdictView
  , lrEpochs  :: [Epoch]
  , lrSrc     :: [String]
  }

-- | Parse a P4 program and a P4-LTL property, verify the property under the
-- given control-plane model, and — on a refutation that carries a
-- counterexample — replay it into per-epoch debugger event streams. The verdict
-- is surfaced either way; @lrEpochs@ is empty for proved\/unknown\/error and for
-- a refutation with no synthesizable counterexample.
-- | Which spec front-door to parse the property file with: the native src2
-- LTL surface ('parseProperty') or P4TV's P4LTL, translated in-engine via
-- 'Verify.P4TVP4LTL.translate'. Both target the identical @([Binder], LTL E)@
-- seam, so the engine path is unchanged.
data SpecFormat = NativeLtl | P4tvLtl

loadVerifyReplay
  :: SpecFormat
  -> [FilePath]
  -> FilePath
  -> FilePath
  -> CPInputModel 'S
  -> IO (Either String LoadResult)
loadVerifyReplay fmt includeDirs p4File ltlFile model =
  PP.preprocess [] includeDirs p4File >>= \case
    Left err -> pure (Left ("preprocessor error: " ++ err))
    Right ppText ->
      case Parser.parse Parser.program p4File ppText of
        Left err   -> pure (Left ("parse error: " ++ errorBundlePretty err))
        Right prog -> do
          ptxt <- readFile ltlFile
          case parseProperty ptxt of
            Left e -> pure (Left ("property parse error: " ++ e))
            Right (binders, formula) -> do
              verdict <-
                verifyLTL defaultEngineConfig prog (mkRunInput binders) binders
                  (freshSymPacketInputs 64) formula
              let src = lines ppText
              pure $ case verdict of
                Proved k reason ->
                  Right (LoadResult (VerdictView "proved" (Just k) reason) [] src)
                Unknown reason ->
                  Right (LoadResult (VerdictView "unknown" Nothing reason) [] src)
                InternalError reason ->
                  Right (LoadResult (VerdictView "error" Nothing reason) [] src)
                Refuted k Nothing reason ->
                  Right (LoadResult (VerdictView "refuted" (Just k) (reason ++ " (no counterexample)")) [] src)
                Refuted k (Just ce) reason ->
                  case replayCounterexample prog ce of
                    Left err -> Left ("replay failed: " ++ err)
                    Right rt -> do
                      epochs <- traverse (mkEpoch (rtEvalExpr rt)) (rtEpochs rt)
                      Right (LoadResult (VerdictView "refuted" (Just k) reason) epochs src)
  where
    mkEpoch nodeEval ep = do
      events <- eulerEvents nodeEval (reTrace ep)
      Right (Epoch events (not (any ocPresent (reOutputs ep))))

    parseProperty :: String -> Either String ([Binder], LTL E)
    parseProperty = case fmt of
      P4tvLtl   -> P4TV.translate
      NativeLtl -> nativeParse
      where
        nativeParse txt =
          case Parser.parse (Parser.sc *> binderedFormula <* eof) "<property>" txt of
            Left e  -> Left (errorBundlePretty e)
            Right r -> Right r
        binderedFormula = (,) <$> MP.many (MP.try valueBinder) <*> ltlFormula specification

    mkRunInput :: [Binder] -> RunInput 'S
    mkRunInput binders = RunInput
      { riControl     = emptyControlPlaneInput { cpiTables = model }
      , riSeed        = SeedInitial
      , riConstraints = []
      , riBinders     = bindersToRunInput binders
      , riRunConfig   = RunConfig
          { rcRecircBound     = 8
          , rcSymbolNamespace = "verify"
          , rcMissingPolicy   = Permissive
          }
      }

    -- A lazy, infinite fully-symbolic packet trace; the engine forces only the
    -- depth its deepening reaches (the availability check needs no fixed length).
    freshSymPacketInputs :: Int -> [PacketInput 'S]
    freshSymPacketInputs byteCap =
      [ PacketInput
          { piPacket   = PacketCursor
              { bits    = mkFreshSymWordNFromIdent (toIdent ("pkt" ++ show i)) (8 * byteCap)
              , cursor  = con 0
              , wireLen = con (fromIntegral (8 * byteCap))
              }
          , piPort     = mkFreshSymWordNFromIdent (toIdent ("port" ++ show i)) 9
          , piMetadata = []
          , piControl  = []
          }
      | i <- [0 :: Int ..]
      ]
