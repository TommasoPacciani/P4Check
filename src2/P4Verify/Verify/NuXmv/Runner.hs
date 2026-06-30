{-# LANGUAGE GHC2024 #-}

-- | Spawn nuXmv on a rendered SMV module and parse its counterexample trace.
-- Engine-agnostic: 'checkNuXmvModule' picks an incremental LTL routine for pure
-- LTL queries and the default engine otherwise; 'runNuXmvScript' lets a strategy
-- issue arbitrary engine commands and interpret the combined output itself.
module Verify.NuXmv.Runner
  ( NuXmvConfig(..)
  , nuXmvSpec
  , NuXmvResult(..)
  , NuXmvTrace(..)
  , NuXmvTraceState(..)
  , defaultNuXmvConfig
  , checkNuXmvModule
  , runNuXmvScript
  , runNuXmvScriptWithTimeout
  , confirmedVerdicts
  , NuXmvSpecVerdict(..)
  , quoteNuXmvPath
  , dumpTraceXmlCommand
  , parseNuXmvTraceXml
  , decodeNuXmvOutput
  ) where

import Control.Applicative (many, optional, some, (<|>))
import Control.Monad.IO.Class (liftIO)
import Data.Char (isSpace)
import Data.List (isInfixOf, isSuffixOf)
import Data.List.NonEmpty (NonEmpty((:|)))
import Data.Void (Void)
import System.Exit (ExitCode(..))
import Text.Megaparsec
  (Parsec, anySingle, manyTill, runParser, skipManyTill, try)
import Text.Megaparsec.Char (alphaNumChar, char, letterChar, space, string)

import Verify.Solver.Tool
  ( Invocation(..)
  , RawRun(..)
  , ToolKey(NuXmv)
  , ToolM
  , ToolSpec(..)
  , parseFirstVersion
  , resolveTool
  , runTool
  )
import Verify.NuXmv.Syntax
  ( SmvModule(..)
  , SmvSpec(..)
  , SmvSpecKind(..)
  , renderModule
  , unsmvIdent
  )

-- | How the tool layer finds nuXmv. nuXmv is FBK's closed-source binary whose
-- distribution requires accepting a license, so it is resolved from @PATH@ only
-- (a loud failure if absent) rather than auto-provisioned; the open portfolio
-- tools carry real 'Verify.Solver.Tool.Provision' recipes instead. There is no
-- clean @--version@ flag, so the version gate is off and the banner is parsed
-- best-effort for reporting.
nuXmvSpec :: ToolSpec
nuXmvSpec =
  ToolSpec
    { tsKey = NuXmv
    , tsBinaries = "nuXmv" :| []
    , tsVersionArgs = ["-h"]
    , tsParseVersion = parseFirstVersion
    , tsMinVersion = Nothing
    , tsProvision = Nothing
    }

data NuXmvConfig = NuXmvConfig
  { nuXmvExecutable :: FilePath
  , nuXmvKeepModel  :: Maybe FilePath
  }
  deriving (Eq, Show)

data NuXmvResult
  = NuXmvPassed
  | NuXmvFailed String (Maybe NuXmvTrace)
  | NuXmvUnknown String
  | NuXmvError String
  deriving (Eq, Show)

data NuXmvTrace = NuXmvTrace
  { ntDescription :: Maybe String
  , ntType        :: Maybe String
  , ntLoopStartsAt :: Maybe Int
  , ntStates      :: [NuXmvTraceState]
  }
  deriving (Eq, Show)

data NuXmvTraceState = NuXmvTraceState
  { ntsName        :: String
  , ntsAssignments :: [(String, String)]
  }
  deriving (Eq, Show)

defaultNuXmvConfig :: NuXmvConfig
defaultNuXmvConfig =
  NuXmvConfig
    { nuXmvExecutable = "nuXmv"
    , nuXmvKeepModel = Nothing
    }

checkNuXmvModule :: NuXmvConfig -> SmvModule -> ToolM NuXmvResult
checkNuXmvModule config modul = do
  let expectedSpecs = length (smSpecs modul)
      ltlOnly = all ((== SmvLtlSpec) . ssKind) (smSpecs modul)
      commands modelPath tracePath
        | ltlOnly =
            [ "read_model -i " ++ quoteNuXmvPath modelPath
            , "go_msat"
            , "check_ltlspec_inc_coi -v smt -e smt"
            , dumpTraceXmlCommand tracePath
            , "quit"
            ]
        | otherwise =
            [ "read_model -i " ++ quoteNuXmvPath modelPath
            , "go"
            , "check_ctlspec"
            , "check_ltlspec"
            , dumpTraceXmlCommand tracePath
            , "quit"
            ]
  (exitCode, output, trace) <- runNuXmvScript config modul commands
  let finalVerdicts = confirmedVerdicts (lines output)
      falseSpecs = filter (== NuXmvSpecFalse) finalVerdicts
      trueSpecs = filter (== NuXmvSpecTrue) finalVerdicts
  pure $
    case exitCode of
      ExitSuccess
        | not (null falseSpecs) -> NuXmvFailed output trace
        | length trueSpecs >= expectedSpecs -> NuXmvPassed
        | otherwise -> NuXmvUnknown output
      ExitFailure _ -> NuXmvError output

-- | A command that dumps nuXmv's current (last, fully-executed) counterexample
-- trace as an XML document to @path@. Plugin 4 is the TRACE XML DUMP plugin and
-- @-v@ forces every variable to be printed. Two robustness wins over scraping the
-- human-readable explainer: the structured trace goes to a dedicated file (out of
-- the engine's stdout chatter), and 'show_traces' defaults to the LAST trace —
-- which for incremental-COI checking is the executed full-model trace, not the
-- cone-reduced one printed inline by the check command.
dumpTraceXmlCommand :: FilePath -> String
dumpTraceXmlCommand path = "show_traces -p 4 -o " ++ quoteNuXmvPath path ++ " -v"

-- | Run nuXmv on a module with an explicit command script. The command builder
-- is given the written model path and a path to dump the XML trace to (via
-- 'dumpTraceXmlCommand'); the runner returns the exit code, combined
-- stdout+stderr (for verdict scraping), and the parsed counterexample trace (if
-- the script produced one). The nuXmv binary is resolved through the tool layer
-- ('nuXmvSpec'); process spawning, scratch files, and trace readback live in
-- 'Verify.Solver.Tool.runTool'.
runNuXmvScript :: NuXmvConfig -> SmvModule -> (FilePath -> FilePath -> [String]) -> ToolM (ExitCode, String, Maybe NuXmvTrace)
runNuXmvScript config modul buildCommands =
  runNuXmvScriptWithTimeout Nothing config modul buildCommands

runNuXmvScriptWithTimeout
  :: Maybe Int -> NuXmvConfig -> SmvModule -> (FilePath -> FilePath -> [String])
  -> ToolM (ExitCode, String, Maybe NuXmvTrace)
runNuXmvScriptWithTimeout timeoutSeconds config modul buildCommands = do
  tool <- resolveTool nuXmvSpec
  let rendered = renderModule modul
      invocation =
        Invocation
          { invFiles =
              [ ("model.smv", const rendered)
              , ("script.cmd", \scratch -> unlines (buildCommands (scratch "model.smv") (scratch "trace.xml")))
              ]
          , invArgs = \scratch -> ["-source", scratch "script.cmd"]
          , invStdin = Just ""
          , invTimeout = timeoutSeconds
          , invArtifact = Just "trace.xml"
          }
  case nuXmvKeepModel config of
    Just path -> liftIO (writeFile path rendered)
    Nothing -> pure ()
  raw <- runTool tool invocation
  pure (rrExit raw, rrStdout raw ++ rrStderr raw, traceFromArtifact (rrArtifact raw))

-- | Parse a dumped XML trace, treating an absent or whitespace-only artifact as
-- \"no counterexample\" (a proved property dumps no trace).
traceFromArtifact :: Maybe String -> Maybe NuXmvTrace
traceFromArtifact Nothing = Nothing
traceFromArtifact (Just contents)
  | null (dropWhile isSpace contents) = Nothing
  | otherwise = parseNuXmvTraceXml contents

data NuXmvSpecVerdict
  = NuXmvSpecTrue
  | NuXmvSpecFalse
  deriving (Eq, Show)

confirmedVerdicts :: [String] -> [NuXmvSpecVerdict]
confirmedVerdicts =
  finish . foldl step (Nothing, [])
  where
    step (pendingFalse, verdicts) line
      | isSpurious line =
          (Nothing, verdicts)
      | isTrueSpec line =
          (Nothing, NuXmvSpecTrue : flush pendingFalse verdicts)
      | isFalseSpec line =
          (Just NuXmvSpecFalse, verdicts)
      | otherwise =
          (pendingFalse, verdicts)

    finish (pendingFalse, verdicts) =
      reverse (flush pendingFalse verdicts)

    flush Nothing verdicts = verdicts
    flush (Just verdict) verdicts = verdict : verdicts

    isTrueSpec line = " is true" `suffixOfWords` line
    isFalseSpec line = " is false" `suffixOfWords` line
    isSpurious line = "Counterexample is SPURIOUS" `isInfixOf` line

quoteNuXmvPath :: FilePath -> String
quoteNuXmvPath path =
  "\"" ++ concatMap escape path ++ "\""
  where
    escape '"' = "\\\""
    escape '\\' = "\\\\"
    escape c = [c]

suffixOfWords :: String -> String -> Bool
suffixOfWords suffix text =
  suffix `isSuffixOf` text

-- | Parse nuXmv's machine-readable XML trace dump (TRACE XML DUMP plugin). Each
-- step is a @\<node\>@ holding a @\<state\>@ and (per transition) an @\<input\>@,
-- and each variable is a @\<value variable="name"\>value\</value\>@. We fold a
-- node's state + input values into one 'NuXmvTraceState' (the inputs carry that
-- epoch's IVAR witnesses, which the decoder binds per epoch). Variable names are
-- the encoded SMV identifiers (decoded via 'decodeTraceName'); values are
-- XML-unescaped. Structured parsing replaces the previous, fragile scraping of
-- the human-readable explainer (state-vs-input headers, changed-only output,
-- cone-reduced inline traces).
parseNuXmvTraceXml :: String -> Maybe NuXmvTrace
parseNuXmvTraceXml input =
  case runParser pCounterExample "<nuxmv-trace.xml>" input of
    Right trace | not (null (ntStates trace)) -> Just trace
    _ -> Nothing
  where
    pCounterExample :: Parsec Void String NuXmvTrace
    pCounterExample = do
      _ <- skipManyTill anySingle (string "<counter-example")
      attrs <- pAttrs
      nodes <- many (try pNode)
      loop <- optional (try pLoops)
      pure
        NuXmvTrace
          { ntDescription = lookup "desc" attrs
          , ntType = lookup "type" attrs
          , ntLoopStartsAt = loop
          , ntStates = nodes
          }

    pNode = do
      _ <- ws *> string "<node>" *> ws
      sections <- many (try pSection)
      _ <- ws *> string "</node>" *> ws
      let name = case [sid | (Just sid, _) <- sections] of
                   sid : _ -> sid
                   [] -> ""
      pure (NuXmvTraceState name (concatMap snd sections))

    -- A @\<state ...\>@, @\<input ...\>@ or @\<combinatorial ...\>@ block of values.
    -- Only @state@ blocks contribute the node's display id.
    pSection = do
      _ <- ws *> char '<'
      tag <- some letterChar
      attrs <- pAttrs
      values <- many (try pValue)
      _ <- ws *> string ("</" ++ tag ++ ">") *> ws
      pure (if tag == "state" then lookup "id" attrs else Nothing, values)

    pValue = do
      _ <- ws *> string "<value"
      attrs <- pAttrs
      content <- manyTill anySingle (try (string "</value>"))
      _ <- ws
      case lookup "variable" attrs of
        Just name -> pure (decodeTraceName name, unescapeXml (trim content))
        Nothing -> fail "trace <value> without a variable attribute"

    pLoops = do
      _ <- ws *> string "<loops>"
      content <- manyTill anySingle (try (string "</loops>"))
      case reads (trim content) :: [(Int, String)] of
        [(n, "")] -> pure n
        _ -> fail "unparsable <loops> index"

    -- Attributes up to and including the closing '>'.
    pAttrs = do
      _ <- ws
      attrs <- many (try pAttr)
      _ <- ws *> char '>'
      pure attrs
    pAttr = do
      _ <- ws
      key <- some (alphaNumChar <|> char '-' <|> char ':')
      _ <- char '=' *> char '"'
      value <- manyTill anySingle (char '"')
      pure (key, unescapeXml value)

    ws :: Parsec Void String ()
    ws = space

-- | Decode the XML character entities nuXmv emits in trace values (notably
-- @&#032;@ for the space inside a @CONSTARRAY(...)@ value).
unescapeXml :: String -> String
unescapeXml [] = []
unescapeXml ('&' : rest) =
  case break (== ';') rest of
    (ent, ';' : more) -> entity ent ++ unescapeXml more
    _ -> '&' : unescapeXml rest
  where
    entity ('#' : digits) =
      case reads digits :: [(Int, String)] of
        [(code, "")] -> [toEnum code]
        _ -> "&#" ++ digits ++ ";"
    entity "amp" = "&"
    entity "lt" = "<"
    entity "gt" = ">"
    entity "quot" = "\""
    entity "apos" = "'"
    entity other = "&" ++ other ++ ";"
unescapeXml (c : rest) = c : unescapeXml rest

trim :: String -> String
trim = trimLeft . trimRight

trimLeft :: String -> String
trimLeft = dropWhile isSpace

trimRight :: String -> String
trimRight = reverse . dropWhile isSpace . reverse

decodeTraceName :: String -> String
decodeTraceName name =
  case break (== '[') name of
    (base, suffix) ->
      maybe name (++ suffix) (unsmvIdent base)

decodeNuXmvOutput :: String -> String
decodeNuXmvOutput = go
  where
    go [] = []
    go text@('v':'_':'c':_) =
      case encodedIdent text of
        Just (encoded, rest) ->
          case unsmvIdent encoded of
            Just decoded -> decoded ++ go rest
            Nothing -> copyOne text
        Nothing -> copyOne text
    go text = copyOne text

    copyOne [] = []
    copyOne (c:rest) = c : go rest

    encodedIdent input =
      let (encoded, rest) = consume input
      in if encoded == "v" then Nothing else Just (encoded, rest)

    consume ('v':rest) =
      let (suffix, remaining) = consumeSegments rest
      in ('v' : suffix, remaining)
    consume other =
      ("", other)

    consumeSegments ('_':'c':rest) =
      let (digits, remaining) = span (`elem` ['0'..'9']) rest
      in case digits of
          [] -> ("", '_':'c':rest)
          _ ->
            let (more, final) = consumeSegments remaining
            in ("_c" ++ digits ++ more, final)
    consumeSegments other =
      ("", other)
