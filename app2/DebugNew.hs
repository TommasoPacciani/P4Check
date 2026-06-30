{-# LANGUAGE GHC2024 #-}

-- | Interactive P4 multiverse debugger — brick TUI, retargeted to src2
-- ('p4-core') and rebuilt on the shared transport-agnostic 'Session' core.
-- The TUI is a thin transport: it maps key/line input to a 'Command' and
-- renders 'viewSession'. Two load modes feed the same session:
--
--   * @--stf FILE@  — concrete replay of an STF packet sequence (single epoch).
--   * @--ltl FILE@  — verify the P4-LTL property; on a refutation, debug the
--     counterexample's per-epoch replay (multi-epoch, switch with @[@\/@]@ or
--     @epoch \<n\>@).
module Main where

import Control.Monad (void)
import Text.Read (readMaybe)

import Lens.Micro (Lens', lens)
import Options.Applicative hiding (str)
import qualified Graphics.Vty as V

import Brick
import Brick.Widgets.Border (borderWithLabel)
import Brick.Widgets.Border.Style (unicode)
import Brick.Widgets.Edit (Editor, editor, getEditContents, handleEditorEvent, renderEditor)

import Grisette.Unified (EvalModeTag (..))

import CLI
  ( LoadResult (..)
  , VerdictView (..)
  , SpecFormat (..)
  , includeDirsOption
  , loadStepTree
  , loadVerifyReplay
  , modelOption
  , p4FileArg
  , stfFileOption
  , Backend (..)
  )
import Runtime.Env (CPInputModel)
import P4 (eulerEvents)
import Session
  ( ActionView (..)
  , Command (..)
  , CurView (..)
  , Epoch (..)
  , EpochView (..)
  , Session (..)
  , View (..)
  , mkSession
  , runCommand
  , viewSession
  )

-- | Widget resource names (the scrollable viewports and the prompt).
data Name = SrcVP | HistVP | OutVP | Cmd
  deriving (Eq, Ord, Show)

data St = St
  { stSession :: Session
  , stOut     :: [String]
  , stEd      :: Editor String Name
  }

stEdL :: Lens' St (Editor String Name)
stEdL = lens stEd (\s e -> s {stEd = e})

-- | How to obtain the per-epoch event streams to debug.
data Mode
  = Stf FilePath
  | Ltl FilePath (CPInputModel 'S)

main :: IO ()
main =
  execParser opts >>= \(p4File, includeDirs, mode) ->
    case mode of
      Stf stfFile ->
        loadStepTree includeDirs p4File stfFile >>= \case
          Left err -> putStrLn err
          Right (root, nodeEval, src) ->
            case eulerEvents nodeEval root of
              Left err     -> putStrLn err
              Right events -> runTUI p4File src [Epoch events False]
      Ltl ltlFile model ->
        loadVerifyReplay SolverBackend NativeLtl includeDirs p4File ltlFile model >>= \case
          Left err -> putStrLn err
          Right lr -> case lrEpochs lr of
            []  -> putStrLn (verdictLine (lrVerdict lr) ++ " — nothing to debug")
            eps -> runTUI p4File (lrSrc lr) eps
  where
    opts =
      info
        ((,,) <$> p4FileArg <*> includeDirsOption <*> modeParser <**> helper)
        (progDesc "Step through a P4 program: STF replay (--stf) or verify→debug (--ltl)")
    modeParser =
      (Stf <$> stfFileOption)
        <|> (Ltl <$> ltlOpt <*> modelOption)
    ltlOpt =
      strOption (long "ltl" <> metavar "LTLFILE" <> help "P4-LTL property (verify→debug mode)")

verdictLine :: VerdictView -> String
verdictLine vv =
  vvStatus vv ++ maybe "" (\d -> " (k=" ++ show d ++ ")") (vvDepth vv) ++ ": " ++ vvReason vv

runTUI :: FilePath -> [String] -> [Epoch] -> IO ()
runTUI p4File src epochs = do
  let st0 =
        St
          { stSession = mkSession p4File src epochs
          , stOut = ["Commands: s into | o over | <n> select | j <n> jump | b back | [ ] / epoch <n> | bp <e>@<loc> | env | eval <expr> | q."]
          , stEd = editor Cmd (Just 1) ""
          }
  void (defaultMain app st0)

--------------------------------------------------------------------------------
-- Rendering
--------------------------------------------------------------------------------

app :: App St e Name
app =
  App
    { appDraw = drawUI
    , appChooseCursor = showFirstCursor
    , appHandleEvent = handleEvent
    , appStartEvent = pure ()
    , appAttrMap = const theMap
    }

drawUI :: St -> [Widget Name]
drawUI st =
  [ withBorderStyle unicode $
      vBox
        [ borderWithLabel (str (" source: " ++ sSrcName sess ++ "  (\8593/\8595 scroll) ")) (srcW st v)
        , vLimit 3 (borderWithLabel (str " epochs  ([ ] switch \183 epoch <n>) ") (epochW v))
        , vLimit 9 $
            hBox
              [ borderWithLabel (str " actions ") (actW v)
              , borderWithLabel (str " history  (j <n> jump, b back) ") (histW v)
              ]
        , vLimit 8 (borderWithLabel (str " output  (PgUp/PgDn scroll) ") (outW st))
        , borderWithLabel
            (str " p4dbg  \8212  s into \183 o over \183 <n> select \183 j <n> \183 b \183 [ ] epoch \183 env \183 eval <e> \183 bp <e>@<loc> \183 q ")
            (str "p4dbg> " <+> renderEditor (str . unlines) True (stEd st))
        ]
  ]
  where
    sess = stSession st
    v = viewSession sess

srcW :: St -> View -> Widget Name
srcW st v = viewport SrcVP Vertical $ vBox (zipWith renderLine [1 ..] (sSrc (stSession st)))
  where
    cur = vCurLine v
    renderLine i l =
      let body = (if Just i == cur then "\9654 " else "  ") ++ padNum i ++ "  " ++ expandTabs l
          w = str (if null body then " " else body)
       in if Just i == cur
            then visible (withAttr hlAttr w)
            else withAttr dimAttr w

epochW :: View -> Widget Name
epochW v = str (if null chips then " (single epoch) " else unwords chips)
  where
    chips = map chip (vEpochs v)
    chip e =
      (if evActive e then "[*" else "[ ")
        ++ show (evNum e)
        ++ (if evDrop e then " drop" else "")
        ++ " " ++ show (evCount e) ++ "ev]"

actW :: View -> Widget Name
actW v = vBox (cur : rows)
  where
    cur = str ("current: " ++ maybe "<none>" cvSummary (vCurrent v))
    rows =
      [ str ("  " ++ show (avIndex a) ++ ": " ++ avLabel a)
      | a <- vSteps v
      ]

histW :: View -> Widget Name
histW v = viewport HistVP Vertical $ vBox rows
  where
    rows =
      [ str (" j" ++ show (avIndex a) ++ ": " ++ avLabel a)
      | a <- vJumps v
      ]

outW :: St -> Widget Name
outW st = viewport OutVP Vertical $ vBox (map line (stOut st))
  where
    line l = str (let s = expandTabs l in if null s then " " else s)

theMap :: AttrMap
theMap =
  attrMap
    V.defAttr
    [ (hlAttr, V.black `on` V.yellow)
    , (dimAttr, fg V.brightBlack)
    ]

hlAttr, dimAttr :: AttrName
hlAttr = attrName "hl"
dimAttr = attrName "dim"

padNum :: Int -> String
padNum i = let s = show i in replicate (max 0 (4 - length s)) ' ' ++ s

expandTabs :: String -> String
expandTabs = concatMap (\c -> if c == '\t' then "    " else [c])

--------------------------------------------------------------------------------
-- Events
--------------------------------------------------------------------------------

handleEvent :: BrickEvent Name e -> EventM Name St ()
handleEvent (VtyEvent ev) = case ev of
  V.EvKey V.KEsc [] -> halt
  V.EvKey V.KEnter [] -> runCmd
  V.EvKey V.KUp [] -> vScrollBy (viewportScroll SrcVP) (-1)
  V.EvKey V.KDown [] -> vScrollBy (viewportScroll SrcVP) 1
  V.EvKey V.KPageUp [] -> vScrollPage (viewportScroll OutVP) Up
  V.EvKey V.KPageDown [] -> vScrollPage (viewportScroll OutVP) Down
  _ -> zoom stEdL (handleEditorEvent (VtyEvent ev))
handleEvent _ = pure ()

runCmd :: EventM Name St ()
runCmd = do
  st <- get
  let input = unwords (getEditContents (stEd st))
      clear s = put s {stEd = editor Cmd (Just 1) ""}
      apply hdr c =
        let (sess', out) = runCommand c (stSession st)
         in clear st {stSession = sess', stOut = ("$ " ++ hdr) : out}
  case words input of
    [] -> pure ()
    ("q" : _) -> halt
    ("quit" : _) -> halt
    ("env" : _) -> apply "env" Env
    ("eval" : rest) -> apply ("eval " ++ unwords rest) (Eval (unwords rest))
    ("bp" : rest) -> apply ("bp " ++ unwords rest) (SetBreakpoint (unwords rest))
    ("epoch" : n : _) | Just k <- readMaybe n -> apply ("epoch " ++ n) (SelectEpoch k)
    ["[" ] -> apply "epoch prev" (SelectEpoch (vCurEpoch (viewSession (stSession st)) - 1))
    ["]" ] -> apply "epoch next" (SelectEpoch (vCurEpoch (viewSession (stSession st)) + 1))
    ["s"] -> apply "step into" StepInto
    ["o"] -> apply "step over" StepOver
    ["b"] -> apply "back" Back
    ["j", n] | Just k <- readMaybe n -> apply ("jump " ++ n) (JumpTo k)
    (tok : _)
      | Just i <- readMaybe tok -> apply ("select " ++ tok) (Nav i)
      | otherwise -> clear st {stOut = ["unrecognized input: " ++ input]}
