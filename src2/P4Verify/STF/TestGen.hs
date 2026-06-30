{-# LANGUAGE GHC2024 #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Differential test generation: the dual of 'STF.Run'. Symbolically execute a
-- program over an open-by-default input (fully-symbolic packet with optional
-- byte pins; optional port/metadata), enumerate reachable concrete behaviours by
-- per-branch model solving + blocking-clause peeling over the input AND
-- control-plane-choice symbols, and lower each model into a runnable 'STF.STFFile'
-- with mandatory @expect@ lines. Every generated file is self-validated by
-- replaying it back through 'STF.Run' before it ships.
--
-- The control plane is the 'CPByActions' abstraction: each table apply mints a
-- symbolic action choice ('ApplyWitness'), and a solved model's hit witnesses
-- become concrete @add@ rows via the (post-P1-sound) 'Verify.Counterexample'
-- synthesis. This is Slice 1: one input packet, scalar inputs, registers seeded
-- at their defaults (cross-epoch register state is Slice 2).
module STF.TestGen
  ( PacketConstraint(..)
  , GenInput(..)
  , GenConfig(..)
  , defaultGenInput
  , generateTests
  , renderSTF
  , validateSTF
  ) where

import Data.Bits (shiftR)
import Data.List (intercalate, nub)
import Data.Maybe (mapMaybe)
import Data.Word (Word8)
import Numeric (showHex)

import Grisette
  ( Model, SymBool, SymInteger, SymWordN, WordN, SomeBV(..)
  , Fresh, simpleFresh, runFresh
  , EvalSym(evalSym), ToCon(toCon), con, evalSym, toGuardedList, symAnd, symNot, (.&&), (.==) )
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import qualified STF.Ast as STF

import Core (KeyMatchKind(..))
import Driver (prepareP4, PreparedP4(..))
import Foundation.Type (Error)
import Runtime.Ops (toIdent, mkSymWordN, concatBits, someBVWidth)
import Runtime.Value (Value(..), Packet(..), OutCopy(..))
import Runtime.Value.Conversion (serializedBitsToBytes)
import Runtime.Packet (emittedPacketCursor)
import Runtime.Env
  ( AssocMap, RunConfig(..), MissingInputPolicy(..)
  , CPInputModel(..), ActionLifetime(..)
  , ControlPlaneInput(..), CPFanoutModel(..), emptyReplicationConfig
  , TableShape(..), TableAction(..), ApplyWitness(..) )
import Eval.Input (PacketInput(..), RunInput(..), SeedMode(..))
import STF.Run (runStf, stfReplayRung, checkStf, StfRun, StfVerdict(..), tableSchemas)
import STF.Parser (parseSTF)
import Verify.Trace (StepObs(..), JointState, buildTracePrepared, witnessBuckets, traceWitnesses)
import Verify.Counterexample (concretizeWitness)
import Verify.Solver (SolverStatus(..), checkSat)

--------------------------------------------------------------------------------
-- Input model (open by default, optionally pinned)
--------------------------------------------------------------------------------

-- | A constraint overlay on a fully-symbolic packet: 'pcLen' bytes, with the
-- positions in 'pcPins' fixed to a concrete byte and the rest symbolic.
-- 'pcOpenTail' (a symbolic length past 'pcLen') is a Slice-2 refinement.
data PacketConstraint = PacketConstraint
  { pcLen      :: !Int
  , pcPins     :: ![(Int, Word8)]
  , pcOpenTail :: !Bool
  }

-- | The three input sources, each open unless pinned. 'giControl' defaults to
-- @CPByActions Fixed@; 'giSeed' is 'SeedInitial' in Slice 1.
data GenInput = GenInput
  { giPacket   :: !PacketConstraint
  , giPort     :: !(Maybe Integer)
  , giMetadata :: ![(String, Maybe Integer)]
  , giControl  :: !(CPInputModel 'S)
  , giSeed     :: !(SeedMode 'S)
  }

data GenConfig = GenConfig
  { gcInput     :: !GenInput
  , gcMaxTests  :: !Int
  , gcNamespace :: !String
  }

-- | The canonical open input: a fully-symbolic packet of @len@ bytes, ingress
-- port 0, no metadata, @CPByActions Fixed@ control, default registers.
defaultGenInput :: Int -> GenInput
defaultGenInput len = GenInput
  { giPacket   = PacketConstraint { pcLen = len, pcPins = [], pcOpenTail = False }
  , giPort     = Just 0
  , giMetadata = []
  , giControl  = CPByActions Fixed
  , giSeed     = SeedInitial
  }

--------------------------------------------------------------------------------
-- Symbolic input construction
--------------------------------------------------------------------------------

-- | A blocking-clause atom: a symbolic choice that a found model pins, so the
-- next model is forced to differ on at least one of them.
data BlockAtom = BWord (U.GetSomeWordN 'S) | BBool SymBool | BInt SymInteger

-- | The built symbolic input: the 'PacketInput' fed to the trace and the
-- symbolic packet (kept for model byte-lowering).
data SymInput = SymInput
  { siPacketInput :: PacketInput 'S
  , siPacket      :: Packet 'S
  }

-- | Minimal bit-width of a non-negative integer (mirrors 'STF.Run').
bitLen :: Integer -> Int
bitLen 0 = 0
bitLen m = 1 + bitLen (m `div` 2)

-- | Build the symbolic input honoring the pins. Fails loud on the deferred cases
-- (open packet tail, symbolic metadata field) rather than fabricating them.
buildSymInput :: String -> GenInput -> Either String SymInput
buildSymInput ns gi = do
  let pc = giPacket gi
  if pcOpenTail pc
    then Left "testgen: open packet tail unsupported in Slice 1 (set pcOpenTail = False)"
    else Right ()
  metaVals <- traverse metaField (giMetadata gi)
  let n     = pcLen pc
      pins  = pcPins pc
      -- Unpinned bytes/port are anonymous fresh inputs: drawn from Grisette's
      -- 'Fresh' monad, which owns their uniqueness (the namespace root identifier
      -- plus its auto-incrementing index). Pinned bytes/port are concrete values
      -- lifted into symbolic mode, not variables.
      byteAt i = case lookup i pins of
        Just w  -> pure (mkSymWordN 8 (toInteger w))
        Nothing -> simpleFresh (8 :: Int)
      genLeaves :: Fresh (SomeBV SymWordN, SomeBV SymWordN)
      genLeaves = do
        bytes <- traverse byteAt [0 .. n - 1]
        prt   <- case giPort gi of
                   Just p  -> pure (mkSymWordN (max 1 (bitLen p)) p)
                   Nothing -> simpleFresh (9 :: Int)
        let pktBits = case bytes of
              [] -> mkSymWordN 8 0
              bs -> foldl1 concatBits bs
        pure (pktBits, prt)
      (bitsBV, portBV) = runFresh genLeaves (toIdent ns)
      pkt = PacketCursor
        { bits    = bitsBV
        , cursor  = con 0
        , wireLen = con (fromIntegral (8 * n) :: WordN 32)
        }
  Right SymInput
    { siPacketInput = PacketInput
        { piPacket   = pkt
        , piPort     = portBV
        , piMetadata = metaVals
        , piControl  = []
        , piTime     = Nothing
        }
    , siPacket      = pkt
    }
  where
    metaField (nm, Just v)  = Right (nm, VBits (con True) (mkSymWordN (max 1 (bitLen v)) v))
    metaField (nm, Nothing) =
      Left ("testgen: symbolic metadata field " ++ nm ++ " unsupported in Slice 1 (pin it)")

-- | The per-run symbolic environment: the chosen control-plane model, the seed,
-- and the namespace. No input constraints (pins are baked into the values).
genRunInput :: String -> GenInput -> RunInput 'S
genRunInput ns gi = RunInput
  { riControl     = ControlPlaneInput
      { cpiTables      = giControl gi
      , cpiFanout      = FanoutConcrete
      , cpiReplication = emptyReplicationConfig
      , cpiNetPorts    = []
      }
  , riSeed        = giSeed gi
  , riConstraints = []
  , riBinders     = []
  , riRunConfig   = RunConfig
      { rcRecircBound     = 8
      , rcSymbolNamespace = ns
      , rcMissingPolicy   = Permissive
      }
  }

-- | Prepare the program and build the symbolic single-packet trace.
prepareGen
  :: String -> P4.Program -> GenInput
  -> Either String (PreparedP4 'S, SymInput, U.BaseMonad 'S (Either Error (JointState 'S, [StepObs 'S])))
prepareGen ns prog gi = do
  symIn <- buildSymInput ns gi
  let ri = genRunInput ns gi
  p <- either (Left . show) Right (prepareP4 prog ri)
  Right (p, symIn, buildTracePrepared p ri [siPacketInput symIn])

--------------------------------------------------------------------------------
-- Model enumeration
--------------------------------------------------------------------------------

-- | Concrete truth of a 'SymBool' under a model (unbound symbols default).
modelTrue :: Model -> SymBool -> Bool
modelTrue m b = toCon (evalSym True m b) == Just True

-- | The pin predicate "this atom equals its model value".
pinAtom :: Model -> BlockAtom -> SymBool
pinAtom m = \case
  BWord sb -> case sb of
    SomeBV (w :: SymWordN k) -> w .== con (safeEval m "pinAtom.word" w :: WordN k)
    SomeBVLit _              -> con True
  BBool b  -> b .== con (safeEval m "pinAtom.bool" b :: Bool)
  BInt i   -> i .== con (safeEval m "pinAtom.integer" i :: Integer)

-- | "Differ from this model on at least one atom" — one blocking clause.
blockModel :: [BlockAtom] -> Model -> SymBool
blockModel atoms m = symNot (symAnd (map (pinAtom m) atoms))

-- | Per branch, solve its guard then peel further models that differ on the
-- input/choice atoms; cap the total across branches at @cap@.
enumerateModels :: Int -> [(SymBool, [BlockAtom], a)] -> IO [(Model, a)]
enumerateModels cap = go cap
  where
    go _ [] = pure []
    go budget ((g, atoms, x) : rest)
      | budget <= 0 = pure []
      | otherwise = do
          ms   <- peel budget g atoms []
          more <- go (budget - length ms) rest
          pure (map (\m -> (m, x)) ms ++ more)
    peel budget g atoms acc
      | budget <= 0 = pure (reverse acc)
      | otherwise   =
          checkSat (g .&& symAnd [ blockModel atoms m | m <- acc ]) >>= \case
            SolverSat (Just m) -> peel (budget - 1) g atoms (m : acc)
            _                  -> pure (reverse acc)

--------------------------------------------------------------------------------
-- Concretization
--------------------------------------------------------------------------------

-- | The integer value of a width-erased symbolic word under a model.
someWordModelInt :: Model -> U.GetSomeWordN 'S -> Integer
someWordModelInt m = \case
  SomeBV (w :: SymWordN k) -> toInteger (safeEval m "someWordModelInt" w :: WordN k)
  SomeBVLit _              -> error "testgen: SomeBVLit has undetermined width"

-- | The live wire bytes of a (symbolic) emitted/input packet under a model:
-- emitted headers followed by the unparsed tail, top-aligned MSB-first (the
-- 'STF.Run' byte convention).
packetBytes :: String -> Model -> Packet 'S -> [Word8]
packetBytes label m pkt
  | live <= 0 = []
  | otherwise = map fromIntegral
      (serializedBitsToBytes (someWordModelInt m (bits pkt) `shiftR` (someBVWidth (bits pkt) - live), live))
  where
    live = fromIntegral (safeWireLen (wireLen pkt)) :: Int
    safeWireLen :: SymWordN 32 -> WordN 32
    safeWireLen w = case toCon (evalSym True m w) of
      Just v  -> v
      Nothing -> error ("packetBytes." ++ label ++ ".wireLen: evalSymToCon remained non-concrete: " ++ show (evalSym True m w))

safeEval :: (EvalSym a, ToCon a b) => Model -> String -> a -> b
safeEval m label a = case toCon (evalSym True m a) of
  Just v  -> v
  Nothing -> error (label ++ ": evalSymToCon remained non-concrete")

-- | The model's concrete input packet: port + byte sequence.
concretizeInPacket :: Model -> Integer -> Packet 'S -> STF.PacketIO
concretizeInPacket m port pkt = STF.PacketIn (fromInteger port) (map Right (packetBytes "input" m pkt))

-- | A present output copy → an exact-length @expect@ line; an absent copy → none.
concretizeOutCopy :: Model -> OutCopy 'S -> Maybe STF.PacketIO
concretizeOutCopy m oc
  | not (modelTrue m (ocPresent oc)) = Nothing
  | otherwise = Just (STF.PacketExpect (fromInteger port) (Just (map Right bytes)) True)
  where
    port  = maybe 0 (someWordModelInt m) (ocPort oc)
    bytes = packetBytes "output" m (emittedPacketCursor (ocPacket oc))

-- | The integer view of a concrete scalar value (table key / action arg).
vInt :: Value 'C -> Integer
vInt = \case
  VBits _ bv    -> toInteger bv
  VBool _ b     -> if b then 1 else 0
  VInt _ _ i    -> i
  VInteger _ i  -> i
  v             -> error ("testgen: non-scalar control value: " ++ show v)

-- | A concrete hit witness → an STF @add@ row. Keys are emitted positionally
-- (@key.fieldN@); selector columns are dropped (wildcard). A miss synthesizes no
-- row (the program default reproduces it); profile/selector tables fail loud.
witnessToEntry :: AssocMap P4.Name TableShape -> ApplyWitness 'C -> Either String (Maybe STF.TableEntry)
witnessToEntry schemas w
  | not (awHit w) = Right Nothing
  | otherwise = case lookup (awTable w) schemas of
      Nothing    -> Left ("testgen: unknown table " ++ awTable w)
      Just shape -> case tsImpl shape of
        Just _  -> Left ("testgen: profile/selector table " ++ awTable w ++ " deferred to Slice 3")
        Nothing ->
          let actions = tsActions shape
              idx     = fromInteger (awWhich w)
          in if idx < 0 || idx >= length actions
               then Left ("testgen: action index " ++ show (awWhich w) ++ " out of range [0,"
                          ++ show (length actions) ++ ") for table " ++ awTable w
                          ++ " (witness range-constraint invariant violated)")
               else if not (tsInstallable shape !! idx)
               then Left ("testgen: action index " ++ show idx ++ " (" ++ taControlName (actions !! idx)
                          ++ ") is @defaultonly / not controller-installable in table " ++ awTable w)
               else
                 let ta = actions !! idx; actPtys = taParamTypes ta
                 in case lookup (taIdentity ta) (awData w) of
                      Nothing -> Left ("testgen: no control-plane data minted for action " ++ taIdentity ta
                                       ++ " in table " ++ awTable w)
                      Just vs
                        | length vs /= length actPtys ->
                            Left ("testgen: action " ++ taControlName ta ++ " data arity " ++ show (length vs)
                                  ++ " /= " ++ show (length actPtys) ++ " directionless params in table " ++ awTable w)
                        | otherwise ->
                            let actArgs = [ STF.ActionArg ("a" ++ show j) (vInt v) | (j, v) <- zip [0 :: Int ..] vs ]
                                keys = [ STF.MatchKey (STF.MatchKeyPosition i) (STF.MatchValue (vInt v) Nothing)
                                       | (i, (km, _ty), v) <- zip3 [0 ..] (tsKeys shape) (awKey w)
                                       , km /= SelectorKey ]
                            in Right (Just (STF.TableEntry (tsControlName shape) 0 keys (taControlName ta) actArgs))

-- | Lower one solved branch into an STF: synthesized @add@ rows + the input
-- packet + the @expect@ lines for its present output copies (single epoch).
branchToSTF
  :: Model -> AssocMap P4.Name TableShape -> SymInput
  -> (JointState 'S, [StepObs 'S]) -> Either String STF.STFFile
branchToSTF m schemas symIn (_j0, obs) = do
  let witnesses = concatMap snd (witnessBuckets Fixed obs)
  entries <- mapMaybeM (witnessToEntry schemas . concretizeWitness m) witnesses
  let lastObs = last obs
      port    = someWordModelInt m (piPort (siPacketInput symIn))
      pin     = concretizeInPacket m port (siPacket symIn)
      expects = mapMaybe (concretizeOutCopy m) (soEgress lastObs)
  Right STF.emptySTF
    { STF.stfStatements   = map STF.StmtTableAdd entries ++ map STF.StmtPacket (pin : expects)
    , STF.stfTableEntries = entries
    , STF.stfPackets      = pin : expects
    }
  where mapMaybeM f xs = (\rs -> [ r | Just r <- rs ]) <$> traverse f xs

--------------------------------------------------------------------------------
-- Render + validate + driver
--------------------------------------------------------------------------------

-- | Render an STF to @.stf@ text: @add@ rows, then the input @packet@, then the
-- @expect@ lines. Round-trips through 'STF.Parser.parseSTF'.
renderSTF :: STF.STFFile -> String
renderSTF stf = unlines (map addLine (STF.stfTableEntries stf) ++ concatMap pktLine (STF.stfPackets stf))
  where
    addLine te = unwords $
      ["add", STF.teTableName te]
      ++ [ STF.mkFieldName k ++ ":" ++ hex (keyVal k) | k <- STF.teKeys te ]
      ++ [ STF.teAction te ++ "("
           ++ intercalate ", " [ STF.aaName a ++ ":" ++ hex (STF.aaValue a) | a <- STF.teActionArgs te ]
           ++ ")" ]
    keyVal k = case STF.mkValue k of
      STF.MatchValue v _    -> v
      STF.MatchPrefix v _ _ -> v
    pktLine (STF.PacketIn p d) = ["packet " ++ show p ++ " " ++ STF.pp d]
    pktLine (STF.PacketExpect p md ex) =
      ["expect " ++ show p ++ maybe "" (\d -> " " ++ STF.pp d ++ (if ex then "$" else "")) md]
    hex n = "0x" ++ showHex n ""

-- | Self-validate a generated STF: render it, parse it back, replay it through
-- the concrete runner, and assert its outputs match its own @expect@ lines.
validateSTF :: P4.Program -> STF.STFFile -> Either String ()
validateSTF prog stf = case parseSTF (renderSTF stf) of
  Left e      -> Left ("testgen: generated STF failed to parse: " ++ show e ++ "\n" ++ renderSTF stf)
  Right stf'  -> case stfReplayRung Nothing prog >>= \rc -> runStf rc prog stf' of
    Left de         -> Left ("testgen: replay dispatch error: " ++ show de ++ "\n" ++ renderSTF stf)
    Right (Left ee) -> Left ("testgen: replay eval error: " ++ show ee ++ "\n" ++ renderSTF stf)
    Right (Right r) -> verdict r stf'
  where
    verdict :: StfRun -> STF.STFFile -> Either String ()
    verdict r stf' = case checkStf stf' r of
      StfPass      -> Right ()
      StfFail errs -> Left ("testgen: self-validation failed:\n" ++ unlines errs ++ "--- STF ---\n" ++ renderSTF stf)

-- | Program + config → validated STFs: one per reachable concrete behaviour
-- (per branch + blocking-clause peeling), capped at 'gcMaxTests', deduplicated,
-- each self-validated before it is returned.
generateTests :: GenConfig -> P4.Program -> IO (Either String [STF.STFFile])
generateTests cfg prog = case prepareGen (gcNamespace cfg) prog (gcInput cfg) of
  Left e -> pure (Left e)
  Right (p, symIn, result) -> do
    let schemas   = tableSchemas p
        guarded   = toGuardedList result
        ctrlAtoms obs = concat [ [BBool (awHit w), BInt (awWhich w)] | (_, w) <- traceWitnesses obs ]
        branches =
          [ (g, ctrlAtoms obs, (j0, obs))
          | (g, Right (j0, obs)) <- guarded ]
    models <- enumerateModels (gcMaxTests cfg) branches
    let taken = [ (m, x) | (m, x@(_, obs)) <- models, not (null obs), modelTrue m (soTaken (last obs)) ]
    pure $
      if null taken
        then Left (noBehaviourDiagnostic guarded branches models)
        else do
          stfs <- traverse (\(m, x) -> branchToSTF m schemas symIn x) taken
          let uniq = nub stfs
          mapM_ (validateSTF prog) uniq
          Right uniq

-- | Explain an empty generation run: every explored path terminated without
-- committing a post-state, so no test could be lowered. Classify the symbolic
-- result — uncaught errors (raised outside the per-epoch recovery), and the
-- per-path faults recorded by 'buildTracePrepared' (a non-benign interpreter
-- fault carries its 'soFault'; a benign one is a parser reject / packet-too-short
-- / pruned assumption) — so the missing construct or extern is named rather than
-- swallowed as a silent zero-test result.
noBehaviourDiagnostic
  :: [(SymBool, Either Error (JointState 'S, [StepObs 'S]))]
  -> [(SymBool, [BlockAtom], (JointState 'S, [StepObs 'S]))]
  -> [(Model, (JointState 'S, [StepObs 'S]))]
  -> String
noBehaviourDiagnostic guarded branches models = unlines $
  [ "testgen: generated 0 tests — every explored path terminated without committing a post-state." 
  , "  branches explored: " ++ show (length branches)
      ++ "; satisfiable models: " ++ show (length models) ]
  ++ [ "  uncaught errors (raised outside per-epoch recovery):" | not (null uncaught) ]
  ++ map ("    - " ++) uncaught
  ++ [ "  per-path faults (no post-state committed):" | not (null faults) ]
  ++ map ("    - " ++) faults
  where
    uncaught = nub [ show e | (_, Left e) <- guarded ]
    faults   = nub
      [ case soFault o of
          Just err -> "fault: " ++ show err
          Nothing  -> "benign termination (parser reject / packet-too-short / pruned assumption)"
      | (_, Right (_, obs)) <- guarded, not (null obs)
      , let o = last obs, toCon (soTaken o) == Just False ]
