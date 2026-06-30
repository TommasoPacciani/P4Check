{-# LANGUAGE DataKinds #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Symbolic-inclusion ("containment") check against the @src2@ evaluator.
--
-- The dual of the concrete STF replay ('STF.Run'): instead of pinning the
-- control plane to the STF's table entries and asking "does the program produce
-- exactly this output", we ABSTRACT the control plane and ask "is the STF's
-- reference (input,output) observation INCLUDED in the set of behaviours the
-- symbolic model admits". Inclusion holds iff some satisfiable execution branch
-- reproduces the STF @expect@ outputs.
--
-- The control-plane abstraction is the dual axis: a program is checked under
-- BOTH the abstract action model ('SymbolicTable' — any declared action with
-- fresh data) and the bounded-symbolic-entries model ('SymbolicEntries'); the
-- two passes are reported separately and never collapsed.
module STF.SymbolicRun
  ( PassResult(..)
  , SymVerdict(..)
  , CPInputModel(..)
  , ActionLifetime(..)
  , checkStfInclusion
  , checkInclusionUnder
  , stfSymRunInput
  , stfSymPacketInputs
  ) where

import Data.Proxy (Proxy(..))
import Data.Type.Equality ((:~:)(Refl))
import Data.Word (Word8)
import qualified Data.Map.Strict as Map
import GHC.TypeNats (sameNat)

import Grisette
import qualified Grisette.Unified as U
import Grisette.Unified (EvalModeTag(..))

import qualified Surface.Ast as P4
import qualified STF.Ast as STF

import Foundation.Type (Error)
import Runtime.Ops
  ( toIdent, mkSymWordN, mkFreshSymWordNFromIdent, concatBits
  , someBVWidth, sliceTopBitsSymWordN, sliceBottomBitsSymWordN, getWidth )
import Runtime.Value (Value(..), Packet(..), OutCopy(..), EmittedPacket(..))
import Runtime.Packet (emittedPacketCursor)
import Runtime.Env
  ( RunConfig(..), CPInputModel(..), ActionLifetime(..), CPFanoutModel(..)
  , ControlPlaneInput(..), emptyReplicationConfig
  , MissingInputPolicy(..)
  , initialControlPlane, rtControlPlane
  , emptyConfig, rtPersistentState )
import ControlPlane (havocAll)
import Runtime.Monad (runIWithContext)
import Eval.Input (PacketInput(..), RunInput(..), SeedMode(..), seedPersistentState)
import Driver (prepareP4, PreparedP4(..), RunP4Error(..))

--------------------------------------------------------------------------------
-- Verdict
--------------------------------------------------------------------------------

-- | The outcome of a single control-plane-abstraction pass. Three states: a
-- setup failure ('PassError') is NOT conflated with a genuine non-inclusion
-- ('Excluded') — a crash and "the program cannot reproduce the reference output"
-- are different facts.
data PassResult = Included | Excluded | PassError String
  deriving (Eq, Show)

-- | The dual verdict: inclusion under each of the two control-plane models,
-- reported independently.
data SymVerdict = SymVerdict
  { underSymbolicTable   :: PassResult
  , underSymbolicEntries :: PassResult
  }
  deriving (Eq, Show)

--------------------------------------------------------------------------------
-- Entry point
--------------------------------------------------------------------------------

-- | Run the symbolic-inclusion check under both control-plane models and report
-- each separately. 'IO' because each pass calls the solver.
checkStfInclusion :: P4.Program -> STF.STFFile -> IO SymVerdict
checkStfInclusion prog stf =
  SymVerdict <$> checkInclusionUnder (CPByActions Fixed) prog stf
             <*> checkInclusionUnder CPByEntries         prog stf

-- | A single control-plane-abstraction pass: is the STF reference output
-- included in the behaviours the @model@ admits? @Included@ iff some satisfiable
-- branch reproduces the expectation; setup failure is 'PassError', not 'Excluded'.
checkInclusionUnder :: CPInputModel 'S -> P4.Program -> STF.STFFile -> IO PassResult
checkInclusionUnder model prog stf = case runStfSym model prog stf of
  Left e  -> pure (PassError (show e))
  Right u -> withSolver z3 $ \solver ->
    solverSolveExcept solver
      (\case
          Right outs -> outMatchesExpected outs (STF.getExpectedOutputs stf)
          Left _     -> con False)
      u
    >>= \case
          Right _ -> pure Included
          Left _  -> pure Excluded

--------------------------------------------------------------------------------
-- Symbolic run: STF.Run.runStf in 'S, trace threaded, branch Union kept
--------------------------------------------------------------------------------

-- | The 'S analogue of 'STF.Run.runStf': prepare once, seed registers, step
-- every STF input packet threading persistent state across the trace, and KEEP
-- the symbolic branch 'Union' (no 'runIdentity' collapse). The control plane is
-- abstracted by @model@; the STF table entries are deliberately NOT used.
runStfSym
  :: CPInputModel 'S -> P4.Program -> STF.STFFile
  -> Either RunP4Error (U.BaseMonad 'S (Either Error [[OutCopy 'S]]))
runStfSym model prog stf =
  let ri = stfSymRunInput model stf
  in flip fmap (prepareP4 prog ri) $ \p ->
       fmap (fmap (\((outs, _), _, _) -> outs))
         $ runIWithContext @'S
             (do p4Instantiate p
                 mapM (p4Step p) (stfSymPacketInputs stf))
             (p4Context p)
             ((emptyConfig @'S)
                { rtPersistentState = seedPersistentState (riSeed ri)
                , rtControlPlane    = initialControlPlane model
                })
             (toIdent (rcSymbolNamespace (riRunConfig ri)))

-- | Per-run environment for inclusion: NO STF entries (unconstrained control
-- plane); @model@ is the dual axis the two passes vary over.
stfSymRunInput :: CPInputModel 'S -> STF.STFFile -> RunInput 'S
stfSymRunInput model _ = RunInput
  { riControl     = ControlPlaneInput
      { cpiTables      = model
      , cpiFanout      = FanoutConcrete
      , cpiReplication = emptyReplicationConfig
      , cpiNetPorts    = []
      }
  , riSeed        = SeedInitial
  , riConstraints = []
  , riBinders     = []
  , riRunConfig   = RunConfig
      { rcRecircBound     = 8
      , rcSymbolNamespace = "stfsym"
      , rcMissingPolicy   = Permissive
      }
  }

-- | One symbolic 'PacketInput' per STF input packet. The packet bytes come from
-- the STF input; the port and provided metadata are concrete values lifted into
-- 'S at their minimal width (the arch seeding normalizes the port width).
stfSymPacketInputs :: STF.STFFile -> [PacketInput 'S]
stfSymPacketInputs stf =
  [ PacketInput
      { piPacket   = symPacketFromBytes ("in" ++ show i) (STF.piData pin)
      , piPort     = mkSymWordN (max 1 (bitLen pp)) pp
      , piMetadata = [ (n, VBits (con True) (mkSymWordN (max 1 (bitLen v)) v))
                     | (n, v) <- Map.toList (STF.stfInputOverrides stf) ]
      , piControl  = if i == 0 then havocAll else []
      , piTime     = Nothing
      }
  | (i, pin) <- zip [0 :: Int ..] (STF.getInputPackets stf)
  , let pp = toInteger (STF.piPort pin)
  ]

-- | A symbolic input packet from an STF byte sequence: a concrete byte lifts to
-- a fixed 8-bit value; a don't-care byte becomes a FRESH symbolic byte. The
-- length is known (byte count) — only contents are unknown.
symPacketFromBytes :: String -> STF.ByteSequence -> Packet 'S
symPacketFromBytes tag bytes = PacketCursor
  { bits    = case zip [0 :: Int ..] bytes of
                []  -> mkSymWordN 8 0
                ixb -> foldl1 concatBits (map byteBits ixb)
  , cursor  = con 0
  , wireLen = con (fromIntegral (8 * length bytes))
  }
  where
    byteBits (_, Right w) = mkSymWordN 8 (toInteger w)
    byteBits (i, Left _)  =
      mkFreshSymWordNFromIdent (toIdent ("stfsym." ++ tag ++ ".byte" ++ show i)) 8

-- | Minimal bit-width of a non-negative integer (mirrors 'STF.Run.bvOfInteger').
bitLen :: Integer -> Int
bitLen 0 = 0
bitLen m = 1 + bitLen (m `div` 2)

--------------------------------------------------------------------------------
-- Containment predicate: 'S dual of STF.Run.checkStf
--------------------------------------------------------------------------------

-- | Holds iff the symbolic outputs reproduce the STF expectations. The set of
-- PRESENT copies must be in exact bijection with the expected outputs: every
-- expected output is matched by a distinct present copy, and every unselected
-- copy is absent (no leftover output, matching concrete 'checkStf').
outMatchesExpected :: [[OutCopy 'S]] -> [STF.PacketIO] -> SymBool
outMatchesExpected outsByPacket expects =
  foldr (.||) (con False)
    [ foldr (.&&) (con True) (zipWith matchOne expects sel)
        .&& foldr (.&&) (con True) [ symNot (ocPresent c) | c <- leftover ]
    | (sel, leftover) <- selections (length expects) copies
    ]
  where
    copies = concat outsByPacket

    -- Ordered injective selections of length k from xs, paired with the leftovers.
    selections :: Int -> [a] -> [([a], [a])]
    selections 0 xs = [([], xs)]
    selections _ [] = []
    selections k xs =
      [ (y : ys, leftover)
      | (i, y)        <- zip [0 :: Int ..] xs
      , (ys, leftover) <- selections (k - 1) [ x | (j, x) <- zip [0 :: Int ..] xs, j /= i ]
      ]

    matchOne (STF.PacketExpect ep eb ex) c =
      ocPresent c .&& portEq (ocPort c) ep .&& bytesEq (ocPacket c) eb ex
    matchOne _ _ = con False

-- | A present copy's port must equal the expected port, compared at the copy's
-- own carrier width.
portEq :: Maybe (U.GetSomeWordN 'S) -> Int -> SymBool
portEq Nothing _ = con False
portEq (Just sp) ep = case sp of
  SomeBV (p :: SymWordN n) -> p .== con (fromIntegral ep)
  SomeBVLit _              -> con False

-- | Byte comparison over the composed emitted packet: emitted headers followed
-- by the unparsed packet tail. The live length may be symbolic, so we slice the
-- top @8*M@ expected bits and constrain the length rather than slicing by it.
-- @$@/exact requires exact live length; otherwise the expected bytes are a
-- prefix. A don't-care byte matches any.
bytesEq :: EmittedPacket 'S -> Maybe STF.ByteSequence -> Bool -> SymBool
bytesEq _ Nothing   _        = con True
bytesEq ep (Just bs) exactLen
  | expW == 0   = if exactLen then wireLen pkt .== con 0 else con True
  | bufW < expW = con False
  | otherwise   = lenOk .&& bytesMatch (sliceTopBitsSymWordN expW (bits pkt)) bs
  where
    pkt = emittedPacketCursor ep
    expW = 8 * length bs
    bufW = someBVWidth (bits pkt)
    lenOk
      | exactLen  = wireLen pkt .== con (fromIntegral expW)
      | otherwise = wireLen pkt .>= con (fromIntegral expW)

-- | Byte-by-byte equality, MSB-first, over a width-@8*M@ bit slice.
bytesMatch :: U.GetSomeWordN 'S -> STF.ByteSequence -> SymBool
bytesMatch = go
  where
    go _   []         = con True
    go cur (b : rest) =
      let w  = getWidth cur
          hd = byteEq (sliceTopBitsSymWordN 8 cur) b
      in hd .&& case rest of
           [] -> con True
           _  | w <= 8    -> con False
              | otherwise -> go (sliceBottomBitsSymWordN (w - 8) cur) rest

byteEq :: U.GetSomeWordN 'S -> Either STF.DontCare Word8 -> SymBool
byteEq _  (Left _)  = con True
byteEq sb (Right b) = case sb of
  SomeBV (w :: SymWordN n) -> case sameNat (Proxy @n) (Proxy @8) of
    Just Refl -> w .== con (fromIntegral b)
    Nothing   -> con False
  SomeBVLit _ -> con False
