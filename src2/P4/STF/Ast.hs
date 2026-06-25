{-# LANGUAGE LambdaCase #-}
{-# OPTIONS_GHC -Wno-partial-fields #-}
module STF.Ast where

import Data.Word (Word8)
import qualified Data.Map.Strict as Map
import Data.Char (intToDigit)
import Numeric (showIntAtBase)
import System.Random (StdGen, randoms)
import Text.Megaparsec.Pos (initialPos)
import qualified Surface.Ast as P4

-- | Represents a don't-care/wildcard byte in expected packet data
data DontCare = DontCare deriving (Show, Eq)

-- | A sequence of bytes, possibly containing wildcards
type ByteSequence = [Either DontCare Word8]

-- | Check if a ByteSequence contains no wildcards
isFullyDefined :: ByteSequence -> Bool
isFullyDefined = all (\case Right _ -> True; Left _ -> False)

-- | Replace all wildcards with random values
mkFullyDefined :: StdGen -> ByteSequence -> [Word8]
mkFullyDefined gen = zipWith (\r -> \case Right b -> b; Left _ -> r) (randoms gen)

-- | Pretty-print a ByteSequence as hex (wildcards shown as **)
pp :: ByteSequence -> String
pp = concatMap (\case
  Right b -> let s = showIntAtBase (16 :: Int) intToDigit (fromIntegral b :: Int) "" in if length s == 1 then '0':s else s
  Left _  -> "**")

-- | Compare concrete bytes against expected, skipping DontCare positions
compareBytes :: [Word8] -> ByteSequence -> Bool
compareBytes [] [] = True
compareBytes (_:as') (Left _ : es) = compareBytes as' es
compareBytes (a:as') (Right e : es) = a == e && compareBytes as' es
compareBytes _ _ = False

-- | A mirroring session configured via "mirroring_add" command
data MirroringEntry = MirroringEntry
  { meSession :: Integer             -- ^ Mirror session id
  , mePort    :: Integer             -- ^ Egress port for this session
  } deriving (Show, Eq)

-- | A PSA mirroring session configured via "mirroring_add_mc" command.
data MirrorMcEntry = MirrorMcEntry
  { mmeSession :: Integer            -- ^ Mirror session id
  , mmeGroup   :: Integer            -- ^ Multicast group id
  } deriving (Show, Eq)

-- | Query a mirroring session configured in the STF.
data MirrorGet = MirrorGet
  { mgSession :: Integer
  } deriving (Show, Eq)

-- | Multicast control-plane commands.
data MulticastCmd
  = McMgrpCreate Integer
  | McNodeCreate Integer [Integer]
  | McNodeAssociate Integer Integer
  deriving (Show, Eq)

-- | Register control-plane commands.
data RegisterCmd
  = RegisterRead
      { rcRegisterName  :: String
      , rcIndex         :: Integer
      , rcExpectedValue :: Maybe Integer
      }
  | RegisterWrite
      { rwRegisterName :: String
      , rwIndex        :: Integer
      , rwValue        :: Integer
      }
  | RegisterReset
      { rrRegisterName :: String
      }
  deriving (Show, Eq)

-- | Meter rate specification as written in an STF file.
data MeterRate = MeterRate
  { mrRateLiteral :: String
  , mrBurst       :: Integer
  } deriving (Show, Eq)

-- | Meter control-plane commands.
data MeterCmd
  = MeterSetRates String Integer MeterRate MeterRate
  | MeterArraySetRates String MeterRate MeterRate
  | MeterGetRates String Integer
  deriving (Show, Eq)

-- | A default action for a table, set via "setdefault" command
data DefaultAction = DefaultAction
  { daTableName  :: String         -- ^ Table name
  , daAction     :: String         -- ^ Action name
  , daActionArgs :: [ActionArg]    -- ^ Action arguments
  } deriving (Show, Eq)

-- | A table entry added via "add" command
data TableEntry = TableEntry
  { teTableName  :: String           -- ^ Fully qualified table name (e.g., "MyIngress.ipv4_lpm")
  , tePriority   :: Integer          -- ^ Match priority
  , teKeys       :: [MatchKey]       -- ^ Match keys
  , teAction     :: String           -- ^ Action name (e.g., "MyIngress.ipv4_forward")
  , teActionArgs :: [ActionArg]      -- ^ Action arguments
  } deriving (Show, Eq)

-- | A table key reference in a control-plane entry.
--
-- p4c eBPF STFs can refer to table keys positionally as @key.field0@,
-- @key.field1@, etc.  Those are not source field names; they mean "the Nth key
-- in this table's key declaration".
data MatchKeyRef
  = MatchKeyName String
  | MatchKeyPosition Int
  deriving (Show, Eq)

-- | A match key in a table entry.
data MatchKey = MatchKey
  { mkKeyRef :: MatchKeyRef          -- ^ Named or positional key reference
  , mkValue  :: MatchValue           -- ^ Match value
  } deriving (Show, Eq)

-- | Render a key reference in STF syntax.
matchKeyRefName :: MatchKeyRef -> String
matchKeyRefName (MatchKeyName name) = name
matchKeyRefName (MatchKeyPosition idx) = "key.field" ++ show idx

-- | Backward-compatible name view for code that still treats STF keys as
-- strings.  Positional keys render back to p4c's @key.fieldN@ spelling.
mkFieldName :: MatchKey -> String
mkFieldName = matchKeyRefName . mkKeyRef

-- | Match value from an STF entry.
--
-- @MatchValue v mask@ represents exact or masked values. @MatchPrefix@ keeps
-- p4c's LPM slash syntax distinct from explicit masks so the table matcher can
-- normalize the prefix once it knows the key width.
data MatchValue
  = MatchValue
      { mvValue :: Integer
      , mvMask  :: Maybe Integer
      }
  | MatchPrefix
      { mvPrefixValue  :: Integer
      , mvPrefixLength :: Int
      , mvPrefixBytes  :: Maybe Int
      }
  deriving (Show, Eq)

-- | Convert a MatchValue to a P4 Expression.
--
-- The surface grammar's 'P4.Mask' carries 'P4.Located' sub-expressions, so the
-- generated operands are wrapped at a synthesized source position (the same
-- @\<generated\>@ idiom the surface parser uses for synthesized nodes).
matchValueToExpr :: MatchValue -> P4.Expression
matchValueToExpr (MatchValue v Nothing)  = P4.p4IntLiteral v
matchValueToExpr (MatchValue v (Just m)) =
  let loc = P4.Located (initialPos "<generated>")
  in P4.Mask (loc (P4.p4IntLiteral v)) (loc (P4.p4IntLiteral m))
matchValueToExpr (MatchPrefix v _ _) = P4.p4IntLiteral v

-- | An action argument
data ActionArg = ActionArg
  { aaName  :: String                -- ^ Parameter name
  , aaValue :: Integer               -- ^ Parameter value
  } deriving (Show, Eq)

-- | Packet input or expected output
data PacketIO
  = PacketIn
    { piPort :: Int                  -- ^ Ingress port
    , piData :: ByteSequence         -- ^ Packet data
    }
  | PacketExpect
    { pePort       :: Int            -- ^ Expected egress port
    , peData       :: Maybe ByteSequence
        -- ^ Expected packet data. Nothing means any payload is accepted as long
        -- ^ as the packet appears on pePort.
    , peExactMatch :: Bool           -- ^ True if ends with $ (exact length match)
    }
  deriving (Show, Eq)

-- | One parsed STF statement in source order.
data StfStmt
  = StmtTableAdd TableEntry
  | StmtSetDefault DefaultAction
  | StmtMirrorAdd MirroringEntry
  | StmtMirrorAddMc MirrorMcEntry
  | StmtMirrorGet MirrorGet
  | StmtMulticast MulticastCmd
  | StmtRegister RegisterCmd
  | StmtMeter MeterCmd
  | StmtWait
  | StmtPacket PacketIO
  deriving (Show, Eq)

data TraceActionCall = TraceActionCall
  { tacTableName  :: String
  , tacActionName :: String
  , tacActionArgs :: [String]
  } deriving (Show, Eq)

-- | A complete STF test file
data STFFile = STFFile
  { stfStatements       :: [StfStmt]
  , stfTableEntries     :: [TableEntry]
  , stfDefaultActions   :: [DefaultAction]
  , stfMirroringEntries :: [MirroringEntry]
  , stfPackets          :: [PacketIO]
  , stfMulticastCmds    :: [MulticastCmd]
  , stfMirrorMcCmds     :: [MirrorMcEntry]
  , stfMirrorGets       :: [MirrorGet]
  , stfRegisterCmds     :: [RegisterCmd]
  , stfMeterCmds        :: [MeterCmd]
  , stfTraceActions     :: [String]
  , stfTraceActionCalls :: [TraceActionCall]
  , stfInputOverrides   :: Map.Map String Integer
  } deriving (Show, Eq)

-- | Helper to create an empty STF file
emptySTF :: STFFile
emptySTF = STFFile [] [] [] [] [] [] [] [] [] [] [] [] Map.empty

-- | Check if a test expects any output (i.e., packet is not dropped)
hasExpectedOutput :: STFFile -> Bool
hasExpectedOutput stf = any isExpect (stfPackets stf)
  where
    isExpect (PacketExpect {}) = True
    isExpect _ = False

-- | Get all input packets from an STF file
getInputPackets :: STFFile -> [PacketIO]
getInputPackets = filter isInput . stfPackets
  where
    isInput (PacketIn {}) = True
    isInput _ = False

-- | Get all expected outputs from an STF file
getExpectedOutputs :: STFFile -> [PacketIO]
getExpectedOutputs = filter isExpect . stfPackets
  where
    isExpect (PacketExpect {}) = True
    isExpect _ = False
