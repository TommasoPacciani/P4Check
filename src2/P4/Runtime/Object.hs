{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}

module Runtime.Object
  ( ObjectId(..)
  ) where

import GHC.Generics (Generic)
import Data.Data (Data)
import Grisette (Default(..), Mergeable)

newtype ObjectId = ObjectId Int
  deriving (Eq, Ord, Show, Generic, Data)
  deriving Mergeable via (Default ObjectId)
