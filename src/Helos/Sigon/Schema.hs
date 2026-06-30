{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

{-| ATTENTION!

  This module is volatile, not well documented and contains code co-evolving
  with applications of it, the latter necessitating quick and easy availability
  of it which is solved by publishing it in the helos repository.

  Please do not expect this to fulfill any standards, nor see it as
  reflecting the code publishing or documentation standards of the author.

  Author:   Daniel Jentsch
  License:  See License file in the helos repository root directory
  URL:      <https://github.com/danieljentsch/helos>
-}

module Helos.Sigon.Schema where

import Data.Binary.Get (Get, runGet)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

newtype Substrate schema m
  = Substrate { unSubstrate :: forall a. Parser schema a -> m a }

newtype Parser schema r =
  Parser { unParser :: schema (Parser schema) r }


instance Functor (schema (Parser schema)) => Functor (Parser schema) where
  fmap f (Parser coll) = Parser $ fmap f coll


runGetString :: Get LBS.ByteString -> String -> String
runGetString g = LBSUTF8.toString . runGet g . LBSUTF8.fromString

runGetStringShowable :: Show a => Get a -> String -> String
runGetStringShowable g = show . runGet g . LBSUTF8.fromString

newtype POperator schema
  = POperator { unPOperator :: forall a. Parser schema a -> Parser schema a }

oConcat :: POperator schema -> POperator schema -> POperator schema
oConcat op2 op1 = POperator (unPOperator op2 . unPOperator op1)

applyMany :: [Parser s a -> Parser s a -> Parser s a] -> Parser s a -> Parser s a
applyMany mds' orig = finalParser
  where
    finalParser = go orig mds'
    go p [] = p
    go p (md:mds) = go (md finalParser p) mds


-- sRecord :: Parser schema (Substrate schema (Substrate schema m -> m a))

-- data Cont s = Cont (forall r. (s -> r) -> r)
{-
sRecorder :: Parser schema (POperator schema)
sRecorder = go (POperator id)
  where
    go :: POperator schema -> Parser schema (POperator schema)
    go acc = `oConcat` acc
-}
