{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

{-| ATTENTION!

  This module is volatile, not well documented and contains code co-evolving
  with applications of it, the latter necessitating quick and easy
  availability of it which is solved by publishing it in the helos
  repository.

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


newtype Substrate s m = Substrate { unSubstrate :: forall a. Ps s a -> m a }

type Bare s r = s (Ps s) (Ps s) r

newtype Ps s r = Ps { unPs :: Bare s r }

data TypedPs typeW s
  = TypedPs
  { unTypedPs :: forall a. typeW a -> Ps s (Either String a)
  }

data Const a b = Const a

newtype STrafo sA sB =
  STrafo { unSTrafo :: forall m. Substrate sA m -> Substrate sB m }

instance Functor (s (Ps s) (Ps s)) => Functor (Ps s) where
  fmap f (Ps coll) = Ps $ fmap f coll

newtype PsTrafo sA sB =
  PsTrafo
  { unPsTrafo :: forall r. Ps sA r -> Ps sB r }

runGetString :: Get LBS.ByteString -> String -> String
runGetString g = LBSUTF8.toString . runGet g . LBSUTF8.fromString

runGetStringShowable :: Show a => Get a -> String -> String
runGetStringShowable g = show . runGet g . LBSUTF8.fromString

newtype POperator s
  = POperator { unPOperator :: forall a. Ps s a -> Ps s a }

oConcat :: POperator s -> POperator s -> POperator s
oConcat op2 op1 = POperator (unPOperator op2 . unPOperator op1)

applyMany
  :: [Ps s a -> Ps s a -> Ps s a] -> Ps s a -> Ps s a
applyMany mds' orig = finalPs
  where
    finalPs = go orig mds'
    go p [] = p
    go p (md:mds) = go (md finalPs p) mds
