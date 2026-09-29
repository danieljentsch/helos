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

import Data.Maybe (mapMaybe)
import Data.Binary.Get (Get, runGet)
import Data.Functor.Identity (Identity(..))
import Data.Kind (Type)
import Data.Type.Equality (TestEquality(..), (:~:)(..))

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8


newtype Substrate s m = Substrate { unSubstrate :: forall a. Ps s a -> m a }

type Bare s r = s (Ps s) (Ps s) r

newtype Ps s r = Ps { unPs :: Bare s r }

instance Functor (s (Ps s) (Ps s)) => Functor (Ps s) where
  fmap f (Ps coll) = Ps $ fmap f coll

class Schema (s :: (Type -> Type) -> (Type -> Type) -> Type -> Type) where
  schemaRecMap
    :: Functor pc
    => (a -> b)
    -> (p a -> q b)
    -> s pc p a
    -> s pc q b
  schemaFin :: s pc p a -> a
  schemaX
    :: (a -> b)
    -> (p a -> (Identity (forall r. s (Ps s) (Ps s) r -> (Ps s) r)) -> q b)
    -> s (Ps s) p a
    -> s (Ps s) q b

data Dyn' typeW k = forall a. Dyn' (typeW a) (k a)

matchDyn' :: TestEquality typeW => typeW a -> Dyn' typeW k -> Maybe (k a)
matchDyn' typeRA (Dyn' typeRB substance) =
  case testEquality typeRA typeRB of
    Just Refl -> Just substance
    _         -> Nothing

data Dyn typeW = forall a. Dyn (typeW a) a

matchDyn :: TestEquality typeW => typeW a -> Dyn typeW -> Maybe a
matchDyn typeRA (Dyn typeRB substance) =
  case testEquality typeRA typeRB of
    Just Refl -> Just substance
    _         -> Nothing

filterDyn :: TestEquality typeW => typeW a -> [Dyn typeW] -> [a]
filterDyn = mapMaybe . matchDyn

----

data TypedPs typeW s
  = TypedPs
  { unTypedPs :: forall a. typeW a -> Ps s (Either String a)
  }

data Const a b = Const a

newtype STrafo sA sB =
  STrafo { unSTrafo :: forall m. Substrate sA m -> Substrate sB m }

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
