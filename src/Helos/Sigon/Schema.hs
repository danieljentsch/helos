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
import Data.Kind (Type)
import Data.Type.Equality (TestEquality(..), (:~:)(..))

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

data Poly k = Poly { unPoly :: forall a. k a }

data TgPoly typeW k = TgPoly { unTgPoly :: forall a. typeW a -> k a }

newtype Substrate s m = Substrate { unSubstrate :: forall a. Ps s a -> m a }

newtype Ps s r = Ps { unPs :: s (Ps s) (Ps s) r }

instance Functor (s (Ps s) (Ps s)) => Functor (Ps s) where
  fmap f (Ps coll) = Ps $ fmap f coll

data LapPs s r = LapPs { unLapPs :: forall e. (r -> Ps s e) -> Ps s e }

-- data LapPs' s f r =
--   LapPs' { unLapPs' :: forall e. (f -> P s e) -> (r -> Ps s e) -> Ps s e }

instance Functor (LapPs s) where
  fmap f (LapPs pa) = LapPs $ \cnt -> pa (cnt . f)

-- ??
class Schema (s :: (Type -> Type) -> (Type -> Type) -> Type -> Type) where
{-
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
-}
  schemaRefl :: Ps s (POperator s)

instance Applicative (LapPs s)
  where
    pure a = LapPs ($ a)
    (<*>) (LapPs fp) (LapPs ap) =
      LapPs $ \rescnt -> fp (\f -> ap (rescnt . f))

instance Monad (LapPs s)
  where
    return = pure
    (>>=) (LapPs p) c =
      LapPs $ \rescnt -> p (\pres -> unLapPs (c pres) rescnt)

compJoin
  :: forall s r.
     LapPs s (Ps s r)
  -> Ps s r
compJoin (LapPs pa) = pa id

infixr 1 >-.
(>-.) :: LapPs s a -> (a -> Ps s r) -> Ps s r
(>-.) a f = compJoin (f <$> a)

compEitherJoin
  :: forall s e r.
     (Either e r -> Ps s (Either e r))
  -> LapPs s (Either e (Ps s (Either e r)))
  -> Ps s (Either e r)
compEitherJoin constP (LapPs pa) = pa (either (constP . Left) id)


compEitherBind
  :: (Either e r -> Ps s (Either e r))
  -> LapPs s (Either e a)
  -> (a -> Ps s (Either e r))
  -> Ps s (Either e r)
compEitherBind c a f = compEitherJoin c (fmap f <$> a)

infixr 1 >~:
(>~:)
  :: LapPs s (Either e a)
  -> (a -> (Either e r -> Ps s (Either e r)) -> Ps s (Either e r))
  -> (Either e r -> Ps s (Either e r)) -> Ps s (Either e r)
(>~:) a f = \cP -> compEitherBind cP a (flip f cP) --(flip f cP <$> a)

infixr 1 >~.
(>~.)
  :: LapPs s (Either e a)
  -> (a -> Ps s (Either e r))
  -> (Either e r -> Ps s (Either e r)) -> Ps s (Either e r)
(>~.) a f = \cP -> compEitherBind cP a f --(flip f cP <$> a)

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

data TypedLapPs typeW s
  = TypedLapPs
  { unTypedLapPs :: forall a. typeW a -> LapPs s (Either String a)
  }

newtype POperator s
  = POperator { unPOperator :: forall a. Ps s a -> Ps s a }

lapOperate :: POperator s -> LapPs s a -> LapPs s a
lapOperate (POperator op) (LapPs pa) = LapPs $ op . pa

oConcat :: POperator s -> POperator s -> POperator s
oConcat op2 op1 = POperator (unPOperator op2 . unPOperator op1)

---- ??

data Const a b = Const a

newtype STrafo sA sB =
  STrafo { unSTrafo :: forall m. Substrate sA m -> Substrate sB m }

newtype PsTrafo sA sB =
  PsTrafo { unPsTrafo :: forall r. Ps sA r -> Ps sB r }

runGetString' :: Get String -> String -> String
runGetString' g = runGet g . LBSUTF8.fromString

runGetString :: Get LBS.ByteString -> String -> String
runGetString g = LBSUTF8.toString . runGet g . LBSUTF8.fromString

runGetStringShowable :: Show a => Get a -> String -> String
runGetStringShowable g = show . runGet g . LBSUTF8.fromString

applyMany
  :: [Ps s a -> Ps s a -> Ps s a] -> Ps s a -> Ps s a
applyMany mds' orig = finalPs
  where
    finalPs = go orig mds'
    go p [] = p
    go p (md:mds) = go (md finalPs p) mds
