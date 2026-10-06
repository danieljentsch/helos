{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang where

import Data.Bool (bool)
import Data.ByteString.Internal (c2w)
import Data.Maybe (mapMaybe)
import Data.Type.Equality (TestEquality(..))
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.ParEx
import Helos.Sigon.Schema.String


----------------
-- lambdalang --
----------------

lambdalang :: Ps (ParExS Word8) LBS.ByteString
lambdalang = unPOperator (recursiveApply $ POperator $ applyMany mods) orig
  where
    orig = (canonicalParExBSPs $ enParen' "<" ">")
    mods = [lambdaTest (c2w '\\'), lambdaTest (c2w '$')]

----------------
-- LangRule ----
----------------

data DelimType = DtPrefix | DtPrefixSkip | DtDelim
  deriving Show

mkTokenLapPs
  :: DelimType
  -> LBS.ByteString
  -> a
  -> LapPs (StringS Word8) (Either String a)
mkTokenLapPs delimType str val = fmap
  (bool (Left "token not matched") (Right val))
  (case delimType of
      DtPrefix ->  slappMatchString str
      DtPrefixSkip -> slappMatchString str
        >>= (bool (pure False) (sSkipSyms isWS True))
      DtDelim -> slappMatchStringDelim isWS str
        >>= (bool (pure False) (sSkipSyms isWS True))
  )

filterTaggedDyns
  :: TestEquality typeW
  => (tag -> Bool)
  -> typeW a
  -> [(tag, Dyn typeW)]
  -> [a]
filterTaggedDyns selector typeRA = mapMaybe proce
  where
    proce (tag, dyn) =
      if selector tag
      then matchDyn typeRA dyn
      else Nothing

delimConcat :: [LBS.ByteString] -> LBS.ByteString
delimConcat [] = LBS.empty
delimConcat (a:[]) = a
delimConcat (a:as) = a <> LBS.cons (c2w ' ') (delimConcat as)

----------
-- Lang --
----------

getTokenParsers
  :: TestEquality typeW
  => typeW (LapPs (StringS Word8) (Either String b))
  -> (tag -> Bool)
  -> [(tag, Dyn typeW)]
  -> [LapPs (StringS Word8) (Either String b)]
getTokenParsers = flip filterTaggedDyns

getRawParsers
  :: TestEquality typeW
  => typeW (Ps (StringS Word8) b)
  -> (tag -> Bool)
  -> [(tag, Dyn typeW)]
  -> [Ps (StringS Word8) b]
getRawParsers = flip filterTaggedDyns

getRawParsersFromState
  :: TestEquality typeW
  => typeW (st -> Ps (ParExS Word8) b)
  -> (tag -> Bool)
  -> [(tag, Dyn typeW)]
  -> [st -> Ps (ParExS Word8) b]
getRawParsersFromState = flip filterTaggedDyns

mergeTokenParsers
  :: [LapPs (StringS Word8) (Either String b)]
  -> LapPs (StringS Word8) (Either String b)
mergeTokenParsers = foldr
  (\tokenPs acc -> LapPs $ \trycnt ->
      unLapPs
        (sTry tokenPs)
        (either (const (unLapPs acc trycnt)) (trycnt . Right))
  )
  (pure
     (Left "empty merge of partial look-ahead parsers for schema StringS (mtp)"))

data Eitherificator typeW
  = Eitherificator
  { unEitherificator :: forall x. typeW x -> typeW (Either String x)
  }

run
  :: TestEquality typeW
  => typeW (st -> Ps (ParExS Word8) (Either String a))
  -> [(tag, Dyn typeW)]
  -> st
  -> (tag -> Bool)
  -> Ps (ParExS Word8) (Either String a)
run typeR rls st selector =
  case filterTaggedDyns selector typeR rls of
    [] -> peConst (Left "no applicable rule found")
    x:_ -> x st

data Chain typeW r where
  ChainCL :: forall typeW a r. (TestEquality typeW) => typeW a -> r -> (a -> Chain typeW r) -> Chain typeW r
  ChainOL :: forall typeW a r. (TestEquality typeW) => typeW a -> (a -> r) -> Chain typeW r
  ChainEnd :: r -> Chain typeW r
  {-
  Chain
    :: forall typeW a r.
       (TestEquality typeW)
    => r
    -> Maybe (typeW a, Either (a -> r) (a -> Chain typeW r))
    -> Chain typeW r
  -}
instance Functor (Chain typeW) where
  fmap f (ChainCL tR' f' n') = ChainCL tR' (f f') (fmap f . n')
  fmap f (ChainOL tR' n') = ChainOL tR' (f . n')
  fmap f (ChainEnd r) = ChainEnd (f r)


--constChain :: TestEquality typeW => a -> typeW b -> Chain typeW a
--constChain a btR = Chain btR (const $ constChain a btR) a
