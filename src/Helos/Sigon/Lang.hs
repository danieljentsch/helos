{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang where

import Data.Bool (bool)
import Data.ByteString.Internal (c2w)
import Data.Either.Combinators (mapLeft)
import Data.Maybe (mapMaybe)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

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

filterTaggedDyns'
  :: TestEquality typeW
  => (tag -> Maybe b)
  -> typeW a
  -> [(tag, Dyn typeW)]
  -> [(b, a)]
filterTaggedDyns' trafoSelector typeRA = mapMaybe proce
  where
    proce (tag, dyn) =
      case trafoSelector tag of
        Just b -> matchDyn typeRA dyn >>= \a -> Just (b, a)
        Nothing -> Nothing

delimConcat :: [LBS.ByteString] -> LBS.ByteString
delimConcat [] = LBS.empty
delimConcat (a:[]) = a
delimConcat (a:as) = a <> LBS.cons (c2w ' ') (delimConcat as)

----------
-- Lang --
----------

mergeTokenParsers'
  :: Show b
  => [(b, LapPs (StringS Word8) (Either String a))]
  -> LapPs (StringS Word8) (Either String (b, a))
mergeTokenParsers' = foldr
  (\(b, tokenPs) acc -> LapPs $ \trycnt ->
      unLapPs
        (sTry tokenPs)
        (either
         (\failmsg ->
            (unLapPs
              (fmap
                (mapLeft
                  (\accfailmsg ->
                     "Parser (" ++ show b ++ ") failed with "
                     ++ failmsg ++ "\n" ++ accfailmsg
                  )
                )
                acc
              )
              trycnt
            )
         )
         (trycnt . Right . (b,))
        )
  )
  (Left . (\x -> "empty merge at: [" ++ x ++ "]") . LBSUTF8.toString
   <$> sReadStringLapPs
  )

mergeTokenParsers
  :: [LapPs (StringS Word8) (Either String b)]
  -> LapPs (StringS Word8) (Either String b)
mergeTokenParsers = foldr
  (\tokenPs acc -> LapPs $ \trycnt ->
      unLapPs
        (sTry tokenPs)
        (either (const (unLapPs acc trycnt)) (trycnt . Right))
  )
  (pure $ Left $
   "empty merge of partial look-ahead parsers for schema StringS (mtp)")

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
  ChainCL
    :: forall typeW a r.
       (TestEquality typeW)
    => typeW a
    -> r
    -> (a -> Chain typeW r)
    -> Chain typeW r
  ChainOL
    :: forall typeW a r.
       (TestEquality typeW)
    => typeW a
    -> (a -> r)
    -> Chain typeW r
  ChainEnd :: r -> Chain typeW r

instance Functor (Chain typeW) where
  fmap f (ChainCL tR' f' n') = ChainCL tR' (f f') (fmap f . n')
  fmap f (ChainOL tR' n') = ChainOL tR' (f . n')
  fmap f (ChainEnd r) = ChainEnd (f r)

listProcessor
  :: (Word8 -> Bool)
  -> (LBS.ByteString -> a)
  -> Ps (ParExS Word8) a
  -> ([a] -> b)
  -> Ps (ParExS Word8) b
listProcessor isDelim tkR subP cll = go []
  where
    go revAcc = peTokenOrSubOrFinDelimPs
      isDelim
      (go . (:revAcc) . tkR <$> sReadString)
      (go . (:revAcc) <$> subP)
      (cll (reverse revAcc))
