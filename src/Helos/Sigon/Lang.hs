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

data LrType = LrtPrefix | LrtPrefixSkip | LrtDelim
  deriving Show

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


data LangRule pa = LangRule LBS.ByteString LrType pa

instance Show pa => Show (LangRule pa) where
  show (LangRule x y z) = "\"Langrule " ++ show x ++ show y ++ show z ++ "\""

filterTaggedDyns :: TestEquality typeW => (tag -> Bool) -> typeW a -> [(tag, Dyn typeW)] -> [a]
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

{--
type LState tag typeW = [(tag, Dyn typeW)]

c :: LState tag typeW -> [LapPs (StringS Word8) (Either String b)] -- n
cm :: LState tag typeW -> LapPs (StringS Word8) (Either String b) -- + n
a :: LState tag typeW -> [LapPs (StringS Word8) (Either String (LState tag typeW -> Ps (ParExS Word8) (Either String a)))]
am :: LState tag typeW -> LapPs (StringS Word8) (Either String (LState tag typeW -> Ps (ParExS Word8) (Either String a)))

amoppos :: LState tag typeW -> LState tag typeW -> Ps (ParExS Word8) (Either String a) -- n

-- ?:
b :: LState tag typeW -> [LapPs (StringS Word8) b]
bm :: LState tag typeW -> LapPs (StringS Word8) b

x :: LState tag typeW -> [(LState tag typeW -> Ps (ParExS Word8) (Either String a))]
xp :: LState tag typeW -> (LState tag typeW -> Ps (ParExS Word8) (Either String a)) -- +

--
c :: typeW b -> LState tag typeW -> [LapPs (StringS Word8) (Either String b)] -- n
mergeLapps :: [LapPs (StringS Word8) (Either String b)] -> LapPs (StringS Word8) (Either String b)
LapPs (StringS Word8) (Either String (LState tag typeW -> Ps (ParExS Word8) (Either String a))) -> LState tag typeW -> Ps (ParExS Word8) (Either String a)
--}

getTokenParsers
  :: TestEquality typeW
  => typeW (LapPs (StringS Word8) (Either String b))
  -> (tag -> Bool)
  -> [(tag, Dyn typeW)]
  -> [LapPs (StringS Word8) (Either String b)]
getTokenParsers = flip filterTaggedDyns

{-
mergeTokenParsers
  :: [LapPs (StringS Word8) (Either String b)]
  -> LapPs (StringS Word8) (Either String b)
mergeTokenParsers = foldr
  (\tokenPs acc -> LapPs $ LapTry
    (either (const $ Left ()) (const $ Righ()) <$> tokenPs)
    (const acc)
  )
  (LapPs $ LapOut $
    Left "empty merge of partial look-ahead parsers for schema StringS")
-}

data LangEvaluator st resType
 = LangEvaluator
 { unLangEvaluator :: st -> Ps (ParExS Word8) resType
 }

data Poly k = Poly (forall a. k a)

type SomeLangEvaluator typeW st = Dyn' typeW (LangEvaluator st)

{-
matchLangRules
  :: forall typeW st a.
     TestEquality typeW
  => typeW (Either String a)
  -> [LangRule (SomeLangEvaluator typeW st)]
  -> [LangRule (LangEvaluator st (Either String a))]
matchLangRules = filterRules . matchEvaluator
  where
    matchEvaluator :: forall a'. typeW a' -> SomeLangEvaluator typeW st -> Maybe (LangEvaluator st a')
    matchEvaluator typeRA (Dyn' typeRB ev) =
      case testEquality typeRA typeRB of
        Just Refl -> Just ev
        _ -> Nothing
-}

data RuleSet typeW st = RuleSet [LangRule (SomeLangEvaluator typeW st)]

mkRule
  :: String
  -> LrType
  -> typeW a
  -> (st -> Ps (ParExS Word8) a)
  -> LangRule (SomeLangEvaluator typeW st)
mkRule str lrt stype ev =
  LangRule
  (LBSUTF8.fromString str)
  lrt
  (Dyn' stype (LangEvaluator ev))

data Eitherificator typeW
  = Eitherificator
  { unEitherificator :: forall x. typeW x -> typeW (Either String x)
  }
