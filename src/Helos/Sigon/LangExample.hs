{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeOperators #-}

module Helos.Sigon.LangExample where

import Data.Either.Combinators (mapRight)
import Data.Kind (Type)
import Data.Text (Text)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.ParEx


--------------------------
--  types & boilerplate --
--------------------------

data TaggedParExPFromState st f a
  = TaggedParExPFromState
    (SlType st a -> st -> Ps (ParExS Word8) (Either String (f a)))

data SlType (st :: Type) (a :: k) where
  SlByteString :: SlType st LBS.ByteString
  SlText :: SlType st Text
  SlInt :: SlType st Int
  SlPosInt :: SlType st PosInt
  SlParExPOperator :: SlType st (POperator (ParExS Word8))
  SlEither :: forall st a. SlType st a -> SlType st (Either String a)
  SlMaybe :: forall st a. SlType st a -> SlType st (Maybe a)
  SlList :: forall st a. SlType st a -> SlType st [a]
  SlParExP :: forall st a. SlType st a -> SlType st (Ps (ParExS Word8) a)
  SlStringLapPs
    :: forall st a. SlType st a -> SlType st (LapPs (StringS Word8) a)
  SlPolyListParExPFromState
    :: forall st. SlType st (TaggedParExPFromState st [])
  SlStringP :: forall st a. SlType st a -> SlType st (Ps (StringS Word8) a)
  SlFromState :: forall st a. SlType st a -> SlType st (st -> a)
  SlPolyMorph :: forall st f. SlType st f -> SlType st (Poly f)

instance Show (SlType st a) where
  show SlByteString = "'ByteString"
  show SlText = "'Text"
  show SlInt = "'Int"
  show SlPosInt = "'PosInt"
  show (SlList x) = "[" ++ show x ++ "]"
  show (SlPolyMorph x) = "(Poly " ++ show x ++ ")"
  show SlPolyListParExPFromState = "PolyListParExPFromState"
  show _ = "~noshow~"

instance Show (Dyn (SlType st)) where
  show (Dyn tr _) = "(Dyn ; " ++ show tr ++ ")"

instance TestEquality (SlType st) where
  testEquality SlByteString SlByteString = Just Refl
  testEquality SlText SlText = Just Refl
  testEquality SlInt SlInt = Just Refl
  testEquality SlPosInt SlPosInt = Just Refl
  testEquality SlParExPOperator SlParExPOperator = Just Refl
  testEquality (SlEither x) (SlEither y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlMaybe x) (SlMaybe y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlList x) (SlList y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlParExP x) (SlParExP y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlStringLapPs x) (SlStringLapPs y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality SlPolyListParExPFromState SlPolyListParExPFromState =
    Just Refl
  testEquality (SlStringP x) (SlStringP y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlFromState x) (SlFromState y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlPolyMorph x) (SlPolyMorph y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing

data RecSort
  = RtRestP
  | RtOpP
  | RtCP
  deriving (Eq, Show)

newtype SlState = SlState { unSlState :: [(RecSort, Dyn (SlType SlState))] }

peCompEitherJoin
  :: forall e r.
     LapPs (ParExS Word8) (Either e (Ps (ParExS Word8) (Either e r)))
  -> Ps (ParExS Word8) (Either e r)
peCompEitherJoin (LapPs pa) = pa (either (peConst . Left) id)

stdPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> Ps (ParExS Word8) (Either String LBS.ByteString)
stdPa rls = go LBS.empty
  where
    thecnt
      :: LBS.ByteString
      -> LBS.ByteString
      -> Ps (ParExS Word8) (Either String LBS.ByteString)
    thecnt acc bs = Ps $ ParExS
      (\w -> pepNext w (go (acc <> bs)))
      (pepSub $ go (acc <> bs))
      (Right $ acc <> bs)
    go :: LBS.ByteString -> Ps (ParExS Word8) (Either String LBS.ByteString)
    go acc = unLapPs
      (peTokenOrSubOrFin
        (Right <$> sReadStringLapPs)
        (stOp rls)
        (Right LBS.empty)
      )
      (either (peConst . Left) (thecnt acc))

literalPa :: Ps (ParExS Word8) LBS.ByteString
literalPa = go LBS.empty
  where
    go acc = s2peEmbed $
      (\str -> ParExSwitch
        ((\substr -> go (acc <> str <> enParen substr)) <$> go LBS.empty)
        (acc <> str)
      )
      <$> sReadString

stOp
  :: [(RecSort, Dyn (SlType SlState))]
  -> Ps (ParExS Word8) (Either String LBS.ByteString)
stOp rls = peCompEitherJoin
  $ peEmbedStringLapPs
  $ (fmap $ mapRight ($ SlState rls))
  $ mergeTokenParsers
  $ (getTokenParsers
      (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither $
        SlByteString)
      (== RtOpP))
  rls

s2bs :: String -> LBS.ByteString
s2bs = LBSUTF8.fromString

langExampleRules :: [(RecSort, Dyn (SlType SlState))]
langExampleRules =
  [ (RtCP
    , Dyn
      (SlFromState $ SlParExP $ SlEither $ SlByteString)
      (\(SlState rls) -> stdPa rls))
  , (RtOpP
    , Dyn
      (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither $
        SlByteString)
      (mkTokenLapPs DtPrefix (s2bs "~") (\(SlState rls) -> stdPa rls))
    )
  , (RtOpP
    , Dyn
      (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither $
        SlByteString)
      (mkTokenLapPs
        DtPrefix
        (s2bs ":")
        (\(SlState rls) -> mapRight enParen <$> stdPa rls)
      )
    )
  , (RtOpP
    , Dyn
      (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither $
        SlByteString)
      (mkTokenLapPs
        DtPrefix
        (s2bs "'")
        (\(SlState _) -> Right <$> literalPa)
      )
    )
  ]

langExample :: Ps (ParExS Word8) (Either String LBS.ByteString)
langExample = run
  (SlFromState $ SlParExP $ SlEither $ SlByteString)
  langExampleRules
  (SlState langExampleRules)
  (== RtCP)
