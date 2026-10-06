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

import Control.Monad (join)
import Data.Either.Combinators (mapRight)
import Data.Int (Int64)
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
  = RtRawP
  | RtOpP
  | RtTkP
  | RtCP
  deriving (Eq, Show)

newtype SlState = SlState { unSlState :: [(RecSort, Dyn (SlType SlState))] }

-- parse to a ByteString, given a list of rules (used for subexpressions)
stdBsPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> Ps (ParExS Word8) (Either String LBS.ByteString)
stdBsPa rls = go LBS.empty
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
        (unTypedPs (stOp rls) SlByteString)
        (Right LBS.empty)
      )
      (either (peConst . Left) (thecnt acc))

stdRawPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> SlState
  -> TypedPs (SlType SlState) (ParExS Word8)
stdRawPa rls stt = TypedPs g
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR =
      case
        getRawParsersFromState
        (SlFromState $ SlParExP $ SlEither typeR)
        (== RtRawP)
        rls
      of
        [] -> peConst $ Left $ "found no raw parser for type " ++ show typeR
        (x:_) -> x stt

stdChainPa
  :: forall r.
     [(RecSort, Dyn (SlType SlState))]
  -> SlState
  -> Chain (SlType SlState) (Either String r)
  -> Ps (ParExS Word8) (Either String r)
stdChainPa rls stt = go
  where
    go
      :: Chain (SlType SlState) (Either String r)
      -> Ps (ParExS Word8) (Either String r)
    go (Chain f' n') =
      case n' of
        Just (tR', cn) ->
          case cn of
            Left fi' ->
              fmap
              (join . mapRight fi')
              (unTypedPs (stdRawPa rls stt) tR')
            Right cn' -> 
              peTokenOrSubOrFinDelimPs
              isWS
              (either (fmap Left . peConst) (go . cn') <$>
                sLapPs2Ps
                (Left ("error parsing token of type " ++ show tR'))
                (unTypedLapPs (stdToken rls) tR')
              )
              (either (fmap Left . peConst) (go . cn') <$> unTypedPs (stOp rls) tR')
              f'
        Nothing -> peFin (Left "expected end of subexpression") f'

-- parse to a ByteString,
-- literally (subexpressions are parsed literally, enclosed in parens)
literalPa :: Ps (ParExS Word8) LBS.ByteString
literalPa = go LBS.empty
  where
    go acc = s2peEmbed $
      (\str -> ParExSwitch
        ((\substr -> go (acc <> str <> enParen substr)) <$> go LBS.empty)
        (acc <> str)
      )
      <$> sReadString

stdToken
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedLapPs (SlType SlState) (StringS Word8)
stdToken rls = TypedLapPs g
  where
    g :: forall a. SlType SlState a -> LapPs (StringS Word8) (Either String a)
    g typeR = mergeTokenParsers $
      (getTokenParsers
        (SlStringLapPs $ SlEither typeR)
        (\a -> a == RtOpP || a == RtTkP)
      )
      rls

-- parse expression as starting with an operator (polymorphic)
stOp
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedPs (SlType SlState) (ParExS Word8)
stOp rls = TypedPs g
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR = compEitherJoin peConst $
      peEmbedStringLapPs $
      (fmap $ mapRight ($ SlState rls)) $
      mergeTokenParsers $
      (getTokenParsers
        (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
        (== RtOpP)
      )
      rls

s2bs :: String -> LBS.ByteString
s2bs = LBSUTF8.fromString

-- make token operator rule
mkTokenOperator
  :: sortT
  -> SlType SlState a
  -> LapPs
     (StringS Word8)
     (Either String (SlState -> Ps (ParExS Word8) (Either String a)))
  -> (sortT, Dyn (SlType SlState))
mkTokenOperator recsort typeR ps =
  ( recsort
  , Dyn
    (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
    ps
  )

langExampleRules :: [(RecSort, Dyn (SlType SlState))]
langExampleRules =
  [ (RtCP
    , Dyn
      (SlFromState $ SlParExP $ SlEither $ SlByteString)
      (\(SlState rls) -> stdBsPa rls))
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtPrefix (s2bs "~") (\(SlState rls) -> stdBsPa rls)
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtPrefix (s2bs ":") $
        (\(SlState rls) -> mapRight enParen <$> stdBsPa rls)
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtPrefix (s2bs "'") $
        (\(SlState _) -> Right <$> literalPa)
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "rev") $
        (\(SlState rls) -> mapRight LBS.reverse <$> stdBsPa rls)
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "take") $
        (\(SlState rls) -> ($ peConst) $
          readIntToken
          >~. \n -> (mapRight $ LBS.take $ fromIntegral n) <$> stdBsPa rls
        )
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "drop") $
        (\(SlState rls) -> ($ peConst) $
          readIntToken
          >~. \n -> (mapRight $ LBS.drop $ fromIntegral n) <$> stdBsPa rls
        )
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "range") $
        (\(SlState rls) -> ($ peConst) $
          readIntToken
          >~: \n -> readIntToken
          >~. \m -> (mapRight $ range (fromIntegral n) (fromIntegral m))
                    <$> unTypedPs (stdRawPa rls (SlState rls)) SlByteString
        )
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "range2") $
        (\(SlState rls) -> stdChainPa rls (SlState rls) $
          (Chain (Left "expected starting index of range (int)") $
            Just
              ( SlInt
              , Right $
                 \ixa ->
                    Chain (Left "expected cutoff index of range (int)") $
                    Just
                      ( SlInt
                      , Right $
                         \ixe ->
                            Chain (Left "expected source bytestring (ByteString)") $
                            Just
                              ( SlByteString
                              , Left $
                                \bs ->
                                   Right
                                     (range
                                       (fromIntegral ixa)
                                       (fromIntegral ixe)
                                       bs
                                     )
                              )
                      )
              )
          )
        )
  , ( RtTkP
    , Dyn
      (SlStringLapPs $ SlEither SlInt)
      (sReadDelimSkipTrailing isWS sReadInt)
    )
  , ( RtRawP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlByteString)
      (\(SlState rls) -> stdBsPa rls)
    )
  ]

range :: Int64 -> Int64 -> LBS.ByteString -> LBS.ByteString
range a b str = LBS.take ((max 0 b) - (max 0 a)) $ LBS.drop a str

readIntToken :: LapPs (ParExS Word8) (Either String Int)
readIntToken = peReadDelimToken isWS sReadInt
--peEmbedStringLapPs (sReadDelimSkipTrailing isWs sReadInt)

langExample :: Ps (ParExS Word8) (Either String LBS.ByteString)
langExample = run
  (SlFromState $ SlParExP $ SlEither $ SlByteString)
  langExampleRules
  (SlState langExampleRules)
  (== RtCP)
