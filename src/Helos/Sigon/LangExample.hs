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
import Data.Functor.Identity (Identity(..))
import Data.Int (Int64)
import Data.Kind (Type)
import Data.Text (Text)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Word (Word8)
---- debugging -------
-- import Debug.Trace (trace)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.ParEx


---- no debugging ------
trace :: a -> b -> b
trace _ = id

--------------------------
--  types & boilerplate --
--------------------------

data TaggedParExPFromState st f a
  = TaggedParExPFromState
  { unTaggedParExPFromState
    :: SlType st a -> st -> Ps (ParExS Word8) (Either String (f a))
  }

data SlType (st :: Type) (a :: k) where
  SlByteString :: SlType st LBS.ByteString
  SlText :: SlType st Text
  SlInt :: SlType st Int
  SlPosInt :: SlType st PosInt
  SlIdentity :: SlType st Identity
  SlParExPOperator :: SlType st (POperator (ParExS Word8))
  SlEither :: forall st a. SlType st a -> SlType st (Either String a)
  SlMaybe :: forall st a. SlType st a -> SlType st (Maybe a)
  SlList :: forall st a. SlType st a -> SlType st [a]
  SlParExP :: forall st a. SlType st a -> SlType st (Ps (ParExS Word8) a)
  SlPolyParExP :: forall st. SlType st (Ps (ParExS Word8))  
  SlStringLapPs
    :: forall st a. SlType st a -> SlType st (LapPs (StringS Word8) a)
  SlPolyListParExPFromState
    :: forall st. SlType st (TaggedParExPFromState st [])
  SlTaggedParExPFromState
    :: forall st f. SlType st f -> SlType st (TaggedParExPFromState st f)
  SlStringP :: forall st a. SlType st a -> SlType st (Ps (StringS Word8) a)
  SlFromState :: forall st a. SlType st a -> SlType st (st -> a)
  SlPolyMorph :: forall st f. SlType st f -> SlType st (Poly f)

instance Show (SlType st a) where
  show SlByteString = "'ByteString"
  show SlText = "'Text"
  show SlInt = "'Int"
  show SlPosInt = "'PosInt"
  show SlIdentity = "'Identity"
  show SlParExPOperator = "'SlParExPOperator"
  show (SlEither x) = "(Either String " ++ show x ++ ")"
  show (SlMaybe x) = "(Maybe " ++ show x ++ ")"
  show (SlList x) = "[" ++ show x ++ "]"
  show (SlParExP x) = "(Ps (ParExP Word8) " ++ show x ++ ")"
  show SlPolyParExP = "(Ps (ParExS Word8))"
  show (SlStringLapPs x) = "(LapPs (StringS Word8) " ++ show x ++ ")"
  show SlPolyListParExPFromState = "(TaggedParExPFromState st [])"
  show (SlTaggedParExPFromState x) = "(TaggedParExPFromState st " ++ show x ++ ")"
  show (SlStringP x) = "(Ps (StringS Word8) " ++ show x ++ ")"
  show (SlFromState x) = "(st -> " ++ show x ++ ")"
  show (SlPolyMorph x) = "(Poly " ++ show x ++ ")"

instance Show (Dyn (SlType st)) where
  show (Dyn tr _) = "(Dyn ; " ++ show tr ++ ")"

instance TestEquality (SlType st) where
  testEquality SlByteString SlByteString = Just Refl
  testEquality SlText SlText = Just Refl
  testEquality SlInt SlInt = Just Refl
  testEquality SlPosInt SlPosInt = Just Refl
  testEquality SlIdentity SlIdentity = Just Refl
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
  testEquality SlPolyParExP SlPolyParExP = Just Refl
  testEquality (SlStringLapPs x) (SlStringLapPs y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality SlPolyListParExPFromState SlPolyListParExPFromState =
    Just Refl
  testEquality (SlTaggedParExPFromState f) (SlTaggedParExPFromState g) =
    case testEquality f g of
      Just Refl -> Just Refl
      Nothing -> Nothing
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
        (trace ("From stdBsPa: Call stOp with type " ++ show SlByteString) (unTypedPs (stOp rls) SlByteString))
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
    go (ChainCL tR' f' n') =
      peTokenOrSubOrFinDelimPs
      isWS
      (either (fmap Left . peConst) (go . n') <$>
        sLapPs2Ps
        (Left ("error parsing token of type " ++ show tR'))
        (unTypedLapPs (stdToken rls) tR')
      )
      (either (fmap Left . peConst) (go . n')
        <$>
        trace
        ("From stdChainPa: Call stOp with type " ++ show tR')
        (unTypedPs (stOp rls) tR')
      )
      f'
    go (ChainOL tR' n') =
      join . mapRight n' <$> unTypedPs (stdRawPa rls stt) tR'
    go (ChainEnd f') = peFin (Left "expected end of subexpression") f'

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
    g typeR = trace ("stdToken: " :: String) $ mergeTokenParsers $
      (getTokenParsers
        (SlStringLapPs $ SlEither typeR)
        (\a -> a == RtOpP || a == RtTkP)
      )
      rls

-- parse expression as starting with an operator (polymorphic)
stOp
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedPs (SlType SlState) (ParExS Word8)
stOp rls = TypedPs (trace (">>stOp:\n" ++ foldr (\ne ac -> show ne ++ ('\n':ac)) "" rls) g)
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR = compEitherJoin peConst $
      peEmbedStringLapPs $
      (fmap $ mapRight ($ SlState rls)) $
      mergeTokenParsers $
      (getTokenParsers
        (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
        (== RtOpP)
        rls
       ++
        case typeR of
          SlParExP typeRInner ->
            trace ("miip " ++ show typeR ++ ", " ++ show typeRInner)
            (map
             (fmap $ mapRight $ gg typeRInner)
             (getTokenParsers
              (SlStringLapPs $ SlEither $ SlPolyMorph $ SlTaggedParExPFromState SlPolyParExP)
              (== RtOpP)
              rls
             )
            )
          typeR' ->
            trace ("moop " ++ show typeR')
            (map
             (fmap $ mapRight $ gs typeR')
             (getTokenParsers
              (SlStringLapPs $ SlEither $ SlPolyMorph $ SlTaggedParExPFromState SlIdentity)
              (== RtOpP)
              rls
             )
            )
      )

gg
  :: SlType SlState a
  -> Poly (TaggedParExPFromState SlState (Ps (ParExS Word8)))
  -> SlState
  -> Ps (ParExS Word8) (Either String (Ps (ParExS Word8) a))
gg typeR (Poly (TaggedParExPFromState tfspa)) st =
  tfspa typeR st

gs
  :: SlType SlState a
  -> Poly (TaggedParExPFromState SlState Identity)
  -> SlState
  -> Ps (ParExS Word8) (Either String a)
gs typeR (Poly (TaggedParExPFromState tfspa)) st =
  mapRight runIdentity <$> tfspa typeR st

s2bs :: String -> LBS.ByteString
s2bs = LBSUTF8.fromString

bs2s :: LBS.ByteString -> String
bs2s = LBSUTF8.toString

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

mkTokenOperatorPoly
  :: sortT
  -> LapPs
     (StringS Word8)
     (Either String (Poly (TaggedParExPFromState SlState Identity)))
  -> (sortT, Dyn (SlType SlState))
mkTokenOperatorPoly recsort ps =
  ( recsort
  , Dyn
    (SlStringLapPs $ SlEither $ SlPolyMorph $ SlTaggedParExPFromState SlIdentity)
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
  , mkTokenOperator RtOpP SlParExPOperator $
      mkTokenLapPs DtPrefix (s2bs "'") $
        (\(SlState _) -> Right <$> peRefl)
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
      \(SlState rls) ->
        stdChainPa rls (SlState rls) $
        ChainCL SlInt (Left "expected starting index of range (int)") $
        \ixa ->
          ChainCL SlInt (Left "expected cutoff index of range (int)")$
          \ixe ->
            ChainOL SlByteString $
            \bs -> Right (range (fromIntegral ixa) (fromIntegral ixe) bs)
  , mkTokenOperator RtOpP SlInt $
      mkTokenLapPs DtDelim (s2bs "sum") $
    \(SlState rls) -> mapRight sum <$> stdChainPa rls (SlState rls) (listChain SlInt)
  , mkTokenOperator RtOpP SlInt $
      mkTokenLapPs DtDelim (s2bs "prod") $
    \(SlState rls) -> mapRight product <$> stdChainPa rls (SlState rls) (listChain SlInt)
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "si") $
    \(SlState rls) ->
      mapRight (s2bs . show) <$>
      stdChainPa
      rls
      (SlState rls)
      (ChainCL SlInt (Left "Expected Integer argument (int)") (ChainEnd . Right))
  , mkTokenOperator RtOpP SlByteString $
      mkTokenLapPs DtDelim (s2bs "applBsPs") $
      \(SlState rls) ->
        stdChainPa
        rls
        (SlState rls)
        (ChainCL
         (SlParExP $ SlEither SlByteString)
         (Left "Expected ParEx Parser argument") $
         \pa ->
           ChainOL
           SlParExPOperator $
           \pOp -> pepFin (unPOperator pOp pa)
        )
  , mkTokenOperatorPoly RtOpP $
      mkTokenLapPs DtDelim (s2bs "applPs") $
      Poly $ TaggedParExPFromState $
      \typeR (SlState rls) ->
        (mapRight Identity)
        <$>
        stdChainPa
        rls
        (SlState rls)
        (ChainCL
         (SlParExP $ SlEither typeR)
         (Left "Expected ParEx Parser argument") $
         \pa ->
           ChainOL
           SlParExPOperator $
           \pOp -> pepFin (unPOperator pOp pa)
        )
  , ( RtOpP
    , Dyn
      (SlStringLapPs $ SlEither $ SlPolyMorph $ SlTaggedParExPFromState
        SlPolyParExP)
      (
        mkTokenLapPs DtDelim (s2bs "wcs") $
        Poly $ TaggedParExPFromState $
        \typeR (SlState rls) ->
          stdChainPa
          rls
          (SlState rls)
          (ChainCL
           (SlFromState $ SlParExP typeR)
           (Left "Expected function taking a state producing a ParEx Parser")
           (\pfs -> ChainEnd $ Right $ pfs (SlState rls))
          )
      )
    )
  {-
  , mkTokenOperator RtOpP (SlParExP $ SlEither SlByteString) $
      mkTokenLapPs DtDelim (s2bs "wcs") $
      \(SlState rls) ->
        stdChainPa
        rls
        (SlState rls)
        (ChainCL
          (SlFromState $ SlParExP $ SlEither SlByteString)
          (Left "Expected function taking a state producing a ParEx Parser")
          (\pfs -> ChainEnd $ Right $ pfs (SlState rls))
        )
  -}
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
  , ( RtRawP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlParExPOperator)
      (\(SlState _) -> Right <$> peRefl)
    )
  ]

listChain
  :: (TestEquality typeW)
  => typeW a
  -> Chain typeW (Either String [a])
listChain typeR = go []
  where
    go acc = ChainCL typeR (Right $ reverse acc) (\l -> go (l:acc))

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

{-
applOpP :: TaggedParExPFromState SlState Identity a
applOpP typeR = 


applOpP :: typeW a -> Ps (ParExS w) (Either String a)
applOpP typeR = 

_ :: Ps (ParExS w) a -> POperator (ParExS w) -> Ps (ParExS w) a

_ :: Ps (ParExS w) a -> a
-}
