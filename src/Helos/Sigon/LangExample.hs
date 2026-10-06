{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

module Helos.Sigon.LangExample where

import Control.Monad (join)
import Data.Either.Combinators (mapLeft, mapRight)
import Data.Functor.Identity (Identity(..))
import Data.Int (Int64)
import Data.Kind (Type)
import Data.Text (Text)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Word (Word8)
-- debugging -------
-- import Debug.Trace (trace)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.ParEx


---- no debugging ------

trace :: String -> b -> b
trace _ = id

--------------------------
--  types & boilerplate --
--------------------------

data SlType (st :: Type) (a :: k) where
  SlByteString :: SlType st LBS.ByteString
  SlText :: SlType st Text
  SlString :: SlType st String
  SlInt :: SlType st Int
  SlPosInt :: SlType st PosInt
  SlKIdentity :: SlType st Identity
  SlParExPOperator :: SlType st (POperator (ParExS Word8))
  SlEither :: forall st a. SlType st a -> SlType st (Either String a)
  SlMaybe :: forall st a. SlType st a -> SlType st (Maybe a)
  SlList :: forall st a. SlType st a -> SlType st [a]
  SlParExP :: forall st a. SlType st a -> SlType st (Ps (ParExS Word8) a)
  SlPolyParExP :: forall st. SlType st (Ps (ParExS Word8))
  SlStringLapPs
    :: forall st a. SlType st a -> SlType st (LapPs (StringS Word8) a)
  SlStringP :: forall st a. SlType st a -> SlType st (Ps (StringS Word8) a)
  SlFromState :: forall st a. SlType st a -> SlType st (st -> a)
  SlPolyMorph :: forall st f. SlType st f -> SlType st (Poly f)
  SlTgPoly
    :: forall st f.
       SlType st f
    -> SlType st (TgPoly (SlType SlState) f)
  SlKFromState :: forall st f. SlType st f -> SlType st (KFromState f)
  SlKParExPs :: forall st f. SlType st f -> SlType st (KParExPs f)
  SlKEither :: forall st f. SlType st f -> SlType st (KEither f)
  SlSltDyn' :: forall st f. SlType st f -> SlType st (SltDyn' f)

instance Show (SlType st a) where
  show SlByteString = "'ByteString"
  show SlText = "'Text"
  show SlString = "'String"
  show SlInt = "'Int"
  show SlPosInt = "'PosInt"
  show SlKIdentity = "'Identity"
  show SlParExPOperator = "'SlParExPOperator"
  show (SlEither x) = "(Either String " ++ show x ++ ")"
  show (SlMaybe x) = "(Maybe " ++ show x ++ ")"
  show (SlList x) = "[" ++ show x ++ "]"
  show (SlParExP x) = "(Ps (ParExP Word8) " ++ show x ++ ")"
  show SlPolyParExP = "(Ps (ParExS Word8))"
  show (SlStringLapPs x) = "(LapPs (StringS Word8) " ++ show x ++ ")"
  show (SlStringP x) = "(Ps (StringS Word8) " ++ show x ++ ")"
  show (SlFromState x) = "(st -> " ++ show x ++ ")"
  show (SlPolyMorph x) = "(Poly " ++ show x ++ ")"
  show (SlTgPoly x) = "(TgPoly " ++ show x ++ ")"
  show (SlKFromState x) = "(KFromState " ++ show x ++ ")"
  show (SlKParExPs x) = "(KParExPs " ++ show x ++ ")"
  show (SlKEither x) = "(KEither " ++ show x ++ ")"
  show (SlSltDyn' x) = "(Poly " ++ show x ++ ")"

instance Show (Dyn (SlType st)) where
  show (Dyn tr _) = "(Dyn ; " ++ show tr ++ ")"

instance TestEquality (SlType st) where
  testEquality SlByteString SlByteString = Just Refl
  testEquality SlText SlText = Just Refl
  testEquality SlString SlString = Just Refl
  testEquality SlInt SlInt = Just Refl
  testEquality SlPosInt SlPosInt = Just Refl
  testEquality SlKIdentity SlKIdentity = Just Refl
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
  testEquality (SlTgPoly x) (SlTgPoly y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlKFromState x) (SlKFromState y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlKParExPs x) (SlKParExPs y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlKEither x) (SlKEither y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SlSltDyn' x) (SlSltDyn' y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing

class SlTypeC (st :: Type) a where
  slRep :: SlType st a

instance SlTypeC st LBS.ByteString where
  slRep = SlByteString

{-
slMatch
  :: ( SlTypeC st f
     , SlTypeC SlState a)
  => TgPoly (SlType SlState) f
  -> resultT
-}

class Matching outerT resultT where
  match :: TgPoly (SlType SlState) outerT -> resultT

-- instance (SlTypeC , SlTypeC SlState a)

instance (SlTypeC SlState a)
 => Matching Identity a where
  match (TgPoly ec) = unKify (ec (slRep))

instance (SlTypeC SlState a)
 => Matching (KEither Identity) (Either String a) where
  match (TgPoly ec) = unKify (ec (slRep))

instance
  (SlTypeC SlState a)
  => Matching
     (KParExPs (KEither Identity))
     (Ps (ParExS Word8) (Either String a))
  where
    match (TgPoly ec) = unKify (ec (slRep))

{-
data SlType (st :: Type) (a :: k) where
  SlByteString :: SlType st LBS.ByteString
  SlText :: SlType st Text
  SlString :: SlType st String
  SlInt :: SlType st Int
  SlPosInt :: SlType st PosInt
  SlKIdentity :: SlType st Identity
  SlParExPOperator :: SlType st (POperator (ParExS Word8))
  SlEither :: forall st a. SlType st a -> SlType st (Either String a)
  SlMaybe :: forall st a. SlType st a -> SlType st (Maybe a)
  SlList :: forall st a. SlType st a -> SlType st [a]
  SlParExP :: forall st a. SlType st a -> SlType st (Ps (ParExS Word8) a)
  SlPolyParExP :: forall st. SlType st (Ps (ParExS Word8))  
  SlStringLapPs
    :: forall st a. SlType st a -> SlType st (LapPs (StringS Word8) a)
  SlStringP :: forall st a. SlType st a -> SlType st (Ps (StringS Word8) a)
  SlFromState :: forall st a. SlType st a -> SlType st (st -> a)
  SlPolyMorph :: forall st f. SlType st f -> SlType st (Poly f)
  SlTgPoly
    :: forall st f.
       SlType st f
    -> SlType st (TgPoly (SlType SlState) f)
  SlKFromState :: forall st f. SlType st f -> SlType st (KFromState f)
  SlKParExPs :: forall st f. SlType st f -> SlType st (KParExPs f)  
  SlKEither :: forall st f. SlType st f -> SlType st (KEither f)  
  SlSltDyn' :: forall st f. SlType st f -> SlType st (SltDyn' f)
-}

type SltDyn' = Dyn' (SlType SlState)

data KFromState f a = KFromState (SlState -> f a)
data KParExPs f a = KParExPs (Ps (ParExS Word8) (f a))
data KEither f a = KEither (Either String (f a))

class Kish (k :: (Type -> Type) -> Type -> Type) where
  type family UnKifyStep k (f :: Type -> Type) a :: Type
  unKifyStep :: UnKifiable f => k (f :: Type -> Type) a -> UnKify (k f) a
  kifyStep :: UnKifiable f => UnKify (k f) a -> k (f :: Type -> Type) a

class UnKifiable (k :: Type -> Type) where
  type family UnKify k a :: Type
  unKify :: k a -> UnKify k a
  kify :: UnKify k a -> k a

instance UnKifiable Identity where
  type UnKify Identity a = a
  unKify (Identity a) = a
  kify a = (Identity a)

instance (Kish k, UnKifiable f) => UnKifiable (k f) where
  type UnKify (k f) a = UnKifyStep k f a
  unKify = unKifyStep
  kify = kifyStep

instance Kish KFromState where
  type UnKifyStep KFromState f a = SlState -> UnKify f a
  unKifyStep (KFromState sttcnt) = unKify . sttcnt
  kifyStep sttcnt = KFromState $ kify . sttcnt

instance Kish KParExPs where
  type UnKifyStep KParExPs f a = Ps (ParExS Word8) (UnKify f a)
  unKifyStep (KParExPs pa) = unKify <$> pa
  kifyStep pa = KParExPs $ kify <$> pa

instance Kish KEither where
  type UnKifyStep KEither f a = Either String (UnKify f a)
  unKifyStep (KEither eith) = unKify <$> eith
  kifyStep eith = KEither $ kify <$> eith

monomorphise
  :: UnKifiable f
  => SlType st a
  -> TgPoly (SlType st) f
  -> UnKify f a
monomorphise typeRa (TgPoly pf) = unKify $ pf typeRa

{-
  outer (+ rep) result (+ rep) given
    -- infer the right inner with type classes

instance Matching f (f a) where
  match (TgPoly outerC) 

-- have:
  TgPoly (SlType SlState) (KFromState $ KEither Identity)
-- match with:
  SlState -> Either String (Ps (ParExS Word8) (Either String a))

-- need to monomorphise with:
  (Ps (ParExS Word8) (Either String a))
  -- try:
  SlState -> UnKify (KEither (KParExPs (KEither Identity))) a
  SlState -> Either String (UnKify (KParExPs (KEither Identity)) a)
  SlState -> Either String (Ps (ParExS Word8) ((UnKify (KEither Identity)) a))

------- alt
-- TODO HEREHERE
-- have:
  typeRRes = (SlState $ SlEither $ SlParExP $ SlEither typeRa)
  typeRes ~ State -> Either String (Ps (ParExS Word8) (Either String a))
  Dyn (SlTgPoly $ SlKFromState $ SlKEither SlKIdentity) val  

  x
    :: ( (State -> Either String typeInner) ~ typeRes
       , UnKify typeOuter typeInner ~ typeRes
       )
    => SlType SlState typeInner
    -> typeOuter
    -> typeRes
  x typeRInner val = monomorphise typeRInner val

-- ways to split (matching types):
   UnKify (Identity) (SlState -> Either String (Ps (ParExS Word8) (Either String a)))
   UnKify (KFromState Identity) (Either String (Ps (ParExS Word8) (Either String a)))
>  UnKify (KFromState $ KEither Identity) (Ps (ParExS Word8) (Either String a))
   UnKify (KFromState $ KEither $ KParExPs Identity) (Either String a)
   UnKify (KFromState $ KEither $ KParExPs $ KEither Identity) a

-- match with
  TgPoly (SlType SlState) (KFromState (KEither Identity)) typeInner

  typeRF :: SlType SlState typeF
  typeRF = SlKFromState (SlKEither SlIdentity)

  typeF ~ KFromState (KEither Identity)
  typeInner ~ Ps (ParExS Word8) (Either String a)
  typeRInner :: SlType SlState typeInner
  monomorphise
    typeRInner
    (TgPoly (SlType SlState) typeF)
  TgPoly (SlType SlState) typeF typeInner

  monomorphise
    (SlParExP $ SlEither typeRa)
    (TgPoly (SlType SlState) (KFromState (KEither Identity)))
  ::
  UnKify (KFromState $ KEither Identity) (Ps (ParExS Word8) (Either String a))


...
  -- need to monomorphise with:
  (Ps (ParExS Word8) (Either String a))
  -- try:
  SlState -> UnKify (KEither (KParExPs (KEither Identity))) a
  SlState -> Either String (UnKify (KParExPs (KEither Identity)) a)
  SlState -> Either String (Ps (ParExS Word8) ((UnKify (KEither Identity)) a))




-}

{-
  KFromState -> UnKify f a
~ KFromState f a -> SlState -> UnKify f a
-}

-- example result:
--   (KFromState (KParExP (KEither (Identity)))) a
-- > SlState -> (KParExP (KEither (Identity))) a
-- > SlState -> Ps (ParExS Word8) (KEither Identity a)
-- > SlState -> Ps (ParExS Word8) (Either String (Identity a))
-- > SlState -> Ps (ParExS Word8) (Either String a)

data RecSort
  = RtDirectP
  | RtLiteralP
  | RtTkP String
  deriving (Eq, Show)

isRtTkP :: RecSort -> Bool
isRtTkP (RtTkP _) = True
isRtTkP _ = False

onlyRtTkP :: RecSort -> Maybe RecSort
onlyRtTkP x@(RtTkP _) = Just x
onlyRtTkP _ = Nothing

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
        (trace
         ("From stdBsPa: Call stOp' with type " ++ show SlByteString)
         (unTypedPs (stOp' rls) SlByteString)
        )
        (Right LBS.empty)
      )
      (either (peConst . Left) (thecnt acc))

-- parse to a ByteString, given a list of rules (used for subexpressions)
stdStringPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> Ps (ParExS Word8) (Either String String)
stdStringPa rls = go ""
  where
    thecnt
      :: String
      -> String
      -> Ps (ParExS Word8) (Either String String)
    thecnt acc bs = Ps $ ParExS
      (\w -> pepNext w (go (acc <> bs)))
      (pepSub $ go (acc <> bs))
      (Right $ acc <> bs)
    go :: String -> Ps (ParExS Word8) (Either String String)
    go acc = unLapPs
      (peTokenOrSubOrFin
        (Right . bs2s <$> sReadStringLapPs) -- TODO catch conversion failure
        (trace
         ("From stdBsPa: Call stOp' with type " ++ show SlString)
         (unTypedPs (stOp' rls) SlString)
        )
        (Right "")
      )
      (either (peConst . Left) (thecnt acc))

stdParExPOperatorPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> Ps (ParExS Word8) (Either String (POperator (ParExS Word8)))
stdParExPOperatorPa rls = go (POperator id)
  where
    thecnt
      :: POperator (ParExS Word8)
      -> POperator (ParExS Word8)
      -> Ps (ParExS Word8) (Either String (POperator (ParExS Word8)))
    thecnt (POperator acci) (POperator bsi) = go $ POperator $
      \pa -> bsi $ acci pa
    go
      :: POperator (ParExS Word8)
      -> Ps (ParExS Word8) (Either String (POperator (ParExS Word8)))
    go acc@(POperator acci) = Ps $ ParExS
      (\w -> go (POperator $ \pa -> pepNext w (acci pa)))
      (either (peConst . Left) (thecnt acc)
        <$> unTypedPs (stOp rls) SlParExPOperator)
      (Right acc)

stdDirectPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> SlState
  -> TypedPs (SlType SlState) (ParExS Word8)
stdDirectPa rls stt = TypedPs g
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR =
      case
        filterTaggedDyns
        (== RtDirectP)
        (SlFromState $ SlParExP $ SlEither typeR)
        rls
      of
        [] -> peConst $
          Left $ "found no direct parser for type " ++ show typeR
        (x:_) -> x stt

stdLiteralPa
  :: [(RecSort, Dyn (SlType SlState))]
  -> SlState
  -> TypedPs (SlType SlState) (ParExS Word8)
stdLiteralPa rls stt = TypedPs g
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR =
      case
        filterTaggedDyns
        (== RtLiteralP)
        (SlFromState $ SlParExP $ SlEither typeR)
        rls
      of
        [] -> peConst $
          Left $ "found no direct parser for type " ++ show typeR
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
       (
        sLapPs2Ps
        (Left ("error parsing token of type " ++ show tR')) $
        trace
        ("From stdchainPa: Call stdToken' with type " ++ show tR')
        (unTypedLapPs (stdToken' rls) tR')
       )
      )
      (either (fmap Left . peConst) (go . n')
        <$>
        trace
        ("From stdChainPa: Call stOp' with type " ++ show tR')
        (unTypedPs (stOp' rls) tR')
      )
      f'
    go (ChainOL tR' n') =
      join . mapRight n' <$> unTypedPs (stdDirectPa rls stt) tR'
    go (ChainEnd f') = peFin (Left "expected end of subexpression") f'

-- parse to a ByteString,
-- literally (subexpressions are parsed literally, enclosed in parens)
literalBsPa :: Ps (ParExS Word8) LBS.ByteString
literalBsPa = go LBS.empty
  where
    go acc = s2peEmbed $
      (\str -> ParExSwitch
        ((\substr -> go (acc <> str <> enParen substr)) <$> go LBS.empty)
        (acc <> str)
      )
      <$> sReadString

compileTokenPss'
  :: [(RecSort, Dyn (SlType SlState))]
  -> SlType SlState a
  -> [( RecSort
      , LapPs
        (StringS Word8)
        (Either String a)
      )
     ]
compileTokenPss' rls typeR =
  filterTaggedDyns'
  onlyRtTkP
  (SlStringLapPs $ SlEither typeR)
  rls
  ++
  getMonomorphisedPolyTokenPss'
  rls
  (SlTgPoly SlKIdentity)
  typeR

stdToken'
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedLapPs (SlType SlState) (StringS Word8)
stdToken' rls = TypedLapPs g
  where
    g
      :: forall a.
         SlType SlState a
      -> LapPs (StringS Word8) (Either String a)
    g typeR = trace ("stdToken': ") $
      fmap
      (mapRight (\r -> trace (">> result from " ++ show (fst r)) $ snd r)) $
      mergeTokenParsers' $
      (let pss = compileTokenPss' rls typeR
       in trace (show $ map fst pss) pss
      )

stdToken
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedLapPs (SlType SlState) (StringS Word8)
stdToken rls = TypedLapPs g
  where
    g
      :: forall a.
         SlType SlState a
      -> LapPs (StringS Word8) (Either String a)
    g typeR = trace ("stdToken: " :: String) $ mergeTokenParsers $
      (filterTaggedDyns
        isRtTkP
        (SlStringLapPs $ SlEither typeR)
      )
      rls

onSnd :: (b -> c) -> (a,b) -> (a,c)
onSnd f (a,b) = (a, f b)

{-
xkcd :: Dyn (SlType SlState) -> Maybe (LapPs (StringS Word8)) a
xkcd (Dyn typeR fa) = _
-}
{-
getMonomorphisedPolyTokenPss'
  :: UnKifiable f
  => [(RecSort, Dyn (SlType SlState))]
  -> SlType SlState (TgPoly (SlType SlState) f)
  -> SlType SlState a
  -> [(RecSort, LapPs (StringS Word8) (Either String (UnKify f a)))]
getMonomorphisedPolyTokenPss' rls typeRTgP typeRa = map f rls
  where
    f :: 
-}
getMonomorphisedPolyTokenPss'
  :: UnKifiable f
  => [(RecSort, Dyn (SlType SlState))]
  -> SlType SlState (TgPoly (SlType SlState) f)
  -> SlType SlState a
  -> [(RecSort, LapPs (StringS Word8) (Either String (UnKify f a)))]
getMonomorphisedPolyTokenPss' rls typeRTgP typeRa =
  map
  (onSnd $ fmap $ mapRight $ monomorphise typeRa)
  (filterTaggedDyns'
   onlyRtTkP
   (SlStringLapPs $ SlEither $ typeRTgP)
   rls
  )
  ++
  case typeRTgP of
    {-
    (SlTgPoly (SlKFromState (SlKParExPs SlKIdentity))) ->
      case typeRa of
        SlParExP (SlEither typeRInner) ->
          map
          (onSnd $ fmap $ mapRight $ monomorphise typeRInner)
          (filterTaggedDyns'
           onlyRtTkP
           (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $
            SlKParExPs $ SlKEither $ SlKParExPs $
            SlKEither SlKIdentity)
            rls
          )
-}
    (SlTgPoly (SlKFromState (SlKParExPs (SlKEither (SlKIdentity))))) ->
      (trace $ "x: " ++ show typeRa) $
      case typeRa of
        SlFromState (SlParExP (SlEither typeRInner)) ->
          map
          (onSnd $ fmap $ mapRight $ monomorphise typeRInner)
          (filterTaggedDyns'
           onlyRtTkP
           (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $
            SlKParExPs $ SlKEither $ SlKFromState $ SlKParExPs $
            SlKEither SlKIdentity)
            rls
          )
        SlParExP (SlEither typeRInner) ->
          map
          (onSnd $ fmap $ mapRight $ monomorphise typeRInner)
          (filterTaggedDyns'
           onlyRtTkP
           (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $
            SlKParExPs $ SlKEither $ SlKParExPs $
            SlKEither SlKIdentity)
            rls
          )
        typeRInner ->
          map
          (onSnd $ fmap $ mapRight $ monomorphise typeRInner)
          (filterTaggedDyns'
           onlyRtTkP
           (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $
            SlKParExPs $ SlKEither SlKIdentity)
            rls
          )

    _ -> []

compileOperatorTokenPss'
  :: [(RecSort, Dyn (SlType SlState))]
  -> SlType SlState a
  -> [( RecSort
      , LapPs
        (StringS Word8)
        (Either String (SlState -> Ps (ParExS Word8) (Either String a)))
      )
     ]
compileOperatorTokenPss' rls typeR =
  filterTaggedDyns'
  onlyRtTkP
  (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
  rls
  ++
  getMonomorphisedPolyTokenPss'
  rls
  (SlTgPoly $ SlKFromState $ SlKParExPs $ SlKEither $ SlKIdentity)
  typeR
  {- TODO: HERE
  ++
  map
  (fmap $ mapRight $ monomorphise )
  (getTokenParsers
   (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $ SlKParExP $ SlKEither $ kify typeR)
   isRtTkP
   rls
  )
  -}
  {-
      (getTokenParsers
        (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
        isRtTkP
        rls
       ++
        map
        (fmap $ mapRight $ monomorphise typeR)
        (getTokenParsers
         (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $ SlKParExPs $
          SlKEither SlKIdentity)
         isRtTkP
         rls
        )
       ++
        case typeR of
          SlParExP typeRInner ->
            map
             (fmap $ mapRight $ gg typeRInner)
             (getTokenParsers
              (SlStringLapPs $ SlEither $ SlPolyMorph $
               SlTaggedParExPFromState SlPolyParExP)
              isRtTkP
              rls
             )
            ++
            case typeRInner of
              SlEither typeRInner' -> (\case [] -> error "uuu"; x -> x) $
                map
                (fmap $ mapRight $ monomorphise typeRInner')
                (getTokenParsers
                  (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $
                    SlKParExPs $ SlKEither $ SlKParExPs $
                    SlKEither SlKIdentity)
                  isRtTkP
                  rls
                )
              _ -> []
            -- typeRInner -> {- there -}
            -- a          -> SlKIdentity
            -- SlEither a -> SlKEither SlKIdentity
            -- SlEither (SlParExP (SlEither a)) -> SlKEither (SlKParExPs (SlKEither SlIdent))
          typeR' ->
            trace ("moop " ++ show typeR')
            (map
             (fmap $ mapRight $ gs typeR')
             (getTokenParsers
              (SlStringLapPs $ SlEither $ SlPolyMorph $ SlTaggedParExPFromState SlKIdentity)
              isRtTkP
              rls
             )
            )
      )
  -}
{-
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
-}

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
      (let pss = compileOperatorTokenPss' rls typeR
       in trace (show $ map fst pss) $ map snd pss
      )

stOp'
  :: [(RecSort, Dyn (SlType SlState))]
  -> TypedPs (SlType SlState) (ParExS Word8)
stOp' rls = TypedPs g
  where
    g :: forall a. SlType SlState a -> Ps (ParExS Word8) (Either String a)
    g typeR = compEitherJoin peConst $
      fmap
      (mapRight (\r -> trace (">> result from " ++ show (fst r)) $ snd r)) $
      peEmbedStringLapPs $
      (fmap $ mapRight $ onSnd ($ SlState rls)) $
      mergeTokenParsers' $
      (let pss = compileOperatorTokenPss' rls typeR
       in trace (show $ map fst pss) pss
      )

s2bs :: String -> LBS.ByteString
s2bs = LBSUTF8.fromString

bs2s :: LBS.ByteString -> String
bs2s = LBSUTF8.toString

mkSimpOp
  :: SlType SlState a
  -> DelimType
  -> String
  -> (SlState -> Ps (ParExS Word8) (Either String a))
  -> (RecSort, Dyn (SlType SlState))
mkSimpOp typeR delimType opString ps =
  ( RtTkP ("simpOp (" ++ show typeR ++ ") (" ++ opString ++ ")")
  , Dyn
    (SlStringLapPs $ SlEither $ SlFromState $ SlParExP $ SlEither typeR)
    (mkTokenLapPs delimType (s2bs opString) ps)
  )

mkSimpPolyOp
  :: DelimType
  -> String
  -> TgPoly (SlType SlState) (KFromState (KParExPs (KEither Identity)))
  -> (RecSort, Dyn (SlType SlState))
mkSimpPolyOp delimType opString ps =
  ( RtTkP ("simpPolyOp (" ++ opString ++ ")")
  , Dyn
    (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $ SlKParExPs $
     SlKEither SlKIdentity)
    (mkTokenLapPs delimType (s2bs opString) ps)
  )

mkPolyOp
  :: SlType SlState f
  -> DelimType
  -> String
  -> TgPoly (SlType SlState) (KFromState (KParExPs (KEither f)))
  -> (RecSort, Dyn (SlType SlState))
mkPolyOp typeRf delimType opString ps =
  ( RtTkP ("polyOp (" ++ show typeRf ++ ") (" ++ opString ++ ")")
  , Dyn
    (SlStringLapPs $ SlEither $ SlTgPoly $ SlKFromState $ SlKParExPs $
     SlKEither typeRf)
    (mkTokenLapPs delimType (s2bs opString) ps)
  )

langExampleRules :: [(RecSort, Dyn (SlType SlState))]
langExampleRules =
  [ mkSimpPolyOp DtPrefix "~" $ TgPoly $
    \typeR ->
      KFromState $
      \stt@(SlState rls) ->
        KParExPs $
        fmap (KEither . mapRight Identity) $
        unTypedPs (stdDirectPa rls stt) typeR
  , mkSimpPolyOp DtPrefix "'" $ TgPoly $
    \typeR ->
      KFromState $
      \stt@(SlState rls) ->
        KParExPs $
        fmap (KEither . mapRight Identity) $
        unTypedPs (stdLiteralPa rls stt) typeR
  -- specific to LBS.ByteString (SlByteString)
  , ( RtTkP "ps-literal-bs"
    , Dyn
      (SlStringLapPs $ SlEither $ SlParExP $ SlEither SlByteString)
      (mkTokenLapPs DtPrefix (s2bs "ps-literal-bs") $ Right <$> literalBsPa)
    )
  , mkSimpOp SlByteString DtPrefix ":" $
    \(SlState rls) -> mapRight enParen <$> stdBsPa rls
  , mkSimpOp SlByteString DtDelim "rev" $
    \(SlState rls) -> mapRight LBS.reverse <$> stdBsPa rls
  , mkSimpOp SlByteString DtDelim "take" $
    (\(SlState rls) -> ($ peConst) $
      readIntToken
      >~. \n -> (mapRight $ LBS.take $ fromIntegral n) <$> stdBsPa rls
    )
  , mkSimpOp SlByteString DtDelim "drop" $
    (\(SlState rls) -> ($ peConst) $
      readIntToken
      >~. \n -> (mapRight $ LBS.drop $ fromIntegral n) <$> stdBsPa rls
    )
  , mkSimpOp SlByteString DtDelim "range" $
      \(SlState rls) ->
        stdChainPa rls (SlState rls) $
        ChainCL SlInt (Left "expected starting index of range (int)") $
        \ixa ->
          ChainCL SlInt (Left "expected cutoff index of range (int)")$
          \ixe ->
            ChainOL SlByteString $
            \bs -> Right (range (fromIntegral ixa) (fromIntegral ixe) bs)
  -- specific to Int (SlInt)
  , mkSimpOp SlInt DtDelim "sum" $
    \(SlState rls) ->
      mapRight sum <$> stdChainPa rls (SlState rls) (listChain SlInt)
  , mkSimpOp SlInt DtDelim "prod" $
    \(SlState rls) ->
      mapRight product <$> stdChainPa rls (SlState rls) (listChain SlInt)
  -- specific to (POperator (ParExS Word8))
  , mkSimpOp SlParExPOperator DtPrefix ":" $
    \stt@(SlState rls) ->
      fmap
      (mapRight
       (\(POperator subop) -> POperator $ \pa -> pepFin $ subop $ pepSub pa))
      (unTypedPs (stdDirectPa rls stt) SlParExPOperator)
  -- conversion
  , mkSimpOp SlByteString DtDelim "si" $
    \(SlState rls) ->
      mapRight (s2bs . show) <$>
      stdChainPa
      rls
      (SlState rls)
      (ChainCL
        SlInt
        (Left "Expected Integer argument (int)")
        (ChainEnd . Right)
      )
  , mkSimpOp SlByteString DtDelim "s2bs" $
    \(SlState rls) ->
      stdChainPa
      rls
      (SlState rls)
      (ChainOL
        SlString
        (Right . s2bs)
      )
  -- debugging / introspection
  , mkSimpOp SlString DtDelim "lsrls" $
    \(SlState rls) ->
      stdChainPa
      rls
      (SlState rls)
      (ChainEnd $ Right $
        ">> Rules:\n" ++
        foldr (\r acc -> "  " ++ show r ++ "\n" ++ acc) "" rls
      )
  -- more complicated ones
  , mkSimpPolyOp DtDelim "applPs" $ TgPoly $
    \typeR ->
      KFromState $
      \(SlState rls) ->
        KParExPs $
        (KEither . mapRight Identity)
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
  , mkPolyOp (SlKParExPs SlKIdentity) DtDelim "wcs" $ TgPoly $
    \typeR ->
      KFromState $
      \stt@(SlState rls) ->
        KParExPs $
        fmap (KEither . mapRight (KParExPs . fmap Identity)) $
        fmap (mapLeft (\r -> r ++ " [[wcs]] ")) $
        stdChainPa rls stt $
        ChainCL
        (SlFromState $ SlParExP typeR)
        (Left "Expected function taking a state producing a ParEx Parser")
        (\pfs -> ChainEnd $ Right $ pfs stt)
  {-
  , mkPolyOp SlKIdentity DtDelim "wtp" $ TgPoly $
    \typeR ->
      KFromState $
      \stt@(SlState rls) ->
        KParExPs $
        fmap (KEither . mapRight Identity) $
        fmap (mapLeft (\r -> r ++ " [[wtp]] ")) $
        stdChainPa rls stt $
        ChainCL
        (SlStringLapPs $ SlEither typeR)
        (Left $
         "Expected a partial StringS parser returning (Either String "
         ++ show typeR ++ ").")
        (\psp -> ChainEnd $ Right psp)
  -}
  , ( RtTkP "read int token"
    , Dyn
      (SlStringLapPs $ SlEither SlInt)
      (sReadDelimSkipTrailing isWS sReadInt)
    )
  , ( RtDirectP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlByteString)
      (\(SlState rls) -> stdBsPa rls)
    )
  , ( RtDirectP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlString)
      (\(SlState rls) -> stdStringPa rls) -- TODO catch conversion error
    )
  , ( RtDirectP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlParExPOperator)
      (\(SlState rls) -> stdParExPOperatorPa rls)
    )
  , ( RtLiteralP
    , Dyn
      (SlFromState $ SlParExP $ SlEither SlByteString)
      (\(SlState _) -> Right <$> literalBsPa)
    )
  , ( RtLiteralP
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
  (== RtDirectP)

