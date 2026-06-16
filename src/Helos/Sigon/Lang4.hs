{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang4 where

import Data.Word (Word8)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Either.Combinators (mapRight)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx

--------------------------
--  types & boilerplate --
--------------------------

data SL4Type st a where
  SL4ByteString :: SL4Type st LBS.ByteString
  SL4Int :: SL4Type st Int
  SL4PosInt :: SL4Type st PosInt
  SSomeLangEvaluator :: SL4Type st (SomeLangEvaluator (SL4Type st) st)
  SL4Either :: forall st a. SL4Type st a -> SL4Type st (Either String a)
  SL4List :: forall st a. SL4Type st a -> SL4Type st [a]

instance TestEquality (SL4Type st) where
  testEquality SL4ByteString SL4ByteString = Just Refl
  testEquality SL4Int SL4Int = Just Refl
  testEquality SL4PosInt SL4PosInt = Just Refl
  testEquality SSomeLangEvaluator SSomeLangEvaluator = Just Refl
  testEquality (SL4Either x) (SL4Either y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL4List x) (SL4List y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing

{-
instance Show a => Show (SL4Type st a) where
  show SL4ByteString = "SL4ByteString"
  show SL4Int = "SL4Int"
  show SL4Ints = "SL4Ints"
  show SSomeLangEvaluator = "SSomeLangEvaluator"
-}

data Lang4State = Lang4State (RuleSet (SL4Type Lang4State) Lang4State)

lang4Core :: Lang4State -> TypedParser (SL4Type Lang4State) (ParExS Word8)
lang4Core st@(Lang4State rlset)
  = TypedParser $ (\typeR ->  runRules (Eitherificator SL4Either) rlset st typeR)

-------------
--         --
-------------

tilt :: forall w a e. e -> Parser (ParExS w) (Either e a)
tilt emsg = constParExP (Left emsg)

-- don't use constructor outside of the posInt smart constructor and divideTwoInts
data PosInt = PosInt Int

posInt :: Int -> Either String PosInt
posInt a | a > 0     = Right (PosInt a)
         | otherwise = Left "integer not positive"

divideTwoInts :: (Int, PosInt) -> Int
divideTwoInts (a, PosInt b) = div a b

sumPosInts :: [PosInt] -> PosInt
sumPosInts = PosInt . sum . map (\(PosInt x) -> x)

----

readPosInt :: Parser (ChunkMonoS Word8) (Either String PosInt)
readPosInt = chk <$> readIntChunkMono
  where
    chk (Just i) = posInt i
    chk Nothing = Left "Expected Positive Integer"

readInt'' :: Parser (ChunkMonoS Word8) (Either String Int)
readInt'' = chk <$> readIntChunkMono
  where
    chk (Just i) = Right i
    chk Nothing = Left "Expected Integer"

{-
readInts
  :: TypedParser (SL4Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String [Int])
readInts (TypedParser tp) = go []
  where
    go revAcc = Helos.Sigon.Schema.ParEx.peTokenOrSubOrFin
      (\case
          Just i -> go $ i:revAcc
          Nothing -> tilt "expected int or end of expression")
      (cmSkipTrailing isWS readIntChunkMono)
      (fmap
       (\case
           Right i -> peSkipLeading isWS (go $ i:revAcc)
           Left emsg -> tilt emsg
       )
       (tp SL4Int)
      )
      (Right $ reverse revAcc)
-}

readInts
  :: TypedParser (SL4Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String [Int])
readInts (TypedParser tp) = go []
  where
    go revAcc = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (mapRight (\i -> go $ i:revAcc) <$> cmSkipTrailing isWS readInt'')
      (mapRight (\i -> peSkipLeading isWS $ go $ i:revAcc) <$> tp SL4Int)
      (Right $ reverse revAcc)

readPosInts
  :: TypedParser (SL4Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String [PosInt])
readPosInts (TypedParser tp) = go []
  where
    go revAcc = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (mapRight (\i -> go $ i:revAcc) <$> cmSkipTrailing isWS readPosInt)
      (mapRight (\i -> peSkipLeading isWS $ go $ i:revAcc) <$> tp SL4PosInt)
      (Right $ reverse revAcc)

noMoreInputParExEither :: String -> a -> Parser (ParExS Word8) (Either String a)
noMoreInputParExEither emsg val = Parser $ ParExS
  (\_ -> tilt emsg)
  (constParExP (tilt emsg))
  (Right val)

readSesquiInts
  :: TypedParser (SL4Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String (Int, PosInt))
readSesquiInts (TypedParser tp) = goFirst
  where
    goFirst :: Parser (ParExS Word8) (Either String (Int, PosInt))
    goFirst = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (mapRight (\i -> goSecond i) <$> cmSkipTrailing isWS readInt'')
      (mapRight (\i -> peSkipLeading isWS $ goSecond i) <$> tp SL4Int)
      (Left "expected int")
    goSecond :: Int ->  Parser (ParExS Word8) (Either String (Int, PosInt))
    goSecond firstInt =
      let use :: PosInt -> Parser (ParExS Word8) (Either String (Int, PosInt))
          use i = noMoreInputParExEither "expected end of expresion" (firstInt, i)
      in
        Helos.Sigon.Lang.peTokenOrSubOrFin'
        (mapRight (\i -> use i) <$> cmSkipTrailing isWS readPosInt)
        (mapRight (\i -> peSkipLeading isWS $ use i) <$> tp SL4PosInt)
        (Left "expected positive integer")

readTwoInts
  :: TypedParser (SL4Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String (Int, Int))
readTwoInts (TypedParser tp) = goFirst
  where
    goFirst :: Parser (ParExS Word8) (Either String (Int, Int))
    goFirst = Helos.Sigon.Schema.ParEx.peTokenOrSubOrFin
      (\case
          Right i -> goSecond i
          Left e -> tilt e)
      (cmSkipTrailing isWS readInt'')
      (fmap
        (\case
            Right i -> peSkipLeading isWS (goSecond i)
            Left emsg -> tilt emsg
        )
        (tp SL4Int)
      )
      (Left "expected int")
    goSecond :: Int ->  Parser (ParExS Word8) (Either String (Int, Int))
    goSecond firstInt =
      let use :: Int -> Parser (ParExS Word8) (Either String (Int, Int))
          use i = noMoreInputParExEither "expected end of expresion" (firstInt, i)
      in
        Helos.Sigon.Schema.ParEx.peTokenOrSubOrFin
        (\case
            Right i -> use i
            Left e -> tilt e)
        (cmSkipTrailing isWS readInt'')
        (fmap
         (\case
             Right i -> peSkipLeading isWS (use i)
             Left emsg -> tilt emsg
         )
         (tp SL4Int)
        )
        (Left "expected positive integer")

{-
eval
  :: forall a st.
     StateInter (SL4Type st) st (Parser (ParExS Word8))
  -> SL4Type st a
  -> st
  -> Parser (ParExS Word8) a
eval (StateInter si) SL4Ints evState = go
  where
    go = peSub
      (\(SomeLangEvaluator SL4Ints (LangEvaluator ev)) -> peSkipLeading
          isWS
          (peSub (\res -> peSkipLeading isWS (peFin res)) (ev evState))
      )
      (si evState SSomeLangEvaluator)
-}

stdRules
  :: (st -> TypedParser (SL4Type st) (ParExS Word8))
  -> RuleSet (SL4Type st) st
stdRules rulesInter
  = RuleSet
    [ mkRule "~" LrtPrefixSkip (SL4Either (SL4List SL4Int)) (readInts . rulesInter)
    , mkRule "~" LrtPrefixSkip (SL4Either (SL4List SL4PosInt)) (readPosInts . rulesInter)
    , mkRule "/" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight divideTwoInts) . readSesquiInts . rulesInter)
    , mkRule "+" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight sum) . readInts . rulesInter)
    , mkRule "+" LrtPrefixSkip (SL4Either SL4PosInt) (fmap (mapRight sumPosInts) . readPosInts . rulesInter)
    , mkRule "-" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight $ uncurry (-)) . readTwoInts . rulesInter)
    , mkRule "*" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight product) . readInts . rulesInter)
    , mkRule
      "readInts"
      LrtDelim
      (SL4Either SSomeLangEvaluator)
      (const $ peFin $ Right $
        SomeLangEvaluator (SL4Either (SL4List SL4Int)) (LangEvaluator $ readInts . rulesInter))
 -- , mkRule "apply" LrtDelim SL4Ints (eval' SL4Ints)
  ]

lang4InitState :: Lang4State
lang4InitState = Lang4State (stdRules lang4Core)

lang4example :: Parser (ParExS Word8) (Either String [Int])
lang4example = runRules (Eitherificator SL4Either) (stdRules lang4Core) lang4InitState (SL4List SL4Int)
