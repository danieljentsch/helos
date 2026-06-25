{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang5 where

import Data.Word (Word8)
import Data.Type.Equality (TestEquality(..), (:~:)(..))

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx

--------------------------
--  types & boilerplate --
--------------------------

data SL5Type st a where
  SL5ByteString :: SL5Type st LBS.ByteString
  SL5Int :: SL5Type st Int
  SL5PosInt :: SL5Type st PosInt
  SSomeLangEvaluator :: SL5Type st (SomeLangEvaluator (SL5Type st) st)
  SL5Either :: forall st a. SL5Type st a -> SL5Type st (Either String a)
  SL5List :: forall st a. SL5Type st a -> SL5Type st [a]

instance TestEquality (SL5Type st) where
  testEquality SL5ByteString SL5ByteString = Just Refl
  testEquality SL5Int SL5Int = Just Refl
  testEquality SL5PosInt SL5PosInt = Just Refl
  testEquality SSomeLangEvaluator SSomeLangEvaluator = Just Refl
  testEquality (SL5Either x) (SL5Either y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5List x) (SL5List y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing

{-
instance Show a => Show (SL5Type st a) where
  show SL5ByteString = "SL5ByteString"
  show SL5Int = "SL5Int"
  show SL5Ints = "SL5Ints"
  show SSomeLangEvaluator = "SSomeLangEvaluator"
-}

data Lang5State
  = Lang5State
  { l5StateRuleSet :: RuleSet (SL5Type Lang5State) Lang5State
  , l5StateRaw     :: Lang5State -> TypedParser (SL5Type Lang5State) (ParExS Word8)
  }

l5RulesToTypedParser :: Lang5State -> TypedParser (SL5Type Lang5State) (ParExS Word8)
l5RulesToTypedParser st
  = TypedParser $ (\typeR ->  runRules (Eitherificator SL5Either) (l5StateRuleSet st) st typeR)

-------------
--         --
-------------

tilt :: forall w a e. e -> Parser (ParExS w) (Either e a)
tilt emsg = peConst (Left emsg)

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

readInts
  :: TypedParser (SL5Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String [Int])
readInts (TypedParser tp) = go []
  where
    go revAcc = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (fmap (\i -> go $ i:revAcc) <$> cmStringSkipTrailing isWS sReadInt)
      (fmap (\i -> peSkipLeading isWS $ go $ i:revAcc) <$> tp SL5Int)
      (Right $ reverse revAcc)

readPosInts
  :: TypedParser (SL5Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String [PosInt])
readPosInts (TypedParser tp) = go []
  where
    go revAcc = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (fmap (\i -> go $ i:revAcc) <$> cmSkipTrailing isWS readPosInt)
      (fmap (\i -> peSkipLeading isWS $ go $ i:revAcc) <$> tp SL5PosInt)
      (Right $ reverse revAcc)

noMoreInputParExEither :: String -> a -> Parser (ParExS Word8) (Either String a)
noMoreInputParExEither emsg val = Parser $ ParExS
  (\_ -> tilt emsg)
  (peConst (tilt emsg))
  (Right val)

readSesquiInts
  :: TypedParser (SL5Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String (Int, PosInt))
readSesquiInts (TypedParser tp) = goFirst
  where
    goFirst :: Parser (ParExS Word8) (Either String (Int, PosInt))
    goFirst = Helos.Sigon.Lang.peTokenOrSubOrFin'
      (fmap (\i -> goSecond i) <$> cmStringSkipTrailing isWS sReadInt)
      (fmap (\i -> peSkipLeading isWS $ goSecond i) <$> tp SL5Int)
      (Left "expected int")
    goSecond :: Int ->  Parser (ParExS Word8) (Either String (Int, PosInt))
    goSecond firstInt =
      let use :: PosInt -> Parser (ParExS Word8) (Either String (Int, PosInt))
          use i = noMoreInputParExEither "expected end of expresion" (firstInt, i)
      in
        Helos.Sigon.Lang.peTokenOrSubOrFin'
        (fmap (\i -> use i) <$> cmSkipTrailing isWS readPosInt)
        (fmap (\i -> peSkipLeading isWS $ use i) <$> tp SL5PosInt)
        (Left "expected positive integer")

readTwoInts
  :: TypedParser (SL5Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String (Int, Int))
readTwoInts (TypedParser tp) = goFirst
  where
    goFirst :: Parser (ParExS Word8) (Either String (Int, Int))
    goFirst = Helos.Sigon.Schema.ParEx.peTokenOrSubOrFin
      (\case
          Right i -> goSecond i
          Left e -> tilt e)
      (cmStringSkipTrailing isWS sReadInt)
      (fmap
        (\case
            Right i -> peSkipLeading isWS (goSecond i)
            Left emsg -> tilt emsg
        )
        (tp SL5Int)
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
        (cmStringSkipTrailing isWS sReadInt)
        (fmap
         (\case
             Right i -> peSkipLeading isWS (use i)
             Left emsg -> tilt emsg
         )
         (tp SL5Int)
        )
        (Left "expected positive integer")

{-
eval
  :: forall a st.
     StateInter (SL5Type st) st (Parser (ParExS Word8))
  -> SL5Type st a
  -> st
  -> Parser (ParExS Word8) a
eval (StateInter si) SL5Ints evState = go
  where
    go = peSub
      (\(SomeLangEvaluator SL5Ints (LangEvaluator ev)) -> peSkipLeading
          isWS
          (peSub (\res -> peSkipLeading isWS (peFin res)) (ev evState))
      )
      (si evState SSomeLangEvaluator)
-}

stdRules
  :: forall st.
     (st -> TypedParser (SL5Type st) (ParExS Word8))
  -> (st -> TypedParser (SL5Type st) (ParExS Word8))
  -> RuleSet (SL5Type st) st
stdRules rulesInter raw
  = RuleSet
    [ mkRule "~" LrtPrefixSkip (SL5Either (SL5List SL5Int)) (getRaw (SL5List SL5Int))
    , mkRule "~" LrtPrefixSkip (SL5Either (SL5List SL5PosInt)) (getRaw (SL5List SL5PosInt))
    , mkRule "/" LrtPrefixSkip (SL5Either SL5Int) (fmap (fmap divideTwoInts) . readSesquiInts . rulesInter)
    , mkRule "+" LrtPrefixSkip (SL5Either SL5Int) (fmap (fmap sum) . getRaw (SL5List SL5Int))
    , mkRule "+" LrtPrefixSkip (SL5Either SL5PosInt) (fmap (fmap sumPosInts) . getRaw (SL5List SL5PosInt))
    , mkRule "-" LrtPrefixSkip (SL5Either SL5Int) (fmap (fmap $ uncurry (-)) . readTwoInts . rulesInter)
    , mkRule "*" LrtPrefixSkip (SL5Either SL5Int) (fmap (fmap product) . getRaw (SL5List SL5Int))
    , mkRule
      "readInts"
      LrtDelim
      (SL5Either SSomeLangEvaluator)
      (const $ peFin (Left "expected end of expression") $ Right $
        SomeLangEvaluator (SL5Either (SL5List SL5Int)) (LangEvaluator $ readInts . rulesInter))
 -- , mkRule "apply" LrtDelim SL5Ints (eval' SL5Ints)
  ]
  where
    getRaw :: SL5Type st a -> st -> Parser (ParExS Word8) (Either String a)
    getRaw typeR st = unTypedParser (raw st) typeR

mkRaw
  :: (Lang5State -> TypedParser (SL5Type st) (ParExS Word8))
  -> (Lang5State -> TypedParser (SL5Type Lang5State) (ParExS Word8))
mkRaw rulesInter st = TypedParser g
  where
    g :: forall a. SL5Type Lang5State a -> Parser (ParExS Word8) (Either String a)
    g (SL5List SL5Int) = readInts (rulesInter st)
    g (SL5List SL5PosInt) = readPosInts (rulesInter st)
    g _ = peConst (Left "not implemented for this type")

lang5InitState :: Lang5State
lang5InitState = Lang5State (stdRules l5RulesToTypedParser (\st -> l5StateRaw st st)) (mkRaw l5RulesToTypedParser)

lang5example :: Parser (ParExS Word8) (Either String [Int])
lang5example = unTypedParser (l5StateRaw lang5InitState lang5InitState) (SL5List SL5Int)

--  runRules (Eitherificator SL5Either) (stdRules l5RulesToTypedParser) lang5InitState (SL5List SL5Int)
