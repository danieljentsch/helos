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
  SL4Ints :: SL4Type st [Int]
  SSomeLangEvaluator :: SL4Type st (SomeLangEvaluator (SL4Type st) st)
  SL4Either :: forall st a. SL4Type st a -> SL4Type st (Either String a)
--  SGeneric :: SL4Type st a
--  SStateMod :: SL4Type (RdLangState -> RdLangState)

instance TestEquality (SL4Type st) where
  testEquality SL4ByteString SL4ByteString = Just Refl
  testEquality SL4Int SL4Int = Just Refl
  testEquality SL4Ints SL4Ints = Just Refl
  testEquality SSomeLangEvaluator SSomeLangEvaluator = Just Refl
  testEquality (SL4Either x) (SL4Either y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing

instance Show a => Show (SL4Type st a) where
  show SL4ByteString = "SL4ByteString"
  show SL4Int = "SL4Int"
  show SL4Ints = "SL4Ints"
  show SSomeLangEvaluator = "SSomeLangEvaluator"


data Lang4State = Lang4State (RuleSet (SL4Type Lang4State) Lang4State)

lang4Core :: Lang4State -> TypedParser (SL4Type Lang4State) (ParExS Word8)
lang4Core st@(Lang4State rlset)
  = TypedParser $ (\typeR ->  runRules (Eitherificator SL4Either) rlset st typeR)

-------------
--         --
-------------

tilt :: forall w a e. e -> Parser (ParExS w) (Either e a)
tilt emsg = constParExP (Left emsg)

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
    [ mkRule "~" LrtPrefixSkip (SL4Either SL4Ints) (readInts . rulesInter)
  , mkRule "+" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight sum) . readInts . rulesInter)
  , mkRule "*" LrtPrefixSkip (SL4Either SL4Int) (fmap (mapRight product) . readInts . rulesInter)
  , mkRule
      "readInts"
      LrtDelim
      (SL4Either SSomeLangEvaluator)
      (const $ peFin $ Right $
        SomeLangEvaluator (SL4Either SL4Ints) (LangEvaluator $ readInts . rulesInter))
 -- , mkRule "apply" LrtDelim SL4Ints (eval' SL4Ints)
  ]

lang4InitState :: Lang4State
lang4InitState = Lang4State (stdRules lang4Core)

lang4example :: Parser (ParExS Word8) (Either String [Int])
lang4example = runRules (Eitherificator SL4Either) (stdRules lang4Core) lang4InitState SL4Ints
