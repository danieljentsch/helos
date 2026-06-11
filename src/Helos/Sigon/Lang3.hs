{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang3 where

import Data.ByteString.Internal (c2w, w2c)
import Data.Char (digitToInt)
import Data.Text (Text)
import Data.Function (fix)
import Data.Maybe (catMaybes)
import Data.Word (Word8)
import Data.Proxy (Proxy(..))

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.Text as Text

import Helos.Sigon
import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx
import Helos.Sigon.Schema.String


----------------------
-- Typing for Lang3 --
----------------------

data SL3Type a where
  SL3ByteString :: SL3Type LBS.ByteString
  SL3Int :: SL3Type Int
  SL3Ints :: SL3Type [Int]
  SSomeLang3Evaluator :: SL3Type (SomeLang3Evaluator L3RuleSet)
--  SGeneric :: SL3Type a
--  SStateMod :: SL3Type (RdLangState -> RdLangState)

instance Show a => Show (SL3Type a) where
  show SL3ByteString = "SL3ByteString"
  show SL3Int = "SL3Int"
  show SL3Ints = "SL3Ints"
  show SSomeLang3Evaluator = "SSomeLang3Evaluator"

data Lang3Evaluator st resType where
  Lang3Evaluator
    :: (st -> Parser (ParExS Word8) resType)
    -> Lang3Evaluator st resType

data SomeLang3Evaluator st where
  SomeLang3Evaluator
     :: SL3Type resType
     -> Lang3Evaluator st resType
     -> SomeLang3Evaluator st

matchLang3Evaluator
  :: forall st a.
     SL3Type a
  -> SomeLang3Evaluator st
  -> Maybe (Lang3Evaluator st a)
matchLang3Evaluator SL3ByteString (SomeLang3Evaluator SL3ByteString evl) =
  Just evl
matchLang3Evaluator SL3Int (SomeLang3Evaluator SL3Int evl) =
  Just evl
matchLang3Evaluator SL3Ints (SomeLang3Evaluator SL3Ints evl) =
  Just evl
matchLang3Evaluator SSomeLang3Evaluator (SomeLang3Evaluator SSomeLang3Evaluator evl) =
  Just evl
-- matchLang3Evaluator SGeneric (SomeLang3Evaluator SGeneric evl) =
--   Just evl
matchLang3Evaluator _ _ = Nothing

matchLang3Rules
  :: SL3Type a
  -> [LangRule (SomeLang3Evaluator st)]
  -> [LangRule (Lang3Evaluator st a)]
matchLang3Rules = filterRules . matchLang3Evaluator

data L3RuleSet = L3RuleSet [LangRule (SomeLang3Evaluator L3RuleSet)]

l3RunRules
  :: L3RuleSet
  -> SL3Type a
  -> Parser (ParExS Word8) a
l3RunRules (L3RuleSet rls) stype = peEmbedChunkMono
  (compileLangRules (matchLang3Rules stype rls))
  (\case
      Right (Lang3Evaluator psf) -> psf (L3RuleSet rls)
      Left ermsg -> error ermsg
  )

readInts
  :: (forall a. st -> SL3Type a -> Parser (ParExS Word8) a)
  -> st
  -> Parser (ParExS Word8) [Int]
readInts fromState state = go []
  where
    go revAcc = Helos.Sigon.Schema.ParEx.peTokenOrSubOrFin
      (\case
          Just i -> go $ i:revAcc
          Nothing -> error "expected int or end of expression")
      (cmSkipTrailing isWS readIntChunkMono)
      (fmap (\i -> peSkipLeading isWS (go $ i:revAcc)) $ fromState state SL3Int)
      (reverse revAcc)

{-
  readEvaluator
    :: (forall a. st -> SL3Type a -> Parser (ParExS Word8) a)
    -> st
    -> Parser (ParExS Word8) [SomeLang3Evaluator L3RuleSet]
  readEvaluator fromState state = go
-}

eval :: forall a. SL3Type a -> L3RuleSet -> Parser (ParExS Word8) a
eval SL3Ints ruleSet = go
  where
    go = peSub
      (\(SomeLang3Evaluator SL3Ints (Lang3Evaluator ev)) ->  peSkipLeading
          isWS
          (peSub (\res -> peSkipLeading isWS (peFin res)) (ev ruleSet))
      )
      (l3RunRules ruleSet SSomeLang3Evaluator)
  

readInts' :: L3RuleSet -> Parser (ParExS Word8) [Int]
readInts' = readInts l3RunRules

{-
  readEvaluator' :: L3RuleSet -> Parser (ParExS Word8) (SomeLang3Evaluator L3RuleSet)
  readEvaluator' = readEvaluator l3RunRules
-}

stdRules :: L3RuleSet
stdRules
  = L3RuleSet
  [ LangRule (LBSUTF8.fromString "~") LrtPrefixSkip (SomeLang3Evaluator SL3Ints (Lang3Evaluator readInts'))
  , LangRule (LBSUTF8.fromString "+") LrtPrefixSkip (SomeLang3Evaluator SL3Int (Lang3Evaluator $ fmap sum . readInts'))
  , LangRule (LBSUTF8.fromString "*") LrtPrefixSkip (SomeLang3Evaluator SL3Int (Lang3Evaluator $ fmap product . readInts'))
  , LangRule (LBSUTF8.fromString "readInts") LrtDelim (SomeLang3Evaluator SSomeLang3Evaluator (Lang3Evaluator $ const $ peFin $ SomeLang3Evaluator SL3Ints (Lang3Evaluator readInts')))
  , LangRule (LBSUTF8.fromString "apply") LrtDelim (SomeLang3Evaluator SL3Ints (Lang3Evaluator $ eval SL3Ints))
  ]

lang3example :: Parser (ParExS Word8) [Int]
lang3example = l3RunRules stdRules SL3Ints
