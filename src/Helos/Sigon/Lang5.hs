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

module Helos.Sigon.Lang5 where

import Data.Maybe (mapMaybe)
import Data.Kind (Type)
import Data.Text (Text)
import Data.Type.Equality (TestEquality(..), (:~:)(..))
import Data.Word (Word8)

import qualified Data.Text as Text
import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx

--------------------------
--  types & boilerplate --
--------------------------

data SL5Type (st :: Type) (a :: k) where
  SL5ByteString :: SL5Type st LBS.ByteString
  SL5Text :: SL5Type st Text
  SL5Int :: SL5Type st Int
  SL5PosInt :: SL5Type st PosInt
  SL5ParExPOperator :: SL5Type st (POperator (ParExS Word8))
  SL5Either :: forall st a. SL5Type st a -> SL5Type st (Either String a)
  SL5Maybe :: forall st a. SL5Type st a -> SL5Type st (Maybe a)
  SL5List :: forall st a. SL5Type st a -> SL5Type st [a]
  SL5ParExP :: forall st a. SL5Type st a -> SL5Type st (Parser (ParExS Word8) a)
  SL5PolyListParExPFromState :: forall st. SL5Type st (TaggedParExPFromState st [])
  SL5StringP :: forall st a. SL5Type st a -> SL5Type st (Parser (StringS Word8) a)
  SL5ChunkMonoP :: forall st a. SL5Type st a -> SL5Type st (Parser (ChunkMonoS Word8) a)
  SL5FromState :: forall st a. SL5Type st a -> SL5Type st (st -> a)
  SL5PolyMorph :: forall st f. SL5Type st f -> SL5Type st (Poly f)

instance Show (SL5Type st a) where
  show SL5ByteString = "'ByteString"
  show SL5Text = "'Text"
  show SL5Int = "'Int"
  show SL5PosInt = "'PosInt"
  show (SL5List x) = "[" ++ show x ++ "]"
  show (SL5PolyMorph x) = "(Poly " ++ show x ++ ")"
  show SL5PolyListParExPFromState = "PolyListParExPFromState"
  show _ = "~noshow~"

instance Show (Dyn (SL5Type st)) where
  show (Dyn tr _) = "(Dyn ; " ++ show tr ++ ")"

instance TestEquality (SL5Type st) where
  testEquality SL5ByteString SL5ByteString = Just Refl
  testEquality SL5Text SL5Text = Just Refl
  testEquality SL5Int SL5Int = Just Refl
  testEquality SL5PosInt SL5PosInt = Just Refl
  testEquality SL5ParExPOperator SL5ParExPOperator = Just Refl
--  testEquality SSomeLangEvaluator SSomeLangEvaluator = Just Refl
  testEquality (SL5Either x) (SL5Either y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5Maybe x) (SL5Maybe y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5List x) (SL5List y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5ParExP x) (SL5ParExP y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality SL5PolyListParExPFromState SL5PolyListParExPFromState =
    Just Refl
  testEquality (SL5StringP x) (SL5StringP y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5ChunkMonoP x) (SL5ChunkMonoP y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5FromState x) (SL5FromState y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality (SL5PolyMorph x) (SL5PolyMorph y) =
    case testEquality x y of
      Just Refl -> Just Refl
      Nothing -> Nothing
  testEquality _ _ = Nothing


data ParExPFromState st a
  = ParExPFromState (st -> Parser (ParExS Word8) (Either String a))

data TaggedParExPFromState st f a
  = TaggedParExPFromState
    (SL5Type st a -> st -> Parser (ParExS Word8) (Either String (f a)))

data RecSort
  = RtRestP
  | RtOpP
  | RtCP
  deriving (Eq, Show)

type Recs st = [(RecSort, Dyn (SL5Type st))]

filterRecs :: (RecSort -> Bool) -> SL5Type st a -> Recs st -> [a]
filterRecs selector typeRA = mapMaybe proce
  where
    proce (recSort, dyn) =
      if selector recSort
      then matchDyn typeRA dyn
      else Nothing

-- NOTE: "from state"
recsToTypedParser
  :: forall st.
     (RecSort -> Bool)
  -> Recs st
  -> st
  -> TypedParser (SL5Type st) (ParExS Word8)
recsToTypedParser selector recs st = TypedParser g
  where
    g :: forall a. SL5Type st a -> Parser (ParExS Word8) (Either String a)
    g typeR =
      let typeRMono = SL5FromState $ SL5ParExP $ SL5Either typeR
          recsMono = filterRecs selector typeRMono recs
          others :: [st -> Parser (ParExS Word8) (Either String a)]
          others = case typeR of
            (SL5List typeLER) -> let
              typeRPoly = SL5PolyMorph $ SL5PolyListParExPFromState
              recsPoly = map
                (\(Poly fsp) -> let (TaggedParExPFromState fsp') = fsp
                                in fsp' typeLER)
                (filterRecs selector typeRPoly recs)
              in recsPoly
            _ -> []
          recsRelevant = recsMono ++ others
      in case recsRelevant of
           p:_ -> p st
           _   -> peConst $ Left $
                    "no parser found for this type (" ++ show typeR ++ ")"

recsToOpTypedParser
  :: forall st.
     (RecSort -> Bool)
  -> Recs st
  -> st
  -> TypedParser (SL5Type st) (ParExS Word8)
recsToOpTypedParser selector recs st = TypedParser g
  where
    g :: forall a. SL5Type st a -> Parser (ParExS Word8) (Either String a)
    g typeR =
      let
        typeR' = SL5FromState $
          SL5ChunkMonoP $ SL5Either $ SL5ParExP $ SL5Either typeR
        mergedCmP = cmMerge id failPeP $ map ($ st) relevantRecords
        relevantRecords = filterRecs selector typeR' recs
        failPeP = \emsg -> peConst $ Left $
          "no chunk parser matched for this type ("
          ++ show typeR
          ++ "): "
          ++ emsg
      in
        peEmbedChunkMono mergedCmP id

recsToCPTypedParser
  :: forall st.
     (RecSort -> Bool)
  -> Recs st
  -> st
  -> TypedParser (SL5Type st) (ChunkMonoS Word8)
recsToCPTypedParser selector recs st = TypedParser g
  where
    g :: forall a. SL5Type st a
      -> Parser (ChunkMonoS Word8) (Either String a)
    g typeR =
      let
        typeR' = SL5FromState $ SL5ChunkMonoP $ SL5Either typeR
        relevantRecords = filterRecs selector typeR' recs
        failRes = \emsg -> Left $
          "no chunk parser found for this type: " ++ emsg
        maybeValid = \case Left emsg -> Left emsg; Right a -> Right (Right a)
      in
        cmMerge maybeValid failRes $ map ($ st) relevantRecords

eitherToMaybe :: Either a b -> Maybe b
eitherToMaybe (Left _) = Nothing
eitherToMaybe (Right b) = Just b

data Lang5State = Lang5State { l5StateRecs :: Recs Lang5State }

getOpP :: Lang5State -> TypedParser (SL5Type Lang5State) (ParExS Word8)
getOpP st =  recsToOpTypedParser (==RtOpP) (l5StateRecs st) st

getRestP :: Lang5State -> TypedParser (SL5Type Lang5State) (ParExS Word8)
getRestP st = recsToTypedParser (==RtRestP) (l5StateRecs st) st

getCp :: Lang5State -> TypedParser (SL5Type Lang5State) (ChunkMonoS Word8)
getCp st = recsToCPTypedParser (==RtCP) (l5StateRecs st) st

-------------
--         --
-------------

-- "PPS" - post paren (white-)space is skipped
readListPPSS
  :: TypedParser (SL5Type st) (ChunkMonoS Word8)
  -> TypedParser (SL5Type st) (ParExS Word8)
  -> SL5Type st a
  -> Parser (ParExS Word8) (Either String [a])
readListPPSS (TypedParser chunktp) (TypedParser subtp) typeR = go []
  where
    go revAcc = peTokenOrSubOrFin'
      (fmap (\v -> go $ v:revAcc) <$> chunktp typeR)
      (fmap (\v -> peSkipLeading isWS $ go $ v:revAcc) <$> subtp typeR)
      (Right $ reverse revAcc)

readOne
  :: forall st a.
     TypedParser (SL5Type st) (ChunkMonoS Word8)
  -> TypedParser (SL5Type st) (ParExS Word8)
  -> SL5Type st a
  -> Parser (ParExS Word8) (Either String a)
readOne (TypedParser chunktp) (TypedParser subtp) typeR =
  peTokenOrSubOrFin'
    (fmap (peFin (Left emsg) . Right) <$> chunktp typeR)
    (fmap (peSkipLeading isWS . peFin (Left emsg) . Right) <$> (subtp typeR))
    (Left $ "expected " ++ show typeR ++ ".")
  where emsg = "expected end of expression"

data SigList st = SigList [Type]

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
      let use
            :: PosInt
            -> Parser (ParExS Word8) (Either String (Int, PosInt))
          use i = peFin (Left "expected end of expresion") $
            Right (firstInt, i)
      in
        Helos.Sigon.Lang.peTokenOrSubOrFin'
        (fmap (\i -> use i) <$> cmStringSkipTrailing isWS sReadPosInt)
        (fmap (\i -> peSkipLeading isWS $ use i) <$> tp SL5PosInt)
        (Left "expected positive integer")

readTwo
  :: forall st a.
     TypedParser (SL5Type st) (ChunkMonoS Word8)
  -> TypedParser (SL5Type st) (ParExS Word8)
  -> SL5Type st a
  -> Parser (ParExS Word8) (Either String (a, a))
readTwo (TypedParser chunktp) (TypedParser subtp) typeR =
  rOne (\i -> rOne (\j -> peFin (Left "expected end of expression") (Right (i, j))))
  where
    rOne cont = peTokenOrSubOrFin'
      (fmap cont <$> chunktp typeR)
      (fmap (peSkipLeading isWS . cont) <$> subtp typeR)
      (Left $ "expected " ++ show typeR)


peReadLiteral'
  :: Parser (ParExS Word8) (Either String Text)
  -> Parser (ParExS Word8) (Either String Text)
peReadLiteral' subP = go mempty LBS.empty
  where
    go
      :: Text
      -> LBS.ByteString
      -> Parser (ParExS Word8) (Either String Text)
    go blockAcc revAcc =
      let totalAcc =
            blockAcc <> (Text.pack $ LBSUTF8.toString $ LBS.reverse revAcc)
          cont (Left emsg) = peConst (Left emsg)
          cont (Right txt) = go (totalAcc <> txt) LBS.empty
      in Parser $ ParExS -- todo make more efficient
         (\w -> go blockAcc (LBS.cons w revAcc))
         (cont <$> subP)
         (Right $ totalAcc)

readText'
  :: TypedParser (SL5Type st) (ParExS Word8)
  -> Parser (ParExS Word8) (Either String Text)
readText' (TypedParser tp) = peReadLiteral' (tp SL5Text)


pS
  :: forall typeW st schema a.
     (st -> TypedParser typeW schema)
  -> typeW a
  -> (st -> Parser schema (Either String a))
pS tpFromSt typeR st =
  unTypedParser (tpFromSt st) typeR


stdOpP
  :: forall st.
     (st -> TypedParser (SL5Type st) (ParExS Word8))
  -> (st -> TypedParser (SL5Type st) (ParExS Word8))
  -> (st -> TypedParser (SL5Type st) (ChunkMonoS Word8))
  -> [Dyn (SL5Type st)]
stdOpP opP restP cP
  = [ mkOpPRec "$" LrtPrefix SL5Int (\st -> peEmbedChunkMonoAsFinal (Left "Expected Chunk to fill expression") $ pS cP SL5Int st)
    , mkOpPRec "$" LrtPrefix SL5Text (\st -> peEmbedChunkMonoAsFinal (Left "Expected Chunk to fill expression") $ pS cP SL5Text st)
    , mkOpPRec "~" LrtPrefixSkip (SL5List SL5Int) (pS restP (SL5List SL5Int))
    , mkOpPRec "~" LrtPrefixSkip (SL5List SL5PosInt) (pS restP (SL5List SL5PosInt))
    , mkOpPRec "~" LrtPrefix SL5Text (pS restP (SL5Text))
    , mkOpPRec "/" LrtPrefixSkip SL5Int (fmap (fmap divideTwoInts) . readSesquiInts . opP)
    , mkOpPRec "+" LrtPrefixSkip SL5Int (fmap (fmap sum) . pS restP (SL5List SL5Int))
    , mkOpPRec "+" LrtPrefixSkip SL5PosInt (fmap (fmap sumPosInts) . pS restP (SL5List SL5PosInt))
    , mkOpPRec "-" LrtPrefixSkip SL5Int (\st -> fmap (uncurry (-)) <$> readTwo (cP st) (opP st) SL5Int)
    , mkOpPRec "*" LrtPrefixSkip SL5Int (fmap (fmap product) . pS restP (SL5List SL5Int))
    , mkOpPRec "'" LrtPrefix SL5ParExPOperator (const $ Right <$> diagonalParExS)
    , mkOpPRec "'" LrtPrefix SL5Text (const $ Right . Text.pack . LBSUTF8.toString <$> peReadLiteral (let a = enParen <$> peReadLiteral a in a))
    , mkOpPRec "si" LrtDelim SL5Text (\st -> fmap (Text.pack . show) <$> readOne (cP st) (opP st) SL5Int)
    , mkOpPRec ":" LrtPrefix SL5Text (fmap (fmap (\t -> "(" <> t <> ")")) . pS restP SL5Text)
    ]

mkOpPRec
  :: forall st a.
     String
  -> LrType
  -> SL5Type st a
  -> (st -> Parser (ParExS Word8) (Either String a))
  -> Dyn (SL5Type st)
mkOpPRec str lrt typeR restParser = Dyn typeR' parserFromState
  where
    typeR' = SL5FromState
      (SL5ChunkMonoP $ SL5Either $ SL5ParExP $ SL5Either typeR)
    parserFromState st = mkOpParser (restParser st)
    mkOpParser pa = cont pa <$> matcher (LBSUTF8.fromString str)
    cont pa matched =
      if matched
      then Right (restMod pa)
      else Left ("String \"" ++ str ++ "\"not matched")
      -- TODO: should i really expose the 'str' via error message?
    matcher = case lrt of
                LrtPrefix -> cmMatchString
                LrtPrefixSkip -> cmMatchString
                LrtDelim -> cmMatchDelimString isWS
    restMod = case lrt of
                LrtPrefix -> id
                LrtPrefixSkip -> peSkipLeading isWS
                LrtDelim -> peSkipLeading isWS

stdRecs :: Recs Lang5State
stdRecs = cP ++ restP ++ map (RtOpP,) (stdOpP getOpP getRestP getCp)
  where
    restP =
      [ (RtRestP, Dyn (SL5PolyMorph $ SL5PolyListParExPFromState) (Poly (TaggedParExPFromState (\typeR st -> readListPPSS (getCp st) (getOpP st) typeR))))
      , (RtRestP, Dyn (SL5FromState $ SL5ParExP $ SL5Either SL5Text) (readText' . getOpP))
      ]
    cP =
      [ (RtCP, Dyn (SL5FromState $ SL5ChunkMonoP $ SL5Either SL5Int) (const $ cmStringSkipTrailing isWS sReadInt))
      , (RtCP, Dyn (SL5FromState $ SL5ChunkMonoP $ SL5Either SL5Text) (const $ Right . Text.pack . LBSUTF8.toString <$> cmStringSkipTrailing isWS sReadString)) -- TODO: toString might fail?  Check other places, too
      ]

mkRestRec
  :: SL5Type st a
  -> (st -> Parser (ParExS Word8) (Either String a))
  -> Dyn (SL5Type st)
mkRestRec typeR parserFromState =
  Dyn (SL5FromState $ SL5ParExP $ SL5Either typeR) parserFromState

lang5InitState :: Lang5State
lang5InitState = Lang5State stdRecs

lang5example :: Parser (ParExS Word8) (Either String Text)
lang5example = unTypedParser (getRestP lang5InitState) SL5Text

