{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Helos.Sigon.Schema.String where

import Data.Char (digitToInt)
import Data.ByteString.Internal (w2c)
import Data.Kind (Type)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema
import Helos.SigonUtil


data StringS w (pc :: Type -> Type) p a
  = StringS
  { stringSNext :: w -> p a
  , stringSFin :: a
  }

instance (Functor p, Functor pc) => Functor (StringS w pc p) where
  fmap f (StringS next' fin') = StringS
    (fmap f . next')
    (f fin')

{-
instance Schema (StringS w) where
  schemaRecMap f pf (StringS n' f') = StringS (pf . n') (f f')
  schemaFin (StringS _ f') = f'
  schemaX f pf (StringS n' f') = StringS
    (\w -> pf (n' w) (Identity $ \(StringS n'' _) -> n'' w))
    (f f')
-}

sConst :: x -> Ps (StringS w) x
sConst val = go
  where
    go = Ps $ StringS (const go) val

sFin
  :: forall w x. x -> x -> Ps (StringS w) x
sFin failRes res = Ps $ StringS
      (const $ sConst failRes)
      res

spFin :: Ps (StringS w) a -> a
spFin = stringSFin . unPs

sParsePair :: Ps (StringS w) a -> Ps (StringS w) b -> Ps (StringS w) (a, b)
sParsePair = go
  where
    go :: Ps (StringS w) r -> Ps (StringS w) s -> Ps (StringS w) (r, s)
    go (Ps (StringS nA fA)) (Ps (StringS nB fB)) = Ps $ StringS
      (\w -> go (nA w) (nB w))
      (fA, fB)

sRefl :: Ps (StringS w) (POperator (StringS w))
sRefl = go (POperator id)
  where
    go :: POperator (StringS w) -> Ps (StringS w) (POperator (StringS w))
    go acc = Ps $ StringS
      (\w -> go $ (POperator $ flip stringSNext w . unPs) `oConcat` acc)
      acc

-- Note: Consider: make the following generic, make *parsePair, *refl, *const
--       Scheme methods; maybe parsePair more general with Traversable?
-- TODO check anticipated performance issues
sTry
  :: forall w a b.
     LapPs (StringS w) (Either a b)
  -> LapPs (StringS w) (Either a b)
sTry tryP' = LapPs $ \(trycnt :: Either a b -> Ps (StringS w) r) ->
  let
    mainP :: Ps (StringS w) (Either a r)
    mainP = unLapPs
      tryP'
      (\case
          Left a -> sConst (Left a)
          Right b -> Right <$> trycnt (Right b)
      )
    altP :: Ps (StringS w) (a -> r)
    altP = (\(POperator op) -> (\a -> spFin $ op $ trycnt $ Left a)) <$> sRefl
  in
    (\case (Left a, f) -> f a; (Right r, _) -> r) <$> (sParsePair mainP altP)

-------------
-- Parsers --
-------------

aux_sReadInt
  :: Bool
  -> Int
  -> Bool
  -> Bool
  -> (Int -> Int -> Int)
  -> Ps (StringS Word8) (Either String Int)
aux_sReadInt = go
  where
    go allowNeg acc haveDigit haveSign op = Ps $ StringS
      (\w -> case w2c w of
          n | n `elem` ['0', '1' .. '9'] ->
                go
                allowNeg
                ((acc * 10) `op` (fromIntegral (digitToInt n)))
                True
                haveSign
                op
          '-' | haveDigit == False && haveSign == False && allowNeg ->
                  go allowNeg 0 False True (-)
          _ -> sConst (Left "expected digit")
      )
      (if haveDigit then Right acc else Left "expected Int")

sReadInt :: Ps (StringS Word8) (Either String Int)
sReadInt = aux_sReadInt True 0 False False (+)

-- TODO: uses PosInt constructor (which it shouldn't)
sReadPosInt :: Ps (StringS Word8) (Either String PosInt)
sReadPosInt = fmap PosInt <$> aux_sReadInt False 0 False False (+)

sReadCertainChars
  :: (Word8 -> Bool)
  -> Ps (StringS Word8) (Either String LBS.ByteString)
sReadCertainChars isValidChar = go LBS.empty
  where
    go revAcc = Ps $ StringS
      (\w -> if isValidChar w
             then go (LBS.cons w revAcc)
             else sConst (Left "found invalid character")
      )
      (Right $ LBS.reverse revAcc)

sSkipSyms :: forall w a. (w -> Bool) -> a -> LapPs (StringS w) a
sSkipSyms isSkippable res = LapPs go
  where
    go :: forall r. (a -> Ps (StringS w) r) -> Ps (StringS w) r
    go acont = Ps $ StringS
      (\w ->
           if isSkippable w
           then go acont
           else stringSNext (unPs $ acont res) w
      )
      (stringSFin $ unPs $ acont res)

sReadDelimSkipTrailing
  :: (w -> Bool)
  -> Ps (StringS w) r
  -> LapPs (StringS w) r
sReadDelimSkipTrailing isDelim = go
  where
    go (Ps (StringS n' f')) =
      LapPs $ \bscnt -> Ps $ StringS
        (\w -> if isDelim w
          then (unLapPs (sSkipSyms isDelim f') bscnt)
          else (unLapPs (go (n' w)) bscnt)
        )
        (stringSFin $ unPs $ bscnt f')

sReadString :: Ps (StringS Word8) LBS.ByteString
sReadString = go LBS.empty
  where
    go :: LBS.ByteString -> Ps (StringS Word8) LBS.ByteString
    go revAcc = Ps $ StringS
      (\w -> go (LBS.cons w revAcc))
      (LBS.reverse revAcc)

sReadStringLapPs :: LapPs (StringS Word8) LBS.ByteString
sReadStringLapPs =
  LapPs $ \bscnt -> (\bs -> stringSFin $ unPs $ bscnt bs) <$> sReadString

readIdempWS :: (Word8 -> Bool) -> Ps (StringS Word8) LBS.ByteString
readIdempWS isDelim = go False LBS.empty
  where
    go :: Bool -> LBS.ByteString -> Ps (StringS Word8) LBS.ByteString
    go lastWasWS revAcc = Ps $ StringS
      (\w -> if isDelim w
             then go True (if lastWasWS then revAcc else LBS.cons w revAcc)
             else go False (LBS.cons w revAcc)
      )
      (LBS.reverse revAcc)

slappMatchString :: LBS.ByteString -> LapPs (StringS Word8) Bool
slappMatchString str' = LapPs $ \cnt ->
  let
    go str =
      case LBS.uncons str of
        Just (s, rs) -> Ps $ StringS
          (\w -> if w == s
                 then go rs
                 else stringSNext (unPs (cnt False)) w
          )
          (stringSFin $ unPs $ cnt False)
        Nothing -> cnt True
  in
    go str'

slappMatchStringDelim
  :: (Word8 -> Bool)
  -> LBS.ByteString
  -> LapPs (StringS Word8) Bool
slappMatchStringDelim isDelim str' = LapPs $ \cnt ->
  let
    go str =
      case LBS.uncons str of
        Just (s, rs) -> Ps $ StringS
          (\w -> if w == s
             then go rs
             else stringSNext (unPs (cnt False)) w
          )
          (stringSFin $ unPs $ cnt False)
        Nothing -> Ps $ StringS
          (\w -> stringSNext (unPs $ cnt (isDelim w)) w)
          (stringSFin $ unPs $ cnt True)
   in
    go str'

sLapPs2Ps :: a -> LapPs (StringS w) a -> Ps (StringS w) a
sLapPs2Ps failRes (LapPs pa) = pa (\a -> sFin failRes a)
