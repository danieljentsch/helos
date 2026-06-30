{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Helos.Sigon.Schema.String where

import Data.Char (digitToInt)
import Data.ByteString.Internal (w2c)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema


data StringS w s a
  = StringS
  { stringSNext :: w -> s a
  , stringSFin :: a
  }

instance Functor s => Functor (StringS w s) where
  fmap f (StringS next' fin') = StringS
    (fmap f . next')
    (f fin')

readInt :: Parser (StringS Word8) (Maybe Int)
readInt = go 0 False
  where
    go :: Int -> Bool -> Parser (StringS Word8) (Maybe Int)
    go acc valid = Parser $ StringS
      (\w -> case w2c w of
          n | n `elem` ['0', '1' .. '9'] ->
                go (acc * 10 + fromIntegral (digitToInt n)) True
          _ -> error "expected digit"
      )
      (if valid then Just acc else Nothing)

isOpSym :: Word8 -> Bool
isOpSym w = case w2c w of
  c | c `elem` ['*', '+', '-', '/', '.', '_', '|', ':', ';', '\\'] -> True
  _ -> False

readOp :: Parser (StringS Word8) LBS.ByteString
readOp = go LBS.empty
  where
    go :: LBS.ByteString -> Parser (StringS Word8) LBS.ByteString
    go revAcc = Parser $ StringS
      (\w -> if isOpSym w
             then go (LBS.cons w revAcc)
             else error "expected digit"
      )
      (LBS.reverse revAcc)

readString :: Parser (StringS Word8) LBS.ByteString
readString = go LBS.empty
  where
    go :: LBS.ByteString -> Parser (StringS Word8) LBS.ByteString
    go revAcc = Parser $ StringS
      (\w -> go (LBS.cons w revAcc))
      (LBS.reverse revAcc)

readIdempWS :: (Word8 -> Bool) -> Parser (StringS Word8) LBS.ByteString
readIdempWS isDelim = go False LBS.empty
  where
    go :: Bool -> LBS.ByteString -> Parser (StringS Word8) LBS.ByteString
    go lastWasWS revAcc = Parser $ StringS
      (\w -> if isDelim w
             then go True (if lastWasWS then revAcc else LBS.cons w revAcc)
             else go False (LBS.cons w revAcc)
      )
      (LBS.reverse revAcc)
