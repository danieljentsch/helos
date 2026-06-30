{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Helos.Sigon.Schema.Chunk where

import Data.Either.Combinators (mapBoth)

import Helos.Sigon.Schema

data ChunkS w s a
  = ChunkS
  { chunkSNext :: w -> Either (Bool, a) (s a)
  -- ^ bool is: consume last symbol?
  , chunkSFin :: a
  }

-- for defining Applicative and Monad instance for (Parser (ChunkS w))
modChunkSP
  :: forall a b w.
     (a -> Parser (ChunkS w) b)
  -> Parser (ChunkS w) a
  -> Parser (ChunkS w) b
modChunkSP n = go
  where
    go :: Parser (ChunkS w) a -> Parser (ChunkS w) b
    go (Parser (ChunkS next fin)) = Parser $ ChunkS
      (\w -> case next w of
               Left (consume, a) ->
                 if   consume
                 then Right $ n a
                 else chunkSNext (unParser $ n a) w
               Right p -> Right $ go p
      )
      (chunkSFin $ unParser $ n fin)


instance Functor s => Functor (ChunkS w s) where
  fmap f (ChunkS next fin) =
    ChunkS (mapBoth (\(b, a) -> (b, f a)) (fmap f) . next) (f fin)

instance Applicative (Parser (ChunkS w)) where
  pure a = Parser $ ChunkS
    (const $ Left (False, a))
    a
  (<*>) f a =
    (modChunkSP (\fv -> fmap fv a) f)

instance Monad (Parser (ChunkS w)) where
  return = pure
  (>>=) a f = modChunkSP f a

skipSyms :: forall w. (w -> Bool) -> Maybe Int -> Parser (ChunkS w) Bool
skipSyms pred mLimit = case mLimit of
  Nothing -> go' False
  Just number -> 
    if number < 0
    then error "expected positive number argument"
    else go False number
  where
    go' :: Bool -> Parser (ChunkS w) Bool
    go' haveSkipped = Parser $ ChunkS
      (\w -> if pred w
             then Right (go' True)
             else Left (False, haveSkipped)
      )
      haveSkipped
    go :: Bool -> Int -> Parser (ChunkS w) Bool
    go haveSkipped 0 = Parser $ ChunkS (const $ Left (False, haveSkipped)) haveSkipped
    go haveSkipped 1 = Parser $ ChunkS
      (\w -> if pred w
             then Left (True, True)
             else Left (False, haveSkipped))
      haveSkipped
    go haveSkipped remaining = Parser $ ChunkS
      (\w -> if pred w
             then Right $ go True (remaining - 1)
             else Left (False, haveSkipped)
      )
      haveSkipped

readSyms :: forall w a. (w -> a -> a) -> (w -> Bool) -> Maybe Int -> a -> Parser (ChunkS w) a
readSyms collect pred mLimit init = case mLimit of
  Nothing -> go' init
  Just number -> 
    if number < 0
    then error "expected positive number argument"
    else go init number
  where
    go' :: a -> Parser (ChunkS w) a
    go' acc = Parser $ ChunkS
      (\w -> if pred w
             then Right $ go' (collect w acc)
             else Left (False, acc)
      )
      acc
    go :: a -> Int -> Parser (ChunkS w) a
    go acc 0         = Parser $ ChunkS (const $ Left (False, acc)) acc
    go acc 1         = Parser $ ChunkS
      (\w -> if pred w
             then Left (True, collect w acc)
             else Left (False, acc))
      acc
    go acc remaining = Parser $ ChunkS
      (\w -> if pred w
             then Right $ go (collect w acc) (remaining - 1)
             else Left (False, acc)
      )
      acc
