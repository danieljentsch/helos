{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}

{-| ATTENTION!

  This module is volatile, not well documented and contains code co-evolving
  with applications of it, the latter necessitating quick and easy availability
  of it which is solved by publishing it in the helos repository.

  Please do not expect this to fulfill any standards, nor see it as
  reflecting the code publishing or documentation standards of the author.

  Author:   Daniel Jentsch
  License:  See License file in the helos repository root directory
  URL:      <https://github.com/danieljentsch/helos>
-}
module Helos.Sigon where

import Data.Binary.Get (Get, getWord8, isEmpty, runGet)
import Data.Bool (bool)
import Data.Word (Word8)
import Data.ByteString.Internal (c2w)

import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.ByteString.Lazy as LBS

-- general definitions
type RestrictedParser interface r = forall m. interface m -> m r

-- parsing interfaces & interface transformers
data W8I m = W8I { unW8I :: forall a. (Word8 -> RestrictedParser W8I a) -> a -> m a }

data PExI m
  = PExI
  { unPExI
    :: forall a.
       (Word8 -> RestrictedParser PExI a)
    -> (RestrictedParser PExI (RestrictedParser PExI a))
    -> a
    -> m a
  }

lp, rp :: Word8
lp = c2w $ fst ('(',')')
rp = c2w $ snd ('(',')')

enParen :: LBS.ByteString -> LBS.ByteString
enParen a = LBS.singleton lp <> a <> LBS.singleton rp

enParen' :: String -> String -> LBS.ByteString -> LBS.ByteString
enParen' l r m = LBSUTF8.fromString l <> m <> LBSUTF8.fromString r

stdGetPExI :: PExI Get
stdGetPExI = let
    go :: forall a.
         (Word8 -> RestrictedParser PExI a)
      -> (RestrictedParser PExI (RestrictedParser PExI a))
      -> a
      -> Get a
    go next sub val =
      isEmpty >>= bool
        (getWord8 >>= \w ->
          if w == lp then
              sub (PExI go) >>= \postParser -> postParser (PExI go)
            else if w == rp then
              return val
            else
              next w (PExI go)
        )
        (return val)
  in PExI go

data Collector a
  = Collector
  { collectorNext :: (Word8 -> Collector a)
  , collectorSub :: (Collector (Collector a))
  , collectorFin :: a
  }

instance Functor Collector where
  fmap f (Collector cNext cSub cFin) =
    Collector (fmap f . cNext) (fmap (fmap f) cSub) (f cFin)

collect :: forall a. Collector a -> RestrictedParser PExI a
collect = let
  go :: forall a'. Collector a' -> RestrictedParser PExI a'
  go (Collector cNext cSub cFin) pExS = unPExI
    pExS
    (\w -> go (cNext w))
    (go (fmap go cSub))
    cFin
  in
    go

argCol
  :: forall a b.
     (Word8 -> Bool)
  -> (LBS.ByteString -> a)
  -> Collector a
  -> ([a] -> b)
  -> Collector b
argCol isSep tokenR subC cont = let
  collectSlice :: [a] -> Collector b
  collectSlice acc = sc
    isSep
    (\(w, re) -> collectSlice (tokenR (LBS.cons w re):acc))
    (fmap (\a -> collectSlice (a:acc)) subC)
    (cont (reverse acc))
  in
    collectSlice []

cnc
  :: forall a b.
     Monoid a
  => (LBS.ByteString -> a)
  -> Collector a
  -> (a -> b)
  -> Collector b
cnc chunkR subC = let
    go :: (a -> b) -> Collector b
    go cont = sc
      (const False)
      (\(w,r) -> go (\later -> cont (chunkR (LBS.cons w r) <> later)))
      (fmap (\subRes -> go (\later -> cont (subRes <> later))) subC)
      (cont mempty)
  in
    go

{- | construct a Collector from
      - a token handler
      - a sub collector
      - a result value
     You can think of this as the data for a collector but with the Word8
     handler replaced by a handler for a whole token.
-}
sc :: forall a.
      (Word8 -> Bool)
      -- ^ predicate indicating if a Word8 is a seperator
   -> ((Word8, LBS.ByteString) -> Collector a)
      -- ^ handler for non-empty token (split in first Word8 and rest)
   -> Collector (Collector a)
      -- ^ collector for subterm (if no token comes first)
   -> a
      -- ^ result in case of end of expression (if no token comes first)
   -> Collector a
sc isSep tailC subC fin = let
    go = Collector
      (\w ->
         if isSep w then go
         else collect' w LBS.empty)
      subC
      fin
    collect' :: Word8 -> LBS.ByteString -> Collector a
    collect' first restAcc = let
        end :: (Word8, LBS.ByteString)
        end = (first, LBS.reverse restAcc)
      in
        Collector
          (\w ->
             if isSep w then
               tailC end
             else
               collect' first (LBS.cons w restAcc))
          (collectorSub (tailC end))
          (collectorFin (tailC end))
  in
    go

ddHelper :: (RestrictedParser PExI LBS.ByteString) -> String -> IO ()
ddHelper pa s = putStrLn $ LBSUTF8.toString $ runGet (pa stdGetPExI) (LBSUTF8.fromString s)

shHelper :: Show a => (RestrictedParser PExI a) -> String -> IO ()
shHelper pa s = putStrLn $ show $ runGet (pa stdGetPExI) (LBSUTF8.fromString s)

isWS :: Word8 -> Bool
isWS a
  | a == c2w ' '  = True
  | a == c2w '\t'  = True
  | a == c2w '\n'  = True
  | otherwise     = False

stdsubstrate :: W8I Get
stdsubstrate = W8I $ \next finish -> (isEmpty >>= bool (getWord8 >>= \w -> next w stdsubstrate) (return finish))

runStd :: RestrictedParser W8I a -> LBS.ByteString -> a
runStd parser = runGet $ parser stdsubstrate

