{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Schema.ParEx where


import Data.Binary.Get (Get, getWord8, isEmpty, runGet)
import Data.Bool (bool)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema
import Helos.SigonUtil


data ParExS w s a
  = ParExS
  { parExSNext :: w -> s a
  , parExSSub :: s (s a)
  , parExSFin :: a
  }

data ParExSwitch s a
  = ParExSwitch
  { pesSub' :: s (s a)
  , pesFin' :: a
  }


instance Functor s => Functor (ParExS w s) where
  fmap f (ParExS next' sub' fin') =
    ParExS (fmap f . next') (fmap (fmap f) sub') (f fin')

diagonalParExS :: Parser (ParExS w) (POperator (ParExS w))
diagonalParExS = go (POperator id)
  where
    go :: POperator (ParExS w) -> Parser (ParExS w) (POperator (ParExS w))
    go acc = Parser $ ParExS
      (\w -> go $ (POperator $ flip parExSNext w . unParser) `oConcat` acc)
      ((\inner ->
          go $
          (POperator $
            parExSFin . unParser . unPOperator inner . parExSSub . unParser)
          `oConcat`
          acc
       ) <$> go (POperator id)
      )
      acc

data PeRecord w = PeRecord (forall a. Parser (ParExS w) a -> a)

peRecord
  :: forall w.
     Parser (ParExS w) (PeRecord w)
peRecord = cont <$> diagonalParExS
  where
    cont
      :: POperator (ParExS w)
      -> PeRecord w
--      -> (Identity (forall a. Parser (ParExS w) a -> a))
    cont op = PeRecord $ go op
    go :: forall a. POperator (ParExS w) -> Parser (ParExS w) a -> a
    go op fp = parExSFin $ unParser $ unPOperator op fp


substParExS
  :: forall w.
     Eq w
  => w
  -> Parser (ParExS w) (POperator (ParExS w) -> POperator (ParExS w))
substParExS placeHolder = go (const $ POperator id)
  where
    go
      :: (POperator (ParExS w) -> POperator (ParExS w))
      -> Parser (ParExS w) (POperator (ParExS w) -> POperator (ParExS w))
    go acc = Parser $ ParExS 
      (\w -> if w == placeHolder
             then go $ \substitute -> substitute `oConcat` acc substitute
             else go $ \substitute ->
                         (POperator $ flip parExSNext w . unParser)
                         `oConcat` acc substitute
      )
      ((\inner ->
          go $
          (\substitute ->
             (POperator $
               parExSFin . unParser
               . unPOperator (inner substitute)
               . parExSSub . unParser
             ) `oConcat`
             acc substitute)
       ) <$> go (const $ POperator id)
      )
      acc

lambdaTest
  :: Word8
  -> Parser (ParExS Word8) a
  -> Parser (ParExS Word8) a
  -> Parser (ParExS Word8) a
lambdaTest lambdaSym finalParser prevParser = Parser $ ParExS
  (parExSNext (unParser prevParser))
  (let parser' = parExSSub $ unParser prevParser
    in Parser $ ParExS
       (parExSNext (unParser parser'))
       (let parser'' = parExSSub $ unParser parser'
        in Parser $ ParExS
           (\w -> if w == lambdaSym
                  then Parser $ ParExS
                       (\bw ->
                          (\substitutor ->
                             (\substitute ->
                                 unPOperator
                                 (substitutor substitute)
                                 finalParser)
                             <$> diagonalParExS)
                          <$> substParExS bw)
                       (error "expect placeholder symbol, \
                              \found subexpression")
                       (error "expect placeholder symbol, \
                              \found end of (sub-)expression")
                  else parExSNext (unParser parser'') w
           )
           (parExSSub (unParser parser''))
           (parExSFin (unParser parser''))
       )
       (parExSFin (unParser parser'))
  )
  (parExSFin $ unParser prevParser)

-----------------------------------------------------------------------------
----- substrates ------------------------------------------------------------
-----------------------------------------------------------------------------

stdGetParExSubstrate :: Substrate (ParExS Word8) Get
stdGetParExSubstrate = Substrate go
  where
    go :: forall a. Parser (ParExS Word8) a -> Get a
    go (Parser (ParExS next' sub' fin')) =
      isEmpty >>= bool
        (getWord8 >>= \w ->
          if w == lp then
              go sub' >>= go
          else if w == rp then
              return fin'
          else
              go (next' w)
        )
        (return fin')

runStdGetParEx :: Parser (ParExS Word8) a -> LBS.ByteString -> a
runStdGetParEx = runGet . unSubstrate stdGetParExSubstrate

-----------------------------------------------------------------------------
----- parsers ---------------------------------------------------------------
-----------------------------------------------------------------------------

canonicalParExBSParser
  :: (LBS.ByteString -> LBS.ByteString)
  -> Parser (ParExS Word8) LBS.ByteString
canonicalParExBSParser enParenP = go id
  where
    go :: forall a. (LBS.ByteString -> a) -> Parser (ParExS Word8) a
    go cont = Parser $
      ParExS
      (\w -> go (cont . LBS.cons w))
      (go (\innerBS -> (go (cont . (enParenP innerBS <>)))))
      (cont LBS.empty)

{-
peTokenOrSubOrFin
  :: (b -> Parser (ParExS w) a)
  -> Parser (ChunkMonoS w) b
  -> Parser (ParExS w) (Parser (ParExS w) a)
  -> a
  -> Parser (ParExS w) a
peTokenOrSubOrFin cont tkParser subParser fin = Parser $ ParExS
    (\w -> parExSNext (unParser (peEmbedChunkMono tkParser cont)) w)
    subParser
    fin
-}

peFin :: a -> a -> Parser (ParExS w) a
peFin failRes res = Parser $ ParExS
  (const $ peConst failRes)
  (peConst $ peConst failRes)
  res

peConst :: forall w x. x -> Parser (ParExS w) x
peConst = go
  where
    go :: y -> Parser (ParExS w) y
    go val = Parser $ ParExS
      (const (go val))
      (go (go val))
      val

-----------------------------------------------------------------------------
----- parser operators ------------------------------------------------------
-----------------------------------------------------------------------------

recursiveApply :: forall w. POperator (ParExS w) -> POperator (ParExS w)
recursiveApply (POperator f) = POperator go
  where
    go :: forall a. Parser (ParExS w) a -> Parser (ParExS w) a
    go (Parser (ParExS next' sub' fin')) = f $ Parser $ ParExS
      (\w -> go (next' w))
      (go <$> (go sub'))
      fin'

