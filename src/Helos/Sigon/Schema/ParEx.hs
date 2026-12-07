{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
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
import Helos.Sigon.Schema.String
import Helos.SigonUtil


data ParExS w pc p a
  = ParExS
  { parExSNext :: w -> p a
  , parExSSub :: pc (p a)
  , parExSFin :: a
  }

data ParExSwitch pc p a
  = ParExSwitch
  { pesSub :: pc (p a)
  , pesFin :: a
  }

peSuspend :: (b -> Ps (ParExS w) a) -> Ps (ParExS w) (b -> a)
peSuspend cont = fmap (\(PeRecord runP) -> \b -> runP (cont b)) peRecord

peRefl :: Ps (ParExS w) (POperator (ParExS w))
peRefl = go (POperator id)
  where
    go :: POperator (ParExS w) -> Ps (ParExS w) (POperator (ParExS w))
    go acc = Ps $ ParExS
      (\w -> go $ (POperator $ flip parExSNext w . unPs) `oConcat` acc)
      ((\inner ->
          go $
          (POperator $
            parExSFin . unPs . unPOperator inner . parExSSub . unPs)
          `oConcat`
          acc
       ) <$> go (POperator id)
      )
      acc

{-
instance Schema (ParExS w) where
  schemaRecMap f pf (ParExS n' s' f') = ParExS (pf . n') (pf <$> s') (f f')
  schemaFin (ParExS _ _ f') = f'
  schemaX f pf (ParExS n' s' f') = ParExS
    (\w -> pf (n' w) (Identity $ \(ParExS n'' _ _) -> n'' w))
    ((\(PeRecord rc) -> pf (rc s') (Identity $ \(ParExS _ s'' _) -> rc s''))
      <$> peRecord)
    (f f')
-}

pepNext :: w -> Ps (ParExS w) a -> Ps (ParExS w) a
pepNext = \w b -> parExSNext (unPs b) w

pepSub :: Ps (ParExS w) a -> Ps (ParExS w) (Ps (ParExS w) a)
pepSub = parExSSub . unPs

pepFin :: Ps (ParExS w) a -> a
pepFin = parExSFin . unPs

pelapNext :: w -> LapPs (ParExS w) a -> LapPs (ParExS w) a
pelapNext w (LapPs pa) = LapPs $ \cnt -> pepNext w (pa cnt)

pelapSub'
  :: LapPs (ParExS w) r
  -> (r -> Ps (ParExS w) a)
  -> Ps (ParExS w) (Ps (ParExS w) a)
pelapSub' (LapPs pa) cnt = pepSub (pa cnt)

pelapFin' :: LapPs (ParExS w) r -> (r -> Ps (ParExS w) a) -> a
pelapFin' (LapPs pa) cnt = parExSFin $ unPs $ pa cnt

instance (Functor s, Functor sc) => Functor (ParExS w sc s) where
  fmap f (ParExS next' sub' fin') =
    ParExS (fmap f . next') (fmap (fmap f) sub') (f fin')

peParsePair :: Ps (ParExS w) a -> Ps (ParExS w) b -> Ps (ParExS w) (a, b)
peParsePair = go
  where
    go :: Ps (ParExS w) r -> Ps (ParExS w) s -> Ps (ParExS w) (r, s)
    go (Ps (ParExS nA sA fA)) (Ps (ParExS nB sB fB)) = Ps $ ParExS
      (\w -> go (nA w) (nB w))
      (uncurry go <$> go sA sB)
      (fA, fB)

-- TODO check anticipated performance issues
peTry
  :: forall w a b.
     LapPs (ParExS w) (Either a b)
  -> LapPs (ParExS w) (Either a b)
peTry tryP' = LapPs $ \(trycnt :: Either a b -> Ps (ParExS w) r) -> 
  let
    mainP :: Ps (ParExS w) (Either a r)
    mainP = unLapPs
      tryP'
      (\case
          Left a -> peConst (Left a)
          Right b -> Right <$> trycnt (Right b)
      )
    altP :: Ps (ParExS w) (a -> r)
    altP =
      (\(POperator op) -> (\a -> pepFin $ op $ trycnt $ Left a)) <$> peRefl
  in
    (\case (Left a, f) -> f a; (Right r, _) -> r)
    <$> (peParsePair mainP altP)

diagonalParExS :: Ps (ParExS w) (POperator (ParExS w))
diagonalParExS = go (POperator id)
  where
    go :: POperator (ParExS w) -> Ps (ParExS w) (POperator (ParExS w))
    go acc = Ps $ ParExS
      (\w -> go $ (POperator $ flip parExSNext w . unPs) `oConcat` acc)
      ((\inner ->
          go $
          (POperator $
            parExSFin . unPs . unPOperator inner . parExSSub . unPs)
          `oConcat`
          acc
       ) <$> go (POperator id)
      )
      acc

data PeRecord w = PeRecord (forall a. Ps (ParExS w) a -> a)

peRecord
  :: forall w.
     Ps (ParExS w) (PeRecord w)
peRecord = cont <$> diagonalParExS
  where
    cont
      :: POperator (ParExS w)
      -> PeRecord w
    cont op = PeRecord $ go op
    go :: forall a. POperator (ParExS w) -> Ps (ParExS w) a -> a
    go op fp = parExSFin $ unPs $ unPOperator op fp


substParExS
  :: forall w.
     Eq w
  => w
  -> Ps (ParExS w) (POperator (ParExS w) -> POperator (ParExS w))
substParExS placeHolder = go (const $ POperator id)
  where
    go
      :: (POperator (ParExS w) -> POperator (ParExS w))
      -> Ps (ParExS w) (POperator (ParExS w) -> POperator (ParExS w))
    go acc = Ps $ ParExS 
      (\w -> if w == placeHolder
             then go $ \substitute -> substitute `oConcat` acc substitute
             else go $ \substitute ->
                         (POperator $ flip parExSNext w . unPs)
                         `oConcat` acc substitute
      )
      ((\inner ->
          go $
          (\substitute ->
             (POperator $
               parExSFin . unPs
               . unPOperator (inner substitute)
               . parExSSub . unPs
             ) `oConcat`
             acc substitute)
       ) <$> go (const $ POperator id)
      )
      acc

lambdaTest
  :: Word8
  -> Ps (ParExS Word8) a
  -> Ps (ParExS Word8) a
  -> Ps (ParExS Word8) a
lambdaTest lambdaSym finalPs prevPs = Ps $ ParExS
  (parExSNext (unPs prevPs))
  (let parser' = parExSSub $ unPs prevPs
    in Ps $ ParExS
       (parExSNext (unPs parser'))
       (let parser'' = parExSSub $ unPs parser'
        in Ps $ ParExS
           (\w -> if w == lambdaSym
                  then Ps $ ParExS
                       (\bw ->
                          (\substitutor ->
                             (\substitute ->
                                 unPOperator
                                 (substitutor substitute)
                                 finalPs)
                             <$> diagonalParExS)
                          <$> substParExS bw)
                       (error "expect placeholder symbol, \
                              \found subexpression")
                       (error "expect placeholder symbol, \
                              \found end of (sub-)expression")
                  else parExSNext (unPs parser'') w
           )
           (parExSSub (unPs parser''))
           (parExSFin (unPs parser''))
       )
       (parExSFin (unPs parser'))
  )
  (parExSFin $ unPs prevPs)

-----------------------------------------------------------------------------
----- substrates ------------------------------------------------------------
-----------------------------------------------------------------------------

stdGetParExSubstrate :: Substrate (ParExS Word8) Get
stdGetParExSubstrate = Substrate go
  where
    go :: forall a. Ps (ParExS Word8) a -> Get a
    go (Ps (ParExS next' sub' fin')) =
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

runStdGetParEx :: Ps (ParExS Word8) a -> LBS.ByteString -> a
runStdGetParEx = runGet . unSubstrate stdGetParExSubstrate

-----------------------------------------------------------------------------
----- parsers ---------------------------------------------------------------
-----------------------------------------------------------------------------

canonicalParExBSPs
  :: (LBS.ByteString -> LBS.ByteString)
  -> Ps (ParExS Word8) LBS.ByteString
canonicalParExBSPs enParenP = go id
  where
    go :: forall a. (LBS.ByteString -> a) -> Ps (ParExS Word8) a
    go cont = Ps $
      ParExS
      (\w -> go (cont . LBS.cons w))
      (go (\innerBS -> (go (cont . (enParenP innerBS <>)))))
      (cont LBS.empty)

peTokenOrSubOrFin
  :: forall w a.
     LapPs (StringS w) a
  -> Ps (ParExS w) a
  -> a
  -> LapPs (ParExS w) a
peTokenOrSubOrFin tkLapPs subPs fin =
  LapPs $ \acnt -> Ps $ ParExS
      (\w -> pepNext w $ unLapPs (peEmbedStringLapPs tkLapPs) acnt)
      (acnt <$> subPs)
      (pepFin $ acnt fin)

peSkipLeading :: (w -> Bool) -> Ps (ParExS w) a -> Ps (ParExS w) a
peSkipLeading isDelim pa =
  compJoin $ peEmbedStringLapPs $ sSkipSyms isDelim pa

peTokenOrSubOrFinDelim
  :: forall w a.
     (w -> Bool)
  -> Ps (StringS w) a
  -> Ps (ParExS w) a
  -> a
  -> LapPs (ParExS w) a
peTokenOrSubOrFinDelim isDelim tkP sP f =
  LapPs $ \acnt -> Ps $ ParExS
      (\w -> pepNext w $
        unLapPs
         (peEmbedStringLapPs (sReadDelimSkipTrailing isDelim tkP))
         acnt
      )
      (peSkipLeading isDelim . acnt <$> sP)
      (pepFin $ acnt f)

peTokenOrSubOrFinDelimPs
  :: forall w r.
     (w -> Bool)
  -> Ps (StringS w) (Ps (ParExS w) r)
  -> Ps (ParExS w) (Ps (ParExS w) r)
  -> r
  -> Ps (ParExS w) r
peTokenOrSubOrFinDelimPs isDelim tkP sP f =
  Ps $ ParExS
      (\w -> pepNext w $
        unLapPs
         (peEmbedStringLapPs (sReadDelimSkipTrailing isDelim tkP))
         id
      )
      (peSkipLeading isDelim <$> sP)
      f



pelappSkipTrailing :: (w -> Bool) -> LapPs (ParExS w) a -> LapPs (ParExS w) a
pelappSkipTrailing isDelim pa = pa >>= peEmbedStringLapPs . sSkipSyms isDelim

peFin :: a -> a -> Ps (ParExS w) a
peFin failRes res = Ps $ ParExS
  (const $ peConst failRes)
  (peConst $ peConst failRes)
  res

peConst :: forall w x. x -> Ps (ParExS w) x
peConst = go
  where
    go :: y -> Ps (ParExS w) y
    go val = Ps $ ParExS
      (const (go val))
      (go (go val))
      val

s2peEmbed
  :: Ps (StringS w) (ParExSwitch (Ps (ParExS w)) (Ps (ParExS w)) a)
  -> Ps (ParExS w) a
s2peEmbed = go
  where
    go :: Ps (StringS w) (ParExSwitch (Ps (ParExS w)) (Ps (ParExS w)) a)
       -> Ps (ParExS w) a
    go (Ps (StringS n' f')) = Ps $ ParExS
      (\w -> go (n' w))
      (pesSub f')
      (pesFin f')

pe2sLift
  :: Ps (ParExS w) a
  -> Ps (StringS w) (ParExSwitch (Ps (ParExS w)) (Ps (ParExS w)) a)
pe2sLift = go
  where
    go :: Ps (ParExS w) a
       -> Ps (StringS w) (ParExSwitch (Ps (ParExS w)) (Ps (ParExS w)) a)
    go (Ps (ParExS n' s' f')) = Ps $ StringS
      (\w -> go $ n' w)
      (ParExSwitch s' f')

peEmbedStringLapPs
  :: forall w r.
     LapPs (StringS w) r
  -> LapPs (ParExS w) r
peEmbedStringLapPs (LapPs spa) =
  LapPs $ \rpecnt -> s2peEmbed $ spa $ pe2sLift . rpecnt

peEmbedStringPs
  :: forall w r.
     r
  -> Ps (StringS w) r
  -> Ps (ParExS w) r
peEmbedStringPs fail spa =
  s2peEmbed ((\a -> ParExSwitch (peConst $ peConst fail) a ) <$> spa)

peReadDelimToken
  :: (w -> Bool)
  -> Ps (StringS w) r
  -> LapPs (ParExS w) r
peReadDelimToken isDelim =
  peEmbedStringLapPs . sReadDelimSkipTrailing isDelim
-----------------------------------------------------------------------------
----- parser operators ------------------------------------------------------
-----------------------------------------------------------------------------

recursiveApply :: forall w. POperator (ParExS w) -> POperator (ParExS w)
recursiveApply (POperator f) = POperator go
  where
    go :: forall a. Ps (ParExS w) a -> Ps (ParExS w) a
    go (Ps (ParExS next' sub' fin')) = f $ Ps $ ParExS
      (\w -> go (next' w))
      (go <$> (go sub'))
      fin'

