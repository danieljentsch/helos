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


import Control.Natural ((:~>), unwrapNT)
import Data.Binary.Get (Get, getWord8, isEmpty, runGet)
import Data.Bool (bool)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema

import Helos.Sigon.Schema.String
import Helos.Sigon.Schema.Chunk
import Helos.SigonUtil


data ParExS w s a
  = ParExS
  { parExSNext :: w -> s a
  , parExSSub :: s (s a)
  , parExSFin :: a
  }

-- TODO: Rename (remove dash from name) ?
data ParExSwitch s a
  = ParExSwitch
  { pesSub' :: s (s a)
  , pesFin' :: a
  }

parExSRecMap :: forall w. SchemaRecMap (ParExS w)
parExSRecMap = SchemaRecMap go
  where
    go
      :: forall s s' a.
         (Functor s, Functor s')
      => (s :~> s')
      -> ParExS w s a
      -> ParExS w s' a
    go nt (ParExS next' sub' fin') = ParExS
      (unwrapNT nt . next')
      (unwrapNT nt <$> unwrapNT nt sub')
      fin'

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
data WspLeading
  = SkipLeading
  | SkipOneReadRestLeading
  | SkipOneLeading
  | ReadLeading
  | StopAtLeading
  deriving Eq

data WspTrailing
  = SkipTrailing
  | SkipOneTrailing
  | ReadTrailing
  | StopAtTrailing
  deriving Eq

-- | WSP (White Space Policy)
data WSP = WSP WspLeading WspTrailing (Word8 -> Bool)

data ReadTokenPhase -- todo: rename phases?
  = RtpPreToken -- token not yet entered
  | RtpInToken -- token entered
  | RtpPostToken -- 

data ReadTokenWsPhase
  = RtpwLeading
  | RtpwTrailing

{- | construct a Collector from
      - a token handler
      - a sub collector
      - a result value
     You can think of this as the data for a collector but with the Word8
     handler replaced by a handler for a whole token.
-}
readToken
  :: forall a.
     WSP
     -- ^ white space policy
   -> (LBS.ByteString -> Parser (ParExS Word8) a)
      -- ^ handler for token (might be applied to empty ByteString)
   -> Parser (ParExS Word8) (Parser (ParExS Word8) a)
      -- ^ collector for subterm (if no token (and no empty token) comes first)
   -> a
      -- ^ result in case of end of expression (if no token (and no empty token) comes first)
   -> Parser (ParExS Word8) a
readToken (WSP wspLeading wspTrailing isSep) tailC subC fin = go RtpPreToken RtpwLeading LBS.empty
  where
    go :: ReadTokenPhase -> ReadTokenWsPhase-> LBS.ByteString -> Parser (ParExS Word8) a
    go readTokenPhase readTokenWsPhase revAcc =
      let acc = LBS.reverse revAcc
      in Parser $ ParExS
         (\w ->
            if
              isSep w
            then
              case readTokenPhase of
                RtpPreToken ->
                  case wspLeading of
                    SkipLeading -> go RtpPreToken RtpwLeading LBS.empty
                    skip | skip `elem`
                           [SkipOneReadRestLeading, SkipOneLeading] ->
                           -- ^ this case implies skipping hasn't yet happened,
                           -- because otherwise readTokenPhase would be RtpInToken
                             go RtpInToken RtpwLeading LBS.empty
                    ReadLeading ->
                      go RtpInToken RtpwLeading (LBS.singleton w)
                      -- ^ this case implies no ws has been read
                      -- because otherwise readTokenPhase would be RtpInToken
                    StopAtLeading ->
                      -- ^ this case implies w is first symbol read
                      parExSNext (unParser $ tailC LBS.empty) w
                RtpInToken ->
                  case readTokenWsPhase of
                    RtpwLeading -> case wspLeading of
                      read' | read' `elem`
                              [SkipOneReadRestLeading, ReadLeading] ->
                                go RtpInToken RtpwLeading (LBS.cons w revAcc)
                      SkipOneLeading -> parExSNext (unParser $ tailC LBS.empty) w
                      _ -> error "impossible error"
                      {- ^ remaining alternatives:
                         SkipLeading
                         StopAtLeading
                      -}
                    RtpwTrailing -> case wspTrailing of
                      SkipTrailing -> go RtpPostToken RtpwTrailing revAcc
                      SkipOneTrailing -> tailC acc
                      ReadTrailing -> go RtpPostToken RtpwTrailing (LBS.cons w revAcc)
                      StopAtTrailing ->
                        parExSNext (unParser $ tailC acc) w
                RtpPostToken ->
                  case wspTrailing of
                    SkipTrailing -> go RtpPostToken RtpwTrailing revAcc
                    ReadTrailing -> go RtpPostToken RtpwTrailing (LBS.cons w revAcc)
                    _ -> error "impossible error"
                    {- ^ remaining alternatives:
                       SkipOneTrailing
                       StopAtTrailing
                    -}
            else
              case readTokenPhase of
                RtpPostToken -> parExSNext (unParser $ tailC acc) w
                _ -> go RtpInToken RtpwTrailing (LBS.cons w revAcc)
                {- ^ remaining alternatives:
                   RtpPreToken
                   RtpInToken
                -}
         )
         (case readTokenPhase of
            RtpPreToken -> subC
            _ -> parExSSub (unParser $ tailC acc)
         )
         (case readTokenPhase of
            RtpPreToken -> fin
            _ -> parExSFin (unParser $ tailC acc)
         )
-}
{-
collectArgs
  :: forall a b .
     WSP
  -> (LBS.ByteString -> a)
  -> Parser (ParExS Word8) a
  -> ([a] -> b)
  -> Parser (ParExS Word8) b
collectArgs wsp fromToken subCollector cont = go []
  where
    go :: [a] -> Parser (ParExS Word8) b
    go revAcc = readToken
      wsp
      (\tk -> go (fromToken tk : revAcc))
      (fmap (\a -> go (a:revAcc)) subCollector)
      (cont (reverse revAcc))
-}

{- | construct a ParExS-Parser from
      - a TokenS-Parser as token handler
      - a continuation consuming the token handler "return"-value
      - a default ParExS-Parser for the case that no token can be read
        -- to be honest, in the use cases planned right now,
        -- the default ParExS-Parser's parExSNext field will probably
        -- never be used because if there is a symbol left to read, the
        -- token parser shouldn't have returned no token.
     You can think of this as the data for a collector but with the Word8
     handler replaced by a handler for a whole token.
-}
peTryToken
  :: Parser (ChunkMonoS w) (Maybe a)
  -> (a -> Parser (ParExS w) b)
  -> Parser (ParExS w) b
  -> Parser (ParExS w) b
peTryToken tkPars' cont d = go tkPars'
  where
    go (Parser (ChunkMonoS tkNext tkFin)) = Parser $ ParExS
      (\w -> case tkNext w of
          Left (consume, mA) ->
            let c = if consume
                    then id
                    else flip parExSNext w . unParser
                pa = case mA of
                       Just p -> cont p
                       Nothing -> d
            in c pa
          Right n -> go n
      )
      (parExSSub $ unParser $ maybe d cont tkFin)
      (parExSFin $ unParser $ maybe d cont tkFin)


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

argCol
  :: (Word8 -> Bool)
  -> (LBS.ByteString -> a)
  -> Parser (ParExS Word8) a
  -> ([a] -> b)
  -> Parser (ParExS Word8) b
argCol isDelim tkR subP cll = go []
  where
    go revAcc = peTokenOrSubOrFin
      (\bs -> go (tkR bs : revAcc))
      tkParser
      ((\v -> peSkipLeading isDelim (go (v : revAcc))) <$> subP)
      (cll (reverse revAcc))
    tkParser = cmStringSkipTrailing isDelim sReadString

peSkipLeading :: (w -> Bool) -> Parser (ParExS w) a -> Parser (ParExS w) a
peSkipLeading isDelim pa = (peEmbedChunkMono (cmSkip isDelim ()) (const $ pa))

peReadLiteral
  :: Parser (ParExS Word8) LBS.ByteString
  -> Parser (ParExS Word8) LBS.ByteString
peReadLiteral subP = go LBS.empty
  where
    go acc = Parser $ ParExS
      (\w -> go (acc <> LBS.singleton w))
      (fmap (\subBs -> go (acc <> subBs)) subP)
      acc

peFin :: a -> a -> Parser (ParExS w) a
peFin failRes res = Parser $ ParExS
  (const $ peConst failRes)
  (peConst $ peConst failRes)
  res

peSub
  :: a
  -> (Parser (ParExS w) (Parser (ParExS w) a))
  -> Parser (ParExS w) a
peSub failRes subP = Parser $ ParExS
  (const $ peConst failRes)
  subP
  failRes

peConst :: forall w x. x -> Parser (ParExS w) x
peConst = go
  where
    go :: y -> Parser (ParExS w) y
    go val = Parser $ ParExS
      (const (go val))
      (go (go val))
      val

peEmbedChunkMono
  :: Parser (ChunkMonoS w) b
  -> (b -> Parser (ParExS w) a)
  -> Parser (ParExS w) a
peEmbedChunkMono pa cont = go pa
  where
    go (Parser (ChunkMonoS n f)) = Parser $ ParExS
      (\w -> case n w of
          Left (consume, res) ->
            let c = if consume
                    then id
                    else flip parExSNext w . unParser
            in c (cont res)
          Right p -> go p
      )
      (parExSSub $ unParser $ cont f)
      (parExSFin $ unParser $ cont f)

peEmbedChunkMonoAsFinal
  :: b
  -> Parser (ChunkMonoS w) b
  -> Parser (ParExS w) b
peEmbedChunkMonoAsFinal failRes pa = go pa
  where
    go (Parser (ChunkMonoS n f)) = Parser $ ParExS
      (\w -> case n w of
          Left (consume, res) ->
            if consume
            then (peConst failRes) -- w is left over
            else (peFin failRes res)
          Right p -> go p
      )
      (peConst (peConst failRes))
      f


peEmbedString
  :: forall w a b.
     Parser (StringS w) b
  -> (b -> ParExSwitch (Parser (ParExS w)) a)
  -> Parser (ParExS w) a
peEmbedString stringP cont = go stringP
  where
    go :: Parser (StringS w) b -> Parser (ParExS w) a
    go (Parser (StringS sn sf)) =
      let ParExSwitch sub' fin' = cont sf
      in  Parser $ ParExS
          (\w -> go $ sn w)
          sub'
          fin'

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

