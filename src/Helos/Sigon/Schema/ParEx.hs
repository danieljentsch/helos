{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Schema.ParEx where

-- import Control.Monad (join)
-- import Control.Monad.Identity (Identity(..))
import Data.Binary.Get (Get, getWord8, isEmpty {-, runGet-})
import Data.Bool (bool)
-- import Data.Function (fix)
-- import Data.Maybe (fromJust)
import Data.Word (Word8)

-- import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.ByteString.Lazy as LBS
-- import qualified Data.Text as Text
-- import qualified Data.Text.Encoding

import Helos.Sigon.Schema

import Helos.Sigon.Schema.Token
import Helos.SigonUtil

data ParExS w s a
  = ParExS
  { parExSNext :: w -> s a
  , parExSSub :: s (s a)
  , parExSFin :: a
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

lambdaTest :: Word8 -> Parser (ParExS Word8) a -> Parser (ParExS Word8) a -> Parser (ParExS Word8) a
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
                             (\substitute -> unPOperator (substitutor substitute) finalParser)
                             <$> diagonalParExS)
                          <$> substParExS bw)
                       (error "expect placeholder symbol, found subexpression")
                       (error "expect placeholder symbol, found end of (sub-)expression")
                  else parExSNext (unParser parser'') w
           )
           (parExSSub (unParser parser''))
           (parExSFin (unParser parser''))
       )
       (parExSFin (unParser parser'))
  )
  (parExSFin $ unParser prevParser)

shiftW8 :: Parser (ParExS Word8) a -> Parser (ParExS Word8) a
shiftW8 prevParser = Parser $ ParExS
  (parExSNext (unParser prevParser) . (+1))
  (parExSSub $ unParser prevParser)
  (parExSFin $ unParser prevParser)


{-
reco :: Parser schema (SSubstrate schema Identity)
reco = go id
  where
    go = Parser $
      ParExS
      (\w -> go SSubstrate $ flip parExSNext w)
      (_)
      (SSubstrate $ return . parExSFin)
-}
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
tryToken
  :: Parser (TokenS w) a
  -> (a -> Parser (ParExS w) b)
  -> Parser (ParExS w) b
  -> Parser (ParExS w) b
tryToken tkPars' cont d = go tkPars'
  where
    go tkPars = Parser $ ParExS
      (\w -> case tokenSNext (unParser tkPars) w of
          Left (consume, mA) ->
            let pa = case mA of
                       Just p -> cont p
                       Nothing -> d
                pa' = if consume
                      then pa'
                      else parExSNext (unParser $ pa) w
            in pa'
          Right n -> go n
      )
      (parExSSub $ unParser $ maybe d cont (tokenSFin $ unParser tkPars))
      (parExSFin $ unParser $ maybe d cont (tokenSFin $ unParser tkPars))

data Rule' r mode
  = Rule'
  { ruleNext' :: mode -> Bool -> Parser (TokenS Word8) (mode, r -> r)
  , ruleSub'  :: mode -> (mode, r -> (mode, r -> r))
  , ruleEnd'  :: mode -> r
  }

data Rule r s mode
  = Rule
  { ruleInitState :: s
  , ruleNext :: mode -> s -> Bool -> Parser (TokenS Word8) (mode, s)
  , ruleSub  :: mode -> s -> (mode, r -> (mode, s))
  , ruleEnd  :: mode -> s -> r
  }


errorParser :: Parser (ParExS w) a
errorParser = Parser $ ParExS (error "") (error "") (error "")

parseByRule'
  :: forall r mode.
     Rule' r mode
  -> Bool
  -> mode
  -> Parser (ParExS Word8) r
parseByRule' (Rule' rNext rSub rEnd) = go id
  where
    go :: (r -> r) -> Bool -> mode -> Parser (ParExS Word8) r
    go rcont firstInParEx mode = tryToken
      (rNext mode firstInParEx) -- Parser (TokenS w) (mode, Schnax r)
      (\(mode', pass) ->
          go (rcont . pass) False mode'
      )
      (let (mode', subCont) = rSub mode
       in Parser $ ParExS
          (error "This situation should not occur. #1")
          ((\res ->
              let (mode'', pass'') = subCont res
              in go (rcont . pass'') False mode''
           ) <$> go id True mode'
          )
          (rcont (rEnd mode))
      )
--    cont :: (mode, Schnax r) -> Parser (ParExS Word8) r
--    cont (mode, schnax) = fmap (rcont . Just) (go False mode)

parseByRule
  :: forall r s mode.
     Rule r s mode
  -> Bool
  -> mode
  -> s
  -> Parser (ParExS Word8) r
parseByRule (Rule rInit rNext rSub rEnd) = go
  where
    go :: Bool -> mode -> s -> Parser (ParExS Word8) r
    go firstInParEx mode state = tryToken
      (rNext mode state firstInParEx) -- Parser (TokenS w) (mode, Schnax r)
      (\(mode', state') ->
          go False mode' state'
      )
      (let (_ , subCont) = rSub mode state
       in Parser $ ParExS
          (error "This situation should not occur. #1")
          ((\res ->
              let (mode'', state'') = subCont res
              in go False mode'' state''
           ) <$> go True mode rInit
          )
          (rEnd mode state)
      )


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

