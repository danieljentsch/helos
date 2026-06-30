{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Helos.Sigon.Schema.Token where

import Data.Either.Combinators (mapBoth)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema
import Helos.Sigon.Schema.Chunk

data TokenS w s a
  = TokenS
  { tokenSNext :: w -> Either (Bool, Maybe a) (s a)
  -- ^ bool is: consume last symbol?
  , tokenSFin :: Maybe a
  }

instance Functor s => Functor (TokenS w s) where
  fmap f (TokenS next' fin') =
    TokenS (mapBoth (\(b, a) -> (b, f <$> a)) (fmap f) . next') (f <$> fin')


-- combine :: Parser (TokenS w) -> Parser (TokenS w) -> Parser (TokenS w)
-- combine 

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

data ReadTokenTokenState
  = RttsHave
  | RttsNot


tokenParser
  :: forall a.
     WSP
     -- ^ white space policy
   -> (LBS.ByteString -> a)
      -- ^ handler for token (might be applied to empty ByteString)
   -> Parser (TokenS Word8) a
tokenParser (WSP wspLeading wspTrailing isSep) tokenCont = go chunkParser
  where
    (skipLeadingN, readLeadingN) = case wspLeading of
      SkipLeading            -> (Nothing, Just 0)
      SkipOneReadRestLeading -> (Just 1,  Nothing)
      SkipOneLeading         -> (Just 1,  Just 0)
      ReadLeading            -> (Just 0,  Nothing)
      StopAtLeading          -> (Just 0,  Just 0)
    (readTrailingN, skipTrailingN) = case wspTrailing of
      SkipTrailing           -> (Just 0, Nothing)
      SkipOneTrailing        -> (Just 0, Just 1)
      ReadTrailing           -> (Nothing, {- dummy: -} Just 0)
      StopAtTrailing         -> (Just 0, Just 0)
    chunkParser = do -- Parser (ChunkS Word8)
      _                  <- skipSyms isSep skipLeadingN
      recPreWSRev        <- readSyms LBS.cons isSep readLeadingN LBS.empty
      recPreWSAndCoreRev <- readSyms LBS.cons (not . isSep) Nothing recPreWSRev
      tokenRev           <- readSyms LBS.cons isSep readTrailingN recPreWSAndCoreRev
      skippedPost        <- skipSyms isSep skipTrailingN
      if (not $ LBS.null tokenRev) || skippedPost
        then (return . Just . tokenCont . LBS.reverse) tokenRev
        else return Nothing
    go :: Parser (ChunkS Word8) (Maybe a) -> Parser (TokenS Word8) a
    go (Parser (ChunkS chNext chFin)) = Parser $ TokenS
      (\w -> case chNext w of
          Left (consume, a) -> Left (consume, a)
          Right n -> Right $ go n
      )
      chFin


{-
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
   -> (LBS.ByteString -> a)
      -- ^ handler for token (might be applied to empty ByteString)
   -> a
      -- ^ result in case of end of expression (if no token (and no empty token) comes first)
   -> Parser (TokenS Word8) a
readToken (WSP wspLeading wspTrailing isSep) tokenCont fin = go RtpPreToken RtpwLeading RttsNot LBS.empty
  where
    go :: ReadTokenPhase -> ReadTokenWsPhase -> ReadTokenTokenState -> LBS.ByteString -> Parser (TokenS Word8) a
    go readTokenPhase readTokenWsPhase readTokenTokenState revAcc =
      let acc = LBS.reverse revAcc
      in Parser $ TokenS
         (\w ->
            if
              isSep w
            then
              case readTokenPhase of
                RtpPreToken ->
                  case wspLeading of
                    SkipLeading -> Right $ go RtpPreToken RtpwLeading RttsNot LBS.empty
                    skip | skip `elem`
                           [SkipOneReadRestLeading, SkipOneLeading] ->
                           -- ^ this case implies skipping hasn't yet happened,
                           -- because otherwise readTokenPhase would be RtpInToken
                             Right $ go RtpInToken RtpwLeading RttsNot LBS.empty
                    ReadLeading ->
                      Right $ go RtpInToken RtpwLeading RttsHave (LBS.singleton w)
                      -- ^ this case implies no ws has been read
                      -- because otherwise readTokenPhase would be RtpInToken
                    StopAtLeading ->
                      -- ^ this case implies w is first symbol read
                       Left (False, tokenCont LBS.empty) -- Todo
                RtpInToken ->
                  case readTokenWsPhase of
                    RtpwLeading -> case wspLeading of
                      read' | read' `elem`
                              [SkipOneReadRestLeading, ReadLeading] ->
                                Right $ go RtpInToken RtpwLeading RttsHave (LBS.cons w revAcc)
                      SkipOneLeading -> Left (False, tokenCont LBS.empty) -- Todo
                      _ -> error "impossible error"
                      {- ^ remaining alternatives:
                         SkipLeading
                         StopAtLeading
                      -}
                    RtpwTrailing -> case wspTrailing of
                      SkipTrailing -> Right $ go RtpPostToken RtpwTrailing RttsHave revAcc
                      SkipOneTrailing -> Left (True, Just (tokenCont acc))
                      ReadTrailing -> Right $ go RtpPostToken RtpwTrailing RttsHave (LBS.cons w revAcc)
                      StopAtTrailing -> Left (False, Just (tokenCont acc))
                RtpPostToken ->
                  case wspTrailing of
                    SkipTrailing -> Right $ go RtpPostToken RtpwTrailing RttsHave revAcc
                    ReadTrailing -> Right $ go RtpPostToken RtpwTrailing RttsHave (LBS.cons w revAcc)
                    _ -> error "impossible error"
                    {- ^ remaining alternatives:
                       SkipOneTrailing
                       StopAtTrailing
                    -}
            else
              case readTokenPhase of
                RtpPostToken -> Left (False, Just (tokenCont acc))
                _ -> Right $ go RtpInToken RtpwTrailing RttsHave (LBS.cons w revAcc)
                {- ^ remaining alternatives:
                   RtpPreToken
                   RtpInToken
                -}
         )
         (case readTokenPhase of
            RtpPreToken -> Nothing
            _ -> Just (tokenCont acc)
         )
-}
