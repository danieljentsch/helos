{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

module Helos.Sigon.Schema.Chunk where

import Data.Char (digitToInt)
import Data.ByteString.Internal (w2c)

import Data.Either.Combinators (mapBoth, mapRight)
import Data.Function (fix)
import Data.Maybe (catMaybes)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy as LBS

import Helos.Sigon.Schema
import Helos.Sigon.Schema.String
import Helos.SigonUtil


data ChunkS w t s a
  = ChunkS
  { chunkSNext' :: w -> Either (Bool, a) (s a)
  -- ^ bool is: consume last symbol?
  , chunkSFin' :: t
  }

data ChunkMonoS w s a
  = ChunkMonoS
  { chunkMonoSNext :: w -> Either (Bool, a) (s a)
  -- ^ bool is: consume last symbol?
  , chunkMonoSFin :: a
  }

toChunkMonoP :: Parser (ChunkS w a) a -> Parser (ChunkMonoS w) a
toChunkMonoP = fix $ \f (Parser (ChunkS next' fin')) ->
      Parser $ ChunkMonoS (mapRight f . next') fin'

cmSkip :: (w -> Bool) -> a -> Parser (ChunkMonoS w) a
cmSkip isDelim res = go
  where
    go = Parser $ ChunkMonoS
      (\w -> if isDelim w
             then Right go
             else Left (False, res))
      res

cmSkipTrailing :: forall a w. (w -> Bool) -> Parser (ChunkMonoS w) a -> Parser (ChunkMonoS w) a
cmSkipTrailing isDelim = go
  where
    go :: Parser (ChunkMonoS w) a -> Parser (ChunkMonoS w) a
    go (Parser (ChunkMonoS restNext restFin)) = Parser $ ChunkMonoS
      (\w -> if isDelim w
             then Right (cmSkip isDelim restFin)
             else mapRight go (restNext w))
      restFin

cmStringSkipTrailing
  :: forall a w.
     (w -> Bool)
  -> Parser (StringS w) a
  -> Parser (ChunkMonoS w) a
cmStringSkipTrailing isDelim = go
  where
    go :: Parser (StringS w) a -> Parser (ChunkMonoS w) a
    go (Parser (StringS n f)) = Parser $ ChunkMonoS
      (\w -> if isDelim w
             then Right (cmSkip isDelim f)
             else Right (go (n w)))
      f

stringToChunk
  :: forall w a.
     Parser (StringS w) a
  -> Parser (ChunkMonoS w) a
stringToChunk = go
  where
    go :: Parser (StringS w) a -> Parser (ChunkMonoS w) a
    go (Parser (StringS next' fin')) = Parser $ ChunkMonoS
      (\w -> Right $ go $ next' w)
      fin'

{-
-- DO I STILL NEED THIS?
mapChunkS :: (a -> b) -> (s a -> s b) -> (t -> t') -> ChunkS w t s a -> ChunkS w t' s b
mapChunkS f sf tf (ChunkS cnext' cfin') = ChunkS
  (mapBoth (\(csm, a) -> (csm, f a)) (sf) . cnext')
  (tf cfin')
-}

-- for defining Applicative and Monad instances for (Parser (ChunkMonoS w))
modChunkMonoSP
  :: forall a b w.
     (a -> Parser (ChunkMonoS w) b)
  -> Parser (ChunkMonoS w) a
  -> Parser (ChunkMonoS w) b
modChunkMonoSP n = go
  where
    go :: Parser (ChunkMonoS w) a -> Parser (ChunkMonoS w) b
    go (Parser (ChunkMonoS next fin)) = Parser $ ChunkMonoS
      (\w -> case next w of
               Left (consume, a) ->
                 if   consume
                 then Right $ n a
                 else chunkMonoSNext (unParser $ n a) w
               Right p -> Right $ go p
      )
      (chunkMonoSFin $ unParser $ n fin)

-- obsolete?
modChunkSP'
  :: forall w a b t .
     (a -> Parser (ChunkS w t) b)
  -> Parser (ChunkS w t) a
  -> Parser (ChunkS w t) b
modChunkSP' n = go
  where
    go :: Parser (ChunkS w t) a -> Parser (ChunkS w t) b
    go (Parser (ChunkS next fin)) = Parser $ ChunkS
      (\w -> case next w of
               Left (consume, a) ->
                 if   consume
                 then Right $ n a
                 else chunkSNext' (unParser $ n a) w
               Right p -> Right $ go p
      )
      fin

instance Functor s => Functor (ChunkMonoS w s) where
  fmap f (ChunkMonoS next fin) =
    ChunkMonoS (mapBoth (\(b, a) -> (b, f a)) (fmap f) . next) (f fin)

instance Functor s => Functor (ChunkS w t s) where
  fmap f (ChunkS next fin) =
    ChunkS (mapBoth (\(b, a) -> (b, f a)) (fmap f) . next) fin

instance Applicative (Parser (ChunkMonoS w)) where
  pure a = Parser $ ChunkMonoS
    (const $ Left (False, a))
    a
  (<*>) f a =
    (modChunkMonoSP (\fv -> fmap fv a) f)

instance Monad (Parser (ChunkMonoS w)) where
  return = pure
  (>>=) a f = modChunkMonoSP f a

skipSyms :: forall w. (w -> Bool) -> Maybe Int -> Parser (ChunkMonoS w) Bool
skipSyms isSkippable mLimit = case mLimit of
  Nothing -> go' False
  Just number -> 
    if number < 0
    then error "expected positive number argument"
    else go False number
  where
    go' :: Bool -> Parser (ChunkMonoS w) Bool
    go' haveSkipped = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Right (go' True)
             else Left (False, haveSkipped)
      )
      haveSkipped
    go :: Bool -> Int -> Parser (ChunkMonoS w) Bool
    go haveSkipped 0 = Parser $ ChunkMonoS (const $ Left (False, haveSkipped)) haveSkipped
    go haveSkipped 1 = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Left (True, True)
             else Left (False, haveSkipped))
      haveSkipped
    go haveSkipped remaining = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Right $ go True (remaining - 1)
             else Left (False, haveSkipped)
      )
      haveSkipped

readSyms :: forall w a. (w -> a -> a) -> (w -> Bool) -> Maybe Int -> a -> Parser (ChunkMonoS w) a
readSyms collect isSkippable mLimit initString = case mLimit of
  Nothing -> go' initString
  Just number -> 
    if number < 0
    then error "expected positive number argument"
    else go initString number
  where
    go' :: a -> Parser (ChunkMonoS w) a
    go' acc = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Right $ go' (collect w acc)
             else Left (False, acc)
      )
      acc
    go :: a -> Int -> Parser (ChunkMonoS w) a
    go acc 0         = Parser $ ChunkMonoS (const $ Left (False, acc)) acc
    go acc 1         = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Left (True, collect w acc)
             else Left (False, acc))
      acc
    go acc remaining = Parser $ ChunkMonoS
      (\w -> if isSkippable w
             then Right $ go (collect w acc) (remaining - 1)
             else Left (False, acc)
      )
      acc

greedyChunkMonoP :: forall w a. (w -> a -> a) -> a -> Parser (ChunkMonoS w) a
greedyChunkMonoP collect = go
  where
    go :: a -> Parser (ChunkMonoS w) a
    go acc = Parser $ ChunkMonoS
      (\w -> Right $ go (collect w acc))
      acc

greedyChunkP :: forall w a t r . (w -> t -> t) -> (t -> r) -> t -> Parser (ChunkS w r) a
greedyChunkP collect cont = go
  where
    go :: t -> Parser (ChunkS w r) a
    go acc = Parser $ ChunkS
      (\w -> Right $ go (collect w acc))
      (cont acc)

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
   -> Parser (ChunkMonoS Word8) (Maybe a)
tokenParser (WSP wspLeading wspTrailing isSep) tokenCont = chunkParser
  where
    (skipLeadingN , readLeadingN) :: (Maybe Int, Maybe Int) = case wspLeading of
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
    chunkParser = do -- Parser (ChunkMonoS Word8)
      _                  <- skipSyms isSep skipLeadingN
      recPreWSRev        <- readSyms LBS.cons isSep readLeadingN LBS.empty
      recPreWSAndCoreRev <- readSyms LBS.cons (not . isSep) Nothing recPreWSRev
      tokenRev           <- readSyms LBS.cons isSep readTrailingN recPreWSAndCoreRev
      skippedPost        <- skipSyms isSep skipTrailingN
      if (not $ LBS.null tokenRev) || skippedPost
        then (return . Just . tokenCont . LBS.reverse) tokenRev
        else return Nothing

aux_cmMaxReadInt :: Bool -> Parser (ChunkMonoS Word8) (Either String Int)
aux_cmMaxReadInt allowNeg = go 0 False (+)
  where
    go :: Int -> Bool -> (Int -> Int -> Int) -> Parser (ChunkMonoS Word8) (Either String Int)
    go acc haveDigit op = Parser $ ChunkMonoS
      (\w -> case w2c w of
          n | n `elem` ['0', '1' .. '9'] ->
              Right $ go ((acc * 10) `op` (fromIntegral $ digitToInt n)) True op
          '-' | haveDigit == False && allowNeg -> Right $ go 0 False (-)
          _ -> Left (False, if haveDigit then Right acc else failRes)
      )
      (if haveDigit then Right acc else failRes)
    failRes = Left
      ("expected"
       ++ if allowNeg then "" else " non-negative"
       ++ " int as prefix")

cmMaxReadInt :: Parser (ChunkMonoS Word8) (Either String Int)
cmMaxReadInt = aux_cmMaxReadInt True

-- TODO: uses PosInt constructor (which it shouldn't)
cmMaxReadPosInt :: Parser (ChunkMonoS Word8) (Either String PosInt)
cmMaxReadPosInt = fmap PosInt <$> aux_cmMaxReadInt False

constChunkMonoNC :: x -> Parser (ChunkMonoS Word8) x
constChunkMonoNC x = Parser $ ChunkMonoS
  (const $ Left (False, x))
  x

cmMerge
  :: forall w a b.
     (a -> Either String b)
  -> (String -> b)
  -> [Parser (ChunkMonoS w) a]
  -> Parser (ChunkMonoS w) b
cmMerge perhapsValid failRes parsers = go (map Right parsers)
  where
    go :: [Either b (Parser (ChunkMonoS w) a)] ->  Parser (ChunkMonoS w) b
    go psToCheck = Parser $ ChunkMonoS
      (\w -> case sequenceA $ catMaybes $ map (ftrNext w) psToCheck of
          Left a -> Left (False, a)
          Right psNextRound -> case psNextRound of
            [] -> Left (False, failRes "merge with empty result")
            _ -> Right (go psNextRound)
      )
      (case sequenceA $ map ftrFin psToCheck of
         Left emsg -> failRes emsg
         Right successes -> case successes of
           a:_ -> a
           _   -> failRes "merge with empty result"
      )
    ftrNext :: w -> (Either b (Parser (ChunkMonoS w) a)) -> Maybe (Either b (Either b (Parser (ChunkMonoS w) a)))
    ftrNext w = \case
      Left b -> Just $ Left b
      Right (Parser (ChunkMonoS next' _)) ->
        case next' w of
          Right nextPars -> Just (Right (Right nextPars))
          Left (shouldConsume, a) -> case perhapsValid a of
            Left _ -> Nothing
            Right b ->
              if   shouldConsume
              then Just $ Right $ Left b
              else Just $ Left b
    ftrFin :: Either b (Parser (ChunkMonoS w) a) -> Either String b
    ftrFin = \case
      Left b -> Right b
      Right (Parser (ChunkMonoS _ fin')) -> perhapsValid fin'

cmMatchString :: LBS.ByteString -> Parser (ChunkMonoS Word8) Bool
cmMatchString = go
  where
    go :: LBS.ByteString -> Parser (ChunkMonoS Word8) Bool
    go bs = case LBS.uncons bs of
      Just (b, br) -> Parser $ ChunkMonoS
        (\w -> if b == w then Right (go br) else Left (False, False))
        False
      Nothing -> Parser $ ChunkMonoS
        (const $ Left (False, True))
        True

cmMatchDelimString :: (Word8 -> Bool) -> LBS.ByteString -> Parser (ChunkMonoS Word8) Bool
cmMatchDelimString isDelim = go
  where
    go :: LBS.ByteString -> Parser (ChunkMonoS Word8) Bool
    go bs = case LBS.uncons bs of
      Just (b, br) -> Parser $ ChunkMonoS
        (\w -> if b == w then Right (go br) else Left (False, False))
        False
      Nothing -> Parser $ ChunkMonoS
        (\w ->  Left (False, isDelim w))
        True
