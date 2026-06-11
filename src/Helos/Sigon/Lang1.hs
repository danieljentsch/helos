{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang1 where

import Data.ByteString.Internal (c2w, w2c)
import Data.Char (digitToInt)
import Data.Text (Text)
import Data.Function (fix)
import Data.Maybe (catMaybes)
import Data.Word (Word8)
import Data.Proxy (Proxy(..))

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.Text as Text

import Helos.Sigon
import Helos.Sigon.Lang
import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx
import Helos.Sigon.Schema.String


data R a
  = R
  { rNext :: Word8 -> R a
  , rSubCont :: a -> R a
  , rFin :: a
  }

rEmbedChunkMono
  :: Parser (ChunkMonoS Word8) b
  -> (b -> R a)
  -> R a
rEmbedChunkMono pa cont = go pa
  where
    go (Parser (ChunkMonoS n f)) = R
      (\w -> case n w of
          Left (consume, res) ->
            let c = if consume
                    then id
                    else flip rNext w
            in c (cont res)
          Right p -> go p
      )
      (rSubCont $ cont f)
      (rFin $ cont f)

rTokenOrSubOrFin
  :: (b -> R a)
  -> Parser (ChunkMonoS Word8) b
  -> (a -> R a)
  -> a
  -> R a
rTokenOrSubOrFin cont tkParser@(Parser (ChunkMonoS tkNext tkFin)) subR fin =
  R (rNext $ rEmbedChunkMono tkParser cont) subR fin

runR :: R a -> Parser (ParExS Word8) a
runR r = go r
  where
    go (R n s f) = Parser $ ParExS
      (go . n)
      (go . s <$> go r)
      f

rReadLiteral :: R LBS.ByteString
rReadLiteral = go LBS.empty
  where
    go acc = R
      (\w -> go (acc <> LBS.singleton w))
      (\subbs -> go $ acc <> enParen subbs)
      acc

rReadLangOp ::
  Parser
  (ChunkMonoS Word8)
  (Either (R LBS.ByteString) ([LBS.ByteString] -> LBS.ByteString))
rReadLangOp = unEither <$> compileLangRules rls
  where
    rls =
      [ LangRule (LBSUTF8.fromString "~") LrtPrefixSkip (Right delimConcat)
      , LangRule (LBSUTF8.fromString "#") LrtPrefixSkip (Right mconcat)
      , LangRule (LBSUTF8.fromString ":") LrtPrefix (Left rReadLiteral)
      ]

rOpLang :: R LBS.ByteString
rOpLang = init
  where
    init = rEmbedChunkMono
      rReadLangOp
      (\case {Right op -> readArgs op []; Left re -> re})
    readArgs op revAcc = rTokenOrSubOrFin
      (\bs -> readArgs op (bs:revAcc))
      (cmStringSkipTrailing isWS readString)
      (\bs -> readArgs op (bs:revAcc))
      (op $ reverse revAcc)

lang1example :: Parser (ParExS Word8) LBS.ByteString
lang1example = runR rOpLang
