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

import Data.Word (Word8)
import Data.ByteString.Internal (c2w)

import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.ByteString.Lazy as LBS

lp, rp :: Word8
lp = c2w $ fst ('(',')')
rp = c2w $ snd ('(',')')

enParen :: LBS.ByteString -> LBS.ByteString
enParen a = LBS.singleton lp <> a <> LBS.singleton rp

enParen' :: String -> String -> LBS.ByteString -> LBS.ByteString
enParen' l r m = LBSUTF8.fromString l <> m <> LBSUTF8.fromString r

