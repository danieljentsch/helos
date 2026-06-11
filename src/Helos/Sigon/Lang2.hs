{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang2 where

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

----------------
-- RD ----------
----------------

data RD st a
  = RD
  { rdNext :: Word8 -> RD st a
  , rdSubMod :: st -> st
  , rdSubCont :: a -> RD st a
  , rdFin :: a
  }

runRD :: forall a st. (st -> RD st a) -> st -> Parser (ParExS Word8) a
runRD readState = initExpr
  where
    initExpr state = go state (readState state)
    go :: st -> RD st a -> Parser (ParExS Word8) a
    go outerState (RD n sm sc f) = Parser $ ParExS
      (go outerState . n)
      (fmap (go outerState . sc) $ initExpr $ sm outerState)
      f

rdEmbedChunkMono
  :: Parser (ChunkMonoS Word8) b
  -> (b -> RD st a)
  -> RD st a
rdEmbedChunkMono pa cont = go pa
  where
    go (Parser (ChunkMonoS n f)) = RD
      (\w -> case n w of
          Left (consume, res) ->
            let c = if consume
                    then id
                    else flip rdNext w
            in c (cont res)
          Right p -> go p
      )
      (rdSubMod $ cont f)
      (rdSubCont $ cont f)
      (rdFin $ cont f)

rdMatchSub :: (a -> RD st a) -> RD st a
rdMatchSub cont = RD
  (\w -> error "expected parenthised subexpression in pattern matching")
  id
  cont
  (error "expected parenthised subexpression in pattern matching")

rdTokenOrSubOrFin
  :: Parser (ChunkMonoS Word8) b
  -> (b -> RD st a)
  -> (st -> st)
  -> (a -> RD st a)
  -> a
  -> RD st a
rdTokenOrSubOrFin
  tkParser@(Parser (ChunkMonoS tkNext tkFin))
  cont
  subMod
  subCont
  fin
  = RD (rdNext $ rdEmbedChunkMono tkParser cont) subMod subCont fin

rdReadLiteral :: RD st LBS.ByteString
rdReadLiteral = go LBS.empty
  where
    go acc = RD
      (\w -> go (acc <> LBS.singleton w))
      id
      (\subbs -> go $ acc <> enParen subbs)
      acc

----------------------
-- RD rule specific --
----------------------


data RdSType a where
  RdSByteString :: RdSType LBS.ByteString
  RdSStateMod :: RdSType (RdLangState -> RdLangState)

data RdEvaluator resType where
  RdeBsOp
    :: ([LBS.ByteString] -> LBS.ByteString)
    -> RdEvaluator LBS.ByteString
  RdeBsEval :: RD RdLangState LBS.ByteString
    -> RdEvaluator LBS.ByteString
  RdeStateModEval
    :: RD RdLangState (RdLangState -> RdLangState)
    -> RdEvaluator (RdLangState -> RdLangState)

data SomeRdEvaluator where
  SomeRdEvaluator :: forall a. RdSType a -> RdEvaluator a -> SomeRdEvaluator

selectEvaluator
  :: forall resType.
     RdSType resType
  -> SomeRdEvaluator
  -> Maybe (RdEvaluator resType)
selectEvaluator RdSByteString (SomeRdEvaluator RdSByteString evaluator) =
  Just evaluator
selectEvaluator RdSStateMod (SomeRdEvaluator RdSStateMod evaluator) =
  Just evaluator
selectEvaluator _ _ = Nothing

filterRdRules
  :: forall a.
     RdSType a
  -> [LangRule SomeRdEvaluator]
  -> [LangRule (RdEvaluator a)]
filterRdRules stype = catMaybes . map selectRule
  where
    selectRule
      :: LangRule SomeRdEvaluator
      -> Maybe (LangRule (RdEvaluator a))
    selectRule (LangRule x y a) = case selectEvaluator stype a of
      Nothing -> Nothing
      Just a' -> Just $ LangRule x y a'

data RdLangState = RdLangState [LangRule SomeRdEvaluator]

rdReadLangOp
  :: [LangRule SomeRdEvaluator]
  -> RdSType a
  -> Parser (ChunkMonoS Word8) (RdEvaluator a)
rdReadLangOp rls stype =
  unEither <$> compileLangRules (filterRdRules stype rls)

rdOpLang :: RdLangState -> RD RdLangState LBS.ByteString
rdOpLang (RdLangState rls) = init
  where
    init = rdEmbedChunkMono
      (rdReadLangOp rls RdSByteString)
      (\case
          RdeBsOp op -> readArgs op []
          RdeBsEval re -> re
      )
    readArgs op revAcc = rdTokenOrSubOrFin
      (cmStringSkipTrailing isWS readString)
      (\bs -> readArgs op (bs:revAcc))
      id
      (\bs -> readArgs op (bs:revAcc))
      (op $ reverse revAcc)

opLangRules :: RdLangState
opLangRules = RdLangState
  [ LangRule
    (LBSUTF8.fromString "~")
    LrtPrefixSkip
    (SomeRdEvaluator RdSByteString $ RdeBsOp delimConcat)
  , LangRule
    (LBSUTF8.fromString "#")
    LrtPrefixSkip
    (SomeRdEvaluator RdSByteString $ RdeBsOp mconcat)
  , LangRule
    (LBSUTF8.fromString ":")
    LrtPrefix
    (SomeRdEvaluator RdSByteString $ RdeBsEval rdReadLiteral)
  ]

lang2example :: Parser (ParExS Word8) LBS.ByteString
lang2example = runRD rdOpLang opLangRules
