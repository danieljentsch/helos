{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE NoMonomorphismRestriction #-}

module Helos.Sigon.Lang where

import Data.ByteString.Internal (c2w)
import Data.Maybe (catMaybes)
import Data.Word (Word8)
import Data.Type.Equality (TestEquality(..), (:~:)(..))

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

import Helos.SigonUtil
import Helos.Sigon.Schema
import Helos.Sigon.Schema.Chunk
import Helos.Sigon.Schema.ParEx

----------------
-- lambdalang --
----------------

lambdalang :: Parser (ParExS Word8) LBS.ByteString
lambdalang = unPOperator (recursiveApply $ POperator $ applyMany mods) orig
  where
    orig = (canonicalParExBSParser $ enParen' "<" ">")
    mods = [lambdaTest (c2w '\\'), lambdaTest (c2w '$')]

----------------
-- LangRule ----
----------------

data LrType = LrtPrefix | LrtPrefixSkip | LrtDelim
  deriving Show

data LangRule pa = LangRule LBS.ByteString LrType pa

instance Show pa => Show (LangRule pa) where
  show (LangRule x y z) = "\"Langrule " ++ show x ++ show y ++ show z ++ "\""

firstJust :: [Maybe a] -> Maybe a
firstJust [] = Nothing
firstJust (Just a:_) = Just a
firstJust (Nothing:as) = firstJust as

compileLangRules
  :: forall pa.
     [LangRule pa]
  -> Parser (ChunkMonoS Word8) (Either String pa)
compileLangRules = step
  where
    step :: [LangRule pa] -> Parser (ChunkMonoS Word8) (Either String pa)
    step rls = Parser $ ChunkMonoS
      (\w -> go w rls [])
      (case firstJust $ map
          (\(LangRule opN rtype body) ->
             case LBS.uncons opN of
               Nothing -> case rtype of
                 LrtPrefix -> Nothing -- "shouldn't occur (A)"
                 LrtPrefixSkip -> Nothing -- "shouldn't occur (B)"
                 LrtDelim -> Just $ body
               _ -> Nothing
          )
          rls
       of
         Just x -> Right x
         Nothing -> Left "no rule applicable (B)"
      )
    go
      :: Word8
      -> [LangRule pa]
      -> [LangRule pa]
      -> Either
           (Bool, Either String pa)
           (Parser (ChunkMonoS Word8) (Either String pa))
    go _ [] [] = Left (False, Left "no rule applicable (A)")
    go _ [] next = Right $ step (reverse next)
    go w ((LangRule opN rtype body):rules) next =
      case LBS.uncons opN of
        Nothing -> case rtype of
          LrtPrefix -> Left (False, Left "shouldn't occur (A)")
          LrtPrefixSkip -> Left (False, Left "shouldn't occur (B)")
          LrtDelim -> if isWS w
                      then Right $ cmSkip isWS (Right body)
                      else go w rules next
        Just (lopN, ropN) | lopN == w ->
          if LBS.null ropN
          then case rtype of
            LrtPrefix -> Left (True, Right body)
            LrtPrefixSkip -> Right $ cmSkip isWS (Right body)
            LrtDelim -> go w rules (LangRule LBS.empty LrtDelim body:next)
          else go w rules (LangRule ropN rtype body:next)
        _ -> go w rules next

filterRules :: (a -> Maybe b) -> [LangRule a] -> [LangRule b]
filterRules filtra = catMaybes . map matcher
  where
    matcher (LangRule bs tp pa) =
      case filtra pa of
        Nothing -> Nothing
        Just pb -> Just $ LangRule bs tp pb

delimConcat :: [LBS.ByteString] -> LBS.ByteString
delimConcat [] = LBS.empty
delimConcat (a:[]) = a
delimConcat (a:as) = a <> LBS.cons (c2w ' ') (delimConcat as)

----------
-- Lang --
----------

data LangEvaluator st resType
 = LangEvaluator
 { unLangEvaluator :: st -> Parser (ParExS Word8) resType
 }

data SomeLangEvaluator typeW st where
  SomeLangEvaluator
     :: typeW resType
     -> LangEvaluator st resType
     -> SomeLangEvaluator typeW st

data Dyn' typeW k = forall a. Dyn' (typeW a) (k a)

matchDyn' :: TestEquality typeW => typeW a -> Dyn' typeW k -> Maybe (k a)
matchDyn' typeRA (Dyn' typeRB substance) =
  case testEquality typeRA typeRB of
    Just Refl -> Just substance
    _         -> Nothing

data Dyn typeW = forall a. Dyn (typeW a) a

matchDyn :: TestEquality typeW => typeW a -> Dyn typeW -> Maybe a
matchDyn typeRA (Dyn typeRB substance) =
  case testEquality typeRA typeRB of
    Just Refl -> Just substance
    _         -> Nothing

matchLangRules
  :: forall typeW st a.
     TestEquality typeW
  => typeW (Either String a)
  -> [LangRule (SomeLangEvaluator typeW st)]
  -> [LangRule (LangEvaluator st (Either String a))]
matchLangRules = filterRules . matchEvaluator
  where
    matchEvaluator
      :: forall a'.
         typeW a'
      -> SomeLangEvaluator typeW st
      -> Maybe (LangEvaluator st a')
    matchEvaluator typeRA (SomeLangEvaluator typeRB ev) =
      case testEquality typeRA typeRB of
        Just Refl -> Just ev
        _ -> Nothing

data RuleSet typeW st = RuleSet [LangRule (SomeLangEvaluator typeW st)]

mkRule
  :: String
  -> LrType
  -> typeW a
  -> (st -> Parser (ParExS Word8) a)
  -> LangRule (SomeLangEvaluator typeW st)
mkRule str lrt stype ev =
  LangRule
  (LBSUTF8.fromString str)
  lrt
  (SomeLangEvaluator stype (LangEvaluator ev))

data Eitherificator typeW
  = Eitherificator
  { unEitherificator :: forall x. typeW x -> typeW (Either String x)
  }

runRules
  :: TestEquality typeW
    --(forall a'. typeW a' -> SomeLangEvaluator typeW st -> Maybe (LangEvaluator st a'))
  => Eitherificator typeW
  -> RuleSet typeW st
  -> st
  -> typeW a
  -> Parser (ParExS Word8) (Either String a)
runRules eith (RuleSet rls) st stype = peEmbedChunkMono
  (compileLangRules (matchLangRules (unEitherificator eith stype) rls))
  (\case
      Right (LangEvaluator psf) -> psf st
      Left ermsg -> peConst (Left ermsg)
  )

-----
-----


peTokenOrSubOrFin'
  :: forall w a.
     Parser (ChunkMonoS w) (Either String (Parser (ParExS w) (Either String a)))
  -> Parser (ParExS w) (Either String (Parser (ParExS w) (Either String a)))
  -> (Either String a)
  -> Parser (ParExS w) (Either String a)
peTokenOrSubOrFin' tkParser subParser fin
  = Parser $ ParExS
    (\w -> parExSNext (unParser $ peEmbedChunkMono tkParser cont) w)
    (cont <$> subParser)
    fin
  where
    cont :: Either String (Parser (ParExS w) (Either String a)) -> Parser (ParExS w) (Either String a)
    cont (Right pa) = pa
    cont (Left emsg) = peConst (Left emsg)
