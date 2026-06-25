module Helos.SigonUtil where

import Data.ByteString.Internal (c2w)
import Data.Word (Word8)

import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8
import qualified Data.ByteString.Lazy as LBS

isWS :: Word8 -> Bool
isWS a
  | a == c2w ' '  = True
  | a == c2w '\t'  = True
  | a == c2w '\n'  = True
  | otherwise     = False

offset :: Int -> LBS.ByteString -> LBS.ByteString
offset o s
  | o > 0  = offset (o - 1) (LBS.cons (c2w ' ') s)
  | o == 0 = s
  | otherwise = error "meeeeh"

lp, rp :: Word8
lp = c2w $ fst ('(',')')
rp = c2w $ snd ('(',')')

enParen :: LBS.ByteString -> LBS.ByteString
enParen a = LBS.singleton lp <> a <> LBS.singleton rp

enParen' :: String -> String -> LBS.ByteString -> LBS.ByteString
enParen' l r m = LBSUTF8.fromString l <> m <> LBSUTF8.fromString r

unEither :: Either String x -> x
unEither (Right a) = a
unEither (Left ermsg) = error ermsg

-- don't use constructor outside of the posInt smart constructor and divideTwoInts
data PosInt = PosInt Int

posInt :: Int -> Either String PosInt
posInt a | a > 0     = Right (PosInt a)
         | otherwise = Left "integer not positive"

divideTwoInts :: (Int, PosInt) -> Int
divideTwoInts (a, PosInt b) = div a b

sumPosInts :: [PosInt] -> PosInt
sumPosInts = PosInt . sum . map (\(PosInt x) -> x)

