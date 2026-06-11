{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE UndecidableInstances #-}

{-| ATTENTION!

  This module is volatile, not well documented and contains code co-evolving
  with applications of it, the latter necessitating quick and easy
  availability of it which is solved by publishing it in the helos
  repository.

  Please do not expect this to fulfill any standards, nor see it as
  reflecting the code publishing or documentation standards of the author.

  Author:   Daniel Jentsch
  License:  See License file in the helos repository root directory
  URL:      <https://github.com/danieljentsch/helos>
-}

module Helos.Sigon.Schema where

import Control.Natural
import Data.Binary.Get (Get, runGet)

import qualified Data.ByteString.Lazy as LBS
import qualified Data.ByteString.Lazy.UTF8 as LBSUTF8

newtype Substrate schema m
  = Substrate { unSubstrate :: forall a. Parser schema a -> m a }

newtype Parser schema r =
  Parser { unParser :: schema (Parser schema) r }

-------------------------
-- state option parser --
-------------------------

data StateInter typeW st pa
  = StateInter
  { unStateInter :: forall a. st -> typeW a -> pa a
  }

data TypedParser typeW schema
  = TypedParser
  { unTypedParser :: forall a. typeW a -> Parser schema (Either String a)
  }

data StateOptionParser typeW st schema r where
  SopState
    :: forall typeW v st schema r.
       typeW v
    -> st
    -> (v -> r)
    -> StateOptionParser typeW st schema r
  SopDirect
    :: schema (StateOptionParser typeW st schema) r
    -> StateOptionParser typeW st schema r

runStateOptionParser
  :: forall typeW schema st r.
     ( Functor (Parser schema)
     , Functor (StateOptionParser typeW st schema)
     )
  => SchemaRecMap schema
  -> StateInter typeW st (Parser schema)
  -> StateOptionParser typeW st schema r
  -> Parser schema r
runStateOptionParser srm stateInter = go
  where
    nt :: StateOptionParser typeW st schema :~> Parser schema
    nt = NT go
    go :: forall r'. StateOptionParser typeW st schema r' -> Parser schema r'
    go (SopState medstype medst cont) =
      cont <$> (unStateInter stateInter medst medstype)
    go (SopDirect sch) = Parser $ unSchemaRecMap srm nt sch


newtype StateParser schema st r =
  StateParser { unStateParser :: st -> schema st r }

newtype SchemaRecMap schema =
  SchemaRecMap
  { unSchemaRecMap
    :: forall s s' a.
       (Functor s, Functor s')
    => (s :~> s')
    -> schema s a
    -> schema s' a
  }

data Const a b = Const a

{-
runStateParser
  :: forall schema st r.
     SchemaRecMap schema
  -> StateParser schema stf r
  -> stf r
  -> Parser schema r
runStateParser srm = go
  where
    nt :: stf -> StateParser schema :~> Parser schema
      nt stf = NT $ \(StateParser cont) -> Parser (cont st)
    go :: StateParser schema (Const st) r' -> st -> Parser schema r'
    go (StateParser cont) st =
      Parser (cont st)
-}

newtype STrafo schemaA schemaB =
  STrafo { unSTrafo :: forall m. Substrate schemaA m -> Substrate schemaB m }

instance Functor (schema (Parser schema)) => Functor (Parser schema) where
  fmap f (Parser coll) = Parser $ fmap f coll

instance
    Functor (schema (StateOptionParser typeW st schema))
    => Functor (StateOptionParser typeW st schema)
  where
    fmap f (SopState stype st cont) = SopState stype st (f . cont)
    fmap f (SopDirect sch) = SopDirect $ fmap f sch

newtype SchemaTrafo schemaA schemaB sA sB =
  SchemaTrafo
  { unSchemaTrafo :: schemaA sA -> schemaB sB }

newtype ParserTrafo schemaA schemaB =
  ParserTrafo
  { unParserTrafo :: forall r. Parser schemaA r -> Parser schemaB r }

runGetString :: Get LBS.ByteString -> String -> String
runGetString g = LBSUTF8.toString . runGet g . LBSUTF8.fromString

runGetStringShowable :: Show a => Get a -> String -> String
runGetStringShowable g = show . runGet g . LBSUTF8.fromString

newtype POperator schema
  = POperator { unPOperator :: forall a. Parser schema a -> Parser schema a }

oConcat :: POperator schema -> POperator schema -> POperator schema
oConcat op2 op1 = POperator (unPOperator op2 . unPOperator op1)

applyMany
  :: [Parser s a -> Parser s a -> Parser s a] -> Parser s a -> Parser s a
applyMany mds' orig = finalParser
  where
    finalParser = go orig mds'
    go p [] = p
    go p (md:mds) = go (md finalParser p) mds
