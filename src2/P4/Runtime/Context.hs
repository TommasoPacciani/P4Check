{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Reader-style accessors for facts that are fixed for one packet execution.

module Runtime.Context
  ( currentReadOnlyConfig
  , currentStaticEnv
  , currentStaticArchitecture
  , currentControlPlaneInput
  , currentSymbolNamespace
  , qualifySymbolName
  , lookupStaticCompileTimeValue
  , lookupErrorValue
  , lookupStaticActionDeclBySourceName
  , lookupStaticActionDeclByControlPlaneName
  , lookupStaticFunctionDecl
  , lookupStaticControlDecl
  , lookupStaticTableDecl
  , lookupStaticTypeDecl
  , lookupStaticPackageTypeFields
  , isStaticExternType
  , lookupStaticObjectNameMaybe
  , lookupStaticObjectName
  ) where

import qualified Surface.Ast as P4

import Data.List (elemIndex, intercalate)

import Runtime.Env
  ( ControlPlaneInput
  , Env(..)
  , EvalContext(..)
  , EvalI
  , RuntimeState(..)
  , StaticContext(..)
  , controlPlaneActionNameMatches
  , controlPlaneTableNameMatches
  , envActionDecls
  , envControlDecls
  , envFunctionDecls
  , envTableDecls
  , interpError
  , lookupMaybe
  , lookupScopedObjectName
  , symbolNameWithNamespace
  )
import Runtime.Monad (EvalMode, askEvalContext, get)
import Runtime.Object (ObjectId)
import Runtime.Value (Value)

-- | The immutable EvalContext supplied when the interpreter run starts.
currentReadOnlyConfig :: forall mode. EvalMode mode => EvalI mode (EvalContext mode)
currentReadOnlyConfig = askEvalContext @mode

-- | Static namespaces as they were supplied for this execution.
currentStaticEnv :: forall mode. EvalMode mode => EvalI mode (StaticContext mode)
currentStaticEnv = ecStatic <$> askEvalContext @mode

-- | Architecture selected for this execution.
currentStaticArchitecture :: forall mode. EvalMode mode => EvalI mode (Maybe P4.Architecture)
currentStaticArchitecture = scArchitecture <$> currentStaticEnv @mode

-- | Fixed control-plane snapshot for this execution.
currentControlPlaneInput
  :: forall mode. EvalMode mode => EvalI mode (ControlPlaneInput mode)
currentControlPlaneInput = ecControlPlane <$> askEvalContext @mode

-- | Symbol namespace for fresh symbolic variables in this execution.
currentSymbolNamespace :: forall mode. EvalMode mode => EvalI mode String
currentSymbolNamespace = ecSymbolNamespace <$> askEvalContext @mode

-- | Qualify a symbolic variable name with this execution's namespace.
qualifySymbolName :: forall mode. EvalMode mode => String -> EvalI mode String
qualifySymbolName name = do
  namespace <- currentSymbolNamespace @mode
  pure (symbolNameWithNamespace namespace name)

-- | Lookup a compile-time constant 
lookupStaticCompileTimeValue
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe (Value mode))
lookupStaticCompileTimeValue name = do
  staticEnv <- currentStaticEnv @mode
  pure (lookupMaybe (scCompileTimeValues staticEnv) name)

-- | Lookup an error member value by name.
-- Returns the 0-based index of the error in the registered list.
lookupErrorValue :: forall mode. EvalMode mode
                 => String -> EvalI mode (Maybe Integer)
lookupErrorValue memberName = do
  staticEnv <- currentStaticEnv @mode
  return $ case elemIndex memberName (scErrors staticEnv) of
    Just idx -> Just (toInteger idx)
    Nothing -> case memberName of
      "NoError" -> Just 0
      "PacketTooShort" -> Just 1
      "NoMatch" -> Just 2
      "StackOutOfBounds" -> Just 3
      "HeaderTooShort" -> Just 4
      "ParserTimeout" -> Just 5
      "ParserInvalidArgument" -> Just 6
      _ -> Nothing

-- | Lookup an action declaration for a source-level P4 call.
--
-- Source names resolve through the current control context and exact source
-- spelling only.  Control-plane aliases are intentionally excluded here so an
-- extern such as @mark_to_drop@ cannot be confused with a user action named
-- @drop@.
lookupStaticActionDeclBySourceName
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe P4.Declaration)
lookupStaticActionDeclBySourceName actionName = do
  staticEnv <- currentStaticEnv @mode
  cfg <- get
  pure $
    firstJust
      [ lookupMaybe (envActionDecls staticEnv) candidate
      | candidate <- scopedSourceNameCandidates cfg actionName
      ]

-- | Lookup an action declaration using explicit control-plane/STF aliases.
lookupStaticActionDeclByControlPlaneName
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe P4.Declaration)
lookupStaticActionDeclByControlPlaneName actionName = do
  staticEnv <- currentStaticEnv @mode
  cfg <- get
  pure $
    case firstJust
      [ lookupMaybe (envActionDecls staticEnv) candidate
      | candidate <- scopedSourceNameCandidates cfg actionName
      ] of
      Just decl -> Just decl
      Nothing ->
        case [decl | (name, decl) <- envActionDecls staticEnv
                   , controlPlaneActionNameMatches name actionName] of
          decl : _ -> Just decl
          [] -> Nothing

scopedSourceNameCandidates :: RuntimeState mode -> String -> [String]
scopedSourceNameCandidates cfg name =
  case envControlContext (rtEnv cfg) of
    [] -> [name]
    ctx -> [intercalate "." (reverse ctx ++ [name]), name]

firstJust :: [Maybe a] -> Maybe a
firstJust [] = Nothing
firstJust (Just value : _) = Just value
firstJust (Nothing : rest) = firstJust rest

-- | Lookup a user function declaration 
lookupStaticFunctionDecl
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe P4.Declaration)
lookupStaticFunctionDecl functionName = do
  staticEnv <- currentStaticEnv @mode
  pure (lookupMaybe (envFunctionDecls staticEnv) functionName)

-- | Lookup a control/parser declaration 
lookupStaticControlDecl
  :: forall mode. EvalMode mode => String -> EvalI mode P4.Declaration
lookupStaticControlDecl controlName = do
  staticEnv <- currentStaticEnv @mode
  case lookupMaybe (envControlDecls staticEnv) controlName of
    Just decl -> pure decl
    Nothing -> interpError $ "lookupStaticControlDecl: control not found: " ++ controlName

-- | Lookup a table declaration 
lookupStaticTableDecl
  :: forall mode. EvalMode mode => String -> EvalI mode P4.Declaration
lookupStaticTableDecl tableName = do
  staticEnv <- currentStaticEnv @mode
  case lookupMaybe (envTableDecls staticEnv) tableName of
    Just decl -> pure decl
    Nothing ->
      case [decl | (name, decl) <- envTableDecls staticEnv
                 , controlPlaneTableNameMatches tableName name] of
        decl : _ -> pure decl
        [] -> interpError $ "lookupStaticTableDecl: table not found: " ++ tableName

-- | Lookup a type declaration 
lookupStaticTypeDecl
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe P4.TypeDeclaration)
lookupStaticTypeDecl typeName = do
  staticContext <- currentStaticEnv @mode
  pure (lookupMaybe (scTypes staticContext) typeName)

-- | Lookup package constructor field names 
lookupStaticPackageTypeFields
  :: forall mode. EvalMode mode => String -> EvalI mode (Maybe [String])
lookupStaticPackageTypeFields typeName = do
  staticContext <- currentStaticEnv @mode
  pure (lookupMaybe (scPackageTypes staticContext) typeName)

-- | Check whether a constructor is a declared extern type in the static namespace.
isStaticExternType
  :: forall mode. EvalMode mode => String -> EvalI mode Bool
isStaticExternType typeName = do
  staticContext <- currentStaticEnv @mode
  pure (any ((== typeName) . fst) (scExternTypes staticContext))

lookupStaticObjectNameMaybe :: forall mode. EvalMode mode
                            => String -> EvalI mode (Maybe ObjectId)
lookupStaticObjectNameMaybe name = do
  cfg <- get
  staticEnv <- currentStaticEnv @mode
  return (lookupScopedObjectName cfg staticEnv name)

lookupStaticObjectName :: forall mode. EvalMode mode
                       => String -> EvalI mode ObjectId
lookupStaticObjectName name = do
  mOid <- lookupStaticObjectNameMaybe @mode name
  case mOid of
    Just oid -> return oid
    Nothing ->
      interpError $ "lookupStaticObjectName: object name not found: " ++ name
