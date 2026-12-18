import Lean
import GraphQL.Language

/-!
# `GqlMacro.ToExpr`

`ToExpr` instances for the executable-document AST, so an elaborated document embeds as a Lean
term.
-/

open Lean
open GraphQL.Language

deriving instance ToExpr for OperationType
deriving instance ToExpr for TypeRef
deriving instance ToExpr for Value
deriving instance ToExpr for Argument
deriving instance ToExpr for Directive
deriving instance ToExpr for VariableDefinition
deriving instance ToExpr for FragmentSpread
deriving instance ToExpr for Selection
deriving instance ToExpr for OperationDefinition
deriving instance ToExpr for FragmentDefinition
deriving instance ToExpr for Definition
deriving instance ToExpr for Document
