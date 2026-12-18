import Lean
import GraphQL.Language
import GraphQL.Schema.Type
import GraphQL.Validation
import GraphQL.Response
import GraphQL.Protocol.Operation
import GraphQL.Protocol.Http
import Codegen.Model
import Codegen.Render
import SchemaModule.Facts
import GqlMacro.Timing
import GqlMacro.Schema
import GqlMacro.Diagnostics
import GqlMacro.ToExpr
import GqlMacro.Term
import GqlMacro.Registration
import GqlMacro.Command

/-!
# `GqlMacro`

The `GqlMacro` library target. Its submodules hold the elaboration-time schema access, diagnostics,
AST quotation instances, and quotation syntax.
-/
