import Lean
import GraphQL.Language
import GqlMacro.Timing
import GqlMacro.Schema
import GqlMacro.Diagnostics
import GqlMacro.ToExpr

/-!
# `GqlMacro.Term`

The term quotation form: a raw-string GraphQL document validated at elaboration time against a
generated schema module's schema constant and embedded as a `GraphQL.Language.Document` term.
-/

namespace GqlMacro

open Lean Elab Term
open GraphQL.Language

syntax (name := gqlTerm) "gql%" ident str : term

@[term_elab gqlTerm] def elabGqlTerm : TermElab := fun stx _ => do
  match stx with
  | `(gql% $schemaId:ident $docStx:str) =>
      let start ← monadLift (IO.monoMsNow : IO Nat)
      let raw ← prepareRawDocument docStx.raw
      let loaded ← loadSchema schemaId.raw
      let afterSchema ← monadLift (IO.monoMsNow : IO Nat)
      let located ← parseAndValidate loaded.schema docStx.raw raw
      let afterValidation ← monadLift (IO.monoMsNow : IO Nat)
      let expr := ToExpr.toExpr (α := Document) located.document
      let afterElaboration ← monadLift (IO.monoMsNow : IO Nat)
      let timing : ExpansionTiming := {
        form := "term"
        schemaConstant := loaded.constantName.toString
        schemaCacheHit := loaded.cacheHit
        schemaAccessMs := loaded.accessMs
        validationMs := afterValidation - afterSchema
        generationMs := 0
        elaborationMs := afterElaboration - afterValidation
        totalMs := afterElaboration - start }
      monadLift (recordExpansionTiming timing)
      pure expr
  | _ => throwUnsupportedSyntax

end GqlMacro
