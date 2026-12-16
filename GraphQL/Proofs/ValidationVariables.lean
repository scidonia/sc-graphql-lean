import GraphQL.Validation.Variables

/-!
# `GraphQL.Proofs.ValidationVariables`

The variable-scope invariant: a document that passes variable validation uses only the
variables its operations declare, together with a concrete witness document.
-/

namespace GraphQL.Proofs.ValidationVariables

open GraphQL.Language
open GraphQL.Schema

/-- The witness schema's query-root object: one `search` field whose `required`
argument is a non-null `Int`. -/
private def witnessQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "search"
          typeRef := .named "String"
          arguments := [{ name := "required", typeRef := .nonNull (.named "Int") }] } ] }

/-- The witness schema, whose query root is `Query`. -/
private abbrev witnessSchema : Schema :=
  { queryRoot := some "Query", types := [.object witnessQueryType] }

/-- The operation that `query Q($id: Int!) { search(required: $id) }` parses to. -/
private abbrev witnessOperation : OperationDefinition :=
  { operationType := .query
    name := some "Q"
    variableDefinitions :=
      [{ name := "id"
         typeRef := .nonNull (.named "Int")
         defaultValue := none
         directives := [] }]
    directives := []
    selectionSet :=
      [.field none "search" [{ name := "required", value := .variable "id" }] [] none] }

/-- The document that `query Q($id: Int!) { search(required: $id) }` parses to. -/
private abbrev witnessDocument : Document :=
  { definitions := [.operation witnessOperation] }

/-- The witness located document. Validation of an accepted document never queries the
position index, so the witness carries none. -/
private abbrev witnessLocated : LocatedDocument :=
  LocatedDocument.mk witnessDocument (fun _ => none)

/-- The name and argument list of a field selection, or `none` for any other selection. -/
private def fieldSelection? : Selection → Option (String × List Argument)
  | .field _ name arguments _ _ => some (name, arguments)
  | _ => none

/-- A validated operation uses only the variables it declares. -/
theorem validated_operations_use_declared_variables
    (schema : GraphQL.Schema.Schema)
    (located : GraphQL.Language.LocatedDocument)
    (h : GraphQL.Validation.validateVariables schema located = .ok #[]) :
    GraphQL.Validation.operationVariableReferencesDeclared located.document :=
  GraphQL.Validation.validateVariablesSound schema located h

/-- A concrete instance: `query Q($id: Int!) { search(required: $id) }` parses to the
witness document, validates against the witness schema, and uses the operation's own
declared `id` variable at the `required` argument of its own `search` field. -/
theorem query_id_declared_variable_witness :
    GraphQL.Language.parse "query Q($id: Int!) { search(required: $id) }" =
        .ok witnessLocated.document ∧
      GraphQL.Validation.validateVariables witnessSchema witnessLocated = .ok #[] ∧
      GraphQL.Validation.operationVariableReferencesDeclared witnessLocated.document ∧
      ∃ operation : OperationDefinition,
        Definition.operation operation ∈ witnessLocated.document.definitions ∧
          (∃ variableDefinition ∈ operation.variableDefinitions,
            variableDefinition.name = "id") ∧
          (∃ selection ∈ operation.selectionSet,
            fieldSelection? selection =
              some ("search", [{ name := "required", value := .variable "id" }])) := by
  have hValidate : GraphQL.Validation.validateVariables witnessSchema witnessLocated = .ok #[] :=
    rfl
  refine ⟨GraphQL.Language.parse_query_Q_id, hValidate, ?_, ?_⟩
  · exact validated_operations_use_declared_variables witnessSchema witnessLocated hValidate
  · refine ⟨witnessOperation, ?_, ?_, ?_⟩
    · exact List.mem_singleton_self (Definition.operation witnessOperation)
    · exact ⟨_, List.mem_singleton_self _, rfl⟩
    · exact ⟨Selection.field none "search"
          [{ name := "required", value := .variable "id" }] [] none,
        List.mem_singleton_self _, rfl⟩

end GraphQL.Proofs.ValidationVariables
