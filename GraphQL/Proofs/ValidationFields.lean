import GraphQL.Validation
import GraphQL.Validation.Fields
import GraphQL.Schema.WellFormed

/-!
# `GraphQL.Proofs.ValidationFields`

The field-existence invariant: a document accepted by the composed validator declares every
field occurrence on its static parent, including the `__typename` exception, together with a
concrete field-only witness document.
-/

theorem GraphQL.Validation.field_existence_sound (schema : GraphQL.Schema.Schema) (located : GraphQL.Language.LocatedDocument) (hSchema : schema.wellFormed = true) (hValid : GraphQL.Validation.validate schema located = .ok ()) : GraphQL.Validation.SelectedFieldsDeclaredOnParents schema located.document := by
  exact GraphQL.Validation.validateFields_sound schema located
    (GraphQL.Validation.validate_fields_of_validate_ok schema located hValid)

namespace GraphQL.Validation

open GraphQL.Language
open GraphQL.Schema

/-! ## A concrete field-only witness -/

/-- The witness schema's `Query` field: `lookup` returns `String` and accepts the optional
`Int` argument `a`. -/
private abbrev witnessLookupField : FieldDefinition :=
  { name := "lookup"
    typeRef := .named "String"
    arguments := [{ name := "a", typeRef := .named "Int" }] }

/-- The witness schema's `Query` field: `holder` returns the composite type `Holder`. -/
private abbrev witnessHolderField : FieldDefinition :=
  { name := "holder", typeRef := .named "Holder" }

/-- The `Holder` field the witness selects: `ok` returns `String`. -/
private abbrev witnessOkField : FieldDefinition :=
  { name := "ok", typeRef := .named "String" }

/-- The witness schema's query-root object type. -/
private abbrev witnessQueryType : ObjectTypeDefinition :=
  { name := "Query", fields := [witnessLookupField, witnessHolderField] }

/-- The witness schema's `Holder` object type. -/
private abbrev witnessHolderType : ObjectTypeDefinition :=
  { name := "Holder", fields := [witnessOkField] }

/-- The witness schema, whose query root is `Query`. -/
private abbrev witnessSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object witnessQueryType, .object witnessHolderType] }

/-- The `a: 1` argument of the witness's `lookup` field. -/
private abbrev witnessArgument : Argument :=
  { name := "a", value := .int "1" }

/-- The `ok` field nested under `holder`. -/
private abbrev witnessOkSelection : Selection :=
  .field none "ok" [] [] none

/-- The `holder { ok }` field of the witness query. -/
private abbrev witnessHolderSelection : Selection :=
  .field none "holder" [] [] (some [witnessOkSelection])

/-- The `lookup(a: 1)` field of the witness query. -/
private abbrev witnessLookupSelection : Selection :=
  .field none "lookup" [witnessArgument] [] none

/-- The operation `query { lookup(a: 1) holder { ok } }` denotes. -/
private abbrev witnessOperation : OperationDefinition :=
  { operationType := .query
    name := none
    variableDefinitions := []
    directives := []
    selectionSet := [witnessLookupSelection, witnessHolderSelection] }

/-- The document `query { lookup(a: 1) holder { ok } }` denotes. -/
private abbrev witnessDocument : Document :=
  { definitions := [.operation witnessOperation] }

/-- The witness document's position index. The field-only acceptance predicate requires a
resolved position for every supplied field argument; `lookup`'s `a` is the document's only
argument, at line 1, column 19 of the spelling `query { lookup(a: 1) holder { ok } }`. -/
private abbrev witnessPositions : List LocationStep → Option SourcePosition
  | [.definition 0, .selectionSet, .selection 0, .argument 0] => some ⟨1, 19⟩
  | _ => none

/-- The witness located document. -/
private abbrev witnessLocated : LocatedDocument :=
  LocatedDocument.mk witnessDocument witnessPositions

/-- The positions of the witness resolve the `lookup` argument. -/
private theorem witnessPositionArgument :
    witnessLocated.positionAt? [.definition 0, .selectionSet, .selection 0, .argument 0] =
      some ⟨1, 19⟩ := by
  decide

/-- The `lookup` field resolves on the query-root object type. -/
private theorem witnessLookupResolves :
    fieldResolvesOnParent witnessSchema (some "Query") "lookup" := by
  simp only [fieldResolvesOnParent]
  intro _
  decide

/-- The `holder` field resolves on the query-root object type. -/
private theorem witnessHolderResolves :
    fieldResolvesOnParent witnessSchema (some "Query") "holder" := by
  simp only [fieldResolvesOnParent]
  intro _
  decide

/-- The nested `ok` field resolves on `Holder`. -/
private theorem witnessOkResolves :
    fieldResolvesOnParent witnessSchema (some "Holder") "ok" := by
  simp only [fieldResolvesOnParent]
  intro _
  decide

/-- The operation's static parent is the schema's query-root object type. -/
private theorem witnessRootParent :
    operationRootParent witnessSchema .query = some "Query" := by
  decide

/-- The witness argument is accepted by the `lookup` field definition. -/
private theorem witnessLookupArguments :
    ArgumentsAccepted witnessSchema witnessLocated
      [.definition 0, .selectionSet, .selection 0] witnessLookupField [witnessArgument] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro index hindex
    have hzero : index = 0 := Nat.lt_one_iff.mp hindex
    subst hzero
    exact witnessPositionArgument ▸ rfl
  · simp
  · intro input hmem hrequired
    simp only [List.mem_singleton] at hmem
    subst hmem
    exact absurd hrequired (by decide)
  · intro index argument hargument
    cases index with
    | zero =>
      simp only [witnessArgument, List.getElem?_cons_zero, Option.some.injEq] at hargument
      subst hargument
      exact ⟨{ name := "a", typeRef := .named "Int" }, rfl, rfl⟩
    | succ index =>
      simp only [witnessArgument, List.getElem?_cons_succ, List.getElem?_nil] at hargument
      exact absurd hargument (by simp)

/-- The `holder` field accepts no arguments. -/
private theorem witnessHolderArguments :
    ArgumentsAccepted witnessSchema witnessLocated
      [.definition 0, .selectionSet, .selection 1] witnessHolderField [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro index hindex
    simp at hindex
  · exact List.nodup_nil
  · intro input hmem
    simp only [List.not_mem_nil] at hmem
  · intro index argument hargument
    simp only [List.getElem?_nil] at hargument
    exact absurd hargument (by simp)

/-- The `ok` field accepts no arguments. -/
private theorem witnessOkArguments :
    ArgumentsAccepted witnessSchema witnessLocated
      [.definition 0, .selectionSet, .selection 1, .selectionSet, .selection 0]
      witnessOkField [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro index hindex
    simp at hindex
  · exact List.nodup_nil
  · intro input hmem
    simp only [List.not_mem_nil] at hmem
  · intro index argument hargument
    simp only [List.getElem?_nil] at hargument
    exact absurd hargument (by simp)

/-- The `lookup` field definition is accepted on `Query`. -/
private theorem witnessLookupDefinitionAccepted :
    FieldDefinitionAccepted witnessSchema witnessLocated "Query"
      [.definition 0, .selectionSet, .selection 0] "lookup" [witnessArgument] none := by
  refine ⟨witnessLookupField, rfl, witnessLookupArguments, ?_⟩
  change none = none
  rfl

/-- The `holder` field definition is accepted on `Query` with its written nested set. -/
private theorem witnessHolderDefinitionAccepted :
    FieldDefinitionAccepted witnessSchema witnessLocated "Query"
      [.definition 0, .selectionSet, .selection 1] "holder" [] (some [witnessOkSelection]) := by
  refine ⟨witnessHolderField, rfl, witnessHolderArguments, ?_⟩
  change ∃ inner, some [witnessOkSelection] = some inner ∧ inner ≠ []
  exact ⟨_, rfl, by simp⟩

/-- The `ok` field definition is accepted on `Holder`. -/
private theorem witnessOkDefinitionAccepted :
    FieldDefinitionAccepted witnessSchema witnessLocated "Holder"
      [.definition 0, .selectionSet, .selection 1, .selectionSet, .selection 0]
      "ok" [] none := by
  refine ⟨witnessOkField, rfl, witnessOkArguments, ?_⟩
  change none = none
  rfl

/-- The root selection set of the witness is accepted. -/
private theorem witnessRootSelectionSetAccepted :
    SelectionSetAccepted witnessSchema witnessLocated (some "Query")
      [.definition 0, .selectionSet] 0
      [witnessLookupSelection, witnessHolderSelection] := by
  refine SelectionSetAccepted.cons (some "Query") [.definition 0, .selectionSet] 0
    witnessLookupSelection [witnessHolderSelection] ?_ ?_ ?_ ?_
  · simp [SelectionSetFieldOnly, SelectionFieldOnly]
  · decide
  · refine SelectionAccepted.fieldComposite "Query"
      [.definition 0, .selectionSet, .selection 0] none "lookup" [witnessArgument] [] ?_ ?_ ?_
    · rfl
    · decide
    · exact witnessLookupDefinitionAccepted
  · refine SelectionSetAccepted.cons (some "Query")
      [.definition 0, .selectionSet] 1 witnessHolderSelection [] ?_ ?_ ?_ ?_
    · simp [SelectionSetFieldOnly, SelectionFieldOnly]
    · decide
    · refine SelectionAccepted.fieldCompositeNested "Query"
        [.definition 0, .selectionSet, .selection 1] none "holder" [] []
        witnessHolderField [witnessOkSelection] ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · decide
      · rfl
      · exact witnessHolderArguments
      · change ∃ inner, some [witnessOkSelection] = some inner ∧ inner ≠ []
        exact ⟨_, rfl, by simp⟩
      · simp
      · refine SelectionSetAccepted.cons (some "Holder")
          [.definition 0, .selectionSet, .selection 1, .selectionSet] 0
          witnessOkSelection [] ?_ ?_ ?_ ?_
        · simp [SelectionSetFieldOnly, SelectionFieldOnly]
        · decide
        · refine SelectionAccepted.fieldComposite "Holder"
            [.definition 0, .selectionSet, .selection 1, .selectionSet, .selection 0]
            none "ok" [] [] ?_ ?_ ?_
          · rfl
          · decide
          · exact witnessOkDefinitionAccepted
        · exact SelectionSetAccepted.nil _ _ _
    · exact SelectionSetAccepted.nil _ _ _

/-- The witness document's single definition is accepted by the field layer. -/
private theorem witnessDefinitionAccepted :
    DefinitionAccepted witnessSchema witnessLocated 0 (.operation witnessOperation) := by
  refine ⟨rfl, rfl, ?_⟩
  rw [witnessRootParent]
  exact witnessRootSelectionSetAccepted

/-- The witness document is field-only accepted. -/
private theorem witnessFieldOnlyDocumentAccepted :
    FieldOnlyDocumentAccepted witnessSchema witnessLocated := by
  intro index definition hmem
  cases index with
  | zero =>
    have hmem' : some (Definition.operation witnessOperation) = some definition := by
      simpa [witnessLocated, witnessDocument] using hmem
    injection hmem' with hdefinition
    subst hdefinition
    exact witnessDefinitionAccepted
  | succ index =>
    simp at hmem

/-- The field layer accepts the witness document. -/
private theorem witnessFieldLayer :
    validateFields witnessSchema witnessLocated = .ok #[] :=
  validateFields_ok_of_fieldOnly witnessSchema witnessLocated
    witnessFieldOnlyDocumentAccepted

/-- Every operation of the witness declares no variable and uses none. -/
private theorem witnessNoVariables :
    validateVariables witnessSchema witnessLocated = .ok #[] := by
  refine validateVariables_ok_of_no_variables witnessSchema witnessLocated ?_ ?_
  · intro operation hmem
    have hmem' : operation = witnessOperation := by
      simpa [witnessLocated, witnessDocument] using hmem
    subst hmem'
    refine ⟨rfl, ?_, ?_⟩
    · simp [directivesNamesDeclared]
    · simp [selectionSetNamesDeclared, selectionNamesDeclared, argumentsNamesDeclared,
        valueNamesDeclared, directivesNamesDeclared]
  · intro fragment hmem
    simp only [List.mem_singleton, reduceCtorEq] at hmem

/-- The fragment layer accepts the witness document. -/
private theorem witnessFragmentLayer :
    validateFragments witnessSchema witnessLocated = .ok #[] := by
  refine validateFragments_ok_of_no_fragments witnessSchema witnessLocated ?_ ?_
  · intro operation hmem
    have hmem' : operation = witnessOperation := by
      simpa [witnessLocated, witnessDocument] using hmem
    subst hmem'
    simp [fieldOnlySelections, fieldOnlySelection]
  · intro fragment hmem
    simp only [List.mem_singleton, reduceCtorEq] at hmem

/-- The composed validator accepts the witness document. -/
private theorem witnessValid :
    validate witnessSchema witnessLocated = .ok () :=
  validate_ok_of_layers witnessSchema witnessLocated
    witnessFieldLayer witnessNoVariables witnessFragmentLayer

/-- The witness schema is well formed. -/
private theorem witnessSchemaWellFormed :
    witnessSchema.wellFormed = true := by
  decide

/-- A concrete instance of field existence: `query { lookup(a: 1) holder { ok } }` is accepted
by the composed validator against a schema whose `Query` root declares `lookup(a: Int): String`
and `holder: Holder`, and whose `Holder` declares `ok: String`. The root selection set carries
both fields, `lookup` and `holder` resolve on `Query`, the nested `ok` resolves on `Holder`, and
the `a` argument's position resolves. -/
theorem field_existence_sound_witness :
    witnessSchema.wellFormed = true ∧
      validate witnessSchema witnessLocated = .ok () ∧
      validateFields witnessSchema witnessLocated = .ok #[] ∧
      SelectedFieldsDeclaredOnParents witnessSchema witnessLocated.document ∧
      witnessLocated.positionAt? [.definition 0, .selectionSet, .selection 0, .argument 0] =
        some ⟨1, 19⟩ ∧
      operationRootParent witnessSchema .query = some "Query" ∧
      fieldResolvesOnParent witnessSchema (some "Query") "lookup" ∧
      fieldResolvesOnParent witnessSchema (some "Query") "holder" ∧
      fieldResolvesOnParent witnessSchema (some "Holder") "ok" ∧
      witnessLocated.document.definitions = [.operation witnessOperation] ∧
      witnessOperation.selectionSet =
        [.field none "lookup" [witnessArgument] [] none,
          .field none "holder" [] [] (some [.field none "ok" [] [] none])] := by
  refine ⟨witnessSchemaWellFormed, witnessValid, witnessFieldLayer, ?_,
    witnessPositionArgument, witnessRootParent, witnessLookupResolves,
    witnessHolderResolves, witnessOkResolves, rfl, rfl⟩
  exact GraphQL.Validation.field_existence_sound witnessSchema witnessLocated
    witnessSchemaWellFormed witnessValid

end GraphQL.Validation
