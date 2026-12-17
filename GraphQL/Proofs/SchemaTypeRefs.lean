import GraphQL.Schema.WellFormed

/-!
# `GraphQL.Proofs.SchemaTypeRefs`

The schema type-reference invariant: a well-formed schema reports no unresolved or
position-incompatible type reference anywhere in the same schema.
-/

namespace GraphQL.Schema

/-- A well-formed schema resolves every field and argument type reference. -/
theorem wellFormed_implies_typeReferencesWellFormed
    (schema : Schema)
    (hWellFormed : schema.wellFormed = true) :
    schema.typeReferencesWellFormed = true := by
  have hErrors : schema.errors = [] := by
    simpa [Schema.wellFormed] using hWellFormed
  -- `Schema.errors` concatenates its components, so an empty error list leaves each
  -- component empty; the second component is the type-reference list.
  have hTypeReferenceErrors : schema.typeReferenceErrors = [] := by
    rw [Schema.errors] at hErrors
    simp only [List.append_eq_nil_iff] at hErrors
    rcases hErrors with ⟨⟨⟨⟨⟨⟨⟨_, hTref⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    exact hTref
  rw [Schema.typeReferencesWellFormed, hTypeReferenceErrors]
  rfl

/-- A schema with a field return type and a field argument type: the query root is a declared
object whose one field returns the built-in scalar `String` and takes one non-null built-in
scalar `ID` argument. Both predicates accept it. -/
example :
    (let witness : Schema := {
      queryRoot := some "Query"
      types := [
        .object {
          name := "Query"
          fields := [
            { name := "lookup"
              typeRef := .named "String"
              arguments := [
                { name := "id"
                  typeRef := .nonNull (.named "ID") }
              ] }
          ]
        }
      ]
    }
    witness.wellFormed = true ∧ witness.typeReferencesWellFormed = true) := by
  decide

end GraphQL.Schema
