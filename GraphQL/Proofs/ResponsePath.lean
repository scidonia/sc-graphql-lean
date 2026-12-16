import GraphQL.Response

/-!
# `GraphQL.Proofs.ResponsePath`

The response-path invariant: a failed field decode reports either the current key alone or the
current key prepended to the entire path of the child decoder's failure.
-/

namespace GraphQL.Response

/-- A failed field decode reports the current key, or the failing child decoder's path with the
current key prepended. -/
theorem field_failure_path
    {α : Type} (name : String)
    (decode : Lean.Json → Except DecodeError α)
    (json : Lean.Json) (error : DecodeError)
    (hFailure : field name decode json = .error error) :
    error.path = #[.field name] ∨
      ∃ value innerError,
        member? json name = some value ∧
        decode value = .error innerError ∧
        error.path = #[.field name] ++ innerError.path := by
  unfold field at hFailure
  split at hFailure
  · split at hFailure
    · rename_i value hMember
      cases hDecode : decode value with
      | ok a =>
        rw [hDecode] at hFailure
        cases hFailure
      | error innerError =>
        rw [hDecode] at hFailure
        right
        refine ⟨value, innerError, hMember, hDecode, ?_⟩
        injection hFailure with h
        subst error
        rfl
    · rename_i hMember
      left
      injection hFailure with h
      subst error
      rfl
  · left
    injection hFailure with h
    subst error
    rfl

/-- A nested failure: decoding `{"parent": {"leaf": null}}` with `field "leaf" asString` fails at
`leaf`, and the enclosing `parent` failure prepends its key to the child decoder's path. -/
example :
    field "parent" (field "leaf" asString)
        (Lean.Json.mkObj [("parent", Lean.Json.mkObj [("leaf", Lean.Json.null)])]) =
      .error { path := #[.field "parent", .field "leaf"],
               message := "expected a JSON string" } ∧
    member? (Lean.Json.mkObj [("parent", Lean.Json.mkObj [("leaf", Lean.Json.null)])]) "parent" =
      some (Lean.Json.mkObj [("leaf", Lean.Json.null)]) ∧
    field "leaf" asString (Lean.Json.mkObj [("leaf", Lean.Json.null)]) =
      .error { path := #[.field "leaf"], message := "expected a JSON string" } ∧
    (#[.field "parent", .field "leaf"] : Path) =
      #[.field "parent"] ++ #[.field "leaf"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end GraphQL.Response
