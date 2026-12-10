import GraphQL.Protocol.Http

/-!
# `GraphQL.Proofs.HttpGet`

A GET request is never produced for a selected mutation: when a request selects a unique
operation and that operation is a mutation, `getRequest` returns
`GetRequestError.mutationOverGet` instead of an `Http.Request`.
-/

namespace GraphQL.Protocol.Http

/-- `getRequest` refuses a request whose uniquely selected operation is a mutation. The premise
states the selection rule the mapping applies: the document's operations are its operation
definitions with the fragments removed, and a request selects the sole operation its
`operationName` names, or the document's sole operation when it names none. -/
theorem getRequest_rejects_selected_mutation
    (url : _root_.Http.Url) (request : Request)
    (operation : GraphQL.Language.OperationDefinition)
    (hSelected :
      let operations := request.document.definitions.filterMap fun definition =>
        match definition with
        | .operation candidate => some candidate
        | .fragment _ => none
      match request.operationName with
      | some name =>
          operations.filter (fun candidate => candidate.name == some name) = [operation]
      | none => operations = [operation])
    (hMutation : operation.operationType = .mutation) :
    getRequest url request = .error .mutationOverGet := by
  simp only [getRequest]
  split
  · -- The selector found an operation, so it is the one the premise names.
    rename_i operation' heq
    change (let operations := request.document.definitions.filterMap fun definition =>
        match definition with
        | .operation candidate => some candidate
        | .fragment _ => none
      match request.operationName with
      | some name =>
          match operations.filter (fun candidate => candidate.name == some name) with
          | [candidate] => some candidate
          | _ => none
      | none =>
          match operations with
          | [candidate] => some candidate
          | _ => none) = some operation' at heq
    dsimp only at hSelected heq
    cases hname : request.operationName
    · rw [hname] at hSelected heq
      simp only [hSelected] at heq
      injection heq with h
      subst operation'
      rw [hMutation]
    · rw [hname] at hSelected heq
      simp only [hSelected] at heq
      injection heq with h
      subst operation'
      rw [hMutation]
  · -- The selector found no operation, which contradicts the premise.
    rename_i heq
    change (let operations := request.document.definitions.filterMap fun definition =>
        match definition with
        | .operation candidate => some candidate
        | .fragment _ => none
      match request.operationName with
      | some name =>
          match operations.filter (fun candidate => candidate.name == some name) with
          | [candidate] => some candidate
          | _ => none
      | none =>
          match operations with
          | [candidate] => some candidate
          | _ => none) = none at heq
    dsimp only at hSelected heq
    cases hname : request.operationName
    · rw [hname] at hSelected heq
      simp only [hSelected] at heq
      simp at heq
    · rw [hname] at hSelected heq
      simp only [hSelected] at heq
      simp at heq

/-- A concrete request for the mutation `SetHero` is refused over GET: the document has that one
operation, no fragments, and the request names no operation. -/
example :
    getRequest
        { scheme := "https", host := "example.com", path := "/graphql" }
        { document :=
            { definitions :=
                [.operation
                  { operationType := .mutation
                    name := some "SetHero"
                    variableDefinitions := []
                    directives := []
                    selectionSet := [.field none "hero" [] [] none] }] }
          operationName := none }
      = .error .mutationOverGet :=
  getRequest_rejects_selected_mutation _ _
    { operationType := .mutation
      name := some "SetHero"
      variableDefinitions := []
      directives := []
      selectionSet := [.field none "hero" [] [] none] }
    rfl rfl

end GraphQL.Protocol.Http
