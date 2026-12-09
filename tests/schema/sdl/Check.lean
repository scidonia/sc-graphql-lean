import GraphQL.Schema.SDL

/-!
# Schema SDL parser checks

Actor: a downstream Lean consumer parsing SDL.

Boundary: the public `GraphQL.Schema.SDL.parse`.

The check gives `parse` the grammar-valid, non-empty source
`schema { query: RootQuery mutation: RootMutation subscription: RootSubscription }` and observes
that the returned model binds each declared root operation type name to its corresponding field.
The parser is pure and deterministic; no clock, network, or file is involved.
-/

open GraphQL.Schema

/-- The grammar-valid schema definition naming every root operation type. -/
private def explicitRootSource : String :=
  "schema { query: RootQuery mutation: RootMutation subscription: RootSubscription }"

/-- The consumer parses the source and observes the schema's root operation type names. -/
private def checkExplicitRoots : Except String Unit :=
  match SDL.parse explicitRootSource with
  | .error error =>
      .error s!"SDL.parse refused the grammar-valid schema definition: {error.message} at \
        line {error.position.line}, column {error.position.column}"
  | .ok schema =>
      let actual := (schema.queryRoot, schema.mutationRoot, schema.subscriptionRoot)
      let expected := (some "RootQuery", some "RootMutation", some "RootSubscription")
      if actual == expected then .ok ()
      else .error s!"the parsed schema binds the roots to {repr actual}, expected {repr expected}"

def main : IO Unit := do
  IO.println "-- A downstream consumer parses explicit schema root operation types"
  match checkExplicitRoots with
  | .ok () => IO.println "ok   the parsed schema binds each declared root operation type"
  | .error message =>
      IO.println s!"FAIL the parsed schema binds each declared root operation type: {message}"
      IO.Process.exit 1
  IO.println "all schema SDL checks passed"
