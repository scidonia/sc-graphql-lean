import GraphQL.Validation.Variables

/-!
# Variable-validation checks

Actor: a downstream Lean module client that imports `GraphQL.Validation.Variables`,
parses executable GraphQL source with the public `GraphQL.Language.parseLocated`, and
calls the public `GraphQL.Validation.validateVariables` once per case.

Boundary: one invocation of `validateVariables schema located` for each case. The case
observes either the distinct `LocationPathFailure` or the complete ordered
`Array VariableError` values -- exact rule, name, and source position for every entry --
and a rejection is only accepted when the whole array matches.

The checks cover declaration and default validity; fragment-parameter declaration
validity, shadowing, and spread-argument scoping; variable scope as the owning
operation together with its transitively reachable fragments; allowed variable
positions under the recursive wrapper compatibility and default exception rules,
including direct `@oneOf` input-object fields and built-in and custom directive
arguments; and the exact source position every rejection carries. Schemas and source
text are inline; the checks are pure and deterministic, with no clock, network, mock,
or filesystem input.
-/

open GraphQL.Language
open GraphQL.Schema
open GraphQL.Validation

/-! ## Inline schema -/

/-- The sole query field. Its arguments supply every input location the cases use:
a required non-null integer without a default, a non-null integer with a default, a
list of non-null integers with an empty-list default, a plain integer list, a nested
integer list, and input-object arguments in three shapes. -/
private def searchField : FieldDefinition :=
  { name := "search"
    typeRef := .named "String"
    arguments :=
      [ { name := "required", typeRef := .nonNull (.named "Int") }
      , { name := "defaulted"
          typeRef := .nonNull (.named "Int")
          defaultValue := some (.int "0") }
      , { name := "items"
          typeRef := .list (.nonNull (.named "Int"))
          defaultValue := some (.list []) }
      , { name := "numbers", typeRef := .list (.named "Int") }
      , { name := "matrix", typeRef := .list (.list (.named "Int")) }
      , { name := "filter", typeRef := .named "Filter" }
      , { name := "nested", typeRef := .named "Nested" }
      , { name := "choice", typeRef := .named "Choice" } ] }

private def queryType : ObjectTypeDefinition :=
  { name := "Query", fields := [searchField] }

/-- A plain input object with a required field, an optional list, an enum field, and a
custom-scalar field. -/
private def filterType : InputObjectTypeDefinition :=
  { name := "Filter"
    inputFields :=
      [ { name := "required", typeRef := .nonNull (.named "Int") }
      , { name := "values", typeRef := .list (.nonNull (.named "Int")) }
      , { name := "color", typeRef := .named "Color" }
      , { name := "price", typeRef := .named "Money" } ] }

/-- An input object whose single field is wrapped in five list layers. -/
private def nestedType : InputObjectTypeDefinition :=
  { name := "Nested"
    inputFields :=
      [ { name := "inner"
          typeRef :=
            .list (.list (.list (.list (.list (.nonNull (.named "Int")))))) } ] }

private def colorType : EnumTypeDefinition :=
  { name := "Color", values := [{ name := "RED" }, { name := "BLUE" }] }

/-- An input object marked `@oneOf`, with two nullable fields and no defaults. -/
private def choiceType : InputObjectTypeDefinition :=
  { name := "Choice"
    directives := [{ name := "oneOf", arguments := [] }]
    inputFields :=
      [ { name := "int", typeRef := .named "Int" }
      , { name := "text", typeRef := .named "String" } ] }

/-- A schema with the query root, the input objects, a custom scalar, an enum, an
output object, and the custom directives whose argument locations the cases use. -/
private def variableSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object queryType
      , .inputObject filterType
      , .inputObject nestedType
      , .inputObject choiceType
      , .enum colorType
      , .scalar { name := "Money" }
      , .object { name := "Product" } ]
    directiveDefinitions :=
      [ { name := "flag"
          arguments := [{ name := "if", typeRef := .nonNull (.named "Boolean") }]
          locations :=
            [ .query
            , .field
            , .fragmentDefinition
            , .fragmentSpread
            , .inlineFragment ] }
      , { name := "priced"
          arguments := [{ name := "price", typeRef := .nonNull (.named "Money") }]
          locations := [.field] } ] }

/-- The schema of the fragment-argument cases: the query root has one `user`
field returning a `User` with `name` and `email` fields. -/
private def argumentQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields := [{ name := "user", typeRef := .named "User" }] }

private def argumentUserType : ObjectTypeDefinition :=
  { name := "User"
    fields :=
      [ { name := "name", typeRef := .named "String" }
      , { name := "email", typeRef := .named "String" } ] }

private def argumentSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object argumentQueryType, .object argumentUserType] }

/-! ## Observations -/

/-- Parse `source`, validate it against `schema`, and observe that the result is exactly
`expected`: a distinct `LocationPathFailure` is reported as a failure of this case, an
accepted document must return an empty array, and a rejected document's error array
must equal `expected` entry for entry, in reported order. -/
private def expectErrors
    (schema : Schema) (source : String) (expected : List VariableError) :
    Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateVariables schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      let actual := errors.toList
      if actual.length == expected.length &&
          (actual.zip expected).all (fun pair => decide (pair.1 = pair.2)) then
        .ok ()
      else
        .error s!"`{source}` reported {repr actual}, expected {repr expected}"

/-- One variable error observed as complete field values: the rule's constructor
name, the variable or parameter name, and the source position. -/
private structure VariableObservation where
  rule : String
  name : String
  position : SourcePosition
deriving Repr, DecidableEq

/-- The final dot-separated segment of a rendered value, which drops the module
qualification `repr` adds to a constructor. -/
private def lastRenderedSegment (text : String) : String :=
  match text.splitOn "." |>.getLast? with
  | some segment => segment
  | none => text

/-- The canonical constructor rendering of a value. -/
private def renderedLast {α : Type} [Repr α] (value : α) : String :=
  lastRenderedSegment s!"{repr value}"

/-- Observe each error by its complete field values. -/
private def observeVariable (error : VariableError) : VariableObservation :=
  { rule := renderedLast error.rule
    name := error.name
    position := error.position }

/-- Parse `source`, validate it against `schema`, and observe that the reported
errors have exactly the expected complete field values in order. -/
private def expectObservedErrors
    (schema : Schema) (source : String) (expected : List VariableObservation) :
    Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateVariables schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      let actual := errors.toList.map observeVariable
      if actual = expected then
        .ok ()
      else
        .error s!"`{source}` reported {repr actual}, expected {repr expected}"

/-! ## Declaration and default validity -/

private def acceptedDeclarationDefaults : Except String Unit :=
  expectErrors variableSchema
    "query Q($i: Int = 1, $e: [Int] = null, $c: Color = RED) { search(required: $i, numbers: $e, filter: {required: $i, color: $c}) }" []

private def acceptedInputObjectDefault : Except String Unit :=
  expectErrors variableSchema
    "query Q($f: Filter = {required: 1, price: \"9.99\"}, $m: Money = \"1.0\") { search(filter: $f) @priced(price: $m) }" []

private def acceptedNestedSingletonDefault : Except String Unit :=
  expectErrors variableSchema
    "query Q($filter: Nested = {inner: 1}) { search(nested: $filter) }" []

private def illTypedDefaultRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($n: Int = \"bad\") { search(required: $n) }"
    [{ rule := .defaultType, name := "n", position := { line := 1, column := 19 } }]

private def outputTypeDeclarationRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($p: Product) { search }"
    [ { rule := .nonInputType, name := "p", position := { line := 1, column := 9 } }
    , { rule := .unusedVariable, name := "p", position := { line := 1, column := 9 } } ]

private def duplicateDeclarationRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($n: Int, $n: Int) { search(defaulted: $n) }"
    [{ rule := .duplicateVariable, name := "n", position := { line := 1, column := 18 } }]

/-! ## Operation and fragment scope -/

private def directiveAndFragmentUsesAccepted : Except String Unit :=
  expectErrors variableSchema
    "query Q($opDir: Boolean!, $fieldDir: Boolean!, $listItem: Int!, $inputField: Int!, $fragDef: Boolean!, $spreadDir: Boolean!, $inlineDir: Boolean!, $gArg: Int!) @flag(if: $opDir) {\n  search(numbers: [$listItem], filter: {required: $inputField}) @flag(if: $fieldDir)\n  ...F @flag(if: $spreadDir)\n}\nfragment F on Query @flag(if: $fragDef) {\n  ... on Query @flag(if: $inlineDir) { search }\n  ...G\n}\nfragment G on Query { search(required: $gArg) }" []

private def fragmentBoundToOwningOperation : Except String Unit :=
  expectErrors variableSchema
    "query A($a: Int!) { ...F }\nquery B($b: Int!) { ...F }\nfragment F on Query { ...G }\nfragment G on Query { search(required: $a) }"
    [ { rule := .undefinedVariable, name := "a", position := { line := 4, column := 40 } }
    , { rule := .unusedVariable, name := "b", position := { line := 2, column := 9 } } ]

/-! ## Allowed variable positions -/

private def compatiblePositionsAccepted : Except String Unit :=
  expectErrors variableSchema
    "query Q($c: [Int!] = [1, 2], $d: [[Int!]]!, $m: Money = \"1.0\", $col: Color = RED, $f: Filter, $n: Int = 1, $p: Int = null, $v: Int = 1, $w: Int!, $flag: Boolean!) { search(numbers: $c, matrix: $d, required: $n, defaulted: $p, filter: $f) @priced(price: $m) @flag(if: $flag) colorFilter: search(filter: {color: $col}) oneOfDefault: search(choice: {int: $v}) oneOfNonNull: search(choice: {int: $w}) skipped: search @skip(if: $flag) }" []

private def nullDefaultAtNonNullLocationRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($n: Int = null) { search(required: $n) }"
    [{ rule := .disallowedPosition, name := "n", position := { line := 1, column := 44 } }]

private def listItemDefaultNotInheritedRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($nullable: Int) { search(items: [$nullable]) }"
    [{ rule := .disallowedPosition, name := "nullable", position := { line := 1, column := 42 } }]

private def listItemTypeMismatchRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($xs: [String]) { search(numbers: $xs) }"
    [{ rule := .disallowedPosition, name := "xs", position := { line := 1, column := 42 } }]

private def directiveArgumentTypeMismatchRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($flag: Boolean) { search @skip(if: $flag) }"
    [{ rule := .disallowedPosition, name := "flag", position := { line := 1, column := 44 } }]

private def oneOfDirectFieldRequiresNonNullRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($v: Int) { search(choice: { int: $v }) }"
    [{ rule := .disallowedPosition, name := "v", position := { line := 1, column := 42 } }]

private def inputObjectRequiredFieldRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($n: Int) { search(filter: {required: $n}) }"
    [{ rule := .disallowedPosition, name := "n", position := { line := 1, column := 46 } }]

private def customDirectiveArgumentTypeMismatchRefused : Except String Unit :=
  expectErrors variableSchema
    "query Q($flag: Boolean) { search @flag(if: $flag) }"
    [{ rule := .disallowedPosition, name := "flag", position := { line := 1, column := 44 } }]

/-! ## Fragment parameters and spread arguments -/

private def shadowedParameterAccepted : Except String Unit :=
  expectErrors argumentSchema
    "query Q($flag: Boolean!) {\n  user {\n    ...Card(flag: $flag)\n  }\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  email @include(if: $email)\n}"
    []

private def duplicateParameterRefused : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q {\n  user {\n    ...A\n  }\n}\n\nfragment A($x: Boolean = true, $x: Boolean) on User {\n  name\n}"
    [ { rule := "duplicateParameter"
        name := "x"
        position := { line := 7, column := 32 } } ]

private def nonInputParameterRefused : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q {\n  user {\n    ...A\n  }\n}\n\nfragment A($x: User) on User {\n  name\n}"
    [ { rule := "nonInputParameterType"
        name := "x"
        position := { line := 7, column := 12 } } ]

private def parameterDefaultTypeRefused : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q {\n  user {\n    ...A\n  }\n}\n\nfragment A($x: Boolean = 3) on User {\n  name\n}"
    [ { rule := "parameterDefaultType"
        name := "x"
        position := { line := 7, column := 26 } } ]

private def outOfScopeSpreadArgumentRefused : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q {\n  user {\n    ...A(x: $nope)\n  }\n}\n\nfragment A($x: Boolean) on User {\n  name\n}"
    [ { rule := "undefinedVariable"
        name := "nope"
        position := { line := 3, column := 13 } } ]

private def spreadArgumentPositionRefused : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q($v: Boolean) {\n  user {\n    ...A(x: $v)\n  }\n}\n\nfragment A($x: Boolean!) on User {\n  name @skip(if: $x)\n}"
    [ { rule := "disallowedPosition"
        name := "v"
        position := { line := 3, column := 13 } } ]

private def spreadArgumentOnlyUseAccepted : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q($v: Boolean!) {\n  user {\n    ...A(x: $v)\n  }\n}\n\nfragment A($x: Boolean!) on User {\n  name @skip(if: $x)\n}"
    []

private def bodyParameterWithoutOperationVariablesAccepted : Except String Unit :=
  expectObservedErrors argumentSchema
    "query Q {\n  user {\n    ...Card\n  }\n}\n\nfragment Card($flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n}"
    []

/-! ## Groups -/

private def checkDeclarations : List (String × Except String Unit) :=
  [ ("built-in and schema-declared input declarations with scalar, enum, and nullable defaults are accepted",
      acceptedDeclarationDefaults)
  , ("an input-object default with a custom-scalar field is accepted",
      acceptedInputObjectDefault)
  , ("a singleton default coerces through every list wrapper of the declared input-object field",
      acceptedNestedSingletonDefault)
  , ("an ill-typed default is refused at the default's first token",
      illTypedDefaultRefused)
  , ("an output-object declaration is refused as a non-input type and as unused",
      outputTypeDeclarationRefused)
  , ("a repeated declaration name is refused at the second declaration",
      duplicateDeclarationRefused)
  ]

private def checkScope : List (String × Except String Unit) :=
  [ ("distinct operation-owned variables each used once at directive, list, input-object, and transitive fragment locations are accepted",
      directiveAndFragmentUsesAccepted)
  , ("a fragment reused by two operations is checked against each operation's own declarations",
      fragmentBoundToOwningOperation)
  ]

private def checkPositions : List (String × Except String Unit) :=
  [ ("the wrapper, default, custom-type, OneOf, and directive argument locations accept compatible variables",
      compatiblePositionsAccepted)
  , ("a null default supplies no non-null default for a required location",
      nullDefaultAtNonNullLocationRefused)
  , ("an argument default does not carry into a list item's non-null location",
      listItemDefaultNotInheritedRefused)
  , ("a list variable whose item type differs from the location's item type is refused",
      listItemTypeMismatchRefused)
  , ("a nullable variable at a built-in directive's non-null argument is refused",
      directiveArgumentTypeMismatchRefused)
  , ("a nullable variable used directly as a OneOf field without a non-null default is refused",
      oneOfDirectFieldRequiresNonNullRefused)
  , ("a nullable variable at an ordinary input-object field's non-null location is refused",
      inputObjectRequiredFieldRefused)
  , ("a nullable variable at a schema-declared directive's non-null argument is refused",
      customDirectiveArgumentTypeMismatchRefused)
  ]

private def checkFragmentArguments : List (String × Except String Unit) :=
  [ ("a fragment parameter shadows an operation variable in the body while a spread argument reads the operation variable",
      shadowedParameterAccepted)
  , ("a repeated fragment parameter name is refused at the second parameter",
      duplicateParameterRefused)
  , ("an object type as a fragment parameter type is refused at the parameter",
      nonInputParameterRefused)
  , ("a fragment parameter default of the wrong type is refused at the default token",
      parameterDefaultTypeRefused)
  , ("a spread argument naming an undeclared variable is refused at its value token",
      outOfScopeSpreadArgumentRefused)
  , ("an operation variable that does not fit the target parameter's non-null location is refused at the spread argument",
      spreadArgumentPositionRefused)
  , ("an operation variable used only as a spread argument is not reported unused",
      spreadArgumentOnlyUseAccepted)
  , ("a fragment parameter is in scope in its body even when the operation declares no variables",
      bodyParameterWithoutOperationVariablesAccepted)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("Variable declarations and defaults validate against their declared types",
        checkDeclarations)
    , ("Variable scope is the owning operation and its reachable fragments", checkScope)
    , ("Variable uses are allowed at their locations under the wrapper and default rules",
        checkPositions)
    , ("Fragment parameters shadow operation variables and spread arguments read the enclosing scope",
        checkFragmentArguments)
    ]
  let mut failures := 0
  for (scenario, observations) in checks do
    IO.println s!"-- {scenario}"
    for (label, result) in observations do
      match result with
      | .ok () => IO.println s!"ok   {label}"
      | .error message =>
        failures := failures + 1
        IO.println s!"FAIL {label}: {message}"
  if failures == 0 then
    IO.println "all variable-validation checks passed"
  else
    IO.println s!"{failures} variable-validation check(s) failed"
    IO.Process.exit 1
