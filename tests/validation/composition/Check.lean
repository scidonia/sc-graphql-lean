import GraphQL.Validation
import GraphQL.Validation.Fields
import GraphQL.Validation.Variables
import GraphQL.Validation.Fragments

/-!
# Composed-validation checks

Actor: a downstream Lean module client that imports `GraphQL.Validation`, `GraphQL.Language`,
and the three layer validator modules, parses executable GraphQL source with the public
`GraphQL.Language.parseLocated`, and calls the public `GraphQL.Validation.validate` once per
case.

Boundary: one invocation of `validate schema located` for each case. Parsing the source and
building the inline schema are setup; a direct call to `validateFields`, `validateVariables`, or
`validateFragments` is an isolation control that proves which layer arrays are empty or
non-empty for the same input and binds the expected error to it. Each case observes the
complete `Except ValidationError Unit` result and, for a rejection, the
`ValidationError.layer` projection.

The checks cover each layer's isolated rejection with its complete typed error, the fixed
fields → variables → fragments priority returning the first rejecting layer's first error, the
all-accept path, fragment-argument document twins whose rejection is positioned at the spread
argument rather than a fragment body, and an unresolved location path preserved with its exact
path and originating layer. The last three cases update only a `LocatedDocument`'s public
`document` field and keep
its original position index, so a position the new document structure needs is absent. Schemas
and source text are inline; the checks are pure and deterministic, with no clock or network.
-/

open GraphQL.Language
open GraphQL.Schema
open GraphQL.Validation

/-! ## Inline schemas -/

private def holderType : ObjectTypeDefinition :=
  { name := "Holder"
    fields := [{ name := "ok", typeRef := .named "String" }] }

private def queryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "lookup"
          typeRef := .named "String"
          arguments :=
            [ { name := "a", typeRef := .named "Int" }
            , { name := "b", typeRef := .named "Int" } ] }
      , { name := "holder", typeRef := .named "Holder" } ] }

/-- The schema every case validates against: a query root with a two-argument leaf field and a
composite field whose object carries one leaf field. -/
private def compositionSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object queryType, .object holderType] }

/-- The schema of the variable-layer path case: `lookup` takes a list of `Int`, so the layer
reaches a list item's position inside the argument value. -/
private def listArgumentSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object
          { name := "Query"
            fields :=
              [ { name := "lookup"
                  typeRef := .named "String"
                  arguments := [{ name := "a", typeRef := .list (.named "Int") }] } ] } ] }

/-- The schema of the fragment-argument twins: the query root has one `user` field returning a
`User` with `name` and `email` fields. -/
private def fragmentArgumentQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields := [{ name := "user", typeRef := .named "User" }] }

private def fragmentArgumentUserType : ObjectTypeDefinition :=
  { name := "User"
    fields :=
      [ { name := "name", typeRef := .named "String" }
      , { name := "email", typeRef := .named "String" } ] }

private def fragmentArgumentSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object fragmentArgumentQueryType, .object fragmentArgumentUserType] }

/-- The schema of the cross-chain merge case: `container` is composite, and its two leaf fields
give the conflicting response key `x` a differing field name on each chain. -/
private def containerSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object
          { name := "Query"
            fields := [{ name := "container", typeRef := .named "Container" }] }
      , .object
          { name := "Container"
            fields :=
              [ { name := "value", typeRef := .named "String" }
              , { name := "count", typeRef := .named "Int" } ] } ] }

/-! ## Layer isolation controls -/

/-- What an isolation control requires of one layer's direct result for the same input. -/
private inductive LayerExpectation (α : Type) where
  /-- The layer's result is not controlled. -/
  | skip
  /-- The layer reports no rule error. -/
  | empty
  /-- The layer reports the given first error. -/
  | first (error : α)
  /-- The layer reports the given first error and at least one more. -/
  | atLeastTwo (first : α)

/-- Check one layer's direct result against its isolation control. A location-path failure is
reported as a control disagreement unless the layer is uncontrolled. -/
private def checkLayer {α : Type} [DecidableEq α] [Repr α] (layerName : String)
    (expectation : LayerExpectation α) (result : Except LocationPathFailure (Array α)) :
    Except String Unit :=
  match expectation, result with
  | .skip, _ => .ok ()
  | .empty, .ok errors =>
    if errors.isEmpty then .ok ()
    else
      .error s!"the {layerName} layer reported {errors.size} error(s); the isolation control requires an empty array"
  | .empty, .error failure =>
    .error s!"the {layerName} layer failed at the location path {repr failure.path}; the isolation control requires an empty array"
  | .first expected, .ok errors =>
    match errors[0]? with
    | none =>
      .error s!"the {layerName} layer reported no errors; the isolation control binds {repr expected}"
    | some actual =>
      if decide (actual = expected) then .ok ()
      else
        .error s!"the {layerName} layer's first error is {repr actual}; the isolation control binds {repr expected}"
  | .atLeastTwo expected, .ok errors =>
    match errors[0]? with
    | none =>
      .error s!"the {layerName} layer reported no errors; the isolation control binds {repr expected} first of at least two"
    | some actual =>
      if decide (actual = expected) && errors.size >= 2 then .ok ()
      else
        .error s!"the {layerName} layer's first error is {repr actual} among {errors.size}; the isolation control binds {repr expected} first of at least two"
  | _, .error failure =>
    .error s!"the {layerName} layer failed at the location path {repr failure.path}; the isolation control requires a rule-error array"

/-- The isolation controls of one source: what each layer reports for that same input. A layer
left `.skip` is not controlled. -/
private structure SourceControl where
  fields : LayerExpectation FieldError := .skip
  variables : LayerExpectation VariableError := .skip
  fragments : LayerExpectation FragmentError := .skip

private def SourceControl.check (control : SourceControl) (schema : Schema)
    (located : LocatedDocument) : Except String Unit :=
  match checkLayer "field" control.fields (validateFields schema located),
      checkLayer "variable" control.variables (validateVariables schema located),
      checkLayer "fragment" control.fragments (validateFragments schema located) with
  | .ok (), .ok (), .ok () => .ok ()
  | .error message, _, _ => .error message
  | _, .error message, _ => .error message
  | _, _, .error message => .error message

/-! ## Result observations -/

/-- Whether two composed results are the same acceptance or the same rejection. -/
private def sameResult (actual expected : Except ValidationError Unit) : Bool :=
  match actual, expected with
  | .ok (), .ok () => true
  | .error actual, .error expected => decide (actual = expected)
  | _, _ => false

private def describe (result : Except ValidationError Unit) : String :=
  match result with
  | .ok () => "`.ok ()`"
  | .error error => s!"{repr error}"

private def parseSource (source : String) : Except String LocatedDocument :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located => .ok located

/-- Replace the public `document` of `indexed` with `different`'s, retaining the original
position index. -/
private def withDifferentDocument (indexed different : LocatedDocument) : LocatedDocument :=
  { indexed with document := different.document }

/-- Require one `validate` call on `located` to return exactly `expected`, after the given
controls hold for the same input, and observe `layer` independently of the returned payload. -/
private def expectResult (schema : Schema) (control : Option SourceControl)
    (located : LocatedDocument) (expected : Except ValidationError Unit)
    (layer : Option ValidationLayer) : Except String Unit :=
  let controlled : Except String Unit :=
    match control with
    | none => .ok ()
    | some control => control.check schema located
  match controlled with
  | .error message => .error s!"the isolation control disagrees: {message}"
  | .ok () =>
    let actual := validate schema located
    if sameResult actual expected then
      match layer, actual with
      | none, _ => .ok ()
      | some expectedLayer, .error error =>
        if decide (error.layer = expectedLayer) then .ok ()
        else .error s!"the rejection's layer is {repr error.layer}; expected {repr expectedLayer}"
      | some _, .ok () => .error "the result is `.ok ()`; the case expects a rejection"
    else
      .error s!"`validate` returned {describe actual}; expected {describe expected}"

/-- Parse `source` and require `expectResult` for it. -/
private def expectComposed (schema : Schema) (source : String) (control : SourceControl)
    (expected : Except ValidationError Unit) (layer : Option ValidationLayer) :
    Except String Unit :=
  match parseSource source with
  | .error message => .error message
  | .ok located => expectResult schema (some control) located expected layer

/-- Require `expectResult` for the document that keeps `indexed`'s position index but carries
`different`'s structure, under its own schema and controls. -/
private def expectSwapped (schema : Schema) (indexed different : String)
    (control : Option SourceControl) (expected : ValidationError)
    (layer : ValidationLayer) : Except String Unit :=
  match parseSource indexed, parseSource different with
  | .ok index, .ok differentLocated =>
    expectResult schema control (withDifferentDocument index differentLocated) (.error expected)
      (some layer)
  | .error message, _ => .error message
  | _, .error message => .error message

/-! ## Expected first errors -/

private def missingFieldError : FieldError :=
  { rule := .fieldExists
    subject := .field "missing"
    position := { line := 1, column := 9 } }

private def firstUndefinedVariableError : VariableError :=
  { rule := .undefinedVariable
    name := "first"
    position := { line := 1, column := 19 } }

private def firstMissingSpreadError : FragmentError :=
  { rule := .spreadTargetExists
    subject := .fragmentSpread "First"
    position := { line := 1, column := 9 } }

private def absentAfterMissingError : VariableError :=
  { rule := .undefinedVariable
    name := "absent"
    position := { line := 1, column := 20 } }

private def ghostAfterMissingError : FragmentError :=
  { rule := .spreadTargetExists
    subject := .fragmentSpread "Ghost"
    position := { line := 1, column := 29 } }

private def absentAfterLookupError : VariableError :=
  { rule := .undefinedVariable
    name := "absent"
    position := { line := 1, column := 19 } }

private def ghostAfterLookupError : FragmentError :=
  { rule := .spreadTargetExists
    subject := .fragmentSpread "Ghost"
    position := { line := 1, column := 28 } }

private def containerMergeFieldError : FieldError :=
  { rule := .fieldMerge
    subject := .field "x"
    position := { line := 25, column := 3 } }

private def containerMergeFragmentError : FragmentError :=
  { rule := .fieldMerge
    subject :=
      .field "x"
        [.namedFragment "F", .namedFragment "FA", .namedFragment "A"]
        [.namedFragment "G", .namedFragment "GB", .namedFragment "B"]
    position := { line := 25, column := 3 } }

/-! ## Isolated layer rejections -/

private def missingFieldRejected : Except String Unit :=
  expectComposed compositionSchema "query { missing alsoMissing }"
    { fields := .atLeastTwo missingFieldError
      variables := .empty
      fragments := .empty }
    (.error (.fields missingFieldError))
    (some .fields)

private def undefinedVariableRejected : Except String Unit :=
  expectComposed compositionSchema "query { lookup(a: $first, b: $second) }"
    { fields := .empty
      variables := .atLeastTwo firstUndefinedVariableError
      fragments := .empty }
    (.error (.variables firstUndefinedVariableError))
    (some .variables)

private def missingSpreadRejected : Except String Unit :=
  expectComposed compositionSchema "query { ...First ...Second }"
    { fields := .empty
      variables := .empty
      fragments := .atLeastTwo firstMissingSpreadError }
    (.error (.fragments firstMissingSpreadError))
    (some .fragments)

/-! ## Layer priority -/

private def fieldPriorityRejected : Except String Unit :=
  expectComposed compositionSchema "query { missing(a: $absent) ...Ghost }"
    { fields := .first missingFieldError
      variables := .first absentAfterMissingError
      fragments := .first ghostAfterMissingError }
    (.error (.fields missingFieldError))
    (some .fields)

private def variablePriorityRejected : Except String Unit :=
  expectComposed compositionSchema "query { lookup(a: $absent) ...Ghost }"
    { fields := .empty
      variables := .first absentAfterLookupError
      fragments := .first ghostAfterLookupError }
    (.error (.variables absentAfterLookupError))
    (some .variables)

/-- The cross-chain document of the shared merge fixture: two named-fragment chains contribute
the same composite response field, and the nested `x` selections disagree. -/
private def crossChainSource : String :=
  "query {\n  ...F\n  ...G\n}\nfragment F on Query {\n  ...FA\n}\nfragment FA on Query {\n  container {\n    ...A\n  }\n}\nfragment A on Container {\n  x: value\n}\nfragment G on Query {\n  ...GB\n}\nfragment GB on Query {\n  container {\n    ...B\n  }\n}\nfragment B on Container {\n  x: count\n}"

private def crossChainPriorityRejected : Except String Unit :=
  expectComposed containerSchema crossChainSource
    { fields := .first containerMergeFieldError
      variables := .empty
      fragments := .first containerMergeFragmentError }
    (.error (.fields containerMergeFieldError))
    (some .fields)

private def acceptedDocument : Except String Unit :=
  expectComposed compositionSchema "query { lookup(a: 1) holder { ok } }"
    { fields := .empty
      variables := .empty
      fragments := .empty }
    (.ok ())
    none

private def builtinDirectivePlacementAccepted : Except String Unit :=
  expectComposed compositionSchema
    "query {\n  lookup(a: 1) @skip(if: false) @include(if: true)\n  holder @skip(if: false) {\n    ok\n    ...F @skip(if: false) @include(if: true)\n    ... on Holder @include(if: true) { ok }\n  }\n}\nfragment F on Holder { ok }"
    { fields := .empty
      variables := .empty
      fragments := .empty }
    (.ok ())
    none

/-! ## Unresolved location paths -/

private def unresolvedFieldFailure : ValidationError :=
  .locationPathFailure .fields
    { path :=
        [ .definition 0
        , .selectionSet
        , .selection 0
        , .selectionSet
        , .selection 0 ] }

private def unresolvedVariableFailure : ValidationError :=
  .locationPathFailure .variables
    { path :=
        [ .definition 0
        , .selectionSet
        , .selection 0
        , .argument 0
        , .value
        , .listItem 0 ] }

private def unresolvedFragmentFailure : ValidationError :=
  .locationPathFailure .fragments
    { path :=
        [ .definition 0
        , .selectionSet
        , .selection 0
        , .selectionSet
        , .selection 0 ] }

private def unresolvedFieldPath : Except String Unit :=
  expectSwapped compositionSchema "query { holder }" "query { holder { missing } }"
    none unresolvedFieldFailure .fields

private def unresolvedVariablePath : Except String Unit :=
  expectSwapped listArgumentSchema "query { lookup(a: []) }" "query { lookup(a: [$absent]) }"
    (some { fields := .empty, fragments := .empty })
    unresolvedVariableFailure .variables

private def unresolvedFragmentPath : Except String Unit :=
  expectSwapped compositionSchema "query { holder }" "query { holder { ...Missing } }"
    none unresolvedFragmentFailure .fragments

/-! ## Fragment-argument layer order -/

/-- The well-formed document whose fragment parameter shadows the operation variable in
the body, while the spread argument reads the operation variable. -/
private def wellFormedFragmentArgumentsSource : String :=
  "query Q($flag: Boolean!) {\n  user {\n    ...Card(flag: $flag)\n  }\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  email @include(if: $email)\n}"

/-- The mixed twin: a spread argument supplies an undeclared variable and names no
declared parameter. -/
private def mixedFragmentArgumentsSource : String :=
  "query Q($flag: Boolean!) {\n  user {\n    ...Card(flag: $flag, x: $nope)\n  }\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  email @include(if: $email)\n}"

private def mixedFragmentArgumentError : VariableError :=
  { rule := .undefinedVariable
    name := "nope"
    position := { line := 3, column := 29 } }

private def wellFormedFragmentArgumentsAccepted : Except String Unit :=
  expectComposed fragmentArgumentSchema wellFormedFragmentArgumentsSource
    { fields := .empty }
    (.ok ())
    none

private def mixedFragmentArgumentsRejected : Except String Unit :=
  expectComposed fragmentArgumentSchema mixedFragmentArgumentsSource
    { fields := .empty }
    (.error (.variables mixedFragmentArgumentError))
    (some .variables)

/-! ## Check groups -/

private def checkIsolatedRejections : List (String × Except String Unit) :=
  [ ("an undeclared field is returned as the field layer's complete first error",
      missingFieldRejected)
  , ("an undefined variable is returned as the variable layer's complete first error",
      undefinedVariableRejected)
  , ("a spread with no definition is returned as the fragment layer's complete first error",
      missingSpreadRejected)
  ]

private def checkLayerPriority : List (String × Except String Unit) :=
  [ ("a document all three layers refuse returns the field layer's first error",
      fieldPriorityRejected)
  , ("a field-accepted document refused by variables and fragments returns the variable layer's first error",
      variablePriorityRejected)
  , ("a response key merged across two fragment chains is refused by the field layer first",
      crossChainPriorityRejected)
  , ("a document every layer accepts returns `.ok ()`",
      acceptedDocument)
  , ("an operation applying @skip and @include on fields, a fragment spread, and an inline fragment is accepted",
      builtinDirectivePlacementAccepted)
  ]

private def checkLocationPaths : List (String × Except String Unit) :=
  [ ("an unresolved field-layer position is reported with its exact path and layer",
      unresolvedFieldPath)
  , ("an unresolved variable-layer position is reported with its exact path and layer",
      unresolvedVariablePath)
  , ("an unresolved fragment-layer position is reported with its exact path and layer",
      unresolvedFragmentPath)
  ]

private def checkFragmentArguments : List (String × Except String Unit) :=
  [ ("a well-formed fragment-argument document is accepted by every layer",
      wellFormedFragmentArgumentsAccepted)
  , ("a mixed fragment-argument document is rejected by the variable layer at the spread-argument reference",
      mixedFragmentArgumentsRejected)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("Each layer's isolated rejection is preserved as its complete typed error",
        checkIsolatedRejections)
    , ("The first rejecting layer wins with its own first error", checkLayerPriority)
    , ("An unresolved location path stops the check with its exact path and layer",
        checkLocationPaths)
    , ("Fragment-argument documents cross the composed layers at the spread-argument reference",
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
    IO.println "all composed-validation checks passed"
  else
    IO.println s!"{failures} composed-validation check(s) failed"
    IO.Process.exit 1
