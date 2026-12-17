import GraphQL.Validation.Fragments

/-!
# Fragment-validation checks

Actor: a downstream Lean module client that imports `GraphQL.Validation.Fragments`,
parses executable GraphQL source with the public `GraphQL.Language.parseLocated`
for validator cases and `GraphQL.Language.parse` for the spread-graph helper
cases, and calls exactly one public entry point per case.

Boundary: one invocation of `validateFragments schema located` for a validator
case, or one call of `fragmentGraphAcyclic` for a helper case. The observation
is the returned typed result, compared as complete `FragmentError` values
(rule, typed subject including both origin chains, and exact source position),
or the returned predicate value.

The checks cover type-condition validity for inline fragments, named spreads,
and fragment definitions under present, absent, and unresolved static parents;
spread applicability, including the interface that implements the parent
interface without an implementing object and an untyped inline fragment on an
abstract parent with no possible object types; spread-target resolution,
document-wide definition targeting, and duplicate fragment names; spread
argument matching against the target fragment's parameters and unused
parameter detection in emission order; the fragment-spread graph's acyclicity
predicate and the validator's cycle rejection position; and fragment-driven
field merging with
each pair side's origin chain retained through nested comparisons, including a
same-shape field-name conflict, a same-field argument conflict, and response
keys shared by mutually exclusive object parents, accepted when their response
shapes agree and refused when they differ. Schemas and source text are inline;
the checks are pure and deterministic, with no clock or network.
-/

open GraphQL.Language
open GraphQL.Schema
open GraphQL.Validation

/-! ## Inline schema -/

/-- The query root the fragment checks select through. -/
private def fragmentQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "node", typeRef := .named "Node" }
      , { name := "known", typeRef := .named "String" }
      , { name := "dog", typeRef := .named "Dog" }
      , { name := "result", typeRef := .named "SearchResult" }
      , { name := "container", typeRef := .named "Container" }
      , { name := "value", typeRef := .named "String" }
      , { name := "count", typeRef := .named "Int" }
      , { name := "user", typeRef := .named "User" } ] }

/-- An interface that no declared object implements. -/
private def fragmentNodeType : InterfaceTypeDefinition :=
  { name := "Node"
    fields := [{ name := "id", typeRef := .named "ID" }] }

/-- An interface that implements `Node` and that no declared object implements. -/
private def fragmentResourceType : InterfaceTypeDefinition :=
  { name := "Resource"
    interfaces := ["Node"]
    fields :=
      [ { name := "id", typeRef := .named "ID" }
      , { name := "url", typeRef := .named "String" } ] }

/-- One of the two disjoint object types the applicability checks spread between. -/
private def fragmentDogType : ObjectTypeDefinition :=
  { name := "Dog"
    fields :=
      [ { name := "name"
          typeRef := .named "String"
          arguments := [{ name := "language", typeRef := .named "String" }] } ] }

/-- The other disjoint object type, whose `name` and `title` fields both return `String`. -/
private def fragmentCatType : ObjectTypeDefinition :=
  { name := "Cat"
    fields :=
      [ { name := "name", typeRef := .named "String" }
      , { name := "title"
          typeRef := .named "String"
          arguments := [{ name := "format", typeRef := .named "String" }] } ] }

/-- A composite object with the leaf fields nested merge comparisons select. -/
private def fragmentContainerType : ObjectTypeDefinition :=
  { name := "Container"
    fields :=
      [ { name := "value"
          typeRef := .named "String"
          arguments := [{ name := "arg", typeRef := .named "String" }] }
      , { name := "otherValue", typeRef := .named "String" }
      , { name := "count", typeRef := .named "Int" } ] }

/-- The union whose two object members the mutual-exclusion observation selects. -/
private def fragmentSearchResultType : UnionTypeDefinition :=
  { name := "SearchResult"
    members := ["Dog", "Cat"] }

/-- The object type the fragment-argument cases spread onto, with the leaf
fields those fragment bodies select. -/
private def fragmentUserType : ObjectTypeDefinition :=
  { name := "User"
    fields :=
      [ { name := "name", typeRef := .named "String" }
      , { name := "email", typeRef := .named "String" } ] }

/-- The shared schema: `Query` is the query root, `Node` and `Resource` have no
implementing object, and `NotComposite`, `OuterMissing`, and `InnerMissing` are
undeclared. -/
private def fragmentSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object fragmentQueryType
      , .interface fragmentNodeType
      , .interface fragmentResourceType
      , .object fragmentDogType
      , .object fragmentCatType
      , .object fragmentContainerType
      , .union fragmentSearchResultType
      , .object fragmentUserType ] }

/-- The shared schema with no query root. -/
private def rootlessFragmentSchema : Schema :=
  { fragmentSchema with queryRoot := none }

/-- The `Cat` object type with the response-shape case's additional `count` field,
which returns `Int` where the `Dog` field paired with it returns `String`. -/
private def fragmentShapeMismatchCatType : ObjectTypeDefinition :=
  { fragmentCatType with
    fields := fragmentCatType.fields ++ [{ name := "count", typeRef := .named "Int" }] }

/-- The shared schema with `Cat` additionally declaring `count: Int`. -/
private def fragmentShapeMismatchSchema : Schema :=
  { fragmentSchema with
    types :=
      fragmentSchema.types.map fun definition =>
        match definition with
        | .object object =>
          .object (if object.name = "Cat" then fragmentShapeMismatchCatType else object)
        | other => other }

/-! ## Observations -/

/-- Parse `source`, validate it against `schema`, and observe that the reported
errors are exactly `expected`, compared as complete `FragmentError` values:
rule, typed subject including both origin chains, and source position. -/
private def expectErrors
    (schema : Schema) (source : String) (expected : List FragmentError) :
    Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateFragments schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      let actual := errors.toList
      if actual = expected then
        .ok ()
      else
        .error s!"`{source}` reported {repr actual}, expected {repr expected}"

/-- One fragment error observed as complete field values: the rule's
constructor name, the full typed subject rendering, and the source position. -/
private structure FragmentObservation where
  rule : String
  subject : String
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
private def observeFragment (error : FragmentError) : FragmentObservation :=
  { rule := renderedLast error.rule
    subject := renderedLast error.subject
    position := error.position }

/-- Parse `source`, validate it against `schema`, and observe that the reported
errors have exactly the expected complete field values in order. -/
private def expectObservedErrors
    (schema : Schema) (source : String) (expected : List FragmentObservation) :
    Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateFragments schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      let actual := errors.toList.map observeFragment
      if actual = expected then
        .ok ()
      else
        .error s!"`{source}` reported {repr actual}, expected {repr expected}"

/-- Parse `source` and observe that the public `fragmentGraphAcyclic` helper
reports `expected`. -/
private def expectAcyclic (source : String) (expected : Bool) : Except String Unit :=
  match parse source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok document =>
    let actual := fragmentGraphAcyclic document
    if actual = expected then
      .ok ()
    else
      .error s!"`{source}` reported {actual}, expected {expected}"

/-! ## Type-condition and applicability observations -/

private def rootWithoutStaticType : Except String Unit :=
  expectErrors rootlessFragmentSchema
    "query {\n  ... on NotComposite { __typename }\n}"
    [ { rule := .typeCondition
        subject := .inlineFragment (some "NotComposite")
        position := { line := 2, column := 3 } } ]

private def unknownFieldParent : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  missing {\n    ... on NotComposite { __typename }\n  }\n}"
    [ { rule := .typeCondition
        subject := .inlineFragment (some "NotComposite")
        position := { line := 3, column := 5 } } ]

private def leafFieldParent : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  known {\n    ... on NotComposite { __typename }\n  }\n}"
    [ { rule := .typeCondition
        subject := .inlineFragment (some "NotComposite")
        position := { line := 3, column := 5 } } ]

private def invalidInlineParent : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ... on OuterMissing {\n    ... on InnerMissing { __typename }\n  }\n}"
    [ { rule := .typeCondition
        subject := .inlineFragment (some "OuterMissing")
        position := { line := 2, column := 3 } }
    , { rule := .typeCondition
        subject := .inlineFragment (some "InnerMissing")
        position := { line := 3, column := 5 } } ]

private def nonoverlappingTypes : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  dog {\n    ... on Cat { name }\n  }\n}"
    [ { rule := .spreadPossible
        subject := .inlineFragment (some "Cat")
        position := { line := 3, column := 5 } } ]

private def namedFragmentConditionInvalid : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ...F\n}\nfragment F on NotComposite { __typename }"
    [ { rule := .typeCondition
        subject := .fragmentDefinition "F"
        position := { line := 4, column := 1 } } ]

private def namedSpreadNonoverlap : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  dog {\n    ...CatFragment\n  }\n}\nfragment CatFragment on Cat { name }"
    [ { rule := .spreadPossible
        subject := .fragmentSpread "CatFragment"
        position := { line := 3, column := 5 } } ]

private def implementedInterfaceWithoutObjectWitness : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  node {\n    ...ResourceFragment\n  }\n}\nfragment ResourceFragment on Resource { url }"
    []

private def conditionlessInlineOnEmptyParent : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  node {\n    ... { __typename }\n  }\n}"
    [ { rule := .spreadPossible
        subject := .inlineFragment none
        position := { line := 3, column := 5 } } ]

/-! ## Spread-name and definition-targeting observations -/

private def unknownNamedSpread : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ...Missing\n}"
    [ { rule := .spreadTargetExists
        subject := .fragmentSpread "Missing"
        position := { line := 2, column := 3 } } ]

private def targetedOnlyFromUnreachableFragment : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  __typename\n}\nfragment Source on Query {\n  ...Target\n}\nfragment Target on Query {\n  __typename\n}"
    [ { rule := .fragmentUsed
        subject := .fragmentDefinition "Source"
        position := { line := 4, column := 1 } } ]

private def duplicateFragmentName : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ...Same\n}\nfragment Same on Query { __typename }\nfragment Same on Query { __typename }"
    [ { rule := .fragmentNameUnique
        subject := .fragmentDefinition "Same"
        position := { line := 5, column := 1 } } ]

/-! ## Spread-graph observations -/

/-- The document whose cycle lies entirely in fragment definitions that no
operation reaches, which the helper and validator cycle observations share. -/
private def cycleSource : String :=
  "query { __typename }\nfragment A on Query { ...B }\nfragment B on Query { ...A }"

/-- The acyclic document the predicate's accepting observation shares. -/
private def acyclicSource : String :=
  "query { ...A }\nfragment A on Query { __typename }"

private def cyclicGraphIsNotAcyclic : Except String Unit :=
  expectAcyclic cycleSource false

private def acyclicGraphIsAcyclic : Except String Unit :=
  expectAcyclic acyclicSource true

private def validationReportsClosingSpreadPosition : Except String Unit :=
  expectErrors fragmentSchema cycleSource
    [ { rule := .fragmentCycle
        subject := .fragmentDefinition "B"
        position := { line := 3, column := 23 } } ]

/-! ## Fragment-driven merge observations -/

/-- One operation whose direct selections conflict (left to the field validator)
and one operation whose singly contributed fragment carries a same-shape pair
with different field names inside one composite field. -/
private def singleContributionNestedMergeAndDirectOnlyControl : Except String Unit :=
  expectErrors fragmentSchema
    "query DirectOnly {\n  x: value\n  x: count\n}\nquery FromFragment {\n  ...F\n}\nfragment F on Query {\n  container {\n    x: value\n    x: otherValue\n  }\n}"
    [ { rule := .fieldMerge
        subject := .field "x" [.namedFragment "F"] [.namedFragment "F"]
        position := { line := 11, column := 5 } } ]

/-- Two fragment chains contribute the same composite response field, and the
nested selections beneath it conflict, so each side keeps its own origin chain. -/
private def nestedCrossChainMergeKeepsBothOrigins : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ...F\n  ...G\n}\nfragment F on Query {\n  ...FA\n}\nfragment FA on Query {\n  container {\n    ...A\n  }\n}\nfragment A on Container {\n  x: value\n}\nfragment G on Query {\n  ...GB\n}\nfragment GB on Query {\n  container {\n    ...B\n  }\n}\nfragment B on Container {\n  x: count\n}"
    [ { rule := .fieldMerge
        subject := .field "x"
          [.namedFragment "F", .namedFragment "FA", .namedFragment "A"]
          [.namedFragment "G", .namedFragment "GB", .namedFragment "B"]
        position := { line := 25, column := 3 } } ]

/-- One fragment-contributed composite field holds two same-shaped occurrences of
one response key whose arguments disagree. -/
private def sameParentArgumentMismatch : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  ...F\n}\nfragment F on Query {\n  container {\n    x: value(arg: \"a\")\n    x: value(arg: \"b\")\n  }\n}"
    [ { rule := .fieldMerge
        subject := .field "x" [.namedFragment "F"] [.namedFragment "F"]
        position := { line := 7, column := 5 } } ]

/-- One response key reached through two distinct object members of a union, with
different field names and arguments but the same response shape. -/
private def mutuallyExclusiveObjectParents : Except String Unit :=
  expectErrors fragmentSchema
    "query {\n  result {\n    ... on Dog { x: name(language: \"en\") }\n    ... on Cat { x: title(format: \"brief\") }\n  }\n}"
    []

/-- One response key reached through two distinct object members of a union, with
different field names and arguments and with response shapes that disagree
(`String` against `Int`), which mutual exclusion does not excuse. -/
private def mutuallyExclusiveResponseShapeMismatch : Except String Unit :=
  expectErrors fragmentShapeMismatchSchema
    "query {\n  result {\n    ... on Dog { x: name(language: \"en\") }\n    ... on Cat { x: count }\n  }\n}"
    [ { rule := .fieldMerge
        subject := .field "x" [.inlineFragment (some "Dog")] [.inlineFragment (some "Cat")]
        position := { line := 4, column := 18 } } ]

/-! ## Fragment-argument observations -/

private def fragmentArgumentsAccepted : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q($flag: Boolean!) {\n  user {\n    ...Card(flag: $flag)\n  }\n}\n\nfragment Card($email: Boolean! = false, $flag: Boolean! = true) on User {\n  name @skip(if: $flag)\n  email @include(if: $email)\n}"
    []

private def unknownSpreadArgumentRefused : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  user {\n    ...Card(bogus: true)\n  }\n}\n\nfragment Card on User {\n  name\n}"
    [ { rule := "spreadArgumentExists"
        subject := "fragmentSpread \"Card\""
        position := { line := 3, column := 13 } } ]

private def duplicateSpreadArgumentRefused : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  user {\n    ...Card(email: true, email: false)\n  }\n}\n\nfragment Card($email: Boolean) on User {\n  name @include(if: $email)\n}"
    [ { rule := "duplicateSpreadArgument"
        subject := "fragmentSpread \"Card\""
        position := { line := 3, column := 26 } } ]

private def requiredParameterRefused : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  user {\n    ...A\n  }\n}\n\nfragment A($x: Boolean!) on User {\n  name\n}"
    [ { rule := "requiredParameter"
        subject := "fragmentSpread \"A\""
        position := { line := 3, column := 5 } }
    , { rule := "unusedParameter"
        subject := "fragmentParameter \"A\" \"x\""
        position := { line := 7, column := 12 } } ]

private def spreadArgumentTypeRefused : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  user {\n    ...A(x: 3)\n  }\n}\n\nfragment A($x: Boolean!) on User {\n  name @skip(if: $x)\n}"
    [ { rule := "spreadArgumentType"
        subject := "fragmentSpread \"A\""
        position := { line := 3, column := 10 } } ]

private def unusedParameterReportedAfterUsedFragment : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  user {\n    ...A\n  }\n}\n\nfragment A($x: Boolean! = true) on User {\n  name\n}\n\nfragment Unused on User {\n  name\n}"
    [ { rule := "fragmentUsed"
        subject := "fragmentDefinition \"Unused\""
        position := { line := 11, column := 1 } }
    , { rule := "unusedParameter"
        subject := "fragmentParameter \"A\" \"x\""
        position := { line := 7, column := 12 } } ]

private def spreadArgumentErrorBeforeApplicability : Except String Unit :=
  expectObservedErrors fragmentSchema
    "query Q {\n  dog {\n    ...CatFrag(bogus: true)\n  }\n}\n\nfragment CatFrag on Cat {\n  name\n}"
    [ { rule := "spreadArgumentExists"
        subject := "fragmentSpread \"CatFrag\""
        position := { line := 3, column := 16 } }
    , { rule := "spreadPossible"
        subject := "fragmentSpread \"CatFrag\""
        position := { line := 3, column := 5 } } ]

/-! ## Check groups -/

private def checkConditionsAndApplicability : List (String × Except String Unit) :=
  [ ("an inline condition under an operation with no static parent is refused at the inline fragment",
      rootWithoutStaticType)
  , ("an inline condition beneath an unresolved field is still refused at the nested inline fragment",
      unknownFieldParent)
  , ("an inline condition beneath a leaf field is still refused at the nested inline fragment",
      leafFieldParent)
  , ("an invalid outer inline condition does not hide the invalid inner condition",
      invalidInlineParent)
  , ("an inline condition on a disjoint object parent type is refused as not possible",
      nonoverlappingTypes)
  , ("a named fragment definition with an undeclared type condition is refused at the definition",
      namedFragmentConditionInvalid)
  , ("a named spread whose condition and parent have no possible type in common is refused",
      namedSpreadNonoverlap)
  , ("an interface that implements the parent interface is accepted without an implementing object",
      implementedInterfaceWithoutObjectWitness)
  , ("an untyped inline fragment on an abstract parent with no possible object types is refused",
      conditionlessInlineOnEmptyParent)
  ]

private def checkNameAndTargeting : List (String × Except String Unit) :=
  [ ("a named spread with no definition is refused at the spread",
      unknownNamedSpread)
  , ("a definition targeted only from an unreachable fragment is used while that fragment is refused",
      targetedOnlyFromUnreachableFragment)
  , ("a repeated fragment name is refused once at the second definition",
      duplicateFragmentName)
  ]

private def checkSpreadGraph : List (String × Except String Unit) :=
  [ ("the acyclic predicate refuses a cyclic graph",
      cyclicGraphIsNotAcyclic)
  , ("the acyclic predicate accepts an acyclic graph",
      acyclicGraphIsAcyclic)
  , ("the validator reports a cycle at the closing spread's own token",
      validationReportsClosingSpreadPosition)
  ]

private def checkFragmentMerge : List (String × Except String Unit) :=
  [ ("a nested conflict inside a singly contributed fragment field is reported with that fragment's origin",
      singleContributionNestedMergeAndDirectOnlyControl)
  , ("a nested conflict between two fragment chains keeps both origin chains",
      nestedCrossChainMergeKeepsBothOrigins)
  , ("two same-shaped fields sharing one response key with different arguments are refused",
      sameParentArgumentMismatch)
  , ("one response key on distinct object parents of a union is accepted",
      mutuallyExclusiveObjectParents)
  , ("one response key on distinct object parents with differing response shapes is refused",
      mutuallyExclusiveResponseShapeMismatch)
  ]

private def checkFragmentArguments : List (String × Except String Unit) :=
  [ ("a spread whose arguments match its target parameters and whose parameters are used is accepted",
      fragmentArgumentsAccepted)
  , ("a spread argument naming no parameter is refused at the argument",
      unknownSpreadArgumentRefused)
  , ("a repeated spread argument is refused at its second occurrence",
      duplicateSpreadArgumentRefused)
  , ("an omitted required parameter is refused at the spread, and an unused parameter is reported for the same fragment",
      requiredParameterRefused)
  , ("a spread argument literal incompatible with its parameter type is refused at the argument",
      spreadArgumentTypeRefused)
  , ("an unused fragment parameter is reported after unused-fragment errors",
      unusedParameterReportedAfterUsedFragment)
  , ("a spread with both an unknown argument and an inapplicable type condition reports the argument error first",
      spreadArgumentErrorBeforeApplicability)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("Fragment conditions and every spread resolve against valid static schema contexts",
        checkConditionsAndApplicability)
    , ("Fragment names resolve, definitions are targeted, and names are unambiguous",
        checkNameAndTargeting)
    , ("The fragment-spread graph is acyclic and its cycles are located",
        checkSpreadGraph)
    , ("Fragment-driven field merging follows the pair and nested-selection rules",
        checkFragmentMerge)
    , ("Spread arguments match target parameters and declared parameters are used",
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
    IO.println "all fragment-validation checks passed"
  else
    IO.println s!"{failures} fragment-validation check(s) failed"
    IO.Process.exit 1
