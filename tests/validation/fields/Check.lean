import GraphQL.Validation.Fields

/-!
# Field-validation checks

Actor: a downstream Lean module client that imports `GraphQL.Validation.Fields`,
parses executable GraphQL source with the public `GraphQL.Language.parseLocated`,
and calls the public `GraphQL.Validation.validateFields` once per case.

Boundary: one invocation of `validateFields schema located` for each case; the case observes
the returned `Array FieldError` as its ordered rule and subject pairs and, for rejections,
the complete `FieldError` including its source position.

The checks cover static-parent field existence and `__typename` on composite types;
absent, undeclared, or non-object operation roots; declared argument names, duplicate and
required arguments, and literal compatibility; leaf/composite selection shape; response-key
merging across direct selections, named fragments, abstract and mutually exclusive object
branches; executable directive placement at all supported locations, including the
specification's built-in directives when the schema does not declare them; directive
repeatability; and directive-argument validity through the directive's effective definition.
Selected rejection cases compare the complete error, including rule, typed subject, and exact
source position.
Schemas and source text are inline; checks are pure and deterministic, with no clock or
network.
-/

open GraphQL.Language
open GraphQL.Schema
open GraphQL.Validation

/-! ## Inline schema -/

private def queryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "known", typeRef := .named "String" }
      , { name := "node", typeRef := .named "Node" }
      , { name := "result", typeRef := .named "SearchResult" } ] }

private def nodeType : InterfaceTypeDefinition :=
  { name := "Node"
    fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }

private def userType : ObjectTypeDefinition :=
  { name := "User"
    interfaces := ["Node"]
    fields :=
      [ { name := "id", typeRef := .nonNull (.named "ID") }
      , { name := "email", typeRef := .named "String" } ] }

private def postType : ObjectTypeDefinition :=
  { name := "Post" }

private def searchResultType : UnionTypeDefinition :=
  { name := "SearchResult"
    members := ["User", "Post"] }

private def fieldSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object queryType
      , .interface nodeType
      , .object userType
      , .object postType
      , .union searchResultType ] }

/-- A schema whose query root is `Query` and whose mutation root is the given name, when one is
supplied, together with the extra type definitions. -/
private def mutationRootSchema (mutationRoot : Option String)
    (types : List TypeDefinition) : Schema :=
  { queryRoot := some "Query"
    mutationRoot := mutationRoot
    types := .object queryType :: types }

private def mutationInterfaceType : InterfaceTypeDefinition :=
  { name := "Mutation"
    fields := [{ name := "item", typeRef := .named "Int" }] }

/-! ## Argument-check schema -/

/-- The enum a `lookup` argument accepts. -/
private def modeType : EnumTypeDefinition :=
  { name := "Mode"
    values := [{ name := "FAST" }, { name := "SLOW" }] }

/-- The input object a `lookup` argument accepts. -/
private def filterInputType : InputObjectTypeDefinition :=
  { name := "FilterInput"
    inputFields :=
      [ { name := "term", typeRef := .nonNull (.named "String") }
      , { name := "limit", typeRef := .named "Int" } ] }

/-- An input object whose field needs a non-null list wrapper around a non-null scalar. -/
private def nestedInputType : InputObjectTypeDefinition :=
  { name := "NestedInput"
    inputFields :=
      [{ name := "opts"
         typeRef := .nonNull (.list (.nonNull (.named "String"))) }] }

/-- The `lookup` field whose arguments the argument checks exercise. -/
private def lookupField : FieldDefinition :=
  { name := "lookup"
    typeRef := .named "String"
    arguments :=
      [ { name := "id", typeRef := .nonNull (.named "ID") }
      , { name := "count", typeRef := .named "Int" }
      , { name := "ratio", typeRef := .named "Float" }
      , { name := "label", typeRef := .named "String" }
      , { name := "active", typeRef := .named "Boolean" }
      , { name := "mode", typeRef := .named "Mode" }
      , { name := "tags", typeRef := .list (.named "String") }
      , { name := "filter", typeRef := .named "FilterInput" }
      , { name := "nested", typeRef := .named "NestedInput" }
      ] }

/-- A schema whose query root exposes `lookup` with one argument of each declared input
kind. -/
private def argumentSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query", fields := [lookupField] }
      , .enum modeType
      , .inputObject filterInputType
      , .inputObject nestedInputType ] }

/-! ## Observations -/

/-- The rule and subject of each reported error, in reported order. -/
private def ruleSubject (error : FieldError) : FieldRule × FieldErrorSubject :=
  (error.rule, error.subject)

/-- Whether two rule and subject pairs are equal. -/
private def sameRuleSubject (left right : FieldRule × FieldErrorSubject) : Bool :=
  decide (left.1 = right.1) && decide (left.2 = right.2)

/-- Parse `source`, validate it against `schema`, and observe that the reported errors are
exactly `expected`, as rule and subject pairs in reported order. -/
private def expectErrors
    (schema : Schema) (source : String)
    (expected : List (FieldRule × FieldErrorSubject)) : Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateFields schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      let actual := errors.toList.map ruleSubject
      if actual.length == expected.length &&
          (actual.zip expected).all (fun pair => sameRuleSubject pair.1 pair.2) then
        .ok ()
      else
        .error s!"`{source}` reported {repr actual}, expected {repr expected}"

/-- Observe two sources separately against one schema: the first source's reported rule and
subject pairs must equal the first expectation, and the second source's must equal the second,
so each source is bound to its own projection and a failure names the one that disagrees. -/
private def expectPairedErrors
    (schema : Schema)
    (firstSource : String) (firstExpected : List (FieldRule × FieldErrorSubject))
    (secondSource : String) (secondExpected : List (FieldRule × FieldErrorSubject)) :
    Except String Unit :=
  match expectErrors schema firstSource firstExpected,
      expectErrors schema secondSource secondExpected with
  | .ok (), .ok () => .ok ()
  | .error first, _ => .error s!"the first source's projection is wrong: {first}"
  | _, .error second => .error s!"the second source's projection is wrong: {second}"

private def undeclaredFieldRefused : Except String Unit :=
  expectErrors fieldSchema "query { known missing }"
    [(.fieldExists, .field "missing")]

private def abstractParentConcreteFieldRefused : Except String Unit :=
  expectErrors fieldSchema "query { node { email } }"
    [(.fieldExists, .field "email")]

private def concreteInlineFragmentFieldAccepted : Except String Unit :=
  expectErrors fieldSchema "query { node { ... on User { email } } }" []

private def typenameOnCompositeParents : Except String Unit :=
  expectErrors fieldSchema
    "query { __typename node { __typename } result { __typename } }" []

private def absentMutationRootRefused : Except String Unit :=
  expectErrors (mutationRootSchema none []) "mutation { item }"
    [(.operationRoot, .operationRoot .mutation)]

private def unknownMutationRootRefused : Except String Unit :=
  expectErrors (mutationRootSchema (some "Mutation") []) "mutation { item }"
    [(.operationRoot, .operationRoot .mutation)]

private def nonObjectMutationRootRefused : Except String Unit :=
  expectErrors
    (mutationRootSchema (some "Mutation") [.interface mutationInterfaceType])
    "mutation { item }"
    [(.operationRoot, .operationRoot .mutation)]

private def undeclaredArgumentRefused : Except String Unit :=
  expectErrors argumentSchema "query { lookup(id: \"1\", bogus: 1) }"
    [(.argumentExists, .argument "lookup" "bogus")]

private def duplicateArgumentRefused : Except String Unit :=
  expectErrors argumentSchema "query { lookup(id: \"1\", id: \"2\") }"
    [(.duplicateArgument, .argument "lookup" "id")]

private def requiredArgumentOmitted : Except String Unit :=
  expectErrors argumentSchema "query { lookup(count: 1) }"
    [(.requiredArgument, .argument "lookup" "id")]

private def incompatibleArgumentLiteralRefused : Except String Unit :=
  expectErrors argumentSchema "query { lookup(id: true) }"
    [(.argumentType, .argument "lookup" "id")]

private def compatibleArgumentLiteralsAccepted : Except String Unit :=
  expectErrors argumentSchema
    "query { lookup(id: 42, count: 7, ratio: 1.5, label: \"text\", active: true, mode: FAST, tags: [\"a\", \"b\"], filter: { term: \"x\", limit: 3 }) }" []

private def nestedListInputLiteralAccepted : Except String Unit :=
  expectErrors argumentSchema
    "query { lookup(id: 1, nested: { opts: \"x\" }) }" []

private def checkFieldExistence : List (String × Except String Unit) :=
  [ ("a field absent from the operation's parent type is refused",
      undeclaredFieldRefused)
  , ("a field declared only on an implementing object is refused on the interface parent",
      abstractParentConcreteFieldRefused)
  , ("a concrete inline fragment admits the implementing object's declared field",
      concreteInlineFragmentFieldAccepted)
  , ("`__typename` is accepted on object, interface, and union parents",
      typenameOnCompositeParents)
  ]

private def checkOperationRoots : List (String × Except String Unit) :=
  [ ("a mutation operation with no mutation root is refused at the operation definition",
      absentMutationRootRefused)
  , ("a mutation root naming an undeclared type is refused at the operation definition",
      unknownMutationRootRefused)
  , ("a mutation root naming a non-object type is refused at the operation definition",
      nonObjectMutationRootRefused)
  ]

private def checkArguments : List (String × Except String Unit) :=
  [ ("an argument name the field does not declare is refused",
      undeclaredArgumentRefused)
  , ("an argument name supplied twice is refused once",
      duplicateArgumentRefused)
  , ("a required argument the field omits is refused",
      requiredArgumentOmitted)
  , ("a literal incompatible with the declared argument type is refused",
      incompatibleArgumentLiteralRefused)
  , ("literals of every supported input kind are accepted",
      compatibleArgumentLiteralsAccepted)
  , ("a nested input-object field with a non-null list type accepts a coerced literal",
      nestedListInputLiteralAccepted)
  ]

/-! ## Directive-placement schema -/

/-- An object type whose single `item` field is a leaf, for the mutation and subscription
roots. -/
private def directiveRootType (name : String) : ObjectTypeDefinition :=
  { name := name
    fields := [{ name := "item", typeRef := .named "Int" }] }

/-- A schema with query, mutation, and subscription roots and the given directive
definitions. -/
private def directiveSchema (definitions : List DirectiveDefinition) : Schema :=
  { queryRoot := some "Query"
    mutationRoot := some "Mutation"
    subscriptionRoot := some "Subscription"
    types :=
      [ .object queryType
      , .object (directiveRootType "Mutation")
      , .object (directiveRootType "Subscription") ]
    directiveDefinitions := definitions }

/-- A schema declaring `@allow` at exactly the given location. -/
private def allowingSchema (location : DirectiveLocation) : Schema :=
  directiveSchema [{ name := "allow", locations := [location] }]

/-! ## Directive-placement observations -/

private def directiveAcceptedAtQueryOperation : Except String Unit :=
  expectErrors (allowingSchema .query) "query @allow { known }" []

private def directiveAcceptedAtMutationOperation : Except String Unit :=
  expectErrors (allowingSchema .mutation) "mutation @allow { item }" []

private def directiveAcceptedAtSubscriptionOperation : Except String Unit :=
  expectErrors (allowingSchema .subscription) "subscription @allow { item }" []

private def directiveAcceptedAtField : Except String Unit :=
  expectErrors (allowingSchema .field) "query { known @allow }" []

private def directiveAcceptedAtFragmentDefinition : Except String Unit :=
  expectErrors (allowingSchema .fragmentDefinition)
    "query { ...F } fragment F on Query @allow { known }" []

private def directiveAcceptedAtFragmentSpread : Except String Unit :=
  expectErrors (allowingSchema .fragmentSpread)
    "query { ...F @allow } fragment F on Query { known }" []

private def directiveAcceptedAtInlineFragment : Except String Unit :=
  expectErrors (allowingSchema .inlineFragment)
    "query { ... on Query @allow { known } }" []

private def directiveAcceptedAtVariableDefinition : Except String Unit :=
  expectErrors (allowingSchema .variableDefinition)
    "query Q($x: Int @allow) { known }" []

private def unknownDirectiveRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @unknown }"
    [(.directiveLocation, .directive "unknown" .field)]

private def mislocatedDirectiveRefused : Except String Unit :=
  expectErrors (directiveSchema [{ name := "fieldOnly", locations := [.field] }])
    "query @fieldOnly { known }"
    [(.directiveLocation, .directive "fieldOnly" .query)]

private def builtinSkipAcceptedAtField : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @skip(if: true) }" []

private def builtinIncludeAcceptedAtField : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @include(if: false) }" []

private def builtinSkipAcceptedAtFragmentSpread : Except String Unit :=
  expectErrors (directiveSchema [])
    "query { ...F @skip(if: true) } fragment F on Query { known }" []

private def builtinIncludeAcceptedAtFragmentSpread : Except String Unit :=
  expectErrors (directiveSchema [])
    "query { ...F @include(if: true) } fragment F on Query { known }" []

private def builtinSkipAcceptedAtInlineFragment : Except String Unit :=
  expectErrors (directiveSchema [])
    "query { ... on Query @skip(if: true) { known } }" []

private def builtinIncludeAcceptedAtInlineFragment : Except String Unit :=
  expectErrors (directiveSchema [])
    "query { ... on Query @include(if: true) { known } }" []

private def builtinSkipRefusedAtOperation : Except String Unit :=
  expectErrors (directiveSchema []) "query @skip(if: true) { known }"
    [(.directiveLocation, .directive "skip" .query)]

private def builtinSkipRefusedAtVariableDefinition : Except String Unit :=
  expectErrors (directiveSchema [])
    "query Q($v: Boolean @skip(if: true)) { known }"
    [(.directiveLocation, .directive "skip" .variableDefinition)]

/-- A schema declaring `@skip` for the field location only. -/
private def declaredSkipSchema : Schema :=
  directiveSchema
    [{ name := "skip"
       arguments := [{ name := "if", typeRef := .nonNull (.named "Boolean") }]
       locations := [.field] }]

private def declaredSkipAcceptedAtField : Except String Unit :=
  expectErrors declaredSkipSchema "query { known @skip(if: true) }" []

private def declaredSkipRefusedAtFragmentSpread : Except String Unit :=
  expectErrors declaredSkipSchema
    "query { ...F @skip(if: true) } fragment F on Query { known }"
    [(.directiveLocation, .directive "skip" .fragmentSpread)]

private def undeclaredNonBuiltinRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @scheduled(at: \"noon\") }"
    [(.directiveLocation, .directive "scheduled" .field)]

private def nonRepeatableBuiltinAppliedTwiceRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @skip(if: true) @skip(if: false) }"
    [(.duplicateDirective, .directive "skip" .field)]

private def nonRepeatableDeclaredAppliedTwiceRefused : Except String Unit :=
  expectErrors (directiveSchema [{ name := "mark", locations := [.field] }])
    "query { known @mark @mark }"
    [(.duplicateDirective, .directive "mark" .field)]

private def repeatableDeclaredAppliedTwiceAccepted : Except String Unit :=
  expectErrors
    (directiveSchema
      [{ name := "tag", repeatable := true, locations := [.field] }])
    "query { known @tag @tag }" []

private def nonRepeatableAtDistinctLocationsAccepted : Except String Unit :=
  expectErrors (directiveSchema [])
    "query { known @skip(if: true) ...F @skip(if: true) } fragment F on Query { known }" []

/-- A schema declaring `@limit(min: Int!, label: String = "none")` on fields. -/
private def limitSchema : Schema :=
  directiveSchema
    [ { name := "limit"
        arguments :=
          [ { name := "min", typeRef := .nonNull (.named "Int") }
          , { name := "label"
              typeRef := .named "String"
              defaultValue := some (.string "none") } ]
        locations := [.field] } ]

private def builtinDirectiveUnknownArgumentRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @skip(if: true, bogus: 1) }"
    [(.directiveArgumentExists, .directiveArgument "skip" "bogus")]

private def builtinDirectiveDuplicateArgumentRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @include(if: true, if: false) }"
    [(.duplicateDirectiveArgument, .directiveArgument "include" "if")]

private def builtinDirectiveRequiredArgumentOmitted : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @skip }"
    [(.requiredDirectiveArgument, .directiveArgument "skip" "if")]

private def builtinDirectiveIncompatibleArgumentRefused : Except String Unit :=
  expectErrors (directiveSchema []) "query { known @skip(if: \"yes\") }"
    [(.directiveArgumentType, .directiveArgument "skip" "if")]

private def builtinDirectiveVariableArgumentAccepted : Except String Unit :=
  expectErrors (directiveSchema []) "query Q($v: Boolean!) { known @skip(if: $v) }" []

private def declaredDirectiveUnknownArgumentRefused : Except String Unit :=
  expectErrors limitSchema "query { known @limit(min: 1, max: 2) }"
    [(.directiveArgumentExists, .directiveArgument "limit" "max")]

private def declaredDirectiveDuplicateArgumentRefused : Except String Unit :=
  expectErrors limitSchema "query { known @limit(min: 1, min: 2) }"
    [(.duplicateDirectiveArgument, .directiveArgument "limit" "min")]

private def declaredDirectiveRequiredArgumentOmitted : Except String Unit :=
  expectErrors limitSchema "query { known @limit(label: \"x\") }"
    [(.requiredDirectiveArgument, .directiveArgument "limit" "min")]

private def declaredDirectiveIncompatibleArgumentRefused : Except String Unit :=
  expectErrors limitSchema "query { known @limit(min: \"x\") }"
    [(.directiveArgumentType, .directiveArgument "limit" "min")]

private def declaredDirectiveDefaultedArgumentOmittedAccepted : Except String Unit :=
  expectErrors limitSchema "query { known @limit(min: 1) }" []

private def declaredDirectiveVariableArgumentAccepted : Except String Unit :=
  expectErrors limitSchema "query Q($n: Int!) { known @limit(min: $n) }" []

/-- A schema declaring `@inject(cfg: NestedInput)` on fields. -/
private def nestedDirectiveSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object queryType
      , .inputObject nestedInputType ]
    directiveDefinitions :=
      [ { name := "inject"
          arguments := [{ name := "cfg", typeRef := .named "NestedInput" }]
          locations := [.field] } ] }

private def declaredDirectiveNestedListInputLiteralAccepted : Except String Unit :=
  expectErrors nestedDirectiveSchema
    "query { known @inject(cfg: { opts: \"x\" }) }" []

private def checkDirectivePlacements : List (String × Except String Unit) :=
  [ ("a directive defined for the query operation location is accepted there",
      directiveAcceptedAtQueryOperation)
  , ("a directive defined for the mutation operation location is accepted there",
      directiveAcceptedAtMutationOperation)
  , ("a directive defined for the subscription operation location is accepted there",
      directiveAcceptedAtSubscriptionOperation)
  , ("a directive defined for the field location is accepted there",
      directiveAcceptedAtField)
  , ("a directive defined for the fragment definition location is accepted there",
      directiveAcceptedAtFragmentDefinition)
  , ("a directive defined for the fragment spread location is accepted there",
      directiveAcceptedAtFragmentSpread)
  , ("a directive defined for the inline fragment location is accepted there",
      directiveAcceptedAtInlineFragment)
  , ("a directive defined for the variable definition location is accepted there",
      directiveAcceptedAtVariableDefinition)
  , ("an undeclared directive is refused at the location it is applied",
      unknownDirectiveRefused)
  , ("a declared directive applied at a location its definition omits is refused",
      mislocatedDirectiveRefused)
  , ("built-in @skip is accepted on a field when the schema declares no directives",
      builtinSkipAcceptedAtField)
  , ("built-in @include is accepted on a field when the schema declares no directives",
      builtinIncludeAcceptedAtField)
  , ("built-in @skip is accepted on a fragment spread when the schema declares no directives",
      builtinSkipAcceptedAtFragmentSpread)
  , ("built-in @include is accepted on a fragment spread when the schema declares no directives",
      builtinIncludeAcceptedAtFragmentSpread)
  , ("built-in @skip is accepted on an inline fragment when the schema declares no directives",
      builtinSkipAcceptedAtInlineFragment)
  , ("built-in @include is accepted on an inline fragment when the schema declares no directives",
      builtinIncludeAcceptedAtInlineFragment)
  , ("built-in @skip on an operation is refused outside its specified locations",
      builtinSkipRefusedAtOperation)
  , ("built-in @skip on a variable definition is refused outside its specified locations",
      builtinSkipRefusedAtVariableDefinition)
  , ("a schema's declaration of @skip governs its field placement",
      declaredSkipAcceptedAtField)
  , ("a schema's declaration of @skip refuses a location the declaration omits",
      declaredSkipRefusedAtFragmentSpread)
  , ("an undeclared non-built-in directive is still refused",
      undeclaredNonBuiltinRefused)
  ]

private def checkDirectiveRepeatability : List (String × Except String Unit) :=
  [ ("a non-repeatable built-in directive applied twice at one location is refused",
      nonRepeatableBuiltinAppliedTwiceRefused)
  , ("a non-repeatable declared directive applied twice at one location is refused",
      nonRepeatableDeclaredAppliedTwiceRefused)
  , ("a repeatable declared directive applied twice at one location is accepted",
      repeatableDeclaredAppliedTwiceAccepted)
  , ("a non-repeatable directive applied once at each of two locations is accepted",
      nonRepeatableAtDistinctLocationsAccepted)
  ]

private def checkDirectiveArguments : List (String × Except String Unit) :=
  [ ("a built-in directive argument name the definition omits is refused",
      builtinDirectiveUnknownArgumentRefused)
  , ("a built-in directive argument name supplied twice is refused",
      builtinDirectiveDuplicateArgumentRefused)
  , ("a required built-in directive argument the application omits is refused",
      builtinDirectiveRequiredArgumentOmitted)
  , ("a literal incompatible with a built-in directive argument's type is refused",
      builtinDirectiveIncompatibleArgumentRefused)
  , ("a variable reference in a built-in directive argument is left to variable validation",
      builtinDirectiveVariableArgumentAccepted)
  , ("a declared directive argument name the definition omits is refused",
      declaredDirectiveUnknownArgumentRefused)
  , ("a declared directive argument name supplied twice is refused",
      declaredDirectiveDuplicateArgumentRefused)
  , ("a required declared directive argument the application omits is refused",
      declaredDirectiveRequiredArgumentOmitted)
  , ("a literal incompatible with a declared directive argument's type is refused",
      declaredDirectiveIncompatibleArgumentRefused)
  , ("a declared directive argument with a default may be omitted",
      declaredDirectiveDefaultedArgumentOmittedAccepted)
  , ("a variable reference in a declared directive argument is left to variable validation",
      declaredDirectiveVariableArgumentAccepted)
  , ("a nested input-object field with a non-null list type accepts a coerced directive literal",
      declaredDirectiveNestedListInputLiteralAccepted)
  ]

/-! ## Selection-shape schema -/

/-- A query root with a leaf field and a composite field. -/
private def shapeQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "leaf", typeRef := .named "String" }
      , { name := "container", typeRef := .named "Container" } ] }

/-- The composite output type of the `container` field. -/
private def shapeContainerType : ObjectTypeDefinition :=
  { name := "Container"
    fields := [{ name := "value", typeRef := .named "String" }] }

/-- A schema whose query root exposes one leaf and one composite field. -/
private def shapeSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object shapeQueryType
      , .object shapeContainerType ] }

/-! ## Selection-shape observations -/

private def leafWithChildRefused : Except String Unit :=
  expectErrors shapeSchema "query { leaf { value } }"
    [(.selectionShape, .field "leaf")]

private def compositeNoSetRefused : Except String Unit :=
  expectErrors shapeSchema "query { container }"
    [(.selectionShape, .field "container")]

private def compositeEmptyRefused : Except String Unit :=
  expectErrors shapeSchema "query { container { } }"
    [(.selectionShape, .field "container")]

private def validShapeControlsAccepted : Except String Unit :=
  expectErrors shapeSchema "query { leaf container { value } }" []

private def checkSelectionShape : List (String × Except String Unit) :=
  [ ("a leaf field carrying a selection set is refused by its selection shape",
      leafWithChildRefused)
  , ("a composite field without a selection set is refused by its selection shape",
      compositeNoSetRefused)
  , ("a composite field with an empty selection set is refused by its selection shape",
      compositeEmptyRefused)
  , ("a leaf field without a selection set and a composite field with one are accepted",
      validShapeControlsAccepted)
  ]

/-! ## Merge-check schema -/

/-- The query root whose fields the response-key merge checks select through aliases, a named
fragment, an interface with an implementing object, and a union of two objects. -/
private def mergeQueryType : ObjectTypeDefinition :=
  { name := "Query"
    fields :=
      [ { name := "directLeft", typeRef := .named "String" }
      , { name := "directRight", typeRef := .named "String" }
      , { name := "fragmentLeft", typeRef := .named "String" }
      , { name := "fragmentRight", typeRef := .named "String" }
      , { name := "overlap", typeRef := .named "MergeNode" }
      , { name := "branches", typeRef := .named "MergeResult" } ] }

/-- The interface whose implementing object overlaps it as a parent type. -/
private def mergeNodeType : InterfaceTypeDefinition :=
  { name := "MergeNode"
    fields :=
      [ { name := "nodeValue", typeRef := .named "String" }
      , { name := "userValue", typeRef := .named "String" } ] }

/-- The object that implements `MergeNode` and declares the same fields. -/
private def mergeUserType : ObjectTypeDefinition :=
  { name := "MergeUser"
    interfaces := ["MergeNode"]
    fields :=
      [ { name := "nodeValue", typeRef := .named "String" }
      , { name := "userValue", typeRef := .named "String" } ] }

/-- The composite output type both union branches expose through `entry`. -/
private def mergeChildType : ObjectTypeDefinition :=
  { name := "MergeChild"
    fields :=
      [ { name := "left", typeRef := .named "String" }
      , { name := "right", typeRef := .named "String" }
      , { name := "number", typeRef := .named "Int" } ] }

/-- One of the union's two mutually exclusive object members. -/
private def mergeBranchAType : ObjectTypeDefinition :=
  { name := "BranchA"
    fields :=
      [ { name := "alphaValue", typeRef := .named "String" }
      , { name := "entry", typeRef := .named "MergeChild" } ] }

/-- The union's other mutually exclusive object member. -/
private def mergeBranchBType : ObjectTypeDefinition :=
  { name := "BranchB"
    fields :=
      [ { name := "betaValue", typeRef := .named "String" }
      , { name := "entry", typeRef := .named "MergeChild" } ] }

/-- The union of two distinct object types. -/
private def mergeResultType : UnionTypeDefinition :=
  { name := "MergeResult"
    members := ["BranchA", "BranchB"] }

/-- A schema with one leaf field per aliasable name, an interface/object pair, and a union of
two objects. -/
private def mergeSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object mergeQueryType
      , .interface mergeNodeType
      , .object mergeUserType
      , .object mergeBranchAType
      , .object mergeBranchBType
      , .object mergeChildType
      , .union mergeResultType ] }

/-! ## Response-key merge observations -/

private def directConflictRefused : Except String Unit :=
  expectErrors mergeSchema "query { pair: directLeft pair: directRight }"
    [(.fieldMerge, .field "pair")]

private def namedFragmentConflictRefused : Except String Unit :=
  expectErrors mergeSchema
    "query { pair: fragmentLeft ...NamedConflict } fragment NamedConflict on Query { pair: fragmentRight }"
    [(.fieldMerge, .field "pair")]

private def overlappingAbstractConflictRefused : Except String Unit :=
  expectErrors mergeSchema
    "query { overlap { ... on MergeNode { pair: nodeValue } ... on MergeUser { pair: userValue } } }"
    [(.fieldMerge, .field "pair")]

private def disjointObjectBranchesAccepted : Except String Unit :=
  expectErrors mergeSchema
    "query { branches { ... on BranchA { pair: alphaValue } ... on BranchB { pair: betaValue } } }" []

/-- The nested composite selections under one response key on mutually exclusive object
branches: selecting `left` on one branch and `right` on the other (both `String`) agrees by
response shape, while selecting `left` and the `Int` `number` disagrees, so the second source
is refused at the nested response key. -/
private def nestedCompositeBranchesMergeByShape : Except String Unit :=
  expectPairedErrors mergeSchema
    "query { branches { ... on BranchA { pair: entry { value: left } } ... on BranchB { pair: entry { value: right } } } }"
    []
    "query { branches { ... on BranchA { pair: entry { value: left } } ... on BranchB { pair: entry { value: number } } } }"
    [(.fieldMerge, .field "value")]

private def checkResponseKeyMerging : List (String × Except String Unit) :=
  [ ("one response key bound to two different fields by direct selections is refused",
      directConflictRefused)
  , ("a named fragment's response key conflicting with the operation's is refused",
      namedFragmentConflictRefused)
  , ("an interface branch and its implementing object's branch under one response key are refused",
      overlappingAbstractConflictRefused)
  , ("one response key on mutually exclusive object branches is accepted",
      disjointObjectBranchesAccepted)
  , ("nested selections under one response key on mutually exclusive object branches merge by response shape",
      nestedCompositeBranchesMergeByShape)
  ]

/-! ## Error-position schema -/

/-- The `item` field whose optional `id` argument the argument-position checks select. -/
private def itemField : FieldDefinition :=
  { name := "item"
    typeRef := .named "String"
    arguments := [{ name := "id", typeRef := .named "Int" }] }

/-- The `item` field whose `id` argument is required. -/
private def requiredItemField : FieldDefinition :=
  { name := "item"
    typeRef := .named "String"
    arguments := [{ name := "id", typeRef := .nonNull (.named "Int") }] }

/-- A schema whose query root exposes `item` with an optional `id` argument. -/
private def itemSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object { name := "Query", fields := [itemField] }] }

/-- A schema whose query root exposes `item` with a required `id` argument. -/
private def requiredItemSchema : Schema :=
  { queryRoot := some "Query"
    types := [.object { name := "Query", fields := [requiredItemField] }] }

/-- The composite output type the `profile` field returns. -/
private def profileType : ObjectTypeDefinition :=
  { name := "Profile"
    fields := [{ name := "value", typeRef := .named "String" }] }

/-- A schema whose query root exposes a composite `profile` field. -/
private def profileSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query"
                  fields := [{ name := "profile", typeRef := .named "Profile" }] }
      , .object profileType ] }

/-- A schema whose query root exposes two leaf fields for one response key. -/
private def aliasSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query"
                  fields :=
                    [ { name := "first", typeRef := .named "String" }
                    , { name := "second", typeRef := .named "String" } ] } ] }

/-- A schema with query, mutation, and subscription roots that all expose `item`, and no
directive definitions. -/
private def directivePositionSchema : Schema :=
  { queryRoot := some "Query"
    mutationRoot := some "Mutation"
    subscriptionRoot := some "Subscription"
    types :=
      [ .object (directiveRootType "Query")
      , .object (directiveRootType "Mutation")
      , .object (directiveRootType "Subscription") ] }

/-! ## Error-position observations -/

/-- Parse `source`, validate it against `schema`, and observe that the report is exactly one
error equal to `expected`, compared as a complete `FieldError`: rule, subject, and source
position. -/
private def expectCompleteError
    (schema : Schema) (source : String) (expected : FieldError) : Except String Unit :=
  match parseLocated source with
  | .error error =>
    .error s!"the source `{source}` did not parse: {error.message} at {repr error.position}"
  | .ok located =>
    match validateFields schema located with
    | .error failure =>
      .error s!"validation failed at the location path {repr failure.path} for `{source}`"
    | .ok errors =>
      match errors.toList with
      | [actual] =>
        if decide (actual = expected) then
          .ok ()
        else
          .error s!"`{source}` reported {repr actual}, expected {repr expected}"
      | actual =>
        .error s!"`{source}` reported {repr actual}, expected exactly [{repr expected}]"

private def missingFieldPosition : Except String Unit :=
  expectCompleteError fieldSchema "query { missing }"
    { rule := .fieldExists
      subject := .field "missing"
      position := { line := 1, column := 9 } }

private def interfaceFieldPosition : Except String Unit :=
  expectCompleteError fieldSchema "query { node { email } }"
    { rule := .fieldExists
      subject := .field "email"
      position := { line := 1, column := 16 } }

private def undeclaredArgumentPosition : Except String Unit :=
  expectCompleteError itemSchema "query { item(bad: 1) }"
    { rule := .argumentExists
      subject := .argument "item" "bad"
      position := { line := 1, column := 14 } }

private def repeatedArgumentPosition : Except String Unit :=
  expectCompleteError itemSchema "query { item(id: 1, id: 2) }"
    { rule := .duplicateArgument
      subject := .argument "item" "id"
      position := { line := 1, column := 21 } }

private def omittedRequiredArgumentPosition : Except String Unit :=
  expectCompleteError requiredItemSchema "query { item }"
    { rule := .requiredArgument
      subject := .argument "item" "id"
      position := { line := 1, column := 9 } }

private def incompatibleArgumentPosition : Except String Unit :=
  expectCompleteError itemSchema "query { item(id: \"wrong\") }"
    { rule := .argumentType
      subject := .argument "item" "id"
      position := { line := 1, column := 14 } }

private def selectionShapePosition : Except String Unit :=
  expectCompleteError profileSchema "query { profile }"
    { rule := .selectionShape
      subject := .field "profile"
      position := { line := 1, column := 9 } }

private def mergeConflictPosition : Except String Unit :=
  expectCompleteError aliasSchema "query { same: first same: second }"
    { rule := .fieldMerge
      subject := .field "same"
      position := { line := 1, column := 21 } }

private def absentRootPosition : Except String Unit :=
  expectCompleteError (mutationRootSchema none []) "mutation { item }"
    { rule := .operationRoot
      subject := .operationRoot .mutation
      position := { line := 1, column := 1 } }

private def directiveOnQueryPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "query @missing { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .query
      position := { line := 1, column := 7 } }

private def directiveOnMutationPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "mutation @missing { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .mutation
      position := { line := 1, column := 10 } }

private def directiveOnSubscriptionPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "subscription @missing { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .subscription
      position := { line := 1, column := 14 } }

private def directiveOnFieldPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "query { item @missing }"
    { rule := .directiveLocation
      subject := .directive "missing" .field
      position := { line := 1, column := 14 } }

private def directiveOnFragmentDefinitionPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "fragment F on Query @missing { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .fragmentDefinition
      position := { line := 1, column := 21 } }

private def directiveOnFragmentSpreadPosition : Except String Unit :=
  expectCompleteError directivePositionSchema
    "query { ...F @missing } fragment F on Query { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .fragmentSpread
      position := { line := 1, column := 14 } }

private def directiveOnInlineFragmentPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "query { ... on Query @missing { item } }"
    { rule := .directiveLocation
      subject := .directive "missing" .inlineFragment
      position := { line := 1, column := 22 } }

private def directiveOnVariableDefinitionPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "query ($v: String @missing) { item }"
    { rule := .directiveLocation
      subject := .directive "missing" .variableDefinition
      position := { line := 1, column := 19 } }

private def duplicateDirectivePosition : Except String Unit :=
  expectCompleteError directivePositionSchema
    "query { item @skip(if: true) @skip(if: false) }"
    { rule := .duplicateDirective
      subject := .directive "skip" .field
      position := { line := 1, column := 30 } }

private def directiveUnknownArgumentPosition : Except String Unit :=
  expectCompleteError directivePositionSchema
    "query { item @skip(if: true, bogus: 1) }"
    { rule := .directiveArgumentExists
      subject := .directiveArgument "skip" "bogus"
      position := { line := 1, column := 30 } }

private def directiveRequiredArgumentPosition : Except String Unit :=
  expectCompleteError directivePositionSchema "query { item @skip }"
    { rule := .requiredDirectiveArgument
      subject := .directiveArgument "skip" "if"
      position := { line := 1, column := 14 } }

private def checkErrorPositions : List (String × Except String Unit) :=
  [ ("a field absent from its parent type is reported at the field's own token",
      missingFieldPosition)
  , ("a field absent from the interface parent is reported at the field's own token",
      interfaceFieldPosition)
  , ("an undeclared argument is reported at the argument name",
      undeclaredArgumentPosition)
  , ("a repeated argument is reported at its second name",
      repeatedArgumentPosition)
  , ("an omitted required argument is reported at the owning field",
      omittedRequiredArgumentPosition)
  , ("an incompatible argument literal is reported at the argument name",
      incompatibleArgumentPosition)
  , ("a selection-shape rejection is reported at the field name",
      selectionShapePosition)
  , ("a response-key merge conflict is reported at the later occurrence",
      mergeConflictPosition)
  , ("an operation whose root type is absent is reported at the operation",
      absentRootPosition)
  , ("an undeclared directive on a query operation is reported at its `@`",
      directiveOnQueryPosition)
  , ("an undeclared directive on a mutation operation is reported at its `@`",
      directiveOnMutationPosition)
  , ("an undeclared directive on a subscription operation is reported at its `@`",
      directiveOnSubscriptionPosition)
  , ("an undeclared directive on a field is reported at its `@`",
      directiveOnFieldPosition)
  , ("an undeclared directive on a fragment definition is reported at its `@`",
      directiveOnFragmentDefinitionPosition)
  , ("an undeclared directive on a fragment spread is reported at its `@`",
      directiveOnFragmentSpreadPosition)
  , ("an undeclared directive on an inline fragment is reported at its `@`",
      directiveOnInlineFragmentPosition)
  , ("an undeclared directive on a variable definition is reported at its `@`",
      directiveOnVariableDefinitionPosition)
  , ("a repeated non-repeatable directive is reported at the second application's `@`",
      duplicateDirectivePosition)
  , ("an unknown directive argument is reported at the argument name",
      directiveUnknownArgumentPosition)
  , ("an omitted required directive argument is reported at the directive's `@`",
      directiveRequiredArgumentPosition)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("Fields resolve against the operation's static parent type", checkFieldExistence)
    , ("Operation roots resolve to object types", checkOperationRoots)
    , ("Field arguments resolve against the declared argument types", checkArguments)
    , ("Executable directives resolve to a declared or built-in definition listing the applied location",
        checkDirectivePlacements)
    , ("Executable directives respect their effective definition's repeatability",
        checkDirectiveRepeatability)
    , ("Directive arguments follow the effective definition's argument rules",
        checkDirectiveArguments)
    , ("Field selections match their output type's leaf or composite shape",
        checkSelectionShape)
    , ("Selections sharing a response key merge compatibly", checkResponseKeyMerging)
    , ("Every rejection carries the occurrence's exact source position", checkErrorPositions)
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
    IO.println "all field-validation checks passed"
  else
    IO.println s!"{failures} field-validation check(s) failed"
    IO.Process.exit 1
