import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed

/-!
# Schema type-model checks

Actor: a downstream Lean consumer that imports `GraphQL.Schema.Type` and
`GraphQL.Schema.WellFormed`.

Boundary: the public schema values and helpers — `Schema`, its type and directive definitions,
`Schema.findType`, `Schema.findDirectiveDefinition`, `Schema.defaultRootOperationTypes`, and
`Schema.rootErrors`/`Schema.rootsWellFormed`.

The check constructs one schema covering every schema category and observes that each definition
is retrieved by name with its declared description, type reference, directive applications,
default value, repeatability, and locations intact. It also observes that a schema preserves an
explicit description and custom root names, that the default root-name policy infers and withholds
its result under the specification's conditions, and that root validation requires a query root,
permits absent mutation and subscription roots, and refuses non-object and repeated roots. It is
pure and deterministic; no clock or network is involved.
-/

open GraphQL.Schema

private def timestamp : ScalarTypeDefinition :=
  { name := "DateTime"
    description := some "An RFC 3339 timestamp."
    directives :=
      [{ name := "specifiedBy"
         arguments := [{ name := "url", value := .string "https://example.com/datetime" }] }] }

private def node : InterfaceTypeDefinition :=
  { name := "Node"
    description := some "An object with a stable identifier."
    fields :=
      [{ name := "id"
         typeRef := .nonNull (.named "ID")
         description := some "The stable identifier." }] }

private def role : EnumTypeDefinition :=
  { name := "Role"
    description := some "A viewer's role."
    values :=
      [ { name := "ADMIN", description := some "Full access." }
      , { name := "MEMBER"
          description := some "Ordinary access."
          directives :=
            [{ name := "deprecated"
               arguments := [{ name := "reason", value := .string "use ADMIN" }] }] } ] }

private def user : ObjectTypeDefinition :=
  { name := "User"
    description := some "A person who can be searched."
    interfaces := ["Node"]
    fields :=
      [ { name := "id"
          typeRef := .nonNull (.named "ID")
          description := some "The stable identifier." }
      , { name := "friends"
          typeRef := .nonNull (.list (.nonNull (.named "User")))
          description := some "The viewer's friends."
          arguments :=
            [ { name := "first"
                typeRef := .named "Int"
                description := some "The maximum number of friends to return."
                defaultValue := some (.int "10") }
            , { name := "role", typeRef := .named "Role" } ]
          directives :=
            [{ name := "cost"
               arguments := [{ name := "weight", value := .int "2" }] }] } ] }

private def post : ObjectTypeDefinition :=
  { name := "Post", description := some "A searchable post." }

private def searchResult : UnionTypeDefinition :=
  { name := "SearchResult"
    description := some "An object returned by a search."
    members := ["User", "Post"] }

private def userFilter : InputObjectTypeDefinition :=
  { name := "UserFilter"
    description := some "The fields a user search may filter on."
    inputFields :=
      [ { name := "role"
          typeRef := .named "Role"
          description := some "Only users with this role." }
      , { name := "limit", typeRef := .named "Int", defaultValue := some (.int "20") } ] }

private def auth : DirectiveDefinition :=
  { name := "auth"
    description := some "Requires the viewer to hold one of the listed roles."
    arguments :=
      [ { name := "requires"
          typeRef := .nonNull (.list (.nonNull (.named "Role")))
          description := some "The roles that may access the position."
          defaultValue := some (.list [.enum "ADMIN"]) } ]
    repeatable := true
    locations := [.fieldDefinition, .object] }

private def sampleSchema : Schema :=
  { types :=
      [ .scalar timestamp
      , .interface node
      , .enum role
      , .object user
      , .object post
      , .union searchResult
      , .inputObject userFilter ]
    directiveDefinitions := [auth] }

private def expectType
    (name : String) (expected : TypeDefinition) : Except String Unit :=
  match sampleSchema.findType name with
  | some actual =>
    if actual == expected then .ok ()
    else .error s!"the schema returns {repr actual} for `{name}`, expected {repr expected}"
  | none => .error s!"the schema does not declare the type `{name}`"

private def checkLookup : List (String × Except String Unit) :=
  [ ("a scalar definition is retrieved intact",
      expectType "DateTime" (.scalar timestamp))
  , ("an interface definition is retrieved intact",
      expectType "Node" (.interface node))
  , ("an enum definition is retrieved intact",
      expectType "Role" (.enum role))
  , ("an object definition is retrieved intact",
      expectType "User" (.object user))
  , ("a union definition is retrieved intact",
      expectType "SearchResult" (.union searchResult))
  , ("an input object definition is retrieved intact",
      expectType "UserFilter" (.inputObject userFilter))
  ]

private def field? (definition : ObjectTypeDefinition) (name : String) :
    Option FieldDefinition :=
  definition.fields.find? fun field => field.name == name

private def argument? (field : FieldDefinition) (name : String) :
    Option InputValueDefinition :=
  field.arguments.find? fun argument => argument.name == name

private def enumValue? (definition : EnumTypeDefinition) (name : String) :
    Option EnumValueDefinition :=
  definition.values.find? fun value => value.name == name

private def scalarApplication : Except String Unit :=
  match sampleSchema.findType "DateTime" with
  | some (.scalar definition) =>
    match definition.description, definition.directives with
    | some "An RFC 3339 timestamp.", [directive] =>
      match directive.name, directive.arguments with
      | "specifiedBy", [{ name := "url", value := .string "https://example.com/datetime" }] =>
        .ok ()
      | "specifiedBy", arguments =>
        .error s!"`@specifiedBy` has arguments {repr arguments}, expected one `url` string"
      | name, _ => .error s!"the scalar's directive is `{name}`, expected `specifiedBy`"
    | some "An RFC 3339 timestamp.", directives =>
      .error s!"the `DateTime` scalar has {directives.length} directives, expected one"
    | some other, _ =>
      .error s!"the `DateTime` description is {repr other}, expected \"An RFC 3339 timestamp.\""
    | none, _ => .error "the `DateTime` scalar has no description"
  | some _ => .error "`DateTime` is not a scalar definition"
  | none => .error "the schema does not declare `DateTime`"

private def friendsField : Except String Unit :=
  match sampleSchema.findType "User" with
  | some (.object definition) =>
    match field? definition "friends" with
    | some field =>
      if field.typeRef != .nonNull (.list (.nonNull (.named "User"))) then
        .error s!"the `friends` field has type {repr field.typeRef}, expected [User!]!"
      else
        match argument? field "first" with
        | some argument =>
          match argument.description, argument.defaultValue with
          | some "The maximum number of friends to return.", some (.int "10") => .ok ()
          | _, some value =>
            .error s!"the `first` argument's default is {repr value}, expected the integer literal 10"
          | _, none => .error "the `first` argument has no default, expected 10"
        | none => .error "the `friends` field has no `first` argument"
    | none => .error "the `User` object has no `friends` field"
  | some _ => .error "`User` is not an object definition"
  | none => .error "the schema does not declare `User`"

private def memberValue : Except String Unit :=
  match sampleSchema.findType "Role" with
  | some (.enum definition) =>
    match enumValue? definition "MEMBER" with
    | some value =>
      match value.description, value.directives with
      | some "Ordinary access.", [directive] =>
        match directive.name, directive.arguments with
        | "deprecated", [{ name := "reason", value := .string "use ADMIN" }] => .ok ()
        | "deprecated", arguments =>
          .error s!"`@deprecated` has arguments {repr arguments}, expected one `reason` string"
        | name, _ => .error s!"the `MEMBER` directive is `{name}`, expected `deprecated`"
      | some other, _ =>
        .error s!"the `MEMBER` description is {repr other}, expected \"Ordinary access.\""
      | none, _ => .error "the `MEMBER` enum value has no description"
    | none => .error "the `Role` enum has no `MEMBER` value"
  | some _ => .error "`Role` is not an enum definition"
  | none => .error "the schema does not declare `Role`"

private def limitInputField : Except String Unit :=
  match sampleSchema.findType "UserFilter" with
  | some (.inputObject definition) =>
    match definition.inputFields.find? (fun field => field.name == "limit") with
    | some field =>
      match field.defaultValue with
      | some (.int "20") => .ok ()
      | some value =>
        .error s!"the `limit` input field's default is {repr value}, expected the integer literal 20"
      | none => .error "the `limit` input field has no default, expected 20"
    | none => .error "the `UserFilter` input object has no `limit` field"
  | some _ => .error "`UserFilter` is not an input object definition"
  | none => .error "the schema does not declare `UserFilter`"

private def authDefinition : Except String Unit :=
  match sampleSchema.findDirectiveDefinition "auth" with
  | some definition =>
    if definition.repeatable != true then
      .error "the `auth` directive is not repeatable, expected repeatable"
    else if definition.locations != [.fieldDefinition, .object] then
      .error s!"the `auth` locations are {repr definition.locations}, expected [field definition, object]"
    else
      match definition.arguments with
      | [argument] =>
        if argument.name != "requires" then
          .error s!"the `auth` argument is `{argument.name}`, expected `requires`"
        else if argument.typeRef != .nonNull (.list (.nonNull (.named "Role"))) then
          .error s!"the `requires` type is {repr argument.typeRef}, expected [Role!]!"
        else
          match argument.defaultValue with
          | some (.list [.enum "ADMIN"]) => .ok ()
          | some value =>
            .error s!"the `requires` default is {repr value}, expected [ADMIN]"
          | none => .error "the `requires` argument has no default, expected [ADMIN]"
      | arguments =>
        .error s!"the `auth` directive has {arguments.length} arguments, expected one"
  | none => .error "the schema does not declare the `auth` directive"

private def checkRetainedData : List (String × Except String Unit) :=
  [ ("a scalar keeps its description and directive application", scalarApplication)
  , ("an object field keeps its list type reference and argument default", friendsField)
  , ("an enum value keeps its description and directive", memberValue)
  , ("an input field keeps its default value", limitInputField)
  , ("a directive definition keeps its arguments, repeatability, and locations", authDefinition)
  ]

private def checkAbsent : List (String × Except String Unit) :=
  [ ("an undeclared type retrieves nothing",
      match sampleSchema.findType "Missing" with
      | none => .ok ()
      | some definition =>
        .error s!"the schema returns {repr definition} for `Missing`, expected nothing")
  , ("a declared type is found by the same lookup",
      match sampleSchema.findType "User" with
      | some (.object _) => .ok ()
      | some definition =>
        .error s!"the schema returns {repr definition} for `User`, expected an object definition"
      | none => .error "the schema does not declare `User`")
  , ("an undeclared directive definition retrieves nothing",
      match sampleSchema.findDirectiveDefinition "missing" with
      | none => .ok ()
      | some definition =>
        .error s!"the schema returns {repr definition} for `missing`, expected nothing")
  , ("a declared directive definition is found by the same lookup",
      match sampleSchema.findDirectiveDefinition "auth" with
      | some definition =>
        if definition.name == "auth" then .ok ()
        else .error s!"the schema returns `{definition.name}` for `auth`"
      | none => .error "the schema does not declare the `auth` directive")
  ]

private def queryType : ObjectTypeDefinition := { name := "Query" }

private def mutationType : ObjectTypeDefinition := { name := "Mutation" }

private def subscriptionType : ObjectTypeDefinition := { name := "Subscription" }

private def rootQueryType : ObjectTypeDefinition := { name := "RootQuery" }

private def rootMutationType : ObjectTypeDefinition := { name := "RootMutation" }

private def rootSubscriptionType : ObjectTypeDefinition := { name := "RootSubscription" }

private def conflictingMutation : EnumTypeDefinition := { name := "Mutation" }

private def customRootSchema : Schema :=
  { description := some "The application schema."
    queryRoot := some "RootQuery"
    mutationRoot := some "RootMutation"
    subscriptionRoot := some "RootSubscription"
    types :=
      [ .object rootQueryType
      , .object rootMutationType
      , .object rootSubscriptionType ] }

private def customRootsPreserved : Except String Unit :=
  match customRootSchema.description, customRootSchema.queryRoot,
      customRootSchema.mutationRoot, customRootSchema.subscriptionRoot with
  | some "The application schema.", some "RootQuery", some "RootMutation", some "RootSubscription" =>
    .ok ()
  | description, query, mutation, subscription =>
    .error s!"the schema preserved description {repr description} and roots \
      {repr (query, mutation, subscription)}, expected the custom names"

private def inferredRoots : Except String Unit :=
  let schema : Schema :=
    { types := [.object queryType, .object mutationType, .object subscriptionType] }
  match schema.defaultRootOperationTypes with
  | some roots =>
    if roots == ({ query := "Query"
                   mutation := some "Mutation"
                   subscription := some "Subscription" } : RootOperationTypes) then
      .ok ()
    else
      .error s!"the inferred root operation types are {repr roots}, \
        expected Query, Mutation, and Subscription"
  | none =>
    .error "default root inference was withheld for a schema with no description and no conflict"

private def inferredOptionalRoots : Except String Unit :=
  let schema : Schema := { types := [.object queryType, .object mutationType] }
  match schema.defaultRootOperationTypes with
  | some roots =>
    if roots.mutation == some "Mutation" && roots.subscription == none then
      .ok ()
    else
      .error s!"the inferred optional roots are {repr (roots.mutation, roots.subscription)}, \
        expected only Mutation"
  | none => .error "default root inference was withheld for a schema with no description and no conflict"

private def inferenceWithheldForDescription : Except String Unit :=
  let schema : Schema :=
    { description := some "The application schema.", types := [.object queryType] }
  match schema.defaultRootOperationTypes with
  | none => .ok ()
  | some roots =>
    .error s!"default root inference produced {repr roots} for a described schema, expected nothing"

private def inferenceWithheldForConflict : Except String Unit :=
  let schema : Schema := { types := [.object queryType, .enum conflictingMutation] }
  match schema.defaultRootOperationTypes with
  | none => .ok ()
  | some roots =>
    .error s!"default root inference produced {repr roots} for a schema whose `Mutation` \
      type is not an object, expected nothing"

private def customRootsWellFormed : Except String Unit :=
  if customRootSchema.rootsWellFormed then .ok ()
  else
    .error s!"the custom-root schema has root errors {repr customRootSchema.rootErrors}, \
      expected none"

private def missingQueryRoot : Except String Unit :=
  let schema : Schema := { types := [.object queryType] }
  if schema.rootErrors == [.missingQueryRoot] then .ok ()
  else
    .error s!"the root errors are {repr schema.rootErrors}, expected only a missing query root"

private def queryRootOnly : Except String Unit :=
  let schema : Schema := { queryRoot := some "Query", types := [.object queryType] }
  if schema.rootsWellFormed then .ok ()
  else
    .error s!"the query-only schema has root errors {repr schema.rootErrors}, expected none"

private def allRoots : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      mutationRoot := some "Mutation"
      subscriptionRoot := some "Subscription"
      types := [.object queryType, .object mutationType, .object subscriptionType] }
  if schema.rootsWellFormed then .ok ()
  else .error s!"the three-root schema has root errors {repr schema.rootErrors}, expected none"

private def nonObjectRoot : Except String Unit :=
  let schema : Schema := { queryRoot := some "Role", types := [.object queryType, .enum role] }
  if schema.rootErrors == [.rootIsNotObject .query "Role"] then .ok ()
  else
    .error s!"the root errors are {repr schema.rootErrors}, \
      expected only a non-object query root"

private def repeatedRoot : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query", mutationRoot := some "Query", types := [.object queryType] }
  if schema.rootErrors == [.rootsAreNotDistinct .query .mutation "Query"] then .ok ()
  else
    .error s!"the root errors are {repr schema.rootErrors}, \
      expected only the repeated query and mutation root"

private def checkRoots : List (String × Except String Unit) :=
  [ ("a schema preserves an explicit description and custom root names", customRootsPreserved)
  , ("a schema with no description infers the default root names", inferredRoots)
  , ("default inference omits an absent mutation and subscription root", inferredOptionalRoots)
  , ("a schema description withholds default root inference", inferenceWithheldForDescription)
  , ("a conflicting default-name type withholds default root inference",
      inferenceWithheldForConflict)
  , ("a schema whose roots are custom object types is well formed", customRootsWellFormed)
  , ("a schema that omits its query root is refused", missingQueryRoot)
  , ("a schema with only a query root is well formed", queryRootOnly)
  , ("a schema with all three object roots is well formed", allRoots)
  , ("a root naming a non-object type is refused", nonObjectRoot)
  , ("two roots naming the same type are refused", repeatedRoot)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("A schema retrieves each declared type definition intact", checkLookup)
    , ("Retrieved definitions retain their declared data", checkRetainedData)
    , ("An undeclared name retrieves nothing", checkAbsent)
    , ("A schema's description, roots, and root validation follow the specification", checkRoots)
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
    IO.println "all schema type-model checks passed"
  else
    IO.println s!"{failures} schema type-model check(s) failed"
    IO.Process.exit 1
