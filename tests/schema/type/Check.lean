import GraphQL.Schema.Type
import GraphQL.Schema.WellFormed

/-!
# Schema type-model checks

Actor: a downstream Lean consumer that imports `GraphQL.Schema.Type` and
`GraphQL.Schema.WellFormed`.

Boundary: the public schema values and helpers — `Schema`, its type and directive definitions,
`Schema.findType`, `Schema.findDirectiveDefinition`, `Schema.defaultRootOperationTypes`, and
`Schema.rootErrors`/`Schema.rootsWellFormed`, together with
`Schema.typeReferenceErrors`/`Schema.typeReferencesWellFormed`,
`Schema.duplicateFieldErrors`/`Schema.duplicateFieldsWellFormed`,
`Schema.interfaceCompatibilityErrors`/`Schema.interfacesCompatible`,
`Schema.directiveApplicationErrors`/`Schema.directiveApplicationsWellFormed`, and the combined
`Schema.errors`/`Schema.wellFormed`.

The check constructs one schema covering every schema category and observes that each definition
is retrieved by name with its declared description, type reference, directive applications,
default value, repeatability, and locations intact. It also observes that a schema preserves its
attached directive applications in declared order and that a directive definition preserves its
attached applications in declared order together with its directive-definition location. It
observes that a schema preserves an explicit description and custom root names, that the default
root-name policy infers and withholds its result under the specification's conditions, and that
root validation requires a query root, permits absent mutation and subscription roots, and
refuses non-object and repeated roots. It
then observes that well-formedness resolves every type reference and enforces its position: input
values accept scalar, enum, and input-object types; field returns accept scalar, object,
interface, union, and enum types; interfaces name interfaces; union members name objects; and
unknown or wrong-kind references are refused through list and non-null wrappers alike. The five
built-in scalar names resolve as scalars in input and output positions without a declaration,
remain absent from type lookup, and are refused in interface, union, and root positions. It also
observes that a schema default must be constant: a variable is refused at the top level and
inside list and object values in object and interface field arguments, input-object fields, and
directive-definition arguments, while constant defaults are accepted and an applied directive's
arguments are not treated as schema defaults. It observes that an object or interface definition
whose final field list repeats a name is refused, because the assembled model carries no
extension provenance, while unique field names are accepted, including the same name in different
definitions. It observes that every object and interface implementation is compatible with each
interface it declares: inherited interfaces are also declared, every interface field is present
with equal same-named argument type references and a covariant return type, extra arguments are
optional, and implementation-only field deprecation is refused while interface-only deprecation
is accepted. It observes that every type-system directive application is checked against its
effective directive definition: undeclared built-in applications are accepted at their specified
locations and refused elsewhere, a declared directive keeps its own locations and repeatability
over the built-in table, a non-repeatable directive applied more than once at one site is
refused, an application with no effective definition is not refused, and every site carrying
attached directives is visited. It observes that every type-system directive application's
arguments are checked against that effective definition: an unknown argument name, a duplicate
argument name, a missing required argument, and an incompatible constant literal are refused,
while a variable-bearing value is left unchecked. Directive-argument errors follow
directive-application errors and precede the input-cycle error. Finally, it observes that an
input-object cycle is
refused only when every edge is a required singular reference — outer non-null, free of list
wrappers, and without a default value — while a nullable, list-wrapped, or defaulted recursive
edge is accepted. It is pure and deterministic; no clock or network is involved.
-/

open GraphQL.Schema
open GraphQL.Language (Argument Directive Value)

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
    locations := [.fieldDefinition, .object, .directiveDefinition]
    directives :=
      [ { name := "deprecated"
          arguments := [{ name := "reason", value := .string "use `authorize`" }] }
      , { name := "meta"
          arguments :=
            [ { name := "owner", value := .string "security" }
            , { name := "since", value := .string "2024-01-01" } ] } ] }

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
    else if definition.locations != [.fieldDefinition, .object, .directiveDefinition] then
      .error s!"the `auth` locations are {repr definition.locations}, \
        expected [field definition, object, directive definition]"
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

private def authApplications : Except String Unit :=
  match sampleSchema.findDirectiveDefinition "auth" with
  | some definition =>
    match definition.directives with
    | [first, second] =>
      match first.name, first.arguments, second.name, second.arguments with
      | "deprecated", [{ name := "reason", value := .string "use `authorize`" }],
          "meta", [{ name := "owner", value := .string "security" },
                   { name := "since", value := .string "2024-01-01" }] =>
        .ok ()
      | firstName, firstArguments, secondName, secondArguments =>
        .error s!"the `auth` applications are ({firstName}, {repr firstArguments}) then \
          ({secondName}, {repr secondArguments}), expected `@deprecated(reason: \"use \
          `authorize`\")` then `@meta(owner: \"security\", since: \"2024-01-01\")`"
    | directives =>
      .error s!"the `auth` directive definition has {directives.length} applications, \
        expected two"
  | none => .error "the schema does not declare the `auth` directive"

private def checkRetainedData : List (String × Except String Unit) :=
  [ ("a scalar keeps its description and directive application", scalarApplication)
  , ("an object field keeps its list type reference and argument default", friendsField)
  , ("an enum value keeps its description and directive", memberValue)
  , ("an input field keeps its default value", limitInputField)
  , ("a directive definition keeps its arguments, repeatability, and locations", authDefinition)
  , ("a directive definition keeps its attached directive applications in declared order",
      authApplications)
  ]

private def schemaDirectives : List Directive :=
  [ { name := "auth"
      arguments := [{ name := "requires", value := .list [.enum "ADMIN", .enum "MEMBER"] }] }
  , { name := "deprecated"
      arguments := [{ name := "reason", value := .string "use the v2 schema" }] }
  , { name := "cost", arguments := [{ name := "weight", value := .int "2" }] } ]

private def schemaDirectivesPreserved : Except String Unit :=
  let schema : Schema := { directives := schemaDirectives }
  if schema.directives == schemaDirectives then .ok ()
  else
    .error s!"the schema preserved directive applications {repr schema.directives}, \
      expected {repr schemaDirectives}"

private def checkSchemaDirectives : List (String × Except String Unit) :=
  [ ("a schema preserves its attached directive applications in declared order",
      schemaDirectivesPreserved)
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

private def expectTypeReferenceErrors
    (schema : Schema) (expected : List SchemaError) : Except String Unit :=
  if schema.typeReferenceErrors == expected then .ok ()
  else
    .error s!"the type-reference errors are {repr schema.typeReferenceErrors}, \
      expected {repr expected}"

private def referenceInt : ScalarTypeDefinition := { name := "Int" }

private def referenceID : ScalarTypeDefinition := { name := "ID" }

private def referenceRole : EnumTypeDefinition :=
  { name := "Role", values := [{ name := "ADMIN" }] }

private def referenceNode : InterfaceTypeDefinition :=
  { name := "Node", fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }

private def referencePost : ObjectTypeDefinition :=
  { name := "Post", fields := [{ name := "id", typeRef := .named "ID" }] }

private def referenceUser : ObjectTypeDefinition :=
  { name := "User"
    interfaces := ["Node"]
    fields :=
      [ { name := "id", typeRef := .nonNull (.named "ID") }
      , { name := "friends"
          typeRef := .nonNull (.list (.nonNull (.named "User")))
          arguments :=
            [ { name := "first", typeRef := .named "Int" }
            , { name := "role", typeRef := .named "Role" } ] }
      , { name := "role", typeRef := .named "Role" }
      , { name := "related", typeRef := .named "Node" }
      , { name := "search", typeRef := .named "SearchResult" } ] }

private def referenceSearchResult : UnionTypeDefinition :=
  { name := "SearchResult", members := ["User", "Post"] }

private def referenceFilter : InputObjectTypeDefinition :=
  { name := "UserFilter"
    inputFields :=
      [ { name := "role", typeRef := .named "Role" }
      , { name := "limit", typeRef := .named "Int" }
      , { name := "nested", typeRef := .list (.nonNull (.named "UserFilter")) } ] }

private def referenceAuth : DirectiveDefinition :=
  { name := "auth"
    arguments :=
      [ { name := "filter", typeRef := .named "UserFilter" }
      , { name := "roles", typeRef := .nonNull (.list (.nonNull (.named "Role"))) }
      , { name := "weight", typeRef := .named "Int" } ] }

private def referenceSchema : Schema :=
  { queryRoot := some "User"
    types :=
      [ .scalar referenceInt
      , .scalar referenceID
      , .enum referenceRole
      , .interface referenceNode
      , .object referenceUser
      , .object referencePost
      , .union referenceSearchResult
      , .inputObject referenceFilter ]
    directiveDefinitions := [referenceAuth] }

private def validTypeReferences : Except String Unit :=
  if referenceSchema.wellFormed then .ok ()
  else .error s!"the schema reports errors {repr referenceSchema.errors}, expected none"

private def wrappedInputAndOutputAccepted : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .scalar { name := "Int" }
        , .inputObject { name := "Filter" }
        , .inputObject { name := "In", inputFields := [{ name := "f", typeRef := .list (.nonNull (.named "Filter")) }] }
        , .object { name := "Obj", fields := [{ name := "out", typeRef := .nonNull (.list (.nonNull (.named "Obj"))), arguments := [{ name := "a", typeRef := .nonNull (.list (.nonNull (.named "Int"))) }] }] } ] }
  expectTypeReferenceErrors schema []

private def unknownInputReference : Except String Unit :=
  let schema : Schema :=
    { types :=
        [.inputObject { name := "In", inputFields := [{ name := "f", typeRef := .named "Missing" }] }] }
  expectTypeReferenceErrors schema [.unknownType "Missing"]

private def unknownOutputReference : Except String Unit :=
  let schema : Schema :=
    { types :=
        [.object { name := "Obj", fields := [{ name := "f", typeRef := .list (.named "Missing") }] }] }
  expectTypeReferenceErrors schema [.unknownType "Missing"]

private def wrappedInputWrongKind : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .object { name := "Obj" }
        , .object { name := "Holder", fields := [{ name := "f", typeRef := .named "Obj", arguments := [{ name := "a", typeRef := .nonNull (.list (.nonNull (.named "Obj"))) }] }] } ] }
  expectTypeReferenceErrors schema [.typeInWrongPosition .inputValue "Obj"]

private def wrappedOutputWrongKind : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .inputObject { name := "In" }
        , .object { name := "Obj", fields := [{ name := "f", typeRef := .nonNull (.list (.nonNull (.named "In"))) }] } ] }
  expectTypeReferenceErrors schema [.typeInWrongPosition .fieldOutput "In"]

private def inputWrongKinds : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .object { name := "Obj" }
        , .interface { name := "Iface" }
        , .union { name := "Union" }
        , .object { name := "Holder", fields := [{ name := "f", typeRef := .named "Obj", arguments := [{ name := "object", typeRef := .named "Obj" }, { name := "interface", typeRef := .named "Iface" }, { name := "union", typeRef := .named "Union" }] }] } ] }
  expectTypeReferenceErrors schema
    [ .typeInWrongPosition .inputValue "Obj"
    , .typeInWrongPosition .inputValue "Iface"
    , .typeInWrongPosition .inputValue "Union" ]

private def outputWrongKind : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .inputObject { name := "In" }
        , .object { name := "Obj", fields := [{ name := "f", typeRef := .named "In" }] } ] }
  expectTypeReferenceErrors schema [.typeInWrongPosition .fieldOutput "In"]

private def interfaceFieldReferences : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .inputObject { name := "In" }
        , .object { name := "Obj" }
        , .interface { name := "Iface", fields := [{ name := "f", typeRef := .named "In", arguments := [{ name := "a", typeRef := .named "Obj" }] }] } ] }
  expectTypeReferenceErrors schema
    [ .typeInWrongPosition .fieldOutput "In"
    , .typeInWrongPosition .inputValue "Obj" ]

private def interfaceImplementationWrongKinds : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .object { name := "Obj" }
        , .interface { name := "Iface", interfaces := ["Obj", "Missing"] } ] }
  expectTypeReferenceErrors schema
    [ .typeInWrongPosition .interfaceImplementation "Obj"
    , .unknownType "Missing" ]

private def objectImplementingObject : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .object { name := "Obj" }
        , .object { name := "Holder", interfaces := ["Obj"] } ] }
  expectTypeReferenceErrors schema
    [.typeInWrongPosition .interfaceImplementation "Obj"]

private def unionMemberWrongKinds : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .interface { name := "Iface" }
        , .scalar { name := "Int" }
        , .union { name := "Results", members := ["Iface", "Int", "Missing"] } ] }
  expectTypeReferenceErrors schema
    [ .typeInWrongPosition .unionMember "Iface"
    , .typeInWrongPosition .unionMember "Int"
    , .unknownType "Missing" ]

private def directiveArgumentWrongKind : Except String Unit :=
  let schema : Schema :=
    { types := [.object { name := "Obj" }]
      directiveDefinitions :=
        [{ name := "d", arguments := [{ name := "a", typeRef := .named "Obj" }] }] }
  expectTypeReferenceErrors schema [.typeInWrongPosition .inputValue "Obj"]

private def directiveArgumentUnknown : Except String Unit :=
  let schema : Schema :=
    { directiveDefinitions :=
        [{ name := "d"
           arguments := [{ name := "a", typeRef := .list (.named "Missing") }] }] }
  expectTypeReferenceErrors schema [.unknownType "Missing"]

/-- A schema that names every built-in scalar as an input and output reference without declaring
any of them, and declares one object for type lookup. -/
private def builtinReferenceSchema : Schema :=
  { queryRoot := some "Scalars",
    types :=
      [ .object
          { name := "Scalars",
            fields :=
              [ { name := "int", typeRef := .named "Int" }
              , { name := "float", typeRef := .named "Float" }
              , { name := "string", typeRef := .named "String" }
              , { name := "boolean", typeRef := .named "Boolean" }
              , { name := "id", typeRef := .named "ID" }
              , { name := "wrapped",
                  typeRef := .nonNull (.list (.nonNull (.named "Boolean"))),
                  arguments :=
                    [ { name := "int", typeRef := .named "Int" }
                    , { name := "float", typeRef := .named "Float" }
                    , { name := "string", typeRef := .named "String" }
                    , { name := "boolean", typeRef := .named "Boolean" }
                    , { name := "id", typeRef := .named "ID" } ] } ] }
      , .inputObject
          { name := "Filter",
            inputFields :=
              [ { name := "int", typeRef := .named "Int" }
              , { name := "float", typeRef := .named "Float" }
              , { name := "string", typeRef := .named "String" }
              , { name := "boolean", typeRef := .named "Boolean" }
              , { name := "id", typeRef := .named "ID" } ] } ]
    directiveDefinitions :=
      [ { name := "d",
          arguments :=
            [ { name := "int", typeRef := .named "Int" }
            , { name := "float", typeRef := .named "Float" }
            , { name := "string", typeRef := .named "String" }
            , { name := "boolean", typeRef := .named "Boolean" }
            , { name := "id", typeRef := .named "ID" } ] } ] }

private def builtinScalarReferencesAccepted : Except String Unit :=
  if builtinReferenceSchema.wellFormed then .ok ()
  else
    .error s!"the schema reports reference errors \
      {repr builtinReferenceSchema.typeReferenceErrors} and errors \
      {repr builtinReferenceSchema.errors}, expected none"

private def builtinScalarsStayUndeclared : Except String Unit :=
  match builtinReferenceSchema.findType "Int", builtinReferenceSchema.findType "Scalars" with
  | none, some (.object _) => .ok ()
  | found, declared =>
    .error s!"type lookup returns {repr found} for `Int` and {repr declared} for `Scalars`, \
      expected nothing for the built-in and the declared object"

private def builtinScalarsInWrongPositions : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .interface { name := "Iface", interfaces := ["Int", "ID"] }
        , .union { name := "Results", members := ["Float", "Boolean"] }
        , .object { name := "Obj", interfaces := ["String"] } ] }
  expectTypeReferenceErrors schema
    [ .typeInWrongPosition .interfaceImplementation "Int"
    , .typeInWrongPosition .interfaceImplementation "ID"
    , .typeInWrongPosition .unionMember "Float"
    , .typeInWrongPosition .unionMember "Boolean"
    , .typeInWrongPosition .interfaceImplementation "String" ]

private def builtinScalarRootIsNotObject : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "ID", types := [.object { name := "Query" }] }
  if schema.errors == [.rootIsNotObject .query "ID"] && !schema.wellFormed then .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors} and well-formedness \
      {repr schema.wellFormed}, expected only a non-object `ID` query root"

private def builtinScalarLookalikeUnknown : Except String Unit :=
  let schema : Schema :=
    { types :=
        [ .inputObject
            { name := "In",
              inputFields := [{ name := "f", typeRef := .named "Integer" }] } ] }
  expectTypeReferenceErrors schema [.unknownType "Integer"]

private def rootsRemainChecked : Except String Unit :=
  let schema : Schema := { queryRoot := some "Role", types := [.enum referenceRole] }
  if schema.errors == [.rootIsNotObject .query "Role"] && !schema.wellFormed then .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors} and well-formedness \
      {repr schema.wellFormed}, expected only a non-object root and an ill-formed schema"

private def errorsCombineRootsAndReferences : Except String Unit :=
  let schema : Schema :=
    { types :=
        [.object { name := "Obj", fields := [{ name := "f", typeRef := .named "Missing" }] }] }
  if schema.errors == [.missingQueryRoot, .unknownType "Missing"] && !schema.wellFormed then
    .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors}, \
      expected a missing query root followed by the unknown reference"

private def checkTypeReferences : List (String × Except String Unit) :=
  [ ("a schema with valid references in every position is well formed", validTypeReferences)
  , ("list and non-null wrappers preserve an input or output type's kind",
      wrappedInputAndOutputAccepted)
  , ("an unknown input reference is refused", unknownInputReference)
  , ("an unknown output reference is refused", unknownOutputReference)
  , ("a wrapped object reference in an input position is refused", wrappedInputWrongKind)
  , ("a wrapped input-object reference in an output position is refused",
      wrappedOutputWrongKind)
  , ("input positions refuse object, interface, and union references", inputWrongKinds)
  , ("an output position refuses an input-object reference", outputWrongKind)
  , ("an interface's fields are validated like an object's", interfaceFieldReferences)
  , ("interface implementations must name interfaces", interfaceImplementationWrongKinds)
  , ("an object implementing another object is refused", objectImplementingObject)
  , ("union members must name objects", unionMemberWrongKinds)
  , ("a directive argument of the wrong kind is refused", directiveArgumentWrongKind)
  , ("an unknown directive argument reference is refused", directiveArgumentUnknown)
  , ("all five built-in scalar names are accepted as input and output references",
      builtinScalarReferencesAccepted)
  , ("built-in scalar names remain absent from type lookup", builtinScalarsStayUndeclared)
  , ("built-in scalar names are refused as interface and union references",
      builtinScalarsInWrongPositions)
  , ("a built-in scalar name used as a root is refused as a non-object",
      builtinScalarRootIsNotObject)
  , ("a name resembling a built-in scalar is still unknown", builtinScalarLookalikeUnknown)
  , ("the combined checks still refuse a non-object operation root", rootsRemainChecked)
  , ("the combined errors report roots before references", errorsCombineRootsAndReferences)
  ]

private def variableDefault : Value := .variable "token"

private def listVariableDefault : Value := .list [.int "1", .variable "token"]

private def objectVariableDefault : Value :=
  .object [("enabled", .boolean true), ("token", .variable "token")]

private def deeplyNestedVariableDefault : Value :=
  .list [.object [("config", .object [("ids", .list [.int "1", .variable "token"])])]]

private def fieldArgumentDefaultSchema (value : Value) : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .scalar { name := "Int" }
      , .object
          { name := "Query"
            fields :=
              [{ name := "search"
                 typeRef := .named "Int"
                 arguments :=
                   [{ name := "token"
                      typeRef := .named "Int"
                      defaultValue := some value }] }] } ] }

private def interfaceFieldArgumentDefaultSchema (value : Value) : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .scalar { name := "Int" }
      , .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [{ name := "lookup"
                 typeRef := .named "Int"
                 arguments :=
                   [{ name := "token"
                      typeRef := .named "Int"
                      defaultValue := some value }] }] } ] }

private def inputFieldDefaultSchema (value : Value) : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .scalar { name := "Int" }
      , .object { name := "Query" }
      , .inputObject
          { name := "Filter"
            inputFields :=
              [{ name := "token"
                 typeRef := .named "Int"
                 defaultValue := some value }] } ] }

private def directiveArgumentDefaultSchema (value : Value) : Schema :=
  { queryRoot := some "Query"
    types := [.scalar { name := "Int" }, .object { name := "Query" }]
    directiveDefinitions :=
      [{ name := "auth"
         arguments :=
           [{ name := "token"
              typeRef := .named "Int"
              defaultValue := some value }] }] }

private def expectErrors (schema : Schema) (expected : List SchemaError) : Except String Unit :=
  if schema.errors == expected then .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors}, expected {repr expected}"

private def validConstantDefaults : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .scalar { name := "Int" }
        , .enum { name := "Role", values := [{ name := "ADMIN" }] }
        , .inputObject
            { name := "Filter"
              inputFields :=
                [ { name := "role"
                    typeRef := .named "Role"
                    defaultValue := some (.enum "ADMIN") }
                , { name := "tags"
                    typeRef := .list (.named "Int")
                    defaultValue := some (.list [.int "1", .int "2"]) }
                , { name := "config"
                    typeRef := .named "Int"
                    defaultValue :=
                      some (.object [("enabled", .boolean true), ("ids", .list [.int "3"])]) } ] }
        , .interface
            { name := "Node"
              fields :=
                [{ name := "lookup"
                   typeRef := .named "Int"
                   arguments :=
                     [ { name := "first"
                         typeRef := .named "Int"
                         defaultValue := some (.int "5") }
                     , { name := "tags"
                         typeRef := .list (.named "Int")
                         defaultValue := some (.list [.int "1", .int "2"]) }
                     , { name := "config"
                         typeRef := .named "Int"
                         defaultValue :=
                           some (.object [("enabled", .boolean true),
                                          ("ids", .list [.int "3"])]) } ] }] }
        , .object
            { name := "Query"
              fields :=
                [{ name := "search"
                   typeRef := .named "Int"
                   arguments :=
                     [ { name := "first"
                         typeRef := .named "Int"
                         defaultValue := some (.int "10") }
                     , { name := "filter"
                         typeRef := .named "Filter"
                         defaultValue := some (.object [("role", .enum "ADMIN")]) } ] }] } ]
      directiveDefinitions :=
        [{ name := "auth"
           arguments :=
             [{ name := "requires"
                typeRef := .list (.named "Role")
                defaultValue := some (.list [.enum "ADMIN"]) }] }] }
  if schema.wellFormed then .ok ()
  else
    .error s!"the schema with constant defaults reports errors {repr schema.errors}, expected none"

private def appliedDirectiveVariableAccepted : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .scalar { name := "Int" }
        , .object
            { name := "Query"
              fields :=
                [{ name := "flag"
                   typeRef := .named "Int"
                   directives :=
                     [{ name := "deprecated"
                        arguments := [{ name := "reason", value := .variable "enabled" }] }] }] } ] }
  if schema.wellFormed then .ok ()
  else
    .error s!"a variable in an applied directive's arguments produced errors \
      {repr schema.errors}, expected none"

private def referenceAndDefaultErrors : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object { name := "Query" }
        , .inputObject
            { name := "Filter"
              inputFields :=
                [{ name := "token"
                   typeRef := .named "Missing"
                   defaultValue := some (.variable "token") }] } ] }
  expectErrors schema [.unknownType "Missing", .nonConstantDefault "token"]

private def checkConstantDefaults : List (String × Except String Unit) :=
  [ ("constant defaults in every default-bearing definition are accepted", validConstantDefaults)
  , ("a constant in an interface field argument's default is accepted",
      expectErrors (interfaceFieldArgumentDefaultSchema (.int "10")) [])
  , ("a top-level variable in a field argument's default is refused",
      expectErrors (fieldArgumentDefaultSchema variableDefault) [.nonConstantDefault "token"])
  , ("a variable inside a list in a field argument's default is refused",
      expectErrors (fieldArgumentDefaultSchema listVariableDefault) [.nonConstantDefault "token"])
  , ("a variable inside an object in a field argument's default is refused",
      expectErrors (fieldArgumentDefaultSchema objectVariableDefault) [.nonConstantDefault "token"])
  , ("a top-level variable in an interface field argument's default is refused",
      expectErrors (interfaceFieldArgumentDefaultSchema variableDefault)
        [.nonConstantDefault "token"])
  , ("a variable inside a list in an interface field argument's default is refused",
      expectErrors (interfaceFieldArgumentDefaultSchema listVariableDefault)
        [.nonConstantDefault "token"])
  , ("a variable inside an object in an interface field argument's default is refused",
      expectErrors (interfaceFieldArgumentDefaultSchema objectVariableDefault)
        [.nonConstantDefault "token"])
  , ("a top-level variable in an input field's default is refused",
      expectErrors (inputFieldDefaultSchema variableDefault) [.nonConstantDefault "token"])
  , ("a variable inside a list in an input field's default is refused",
      expectErrors (inputFieldDefaultSchema listVariableDefault) [.nonConstantDefault "token"])
  , ("a variable inside an object in an input field's default is refused",
      expectErrors (inputFieldDefaultSchema objectVariableDefault) [.nonConstantDefault "token"])
  , ("a top-level variable in a directive argument's default is refused",
      expectErrors (directiveArgumentDefaultSchema variableDefault) [.nonConstantDefault "token"])
  , ("a variable inside a list in a directive argument's default is refused",
      expectErrors (directiveArgumentDefaultSchema listVariableDefault) [.nonConstantDefault "token"])
  , ("a variable inside an object in a directive argument's default is refused",
      expectErrors (directiveArgumentDefaultSchema objectVariableDefault) [.nonConstantDefault "token"])
  , ("a variable deeply nested in a directive argument's default is refused",
      expectErrors (directiveArgumentDefaultSchema deeplyNestedVariableDefault)
        [.nonConstantDefault "token"])
  , ("a variable in an applied directive's argument is not a schema default",
      appliedDirectiveVariableAccepted)
  , ("a schema reports reference errors before constant-default errors", referenceAndDefaultErrors)
  ]

private def inputCycleSchema (inputs : List InputObjectTypeDefinition) : Schema :=
  { queryRoot := some "Query"
    types := [.object queryType, .scalar referenceInt] ++
      inputs.map fun definition => .inputObject definition }

private def requiredFirstInput : InputObjectTypeDefinition :=
  { name := "First"
    inputFields := [{ name := "second", typeRef := .nonNull (.named "Second") }] }

private def requiredSecondInput : InputObjectTypeDefinition :=
  { name := "Second"
    inputFields := [{ name := "first", typeRef := .nonNull (.named "First") }] }

private def defaultedSecondInput : InputObjectTypeDefinition :=
  { name := "Second"
    inputFields :=
      [{ name := "first"
         typeRef := .nonNull (.named "First")
         defaultValue := some (.object []) }] }

private def requiredSelfInput : InputObjectTypeDefinition :=
  { name := "Example"
    inputFields := [{ name := "self", typeRef := .nonNull (.named "Example") }] }

private def nullableSelfInput : InputObjectTypeDefinition :=
  { name := "Example"
    inputFields := [{ name := "self", typeRef := .named "Example" }] }

private def listSelfInput : InputObjectTypeDefinition :=
  { name := "Example"
    inputFields :=
      [{ name := "self", typeRef := .nonNull (.list (.nonNull (.named "Example"))) }] }

private def defaultedSelfInput : InputObjectTypeDefinition :=
  { name := "Example"
    inputFields :=
      [{ name := "self"
         typeRef := .nonNull (.named "Example")
         defaultValue := some (.object []) }] }

private def scalarReferenceInput : InputObjectTypeDefinition :=
  { name := "Example"
    inputFields := [{ name := "count", typeRef := .nonNull (.named "Int") }] }

private def outerInput : InputObjectTypeDefinition :=
  { name := "Outer"
    inputFields := [{ name := "first", typeRef := .nonNull (.named "First") }] }

private def unknownRequiredNames : List String :=
  ["UnknownOne", "UnknownTwo", "UnknownThree", "UnknownFour", "UnknownFive"]

private def unknownRequiredInputs : List InputValueDefinition :=
  unknownRequiredNames.map fun name =>
    { name := "unknown" ++ name, typeRef := .nonNull (.named name) }

private def paddedFirstInput : InputObjectTypeDefinition :=
  { name := "First"
    inputFields := unknownRequiredInputs ++
      [{ name := "second", typeRef := .nonNull (.named "Second") }] }

private def paddedSecondInput : InputObjectTypeDefinition :=
  { name := "Second"
    inputFields := unknownRequiredInputs ++
      [{ name := "third", typeRef := .nonNull (.named "Third") }] }

private def paddedThirdInput : InputObjectTypeDefinition :=
  { name := "Third"
    inputFields := unknownRequiredInputs ++
      [{ name := "first", typeRef := .nonNull (.named "First") }] }

private def paddedThreeNodeSchema : Schema :=
  inputCycleSchema [paddedFirstInput, paddedSecondInput, paddedThirdInput]

private def paddedRequiredCycle : Except String Unit :=
  let schema := paddedThreeNodeSchema
  if schema.inputCycleErrors == [.requiredInputCycle ["First", "Second", "Third", "First"]] &&
      !schema.inputCyclesWellFormed then
    .ok ()
  else
    .error s!"the input-cycle errors are {repr schema.inputCycleErrors} and input-cycle \
      well-formedness is {repr schema.inputCyclesWellFormed}, expected the three-object cycle \
      ahead of five unrelated unknown required references per node"

private def paddedCyclePreservesUnknownErrors : Except String Unit :=
  let unknownErrors : List SchemaError := unknownRequiredNames.map SchemaError.unknownType
  let expected :=
    unknownErrors ++ unknownErrors ++ unknownErrors ++
      [.requiredInputCycle ["First", "Second", "Third", "First"]]
  expectErrors paddedThreeNodeSchema expected

private def requiredTwoNodeCycle : Except String Unit :=
  expectErrors (inputCycleSchema [requiredFirstInput, requiredSecondInput])
    [.requiredInputCycle ["First", "Second", "First"]]

private def requiredSelfCycle : Except String Unit :=
  expectErrors (inputCycleSchema [requiredSelfInput])
    [.requiredInputCycle ["Example", "Example"]]

private def nullableRecursionAccepted : Except String Unit :=
  expectErrors (inputCycleSchema [nullableSelfInput]) []

private def listRecursionAccepted : Except String Unit :=
  expectErrors (inputCycleSchema [listSelfInput]) []

private def defaultedNonNullRecursionAccepted : Except String Unit :=
  expectErrors (inputCycleSchema [defaultedSelfInput]) []

private def defaultedEdgeBreaksCycle : Except String Unit :=
  expectErrors (inputCycleSchema [requiredFirstInput, defaultedSecondInput]) []

private def requiredScalarReferenceAccepted : Except String Unit :=
  expectErrors (inputCycleSchema [scalarReferenceInput]) []

private def cycleAfterNonCyclicInput : Except String Unit :=
  expectErrors (inputCycleSchema [outerInput, requiredFirstInput, requiredSecondInput])
    [.requiredInputCycle ["First", "Second", "First"]]

private def inputCycleHelperReportsCycle : Except String Unit :=
  let schema := inputCycleSchema [requiredFirstInput, requiredSecondInput]
  if schema.inputCycleErrors == [.requiredInputCycle ["First", "Second", "First"]] &&
      !schema.inputCyclesWellFormed then
    .ok ()
  else
    .error s!"the input-cycle errors are {repr schema.inputCycleErrors} and input-cycle \
      well-formedness is {repr schema.inputCyclesWellFormed}, expected one two-object cycle"

private def inputCycleErrorAfterRootError : Except String Unit :=
  let schema : Schema :=
    { types := [.inputObject requiredFirstInput, .inputObject requiredSecondInput] }
  if schema.errors == [.missingQueryRoot, .requiredInputCycle ["First", "Second", "First"]] &&
      !schema.wellFormed then
    .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors} and well-formedness \
      {repr schema.wellFormed}, expected a missing query root followed by the required cycle"

private def checkInputCycles : List (String × Except String Unit) :=
  [ ("a required singular cycle between two input objects is refused", requiredTwoNodeCycle)
  , ("a required singular self-cycle is refused", requiredSelfCycle)
  , ("a nullable recursive edge is accepted", nullableRecursionAccepted)
  , ("a non-null list recursive edge is accepted", listRecursionAccepted)
  , ("a non-null recursive edge with a constant default is accepted",
      defaultedNonNullRecursionAccepted)
  , ("a defaulted non-null edge breaks a two-object cycle", defaultedEdgeBreaksCycle)
  , ("a required singular reference to a non-input type is accepted",
      requiredScalarReferenceAccepted)
  , ("a cycle not involving the first input object is still found", cycleAfterNonCyclicInput)
  , ("the input-cycle check alone reports the forbidden cycle", inputCycleHelperReportsCycle)
  , ("the combined errors report the input cycle after the root errors",
      inputCycleErrorAfterRootError)
  , ("unknown required references do not hide a three-object cycle", paddedRequiredCycle)
  , ("the combined errors retain the unknown references and the cycle",
      paddedCyclePreservesUnknownErrors)
  ]

private def uniqueFieldNamesSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object
          { name := "Query"
            fields :=
              [ { name := "user", typeRef := .named "User" }
              , { name := "node", typeRef := .named "Node" } ] }
      , .object
          { name := "User"
            fields :=
              [ { name := "id", typeRef := .named "ID" }
              , { name := "name", typeRef := .named "String" } ] }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "id", typeRef := .named "ID" }
              , { name := "label", typeRef := .named "String" } ] } ] }

private def duplicateObjectFieldSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query" }
      , .object
          { name := "User"
            fields :=
              [ { name := "id", typeRef := .named "ID" }
              , { name := "name", typeRef := .named "String" }
              , { name := "id", typeRef := .named "ID" } ] } ] }

private def duplicateInterfaceFieldSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "id", typeRef := .named "ID" }
              , { name := "id", typeRef := .named "ID" } ] } ] }

private def tripleDuplicateObjectFieldSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query" }
      , .object
          { name := "User"
            fields :=
              [ { name := "id", typeRef := .named "ID" }
              , { name := "id", typeRef := .named "ID" }
              , { name := "id", typeRef := .named "ID" } ] } ] }

private def duplicateWithReferenceErrorSchema : Schema :=
  { queryRoot := some "Query"
    types :=
      [ .object { name := "Query" }
      , .object
          { name := "User"
            fields :=
              [ { name := "id", typeRef := .named "Missing" }
              , { name := "id", typeRef := .named "ID" } ] } ] }

private def duplicateObjectFieldsRejected : Except String Unit :=
  let schema := duplicateObjectFieldSchema
  if schema.errors == [.duplicateField "User" "id"] && !schema.duplicateFieldsWellFormed then
    .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors} and duplicate-field \
      well-formedness {repr schema.duplicateFieldsWellFormed}, expected only a duplicate \
      `User.id`"

private def duplicateInterfaceFieldsRejected : Except String Unit :=
  let schema := duplicateInterfaceFieldSchema
  if schema.errors == [.duplicateField "Node" "id"] && !schema.duplicateFieldsWellFormed then
    .ok ()
  else
    .error s!"the schema reports errors {repr schema.errors} and duplicate-field \
      well-formedness {repr schema.duplicateFieldsWellFormed}, expected only a duplicate \
      `Node.id`"

private def uniqueFieldNamesAccepted : Except String Unit :=
  if uniqueFieldNamesSchema.duplicateFieldErrors.isEmpty && uniqueFieldNamesSchema.wellFormed then
    .ok ()
  else
    .error s!"the schema reports duplicate-field errors \
      {repr uniqueFieldNamesSchema.duplicateFieldErrors} and errors \
      {repr uniqueFieldNamesSchema.errors}, expected none"

private def tripleDuplicateReportedOnce : Except String Unit :=
  expectErrors tripleDuplicateObjectFieldSchema [.duplicateField "User" "id"]

private def referencesBeforeDuplicateFields : Except String Unit :=
  expectErrors duplicateWithReferenceErrorSchema
    [.unknownType "Missing", .duplicateField "User" "id"]

private def checkDuplicateFields : List (String × Except String Unit) :=
  [ ("a duplicate field name in an object definition is refused", duplicateObjectFieldsRejected)
  , ("a duplicate field name in an interface definition is refused",
      duplicateInterfaceFieldsRejected)
  , ("unique field names are accepted, including the same name in different definitions",
      uniqueFieldNamesAccepted)
  , ("three occurrences of one field name are reported once", tripleDuplicateReportedOnce)
  , ("the combined errors report a reference error before a duplicate field",
      referencesBeforeDuplicateFields)
  ]

private def compatibilityDeprecated : Directive :=
  { name := "deprecated", arguments := [] }

private def compatibilitySchema (types : List TypeDefinition) : Schema :=
  { queryRoot := some "Query", types := types }

private def compatibilityEntity : InterfaceTypeDefinition :=
  { name := "Entity", fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }

private def expectInterfaceCompatibility
    (schema : Schema) (expected : List SchemaError) : Except String Unit :=
  if schema.interfaceCompatibilityErrors == expected && schema.errors == expected then
    .ok ()
  else
    .error s!"the interface-compatibility errors are \
      {repr schema.interfaceCompatibilityErrors} and the schema errors are \
      {repr schema.errors}, expected {repr expected}"

private def expectInterfacesCompatible (schema : Schema) : Except String Unit :=
  if schema.interfacesCompatible && schema.interfaceCompatibilityErrors.isEmpty &&
      schema.wellFormed then
    .ok ()
  else
    .error s!"the interface-compatibility errors are \
      {repr schema.interfaceCompatibilityErrors} and the schema errors are \
      {repr schema.errors}, expected none"

/-- An object implementation that strengthens nullability, preserves list shape and recurses
into items, uses every named subtype form, adds only optional arguments, and inherits interfaces
it also declares. -/
private def compatibleObjectImplementationSchema : Schema :=
  compatibilitySchema
    [ .object { name := "Query" }
    , .interface compatibilityEntity
    , .interface
        { name := "Node"
          interfaces := ["Entity"]
          fields :=
            [ { name := "id", typeRef := .nonNull (.named "ID") }
            , { name := "name", typeRef := .named "String" }
            , { name := "related", typeRef := .list (.named "Node") }
            , { name := "search", typeRef := .named "SearchResult" }
            , { name := "owner", typeRef := .named "Entity" }
            , { name := "peer", typeRef := .named "Entity" }
            , { name := "legacy"
                typeRef := .named "String"
                directives := [compatibilityDeprecated] }
            , { name := "pages"
                typeRef := .list (.nonNull (.named "String"))
                arguments := [{ name := "first", typeRef := .nonNull (.named "Int") }] } ] }
    , .union { name := "SearchResult", members := ["User"] }
    , .object
        { name := "User"
          interfaces := ["Node", "Entity"]
          fields :=
            [ { name := "id", typeRef := .nonNull (.named "ID") }
            , { name := "name", typeRef := .nonNull (.named "String") }
            , { name := "related"
                typeRef := .nonNull (.list (.nonNull (.named "User"))) }
            , { name := "search", typeRef := .named "User" }
            , { name := "owner", typeRef := .named "User" }
            , { name := "peer", typeRef := .named "Node" }
            , { name := "legacy", typeRef := .named "String" }
            , { name := "pages"
                typeRef := .nonNull (.list (.nonNull (.named "String")))
                arguments :=
                  [ { name := "first", typeRef := .nonNull (.named "Int") }
                  , { name := "after", typeRef := .named "String" }
                  , { name := "limit"
                      typeRef := .nonNull (.named "Int")
                      defaultValue := some (.int "10") } ] } ] } ]

private def compatibleObjectImplementation : Except String Unit :=
  expectInterfacesCompatible compatibleObjectImplementationSchema

/-- An interface implementing another interface, declaring the inherited interface and
satisfying its fields. -/
private def compatibleInterfaceImplementationSchema : Schema :=
  compatibilitySchema
    [ .object { name := "Query" }
    , .interface compatibilityEntity
    , .interface
        { name := "Node"
          interfaces := ["Entity"]
          fields :=
            [ { name := "id", typeRef := .nonNull (.named "ID") }
            , { name := "label", typeRef := .named "String" } ] } ]

private def compatibleInterfaceImplementation : Except String Unit :=
  expectInterfacesCompatible compatibleInterfaceImplementationSchema

private def declaredInheritedInterfaces : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface
          { name := "Node"
            interfaces := ["Entity"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object
          { name := "User"
            interfaces := ["Node", "Entity"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] } ]
  expectInterfacesCompatible schema

private def undeclaredInheritedInterfaceRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface
          { name := "Node"
            interfaces := ["Entity"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.missingInheritedInterface "Entity")]

private def interfaceUndeclaredInheritedInterfaceRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface
          { name := "Node"
            interfaces := ["Entity"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .interface
          { name := "Labeled"
            interfaces := ["Node"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "Labeled" "Node" (.missingInheritedInterface "Entity")]

private def interfaceMissingFieldRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface { name := "Node", interfaces := ["Entity"] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "Node" "Entity" (.missingField "id")]

private def objectMissingFieldRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object { name := "User", interfaces := ["Node"] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.missingField "id")]

/-- The counterexample the interface-compatibility check exists for: a query root implementing
`Node` while omitting `Node.id` must be refused. -/
private def queryRootMissingInterfaceFieldRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .interface
          { name := "Node"
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object { name := "Query", interfaces := ["Node"] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "Query" "Node" (.missingField "id")]

private def equalWrappedArgumentTypesAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [{ name := "ids", typeRef := .list (.nonNull (.named "ID")) }] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [{ name := "ids", typeRef := .list (.nonNull (.named "ID")) }] } ] } ]
  expectInterfacesCompatible schema

private def exactNamedReturnTypeAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] } ]
  expectInterfacesCompatible schema

private def missingInterfaceArgumentRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments := [{ name := "first", typeRef := .named "Int" }] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "search", typeRef := .named "String" }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.missingArgument "search" "first")]

private def strengthenedInterfaceArgumentRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments := [{ name := "first", typeRef := .named "Int" }] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [{ name := "first", typeRef := .nonNull (.named "Int") }] } ] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleArgumentType "search" "first")]

private def weakenedInterfaceArgumentRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [{ name := "first", typeRef := .nonNull (.named "Int") }] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments := [{ name := "first", typeRef := .named "Int" }] } ] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleArgumentType "search" "first")]

private def requiredExtraArgumentRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "search", typeRef := .named "String" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [{ name := "required", typeRef := .nonNull (.named "Int") }] } ] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.requiredExtraArgument "search" "required")]

private def nullableExtraArgumentAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "search", typeRef := .named "String" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments := [{ name := "optional", typeRef := .named "Int" }] } ] } ]
  expectInterfacesCompatible schema

private def defaultedNonNullExtraArgumentAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "search", typeRef := .named "String" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments :=
                    [ { name := "limit"
                        typeRef := .nonNull (.named "Int")
                        defaultValue := some (.int "10") } ] } ] } ]
  expectInterfacesCompatible schema

private def strengthenedReturnTypeAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "name", typeRef := .named "String" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "name", typeRef := .nonNull (.named "String") }] } ]
  expectInterfacesCompatible schema

private def weakenedReturnTypeRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "id", typeRef := .nonNull (.named "ID") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "id", typeRef := .named "ID" }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "id")]

private def listCovarianceAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "related", typeRef := .list (.named "Node") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "related"
                  typeRef := .nonNull (.list (.nonNull (.named "User"))) } ] } ]
  expectInterfacesCompatible schema

private def listShapeMismatchRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "tags", typeRef := .list (.named "String") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "tags", typeRef := .named "String" }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "tags")]

private def listItemMismatchRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "tags", typeRef := .list (.named "String") }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "tags", typeRef := .list (.named "ID") }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "tags")]

private def nestedListShapeMismatchRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [{ name := "tags", typeRef := .list (.list (.named "String")) }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "tags", typeRef := .list (.named "String") }] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "tags")]

private def unionMemberReturnTypeAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "result", typeRef := .named "SearchResult" }] }
      , .union { name := "SearchResult", members := ["User"] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "result", typeRef := .named "User" }] } ]
  expectInterfacesCompatible schema

private def nonMemberUnionReturnTypeRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "result", typeRef := .named "SearchResult" }] }
      , .union { name := "SearchResult", members := ["User"] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "result", typeRef := .named "Post" }] }
      , .object { name := "Post" } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "result")]

private def objectImplementingInterfaceReturnTypeAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface
          { name := "Node"
            interfaces := ["Entity"]
            fields :=
              [ { name := "id", typeRef := .nonNull (.named "ID") }
              , { name := "owner", typeRef := .named "Entity" } ] }
      , .object
          { name := "User"
            interfaces := ["Node", "Entity"]
            fields :=
              [ { name := "id", typeRef := .nonNull (.named "ID") }
              , { name := "owner", typeRef := .named "User" } ] } ]
  expectInterfacesCompatible schema

private def interfaceImplementingInterfaceReturnTypeAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface compatibilityEntity
      , .interface
          { name := "Node"
            interfaces := ["Entity"]
            fields :=
              [ { name := "id", typeRef := .nonNull (.named "ID") }
              , { name := "peer", typeRef := .named "Entity" } ] }
      , .object
          { name := "User"
            interfaces := ["Node", "Entity"]
            fields :=
              [ { name := "id", typeRef := .nonNull (.named "ID") }
              , { name := "peer", typeRef := .named "Node" } ] } ]
  expectInterfacesCompatible schema

private def invalidNamedReturnSubtypeRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "owner", typeRef := .named "Node" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "owner", typeRef := .named "Post" }] }
      , .object { name := "Post" } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.incompatibleReturnType "owner")]

private def interfaceOnlyDeprecationAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "legacy"
                  typeRef := .named "String"
                  directives := [compatibilityDeprecated] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields := [{ name := "legacy", typeRef := .named "String" }] } ]
  expectInterfacesCompatible schema

private def implementationOnlyDeprecationRefused : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields := [{ name := "current", typeRef := .named "String" }] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "current"
                  typeRef := .named "String"
                  directives := [compatibilityDeprecated] } ] } ]
  expectInterfaceCompatibility schema
    [.interfaceIncompatibility "User" "Node" (.missingDeprecation "current")]

private def bothFieldsDeprecatedAccepted : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "legacy"
                  typeRef := .named "String"
                  directives := [compatibilityDeprecated] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "legacy"
                  typeRef := .named "String"
                  directives := [compatibilityDeprecated] } ] } ]
  expectInterfacesCompatible schema

/-- A field with several incompatibilities reports them in specification order: missing
argument, required extra argument, return type, then deprecation. -/
private def compatibilityReasonOrder : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "search"
                  typeRef := .named "String"
                  arguments := [{ name := "first", typeRef := .named "Int" }] } ] }
      , .object
          { name := "User"
            interfaces := ["Node"]
            fields :=
              [ { name := "search"
                  typeRef := .named "Int"
                  arguments :=
                    [{ name := "required", typeRef := .nonNull (.named "Int") }]
                  directives := [compatibilityDeprecated] } ] } ]
  expectInterfaceCompatibility schema
    [ .interfaceIncompatibility "User" "Node" (.missingArgument "search" "first")
    , .interfaceIncompatibility "User" "Node" (.requiredExtraArgument "search" "required")
    , .interfaceIncompatibility "User" "Node" (.incompatibleReturnType "search")
    , .interfaceIncompatibility "User" "Node" (.missingDeprecation "search") ]

private def compatibilityInheritedInterfaceOrder : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface { name := "FirstBase" }
      , .interface { name := "SecondBase" }
      , .interface { name := "Node", interfaces := ["FirstBase", "SecondBase"] }
      , .object { name := "User", interfaces := ["Node"] } ]
  expectInterfaceCompatibility schema
    [ .interfaceIncompatibility "User" "Node" (.missingInheritedInterface "FirstBase")
    , .interfaceIncompatibility "User" "Node" (.missingInheritedInterface "SecondBase") ]

private def compatibilityFieldDeclarationOrder : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "Node"
            fields :=
              [ { name := "first", typeRef := .named "String" }
              , { name := "second", typeRef := .named "String" } ] }
      , .object { name := "User", interfaces := ["Node"] } ]
  expectInterfaceCompatibility schema
    [ .interfaceIncompatibility "User" "Node" (.missingField "first")
    , .interfaceIncompatibility "User" "Node" (.missingField "second") ]

private def compatibilityInterfaceDeclarationOrder : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .interface
          { name := "First"
            fields := [{ name := "a", typeRef := .named "String" }] }
      , .interface
          { name := "Second"
            fields := [{ name := "b", typeRef := .named "String" }] }
      , .object { name := "User", interfaces := ["Second", "First"] } ]
  expectInterfaceCompatibility schema
    [ .interfaceIncompatibility "User" "Second" (.missingField "b")
    , .interfaceIncompatibility "User" "First" (.missingField "a") ]

private def unknownInterfaceReferencesSkipped : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .object { name := "Obj" }
      , .object { name := "User", interfaces := ["Missing", "Obj"] } ]
  if schema.interfaceCompatibilityErrors.isEmpty &&
      schema.errors ==
        [ .unknownType "Missing"
        , .typeInWrongPosition .interfaceImplementation "Obj" ] then
    .ok ()
  else
    .error s!"the interface-compatibility errors are \
      {repr schema.interfaceCompatibilityErrors} and the schema errors are \
      {repr schema.errors}, expected the type-reference errors only"

private def unknownInheritedInterfaceReferencesSkipped : Except String Unit :=
  let schema :=
    compatibilitySchema
      [ .object { name := "Query" }
      , .object { name := "Obj" }
      , .interface
          { name := "Node", interfaces := ["Obj", "Missing"] }
      , .object { name := "User", interfaces := ["Node"] } ]
  if schema.interfaceCompatibilityErrors.isEmpty &&
      schema.errors ==
        [ .typeInWrongPosition .interfaceImplementation "Obj"
        , .unknownType "Missing" ] then
    .ok ()
  else
    .error s!"the interface-compatibility errors are \
      {repr schema.interfaceCompatibilityErrors} and the schema errors are \
      {repr schema.errors}, expected the type-reference errors only"

private def checkInterfaceCompatibility : List (String × Except String Unit) :=
  [ ("an object implementation with every covariant form and optional extras is accepted",
      compatibleObjectImplementation)
  , ("an interface implementation with inherited interfaces is accepted",
      compatibleInterfaceImplementation)
  , ("an object declares the interfaces its implemented interfaces inherit",
      declaredInheritedInterfaces)
  , ("an object that omits an inherited interface declaration is refused",
      undeclaredInheritedInterfaceRefused)
  , ("an interface that omits an inherited interface declaration is refused",
      interfaceUndeclaredInheritedInterfaceRefused)
  , ("an interface implementation missing an interface field is refused",
      interfaceMissingFieldRefused)
  , ("an object implementation missing an interface field is refused",
      objectMissingFieldRefused)
  , ("`Query` implementing `Node` while omitting `Node.id` is refused",
      queryRootMissingInterfaceFieldRefused)
  , ("a missing interface field argument is refused", missingInterfaceArgumentRefused)
  , ("an equal wrapped interface field argument type is accepted",
      equalWrappedArgumentTypesAccepted)
  , ("an exactly equal named return type is accepted", exactNamedReturnTypeAccepted)
  , ("a strengthened interface field argument type is refused",
      strengthenedInterfaceArgumentRefused)
  , ("a weakened interface field argument type is refused", weakenedInterfaceArgumentRefused)
  , ("a required extra argument is refused", requiredExtraArgumentRefused)
  , ("a nullable extra argument is accepted", nullableExtraArgumentAccepted)
  , ("a defaulted non-null extra argument is accepted",
      defaultedNonNullExtraArgumentAccepted)
  , ("a strengthened non-null return type is accepted", strengthenedReturnTypeAccepted)
  , ("a weakened non-null return type is refused", weakenedReturnTypeRefused)
  , ("a recursive list return type is covariant", listCovarianceAccepted)
  , ("a list return type cannot change shape", listShapeMismatchRefused)
  , ("a list return type compares its item types", listItemMismatchRefused)
  , ("a list return type cannot change depth", nestedListShapeMismatchRefused)
  , ("an object member of the expected union is a valid return type",
      unionMemberReturnTypeAccepted)
  , ("an object that is not a member of the expected union is refused",
      nonMemberUnionReturnTypeRefused)
  , ("an object implementing the expected interface is a valid return type",
      objectImplementingInterfaceReturnTypeAccepted)
  , ("an interface implementing the expected interface is a valid return type",
      interfaceImplementingInterfaceReturnTypeAccepted)
  , ("an unrelated named return type is refused", invalidNamedReturnSubtypeRefused)
  , ("an interface-only deprecation is accepted", interfaceOnlyDeprecationAccepted)
  , ("an implementation-only deprecation is refused", implementationOnlyDeprecationRefused)
  , ("both fields deprecated is accepted", bothFieldsDeprecatedAccepted)
  , ("compatibility reasons are reported in specification order", compatibilityReasonOrder)
  , ("inherited interfaces are reported in declaration order",
      compatibilityInheritedInterfaceOrder)
  , ("interface fields are checked in declaration order", compatibilityFieldDeclarationOrder)
  , ("interfaces are checked in declaration order", compatibilityInterfaceDeclarationOrder)
  , ("unknown and wrong-kind interface references are left to the type-reference check",
      unknownInterfaceReferencesSkipped)
  , ("unknown and wrong-kind inherited interface references are left to the type-reference check",
      unknownInheritedInterfaceReferencesSkipped)
  ]

/-! ## Type-system directive applications -/

private def argument (name : String) (value : Value) : Argument :=
  { name := name, value := value }

private def application (name : String) : Directive :=
  { name := name, arguments := [] }

private def applicationWith (name : String) (arguments : List Argument) : Directive :=
  { name := name, arguments := arguments }

private def specifiedByUrl (url : Value := .string "https://example.test") : Directive :=
  applicationWith "specifiedBy" [argument "url" url]

private def skipTrue : Directive :=
  applicationWith "skip" [argument "if" (.boolean true)]

private def directiveCheckSchema
    (extraTypes : List TypeDefinition := [])
    (directiveDefinitions : List DirectiveDefinition := [])
    (schemaDirectives : List Directive := []) : Schema :=
  { queryRoot := some "Query"
    directives := schemaDirectives
    types := [.object { name := "Query" }] ++ extraTypes
    directiveDefinitions := directiveDefinitions }

private def expectDirectiveErrors
    (schema : Schema) (expected : List SchemaError) : Except String Unit :=
  if schema.directiveApplicationErrors == expected && schema.errors == expected then
    .ok ()
  else
    .error s!"the directive-application errors are {repr schema.directiveApplicationErrors} \
      and the schema errors are {repr schema.errors}, expected {repr expected}"

private def expectDirectiveArgumentErrors
    (schema : Schema) (expected : List SchemaError) : Except String Unit :=
  if schema.directiveApplicationErrors.isEmpty &&
      schema.directiveArgumentErrors == expected && schema.errors == expected then
    .ok ()
  else
    .error s!"the directive-application errors are {repr schema.directiveApplicationErrors}, \
      the directive-argument errors are {repr schema.directiveArgumentErrors}, and the schema \
      errors are {repr schema.errors}, expected {repr expected}"

private def specLocationApplicationsAccepted : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .scalar
            { name := "DateTime", directives := [specifiedByUrl] }
        , .interface
            { name := "Node"
              fields :=
                [ { name := "legacy"
                    typeRef := .named "String"
                    arguments :=
                      [ { name := "old"
                          typeRef := .named "String"
                          directives := [application "deprecated"] } ]
                    directives := [application "deprecated"] } ] }
        , .enum
            { name := "Role"
              values :=
                [{ name := "MEMBER", directives := [application "deprecated"] }] }
        , .inputObject
            { name := "Filter"
              directives := [application "oneOf"]
              inputFields :=
                [ { name := "legacy"
                    typeRef := .named "String"
                    directives := [application "deprecated"] } ] }
        , .object
            { name := "Query"
              fields :=
                [ { name := "legacy"
                    typeRef := .named "String"
                    arguments :=
                      [ { name := "old"
                          typeRef := .named "String"
                          directives := [application "deprecated"] } ]
                    directives := [application "deprecated"] } ] } ]
      directiveDefinitions :=
        [ { name := "auth"
            arguments :=
              [{ name := "old"
                 typeRef := .named "String"
                 directives := [application "deprecated"] }]
            locations := [.fieldDefinition]
            directives := [application "deprecated"] } ] }
  expectErrors schema []

private def specifiedByOnFieldRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [specifiedByUrl] }] } ]
  expectDirectiveErrors schema
    [.directiveApplication "specifiedBy" .fieldDefinition .misplaced]

private def oneOfOnScalarRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [.scalar { name := "DateTime", directives := [application "oneOf"] }]
  expectDirectiveErrors schema [.directiveApplication "oneOf" .scalar .misplaced]

private def skipOnFieldRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [skipTrue] }] } ]
  expectDirectiveErrors schema
    [.directiveApplication "skip" .fieldDefinition .misplaced]

private def deprecatedOnInputObjectRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [.inputObject { name := "Filter", directives := [application "deprecated"] }]
  expectDirectiveErrors schema
    [.directiveApplication "deprecated" .inputObject .misplaced]

private def specifiedByOnSchemaRefused : Except String Unit :=
  let schema := directiveCheckSchema (schemaDirectives := [specifiedByUrl])
  expectDirectiveErrors schema [.directiveApplication "specifiedBy" .schema .misplaced]

private def declaredNarrowerLocationsGovern : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object
            { name := "Query"
              fields :=
                [ { name := "current"
                    typeRef := .named "String"
                    directives := [application "deprecated"] }
                , { name := "legacy"
                    typeRef := .named "String"
                    arguments :=
                      [ { name := "old"
                          typeRef := .named "String"
                          directives := [application "deprecated"] } ] } ] } ]
      directiveDefinitions :=
        [{ name := "deprecated", locations := [.fieldDefinition] }] }
  expectDirectiveErrors schema
    [.directiveApplication "deprecated" .argumentDefinition .misplaced]

private def declaredDirectiveWinsOverBuiltinTable : Except String Unit :=
  let schema := directiveCheckSchema
    [ .scalar { name := "DateTime", directives := [application "oneOf"] } ]
    (directiveDefinitions :=
      [{ name := "oneOf", locations := [.scalar] }])
  expectDirectiveErrors schema []

private def duplicateDeprecatedRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [application "deprecated", application "deprecated"] }] } ]
  expectDirectiveErrors schema
    [.directiveApplication "deprecated" .fieldDefinition .repeated]

private def duplicateSpecifiedByOnScalarRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .scalar
        { name := "DateTime"
          directives := [specifiedByUrl, specifiedByUrl] } ]
  expectDirectiveErrors schema
    [.directiveApplication "specifiedBy" .scalar .repeated]

private def duplicateNonRepeatableDeclaredRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          directives := [application "mark", application "mark"] } ]
    (directiveDefinitions :=
      [{ name := "mark", locations := [.object] }])
  expectDirectiveErrors schema
    [.directiveApplication "mark" .object .repeated]

private def repeatableDeclaredAccepted : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [application "tag", application "tag"] }] } ]
    (directiveDefinitions :=
      [{ name := "tag", repeatable := true, locations := [.fieldDefinition] }])
  expectErrors schema []

private def misplacedAndRepeatedOrder : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [skipTrue, skipTrue] }] } ]
  expectDirectiveErrors schema
    [ .directiveApplication "skip" .fieldDefinition .misplaced
    , .directiveApplication "skip" .fieldDefinition .misplaced
    , .directiveApplication "skip" .fieldDefinition .repeated ]

private def undeclaredDirectiveApplicationsAccepted : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          directives := [application "cost"]
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives := [application "cost", application "cost"] }] } ]
  expectErrors schema []

private def everyDirectiveSiteVisited : Except String Unit :=
  let app := specifiedByUrl
  let schema : Schema :=
    { queryRoot := some "Query"
      directives := [app]
      types :=
        [ .scalar { name := "DateTime" }
        , .object
            { name := "Query"
              directives := [app]
              fields :=
                [ { name := "f"
                    typeRef := .named "String"
                    directives := [app]
                    arguments :=
                      [{ name := "a", typeRef := .named "String", directives := [app] }] } ] }
        , .interface
            { name := "Node"
              directives := [app]
              fields :=
                [ { name := "g"
                    typeRef := .named "String"
                    directives := [app]
                    arguments :=
                      [{ name := "b", typeRef := .named "String", directives := [app] }] } ] }
        , .union { name := "Result", members := ["Query"], directives := [app] }
        , .enum
            { name := "Role"
              directives := [app]
              values := [{ name := "ADMIN", directives := [app] }] }
        , .inputObject
            { name := "Filter"
              directives := [app]
              inputFields :=
                [{ name := "x", typeRef := .named "String", directives := [app] }] } ]
      directiveDefinitions :=
        [ { name := "mark"
            arguments := [{ name := "y", typeRef := .named "String", directives := [app] }]
            locations := [.fieldDefinition]
            directives := [app] } ] }
  expectDirectiveErrors schema
    [ .directiveApplication "specifiedBy" .schema .misplaced
    , .directiveApplication "specifiedBy" .object .misplaced
    , .directiveApplication "specifiedBy" .fieldDefinition .misplaced
    , .directiveApplication "specifiedBy" .argumentDefinition .misplaced
    , .directiveApplication "specifiedBy" .interface .misplaced
    , .directiveApplication "specifiedBy" .fieldDefinition .misplaced
    , .directiveApplication "specifiedBy" .argumentDefinition .misplaced
    , .directiveApplication "specifiedBy" .union .misplaced
    , .directiveApplication "specifiedBy" .enum .misplaced
    , .directiveApplication "specifiedBy" .enumValue .misplaced
    , .directiveApplication "specifiedBy" .inputObject .misplaced
    , .directiveApplication "specifiedBy" .inputFieldDefinition .misplaced
    , .directiveApplication "specifiedBy" .directiveDefinition .misplaced
    , .directiveApplication "specifiedBy" .argumentDefinition .misplaced ]

private def directiveErrorsFollowDefaultsAndPrecedeCycles : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object
            { name := "Query"
              fields :=
                [ { name := "lookup"
                    typeRef := .named "String"
                    arguments :=
                      [{ name := "token"
                         typeRef := .named "String"
                         defaultValue := some (.variable "token") }]
                    directives := [skipTrue] } ] }
        , .inputObject
            { name := "First"
              inputFields := [{ name := "second", typeRef := .nonNull (.named "Second") }] }
        , .inputObject
            { name := "Second"
              inputFields := [{ name := "first", typeRef := .nonNull (.named "First") }] } ] }
  expectErrors schema
    [ .nonConstantDefault "token"
    , .directiveApplication "skip" .fieldDefinition .misplaced
    , .requiredInputCycle ["First", "Second", "First"] ]

private def specifiedByMissingUrlRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [.scalar { name := "DateTime", directives := [application "specifiedBy"] }]
  expectDirectiveArgumentErrors schema
    [.directiveArgument "specifiedBy" "url" .missingRequired]

private def duplicateDeprecatedReasonRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives :=
                 [applicationWith "deprecated"
                    [ argument "reason" (.string "a")
                    , argument "reason" (.string "b") ]] }] } ]
  expectDirectiveArgumentErrors schema
    [.directiveArgument "deprecated" "reason" .duplicate]

private def unknownArgumentOneOfRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .inputObject
        { name := "Filter"
          directives :=
            [applicationWith "oneOf" [argument "extra" (.boolean true)]] } ]
  expectDirectiveArgumentErrors schema
    [.directiveArgument "oneOf" "extra" .unknown]

private def unknownArgumentDeprecatedRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives :=
                 [applicationWith "deprecated"
                    [ argument "reason" (.string "use current")
                    , argument "since" (.string "1.0") ]] }] } ]
  expectDirectiveArgumentErrors schema
    [.directiveArgument "deprecated" "since" .unknown]

private def incompatibleLiteralSpecifiedByRefused : Except String Unit :=
  let schema := directiveCheckSchema
    [.scalar { name := "DateTime", directives := [specifiedByUrl (.int "3")] }]
  expectDirectiveArgumentErrors schema
    [.directiveArgument "specifiedBy" "url" .incompatibleType]

private def declaredDirectiveArgumentRules : Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object
            { name := "Query"
              fields :=
                [ { name := "items"
                    typeRef := .named "String"
                    directives :=
                      [applicationWith "limit"
                         [ argument "label" (.int "3")
                         , argument "extra" (.boolean true) ]] } ] } ]
      directiveDefinitions :=
        [ { name := "limit"
            arguments :=
              [ { name := "count", typeRef := .nonNull (.named "Int") }
              , { name := "label", typeRef := .named "String" }
              , { name := "unit"
                  typeRef := .nonNull (.named "String")
                  defaultValue := some (.string "items") } ]
            locations := [.fieldDefinition] } ] }
  expectDirectiveArgumentErrors schema
    [ .directiveArgument "limit" "count" .missingRequired
    , .directiveArgument "limit" "label" .incompatibleType
    , .directiveArgument "limit" "extra" .unknown ]

private def declaredDirectiveArgumentsAccepted : Except String Unit :=
  let schema := directiveCheckSchema
    [ .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives :=
                 [applicationWith "tag"
                    [ argument "label" (.string "x")
                    , argument "count" (.int "2") ]] }] } ]
    (directiveDefinitions :=
      [ { name := "tag"
          arguments :=
            [ { name := "label", typeRef := .named "String" }
            , { name := "count"
                typeRef := .nonNull (.named "Int")
                defaultValue := some (.int "1") } ]
          locations := [.fieldDefinition] } ])
  expectErrors schema []

private def nestedListInputLiteralSchema (opts : Value) : Schema :=
  directiveCheckSchema
    [ .inputObject
        { name := "Cfg"
          inputFields :=
            [{ name := "opts"
               typeRef := .nonNull (.list (.nonNull (.named "String"))) }] }
    , .object
        { name := "Holder"
          fields :=
            [{ name := "id"
               typeRef := .named "String"
               directives :=
                 [applicationWith "inject"
                    [argument "cfg" (.object [("opts", opts)])]] }] } ]
    (directiveDefinitions :=
      [ { name := "inject"
          arguments := [{ name := "cfg", typeRef := .named "Cfg" }]
          locations := [.fieldDefinition] } ])

private def nestedListInputLiteralAccepted : Except String Unit :=
  expectErrors (nestedListInputLiteralSchema (.string "x")) []

private def nestedListInputLiteralRefused : Except String Unit :=
  expectDirectiveArgumentErrors (nestedListInputLiteralSchema (.int "3"))
    [.directiveArgument "inject" "cfg" .incompatibleType]

private def declaredDirectiveArgumentsWinOverBuiltinTable : Except String Unit :=
  let schema := directiveCheckSchema
    [ .scalar
        { name := "DateTime"
          directives :=
            [applicationWith "specifiedBy" [argument "url" (.int "3")]] } ]
    (directiveDefinitions :=
      [ { name := "specifiedBy"
          arguments := [{ name := "url", typeRef := .named "Int" }]
          locations := [.scalar] } ])
  expectErrors schema []

private def directiveArgumentErrorsFollowApplicationsAndPrecedeCycles :
    Except String Unit :=
  let schema : Schema :=
    { queryRoot := some "Query"
      types :=
        [ .object
            { name := "Query"
              fields :=
                [ { name := "lookup"
                    typeRef := .named "String"
                    arguments :=
                      [{ name := "token"
                         typeRef := .named "String"
                         defaultValue := some (.variable "token") }]
                    directives := [application "skip"] } ] }
        , .inputObject
            { name := "First"
              inputFields := [{ name := "second", typeRef := .nonNull (.named "Second") }] }
        , .inputObject
            { name := "Second"
              inputFields := [{ name := "first", typeRef := .nonNull (.named "First") }] } ] }
  expectErrors schema
    [ .nonConstantDefault "token"
    , .directiveApplication "skip" .fieldDefinition .misplaced
    , .directiveArgument "skip" "if" .missingRequired
    , .requiredInputCycle ["First", "Second", "First"] ]

private def checkDirectiveApplications : List (String × Except String Unit) :=
  [ ("built-in applications are accepted at their specification locations",
      specLocationApplicationsAccepted)
  , ("a built-in application at a misplaced location is refused", specifiedByOnFieldRefused)
  , ("`@oneOf` on a scalar is refused", oneOfOnScalarRefused)
  , ("an executable directive on a field definition is refused", skipOnFieldRefused)
  , ("`@deprecated` on an input object is refused", deprecatedOnInputObjectRefused)
  , ("`@specifiedBy` on a schema definition is refused", specifiedByOnSchemaRefused)
  , ("a declared directive's narrower locations govern", declaredNarrowerLocationsGovern)
  , ("a declared directive's locations win over the built-in table entirely",
      declaredDirectiveWinsOverBuiltinTable)
  , ("a repeated non-repeatable built-in application is refused", duplicateDeprecatedRefused)
  , ("a repeated built-in application on a scalar is refused",
      duplicateSpecifiedByOnScalarRefused)
  , ("a repeated non-repeatable declared application is refused",
      duplicateNonRepeatableDeclaredRefused)
  , ("a repeatable declared directive applied twice is accepted", repeatableDeclaredAccepted)
  , ("the second of two misplaced applications is also reported as repeated",
      misplacedAndRepeatedOrder)
  , ("applications with no effective definition are not refused here",
      undeclaredDirectiveApplicationsAccepted)
  , ("every type-system site carrying directives is visited in declaration order",
      everyDirectiveSiteVisited)
  , ("directive errors follow default errors and precede the input cycle",
      directiveErrorsFollowDefaultsAndPrecedeCycles)
  , ("omitting a required built-in directive argument is refused",
      specifiedByMissingUrlRefused)
  , ("a repeated argument of a built-in directive is refused",
      duplicateDeprecatedReasonRefused)
  , ("an unknown argument of `@oneOf` is refused", unknownArgumentOneOfRefused)
  , ("an unknown argument of `@deprecated` is refused", unknownArgumentDeprecatedRefused)
  , ("an incompatible literal argument of `@specifiedBy` is refused",
      incompatibleLiteralSpecifiedByRefused)
  , ("a declared directive's argument rules are enforced and ordered",
      declaredDirectiveArgumentRules)
  , ("a declared directive with compatible constant arguments is accepted",
      declaredDirectiveArgumentsAccepted)
  , ("a nested input-object field with a non-null list type accepts a coerced literal",
      nestedListInputLiteralAccepted)
  , ("a nested input-object field with a non-null list type still refuses a wrong literal",
      nestedListInputLiteralRefused)
  , ("a declared directive's arguments win over the built-in table",
      declaredDirectiveArgumentsWinOverBuiltinTable)
  , ("directive argument errors follow directive-application errors and precede the input cycle",
      directiveArgumentErrorsFollowApplicationsAndPrecedeCycles)
  ]

def main : IO Unit := do
  let checks : List (String × List (String × Except String Unit)) :=
    [ ("A schema retrieves each declared type definition intact", checkLookup)
    , ("Retrieved definitions retain their declared data", checkRetainedData)
    , ("A schema preserves its attached directive applications", checkSchemaDirectives)
    , ("An undeclared name retrieves nothing", checkAbsent)
    , ("A schema's description, roots, and root validation follow the specification", checkRoots)
    , ("Well-formedness resolves every type reference and enforces its position",
        checkTypeReferences)
    , ("Well-formedness refuses a variable anywhere in a schema default", checkConstantDefaults)
    , ("Well-formedness refuses a repeated final object or interface field name",
        checkDuplicateFields)
    , ("Well-formedness refuses incompatible interface implementations",
        checkInterfaceCompatibility)
    , ("Well-formedness refuses only a required singular input-object cycle", checkInputCycles)
    , ("Well-formedness checks type-system directive applications", checkDirectiveApplications)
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
