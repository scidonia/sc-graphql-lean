import Lean.Data.Json
import GraphQL.Schema.Type
import GraphQL.Language.Lexer
import GraphQL.Language.Parser

/-!
# `GraphQL.Schema.Introspection`

The introspection-JSON conversion: decode a GraphQL introspection result into the schema model.

Actor: a Lean package consumer holding an introspection result as `Lean.Data.Json` and asking
what schema it describes. Boundary: `fromIntrospection`, which takes a parsed JSON value and
returns the `Schema` model or an `IntrospectionError`. The module performs no IO and recognizes
no transport envelope: the caller parses the response text with `Json.parse` and passes the
resulting value.

The entry accepts two document shapes: the response envelope `{ "data": { "__schema": … } }`
and a wrapper `{ "__schema": … }`. Any other object — including a bare `__schema` object with a
top-level `types` member but no `__schema` wrapper — is reported as missing `__schema`, and a
value that is not an object is reported as not an object.

Conversion reads every surface an introspection result carries: the schema description, the
query, mutation, and subscription root type names, and the declared types of all six kinds —
scalars, objects, interfaces, unions, enums, and input objects. A type contributes its name,
description, implemented interface names, fields and their arguments, union member names, enum
values, and input fields. A field, argument, input field, or enum value that reports
`isDeprecated` attaches a `@deprecated(reason: …)` directive application, using
`deprecationReason` when it is present and `"No longer supported"` otherwise; a false or absent
flag attaches nothing. A scalar's `specifiedByURL` attaches `@specifiedBy(url: …)`, and an input
object's `isOneOf` attaches `@oneOf`. Directive definitions carry their name, description,
arguments, repeatability flag, and locations, each location name mapped to its
`GraphQL.Schema.DirectiveLocation`. A default value arrives as a GraphQL value-literal string
and is lexed and parsed in constant context with `GraphQL.Language.Parser.parseValue`, requiring
the literal to consume its whole input; an absent or null default value stays `none`.

The conversion materializes exactly the directive definitions the document writes and
synthesizes none; the specification's built-in directive definitions are not added. Every named
type reference — field, argument, input-field, and directive-argument type references after
unwrapping list and non-null wrappers, implemented interfaces, union members, and root type
names — must resolve to a type declared in the document's `types` list, or the conversion fails
with `unresolvedReference`. Built-in scalar names are ordinary declared types for this check: a
real introspection result lists them, so no special case is needed. Introspection results do not
carry arbitrary applied directive applications, so definitions and members carry no directives
other than the synthesized `@deprecated`, `@specifiedBy`, and `@oneOf` attachments; an
application written in source SDL does not survive conversion.

Refusals are typed by `IntrospectionError`: a missing `__schema` member, a non-object where an
object is required, a missing or non-string `name`, a missing required member, a wrong shape for
a member, an unsupported type definition kind, a malformed type-reference wrapper, an unknown
directive location name, an unparseable default-value literal, and an unresolved named type
reference each have their own constructor. Every case renders a message naming the JSON location
at which decoding failed, such as `__schema.types[2].fields[0].defaultValue`.

The conversion is pure and total. Decoding walks the finite JSON value, type-reference wrapper
recursion is bounded by the reference's JSON size, and default-value parsing carries an explicit
step budget derived from the token count.
-/
namespace GraphQL.Schema.Introspection

open Lean (Json)
open GraphQL.Language (Directive TypeRef Value)

/-! ## Diagnostic type -/

/-- Why an introspection result document could not be converted. -/
inductive IntrospectionError where
  /-- A JSON value where an object was required is not an object. -/
  | notObject (location : String)
  /-- The document carries no `__schema` member. -/
  | missingSchema (location : String)
  /-- A required object member is absent. -/
  | missingMember (location : String) (member : String)
  /-- A member has the wrong JSON type for its position. -/
  | wrongShape (location : String) (detail : String)
  /-- A required `name` member is absent or is not a string. -/
  | badName (location : String)
  /-- A type definition's `kind` is not one of the six type kinds. -/
  | badTypeKind (location : String) (kind : String)
  /-- A type reference carries an unsupported wrapper kind or a missing `ofType`. -/
  | badTypeRef (location : String) (detail : String)
  /-- A directive location name is not one of the specification's location names. -/
  | badLocationName (location : String) (name : String)
  /-- A `defaultValue` string is not one complete constant GraphQL value. -/
  | malformedValue (location : String) (text : String)
  /-- A named type reference names no type the document declares. -/
  | unresolvedReference (location : String) (name : String)
deriving Repr, BEq, DecidableEq, Inhabited

/-- A rendered diagnostic naming the JSON location at which decoding failed. -/
def IntrospectionError.message : IntrospectionError → String
  | .notObject location => s!"{location}: expected a JSON object"
  | .missingSchema location => s!"{location}: __schema is missing"
  | .missingMember location member => s!"{location}.{member} is missing"
  | .wrongShape location detail => s!"{location}: {detail}"
  | .badName location => s!"{location}.name is missing or not a string"
  | .badTypeKind location kind => s!"{location}: unsupported type kind {kind}"
  | .badTypeRef location detail => s!"{location}: {detail}"
  | .badLocationName location name => s!"{location}: unknown directive location {name}"
  | .malformedValue location text => s!"{location}: not a parseable constant value: {text}"
  | .unresolvedReference location name =>
      s!"{location}: type reference {name} names no declared type"

/-! ## JSON helpers -/

/-- The value of an object member, or `none` when the member is absent or the value is not an
object. -/
private def optionalMember (json : Json) (name : String) : Option Json :=
  match json.getObjVal? name with
  | .ok value => some value
  | .error _ => none

/-- A fuel bound for type-reference wrapper recursion: the compact rendering length of the
reference JSON exceeds its wrapper nesting depth. -/
private def typeRefFuel (json : Json) : Nat := json.compress.length + 1

/-- A required object member, or `missingMember` naming the location when absent. -/
private def requireMember (json : Json) (member : String) (loc : String) :
    Except IntrospectionError Json :=
  match optionalMember json member with
  | some value => .ok value
  | none => .error (.missingMember loc member)

/-- Require `json` to be a JSON object. -/
private def expectObject (json : Json) (loc : String) : Except IntrospectionError Unit :=
  match json with
  | .obj _ => .ok ()
  | _ => .error (.notObject loc)

/-- Decode a required string `name` member. -/
private def decodeName (json : Json) (loc : String) : Except IntrospectionError String :=
  match optionalMember json "name" with
  | some value =>
      match value.getStr? with
      | .ok name => .ok name
      | .error _ => .error (.badName loc)
  | none => .error (.badName loc)

/-- Decode an optional string member: absent and null both decode as `none`. -/
private def decodeOptionalString (json : Json) (member : String) (loc : String) :
    Except IntrospectionError (Option String) :=
  match optionalMember json member with
  | none => .ok none
  | some value =>
      match value with
      | .null => .ok none
      | _ =>
          match value.getStr? with
          | .ok text => .ok (some text)
          | .error _ => .error (.wrongShape loc s!"{member} is not a string")

/-- Decode an optional boolean member: absent and null both decode as `fallback`. -/
private def decodeOptionalBool (json : Json) (member : String) (loc : String)
    (fallback : Bool) : Except IntrospectionError Bool :=
  match optionalMember json member with
  | none => .ok fallback
  | some value =>
      match value with
      | .null => .ok fallback
      | _ =>
          match value.getBool? with
          | .ok flag => .ok flag
          | .error _ => .error (.wrongShape loc s!"{member} is not a boolean")

/-! ## Element decoding -/

/-- A named type reference paired with the JSON location it was written at, for resolution once
the document's declared type names are known. -/
private structure NamedReference where
  /-- The referenced type's name. -/
  name : String
  /-- The JSON location at which the reference was found. -/
  location : String

/-- Decode an array's entries in order, naming each entry by its zero-based index. -/
private def decodeEntries {β : Type} (entries : List Json) (member : String) (loc : String)
    (decode : Json → String → Except IntrospectionError β) :
    Except IntrospectionError (List β) :=
  go entries 0
where
  /-- Decode the remaining entries from `index` on. -/
  go : List Json → Nat → Except IntrospectionError (List β)
    | [], _ => .ok []
    | entry :: rest, index => do
        let decoded ← decode entry s!"{loc}.{member}[{index}]"
        let tail ← go rest (index + 1)
        .ok (decoded :: tail)

/-- Decode an optional array member: absent and null both decode as an empty list. -/
private def decodeOptionalArray {α : Type} (json : Json) (member : String) (loc : String)
    (decode : Json → String → Except IntrospectionError α) :
    Except IntrospectionError (List α) :=
  match optionalMember json member with
  | none => .ok []
  | some value =>
      match value with
      | .null => .ok []
      | _ =>
          match value.getArr? with
          | .error _ => .error (.wrongShape loc s!"{member} is not an array")
          | .ok entries => decodeEntries entries.toList member loc decode

/-- Decode an optional array member whose entries each yield a value and named references,
collecting the values and the references in document order. -/
private def decodeOptionalArrayWithRefs {α : Type} (json : Json) (member : String)
    (loc : String)
    (decode : Json → String → Except IntrospectionError (α × List NamedReference)) :
    Except IntrospectionError (List α × List NamedReference) :=
  match optionalMember json member with
  | none => .ok ([], [])
  | some value =>
      match value with
      | .null => .ok ([], [])
      | _ =>
          match value.getArr? with
          | .error _ => .error (.wrongShape loc s!"{member} is not an array")
          | .ok entries => do
              let pairs ← decodeEntries entries.toList member loc decode
              .ok (pairs.map (fun pair => pair.1),
                   (pairs.map (fun pair => pair.2)).flatten)

/-- Decode one interface or union-member reference object, requiring its string `name`. -/
private def decodeNamedReference (json : Json) (loc : String) :
    Except IntrospectionError (String × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  .ok (name, [{ name := name, location := loc }])

/-! ## Default values -/

/-- Parse an introspection `defaultValue` string as one complete constant GraphQL value. -/
private def parseValueLiteral (loc text : String) : Except IntrospectionError Value :=
  match GraphQL.Language.lex text with
  | .error _ => .error (.malformedValue loc text)
  | .ok tokens =>
      let budget := tokens.length * 16 + 1024
      match GraphQL.Language.parseValue budget true tokens with
      | .error _ => .error (.malformedValue loc text)
      | .ok (value, rest) =>
          match rest with
          | [token] =>
              if token.kind = .eof then .ok value
              else .error (.malformedValue loc text)
          | _ => .error (.malformedValue loc text)

/-! ## Deprecation -/

/-- Decode the deprecation members of a field, argument, input field, or enum value into the
attached `@deprecated(reason: …)` application. A false or absent `isDeprecated` attaches
nothing; a deprecated member without a reason uses `"No longer supported"`. -/
private def decodeDeprecated (json : Json) (loc : String) :
    Except IntrospectionError (List Directive) := do
  let deprecated ← decodeOptionalBool json "isDeprecated" loc false
  if !deprecated then
    .ok []
  else do
    let reason ←
      match optionalMember json "deprecationReason" with
      | none => .ok "No longer supported"
      | some value =>
          match value with
          | .null => .ok "No longer supported"
          | _ =>
              match value.getStr? with
              | .ok text => .ok text
              | .error _ =>
                  .error (.wrongShape loc "deprecationReason is not a string")
    .ok [{ name := "deprecated",
           arguments := [{ name := "reason", value := .string reason }] }]

/-! ## Type references -/

/-- Decode an introspection type reference, bounded by `fuel` wrapper steps. `LIST` and
`NON_NULL` recurse through `ofType`; a named reference (kind `NAMED` or one of the six type
kinds) requires a string `name` and records itself for resolution. -/
private def decodeTypeRef (fuel : Nat) (json : Json) (loc : String) :
    Except IntrospectionError (TypeRef × List NamedReference) :=
  match fuel with
  | 0 => .error (.badTypeRef loc "type reference nesting exceeds its JSON size")
  | fuel + 1 => do
      expectObject json loc
      let kind ←
        match optionalMember json "kind" with
        | some value =>
            match value.getStr? with
            | .ok kind => pure kind
            | .error _ => .error (.badTypeRef loc "type reference kind is not a string")
        | none => .error (.badTypeRef loc "type reference carries no kind")
      match kind with
      | "NON_NULL" =>
          match optionalMember json "ofType" with
          | some inner =>
              match inner with
              | .null =>
                  .error (.badTypeRef loc "NON_NULL type reference carries no ofType")
              | _ => do
                  let (innerRef, refs) ← decodeTypeRef fuel inner s!"{loc}.ofType"
                  .ok (.nonNull innerRef, refs)
          | none => .error (.badTypeRef loc "NON_NULL type reference carries no ofType")
      | "LIST" =>
          match optionalMember json "ofType" with
          | some inner =>
              match inner with
              | .null => .error (.badTypeRef loc "LIST type reference carries no ofType")
              | _ => do
                  let (innerRef, refs) ← decodeTypeRef fuel inner s!"{loc}.ofType"
                  .ok (.list innerRef, refs)
          | none => .error (.badTypeRef loc "LIST type reference carries no ofType")
      | "NAMED" | "SCALAR" | "OBJECT" | "INTERFACE" | "UNION" | "ENUM" | "INPUT_OBJECT" =>
          match optionalMember json "name" with
          | some value =>
              match value.getStr? with
              | .ok name => .ok (.named name, [{ name := name, location := loc }])
              | .error _ => .error (.badName loc)
          | none => .error (.badName loc)
      | other => .error (.badTypeRef loc s!"unsupported type-reference kind {other}")

/-- Decode a type reference with fuel derived from its JSON rendering length. -/
private def decodeTypeRefAt (json : Json) (loc : String) :
    Except IntrospectionError (TypeRef × List NamedReference) :=
  decodeTypeRef (typeRefFuel json) json loc

/-! ## Input values and fields -/

/-- Decode one input value definition: an argument or an input-object field. -/
private def decodeInputValue (json : Json) (loc : String) :
    Except IntrospectionError (InputValueDefinition × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  let description ← decodeOptionalString json "description" loc
  let typeJson ← requireMember json "type" loc
  let (typeRef, refs) ← decodeTypeRefAt typeJson s!"{loc}.type"
  let defaultValue ←
    match optionalMember json "defaultValue" with
    | none => .ok none
    | some value =>
        match value with
        | .null => .ok none
        | _ =>
            match value.getStr? with
            | .ok text => do
                let parsed ← parseValueLiteral s!"{loc}.defaultValue" text
                .ok (some parsed)
            | .error _ => .error (.wrongShape loc "defaultValue is not a string")
  let directives ← decodeDeprecated json loc
  .ok ({ name := name, typeRef := typeRef, description := description,
         defaultValue := defaultValue, directives := directives }, refs)

/-- Decode one field definition of an object or interface type. -/
private def decodeField (json : Json) (loc : String) :
    Except IntrospectionError (FieldDefinition × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  let description ← decodeOptionalString json "description" loc
  let (arguments, argumentRefs) ←
    decodeOptionalArrayWithRefs json "args" loc decodeInputValue
  let typeJson ← requireMember json "type" loc
  let (typeRef, refs) ← decodeTypeRefAt typeJson s!"{loc}.type"
  let directives ← decodeDeprecated json loc
  .ok ({ name := name, typeRef := typeRef, description := description,
         arguments := arguments, directives := directives }, argumentRefs ++ refs)

/-- Decode one enum value definition. -/
private def decodeEnumValue (json : Json) (loc : String) :
    Except IntrospectionError (EnumValueDefinition × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  let description ← decodeOptionalString json "description" loc
  let directives ← decodeDeprecated json loc
  .ok ({ name := name, description := description, directives := directives }, [])

/-! ## Directive definitions -/

/-- Map one introspection directive location name string to its model location. -/
private def decodeDirectiveLocation (json : Json) (loc : String) :
    Except IntrospectionError DirectiveLocation :=
  match json.getStr? with
  | .error _ => .error (.wrongShape loc "a directive location entry is not a string")
  | .ok name =>
      match name with
      | "QUERY" => .ok .query
      | "MUTATION" => .ok .mutation
      | "SUBSCRIPTION" => .ok .subscription
      | "FIELD" => .ok .field
      | "FRAGMENT_DEFINITION" => .ok .fragmentDefinition
      | "FRAGMENT_SPREAD" => .ok .fragmentSpread
      | "INLINE_FRAGMENT" => .ok .inlineFragment
      | "VARIABLE_DEFINITION" => .ok .variableDefinition
      | "SCHEMA" => .ok .schema
      | "SCALAR" => .ok .scalar
      | "OBJECT" => .ok .object
      | "FIELD_DEFINITION" => .ok .fieldDefinition
      | "ARGUMENT_DEFINITION" => .ok .argumentDefinition
      | "INTERFACE" => .ok .interface
      | "UNION" => .ok .union
      | "ENUM" => .ok .enum
      | "ENUM_VALUE" => .ok .enumValue
      | "INPUT_OBJECT" => .ok .inputObject
      | "INPUT_FIELD_DEFINITION" => .ok .inputFieldDefinition
      | "DIRECTIVE_DEFINITION" => .ok .directiveDefinition
      | other => .error (.badLocationName loc other)

/-- Decode one directive definition. -/
private def decodeDirectiveDefinition (json : Json) (loc : String) :
    Except IntrospectionError (DirectiveDefinition × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  let description ← decodeOptionalString json "description" loc
  let (arguments, argumentRefs) ←
    decodeOptionalArrayWithRefs json "args" loc decodeInputValue
  let locations ← decodeOptionalArray json "locations" loc decodeDirectiveLocation
  let repeatable ← decodeOptionalBool json "isRepeatable" loc false
  .ok ({ name := name, description := description, arguments := arguments,
         repeatable := repeatable, locations := locations, directives := [] },
       argumentRefs)

/-! ## Type definitions -/

/-- Decode one introspection type definition of whichever kind its `kind` names. -/
private def decodeTypeDefinition (json : Json) (loc : String) :
    Except IntrospectionError (TypeDefinition × List NamedReference) := do
  expectObject json loc
  let name ← decodeName json loc
  let description ← decodeOptionalString json "description" loc
  let kind ←
    match optionalMember json "kind" with
    | none => .error (.missingMember loc "kind")
    | some value =>
        match value.getStr? with
        | .ok kind => .ok kind
        | .error _ => .error (.wrongShape loc "kind is not a string")
  match kind with
  | "SCALAR" => do
      let specifiedByURL ← decodeOptionalString json "specifiedByURL" loc
      let directives : List Directive :=
        match specifiedByURL with
        | some url =>
            [{ name := "specifiedBy"
               arguments := [{ name := "url", value := .string url }] }]
        | none => []
      .ok (.scalar { name := name, description := description, directives := directives }, [])
  | "OBJECT" => do
      let (interfaces, interfaceRefs) ←
        decodeOptionalArrayWithRefs json "interfaces" loc decodeNamedReference
      let (fields, fieldRefs) ←
        decodeOptionalArrayWithRefs json "fields" loc decodeField
      .ok (.object
              { name := name, description := description, interfaces := interfaces,
                fields := fields, directives := [] },
           interfaceRefs ++ fieldRefs)
  | "INTERFACE" => do
      let (interfaces, interfaceRefs) ←
        decodeOptionalArrayWithRefs json "interfaces" loc decodeNamedReference
      let (fields, fieldRefs) ←
        decodeOptionalArrayWithRefs json "fields" loc decodeField
      .ok (.interface
              { name := name, description := description, interfaces := interfaces,
                fields := fields, directives := [] },
           interfaceRefs ++ fieldRefs)
  | "UNION" => do
      let (members, memberRefs) ←
        decodeOptionalArrayWithRefs json "possibleTypes" loc decodeNamedReference
      .ok (.union
              { name := name, description := description, members := members,
                directives := [] },
           memberRefs)
  | "ENUM" => do
      let (values, valueRefs) ←
        decodeOptionalArrayWithRefs json "enumValues" loc decodeEnumValue
      .ok (.enum
              { name := name, description := description, values := values,
                directives := [] },
           valueRefs)
  | "INPUT_OBJECT" => do
      let (inputFields, fieldRefs) ←
        decodeOptionalArrayWithRefs json "inputFields" loc decodeInputValue
      let isOneOf ← decodeOptionalBool json "isOneOf" loc false
      let directives : List Directive :=
        if isOneOf then [{ name := "oneOf", arguments := [] }] else []
      .ok (.inputObject
              { name := name, description := description,
                inputFields := inputFields, directives := directives },
           fieldRefs)
  | other => .error (.badTypeKind s!"{loc}.kind" other)

/-! ## Schema conversion -/

/-- Decode one root operation type member: absent or null is `none`, an object carrying a string
`name` yields the root name and its reference for resolution. -/
private def decodeRootReference (json : Json) (member : String) (loc : String) :
    Except IntrospectionError (Option String × Option NamedReference) :=
  match optionalMember json member with
  | none => .ok (none, none)
  | some value =>
      match value with
      | .null => .ok (none, none)
      | _ => do
          expectObject value s!"{loc}.{member}"
          let name ← decodeName value s!"{loc}.{member}"
          .ok (some name, some { name := name, location := s!"{loc}.{member}" })

/-- Decode a `__schema` object into the schema model, resolving every named reference against
the declared types. -/
private def decodeSchema (json : Json) (loc : String) : Except IntrospectionError Schema := do
  let description ← decodeOptionalString json "description" loc
  let (queryRoot, queryRef) ← decodeRootReference json "queryType" loc
  let (mutationRoot, mutationRef) ← decodeRootReference json "mutationType" loc
  let (subscriptionRoot, subscriptionRef) ←
    decodeRootReference json "subscriptionType" loc
  let typesValue ← requireMember json "types" loc
  let entries ←
    match typesValue.getArr? with
    | .error _ => .error (.wrongShape loc "types is not an array")
    | .ok entries => .ok entries
  let pairs ← decodeEntries entries.toList "types" loc decodeTypeDefinition
  let types := pairs.map (fun pair => pair.1)
  let typeRefs := (pairs.map (fun pair => pair.2)).flatten
  let (directiveDefinitions, directiveRefs) ←
    decodeOptionalArrayWithRefs json "directives" loc decodeDirectiveDefinition
  let allRefs : List NamedReference :=
    typeRefs ++ queryRef.toList ++ mutationRef.toList ++ subscriptionRef.toList
      ++ directiveRefs
  let declaredNames := types.map TypeDefinition.name
  match allRefs.find? (fun reference =>
      !declaredNames.any (fun declared => declared == reference.name)) with
  | some reference => .error (.unresolvedReference reference.location reference.name)
  | none =>
      .ok
        { description := description
          queryRoot := queryRoot
          mutationRoot := mutationRoot
          subscriptionRoot := subscriptionRoot
          directives := []
          types := types
          directiveDefinitions := directiveDefinitions }

/-- Convert a GraphQL introspection result JSON value into the schema model.

Accepts the response envelope `{ "data": { "__schema": … } }` and the wrapper
`{ "__schema": … }`. -/
def fromIntrospection (json : Json) : Except IntrospectionError Schema :=
  match json with
  | .obj _ =>
      match optionalMember json "__schema" with
      | some schemaJson =>
          match schemaJson with
          | .obj _ => decodeSchema schemaJson "__schema"
          | _ => .error (.notObject "__schema")
      | none =>
          match optionalMember json "data" with
          | some dataJson =>
              match dataJson with
              | .obj _ =>
                  match optionalMember dataJson "__schema" with
                  | some schemaJson =>
                      match schemaJson with
                      | .obj _ => decodeSchema schemaJson "__schema"
                      | _ => .error (.notObject "__schema")
                  | none => .error (.missingSchema "data")
              | _ => .error (.notObject "data")
          | none => .error (.missingSchema "document")
  | _ => .error (.notObject "document")

end GraphQL.Schema.Introspection
