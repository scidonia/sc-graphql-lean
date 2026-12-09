import GraphQL.Protocol.Http
import Lean

/-!
# Protocol behavior checks

Actor: a Lean package consumer preparing a GraphQL HTTP request, or loading the protocol's public
modules.

Boundary: `GraphQL.Protocol.Http.postRequest` for the POST mapping, and the compiler-resolved
import closures of `GraphQL.Protocol` and `GraphQL.Protocol.Http` for the dependency boundary.

Each case prints one result and the run exits nonzero when any case does not hold. The inputs are
inline values; no fixture, clock, network, or external service is involved.
-/

open Lean (Json)

/-! ## POST request encoding -/

/-- An inline document naming one query operation with one variable. -/
private def postDocument : GraphQL.Language.Document :=
  { definitions :=
      [ .operation
          { operationType := .query
            name := some "Hero"
            variableDefinitions :=
              [ { name := "id"
                  typeRef := .nonNull (.named "ID")
                  defaultValue := none
                  directives := [] } ]
            directives := []
            selectionSet :=
              [ .field none "hero" [{ name := "id", value := .variable "id" }] [] none ] } ] }

/-- The request the consumer submits: a document plus a nonempty operation name, variables, and
extensions. -/
private def postRequestBody : GraphQL.Protocol.Http.Request :=
  { document := postDocument
    operationName := some "Hero"
    variables := some (Json.mkObj [("id", Json.str "42")])
    extensions := some (Json.mkObj [("trace", Json.str "abc")]) }

/-- A distinct endpoint the mapping must carry unchanged. -/
private def postEndpoint : _root_.Http.Url :=
  { scheme := "https", host := "api.example.test", port := some 8443, path := "/graphql" }

/-- The parsed value of the first header with the given name. -/
private def headerValue? (headers : Array _root_.Http.Header) (name : String) : Option String :=
  (headers.find? fun header => header.nameEq name).bind fun header => header.textValue?

private def expectHeader (headers : Array _root_.Http.Header) (name expected : String) :
    Except String Unit :=
  match headerValue? headers name with
  | none => .error s!"the request carries no {name} header"
  | some value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value}, expected {expected}"

private def expectMember (body : Json) (name : String) (expected : Json) : Except String Unit :=
  match body.getObjVal? name with
  | .error _ => .error s!"the request body has no {name} member"
  | .ok value =>
    if value == expected then .ok ()
    else .error s!"{name} was {value.compress}, expected {expected.compress}"

private def parseBody (body : ByteArray) : Except String Json :=
  match String.fromUTF8? body with
  | none => .error "the request body is not UTF-8"
  | some text =>
    match Json.parse text with
    | .error message => .error s!"the request body is not JSON: {message}"
    | .ok json => .ok json

/-- Actor: a Lean package consumer preparing a POST request for a GraphQL operation.
Boundary: `GraphQL.Protocol.Http.postRequest`.
Outcome: the returned request carries POST, the supplied endpoint, a JSON content type, the
declared Accept preference, and a JSON body whose members equal the supplied request's document,
operation name, variables, and extensions. -/
private def checkPostRequestEncoding : Except String Unit := do
  let sent := GraphQL.Protocol.Http.postRequest postEndpoint postRequestBody
  if sent.method != .post then
    throw s!"method was {sent.method.toString}, expected POST"
  if sent.url != postEndpoint then
    throw s!"url was {sent.url.render}, expected {postEndpoint.render}"
  expectHeader sent.headers "Content-Type" "application/json"
  expectHeader sent.headers "Accept" GraphQL.Protocol.Http.acceptPreference
  let body ← parseBody sent.body
  expectMember body "query" (Json.str (GraphQL.Language.printDocument postRequestBody.document))
  match postRequestBody.operationName with
  | none => throw "the input request carries no operation name"
  | some name => expectMember body "operationName" (Json.str name)
  match postRequestBody.variables with
  | none => throw "the input request carries no variables"
  | some variables => expectMember body "variables" variables
  match postRequestBody.extensions with
  | none => throw "the input request carries no extensions"
  | some extensions => expectMember body "extensions" extensions

/-! ## Public import closure -/

/-- A module is forbidden when it is the session or engine surface, one of their submodules, or
one of the HTTP package's transport adapter packages. -/
private def forbiddenModule (module : Lean.Name) : Bool :=
  let path := module.toString
  let within (family : String) : Bool := path == family || path.startsWith (family ++ ".")
  within "Http.Session" || within "Http.Engine"
    || within "TransportLeanin" || within "TransportStd"
    || within "WebSocketLeanin" || within "WebSocketStd"

/-- The compiler-resolved import closure of one module. -/
private unsafe def loadClosure (module : Lean.Name) : IO (Array Lean.Name) := do
  let env ← Lean.importModules #[{ module := module }] {} (loadExts := false)
  return env.header.moduleNames

/-- Actor: a Lean package consumer loading the GraphQL protocol's public modules.
Boundary: the compiler-resolved import closures of `GraphQL.Protocol` and
`GraphQL.Protocol.Http`.
Outcome: the shared detector flags `Http.Session` and `Http.Engine` and accepts `Http.Value` and
`Http.Wire`; each public closure contains `Http.Value` and no forbidden module. -/
private unsafe def checkProtocolImportClosure : IO (Except String Unit) := do
  let forbiddenControl : Array Lean.Name := #[`Http.Session, `Http.Engine]
  let permittedControl : Array Lean.Name := #[`Http.Value, `Http.Wire]
  if !forbiddenControl.all forbiddenModule then
    return .error "the detector does not flag every forbidden control name"
  if !permittedControl.all (fun module => !forbiddenModule module) then
    return .error "the detector rejects a permitted control name"
  let mut failures : Array String := #[]
  for module in #[`GraphQL.Protocol, `GraphQL.Protocol.Http] do
    let closure ← loadClosure module
    if !closure.contains `Http.Value then
      failures := failures.push s!"{module.toString}'s closure does not contain Http.Value"
    let offending := closure.filter forbiddenModule
    if !offending.isEmpty then
      failures := failures.push
        s!"{module.toString}'s closure contains forbidden modules: \
          {String.intercalate ", " (offending.toList.map fun name => name.toString)}"
  if failures.isEmpty then
    return .ok ()
  else
    return .error (String.intercalate "; " failures.toList)

/-! ## Entry point -/

private def report (label : String) (result : Except String Unit) : IO Bool := do
  match result with
  | .ok () =>
    IO.println s!"ok   {label}"
    return true
  | .error message =>
    IO.println s!"FAIL {label}: {message}"
    return false

unsafe def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let postResult := checkPostRequestEncoding
  let closureResult ← checkProtocolImportClosure
  let postOk ← report "PostRequestEncoding" postResult
  let closureOk ← report "ProtocolImportClosure" closureResult
  if postOk && closureOk then
    IO.println "all protocol checks passed"
  else
    IO.println "protocol checks failed"
    IO.Process.exit 1
