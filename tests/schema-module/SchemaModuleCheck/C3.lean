import SchemaModuleCheck.Harness

/-!
# `SchemaModuleCheck.C3`

Behavior-contract scenarios SM14–SM18 for the tracked generated fixture schema modules
`fixtures/schema-module/FixtureSchema.lean` and
`fixtures/schema-module/ServiceNeutralSchema.lean`: byte-identical regeneration from the tracked
fixtures, compilation of the tracked module files by path, the public `encoded`/`decode`/`schema`
constants and decoded fixture facts, and validation agreement between each decoded module schema
and the SDL-parsed fixture schemas.

Each scenario compiles the actual tracked module file by path into an OS temporary directory and
runs a consumer Lean program importing the compiled module; no scenario calls generator internals
or an external system.
-/

open SchemaModuleCheck

namespace SchemaModuleCheck.C3

/-! ## Process and fixture helpers -/

private def runGeneratorExpectOk (what : String) (args : Array String) :
    IO (Except String Unit) := do
  match ← runGenerator args with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok output =>
      if output.exitCode != 0 then
        pure (.error
          s!"{what}: generator exited with code {output.exitCode}; stdout {repr output.stdout}; stderr {repr output.stderr}")
      else
        pure (.ok ())

private def readNonEmptyBytes (what path : String) : IO (Except String ByteArray) := do
  match ← readFixtureBytes path with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok bytes =>
      if bytes.size > 0 then
        pure (.ok bytes)
      else
        pure (.error s!"{what}: file {path} is empty")

private def runGenerators (specs : List (String × Array String)) :
    IO (Except String Unit) := do
  let rec go : List (String × Array String) → IO (Except String Unit)
    | [] => pure (.ok ())
    | (what, args) :: rest => do
        match ← runGeneratorExpectOk what args with
        | .error message => pure (.error message)
        | .ok () => go rest
  go specs

private def readBytesList (specs : List (String × String)) :
    IO (Except String (List ByteArray)) := do
  let rec go (acc : List ByteArray) : List (String × String) →
      IO (Except String (List ByteArray))
    | [] => pure (.ok acc.reverse)
    | (what, path) :: rest => do
        match ← readNonEmptyBytes what path with
        | .error message => pure (.error message)
        | .ok bytes => go (bytes :: acc) rest
  go [] specs

private def expectBytesEqual (what : String) (actual expected : ByteArray) :
    Except String Unit :=
  if actual == expected then
    pure ()
  else
    .error
      s!"{what}: byte contents differ (observed {actual.size} bytes, expected {expected.size} bytes)"

private def compileTrackedModule (dir : System.FilePath) (trackedPath moduleName : String) :
    IO (Except String Unit) := do
  let root ← IO.currentDir
  let oleanPath := pathJoin dir (moduleName ++ ".olean")
  match ← compileLean root trackedPath oleanPath.toString [dir.toString] with
  | .error message => pure (.error s!"compile tracked {trackedPath}: {message}")
  | .ok _ => pure (.ok ())

private def writeConsumerSource (what : String) (dir : System.FilePath)
    (sourceName source : String) : IO (Except String Unit) := do
  try
    IO.FS.writeFile (pathJoin dir sourceName).toString source
    pure (.ok ())
  catch error =>
    pure (.error s!"{what}: could not write consumer source {sourceName}: {error}")

private def expectConsumerOk (what : String) (dir : System.FilePath) (sourceName : String) :
    IO (Except String Unit) := do
  match ← runLeanProgram dir sourceName with
  | .error message => pure (.error s!"{what}: consumer failed: {message}")
  | .ok output =>
      if output.stdout.trimAscii.toString == "ok" then
        pure (.ok ())
      else
        pure (.error
          s!"{what}: consumer stdout {repr output.stdout} was not `ok`; stderr {repr output.stderr}")

private def readTextChecked (what path : String) : IO (Except String String) := do
  match ← readFixture path with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok text => pure (.ok text)

private def checkImportLines (what source : String) : Except String Unit := do
  let lines := source.splitOn "\n"
  let imports := lines.filter fun line => line.startsWith "import "
  let _ ← expectTrue
    s!"{what}: positive control: the module declares at least one import" (!imports.isEmpty)
  let _ ← expectTrue
    s!"{what}: positive control: import SchemaModule.Facts is present"
    (imports.contains "import SchemaModule.Facts")
  for line in imports do
    let _ ← expectEq s!"{what}: import line {repr line} is exactly SchemaModule.Facts"
      line "import SchemaModule.Facts"
    let moduleName := (line.drop "import ".length).trimAscii.toString
    let _ ← expectTrue
      s!"{what}: import {repr line} names no Lean meta module"
      (moduleName != "Lean" && !(moduleName.startsWith "Lean."))
  pure ()

/-! ## SM14 — regeneration of both tracked fixture modules is byte-identical -/

private def checkSm14 : IO (Except String Unit) := do
  withTempDir fun dir => do
    let fixtureA := pathJoin dir "FixtureSchemaA.lean"
    let fixtureB := pathJoin dir "FixtureSchemaB.lean"
    let serviceA := pathJoin dir "ServiceNeutralSchemaA.lean"
    let serviceB := pathJoin dir "ServiceNeutralSchemaB.lean"
    match ← runGenerators [
        ("SM14 first SDL generation",
          #["sdl", fixtureSchemaPath, fixtureA.toString, "FixtureSchema"]),
        ("SM14 second SDL generation",
          #["sdl", fixtureSchemaPath, fixtureB.toString, "FixtureSchema"]),
        ("SM14 first introspection generation",
          #["introspection", serviceNeutralIntrospectionPath, serviceA.toString,
            "ServiceNeutralSchema"]),
        ("SM14 second introspection generation",
          #["introspection", serviceNeutralIntrospectionPath, serviceB.toString,
            "ServiceNeutralSchema"])] with
    | .error message => pure (.error message)
    | .ok () =>
        match ← readBytesList [
            ("SM14 tracked FixtureSchema", fixtureSchemaModulePath),
            ("SM14 tracked ServiceNeutralSchema", serviceNeutralSchemaModulePath),
            ("SM14 generated FixtureSchema A", fixtureA.toString),
            ("SM14 generated FixtureSchema B", fixtureB.toString),
            ("SM14 generated ServiceNeutralSchema A", serviceA.toString),
            ("SM14 generated ServiceNeutralSchema B", serviceB.toString)] with
        | .error message => pure (.error message)
        | .ok [trackedFixture, trackedService, fixtureABytes, fixtureBBytes,
            serviceABytes, serviceBBytes] => do
            let checks : Except String Unit := do
              let _ ← expectBytesEqual
                "SM14 generated FixtureSchema matches the tracked module"
                fixtureABytes trackedFixture
              let _ ← expectBytesEqual
                "SM14 second FixtureSchema regeneration is byte-identical"
                fixtureBBytes fixtureABytes
              let _ ← expectBytesEqual
                "SM14 generated ServiceNeutralSchema matches the tracked module"
                serviceABytes trackedService
              let _ ← expectBytesEqual
                "SM14 second ServiceNeutralSchema regeneration is byte-identical"
                serviceBBytes serviceABytes
              pure ()
            pure checks
        | .ok _ => pure (.error "SM14 byte reads: unexpected number of files")

/-! ## SM15 — both tracked fixture modules compile and carry no Lean meta import -/

private def checkSm15 : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileTrackedModule dir fixtureSchemaModulePath "FixtureSchema" with
    | .error message => pure (.error message)
    | .ok () =>
        match ← compileTrackedModule dir serviceNeutralSchemaModulePath "ServiceNeutralSchema" with
        | .error message => pure (.error message)
        | .ok () =>
            match ← readTextChecked "SM15 tracked FixtureSchema source" fixtureSchemaModulePath with
            | .error message => pure (.error message)
            | .ok fixtureSource =>
                match ← readTextChecked "SM15 tracked ServiceNeutralSchema source"
                    serviceNeutralSchemaModulePath with
                | .error message => pure (.error message)
                | .ok serviceSource => do
                    let checks : Except String Unit := do
                      let _ ← checkImportLines "SM15 FixtureSchema" fixtureSource
                      checkImportLines "SM15 ServiceNeutralSchema" serviceSource
                    pure checks

/-! ## Shared consumer validation helpers -/

private def validationSupportSource : String :=
  "def parseOperation (label source : String) : IO (Option GraphQL.Language.LocatedDocument) := do\n" ++
  "  match GraphQL.Language.parseLocated source with\n" ++
  "  | .ok located => pure (some located)\n" ++
  "  | .error error =>\n" ++
  "      IO.eprintln s!\"{label}: operation parse failed at {error.position.line}:{error.position.column}: {error.message}\"\n" ++
  "      pure none\n\n" ++
  "def checkAccepted (label : String) (reference candidate : GraphQL.Schema.Schema)\n" ++
  "    (source : String) : IO Bool := do\n" ++
  "  match ← parseOperation label source with\n" ++
  "  | none => pure false\n" ++
  "  | some located =>\n" ++
  "      match GraphQL.Validation.validate reference located with\n" ++
  "      | .ok () =>\n" ++
  "          match GraphQL.Validation.validate candidate located with\n" ++
  "          | .ok () => pure true\n" ++
  "          | .error candidateError =>\n" ++
  "              IO.eprintln s!\"{label}: refused under the candidate schema: {repr candidateError}\"\n" ++
  "              pure false\n" ++
  "      | .error referenceError =>\n" ++
  "          IO.eprintln s!\"{label}: refused under the reference schema: {repr referenceError}\"\n" ++
  "          pure false\n\n" ++
  "def checkRefusedFields (label : String) (reference candidate : GraphQL.Schema.Schema)\n" ++
  "    (source : String) : IO Bool := do\n" ++
  "  match ← parseOperation label source with\n" ++
  "  | none => pure false\n" ++
  "  | some located =>\n" ++
  "      match GraphQL.Validation.validate reference located with\n" ++
  "      | .ok () =>\n" ++
  "          IO.eprintln s!\"{label}: expected a validation refusal under the reference schema\"\n" ++
  "          pure false\n" ++
  "      | .error referenceError =>\n" ++
  "          match GraphQL.Validation.validate candidate located with\n" ++
  "          | .ok () =>\n" ++
  "              IO.eprintln s!\"{label}: expected a validation refusal under the candidate schema\"\n" ++
  "              pure false\n" ++
  "          | .error candidateError =>\n" ++
  "              if referenceError != candidateError then\n" ++
  "                IO.eprintln s!\"{label}: refusals differ: reference {repr referenceError}, candidate {repr candidateError}\"\n" ++
  "                pure false\n" ++
  "              else if referenceError.layer != GraphQL.Validation.ValidationLayer.fields then\n" ++
  "                IO.eprintln s!\"{label}: refusal is not at the fields layer: {repr referenceError}\"\n" ++
  "                pure false\n" ++
  "              else\n" ++
  "                pure true\n\n" ++
  "def checkRefusedEqual (label : String) (reference candidate : GraphQL.Schema.Schema)\n" ++
  "    (source : String) : IO Bool := do\n" ++
  "  match ← parseOperation label source with\n" ++
  "  | none => pure false\n" ++
  "  | some located =>\n" ++
  "      match GraphQL.Validation.validate reference located with\n" ++
  "      | .ok () =>\n" ++
  "          IO.eprintln s!\"{label}: expected a validation refusal under the reference schema\"\n" ++
  "          pure false\n" ++
  "      | .error referenceError =>\n" ++
  "          match GraphQL.Validation.validate candidate located with\n" ++
  "          | .ok () =>\n" ++
  "              IO.eprintln s!\"{label}: expected a validation refusal under the candidate schema\"\n" ++
  "              pure false\n" ++
  "          | .error candidateError =>\n" ++
  "              if referenceError != candidateError then\n" ++
  "                IO.eprintln s!\"{label}: refusals differ: reference {repr referenceError}, candidate {repr candidateError}\"\n" ++
  "                pure false\n" ++
  "              else\n" ++
  "                pure true\n"

/-! ## SM16 — `FixtureSchema` module decodes to the fixture schema -/

private def sm16ConsumerSource : String :=
  "import FixtureSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.Type\n\n" ++
  "def main : IO UInt32 := do\n" ++
  "  let encoded : String := FixtureSchema.encoded\n" ++
  "  let decodeResult : Except String GraphQL.Schema.Schema := FixtureSchema.decode\n" ++
  "  let schema : GraphQL.Schema.Schema := FixtureSchema.schema\n" ++
  "  if encoded.isEmpty then\n" ++
  "    IO.eprintln \"encoded is empty\"\n" ++
  "    pure 1\n" ++
  "  else\n" ++
  "    match decodeResult with\n" ++
  "    | .error message =>\n" ++
  "        IO.eprintln s!\"decode refused: {message}\"\n" ++
  "        pure 1\n" ++
  "    | .ok decoded =>\n" ++
  "        match SchemaModule.Facts.decodeFacts encoded with\n" ++
  "        | .error message =>\n" ++
  "            IO.eprintln s!\"decodeFacts refused: {message}\"\n" ++
  "            pure 1\n" ++
  "        | .ok decodedFromFacts =>\n" ++
  "            if schema != decoded then\n" ++
  "              IO.eprintln \"schema constant differs from decode result\"\n" ++
  "              pure 1\n" ++
  "            else if schema != decodedFromFacts then\n" ++
  "              IO.eprintln \"schema constant differs from decodeFacts result\"\n" ++
  "              pure 1\n" ++
  "            else if schema.types.length != 8 then\n" ++
  "              IO.eprintln s!\"type count mismatch: {schema.types.length}\"\n" ++
  "              pure 1\n" ++
  "            else if schema.queryRoot != some \"Query\" then\n" ++
  "              IO.eprintln \"query root mismatch\"\n" ++
  "              pure 1\n" ++
  "            else if schema.mutationRoot != some \"Mutation\" then\n" ++
  "              IO.eprintln \"mutation root mismatch\"\n" ++
  "              pure 1\n" ++
  "            else if schema.subscriptionRoot != none then\n" ++
  "              IO.eprintln \"subscription root should be absent\"\n" ++
  "              pure 1\n" ++
  "            else if (schema.findType \"Event\").isNone then\n" ++
  "              IO.eprintln \"Event type missing\"\n" ++
  "              pure 1\n" ++
  "            else if (schema.findType \"User\").isNone then\n" ++
  "              IO.eprintln \"User type missing\"\n" ++
  "              pure 1\n" ++
  "            else if (schema.findType \"EventStatus\").isNone then\n" ++
  "              IO.eprintln \"EventStatus type missing\"\n" ++
  "              pure 1\n" ++
  "            else if (schema.findType \"EventFilter\").isNone then\n" ++
  "              IO.eprintln \"EventFilter type missing\"\n" ++
  "              pure 1\n" ++
  "            else if SchemaModule.Facts.encodeFacts schema != encoded then\n" ++
  "              IO.eprintln \"encodeFacts schema differs from encoded\"\n" ++
  "              pure 1\n" ++
  "            else\n" ++
  "              IO.println \"ok\"\n" ++
  "              pure 0\n"

private def checkSm16 : IO (Except String Unit) := do
  withTempDir fun dir => do
    match ← compileTrackedModule dir fixtureSchemaModulePath "FixtureSchema" with
    | .error message => pure (.error message)
    | .ok () =>
        match ← writeConsumerSource "SM16 consumer" dir "FixtureSchemaCheck.lean"
            sm16ConsumerSource with
        | .error message => pure (.error message)
        | .ok () => expectConsumerOk "SM16 fixture schema consumer" dir "FixtureSchemaCheck.lean"

/-! ## SM17 — `FixtureSchema.schema` validates operations identically to the SDL-parsed fixture schema -/

private def sm17ValidOperation : String :=
  "query { user(id: \"1\") { id name nickname } }"

private def sm17UnknownFieldOperation : String :=
  "query { user(id: \"1\") { missingField } }"

private def sm17WrongArgumentTypeOperation : String :=
  "query { users(first: \"ten\") { id } }"

private def sm17MissingRequiredArgumentOperation : String :=
  "query { event(id: \"1\") { id } }"

private def sm17ConsumerSource (sdlSource : String) : String :=
  "import FixtureSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.SDL\n" ++
  "import GraphQL.Schema.Type\n" ++
  "import GraphQL.Language\n" ++
  "import GraphQL.Validation\n\n" ++
  "def fixtureSDL : String := " ++ reprStr sdlSource ++ "\n\n" ++
  validationSupportSource ++
  "\ndef main : IO UInt32 := do\n" ++
  "  match GraphQL.Schema.SDL.parse fixtureSDL with\n" ++
  "  | .error error =>\n" ++
  "      IO.eprintln s!\"fixture SDL parse failed at {error.position.line}:{error.position.column}: {error.message}\"\n" ++
  "      pure 1\n" ++
  "  | .ok referenceSchema =>\n" ++
  "      let candidateSchema : GraphQL.Schema.Schema := FixtureSchema.schema\n" ++
  "      let validOperation : String := " ++ reprStr sm17ValidOperation ++ "\n" ++
  "      let unknownFieldOperation : String := " ++ reprStr sm17UnknownFieldOperation ++ "\n" ++
  "      let wrongArgumentTypeOperation : String := " ++ reprStr sm17WrongArgumentTypeOperation ++ "\n" ++
  "      let missingRequiredArgumentOperation : String := " ++ reprStr sm17MissingRequiredArgumentOperation ++ "\n" ++
  "      let ok1 ← checkAccepted \"valid operation\" referenceSchema candidateSchema validOperation\n" ++
  "      if !ok1 then pure 1\n" ++
  "      else\n" ++
  "        let ok2 ← checkRefusedFields \"unknown field\" referenceSchema candidateSchema unknownFieldOperation\n" ++
  "        if !ok2 then pure 1\n" ++
  "        else\n" ++
  "          let ok3 ← checkRefusedFields \"wrong argument type\" referenceSchema candidateSchema wrongArgumentTypeOperation\n" ++
  "          if !ok3 then pure 1\n" ++
  "          else\n" ++
  "            let ok4 ← checkRefusedFields \"missing required argument\" referenceSchema candidateSchema missingRequiredArgumentOperation\n" ++
  "            if ok4 then\n" ++
  "              IO.println \"ok\"\n" ++
  "              pure 0\n" ++
  "            else pure 1\n"

private def checkSm17 : IO (Except String Unit) := do
  match ← readTextChecked "SM17 fixture SDL" fixtureSchemaPath with
  | .error message => pure (.error message)
  | .ok sdlSource =>
      withTempDir fun dir => do
        match ← compileTrackedModule dir fixtureSchemaModulePath "FixtureSchema" with
        | .error message => pure (.error message)
        | .ok () =>
            match ← writeConsumerSource "SM17 consumer" dir "FixtureSchemaValidationCheck.lean"
                (sm17ConsumerSource sdlSource) with
            | .error message => pure (.error message)
            | .ok () =>
                expectConsumerOk "SM17 fixture schema validation consumer" dir
                  "FixtureSchemaValidationCheck.lean"

/-! ## SM18 — `ServiceNeutralSchema` module decodes to the introspection fixture schema -/

private def sm18ValidOperation : String :=
  "query { entry(id: \"1\") { id name } }"

private def sm18UnknownFieldOperation : String :=
  "query { entry(id: \"1\") { missingField } }"

private def sm18ConsumerSource (sdlTwinSource : String) : String :=
  "import ServiceNeutralSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.SDL\n" ++
  "import GraphQL.Schema.Type\n" ++
  "import GraphQL.Language\n" ++
  "import GraphQL.Validation\n\n" ++
  "def fixtureSDL : String := " ++ reprStr sdlTwinSource ++ "\n\n" ++
  validationSupportSource ++
  "\ndef main : IO UInt32 := do\n" ++
  "  let encoded : String := ServiceNeutralSchema.encoded\n" ++
  "  let decodeResult : Except String GraphQL.Schema.Schema := ServiceNeutralSchema.decode\n" ++
  "  let schema : GraphQL.Schema.Schema := ServiceNeutralSchema.schema\n" ++
  "  if encoded.isEmpty then\n" ++
  "    IO.eprintln \"encoded is empty\"\n" ++
  "    pure 1\n" ++
  "  else\n" ++
  "    match decodeResult with\n" ++
  "    | .error message =>\n" ++
  "        IO.eprintln s!\"decode refused: {message}\"\n" ++
  "        pure 1\n" ++
  "    | .ok decoded =>\n" ++
  "        match SchemaModule.Facts.decodeFacts encoded with\n" ++
  "        | .error message =>\n" ++
  "            IO.eprintln s!\"decodeFacts refused: {message}\"\n" ++
  "            pure 1\n" ++
  "        | .ok decodedFromFacts =>\n" ++
  "            if schema != decoded then\n" ++
  "              IO.eprintln \"schema constant differs from decode result\"\n" ++
  "              pure 1\n" ++
  "            else if schema != decodedFromFacts then\n" ++
  "              IO.eprintln \"schema constant differs from decodeFacts result\"\n" ++
  "              pure 1\n" ++
  "            else if schema.types.length != 18 then\n" ++
  "              IO.eprintln s!\"type count mismatch: {schema.types.length}\"\n" ++
  "              pure 1\n" ++
  "            else if schema.queryRoot != some \"Query\" then\n" ++
  "              IO.eprintln \"query root mismatch\"\n" ++
  "              pure 1\n" ++
  "            else if schema.mutationRoot != some \"Mutation\" then\n" ++
  "              IO.eprintln \"mutation root mismatch\"\n" ++
  "              pure 1\n" ++
  "            else if schema.subscriptionRoot != some \"Subscription\" then\n" ++
  "              IO.eprintln \"subscription root mismatch\"\n" ++
  "              pure 1\n" ++
  "            else if SchemaModule.Facts.encodeFacts schema != encoded then\n" ++
  "              IO.eprintln \"encodeFacts schema differs from encoded\"\n" ++
  "              pure 1\n" ++
  "            else\n" ++
  "              match GraphQL.Schema.SDL.parse fixtureSDL with\n" ++
  "              | .error error =>\n" ++
  "                  IO.eprintln s!\"SDL twin parse failed at {error.position.line}:{error.position.column}: {error.message}\"\n" ++
  "                  pure 1\n" ++
  "              | .ok twinSchema =>\n" ++
  "                  let validOperation : String := " ++ reprStr sm18ValidOperation ++ "\n" ++
  "                  let unknownFieldOperation : String := " ++ reprStr sm18UnknownFieldOperation ++ "\n" ++
  "                  let ok1 ← checkAccepted \"valid operation\" twinSchema schema validOperation\n" ++
  "                  if !ok1 then pure 1\n" ++
  "                  else\n" ++
  "                    let ok2 ← checkRefusedEqual \"unknown field\" twinSchema schema unknownFieldOperation\n" ++
  "                    if ok2 then\n" ++
  "                      IO.println \"ok\"\n" ++
  "                      pure 0\n" ++
  "                    else pure 1\n"

private def checkSm18 : IO (Except String Unit) := do
  match ← readTextChecked "SM18 service-neutral SDL twin" serviceNeutralSDLPath with
  | .error message => pure (.error message)
  | .ok sdlTwinSource =>
      withTempDir fun dir => do
        match ← compileTrackedModule dir serviceNeutralSchemaModulePath "ServiceNeutralSchema" with
        | .error message => pure (.error message)
        | .ok () =>
            match ← writeConsumerSource "SM18 consumer"
                dir "ServiceNeutralSchemaCheck.lean" (sm18ConsumerSource sdlTwinSource) with
            | .error message => pure (.error message)
            | .ok () =>
                expectConsumerOk "SM18 service-neutral schema consumer" dir
                  "ServiceNeutralSchemaCheck.lean"

/-! ## Case list -/

/-- The C3 scenario cases, one per SM heading. -/
def cases : IO (Array CaseResult) := do
  let sm14 ← runCase "SM14 tracked fixture modules regenerate byte-identically" checkSm14
  let sm15 ← runCase "SM15 tracked fixture modules compile with no Lean meta import" checkSm15
  let sm16 ← runCase "SM16 FixtureSchema module decodes to the fixture schema" checkSm16
  let sm17 ← runCase "SM17 FixtureSchema schema validation agrees with the SDL fixture" checkSm17
  let sm18 ← runCase "SM18 ServiceNeutralSchema module decodes to the introspection fixture schema" checkSm18
  pure #[sm14, sm15, sm16, sm17, sm18]

end SchemaModuleCheck.C3
