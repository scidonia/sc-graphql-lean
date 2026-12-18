import SchemaModuleCheck.Harness

/-!
# `SchemaModuleCheck.C2`

Behavior-contract scenarios SM7–SM13 for the `schema-module-gen` executable and the generated
schema module surface: help text, deterministic SDL and introspection generation, generated
module compilation and public constants, emitted imports and module docstring, namespace
validation, and the refusal protocol for bad invocations and malformed input.

Each scenario invokes the built generator executable through `Harness.runGenerator` from the
repository root and observes emitted files, process output, compilation, and a consumer Lean
program; no scenario calls generator internals or an external system.
-/

open SchemaModuleCheck
open GraphQL.Schema
open SchemaModule.Facts

namespace SchemaModuleCheck.C2

/-! ## Process and string helpers -/

private def trimSingleTrailingNewline (text : String) : String :=
  match text.toList.reverse with
  | '\n' :: rest => String.ofList rest.reverse
  | _ => text

private def containsSubstring (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def hasNewline (text : String) : Bool :=
  text.toList.any fun character => character == '\n' || character == '\r'

private def normalizeWhitespace (text : String) : String :=
  let isSpace (character : Char) : Bool :=
    character == ' ' || character == '\n' || character == '\t' || character == '\r'
  let rec go (current : List Char) (acc : List Char) : List Char :=
    match current with
    | [] => acc.reverse
    | character :: rest =>
        if isSpace character then
          match acc with
          | ' ' :: _ => go rest acc
          | [] => go rest acc
          | _ => go rest (' ' :: acc)
        else
          go rest (character :: acc)
  (String.ofList (go text.toList [])).trimAscii.toString

private def extractDocstring (source : String) : Option String :=
  match source.splitOn "/-!" with
  | [] => none
  | _ :: rest =>
      if rest.isEmpty then
        none
      else
        let afterMarker := String.intercalate "/-!" rest
        match afterMarker.splitOn "-/" with
        | body :: _ => some body
        | [] => none

private def expectGeneratorOk (what : String) (args : Array String)
    (body : ProcessOutput → IO (Except String Unit)) : IO (Except String Unit) := do
  match ← runGenerator args with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok output =>
      if output.exitCode != 0 then
        pure (.error
          s!"{what}: generator exited with code {output.exitCode}; stdout {repr output.stdout}; stderr {repr output.stderr}")
      else
        body output

private def expectNonEmptyFile (what : String) (path : System.FilePath) :
    IO (Except String Unit) := do
  if !(← path.pathExists) then
    pure (.error s!"{what}: expected output file {path.toString} to exist")
  else
    match ← readFixtureBytes path.toString with
    | .error message => pure (.error s!"{what}: {message}")
    | .ok bytes =>
        if bytes.size > 0 then
          pure (.ok ())
        else
          pure (.error s!"{what}: output file {path.toString} is empty")

private def readTextFile (what path : String) : IO (Except String String) := do
  match ← readFixture path with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok text => pure (.ok text)

private def writeTextFile (what path : System.FilePath) (content : String) :
    IO (Except String Unit) := do
  try
    IO.FS.writeFile path.toString content
    pure (.ok ())
  catch error =>
    pure (.error s!"{what}: could not write {path.toString}: {error}")

private def readBytesPair (whatA whatB : String) (pathA pathB : System.FilePath) :
    IO (Except String (ByteArray × ByteArray)) := do
  match ← readFixtureBytes pathA.toString with
  | .error message => pure (.error s!"{whatA}: {message}")
  | .ok first =>
      match ← readFixtureBytes pathB.toString with
      | .error message => pure (.error s!"{whatB}: {message}")
      | .ok second => pure (.ok (first, second))

private def readTextPair (whatA whatB : String) (pathA pathB : System.FilePath) :
    IO (Except String (String × String)) := do
  match ← readTextFile whatA pathA.toString with
  | .error message => pure (.error message)
  | .ok first =>
      match ← readTextFile whatB pathB.toString with
      | .error message => pure (.error message)
      | .ok second => pure (.ok (first, second))

private def withCompiled (what : String) (dir : System.FilePath)
    (sourceName oleanName : String) (body : IO (Except String Unit)) :
    IO (Except String Unit) := do
  match ← compileLean dir sourceName oleanName with
  | .error message => pure (.error s!"{what}: compile failed: {message}")
  | .ok _ => body

private def expectErrorLine (what : String) (stderr : String) : Except String Unit := do
  let trimmed := trimSingleTrailingNewline stderr
  let _ ← expectTrue s!"{what}: stderr is non-empty" (!trimmed.isEmpty)
  let _ ← expectTrue s!"{what}: stderr starts with `error: ` (got {repr trimmed})"
    (trimmed.startsWith "error: ")
  let _ ← expectTrue s!"{what}: stderr is a single line (got {repr trimmed})"
    (!hasNewline trimmed)
  pure ()

private def checkRefusal (what : String) (args : Array String)
    (outputPath : System.FilePath) : IO (Except String Unit) := do
  if ← outputPath.pathExists then
    return .error s!"{what}: test output path {outputPath.toString} existed before the invocation"
  match ← runGenerator args with
  | .error message => pure (.error s!"{what}: {message}")
  | .ok output => do
      match expectEq s!"{what}: exit code" output.exitCode (1 : UInt32) with
      | .error message => pure (.error message)
      | .ok () =>
          match expectErrorLine what output.stderr with
          | .error message => pure (.error message)
          | .ok () =>
              if ← outputPath.pathExists then
                pure (.error s!"{what}: refusal wrote output file {outputPath.toString}")
              else
                pure (.ok ())

private def checkRefusals (cases : List (String × Array String × System.FilePath)) :
    IO (Except String Unit) := do
  for (what, args, outputPath) in cases do
    match ← checkRefusal what args outputPath with
    | .error message => return .error message
    | .ok () => pure ()
  pure (.ok ())

private def expectConsumerOk (what : String) (dir : System.FilePath) (sourceName : String) :
    IO (Except String Unit) := do
  match ← runLeanProgram dir sourceName with
  | .error message => pure (.error s!"{what}: consumer failed: {message}")
  | .ok output =>
      if containsSubstring output.stdout "ok" then
        pure (.ok ())
      else
        pure (.error s!"{what}: consumer stdout {repr output.stdout} did not contain `ok`")

/-! ## SM7 — help text is the pinned advertised CLI route -/

private def checkHelpOutput (what : String) (output : ProcessOutput) : Except String Unit := do
  let _ ← expectEq s!"{what}: stderr on help" output.stderr ""
  let _ ← expectTrue s!"{what}: positive control: help printed non-empty usage"
    (!output.stdout.trimAscii.isEmpty)
  let _ ← expectTrue
    s!"{what}: help names the sdl usage form"
    (containsSubstring output.stdout
      "schema-module-gen sdl <schema.graphql> <output.lean> <namespace>")
  let _ ← expectTrue
    s!"{what}: help names the introspection usage form"
    (containsSubstring output.stdout
      "schema-module-gen introspection <introspection.json> <output.lean> <namespace>")
  for fragment in ["--help", "-h", "GraphQL.Schema.SDL.parse",
      "GraphQL.Schema.Introspection.fromIntrospection"] do
    let _ ← expectTrue s!"{what}: help mentions {repr fragment}"
      (containsSubstring output.stdout fragment)
  pure ()

private def checkSm7 : IO (Except String Unit) := do
  expectGeneratorOk "SM7 schema-module-gen --help" #["--help"] fun output => do
    match checkHelpOutput "SM7 schema-module-gen --help" output with
    | .error message => pure (.error message)
    | .ok () =>
        expectGeneratorOk "SM7 schema-module-gen -h" #["-h"] fun shortOutput => do
          pure (checkHelpOutput "SM7 schema-module-gen -h" shortOutput)

/-! ## SM8 — SDL generation and deterministic regeneration -/

private def checkSm8 : IO (Except String Unit) := do
  withTempDir fun dir => do
    let outA := pathJoin dir "FixtureSchemaA.lean"
    let outB := pathJoin dir "FixtureSchemaB.lean"
    let outOther := pathJoin dir "OtherNs.lean"
    expectGeneratorOk "SM8 first SDL generation"
      #["sdl", fixtureSchemaPath, outA.toString, "FixtureSchema"] fun _ => do
      expectGeneratorOk "SM8 second SDL generation"
        #["sdl", fixtureSchemaPath, outB.toString, "FixtureSchema"] fun _ => do
        match ← expectNonEmptyFile "SM8 first SDL output" outA with
        | .error message => pure (.error message)
        | .ok () =>
            match ← expectNonEmptyFile "SM8 second SDL output" outB with
            | .error message => pure (.error message)
            | .ok () =>
                match ← readBytesPair "SM8 first output read" "SM8 second output read" outA outB with
                | .error message => pure (.error message)
                | .ok (bytesA, bytesB) => do
                    match expectTrue "SM8 deterministic regeneration: outputs byte-identical"
                        (bytesA == bytesB) with
                    | .error message => pure (.error message)
                    | .ok () =>
                        expectGeneratorOk "SM8 other-namespace SDL generation"
                          #["sdl", fixtureSchemaPath, outOther.toString, "OtherNs"] fun _ => do
                          match ← expectNonEmptyFile "SM8 other-namespace output" outOther with
                          | .error message => pure (.error message)
                          | .ok () =>
                              match ← readTextPair "SM8 first SDL output"
                                  "SM8 other-namespace output" outA outOther with
                              | .error message => pure (.error message)
                              | .ok (sourceA, sourceOther) => do
                                  let replaced := sourceA.replace "FixtureSchema" "OtherNs"
                                  match expectTrue
                                      "SM8 other-namespace output differs only by namespace substitution"
                                      (sourceOther == replaced) with
                                  | .error message => pure (.error message)
                                  | .ok () =>
                                      pure (expectTrue
                                        "SM8 other-namespace output differs from FixtureSchema output"
                                        (sourceOther != sourceA))

/-! ## SM9 — introspection generation and deterministic regeneration -/

private def introspectionConsumerSource (expectedPayload : String) : String :=
  "import ServiceNeutralSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.Type\n\n" ++
  "def main : IO UInt32 := do\n" ++
  "  let expected : String := " ++ reprStr expectedPayload ++ "\n" ++
  "  if ServiceNeutralSchema.encoded == expected then\n" ++
  "    IO.println \"ok\"\n" ++
  "    pure 0\n" ++
  "  else\n" ++
  "    IO.eprintln \"encoded payload differs from the introspection fixture facts\"\n" ++
  "    pure 1\n"

private def checkSm9 : IO (Except String Unit) := do
  match ← readFixture serviceNeutralIntrospectionPath with
  | .error message => pure (.error message)
  | .ok introspectionSource =>
      let expectedPayload : Except String String := do
        let schema ← parseIntrospectionJSON "SM9 introspection fixture" introspectionSource
        pure (encodeFacts schema)
      match expectedPayload with
      | .error message => pure (.error message)
      | .ok payload =>
          match ← readFixture fixtureSchemaPath with
          | .error message => pure (.error message)
          | .ok sdlSource =>
              let sdlPayloadResult : Except String String := do
                let schema ← parseSDL "SM9 SDL fixture" sdlSource
                pure (encodeFacts schema)
              match sdlPayloadResult with
              | .error message => pure (.error message)
              | .ok sdlPayload =>
                  if payload == sdlPayload then
                    pure (.error "SM9 fixtures: introspection and SDL fixture payloads are equal")
                  else withTempDir fun dir => do
                    let outA := pathJoin dir "ServiceNeutralSchema.lean"
                    let outB := pathJoin dir "ServiceNeutralSchemaCopy.lean"
                    let outSdl := pathJoin dir "ServiceNeutralSchemaSdl.lean"
                    expectGeneratorOk "SM9 first introspection generation"
                      #["introspection", serviceNeutralIntrospectionPath, outA.toString,
                        "ServiceNeutralSchema"] fun _ => do
                      expectGeneratorOk "SM9 second introspection generation"
                        #["introspection", serviceNeutralIntrospectionPath, outB.toString,
                          "ServiceNeutralSchema"] fun _ => do
                        match ← expectNonEmptyFile "SM9 first introspection output" outA with
                        | .error message => pure (.error message)
                        | .ok () =>
                            match ← expectNonEmptyFile "SM9 second introspection output" outB with
                            | .error message => pure (.error message)
                            | .ok () =>
                                match ← readBytesPair "SM9 first output read"
                                    "SM9 second output read" outA outB with
                                | .error message => pure (.error message)
                                | .ok (bytesA, bytesB) => do
                                    match expectTrue
                                        "SM9 deterministic regeneration: outputs byte-identical"
                                        (bytesA == bytesB) with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        withCompiled "SM9 introspection generated module" dir
                                            "ServiceNeutralSchema.lean"
                                            "ServiceNeutralSchema.olean" do
                                          let consumerSource :=
                                            introspectionConsumerSource payload
                                          let consumerPath :=
                                            pathJoin dir "ServiceNeutralSchemaCheck.lean"
                                          match ← writeTextFile "SM9 consumer" consumerPath
                                              consumerSource with
                                          | .error message => pure (.error message)
                                          | .ok () =>
                                              match ← expectConsumerOk "SM9 payload consumer" dir
                                                  "ServiceNeutralSchemaCheck.lean" with
                                              | .error message => pure (.error message)
                                              | .ok () =>
                                                  expectGeneratorOk "SM9 SDL comparison generation"
                                                    #["sdl", fixtureSchemaPath, outSdl.toString,
                                                      "ServiceNeutralSchema"] fun _ => do
                                                    match ← readTextPair "SM9 introspection output"
                                                        "SM9 SDL comparison output" outA outSdl with
                                                    | .error message => pure (.error message)
                                                    | .ok (introspectionText, sdlText) =>
                                                        pure (expectTrue
                                                          "SM9 introspection module differs from the SDL fixture module"
                                                          (introspectionText != sdlText))

/-! ## SM10 — generated modules compile, expose public constants, and decode -/

private def fixtureConsumerSource (expectedTypeCount : Nat) : String :=
  "import FixtureSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.Type\n\n" ++
  "def main : IO UInt32 := do\n" ++
  "  let encoded : String := FixtureSchema.encoded\n" ++
  "  let decodeResult : Except String GraphQL.Schema.Schema := FixtureSchema.decode\n" ++
  "  let schema : GraphQL.Schema.Schema := FixtureSchema.schema\n" ++
  "  if encoded.isEmpty then\n" ++
  "    IO.eprintln \"encoded is empty\"\n" ++
  "    return 1\n" ++
  "  match decodeResult with\n" ++
  "  | .error message =>\n" ++
  "      IO.eprintln s!\"decode refused: {message}\"\n" ++
  "      pure 1\n" ++
  "  | .ok decoded =>\n" ++
  "      match SchemaModule.Facts.decodeFacts encoded with\n" ++
  "      | .error message =>\n" ++
  "          IO.eprintln s!\"decodeFacts refused: {message}\"\n" ++
  "          pure 1\n" ++
  "      | .ok decodedFromFacts =>\n" ++
  "          if schema != decoded then\n" ++
  "            IO.eprintln \"schema constant differs from decode result\"\n" ++
  "            pure 1\n" ++
  "          else if schema != decodedFromFacts then\n" ++
  "            IO.eprintln \"decodeFacts result differs from schema constant\"\n" ++
  "            pure 1\n" ++
  "          else if schema.queryRoot != some \"Query\" then\n" ++
  "            IO.eprintln \"query root mismatch\"\n" ++
  "            pure 1\n" ++
  "          else if schema.mutationRoot != some \"Mutation\" then\n" ++
  "            IO.eprintln \"mutation root mismatch\"\n" ++
  "            pure 1\n" ++
  "          else if (schema.findType \"Event\").isNone then\n" ++
  "            IO.eprintln \"Event type missing\"\n" ++
  "            pure 1\n" ++
  s!"          else if schema.types.length != {expectedTypeCount} then\n" ++
  "            IO.eprintln s!\"type count mismatch: {schema.types.length}\"\n" ++
  "            pure 1\n" ++
  "          else if SchemaModule.Facts.encodeFacts schema != encoded then\n" ++
  "            IO.eprintln \"encodeFacts schema differs from encoded\"\n" ++
  "            pure 1\n" ++
  "          else\n" ++
  "            IO.println \"ok\"\n" ++
  "            pure 0\n"

private def serviceNeutralConsumerSource (expectedTypeCount : Nat) : String :=
  "import ServiceNeutralSchema\n" ++
  "import SchemaModule.Facts\n" ++
  "import GraphQL.Schema.Type\n\n" ++
  "def main : IO UInt32 := do\n" ++
  "  let encoded : String := ServiceNeutralSchema.encoded\n" ++
  "  let decodeResult : Except String GraphQL.Schema.Schema := ServiceNeutralSchema.decode\n" ++
  "  let schema : GraphQL.Schema.Schema := ServiceNeutralSchema.schema\n" ++
  "  if encoded.isEmpty then\n" ++
  "    IO.eprintln \"encoded is empty\"\n" ++
  "    return 1\n" ++
  "  match decodeResult with\n" ++
  "  | .error message =>\n" ++
  "      IO.eprintln s!\"decode refused: {message}\"\n" ++
  "      pure 1\n" ++
  "  | .ok decoded =>\n" ++
  "      match SchemaModule.Facts.decodeFacts encoded with\n" ++
  "      | .error message =>\n" ++
  "          IO.eprintln s!\"decodeFacts refused: {message}\"\n" ++
  "          pure 1\n" ++
  "      | .ok decodedFromFacts =>\n" ++
  "          if schema != decoded then\n" ++
  "            IO.eprintln \"schema constant differs from decode result\"\n" ++
  "            pure 1\n" ++
  "          else if schema != decodedFromFacts then\n" ++
  "            IO.eprintln \"decodeFacts result differs from schema constant\"\n" ++
  "            pure 1\n" ++
  "          else if schema.queryRoot != some \"Query\" then\n" ++
  "            IO.eprintln \"query root mismatch\"\n" ++
  "            pure 1\n" ++
  "          else if schema.mutationRoot != some \"Mutation\" then\n" ++
  "            IO.eprintln \"mutation root mismatch\"\n" ++
  "            pure 1\n" ++
  "          else if schema.subscriptionRoot != some \"Subscription\" then\n" ++
  "            IO.eprintln \"subscription root mismatch\"\n" ++
  "            pure 1\n" ++
  s!"          else if schema.types.length != {expectedTypeCount} then\n" ++
  "            IO.eprintln s!\"type count mismatch: {schema.types.length}\"\n" ++
  "            pure 1\n" ++
  "          else if SchemaModule.Facts.encodeFacts schema != encoded then\n" ++
  "            IO.eprintln \"encodeFacts schema differs from encoded\"\n" ++
  "            pure 1\n" ++
  "          else\n" ++
  "            IO.println \"ok\"\n" ++
  "            pure 0\n"

private def checkSm10 : IO (Except String Unit) := do
  match ← readFixture fixtureSchemaPath with
  | .error message => pure (.error message)
  | .ok sdlSource =>
      let sdlTypeCount : Except String Nat := do
        let schema ← parseSDL "SM10 SDL fixture" sdlSource
        pure schema.types.length
      match sdlTypeCount with
      | .error message => pure (.error message)
      | .ok fixtureTypeCount =>
          match ← readFixture serviceNeutralIntrospectionPath with
          | .error message => pure (.error message)
          | .ok introspectionSource =>
              let introspectionTypeCount : Except String Nat := do
                let schema ← parseIntrospectionJSON "SM10 introspection fixture" introspectionSource
                pure schema.types.length
              match introspectionTypeCount with
              | .error message => pure (.error message)
              | .ok serviceNeutralTypeCount =>
                  withTempDir fun dir => do
                    let fixtureOutput := pathJoin dir "FixtureSchema.lean"
                    let serviceOutput := pathJoin dir "ServiceNeutralSchema.lean"
                    expectGeneratorOk "SM10 SDL module generation"
                      #["sdl", fixtureSchemaPath, fixtureOutput.toString, "FixtureSchema"] fun _ => do
                      expectGeneratorOk "SM10 introspection module generation"
                        #["introspection", serviceNeutralIntrospectionPath,
                          serviceOutput.toString, "ServiceNeutralSchema"] fun _ => do
                        withCompiled "SM10 SDL generated module" dir "FixtureSchema.lean"
                            "FixtureSchema.olean" do
                          let consumerPath := pathJoin dir "FixtureConsumer.lean"
                          match ← writeTextFile "SM10 SDL consumer" consumerPath
                              (fixtureConsumerSource fixtureTypeCount) with
                          | .error message => pure (.error message)
                          | .ok () =>
                              match ← expectConsumerOk "SM10 SDL consumer" dir
                                  "FixtureConsumer.lean" with
                              | .error message => pure (.error message)
                              | .ok () =>
                                  withCompiled "SM10 introspection generated module" dir
                                      "ServiceNeutralSchema.lean" "ServiceNeutralSchema.olean" do
                                    let serviceConsumerPath :=
                                      pathJoin dir "ServiceNeutralConsumer.lean"
                                    match ← writeTextFile "SM10 introspection consumer"
                                        serviceConsumerPath
                                        (serviceNeutralConsumerSource serviceNeutralTypeCount) with
                                    | .error message => pure (.error message)
                                    | .ok () =>
                                        expectConsumerOk "SM10 introspection consumer" dir
                                          "ServiceNeutralConsumer.lean"

/-! ## SM11 — generated module imports and module docstring -/

private def checkDocstringFragment (what doc needle : String) : Except String Unit :=
  expectTrue s!"{what}: docstring missing {repr needle}"
    (containsSubstring (normalizeWhitespace doc) (normalizeWhitespace needle))

private def checkSm11 : IO (Except String Unit) := do
  withTempDir fun dir => do
    let outputPath := pathJoin dir "FixtureSchema.lean"
    expectGeneratorOk "SM11 SDL generation"
      #["sdl", fixtureSchemaPath, outputPath.toString, "FixtureSchema"] fun _ => do
      match ← readTextFile "SM11 generated source" outputPath.toString with
      | .error message => pure (.error message)
      | .ok source => do
          let lines := source.splitOn "\n"
          let imports := lines.filter fun line => line.startsWith "import "
          match expectTrue "SM11 positive control: generated module declares an import"
              (!imports.isEmpty) with
          | .error message => pure (.error message)
          | .ok () =>
              match expectTrue "SM11 positive control: import SchemaModule.Facts is present"
                  (imports.contains "import SchemaModule.Facts") with
              | .error message => pure (.error message)
              | .ok () =>
                  let importCheck : Except String Unit := do
                    for line in imports do
                      let _ ← expectEq s!"SM11 import line {repr line} is exactly SchemaModule.Facts"
                        line "import SchemaModule.Facts"
                      let module := (line.drop "import ".length).trimAscii.toString
                      let _ ← expectTrue
                        s!"SM11 import {repr line} names no Lean meta module"
                        (module != "Lean" && !(module.startsWith "Lean."))
                    pure ()
                  match importCheck with
                  | .error message => pure (.error message)
                  | .ok () =>
                      match extractDocstring source with
                      | none => pure (.error "SM11 generated module has no `/-!` module docstring")
                      | some doc =>
                          let docChecks : Except String Unit := do
                            let _ ← expectTrue
                              "SM11 positive control: docstring heading present"
                              (containsSubstring (normalizeWhitespace doc)
                                "Validation-facts schema module `FixtureSchema`")
                            let _ ← checkDocstringFragment "SM11 public names" doc
                              "`encoded : String`"
                            let _ ← checkDocstringFragment "SM11 public names" doc
                              "`decode : Except String GraphQL.Schema.Schema`"
                            let _ ← checkDocstringFragment "SM11 public names" doc
                              "`schema : GraphQL.Schema.Schema`"
                            let _ ← checkDocstringFragment "SM11 codec calls" doc
                              "`SchemaModule.Facts.decodeFacts encoded`"
                            let _ ← checkDocstringFragment "SM11 codec calls" doc
                              "`SchemaModule.Facts.decodeOrEmpty encoded`"
                            let _ ← checkDocstringFragment "SM11 boundary statement" doc
                              "descriptions and default-value contents are outside the validation-fact surface"
                            let _ ← checkDocstringFragment "SM11 boundary statement" doc
                              "default-value presence is preserved"
                            let _ ← checkDocstringFragment "SM11 boundary statement" doc
                              "`some .null`"
                            let _ ← checkDocstringFragment "SM11 access shape" doc "`gql%`"
                            let _ ← checkDocstringFragment "SM11 access shape" doc
                              "read the payload string literal"
                            let _ ← checkDocstringFragment "SM11 access shape" doc
                              "`FixtureSchema.encoded`"
                            let _ ← checkDocstringFragment "SM11 access shape" doc
                              "decode that payload with `SchemaModule.Facts.decodeFacts`"
                            let _ ← checkDocstringFragment "SM11 access shape" doc
                              "key the decode cache on the resolved `FixtureSchema.schema` constant name"
                            let _ ← checkDocstringFragment "SM11 access shape" doc
                              "The `schema` definition remains `SchemaModule.Facts.decodeOrEmpty encoded`"
                            let _ ← expectTrue
                              "SM11 positive control: docstring names the access-shape section"
                              (containsSubstring (normalizeWhitespace doc)
                                "Elaboration-time access shape")
                            let _ ← expectTrue
                              "SM11 positive control: same substring detector finds an access-shape fragment"
                              (containsSubstring (normalizeWhitespace doc) "`gql%`")
                            let _ ← expectTrue
                              "SM11 access shape: docstring makes no evalConst claim"
                              (!(containsSubstring (normalizeWhitespace doc) "evalConst"))
                            pure ()
                          match expectTrue "SM11 positive control: module docstring is non-empty"
                              (!(normalizeWhitespace doc).isEmpty) with
                          | .error message => pure (.error message)
                          | .ok () => pure docChecks

/-! ## SM12 — namespace validation -/

private def checkValidNamespace (dir : System.FilePath) (namespaceName fileName moduleName : String) :
    IO (Except String Unit) := do
  let outputPath := pathJoin dir fileName
  expectGeneratorOk s!"SM12 valid namespace {repr namespaceName} generation"
    #["sdl", fixtureSchemaPath, outputPath.toString, namespaceName] fun _ => do
    match ← expectNonEmptyFile s!"SM12 valid namespace {repr namespaceName} output" outputPath with
    | .error message => pure (.error message)
    | .ok () =>
        match ← readTextFile s!"SM12 valid namespace {repr namespaceName} source"
            outputPath.toString with
        | .error message => pure (.error message)
        | .ok source =>
            match expectTrue
                s!"SM12 emitted source declares namespace {namespaceName}"
                (containsSubstring source ("namespace " ++ namespaceName ++ "\n") &&
                  containsSubstring source ("end " ++ namespaceName ++ "\n")) with
            | .error message => pure (.error message)
            | .ok () =>
                withCompiled s!"SM12 valid namespace {repr namespaceName} module" dir fileName
                    (moduleName ++ ".olean") do
                  pure (.ok ())

private def invalidNamespaceCases (dir : System.FilePath) :
    List (String × Array String × System.FilePath) :=
  let rec go (index : Nat) : List String → List (String × Array String × System.FilePath)
    | [] => []
    | namespaceName :: rest =>
        let outputPath := pathJoin dir s!"InvalidNamespace{index}.lean"
        let entry :=
          (s!"SM12 invalid namespace {repr namespaceName}",
            #["sdl", fixtureSchemaPath, outputPath.toString, namespaceName], outputPath)
        entry :: go (index + 1) rest
  go 0 ["", ".Foo", "Foo.", "Foo..Bar", "1Foo", "Foo-Bar", "Foo.def", "Foo.1Bar"]

private def checkSm12 : IO (Except String Unit) := do
  withTempDir fun dir => do
    let validNamespaces := [("My.Schema", "ValidMySchema.lean", "ValidMySchema"),
      ("A", "ValidA.lean", "ValidA")]
    let mut result : Except String Unit := .ok ()
    for (namespaceName, fileName, moduleName) in validNamespaces do
      match result with
      | .error _ => pure ()
      | .ok () =>
          match ← checkValidNamespace dir namespaceName fileName moduleName with
          | .error message => result := .error message
          | .ok () => pure ()
    match result with
    | .error message => pure (.error message)
    | .ok () => checkRefusals (invalidNamespaceCases dir)

/-! ## SM13 — refusal protocol for bad invocations and malformed input -/

private def checkSm13 : IO (Except String Unit) := do
  withTempDir fun dir => do
    let missingInput := pathJoin dir "missing.graphql"
    let badSdlPath := pathJoin dir "bad-sdl.graphql"
    let badJsonPath := pathJoin dir "bad.json"
    let noSchemaJsonPath := pathJoin dir "no-schema.json"
    match ← writeTextFile "SM13 malformed SDL input" badSdlPath "type Query {\n" with
    | .error message => pure (.error message)
    | .ok () =>
        match ← writeTextFile "SM13 malformed JSON input" badJsonPath "{" with
        | .error message => pure (.error message)
        | .ok () =>
            match ← writeTextFile "SM13 no-schema JSON input" noSchemaJsonPath "{}" with
            | .error message => pure (.error message)
            | .ok () => do
                let noArgsOut := pathJoin dir "NoArgs.lean"
                let threeArgsOut := pathJoin dir "ThreeArgs.lean"
                let fiveArgsOut := pathJoin dir "FiveArgs.lean"
                let unknownModeOut := pathJoin dir "UnknownMode.lean"
                let missingInputOut := pathJoin dir "MissingInput.lean"
                let badSdlOut := pathJoin dir "BadSdl.lean"
                let badJsonOut := pathJoin dir "BadJson.lean"
                let noSchemaOut := pathJoin dir "NoSchema.lean"
                let refusals := [
                  ("SM13 no arguments", (#[] : Array String), noArgsOut),
                  ("SM13 three arguments",
                    #["sdl", fixtureSchemaPath, threeArgsOut.toString], threeArgsOut),
                  ("SM13 five arguments",
                    #["sdl", fixtureSchemaPath, fiveArgsOut.toString, "FixtureSchema", "extra"],
                    fiveArgsOut),
                  ("SM13 unknown mode",
                    #["bogus", fixtureSchemaPath, unknownModeOut.toString, "FixtureSchema"],
                    unknownModeOut),
                  ("SM13 unreadable input",
                    #["sdl", missingInput.toString, missingInputOut.toString, "FixtureSchema"],
                    missingInputOut),
                  ("SM13 SDL parse error",
                    #["sdl", badSdlPath.toString, badSdlOut.toString, "FixtureSchema"],
                    badSdlOut),
                  ("SM13 introspection JSON parse error",
                    #["introspection", badJsonPath.toString, badJsonOut.toString,
                      "ServiceNeutralSchema"], badJsonOut),
                  ("SM13 introspection conversion error",
                    #["introspection", noSchemaJsonPath.toString, noSchemaOut.toString,
                      "ServiceNeutralSchema"], noSchemaOut)]
                match ← checkRefusals refusals with
                | .error message => pure (.error message)
                | .ok () =>
                    -- Positive control: the same valid input and a fresh output path succeed.
                    let positiveOut := pathJoin dir "PositiveControl.lean"
                    expectGeneratorOk "SM13 positive control valid invocation"
                      #["sdl", fixtureSchemaPath, positiveOut.toString, "FixtureSchema"] fun _ =>
                      expectNonEmptyFile "SM13 positive control output" positiveOut

/-! ## Case list -/

/-- The C2 scenario cases, one per SM heading. -/
def cases : IO (Array CaseResult) := do
  let sm7 ← runCase "SM7 help text is the pinned advertised CLI route" checkSm7
  let sm8 ← runCase "SM8 SDL generation and deterministic regeneration" checkSm8
  let sm9 ← runCase "SM9 introspection generation and deterministic regeneration" checkSm9
  let sm10 ← runCase "SM10 generated modules compile, expose constants, and decode" checkSm10
  let sm11 ← runCase "SM11 generated module imports only SchemaModule.Facts and documents surface" checkSm11
  let sm12 ← runCase "SM12 namespace validation accepts valid and refuses invalid namespaces" checkSm12
  let sm13 ← runCase "SM13 refusal protocol for bad invocations and malformed input" checkSm13
  pure #[sm7, sm8, sm9, sm10, sm11, sm12, sm13]

end SchemaModuleCheck.C2
