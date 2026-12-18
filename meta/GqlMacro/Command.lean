import Lean
import Codegen.Model
import Codegen.Render
import GqlMacro.Timing
import GqlMacro.Schema
import GqlMacro.Diagnostics
import GqlMacro.Registration

/-!
# `GqlMacro.Command`

The command quotation form: a raw-string GraphQL document validated at elaboration time against a
generated schema constant, a requested operation selected and generated through the code
generator with the schema's registered vocabulary module and scalar mappings, and the generated
declarations elaborated into the invoking namespace.
-/

namespace GqlMacro

open Lean Elab Command

private def nowMs {m : Type → Type} [Monad m] [MonadLiftT IO m] : m Nat :=
  monadLift (IO.monoMsNow : IO Nat)

/-- Strip the generated module preamble: leading blank lines, `import` lines, and the module doc
comment, keeping the generated namespace and its in-namespace opens. -/
private def stripGeneratedHeader (source : String) : String :=
  let rec go (lines : List String) (inDocComment : Bool) : List String :=
    match lines with
    | [] => []
    | line :: rest =>
        let trimmed := line.trimAscii.toString
        if inDocComment then
          if trimmed.endsWith "-/" then go rest false else go rest true
        else if trimmed.isEmpty then
          go rest false
        else if trimmed.startsWith "import " then
          go rest false
        else if trimmed.startsWith "/-!" then
          if trimmed.endsWith "-/" then go rest false else go rest true
        else
          line :: rest
  String.intercalate "\n" (go (source.splitOn "\n") false)

/-- Render the operation and close its namespace, after stripping the generated preamble that
cannot appear at command position. -/
private def generatedSource (operation : Codegen.TypedOperation)
    (vocabularyModule : String) : String :=
  let stripped := stripGeneratedHeader (Codegen.render operation vocabularyModule)
  if stripped.endsWith "\n" then
    stripped ++ s!"end Generated_{operation.name}\n"
  else
    stripped ++ s!"\nend Generated_{operation.name}\n"

/-- Parse the generated source command by command, reporting parser messages instead of returning
a partial command sequence. The terminal end-of-input command is not included. -/
private def parseGeneratedCommands (source : String) (scope : Scope) :
    CommandElabM (Except String (Array Syntax)) := do
  let inputCtx := Parser.mkInputContext source "(gql-generated)"
  let env ← getEnv
  let pmctx : Parser.ParserModuleContext := {
    env := env
    options := scope.opts
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls }
  let mut pstate : Parser.ModuleParserState := {}
  let mut messages : MessageLog := {}
  let mut commands : Array Syntax := #[]
  for _ in [:100000] do
    let (cmd, nextState, nextMessages) := Parser.parseCommand inputCtx pmctx pstate messages
    let newMessages := nextMessages.toList.drop messages.toList.length
    pstate := nextState
    messages := nextMessages
    if cmd.hasMissing || !newMessages.isEmpty then
      let mut details : List String := []
      for message in newMessages do
        details := details ++ [← message.toString]
      let detail := String.intercalate "; " details
      return .error (if detail.isEmpty then "generated source has a syntax error" else detail)
    if Parser.isTerminalCommand cmd then
      return .ok commands
    commands := commands.push cmd
  return .error "generated source did not terminate"

/-- Elaborate one generated command, reporting a failure at the invoking command. -/
private def elabGeneratedCommand (commandStx : Syntax) (cmd : Syntax) : CommandElabM Unit := do
  try
    elabCommand cmd
  catch error =>
    throwErrorAt commandStx
      m!"gql%: generated command failed to elaborate: {error.toMessageData}"

/-- Elaborate the generated commands into the invoking namespace, restoring the enclosing command
scope stack even when generated elaboration fails. -/
private def elabGeneratedCommands (commandStx : Syntax) (commands : Array Syntax) :
    CommandElabM Unit := do
  let savedScopes ← getScopes
  let restoreScopes : CommandElabM Unit :=
    modify fun state => { state with scopes := savedScopes }
  try
    for cmd in commands do
      elabGeneratedCommand commandStx cmd
  catch error =>
    restoreScopes
    throw error
  restoreScopes

syntax (name := gqlCommand) "gql%" ident ident str : command

@[command_elab gqlCommand]
def elabGqlCommand : CommandElab := fun stx => do
  match stx with
  | `(gql% $schemaId:ident $operationNameId:ident $docStx:str) => do
      let start ← nowMs
      let raw ← prepareRawDocument docStx.raw
      let loaded ← loadSchema schemaId.raw
      let afterSchema ← nowMs
      let registration ← match ← getSchemaRegistration loaded.constantName with
        | some registration => pure registration
        | none =>
            throwErrorAt schemaId.raw
              m!"gql%: schema constant `{loaded.constantName}` has no gqlSchema registration"
      let located ← parseAndValidate loaded.schema docStx.raw raw
      let afterValidation ← nowMs
      let operationName := operationNameId.getId.toString
      let operation ← match Codegen.buildOperation loaded.schema located.document
          operationName registration.scalarMappings with
        | .ok operation => pure operation
        | .error message =>
            throwErrorAt stx m!"gql%: code generation failed: {message}"
      let source := generatedSource operation registration.vocabularyModule
      let scope ← match ← getScopes with
        | scope :: _ => pure scope
        | [] => throwErrorAt stx m!"gql%: no active command scope"
      let commands ← match ← parseGeneratedCommands source scope with
        | .ok commands => pure commands
        | .error message => throwErrorAt stx m!"gql%: {message}"
      let afterGeneration ← nowMs
      elabGeneratedCommands stx commands
      let afterElaboration ← nowMs
      let timing : ExpansionTiming := {
        form := "command"
        schemaConstant := loaded.constantName.toString
        schemaCacheHit := loaded.cacheHit
        schemaAccessMs := loaded.accessMs
        validationMs := afterValidation - afterSchema
        generationMs := afterGeneration - afterValidation
        elaborationMs := afterElaboration - afterGeneration
        totalMs := afterElaboration - start }
      monadLift (recordExpansionTiming timing)
  | _ => throwUnsupportedSyntax

end GqlMacro
