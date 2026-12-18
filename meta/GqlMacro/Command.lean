import Lean
import Codegen.Model
import Codegen.Render
import GqlMacro.Timing
import GqlMacro.Schema
import GqlMacro.Diagnostics
import GqlMacro.Registration

/-!
# `GqlMacro.Command`

The command quotation forms: a raw-string GraphQL document validated at elaboration time against a
generated schema constant, with an operation selected either by an explicit operation-name
identifier or inferred from the sole named operation when the name is omitted, generated through
the code generator with the schema's registered vocabulary module and scalar mappings, and the
generated declarations elaborated into the invoking namespace.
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
    let errored := cmd.hasMissing ||
      newMessages.any fun message => message.severity == MessageSeverity.error
    if errored then
      let mut details : List String := []
      for message in newMessages do
        details := details ++ [← message.toString]
      let detail := String.intercalate "; " details
      return .error (if detail.isEmpty then "generated source has a syntax error" else detail)
    if Parser.isTerminalCommand cmd then
      return .ok commands
    commands := commands.push cmd
  return .error "generated source did not terminate"

/-- Replace every syntax node's source information with one synthetic source-info value, matching
Lean's docstring syntax repositioning pattern. -/
private partial def replaceSourceInfo (sourceInfo : SourceInfo) : Syntax → Syntax
  | .node _ kind args => .node sourceInfo kind (args.map (replaceSourceInfo sourceInfo))
  | .ident _ rawVal val preresolved => .ident sourceInfo rawVal val preresolved
  | .atom _ val => .atom sourceInfo val
  | .missing => .missing

/-- Synthetic source information spanning the invoking `gql%` command, in raw byte positions. -/
private def commandSourceInfo (commandStx : Syntax) : SourceInfo :=
  match commandStx.getRange? with
  | some range => .synthetic range.start range.stop true
  | none => .none

/-- Erase every explicitly set `linter.*` option and disable `linter.all`, so linters evaluating
their options during generated declaration elaboration see them disabled. -/
private def disableLinterOptions (opts : Options) : Options := Id.run do
  let mut disabled := opts
  let mut linterNames : Array Name := #[]
  for (name, _) in opts do
    if (`linter).isPrefixOf name then
      linterNames := linterNames.push name
  for name in linterNames do
    disabled := disabled.erase name
  return disabled.setBool `linter.all false

/-- New messages in `after` beyond those already in `before`, excluding warnings. -/
private def newNonWarningMessages (before after : PersistentArray Message) :
    Array Message :=
  if after.size < before.size then
    #[]
  else
    ((after.toArray.extract before.size after.size).filter fun message =>
      message.severity != .warning)

/-- Keep every message already present in `before` and the errors/information newly logged during
generated command elaboration, dropping new warnings. -/
private def filterGeneratedWarnings (before after : MessageLog) : MessageLog :=
  let reportedNew := newNonWarningMessages before.reported after.reported
  let unreportedNew := newNonWarningMessages before.unreported after.unreported
  let reported := reportedNew.foldl (fun array message => array.push message) before.reported
  let unreported :=
    unreportedNew.foldl (fun array message => array.push message) before.unreported
  { reported := reported, unreported := unreported, loggedKinds := after.loggedKinds }

/-- Elaborate one generated command, reporting a failure at the invoking command and filtering
warnings emitted during generated elaboration. -/
private def elabGeneratedCommand (commandStx : Syntax) (cmd : Syntax) : CommandElabM Unit := do
  let beforeMessages := (← get).messages
  let failure? ← try
      elabCommand cmd
      pure (none : Option Exception)
    catch error =>
      pure (some error)
  modify fun state =>
    { state with messages := filterGeneratedWarnings beforeMessages state.messages }
  match failure? with
  | none => pure ()
  | some error =>
      throwErrorAt commandStx
        m!"gql%: generated command failed to elaborate: {error.toMessageData}"

/-- Elaborate the generated commands into the invoking namespace with generated source information
remapped to the invoking command, linters disabled in a temporary command scope, and generated info
trees disabled. Restore the enclosing scope stack, options, and info-tree state even when
generated elaboration fails. -/
private def elabGeneratedCommands (commandStx : Syntax) (commands : Array Syntax) :
    CommandElabM Unit := do
  let savedScopes ← getScopes
  let sourceInfo := commandSourceInfo commandStx
  try
    match savedScopes with
    | scope :: rest =>
        let disabledScope := { scope with opts := disableLinterOptions scope.opts }
        modify fun state => { state with scopes := disabledScope :: rest }
    | [] => pure ()
    withEnableInfoTree false do
      for cmd in commands do
        elabGeneratedCommand commandStx (replaceSourceInfo sourceInfo cmd)
  finally
    modify fun state => { state with scopes := savedScopes }

/-- Elaborate one command form from a prepared raw document: load the schema and its registration,
parse the document, take the explicit operation name or derive and refuse it from the parsed
document, validate, generate, elaborate the generated commands, and record the expansion timing. -/
private def elabCommandForm (stx : Syntax) (schemaId : Syntax) (docStx : Syntax)
    (explicitName : Option String) : CommandElabM Unit := do
  let start ← nowMs
  let raw ← prepareRawDocument docStx
  let loaded ← loadSchema schemaId
  let afterSchema ← nowMs
  let registration ← match ← getSchemaRegistration loaded.constantName with
    | some registration => pure registration
    | none =>
        throwErrorAt schemaId
          m!"gql%: schema constant `{loaded.constantName}` has no gqlSchema registration"
  let located ← parseDocument docStx raw
  let operationName ← match explicitName with
    | some operationName => pure operationName
    | none =>
        let operations := located.document.definitions.filterMap fun definition =>
          match definition with
          | .operation operation => some operation
          | .fragment _ => none
        match operations with
        | [] =>
            throwErrorAt stx
              m!"gql%: the document declares no operation; the explicit operation-name form is required"
        | [operation] =>
            match operation.name with
            | some name => pure name
            | none =>
                throwErrorAt stx
                  m!"gql%: the sole operation is anonymous; the explicit operation-name form is required"
        | _ =>
            throwErrorAt stx
              m!"gql%: the document declares more than one operation; the explicit operation-name form is required"
  validateDocument loaded.schema docStx raw located
  let afterValidation ← nowMs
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

syntax (name := gqlCommand) "gql%" ident ident str : command
syntax (name := gqlCommandInferred) "gql%" ident str : command

@[command_elab gqlCommand, command_elab gqlCommandInferred]
def elabGqlCommand : CommandElab := fun stx => do
  match stx with
  | `(gql% $schemaId:ident $operationNameId:ident $docStx:str) =>
      elabCommandForm stx schemaId.raw docStx.raw (some operationNameId.getId.toString)
  | `(gql% $schemaId:ident $docStx:str) =>
      elabCommandForm stx schemaId.raw docStx.raw none
  | _ => throwUnsupportedSyntax

end GqlMacro
