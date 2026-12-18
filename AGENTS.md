# Repository test decisions

## Toolchain

- Run every command that needs the toolchain through the flake:
  `nix develop "path:$PWD" -c lake build`.
- The shell provides the official Lean release named by `lean-toolchain` (4.35.0).
- `lake build` compiles the `GraphQL` library, which is the default target. Modules under
  `tests/` are outside that target and are run explicitly.

## Structure

- `GraphQL` is the pure core: language, schema, validation, response, and protocol mappings. It
  imports no runtime adapter and invokes no `IO` action in its pure modules.
- The protocol mappings use the pure `Http.Value` types (`Method`, `Header`, `Status`, `Url`,
  `Query`, `Request`, `Response`); the pure `Http.Wire` surface is permitted where a codec's
  constants are needed, but the mappings perform no HTTP wire framing. They import no
  `Http.Session`, `Http.Engine`, or transport adapter; naming the pure HTTP core does not imply
  a transport.
- A transport adapter or a code generator is its own package. The core does not depend on either.
- The schema-module package (`meta/`, package `schema-module`) is its own package: the
  validation-facts schema codec library (`SchemaModule.Facts`, with no Lean meta dependency),
  the `schema-module-gen` executable, and the `GqlMacro` library (the elaboration-time `gql%`
  quotation macro and `gqlSchema` registration), which depends on the `codegen` package. Its
  generated fixture modules live under `fixtures/schema-module/`, and its check packages are
  `tests/schema-module/` and `tests/macro/`.
- `ROADMAP.md` records the layer order and the work items.

## Checks

- A check lives under `tests/<area>/` and is run with
  `nix develop "path:$PWD" -c lake env lean --run tests/<area>/Check.lean`.
- The codegen check is the exception: build the root library and `codegen`
  (`nix develop "path:$PWD" -c lake build`, then `lake -d codegen build`). Compile the five
  tracked vocabulary modules (`GeneratedSchema`, `GeneratedGitHubSchema`,
  `GeneratedDirectivesSchema`, `GeneratedSubscriptionSchema`, `GeneratedAbstractSchema` under
  `fixtures/codegen/`) into a directory `<dir>` with the root build and the `http` dependency
  build on `LEAN_PATH` (`"$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean"`),
  then compile the fourteen tracked operation modules `fixtures/codegen/Generated*.lean` (the
  remaining files) with `<dir>` and the same builds on `LEAN_PATH`; run each check the same way
  (`LEAN_PATH="<dir>:$PWD/.lake/build/lib/lean:$PWD/.lake/packages/http/.lake/build/lib/lean"
  lean --run tests/codegen/CheckEvent.lean`). The fourteen pairs are `Generated`/`Check`,
  `Event`/`CheckEvent`, `Tournament`/`CheckTournament`, `ListOps`/`CheckListOps`,
  `FilteredEvents`/`CheckFilteredEvents`, `AddEvent`/`CheckAddEvent`,
  `AbstractTypes`/`CheckAbstractTypes`, `RepositoryIssues`/`CheckRepositoryIssues`,
  `CreateIssue`/`CheckCreateIssue`, `UserCard`/`CheckUserCard`,
  `AnonymousEvent`/`CheckAnonymousEvent`, `SelectedOperation`/`CheckSelectedOperation`,
  `EventAdded`/`CheckEventAdded`, and `Directives`/`CheckDirectives`; eight standalone CLI
  checks (`CheckOperationSelection.lean`, `CheckSubscriptionOperation.lean`,
  `CheckRefusalObservation.lean`, `CheckDirectiveConditions.lean`,
  `CheckDirectivePreservation.lean`, `CheckDirectiveRefusal.lean`,
  `CheckDirectiveAbstract.lean`, and `CheckSharedVocabulary.lean`) run the same way without a
  generated module - the four directive checks compile their own scratch modules and
  `CheckSharedVocabulary.lean` needs only the root and `http` builds on `LEAN_PATH`. The checks
  invoke `codegen/.lake/build/bin/codegen`; `Check.lean` also compile-verifies every tracked
  generated module itself, and `codegen/README.md` documents the CLI and the generated
  declarations. The stock command above cannot resolve `Generated`.
- The integration check is a second exception: `tests/integration` is its own Lake package whose
  default target is the `integration-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/integration build`, then run
  `tests/integration/.lake/build/bin/integration-check` from the repository root, because the
  check reads its fixtures by relative path.
- The transport check is a third exception: `tests/transport/ws` is its own Lake package whose
  default target is the `transport-ws-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/transport/ws build`, then run
  `tests/transport/ws/.lake/build/bin/transport-ws-check` from the repository root or from the
  package directory; each case compiles the tracked `fixtures/transport/ws/peer.c` with `cc` and
  starts it on `127.0.0.1`.
- The LeanIn transport check is a fourth exception: `tests/transport/ws-leanin` is its own Lake
  package whose default target is the `transport-ws-leanin-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/transport/ws-leanin build`, then run
  `tests/transport/ws-leanin/.lake/build/bin/transport-ws-leanin-check` from the repository
  root or from the package directory; each case compiles the tracked
  `fixtures/transport/ws-leanin/peer.c` with `cc` and starts it on `127.0.0.1`.
- The dependency pin check is a fifth exception: `tests/integration/DepsCheck.lean` is not part
  of the `integration-check` executable. Run it from the repository root with
  `nix develop "path:$PWD" -c lake env lean --run tests/integration/DepsCheck.lean`, because it
  reads the tracked lakefiles and `lake-manifest.json` files by relative path.
- The SSE transport check is a sixth exception: `tests/transport/sse` is its own Lake package
  whose default target is the `transport-sse-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/transport/sse build`, then run
  `tests/transport/sse/.lake/build/bin/transport-sse-check` from the repository root or from the
  package directory; each case compiles the tracked `fixtures/transport/sse/peer.c` with `cc`
  and starts it on `127.0.0.1`.
- The service-model check is a seventh exception: `tests/service` is its own Lake package whose
  default target is the `service-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/service build`, then run
  `tests/service/.lake/build/bin/service-check` from the repository root or from the package
  directory; the check compiles the tracked `fixtures/service/peer.c` with `cc` and starts it
  on `127.0.0.1`.
- The codegen-corpus check is an eighth exception: `tests/codegen-corpus` is its own Lake
  package whose default target is the `codegen-corpus-check` executable. Build it with
  `nix develop "path:$PWD" -c lake -d tests/codegen-corpus build`, then run
  `nix develop "path:$PWD" -c ./tests/codegen-corpus/.lake/build/bin/codegen-corpus-check` from
  the repository root, because the check reads `fixtures/codegen-corpus/` by relative path and
  needs the built `graphql` and `codegen` libraries on its sample-compilation path (root
  `lake build` and `lake -d codegen build` first). Three standalone contract files beside it
  (`ProvenanceContract.lean`, `CorpusContract.lean`, `CompileContract.lean`) run with
  `nix develop "path:$PWD" -c lake env lean --run tests/codegen-corpus/<file>`.
- The multipart incremental transport check is a ninth exception: `tests/transport/incremental`
  is its own Lake package whose default target is the `transport-incremental-check` executable.
  Build it with `nix develop "path:$PWD" -c lake -d tests/transport/incremental build`, then run
  `tests/transport/incremental/.lake/build/bin/transport-incremental-check` from the repository
  root or from the package directory; each case compiles the tracked
  `fixtures/transport/incremental/peer.c` with `cc` and starts it on `127.0.0.1`.
- The schema-module check is a tenth exception: `tests/schema-module` is its own Lake package
  whose default target is the `schema-module-check` executable. Build the root library and the
  `meta` package first (`nix develop "path:$PWD" -c lake build` and `lake -d meta build`), build
  the check package with `nix develop "path:$PWD" -c lake -d tests/schema-module build`, then run
  `nix develop "path:$PWD" -c ./tests/schema-module/.lake/build/bin/schema-module-check` from the
  repository root; the check reads tracked fixtures by relative path, invokes
  `meta/.lake/build/bin/schema-module-gen` and `lean`, and bounds its spawned processes at 120 s.
- The gql-macro check is an eleventh exception: `tests/macro` is its own Lake package whose
  default target is the `macro-check` executable. Build the root library, `codegen`, and `meta`
  first (`nix develop "path:$PWD" -c lake build`, `lake -d codegen build`, `lake -d meta build`),
  build the check package with `nix develop "path:$PWD" -c lake -d tests/macro build`, then run
  `nix develop "path:$PWD" -c ./tests/macro/.lake/build/bin/macro-check` from the repository
  root; it compiles consumer and compile-failure probes with `LEAN_PATH` over the root,
  `codegen`, `meta`, and `http` builds plus temp dirs, reads fixtures by relative path, and
  bounds spawned processes at 120 s. `fixtures/macro/` holds no tracked files.
- A check names the actor, the boundary, and the observable outcome. It exits nonzero on a
  mismatch and prints one result per case.
- A public route is proved by an executed check over its public entry point. A build or a type
  check is not behavior evidence.
- No check depends on a public network service. A transport check uses a loopback peer the check
  starts, and any fixture it reads is tracked.
- Pure parser, schema, validation, response, and protocol checks are deterministic. A check that
  needs a clock or a timeout states it and bounds it.
- If a proof is added, the allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`. No
  other axiom, including `sorryAx`, is admitted without a stated reason.

## Commits

- The repository's configured identity is used unchanged. No agent, role, or model appears in a
  commit message, trailer, branch, or pull request.
