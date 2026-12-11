#!/usr/bin/env bash
#
# The cleanup-failure abort check stops the run at its own diagnostic.
#
# Why: a cleanup step that could not be confirmed must abort the run before any later case can
# start, and that abort must report the injected failure once, with a status of exactly 1, rather
# than letting a later case begin.
#
# Actor: the CI/test operator. Boundary: the check's external CLI invocation,
# `transport-ws-leanin-check --cleanup-failure-abort-check`, after the test package is built.

set -uo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../.." && pwd)
check="$here/.lake/build/bin/transport-ws-leanin-check"

marker='cleanup-failure-abort'
diagnostic='cleanup-failure-abort: cleanup could not be confirmed (the check injected a cleanup failure after the real cleanup steps); aborting the run before any later case starts'

if [[ ! -x $check ]]; then
  printf 'SETUP: %s is not built; build the test package first\n' "$check" >&2
  exit 2
fi

captures=$(mktemp -d)
trap 'rm -rf -- "$captures"' EXIT

stdout_file=$captures/stdout
stderr_file=$captures/stderr
combined_file=$captures/combined

(cd -- "$repo_root" && exec "$check" --cleanup-failure-abort-check) \
  < /dev/null > "$stdout_file" 2> "$stderr_file"
status=$?

cat -- "$stdout_file" "$stderr_file" > "$combined_file"

report_failure() {
  printf 'FAIL cleanup-failure-abort contract: %s\n' "$1" >&2
  printf -- '--- stdout ---\n' >&2
  cat -- "$stdout_file" >&2
  printf -- '--- stderr ---\n' >&2
  cat -- "$stderr_file" >&2
  exit 1
}

if [[ $status -ne 1 ]]; then
  report_failure "the child exit status must be exactly 1, got $status"
fi

if ! grep -F -x -q -- "$diagnostic" "$stderr_file"; then
  report_failure "stderr must carry the exact diagnostic line: $diagnostic"
fi

occurrences=$(grep -o -F -- "$marker" "$combined_file" | wc -l)
if [[ $occurrences -ne 1 ]]; then
  report_failure "combined child output must contain the marker '$marker' exactly once, got $occurrences"
fi

printf 'PASS cleanup-failure-abort: status 1, the exact diagnostic on stderr, and one marker\n'
