#!/usr/bin/env bash
#
# The timeout-read self-check proves the run stops at the peer-read watchdog's bound.
#
# Why: a peer-output read that does not finish must be reported as a harness setup timeout inside
# its bound, with the peer stopped and reaped, the blocked read task joined, the outer finalizer's
# temporary directory removed, and no later case started. The check reports that only after every
# one of those steps is confirmed, as one summary row carrying the elapsed milliseconds, and the
# control and sentinel rows before it show the healthy read path and that the detector was present
# on it.
#
# Actor: the CI/test operator. Boundary: the check's external CLI invocation,
# `transport-ws-leanin-check --timeout-read-check`, after the test package is built.

set -uo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo_root=$(cd -- "$here/../../.." && pwd)
check="$here/.lake/build/bin/transport-ws-leanin-check"

control_row='PASS timeout-read-control'
sentinel_row='PASS timeout-read-sentinel'
summary_prefix='PASS timeout-read: the body reached its peer row read, the watchdog stopped and reaped the peer and joined the blocked read task, the outer finalizer removed the temporary directory, and the later sentinel case did not run ('
summary_suffix=' ms)'

if [[ ! -x $check ]]; then
  printf 'SETUP: %s is not built; build the test package first\n' "$check" >&2
  exit 2
fi

captures=$(mktemp -d)
trap 'rm -rf -- "$captures"' EXIT

stdout_file=$captures/stdout
stderr_file=$captures/stderr

(cd -- "$repo_root" && exec "$check" --timeout-read-check) \
  < /dev/null > "$stdout_file" 2> "$stderr_file"
status=$?

report_failure() {
  printf 'FAIL timeout-read contract: %s\n' "$1" >&2
  printf -- '--- stdout ---\n' >&2
  cat -- "$stdout_file" >&2
  printf -- '--- stderr ---\n' >&2
  cat -- "$stderr_file" >&2
  exit 1
}

if [[ $status -ne 0 ]]; then
  report_failure "the child exit status must be 0, got $status"
fi

rows=()
mapfile -t rows < "$stdout_file"

if [[ ${#rows[@]} -ne 3 ]]; then
  report_failure "stdout must carry exactly the control, sentinel, and timeout summary rows in that order, got ${#rows[@]} line(s)"
fi

if [[ ${rows[0]} != "$control_row" ]]; then
  report_failure "stdout line 1 must be exactly: $control_row"
fi

if [[ ${rows[1]} != "$sentinel_row" ]]; then
  report_failure "stdout line 2 must be exactly: $sentinel_row"
fi

summary_row=${rows[2]}
if [[ $summary_row != "$summary_prefix"* || $summary_row != *"$summary_suffix" ]]; then
  report_failure "stdout line 3 must be the timeout-read summary row with a decimal elapsed-ms suffix: ${summary_prefix}<ms>${summary_suffix}"
fi

elapsed=${summary_row#"$summary_prefix"}
elapsed=${elapsed%"$summary_suffix"}
if [[ ! $elapsed =~ ^[0-9]+$ ]]; then
  report_failure "the timeout-read summary's elapsed value must be a decimal millisecond count, got '$elapsed'"
fi

printf 'PASS timeout-read: status 0, and the control, sentinel, and timeout summary rows in order (%s ms)\n' "$elapsed"
