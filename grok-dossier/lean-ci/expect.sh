#!/usr/bin/env bash
# Verify one complete RESULT per source in the compiler's dependency waves.
here=$(cd "$(dirname "$0")" && pwd) || exit 1
expected=$(bash "$here/run_all.sh" --list) || exit 1
EXPECTED_LEAN_SOURCES="$expected" awk '
function reject(message) {
  print "Invalid Lean receipt: " message > "/dev/stderr"
  failed = 1
}
BEGIN {
  expected = ENVIRON["EXPECTED_LEAN_SOURCES"]
  count = split(expected, paths, "\n")
  if (count == 0 || expected == "") reject("empty source list")
  for (i = 1; i <= count; i++) {
    if (paths[i] in required) reject("duplicate expected source " paths[i])
    required[paths[i]] = 1
  }
}
$1 == "RESULT" {
  source = $2
  if (!(source in required)) reject("unexpected source " source)
  if (++seen[source] != 1) reject("duplicate source " source)
  tamper = source == "opus-dossier/lean/TamperMustFail.lean"
  if (NF != (tamper ? 7 : 6) || $3 !~ /^rc=(0|[1-9][0-9]*)$/ ||
      $4 !~ /^errors=(0|[1-9][0-9]*)$/ || $5 !~ /^sorry_warnings=(0|[1-9][0-9]*)$/ ||
      $6 !~ /^sorryAx_theorems=(0|[1-9][0-9]*)$/) {
    reject("malformed fields for " source)
    next
  }
  if (tamper) {
    if ($3 != "rc=1" || $4 != "errors=1" || $7 != "tamper=type-mismatch")
      reject("expected the false-equivalence type mismatch for " source)
  } else if ($3 != "rc=0" || $4 != "errors=0") {
    reject("compilation failed for " source)
  } else if ((source ~ /^grok-dossier\/lean-ci\/proofs\// || source == "docs/research/HistoricalFindings.lean" ||
              source == "erdos142-opus-computation/lean_drafts/FV142BridgeA.lean") &&
             ($5 != "sorry_warnings=0" || $6 != "sorryAx_theorems=0")) {
    reject("unproved declaration in " source)
  }
}
END {
  for (i = 1; i <= count; i++) {
    if (!(paths[i] in seen)) reject("missing source " paths[i])
  }
  if (!failed) print "Verified " count " Lean compilation receipts."
  exit failed
}'
