#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Grok core-Lean finite checks (no Mathlib). Usage: grok-dossier/lean-core/run.sh   (needs Lean 4.35.0 on PATH via elan)
set -euo pipefail
cd "$(dirname "$0")"
T=${RUNNER_TEMP:-/tmp}
python3 gen_finite.py
git diff --exit-code -- GrokFinite.lean 2>/dev/null || { echo "GrokFinite.lean is stale: rerun gen_finite.py"; exit 1; }
# Kernel-check every theorem: definitions module first, then JOBS theorem shards in parallel (same theorems, verbatim).
J=${JOBS:-$(nproc 2>/dev/null || echo 2)}; S="$T/grokfinite-shards"; rm -rf "$S"
n=$(python3 shard.py GrokFinite.lean "$S" "$J")
[ "$n" = "$(grep -c '^theorem' GrokFinite.lean)" ] || { echo "ERROR: shards hold $n theorems, source has more"; exit 1; }
(cd "$S" && lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o "$T/GrokFinite.olean" GrokFinite.lean)
(cd "$S" && seq 0 $((J - 1)) | xargs -P "$J" -I{} env LEAN_PATH="$T" lean +leanprover/lean4:v4.35.0 -DwarningAsError=true "GrokFiniteShard{}.lean") \
  || { echo "ERROR: a GrokFinite shard failed"; exit 1; }
echo "OK: GrokFinite.lean ($n theorems in $J parallel shards, kernel decide)"
cp GrokWitness.lean "$S/GrokWitness.lean"
(cd "$S" && env LEAN_PATH="$T" lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o "$T/GrokWitness.olean" GrokWitness.lean)
echo "OK: GrokWitness.lean (periodic lower witnesses, kernel decide)"
if out=$(LEAN_PATH="$T" lean +leanprover/lean4:v4.35.0 TamperMustFail.lean 2>&1); then echo "ERROR: tamper test compiled"; exit 1; fi
grep -q "(kernel)" <<<"$out" || { echo "ERROR: tamper test failed for an unexpected reason"; echo "$out"; exit 1; }
echo "OK: TamperMustFail.lean rejected as required"

# Abstract β₃ potential-certificate schema (Init only). The period-27 / period-52
# plateau *uppers* remain computer-assisted; this checks the telescoping lemma.
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true ../lean-ci/proofs/GrokBeta3Upper.lean
echo "OK: GrokBeta3Upper.lean (potential telescoping schema; plateau Props uninhabited)"
