#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Grok core-Lean finite checks (no Mathlib). Usage: grok-dossier/lean-core/run.sh   (needs Lean 4.35.0 on PATH via elan)
set -euo pipefail
cd "$(dirname "$0")"
T=${RUNNER_TEMP:-/tmp}
python3 gen_finite.py
git diff --exit-code -- GrokFinite.lean 2>/dev/null || { echo "GrokFinite.lean is stale: rerun gen_finite.py"; exit 1; }
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o "$T/GrokFinite.olean" GrokFinite.lean
echo "OK: GrokFinite.lean ($(grep -c '^theorem' GrokFinite.lean) theorems, kernel decide)"
if out=$(LEAN_PATH="$T" lean +leanprover/lean4:v4.35.0 TamperMustFail.lean 2>&1); then echo "ERROR: tamper test compiled"; exit 1; fi
grep -q "(kernel)" <<<"$out" || { echo "ERROR: tamper test failed for an unexpected reason"; echo "$out"; exit 1; }
echo "OK: TamperMustFail.lean rejected as required"
