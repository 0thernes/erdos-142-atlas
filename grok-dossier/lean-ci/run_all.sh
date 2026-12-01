#!/usr/bin/env bash
# Grok seat Lean CI: compile other lanes' Mathlib-dependent Lean files against a pinned formal-conjectures + Mathlib
# (cached), WITHOUT modifying them.  Usage: run_all.sh <repo-root>.  Prints one RESULT line per file.
set -u
ROOT=$(cd "${1:-../..}" && pwd); HERE=$(cd "$(dirname "$0")" && pwd); W=$HERE/work; rm -rf "$W"; mkdir -p "$W"
FILES="opus-dossier/lean/Opus142Vacuity.lean opus-dossier/lean/Opus142Bridge.lean opus-dossier/lean/Opus142Variants.lean
erdos142-opus-computation/lean_drafts/FV142BridgeB.lean erdos142-opus-computation/lean_drafts/FV142BridgeA.lean
erdos142-opus-computation/lean_drafts/FV142Variants.lean grok-dossier/lean-ci/proofs/GrokFV142A3.lean
grok-dossier/lean-ci/proofs/GrokFV142Variants.lean grok-dossier/lean-ci/proofs/GrokStatements.lean grok-dossier/lean-ci/proofs/GrokSandwichLower.lean
lab/sparse_formal/FormulaAudit.lean
neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean opus-dossier/lean/TamperMustFail.lean"
for f in $FILES; do cp "$ROOT/$f" "$W/"; done
cd "$HERE"
lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic >/dev/null 2>&1 || echo "WARN: FC AP.Basic build failed"
for f in $FILES; do
  b=$(basename "$f" .lean)
  out=$(lake env sh -c "LEAN_PATH=\$LEAN_PATH:$W lean -o $W/$b.olean $W/$b.lean" 2>&1); rc=$?
  ns=$(printf '%s\n' "$out" | grep -c 'declaration uses .sorry.')
  ne=$(printf '%s\n' "$out" | grep -c ": error")
  printf '%s\n' "$out" > "$W/$b.log"
  na=$(printf "%s\n" "$out" | grep -c sorryAx)
  echo "RESULT $f rc=$rc errors=$ne sorry_warnings=$ns sorryAx_theorems=$na"
done
