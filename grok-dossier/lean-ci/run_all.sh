#!/usr/bin/env bash
# Grok seat Lean CI: compile other lanes' Mathlib-dependent Lean files against a pinned formal-conjectures + Mathlib
# (cached), WITHOUT modifying them.  Usage: run_all.sh <repo-root>.  Prints one RESULT line per file, in FILES order.
# Files compile in dependency waves; files within a wave run in parallel (JOBS, default: number of CPUs).
set -u
# wave 1: no local imports; wave n+1: imports earlier waves only
WAVE1="grok-dossier/lean-ci/proofs/GrokLogConcave.lean grok-dossier/lean-ci/proofs/GrokBeta3.lean grok-dossier/lean-ci/proofs/GrokBeta3Upper.lean grok-dossier/lean-ci/proofs/BehrendRounding.lean grok-dossier/lean-ci/proofs/GrokThm517.lean grok-dossier/lean-ci/proofs/GrokConstants.lean grok-dossier/lean-ci/proofs/GrokSaturation.lean opus-dossier/lean/Opus142Vacuity.lean opus-dossier/lean/Opus142Bridge.lean opus-dossier/lean/Opus142Variants.lean
erdos142-opus-computation/lean_drafts/FV142BridgeB.lean lab/sparse_formal/FormulaAudit.lean
neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean opus-dossier/lean/TamperMustFail.lean"
WAVE2="erdos142-opus-computation/lean_drafts/FV142BridgeA.lean erdos142-opus-computation/lean_drafts/FV142Variants.lean
grok-dossier/lean-ci/proofs/GrokStatements.lean grok-dossier/lean-ci/proofs/GrokU.lean
grok-dossier/lean-ci/proofs/GrokCor54.lean grok-dossier/lean-ci/proofs/GrokProp515.lean"
WAVE3="grok-dossier/lean-ci/proofs/GrokFV142A3.lean grok-dossier/lean-ci/proofs/GrokFV142Variants.lean
grok-dossier/lean-ci/proofs/GrokSandwichLower.lean grok-dossier/lean-ci/proofs/GrokCor59.lean
grok-dossier/lean-ci/proofs/GrokChallenges.lean grok-dossier/lean-ci/proofs/GrokProp516.lean
grok-dossier/lean-ci/proofs/GrokThm513.lean grok-dossier/lean-ci/proofs/GrokProp57.lean"
WAVE4="grok-dossier/lean-ci/proofs/GrokThm55.lean grok-dossier/lean-ci/proofs/GrokFixedIndex.lean
grok-dossier/lean-ci/proofs/GrokProp58.lean docs/research/HistoricalFindings.lean"
# Soundness of the n≥16 bitmask enumerator (imports WAVE2 GrokCor54). The
# TableEq files GrokMaxCardEnumTable.lean and GrokMaxCardEnumTable16..24.lean
# are compiled locally only. Per-n decide peaked at 7.22..11.14 GiB RSS
# (1 Dec 2026, US Pacific; TABLE_SLICE_MEASUREMENTS.tsv), and the combined
# file at 12.0 GiB, all above the ~5 GiB target and the 7 GiB runner.
WAVE5="grok-dossier/lean-ci/proofs/GrokMaxCardEnum.lean"
FILES="$WAVE1 $WAVE2 $WAVE3 $WAVE4 $WAVE5"
if [[ ${1:-} == --list ]]; then
  printf '%s\n' $FILES
  exit 0
fi
HERE=$(cd "$(dirname "$0")" && pwd) || exit 1
ROOT=$(cd "${1:-$HERE/../..}" && pwd) || exit 1
W=$HERE/work
rm -rf -- "$W" && mkdir -p -- "$W" || exit 1
JOBS=${JOBS:-$(nproc 2>/dev/null || echo 2)}
for f in $FILES; do cp "$ROOT/$f" "$W/" || exit 1; done
cd "$HERE"
lake build FormalConjecturesForMathlib.Combinatorics.AP.Basic >/dev/null 2>&1 || echo "WARN: FC AP.Basic build failed"
compile() {
  f=$1; b=$(basename "$f" .lean)
  out=$(lake env sh -c 'LEAN_PATH="$LEAN_PATH:$1" lean -o "$1/$2.olean" "$1/$2.lean"' sh "$W" "$b" 2>&1); rc=$?
  printf '%s\n' "$out" > "$W/$b.log"
  ns=$(printf '%s\n' "$out" | grep -c 'declaration uses .sorry.')
  ne=$(printf '%s\n' "$out" | grep -c ": error")
  na=$(printf '%s\n' "$out" | grep -c sorryAx)
  tamper=""
  if [[ $f == opus-dossier/lean/TamperMustFail.lean ]]; then
    tamper=" tamper=unexpected"
    if grep -Fq ': error: Type mismatch' "$W/$b.log" && grep -Eq '^[[:space:]]*IsEquivalent\.refl[[:space:]]*$' "$W/$b.log"; then
      tamper=" tamper=type-mismatch"
    fi
  fi
  echo "RESULT $f rc=$rc errors=$ne sorry_warnings=$ns sorryAx_theorems=$na$tamper" > "$W/$b.result"
}
export -f compile; export W
for wave in "$WAVE1" "$WAVE2" "$WAVE3" "$WAVE4" "$WAVE5"; do
  printf '%s\n' $wave | xargs -P "$JOBS" -I{} bash -c 'compile "$@"' _ {}
done
for f in $FILES; do cat "$W/$(basename "$f" .lean).result"; done
