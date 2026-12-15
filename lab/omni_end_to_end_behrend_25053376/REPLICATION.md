# Replication Guide — `SignedTowerBehrend`

## 1. Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.34.1` (pinned in `lean-toolchain`)
- Mathlib commit: `d13f23b7` (pinned in `lake-manifest.json`)
- Python 3.10+ (standard library only; zero external dependencies)
- Optional: Tectonic or TeX Live (`pdflatex`) to recompile `paper/main.tex`

## 2. Reproduce Lean 4 Formal Proof & Axiom Audit
```bash
lake exe cache get
lake build SignedTowerBehrend SignedTowerBehrend.VerifyAxioms
lake env lean SignedTowerBehrend/VerifyAxioms.lean
lake env leanchecker --fresh SignedTowerBehrend.VerifyAxioms
```
Expected result:
- Exit code `0` across all build jobs.
- Every one of the 18 audited declarations in `SignedTowerBehrend/VerifyAxioms.lean` prints strictly `[propext, Classical.choice, Quot.sound]`.
- Zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`.

## 3. Reproduce Independent Zero-Float Rational Verification
```bash
python3 verify_signed_tower_8192.py
```
Expected result: prints JSON receipt with `"status": "PASS"`, `"inact_checks": 10994`, `"act_checks": 5398`, `"witness_sha256": "1b74e17a03b94ed97c59d108ea0c5c4a003704fb6ad5cce9a3e7d9b556a44827"`.

## 4. Recompile White Paper
```bash
tectonic paper/main.tex
```
