# Replication Guide — `RowMemoryBehrend`

## 1. Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (pinned in `lean-toolchain`)
- Mathlib `v4.35.0` (pinned in `lake-manifest.json`)
- Python 3.10+ (standard library only; zero external dependencies)
- Optional: Tectonic or TeX Live (`pdflatex`) to recompile `paper/main.tex`
- Optional (for multi-kernel verification): `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, and `nanoda_bin` from the Lean `v4.35.0` toolchain

## 2. Reproduce Lean 4 Formal Proof & Axiom Audit
```bash
lake exe cache get
lake build RowMemoryBehrend RowMemoryBehrend.VerifyAxioms
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false RowMemoryBehrend/VerifyAxioms.lean
```
Expected result:
- Exit code `0` across all 37 Lean files (`14,905` lines).
- Every one of the `23` audited declarations in `RowMemoryBehrend/VerifyAxioms.lean` prints strictly `[propext, Classical.choice, Quot.sound]`, matching `AXIOMS.txt`.
- Zero occurrences of `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`.

## 3. Reproduce Multi-Kernel Verification
```bash
# Check every RowMemoryBehrend submodule with leanchecker and leanchecker-paranoid
for m in RowMemoryBehrend/*.lean; do
  mod="RowMemoryBehrend.$(basename "$m" .lean)"
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done

# Export full 23-declaration Mathlib + certificate proof closure (44,107 declarations)
lake env leanexport RowMemoryBehrend.VerifyAxioms -- \
  RowMemoryBehrend.exists_closedTrimTower_isLatticeBlock \
  RowMemoryBehrend.exists_rowTower_latticeBlock \
  RowMemoryBehrend.prop2A_shift_bound \
  RowMemoryBehrend.prop2B_zero_h_bound \
  RowMemoryBehrend.ord_Rstar_ge_lam_W \
  RowMemoryBehrend.mark_GHat_ge_lam_H \
  RowMemoryBehrend.subEigenNorm_valid \
  RowMemoryBehrend.witnessHyp_cert \
  RowMemoryBehrend.exists_rowMemory_latticeBlock \
  RowMemoryBehrend.rowMemory_const_lt_2505332611 \
  RowMemoryBehrend.rowMemory_natLog_lt_2085826218 \
  RowMemoryBehrend.behrend_row_memory_rothNumberNat \
  RowMemoryBehrend.behrend_row_memory_Icc_ThreeAPFree \
  RowMemoryBehrend.behrend_row_memory_natLog \
  RowMemoryBehrend.behrend_row_memory_asymptotic \
  RowMemoryBehrend.behrend_row_memory_odd_modulus \
  RowMemoryBehrend.beats_behrend4c_2505332615 \
  RowMemoryBehrend.beats_gu_pr840_2505333822 \
  RowMemoryBehrend.beats_signed_tower_25053376 \
  RowMemoryBehrend.beats_zachl111_25053379476 \
  RowMemoryBehrend.beats_strijker_250735 \
  RowMemoryBehrend.beats_signed_tower_25053376_asymptotic \
  RowMemoryBehrend.beats_behrend4c_2505332615_asymptotic \
  > export.ndjson

# Use bounded concurrency (--jobs=2) to keep peak RAM well within 16 GB on the 403.8 MB closure
con-ron --verified --jobs=2 export.ndjson
con-leche --verified --jobs=2 export.ndjson
# nanoda_bin config with permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]
nanoda_bin nanoda_config.json
```

## 4. Reproduce Independent Zero-Float Rational Verification & Negative Controls
```bash
python3 verify_row_memory_exact.py
```
Expected result: produces `oracle_receipt.json` with `"status": "PASS"`, `"witness_sha256": "5c4e67bbf13bf09d2c5b2b6e0583b02a421d582326117925c494e79471f4ad90"`, `"ordinary_nodes_checked": 22641`, `"breakpoints_checked": 2`, `"mark_knots_checked": 21`, and `"controls_passed": "3/3"`.

## 5. Recompile White Paper
```bash
tectonic paper/main.tex
```
