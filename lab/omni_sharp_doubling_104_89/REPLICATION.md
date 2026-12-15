# Replication Protocol

How to independently replicate every result in `SharpDoublingBarrier` (Build Standard B43, B44).

## Requirements

- **Toolchain:** Lean `v4.35.0` (pinned in `lean-toolchain`; zero external Lean dependencies — builds completely offline)
- **Python:** Python 3.10+ (standard library `fractions` only, for independent verification scripts)
- **LaTeX:** Tectonic (for compiling `paper/main.tex`)

## Steps

```bash
# 1. Verify file integrity
sha256sum -c CHECKSUMS.sha256

# 2. Build all Lean 4 modules and run the constructive axiom audit
lake build SharpDoublingBarrier SharpDoublingBarrier.VerifyAxioms

# 3. Run independent exact-rational Python checks
python verify_exact_104_89.py
python verify_all_lean_conditions.py

# 4. Compile the white paper
tectonic -X compile paper/main.tex
```

## Expected Results

| Result | Expected output | Tolerance |
|---|---|---|
| `lake build SharpDoublingBarrier SharpDoublingBarrier.VerifyAxioms` | 7/7 jobs, 0 errors, 0 warnings; all 18 theorems print strictly `[propext, Quot.sound]` | Exact |
| `verify_exact_104_89.py` / `verify_all_lean_conditions.py` | Exit code 0, all simplex/knot checks PASS | Exact |
| `tectonic -X compile paper/main.tex` | 5-page `paper/main.pdf`, 0 overfull hboxes | Exact |
