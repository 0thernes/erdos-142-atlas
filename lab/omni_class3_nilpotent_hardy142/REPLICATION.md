# Replication Protocol

How to independently replicate every result in `NilpotentAndHardySpec` (Build Standard B43, B44).

## Requirements

- **Toolchain:** Lean `v4.35.0` (pinned in `lean-toolchain`; zero external Lean dependencies — builds completely offline)
- **LaTeX:** Tectonic (for compiling `paper/main.tex`)

## Steps

```bash
# 1. Verify file integrity
sha256sum -c CHECKSUMS.sha256

# 2. Build all Lean 4 modules and run the axiom audit
lake build NilpotentAndHardySpec NilpotentAndHardySpec.VerifyAxioms

# 3. Compile the white paper
tectonic -X compile paper/main.tex
```

## Expected Results

| Result | Expected output | Tolerance |
|---|---|---|
| `lake build NilpotentAndHardySpec NilpotentAndHardySpec.VerifyAxioms` | 6/6 jobs, 0 errors, 0 warnings; all 19 theorems audit cleanly (`frontier_shapes_distinct`: zero axioms; remaining strictly within `[propext, Classical.choice, Quot.sound]`) | Exact |
| `tectonic -X compile paper/main.tex` | 4-page `paper/main.pdf`, 0 overfull hboxes | Exact |
