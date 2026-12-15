# Replication Protocol

How to independently replicate every result in `SubquarterConsequences` (Build Standard B43, B44).

## Requirements

- **OS:** Linux x86_64 (tested on Ubuntu WSL2)
- **Toolchain:** Lean `v4.34.1` (pinned in `lean-toolchain`), Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Upstream Dependency:** Audited `R3` package matching `proof_inputs_sha256: b995c774e93a7810a64ee0b0bcc2ee7c108e0ec034bd6485fd88eb0d8b30bc89` (configured in `lakefile.toml`)
- **LaTeX:** Tectonic (for compiling `paper/main.tex`)

## Steps

```bash
# 1. Verify upstream R3 replay receipt integrity
sha256sum -c CHECKSUMS.sha256

# 2. Build all Lean 4 modules and run the axiom audit
lake build SubquarterConsequences SubquarterConsequences.VerifyAxioms

# 3. Compile the white paper
tectonic -X compile paper/main.tex
```

## Expected Results

| Result | Expected output | Tolerance |
|---|---|---|
| `lake build SubquarterConsequences SubquarterConsequences.VerifyAxioms` | Exit code 0; 11 theorems print strictly `[propext, Classical.choice, Quot.sound]` | Exact |
| `tectonic -X compile paper/main.tex` | 5-page `paper/main.pdf`, exit code 0, zero undefined references | Exact |
