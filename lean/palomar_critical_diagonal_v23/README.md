# Palomar Standalone Zero-Import Verification Bundle (`palomar_critical_diagonal_v23`)

Standalone zero-import challenge/solution bundle for the 4-Link `CD26` Frontier Chain
(Paper 16 of the Erdős #142 Atlas).

## Structure
- `Challenge.lean` — Zero imports (`leanprover/lean4:v4.35.0` Core prelude only).
- `Solution.lean` — Proves all challenge targets and exports all 4 link master theorems.
- `NonVacuity.lean` — Concrete non-vacuity witnesses (`AG(2,4)`, `H_4(7)`, `H_5(9)`, `F_5^2`, `F_7^2`, `N = 6`).
- `AdversarialTests.lean` — Boundary sharpness and non-degeneracy controls.
- `comparator.json` — Automated 6-kernel verification manifest.
- `STATEMENT_FIDELITY.md` — Literal mathematical fidelity and epistemic boundaries.

## Verification
Run from repository root:
```bash
python lab/critical_diagonal_chain/verify_six_kernels_cd26.py
```
Note: Delete `.lake/` after verification to keep zero build caches in the repository (Build Standard A24).
