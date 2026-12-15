# Sharp Uniform Doubling Barrier $104/89$ and the $r_3$-Finite-Lift Dichotomy

Zero-Mathlib, strictly constructive Lean 4 (`v4.35.0`) formalization proving the optimal uniform doubling-glue barrier $104/89 \approx 1.16854$, its universal Stanley-lift stability, and an exact finite-tree refutation showing why mesh doubling barriers cannot directly lift $r_3(N)$ bounds.

- **Author:** Alexander Stephen Donahue (`0thernes`), Independent Researcher, Spokane, WA, USA
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** `1.0.0` (2026-12-15)
- **License:** Apache-2.0 (`LICENSE`)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (compiled from [`paper/main.tex`](paper/main.tex))

## What Is Proved

All 18 audited theorems in `SharpDoublingBarrier/VerifyAxioms.lean` compile with zero Mathlib dependencies, zero `sorry`, zero custom axioms, zero `native_decide`, and **zero `Classical.choice`** (strictly constructive `[propext, Quot.sound]`):

1. **Generic Periodic Piecewise-Linear Simplex Engine** (`SharpDoublingBarrier/PeriodicPWL.lean`): exact nonnegative integer simplex decompositions reducing global monotonicity, subadditivity, doubling-glue inequalities, and 1D Stanley product lifts `b * F d x ≤ F d (q * x)` for all `d > 0` and all `x, y : Nat` to finite kernel-decidable checks.
2. **Exact Barriers $104/89$, $48/41$, $32/27$** (`SharpDoublingBarrier/Barriers.lean`): `F104_89_{mono, sub, glue, ratio, lift_universal, all_stanley_lifts}`, `F48_41_*`, `F32_27_*`.
3. **Finite $r_3$-Lift Refutation & Exact Branch-and-Bound Tree** (`SharpDoublingBarrier/RothFiniteCert.lean`): `free3_count_18_le_8`, `meshBarrier_lift_false_for_r3`, `free3_stanley_density_all_ge_8` — proving via an embedded exact proof tree that the mesh-barrier lift inequality fails for $r_3$ at $N=18$.

## Quickstart

Prerequisites: Lean `v4.35.0` (pinned in `lean-toolchain`; zero external Lean dependencies).

```bash
lake build SharpDoublingBarrier SharpDoublingBarrier.VerifyAxioms
python verify_exact_104_89.py
python verify_all_lean_conditions.py
```

Expected output: 7/7 Lean build jobs succeed with 0 warnings; every theorem in `VerifyAxioms.lean` depends strictly on `[propext, Quot.sound]`; both independent Python exact-rational oracles exit 0.

## Documentation & Verification Ledger

- [`CLAIMS.md`](CLAIMS.md) — Falsifiable claims ledger.
- [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) — Exact comparison of paper statements vs. Lean 4 definitions.
- [`LIMITATIONS.md`](LIMITATIONS.md) — Honest verification boundaries.
- [`REPLICATION.md`](REPLICATION.md) — Clean-clone replication protocol.
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) — Cryptographic SHA-256 manifest.
