# Class-3 Nilpotent Non-Reduction and Hardy-Field Specification Separation for Erdős Problem #142

Zero-Mathlib Lean 4 (`v4.35.0`) formalization proving the exact class-2 vs. class-3 nilpotent arithmetic-progression phase transition (via the Lazard quadratic-drift formula and an explicit strict separation in $Q_{16}$) alongside the Hardy-field / exp-log specification separation showing why Erdős Problem #142 requires specification-independent asymptotic rigor.

- **Author:** Alexander Stephen Donahue (`0thernes`), Independent Researcher, Spokane, WA, USA
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** `1.0.0` (2026-12-15)
- **License:** Apache-2.0 (`LICENSE`)
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (compiled from [`paper/main.tex`](paper/main.tex))

## What Is Proved

All 19 audited theorems in `NilpotentAndHardySpec/VerifyAxioms.lean` compile with zero Mathlib dependencies, zero `sorry`, zero custom axioms, and zero `native_decide`:

1. **Class-2 Baer Correspondence vs. Class-3 Lazard Quadratic Drift** (`NilpotentAndHardySpec/Class3Nilpotent.lean`):
   - `hmul_assoc`, `heisenberg_baer_ap_formula`, `heisenberg_right_kAPFree_iff` — exact Baer linear reduction of right $k$-APs in the mod-$p$ Heisenberg group (class 2).
   - `m3mul_assoc`, `lazardLog_pow`, `class3_lazard_quadratic_formula`, `class3_quadratic_drift_nonzero` — exact non-vanishing quadratic Baker–Campbell–Hausdorff drift at nilpotency class 3, breaking linear Baer reduction.
   - `q16_group_and_class3`, `q16_r4_le_8`, `q16_strict_class3_separation` — explicit finite class-3 separation on $Q_{16}$ ($r_4(Q_{16}) \le 8$).
   - `AbstractGroup.hall_witt_identity`, `AbstractGroup.class3_commutators_commute`, `AbstractGroup.class3_centralizer_of_derived_is_class2`, `class3_2sqrtm_bound`.
2. **Erdős #142 Specification & Exp-Log Chasm Theorems** (`NilpotentAndHardySpec/GameProofErdos142Spec.lean`):
   - `encodeExpr_injective`, `cantor_diagonal_outside_expLog` — Cantor diagonalization producing explicit functions outside the countable exp-log expression language.
   - `frontier_shapes_distinct` (**zero axioms!**), `superconstant_exponent_chasm`, `multiplicative_log_asymptotic_never_bounds_ratio` — formal proof that the multiplicative $(\log N)^{\pm O(1)}$ equivalence class cannot separate distinct Erdős #142 frontier regimes.

## Quickstart

Prerequisites: Lean `v4.35.0` (pinned in `lean-toolchain`; zero external Lean dependencies — builds completely offline).

```bash
lake build NilpotentAndHardySpec NilpotentAndHardySpec.VerifyAxioms
```

Expected output: 6/6 jobs succeed with 0 errors and 0 warnings; every theorem in `VerifyAxioms.lean` depends strictly within `[propext, Classical.choice, Quot.sound]` (with `frontier_shapes_distinct` depending on zero axioms).

## Documentation & Verification Ledger

- [`CLAIMS.md`](CLAIMS.md) — Falsifiable claims ledger.
- [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) — Exact comparison of paper claims vs. Lean 4 declarations.
- [`LIMITATIONS.md`](LIMITATIONS.md) — Honest verification boundaries.
- [`REPLICATION.md`](REPLICATION.md) — Clean-clone replication protocol.
- [`CHECKSUMS.sha256`](CHECKSUMS.sha256) — Cryptographic SHA-256 manifest.
