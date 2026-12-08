# Statement Fidelity Audit — `lean/palomar_capset_deg6_sandwich`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Toolchain: `leanprover/lean4:v4.35.0` (zero external imports, zero Mathlib)

## Statement-to-Theorem Correspondence

| Paper 21 Claim | Zero-Import Target (`Challenge.lean`) | Proved Theorem (`Solution.lean`) | Full Repo Module |
|---|---|---|---|
| Arithmetic crossover `6·2756^n<3000^n` (`n≥22`) and numeric sandwich constants | `Target_CapSet_Deg6_Exp_Gap_And_Sandwich` | `solve_capset_deg6_exp_gap_and_sandwich_bounds` | `lean/Lasserre3CapSetLinearBarrier.lean`, `lean/Lasserre3CapSetUpper.lean` |
| Exact `F_3^3` 9-Cap, `F_3^4` 20-Cap, Integer Floor-Straddling Separation (`9 < 91/10 < 10 < 52/5`), and `Q0`/`Qa` Sylvester Positivity | `Target_F33_Cap9_Cap20_And_Floor_Separation` | `solve_f33_cap9_cap20_and_floor_separation` | `lean/Lasserre3CapSetF33Exact.lean` |
| Universal Infinite-Window Coprime-Step `SA_2` No-Go & Sharp Non-Coprime Break (`∀ k >= 5`) | `Target_Universal_Coprime_SA2_NoGo_All_K` | `solve_universal_coprime_sa2_nogo_all_k` | `lean/SA2PrimeResonanceAllOddP.lean` |
| Exact Round-2 Rook Polynomials, Determinant-2 / Odd Unit-Determinant Law, and `k = 17` Prime Rung `3856/4129` | `Target_Odd_Unit_Det_And_H17_Law` | `solve_odd_unit_det_and_h17_law` | `lean/SA2PrimeResonanceAllOddP.lean` |

## Honest Verification Boundaries
- **Fidelity of `Target_CapSet_Deg6_Exp_Gap_And_Sandwich`:** this target is pure arithmetic (the crossover `6·2756^n < 3000^n` for `n ≥ 22`, a basis identity, a shifted-polynomial nonpositivity lemma, and numeric constant comparisons). The Degree-6 Lasserre relaxation itself is not formalized in this zero-import target. The Lean identifier is kept unchanged (it is pinned in `formalization.yaml`). Reading the crossover as an exponential integrality gap against the cap number is conditional on Ellenberg–Gijswijt (Annals 185, 2017) Theorem 4 (`|A| ≤ 3·m_{⌊2n/3⌋}`, not formalized) and on the numeric check `3·m_{⌊2n/3⌋} ≤ 2.756^n` for `n = 10..499` (not in Lean; fails at `n = 1, 2, 3, 6, 9`).
- This zero-import Palomar package isolates the self-contained universal algebraic, geometric, and arithmetic core theorems across all 4 links so any independent Lean 4.35.0 kernel (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche`, `con-ron`, `nanoda_bin`) can verify them with zero repository dependencies.
- Full all-dimension Degree-6 moment PSD feasibility (`FeasibleL3PlusF3` with 540-pair `F_3^5` Cholesky-DD kernel), full all-`n >= 4` Shear-Fourier dual feasibility (`ShearFourierFeasible`), full literal 379-row `F_3^3` Order-2 PSD (`quadFormL2F33_literal`), and the full 168-template Følner asymptotic upper limit for `SA_2(H_17)` are kernel-checked in the main Lean workspace modules (`Lasserre3CapSetCert.lean`, `Lasserre3CapSetPairs.lean`, `Lasserre3CapSetLinearBarrier.lean`, `Lasserre3CapSetUpper.lean`, `Lasserre3CapSetF33Exact.lean`, `SA2PrimeResonanceAllOddP.lean`) and audited in `VerifyCapSetDeg6SandwichAxioms.lean`.
- Erdős Problem #142 remains OPEN; these theorems prove bounds and structural laws for convex relaxation hierarchies (`L_2^+`, `L_2^{loc+}`, `L_3^+`, `L_3^{SF}`, `SA_2`); any gap against the cap number itself inherits the Ellenberg–Gijswijt condition above.
