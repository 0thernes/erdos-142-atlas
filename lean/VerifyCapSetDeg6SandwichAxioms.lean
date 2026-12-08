-- SPDX-License-Identifier: Apache-2.0

import Lasserre3CapSetCert
import Lasserre3CapSetPairs
import Lasserre3CapSetLinearBarrier
import Lasserre3CapSetUpper
import Lasserre3CapSetF33Exact
import SA2PrimeResonanceAllOddP
import Lasserre2LocalizingCapSet

/-!
# Umbrella Axiom Audit & Master Synthesis — Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Frontier Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib Lean 4.35.0; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`);
zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.

Synthesizes and audits every headline theorem across all 4 links:
- **Link 1 (`Lasserre3CapSetCert`, `Lasserre3CapSetPairs`, `Lasserre3CapSetLinearBarrier`;
  namespace `Lasserre3CapSetBarrier`):**
  All-dimension Degree-6 nonnegative Lasserre feasible point `muCap3` of `FeasibleL3PlusF3`
  with singleton mass `3^n / 6` for every `n : Nat` (exhibits a feasible point; relaxation
  validity standard, not formalized), plus the arithmetic crossover `6 * 2756^n < 3000^n`
  for every `n >= 22`. The exponential gap against the cap number is conditional on
  Ellenberg–Gijswijt (Annals 185, 2017) Theorem 4 and a numeric check not in Lean.
- **Link 2 (`Lasserre3CapSetUpper`):**
  Unconditional all-dimension (`n >= 4`, choice-free) Shear-Fourier Degree-6 upper bound
  `L_3^{SF}(H_3(F_3^n)) <= (47/200 + 99/(200 * 3^(n-2))) * 3^n <= (29/100) * 3^n`,
  giving the upper Degree-6 relaxation value `47/200 + 99/(200 * 3^(n-2))` for
  `ShearFourierFeasible`; the lower point `muCap3` (`>= 3^n / 6`) is for `FeasibleL3PlusF3`,
  and the two predicates are linked only at `n = 4` (nestedness for `n >= 5` not formalized);
  strictly separating Degree-6 below Order-2 localizing Lasserre
  `L_2^{loc+}(H_3(F_3^n)) >= 3^n / 3` by at least `(13/300) * 3^n`, plus direct Link 1 × Link 2
  feasibility compatibility at `n = 4`.
- **Link 3 (`Lasserre3CapSetF33Exact`):**
  Exact full-integer floor separation on `F_3^3`:
  `alpha_3(F_3^3) = 9 <= L_3^{SF}(H_3(F_3^3)) <= 91/10 < 10 < 52/5 <= L_2^+(H_3(F_3^3))`,
  combining an explicit 9-cap in `F_3^3` (and 20-cap in `F_3^4`), a pure unconstrained Degree-6
  dual (`<= 91/10 < 10`, zero nonnegativity assumptions), and a literal zero-symmetry-assumption
  Order-2 Lasserre PSD lower bound (`52/5 = 10.4 > 10`) over all 379 subsets of `F_3^3`.
- **Link 4 (`SA2PrimeResonanceAllOddP`):**
  (4A) Universal infinite-window coprime-step Sherali–Adams Round-2 no-go theorem for every
  integer `k >= 5`: the 3-class mod-`k` pseudo-distribution `yModK3 k` achieves
  exact density `C(k) = (k^2 - 4k + 5)/(k^2 - 3k + 4) > R(k, 2)` (with exact unit determinant `+1`
  for every odd `k = 2m + 1`), satisfies every lifted `SA_2` `k`-AP constraint on every
  coprime-step progression `gcd(d, k) = 1` across all of `Nat` with no window bound `M`, and
  breaks sharply on every non-coprime step `gcd(d, k) > 1` with slack `-(k - 2) < 0`.
  (4B) exact prime rung `lim SA_2(H_17(N))/N = 3856/4129` extending the unbroken
  exact `SA_2` Rook-Duality ladder to 15 consecutive rungs `3 <= k <= 17`, with 3 live negative
  tamper controls (including omission of the necessary prime `17`).
-/

namespace VerifyCapSetDeg6SandwichAxioms

open Lasserre3CapSetCert Lasserre3CapSetBarrier Lasserre3CapSetUpper Lasserre2LocalizingCapSet

/-- **MASTER SYNTHESIS THEOREM (`capset_deg6_sandwich_and_separation_all_n_ge_4`):**
    Simultaneously links Link 1, Link 2, and `Lasserre2LocalizingCapSet` for every `n >= 4`:
    1. `muCap3` is `FeasibleL3PlusF3` with singleton mass `3^n / 6` (exhibits a feasible point;
       relaxation validity standard, not formalized). It is a different predicate from
       `ShearFourierFeasible` in item 2; the two are linked only at `n = 4`;
    2. For every Shear-Fourier Degree-6 feasible moment vector `y` on `H_3(F_3^n)` (`n >= 4`),
       `y 1 / D <= 47/200 + 99/(200 * 3^(n-2))` and `y 1 / D <= 29/100`;
    3. `L_2^{loc+}(H_3(F_3^n)) >= 3^n / 3` (full hyperedge-localizing Order-2 lower barrier);
    4. Strict linear gap `300 * y 1 + 13 * D <= 100 * D` separating Degree-6 below Order-2 localizing! -/
theorem capset_deg6_sandwich_and_separation_all_n_ge_4 (n : Nat) (_hn : 4 ≤ n) :
    (FeasibleL3PlusF3 n D_cap3 (muCap3 n) ∧
      6 * sumRange (pow3 n) (fun x => muCap3 n [x]) = (pow3 n : Int) * (D_cap3 : Int)) ∧
    (∀ (D : Nat) (y : Nat → Int), ShearFourierFeasible n D y →
      200 * (pow3 (n - 2) : Int) * y 1 ≤ (47 * (pow3 (n - 2) : Int) + 99) * (D : Int) ∧
      300 * y 1 + 13 * (D : Int) ≤ 100 * (D : Int)) ∧
    (∃ (D2 : Int) (μ2 : Lasserre2Cert.Supp4 → Int),
      FeasibleL2LocF3 n D2 μ2 ∧
      3 * Lasserre2Cert.sumObj (3 ^ n) μ2 = ((3 ^ n : Nat) : Int) * D2) := by
  refine ⟨lasserre3_capset_barrier_all_n n, ?_, lasserre2_localizing_capset_all_n n⟩
  intro D y hf
  exact ⟨(lasserre3_capset_upper_all_n_ge_4 hf).1,
         lasserre3_strict_separation_from_L2_all_n_ge_4 hf⟩

end VerifyCapSetDeg6SandwichAxioms

-- Master Synthesis
#print axioms VerifyCapSetDeg6SandwichAxioms.capset_deg6_sandwich_and_separation_all_n_ge_4

-- Link 1: All-Dimension Degree-6 Lasserre Feasible Point (3^n / 6); EG gap conditional, see LinearBarrier header
#print axioms Lasserre3CapSetBarrier.lasserre3_capset_feasible_all_n
#print axioms Lasserre3CapSetBarrier.lasserre3_capset_barrier_all_n
#print axioms Lasserre3CapSetBarrier.lasserre3_capset_exponential_gap

-- Link 2: All-n >= 4 Shear-Fourier Degree-6 Upper Bound (47/200) & Strict L_3 < L_2^{loc+} Separation
#print axioms Lasserre3CapSetUpper.S3_basis_literal_check
#print axioms Lasserre3CapSetUpper.lasserre3_capset_upper_all_n_ge_4
#print axioms Lasserre3CapSetUpper.lasserre3_strict_separation_from_L2_all_n_ge_4
#print axioms Lasserre3CapSetUpper.link1_muCap3_shearFourier_feasible_n4

-- Link 3: Exact Full-Integer Floor Separation on F_3^3 (9 <= L_3^{SF} <= 91/10 < 10 < 52/5 <= L_2^+)
#print axioms Lasserre3CapSetF33Exact.cap9_F33_valid
#print axioms Lasserre3CapSetF33Exact.cap20_F34_valid
#print axioms Lasserre3CapSetF33Exact.lasserre3_F3_3_unconstrained_upper_91_10
#print axioms Lasserre3CapSetF33Exact.lasserre2_F3_3_feasible_52_5
#print axioms Lasserre3CapSetF33Exact.f33_full_integer_floor_separation

-- Link 4: Universal Infinite-Window Coprime-Step No-Go (all k >= 5) & Exact SA_2(H_17) = 3856/4129
#print axioms SA2PrimeResonanceAllOddP.rook_sa2_exact_polys
#print axioms SA2PrimeResonanceAllOddP.rook_sa2_convergent_det_two
#print axioms SA2PrimeResonanceAllOddP.rook_sa2_odd_unit_det
#print axioms SA2PrimeResonanceAllOddP.yModK3_perm
#print axioms SA2PrimeResonanceAllOddP.yModK3_density_strictly_above_rook
#print axioms SA2PrimeResonanceAllOddP.yModK3_saAtom_nonneg
#print axioms SA2PrimeResonanceAllOddP.yModK3_coprime_step_ap_lift_nonneg
#print axioms SA2PrimeResonanceAllOddP.yModK3_noncoprime_step_sharp_break
#print axioms SA2PrimeResonanceAllOddP.yModK3_prime_step_dichotomy
#print axioms SA2PrimeResonanceAllOddP.sa2_H17_exact_limit_3856_over_4129
#print axioms SA2PrimeResonanceAllOddP.tamper_H17_tighter_rejected
#print axioms SA2PrimeResonanceAllOddP.tamper_H17_dropped_tpl_rejected
#print axioms SA2PrimeResonanceAllOddP.tamper_H17_omit_prime17_rejected
