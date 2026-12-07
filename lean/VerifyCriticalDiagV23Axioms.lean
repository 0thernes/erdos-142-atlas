-- SPDX-License-Identifier: Apache-2.0
import LasserreCriticalDiagonalAllR
import Lasserre2AllPrimesCapSet
import BaerNilpotentAndArfProduct
import SharpIntervalSaturation

/-!
# VerifyCriticalDiagV23Axioms.lean — Complete Standard-Axiom Audit for the 4-Link `CD26` Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Audits `#print axioms` on ALL 48 headline theorems across the 4 zero-Mathlib `CD26` modules
(plus the Link 2 × Link 3 Baer–Lasserre cross-link theorem):
  1. `LasserreCriticalDiagonalAllR` (13 theorems — Universal Critical-Diagonal All-`r ≥ 3`
     Lasserre linear blindness, Steiner `Δ_2 = 1`, `Lines(F_4^n)`, `AG(2,4)`, & `H_{r+1}(N)` incl. Degree-8 `H_5(N)`)
  2. `Lasserre2AllPrimesCapSet` (11 theorems — Universal All-Primes `p ≥ 5` Degree-4 SoS
     `L_2^+(H_3(F_p^n)) ≥ p^n/13`, `HasUniformFive` mixed-5-torsion boundary, cyclic `gcd(M,30)=1`,
     exponential Ellenberg–Gijswijt gap for `n ≥ 33`, & `F_5^2`/`F_7^2` non-vacuity)
  3. `BaerNilpotentAndArfProduct` (12 theorems — Universal All-`k` Baer hypergraph isomorphism
     `H_k(G, ·) = H_k(G, ⊕)`, odd Heisenberg `p_+^{1+2d} ≅ F_p^{2d+1}`, `3_-^{1+2} ≅ Z_9 × Z_3`,
     & sharp `p = 2` Arf–Witt product splitting `2^{r+d-1}`)
  4. `SharpIntervalSaturation` (11 theorems — Exact `s_3([0, 4^n)) ≤ 2^n`, sharp `17 s_3^2 < 36 N`
     for all `N ≥ 8`, exact global supremum `3 s_3^2 ≤ 8 N` with unique equality at `N = 6`, & `rComplete` rigidity)
  5. Cross-link (`oddHeis_baer_lasserre2_crosslink`, 1 theorem) — Simultaneous non-abelian Baer
     hypergraph isomorphism `H_3(p_+^{1+2d}) ≅ H_3(F_p^{2d+1})` AND Degree-4 SoS linear barrier
     `L_2^+(H_3(F_p^{2d+1})) ≥ p^{2d+1}/13` for EVERY odd `p = 2h+1` coprime to `6` with `p = 5 ∨ p % 5 ≠ 0`.

Every single audited theorem MUST depend exclusively on a subset of
`[propext, Classical.choice, Quot.sound]` (ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms).
-/

/-- **Link 2 × Link 3 Cross-Link Theorem (`oddHeis_baer_lasserre2_crosslink`)**:
    For every odd `p = 2*h + 1` with `p % 3 ≠ 0` and `p = 5 ∨ p % 5 ≠ 0` (every prime `p ≥ 5`)
    and every `d : Nat`:
      (a) the non-abelian extraspecial Heisenberg group `p_+^{1+2d}` is 3-AP hypergraph isomorphic
          to `(Z/pZ)^{2d+1}` via the explicit Baer–quadratic shear bijection; AND
      (b) `H_3((Z/pZ)^{2d+1})` admits a nonnegative Degree-4 Lasserre certificate at `D = 456,976`
          achieving `L_2^+ ≥ p^{2d+1} / 13`! -/
theorem oddHeis_baer_lasserre2_crosslink (h d : Nat)
    (h3 : (2 * h + 1) % 3 ≠ 0) (h5 : 2 * h + 1 = 5 ∨ (2 * h + 1) % 5 ≠ 0) :
    (∀ S : Fin ((2 * h + 1) ^ (2 * d + 1)) → Bool,
      BaerNilpotentAndArfProduct.HasKAP 3
        (BaerNilpotentAndArfProduct.oddHeisGroup (2 * h + 1) d (by omega)) S ↔
      BaerNilpotentAndArfProduct.HasKAP 3
        (BaerNilpotentAndArfProduct.vecModGroup (2 * h + 1) (2 * d + 1) (by omega))
        (fun y => S ((BaerNilpotentAndArfProduct.oddHeis_baer_iso_vec h d).invFun y))) ∧
    (let G := Lasserre2AllPrimesCapSet.vecModAbelian6 (2 * h + 1) (2 * d + 1) (by omega) h3
     ∃ μ : Lasserre2Cert.Supp4 → Int,
       G.FeasibleL2Group 456976 μ ∧
       (∀ S : Lasserre2Cert.Supp4, 0 ≤ μ S) ∧
       13 * Lasserre2Cert.sumObj ((2 * h + 1) ^ (2 * d + 1)) μ =
         (((2 * h + 1) ^ (2 * d + 1) : Nat) : Int) * 456976) :=
  ⟨fun S => BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec h d 3 S,
   Lasserre2AllPrimesCapSet.lasserre2_capset_all_primes_ge_5 (2 * h + 1) (2 * d + 1) (by omega) h3 h5⟩

-- Link 1: LasserreCriticalDiagonalAllR (12 headline theorems)
#print axioms LasserreCriticalDiagonalAllR.independent_set_feasible_all_r
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.quadLr_eq_centered
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.delta0_eq_zero_of_isolated
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.R0_singleton_all
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.mem_candRows_of_R0_ne_zero
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.quadR0_nonneg
#print axioms LasserreCriticalDiagonalAllR.BoundedHypergraph.lasserre_critical_diagonal_all_r
#print axioms LasserreCriticalDiagonalAllR.lasserre_steiner_critical_diagonal_all_r
#print axioms LasserreCriticalDiagonalAllR.lasserre_linesF4_all_n
#print axioms LasserreCriticalDiagonalAllR.ag24_line_count_exact
#print axioms LasserreCriticalDiagonalAllR.lasserre_Hkp1_critical_diagonal_all_r
#print axioms LasserreCriticalDiagonalAllR.lasserre_degree8_H5_all_N
#print axioms LasserreCriticalDiagonalAllR.ap_edge_counts_H4_7_H5_9

-- Link 2: Lasserre2AllPrimesCapSet (11 headline theorems)
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.integral_L2Group_feasible
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.quadL2_muGrp_eq_sos_plus_res
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.rPair_off_diag_row_sum_le
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.quadResidualGrp_nonneg
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.muGrp_feasible
#print axioms Lasserre2AllPrimesCapSet.AbelianGroup6.lasserre2_all_abelian6_uniform5
#print axioms Lasserre2AllPrimesCapSet.lasserre2_capset_all_primes_ge_5
#print axioms Lasserre2AllPrimesCapSet.lasserre2_cyclic_all_coprime30
#print axioms Lasserre2AllPrimesCapSet.exp_separation_39_8924_all_ge_33
#print axioms Lasserre2AllPrimesCapSet.capset_all_primes_ge_5_exponential_gap
#print axioms Lasserre2AllPrimesCapSet.lasserre2_F5_2_and_F7_2_nonvacuity

-- Link 3: BaerNilpotentAndArfProduct (12 headline theorems)
#print axioms BaerNilpotentAndArfProduct.baer_hasKAP_iff_all_k
#print axioms BaerNilpotentAndArfProduct.baer_ap3_iff
#print axioms BaerNilpotentAndArfProduct.baer_ap4_iff
#print axioms BaerNilpotentAndArfProduct.oddHeis_isClass2
#print axioms BaerNilpotentAndArfProduct.oddHeis_exponent_p
#print axioms BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec
#print axioms BaerNilpotentAndArfProduct.extraspecial3Minus_nonabelian
#print axioms BaerNilpotentAndArfProduct.extraspecial3Minus_hasKAP_iff_Z9xZ3
#print axioms BaerNilpotentAndArfProduct.extraspecialPlus_z2r_ap4_exact
#print axioms BaerNilpotentAndArfProduct.extraspecialMinus_z2r_ap4_exact
#print axioms BaerNilpotentAndArfProduct.extraspecial_z2r_arf_witt_splitting
#print axioms BaerNilpotentAndArfProduct.extraspecial_z2Prod_cross_slice_singular

-- Link 4: SharpIntervalSaturation (11 headline theorems)
#print axioms SharpIntervalSaturation.interval_sat3_pow4_exact_sqrt
#print axioms SharpIntervalSaturation.cyclic_sat3_pow4_exact_sqrt
#print axioms SharpIntervalSaturation.rComplete_shift_product_interval
#print axioms SharpIntervalSaturation.genS5_valid
#print axioms SharpIntervalSaturation.genS6_valid
#print axioms SharpIntervalSaturation.genS7_valid
#print axioms SharpIntervalSaturation.interval_sat3_sharp_17_36_all_ge_8
#print axioms SharpIntervalSaturation.interval_sat3_N6_exact
#print axioms SharpIntervalSaturation.interval_sat3_global_supremum_exact
#print axioms SharpIntervalSaturation.rComplete_end_rigidity
#print axioms SharpIntervalSaturation.rComplete_no_card_3_5_6_7

-- Cross-Link (1 theorem)
#print axioms oddHeis_baer_lasserre2_crosslink
