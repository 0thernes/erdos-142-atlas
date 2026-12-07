-- SPDX-License-Identifier: Apache-2.0
import Challenge
import LasserreCriticalDiagonalAllR
import Lasserre2AllPrimesCapSet
import BaerNilpotentAndArfProduct
import SharpIntervalSaturation

/-!
# Palomar Solution Module (`lean/palomar_critical_diagonal_v23/Solution.lean`)

Proves ALL zero-import `Challenge.lean` targets AND exports the complete 4-Link `CD26` theorems
from `LasserreCriticalDiagonalAllR`, `Lasserre2AllPrimesCapSet`, `BaerNilpotentAndArfProduct`,
and `SharpIntervalSaturation` with zero `sorry`, zero `admit`, and strictly standard axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalDiagonalV23

private theorem maximal3AP_bridge {N : Nat} {S : List Nat}
    (h : PrimeBaseSaturation.IsMaximalAPFree 3 N S) : IsMaximal3AP N S := by
  refine ⟨h.1.1, h.1.2.1, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc heq
    apply h.1.2.2 a (b - a) (by omega)
    intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · simpa using ha
    · have : a + 1 * (b - a) = b := by omega
      rw [this]; exact hb
    · have : a + 2 * (b - a) = c := by omega
      rw [this]; exact hc
  · intro x hx hnx
    rcases h.2 x hx hnx with ⟨a0, d, hd, hterms⟩
    have ht0 := hterms 0 (by decide)
    have ht1 := hterms 1 (by decide)
    have ht2 := hterms 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, List.mem_cons] at ht0 ht1 ht2
    rcases ht0 with rfl | h0S
    · rcases ht1 with h1x | h1S
      · omega
      · rcases ht2 with h2x | h2S
        · omega
        · exact ⟨a0 + d, h1S, a0 + 2 * d, h2S, by omega, Or.inl (by omega)⟩
    · rcases ht1 with h1x | h1S
      · rcases ht2 with h2x | h2S
        · omega
        · exact ⟨a0, h0S, a0 + 2 * d, h2S, by omega, Or.inr (Or.inl (by omega))⟩
      · rcases ht2 with h2x | h2S
        · exact ⟨a0, h0S, a0 + d, h1S, by omega, Or.inr (Or.inr (by omega))⟩
        · exfalso
          apply h.1.2.2 a0 d hd
          intro i hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl
          · simpa using h0S
          · simpa using h1S
          · exact h2S

private theorem maximal3AP_bridge_rev {N : Nat} {S : List Nat}
    (h : IsMaximal3AP N S) : PrimeBaseSaturation.IsMaximalAPFree 3 N S := by
  refine ⟨⟨h.1, h.2.1, ?_⟩, ?_⟩
  · intro a d hd hall
    have h0 : a ∈ S := by simpa using hall 0 (by decide)
    have h1 : a + d ∈ S := by simpa using hall 1 (by decide)
    have h2 : a + 2 * d ∈ S := hall 2 (by decide)
    exact h.2.2.1 a h0 (a + d) h1 (a + 2 * d) h2 (by omega) (by omega) (by omega)
  · intro x hx hnx
    rcases h.2.2.2 x hx hnx with ⟨a, ha, b, hb, hab, hform⟩
    rcases hform with h1 | h2 | h3
    · refine ⟨x, a - x, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simp
      · have : x + 1 * (a - x) = a := by omega
        rw [this]; exact List.mem_cons_of_mem x ha
      · have : x + 2 * (a - x) = b := by omega
        rw [this]; exact List.mem_cons_of_mem x hb
    · refine ⟨a, x - a, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using List.mem_cons_of_mem x ha
      · have : a + 1 * (x - a) = x := by omega
        rw [this]; exact List.mem_cons_self ..
      · have : a + 2 * (x - a) = b := by omega
        rw [this]; exact List.mem_cons_of_mem x hb
    · refine ⟨a, b - a, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using List.mem_cons_of_mem x ha
      · have : a + 1 * (b - a) = b := by omega
        rw [this]; exact List.mem_cons_of_mem x hb
      · have : a + 2 * (b - a) = x := by omega
        rw [this]; exact List.mem_cons_self ..

/-- Link 1 Master Theorem: Universal Critical-Diagonal All-`r ≥ 3` Lasserre Linear Blindness. -/
theorem solve_link1_master {N r Δ2 Δpt : Nat}
    (H : LasserreCriticalDiagonalAllR.BoundedHypergraph N r Δ2 Δpt) :
    let m := LasserreCriticalDiagonalAllR.BoundedHypergraph.mParam r Δ2 Δpt
    let D := (m - 1) * m ^ (2 * r)
    let μ := H.muCrit m
    LasserreCriticalDiagonalAllR.FeasibleLr N r H.isEdge D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * LasserreCriticalDiagonalAllR.sumObjLr N μ = (N : Int) * D :=
  H.lasserre_critical_diagonal_all_r

/-- Link 1 Corollary A: All-Order Critical-Diagonal Lasserre Barrier on `H_{r+1}(N)` (`∀ r ≥ 3, ∀ N`). -/
theorem solve_link1_Hkp1_all_r (N r : Nat) (hr : 3 ≤ r) :
    let H := LasserreCriticalDiagonalAllR.apHypergraph N r hr
    let m := LasserreCriticalDiagonalAllR.BoundedHypergraph.mParam r ((r + 1) * (r + 1)) 1
    let D := (m - 1) * m ^ (2 * r)
    let μ := H.muCrit m
    LasserreCriticalDiagonalAllR.FeasibleLr N r (LasserreCriticalDiagonalAllR.isAPEdge N r) D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * LasserreCriticalDiagonalAllR.sumObjLr N μ = (N : Int) * D :=
  LasserreCriticalDiagonalAllR.lasserre_Hkp1_critical_diagonal_all_r N r hr

/-- Link 1 Corollary B: Degree-6 Critical-Diagonal Barrier on `Lines(F_4^n)` (`∀ n : Nat`, incl. `AG(2,4)`). -/
theorem solve_link1_linesF4_all_n (n : Nat) :
    let H := LasserreCriticalDiagonalAllR.linesF4Hypergraph n
    let m := LasserreCriticalDiagonalAllR.BoundedHypergraph.mParam 3 1 0
    let D := (m - 1) * m ^ 6
    let μ := H.muCrit m
    LasserreCriticalDiagonalAllR.FeasibleLr (4 ^ n) 3 (LasserreCriticalDiagonalAllR.isLineF4 n) D μ ∧
    (∀ S, 0 ≤ μ S) ∧
    m * LasserreCriticalDiagonalAllR.sumObjLr (4 ^ n) μ = ((4 ^ n : Nat) : Int) * D :=
  LasserreCriticalDiagonalAllR.lasserre_linesF4_all_n n

/-- Link 2 Master Theorem: Universal All-Primes `p ≥ 5` Degree-4 SoS Cap-Set Exponential Gap. -/
theorem solve_link2_capset_all_primes_ge_5
    (p n cap : Nat) (hodd : p % 2 = 1) (h3 : p % 3 ≠ 0) (h5 : p = 5 ∨ p % 5 ≠ 0)
    (hn : 33 ≤ n) (heg : 10000 ^ n * cap ≤ 3 * (8924 * p) ^ n) :
    let G := Lasserre2AllPrimesCapSet.vecModAbelian6 p n hodd h3
    G.FeasibleL2Group 456976 G.muGrp ∧
    (cap : Int) * 456976 < Lasserre2Cert.sumObj (p ^ n) G.muGrp ∧
    (cap : Int) * ((10000 ^ n : Nat) : Int) * 456976 ≤
      39 * ((8924 ^ n : Nat) : Int) * Lasserre2Cert.sumObj (p ^ n) G.muGrp :=
  Lasserre2AllPrimesCapSet.capset_all_primes_ge_5_exponential_gap p n cap hodd h3 h5 hn heg

theorem solve_link2_exp_sep : Target_CapSet_AllPrimes_ExpSep :=
  Lasserre2AllPrimesCapSet.exp_separation_39_8924_all_ge_33

/-- Link 3 Master Theorem: All-`k` Odd Heisenberg Baer Isomorphism & Sharp `p = 2` Arf–Witt Splitting. -/
theorem solve_link3_oddHeis_baer (h d k : Nat) (S : Fin ((2 * h + 1) ^ (2 * d + 1)) → Bool) :
    BaerNilpotentAndArfProduct.HasKAP k
      (BaerNilpotentAndArfProduct.oddHeisGroup (2 * h + 1) d (by omega)) S ↔
    BaerNilpotentAndArfProduct.HasKAP k
      (BaerNilpotentAndArfProduct.vecModGroup (2 * h + 1) (2 * d + 1) (by omega))
      (fun y => S ((BaerNilpotentAndArfProduct.oddHeis_baer_iso_vec h d).invFun y)) :=
  BaerNilpotentAndArfProduct.oddHeis_hasKAP_iff_vec h d k S

theorem solve_link3_arf_witt_splitting (d r : Nat) (hd : 1 ≤ d) :
    (BaerNilpotentAndArfProduct.iterZ2Prod r (Extraspecial3APEscape.extraspecialPlus d)).ExactMax
      (2 ^ r * (2 ^ (2 * d) + 2 ^ d)) ∧
    (BaerNilpotentAndArfProduct.iterZ2Prod r (Extraspecial3APEscape.extraspecialMinus d)).ExactMax
      (2 ^ r * (2 ^ (2 * d) + 2 ^ (d - 1))) ∧
    2 ^ r * (2 ^ (2 * d) + 2 ^ d) - 2 ^ r * (2 ^ (2 * d) + 2 ^ (d - 1)) = 2 ^ (r + d - 1) :=
  ⟨BaerNilpotentAndArfProduct.extraspecialPlus_z2r_ap4_exact d r hd,
   BaerNilpotentAndArfProduct.extraspecialMinus_z2r_ap4_exact d r hd,
   BaerNilpotentAndArfProduct.extraspecial_z2r_arf_witt_splitting d r hd⟩

/-- Link 4 Solutions: Exact `4^n`, Sharp `17/36`, and Exact Global Supremum `8/3` (`N = 6`). -/
theorem solve_link4_pow4_exact : Target_Sat3_Pow4_Exact := by
  intro n
  rcases SharpIntervalSaturation.interval_sat3_pow4_exact_sqrt n with ⟨S, hM, hL⟩
  exact ⟨S, maximal3AP_bridge hM, hL⟩

theorem solve_link4_sharp_17_36 : Target_Sat3_Sharp_17_36 := by
  intro N hN
  rcases SharpIntervalSaturation.interval_sat3_sharp_17_36_all_ge_8 N hN with ⟨S, hM, hB⟩
  rw [Nat.pow_two, ← Nat.mul_assoc] at hB
  exact ⟨S, maximal3AP_bridge hM, hB⟩

theorem solve_link4_global_supremum : Target_Sat3_Global_Supremum := by
  have h6 := SharpIntervalSaturation.interval_sat3_N6_exact
  have hsup := SharpIntervalSaturation.interval_sat3_global_supremum_exact
  refine ⟨?_, ?_, ?_⟩
  · rcases h6.1 with ⟨S, hM, hL⟩; exact ⟨S, maximal3AP_bridge hM, hL⟩
  · intro S hM; exact h6.2 S (maximal3AP_bridge_rev hM)
  · intro N hN
    by_cases h6eq : N = 6
    · subst h6eq
      rcases h6.1 with ⟨S, hM, hL⟩
      exact ⟨S, maximal3AP_bridge hM, by rw [hL]; decide, fun hne => False.elim (hne rfl)⟩
    · rcases hsup.2.1 N hN h6eq with ⟨S, hM, hlt⟩
      rw [Nat.pow_two, ← Nat.mul_assoc] at hlt
      exact ⟨S, maximal3AP_bridge hM, Nat.le_of_lt hlt, fun _ => hlt⟩

end PalomarCriticalDiagonalV23
