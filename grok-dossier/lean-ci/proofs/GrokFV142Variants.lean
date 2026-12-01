/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2026-11-30 PT. AI-assisted; machine-checked by the Lean kernel, not peer-reviewed.

GrokFV142Variants.lean : sorry-free proof of `FV142V.three_noPowerLaw`, proposed for
erdos142-opus-computation/lean_drafts/FV142Variants.lean (owner: FV / opus lane; NOT edited here).

Ingredients: the bridge between Mathlib's `rothNumberNat` (3AP-free subsets of {0,…,N-1}) and the
OpenAI/formal-conjectures `r_3(N)` on {1,…,N}:
    rothNumberNat N ≤ r_3(N) ≤ rothNumberNat (N+1),
then Mathlib's Roth theorem `rothNumberNat_isLittleO_id` (excludes α ≥ 1) and Behrend's bound
`Behrend.roth_lower_bound` (excludes α < 1).
-/
import Mathlib
import FV142BridgeB
import FV142Variants

open Filter Topology Asymptotics

namespace GrokFV

open FV142B

theorem threeAPFree_of_apFree {S : Finset ℕ} (h : OAI.APFree (S : Set ℕ) 3) :
    ThreeAPFree (S : Set ℕ) := by
  intro a ha b hb c hc habc
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply h
    refine ⟨a, b - a, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using ha
    · have e : a + 1 * (b - a) = b := by omega
      rw [e]; exact hb
    · have e : a + 2 * (b - a) = c := by omega
      rw [e]; exact hc
  · apply h
    refine ⟨c, a - b, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using hc
    · have e : c + 1 * (a - b) = b := by omega
      rw [e]; exact hb
    · have e : c + 2 * (a - b) = a := by omega
      rw [e]; exact ha

theorem extremalNumber_three_le (N : ℕ) : OAI.extremalNumber 3 N ≤ rothNumberNat (N + 1) := by
  classical
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ThreeAPFree.le_rothNumberNat S (threeAPFree_of_apFree hS.2)
    (fun x hx => by have := Finset.mem_Icc.mp (hS.1 hx); omega) rfl

theorem le_extremalNumber_three (N : ℕ) : rothNumberNat N ≤ OAI.extremalNumber 3 N := by
  classical
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun x y h => by simpa using h
  rw [← hcard, ← Finset.card_image_of_injective t hinj]
  unfold OAI.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rintro ⟨a, d, hd, hall⟩
    have mem : ∀ i < 3, a + i * d - 1 ∈ t ∧ 1 ≤ a + i * d := by
      intro i hi
      have h := hall i hi
      rw [Finset.coe_image] at h
      obtain ⟨y, hy, hya⟩ := h
      simp only at hya
      refine ⟨?_, by omega⟩
      rw [← hya]
      simpa using hy
    obtain ⟨h0, h0'⟩ := mem 0 (by norm_num)
    obtain ⟨h1, h1'⟩ := mem 1 (by norm_num)
    obtain ⟨h2, h2'⟩ := mem 2 (by norm_num)
    have := hfree (Finset.mem_coe.mpr h0) (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
      (by omega)
    omega

theorem maxCard_three_isLittleO :
    (fun N => (maxCard 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have h1 : (fun N : ℕ => (rothNumberNat (N + 1) : ℝ)) =o[atTop]
      (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) :=
    rothNumberNat_isLittleO_id.comp_tendsto (tendsto_add_atTop_nat 1)
  have h2 : (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) =O[atTop] (fun N : ℕ => (N : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    linarith
  refine IsBigO.trans_isLittleO ?_ (h1.trans_isBigO h2)
  refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  rw [maxCard_eq_extremalNumber (by norm_num)]
  exact_mod_cast extremalNumber_three_le N

theorem behrend_maxCard_three (N : ℕ) :
    (N : ℝ) * Real.exp (-4 * √(Real.log N)) ≤ maxCard 3 N := by
  rw [maxCard_eq_extremalNumber (by norm_num)]
  exact Behrend.roth_lower_bound.trans (by exact_mod_cast le_extremalNumber_three N)

/-- Sorry-free proof of `FV142V.three_noPowerLaw`. -/
theorem three_noPowerLaw : FV142V.NoPowerLaw 3 := by
  intro c α hc hequiv
  have hO := hequiv.isBigO
  have hO' := hequiv.isBigO_symm
  rcases le_or_gt 1 α with hα | hα
  · have hlo := hO'.trans_isLittleO maxCard_three_isLittleO
    have hb := hlo.bound (half_pos hc)
    obtain ⟨N, hbN, hN1⟩ := (hb.and (eventually_ge_atTop 1)).exists
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpow : (N : ℝ) ≤ (N : ℝ) ^ α := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hα
    have hpos : 0 < c * (N : ℝ) ^ α := mul_pos hc (Real.rpow_pos_of_pos (by linarith) α)
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (by positivity)] at hbN
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le]
  · obtain ⟨C, hC, hCw⟩ := hO.exists_pos
    have hb := hCw.bound
    have hKpos : 0 < C * c := mul_pos hC hc
    have h1a : 0 < 1 - α := by linarith
    set S0 : ℝ := (5 + |Real.log (C * c)|) / (1 - α) + 1 with hS0
    have hlog : ∀ᶠ N : ℕ in atTop, S0 ^ 2 ≤ Real.log N :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
    obtain ⟨N, hbN, hlN, hN2⟩ := (hb.and (hlog.and (eventually_ge_atTop 2))).exists
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpos : 0 < c * (N : ℝ) ^ α := mul_pos hc (Real.rpow_pos_of_pos hNpos α)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos.le] at hbN
    have hle : (N : ℝ) * Real.exp (-4 * √(Real.log N)) ≤ (C * c) * (N : ℝ) ^ α := by
      calc _ ≤ _ := behrend_maxCard_three N
        _ ≤ C * (c * (N : ℝ) ^ α) := hbN
        _ = (C * c) * (N : ℝ) ^ α := by ring
    have hlog2 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hNpos α).ne', Real.log_rpow hNpos] at hlog2
    have hS0one : 1 ≤ S0 := by
      have : 0 ≤ (5 + |Real.log (C * c)|) / (1 - α) := div_nonneg (by positivity) h1a.le
      linarith
    have hL0 : 0 ≤ Real.log N := le_trans (by positivity) hlN
    have hsL : √(Real.log N) ^ 2 = Real.log N := Real.sq_sqrt hL0
    have hs : S0 ≤ √(Real.log N) := by
      rw [show S0 = √(S0 ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt hlN
    have hmul : (1 - α) * S0 = 5 + |Real.log (C * c)| + (1 - α) := by
      rw [hS0]
      field_simp
    have hkey : 5 + |Real.log (C * c)| ≤ (1 - α) * √(Real.log N) := by
      nlinarith [mul_le_mul_of_nonneg_left hs h1a.le]
    have habs := le_abs_self (Real.log (C * c))
    have hsq := mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg (Real.log N))
    have hsq' : √(Real.log N) * ((1 - α) * √(Real.log N)) = (1 - α) * Real.log N := by
      calc √(Real.log N) * ((1 - α) * √(Real.log N)) = (1 - α) * √(Real.log N) ^ 2 := by ring
        _ = (1 - α) * Real.log N := by rw [hsL]
    have hprod := mul_nonneg (show 0 ≤ √(Real.log N) - 1 by linarith) (abs_nonneg (Real.log (C * c)))
    nlinarith [hsq, hsq', hprod, habs, hlog2]

end GrokFV

#print axioms GrokFV.maxCard_three_isLittleO
#print axioms GrokFV.behrend_maxCard_three
#print axioms GrokFV.three_noPowerLaw
