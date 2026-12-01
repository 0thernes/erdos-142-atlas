/-
SPDX-License-Identifier: Apache-2.0
Grok seat, round 5, 30 Nov 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.
P1 Corollary 5.9 from Proposition 5.8: telescoping r_3/r_65 over j = 3..64. Prop 5.8 itself (Raghavan's unrefereed bound) is stated in GrokStatements.lean, not proved.
Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokStatements

open Filter Topology

namespace GrokStmt
open FV142B

theorem one_le_maxCard {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) : 1 ≤ maxCard m N := by
  classical
  rw [maxCard_eq_extremalNumber hm]
  unfold OAI.extremalNumber
  have hmem : ({1} : Finset ℕ) ∈ ((Finset.Icc 1 N).powerset).filter
      (fun S : Finset ℕ ↦ OAI.APFree (S : Set ℕ) m) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨by intro x hx; simp at hx; simp [hx, hN], ?_⟩
    rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp at h0 h1
    omega
  have := Finset.le_sup (f := Finset.card) hmem
  simpa using this

/-- P1 Corollary 5.9 from Proposition 5.8 (telescoping r_3/r_65 = ∏_{j=3}^{64} r_j/r_{j+1}). -/
theorem cor5_9_of_prop5_8 (h : Stmt_Prop5_8) : Stmt_Cor5_9 := by
  classical
  by_contra hne
  unfold Stmt_Cor5_9 at hne
  push Not at hne
  -- hne : ∀ j, 3 ≤ j → j ≤ 64 → ∃ ε > 0, ∀ᶠ N in atTop, ε * maxCard (j+1) N < maxCard j N
  have hc : ∀ j, ∃ ε : ℝ, 0 < ε ∧ (3 ≤ j → j ≤ 64 →
      ∀ᶠ N in atTop, ε * (maxCard (j + 1) N : ℝ) ≤ maxCard j N) := by
    intro j
    by_cases hj : 3 ≤ j ∧ j ≤ 64
    · obtain ⟨ε, hε, hev⟩ := hne j hj.1 hj.2
      refine ⟨ε, hε, fun _ _ => ?_⟩
      exact (not_frequently.mp (by simpa using hev)).mono fun N hN => le_of_lt (not_le.mp hN)
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose c hcpos hcev using hc
  have key : ∀ t, t ≤ 62 → ∀ᶠ N in atTop,
      (∏ i ∈ Finset.range t, c (3 + i)) * (maxCard (3 + t) N : ℝ) ≤ maxCard 3 N := by
    intro t
    induction t with
    | zero => intro _; exact Eventually.of_forall fun N => by simp
    | succ t ih =>
      intro ht
      filter_upwards [ih (by omega), hcev (3 + t) (by omega) (by omega)] with N h1 h2
      have hP : 0 ≤ ∏ i ∈ Finset.range t, c (3 + i) :=
        Finset.prod_nonneg fun i _ => (hcpos _).le
      rw [Finset.prod_range_succ]
      calc (∏ i ∈ Finset.range t, c (3 + i)) * c (3 + t) * (maxCard (3 + (t + 1)) N : ℝ)
          = (∏ i ∈ Finset.range t, c (3 + i)) * (c (3 + t) * maxCard (3 + t + 1) N) := by ring_nf
        _ ≤ (∏ i ∈ Finset.range t, c (3 + i)) * maxCard (3 + t) N := by gcongr
        _ ≤ maxCard 3 N := h1
  set P := ∏ i ∈ Finset.range 62, c (3 + i) with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun i _ => hcpos _
  have hlim := h 65 le_rfl
  have hsmall := (hlim.eventually (gt_mem_nhds (half_pos hPpos)))
  obtain ⟨N, hN1, hN2, hN3⟩ := ((key 62 le_rfl).and (hsmall.and (eventually_ge_atTop 1))).exists
  have hpos : (0 : ℝ) < maxCard 65 N := by exact_mod_cast one_le_maxCard (by norm_num) hN3
  have : P ≤ (maxCard 3 N : ℝ) / maxCard 65 N := by
    rw [le_div_iff₀ hpos]; simpa using hN1
  linarith

/-- The least of t positive adjacent ratios is bounded by the real t-th root
of their telescoping product. -/
theorem adjacent_minimum {N t : ℕ} (hN : 1 ≤ N) (ht : 0 < t) :
    ∃ j : ℕ, 3 ≤ j ∧ j < 3+t ∧
      (∀ k : ℕ, 3 ≤ k → k < 3+t →
        (maxCard j N : ℝ) / maxCard (j+1) N ≤
          (maxCard k N : ℝ) / maxCard (k+1) N) ∧
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        ((maxCard 3 N : ℝ) / maxCard (3+t) N) ^ (1 / t : ℝ) := by
  classical
  let r (j : ℕ) : ℝ := maxCard j N
  let adj (j : ℕ) : ℝ := r j / r (j+1)
  have pos (j : ℕ) (hj : 2 ≤ j) : 0 < r j := by
    change 0 < (maxCard j N : ℝ)
    exact_mod_cast (show 0 < maxCard j N from one_le_maxCard hj hN)
  have telescope (t : ℕ) :
      (∏ i ∈ Finset.range t, adj (3+i)) * r (3+t) = r 3 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, mul_assoc]
      change (∏ i ∈ Finset.range t, adj (3+i)) *
        ((r (3+t) / r (3+t+1)) * r (3+t+1)) = r 3
      rwa [div_mul_cancel₀ _ (pos _ (by omega)).ne']
  obtain ⟨i, hi, least⟩ := (Finset.range t).exists_min_image
    (fun i => adj (3+i)) (Finset.nonempty_range_iff.mpr (by omega))
  have hi' := Finset.mem_range.mp hi
  refine ⟨3+i, by omega, by omega, ?_, ?_⟩
  · intro k hk hk'
    have index : 3 + (k-3) = k := by omega
    simpa only [index] using least (k-3) (Finset.mem_range.mpr (by omega))
  · change adj (3+i) ≤ (r 3 / r (3+t)) ^ (1 / t : ℝ)
    have leftNonneg : 0 ≤ adj (3+i) := div_nonneg (pos _ (by omega)).le (pos _ (by omega)).le
    have rightNonneg := div_nonneg (pos 3 (by decide)).le (pos (3+t) (by omega)).le
    rw [one_div, Real.le_rpow_inv_iff_of_pos leftNonneg rightNonneg (by exact_mod_cast ht)]
    calc
      adj (3+i) ^ (t : ℝ) = adj (3+i) ^ t := Real.rpow_natCast _ t
      _ = ∏ _ ∈ Finset.range t, adj (3+i) := by simp
      _ ≤ ∏ k ∈ Finset.range t, adj (3+k) :=
        Finset.prod_le_prod (fun _ _ => leftNonneg) least
      _ = r 3 / r (3+t) := (eq_div_iff (pos (3+t) (by omega)).ne').mpr (telescope t)

/-- Quantitative P1 Corollary 5.9. At every positive interval length, some
minimizing adjacent ratio among the 62 with indices 3 through 64 is at most
the real 62nd root of the endpoint ratio. The minimizing index may depend on N. -/
theorem cor5_9_pointwise {N : ℕ} (hN : 1 ≤ N) :
    ∃ j : ℕ, 3 ≤ j ∧ j ≤ 64 ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ 64 →
        (maxCard j N : ℝ) / maxCard (j+1) N ≤
          (maxCard k N : ℝ) / maxCard (k+1) N) ∧
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        ((maxCard 3 N : ℝ) / maxCard 65 N) ^ (1 / 62 : ℝ) := by
  obtain ⟨j, hj, hj', hmin, hbound⟩ := adjacent_minimum (t := 62) hN (by decide)
  exact ⟨j, hj, by omega, fun k hk hk' => hmin k hk (by omega), hbound⟩

#print axioms cor5_9_pointwise

end GrokStmt
