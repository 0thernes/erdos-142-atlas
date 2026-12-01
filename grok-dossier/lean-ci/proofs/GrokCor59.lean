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

end GrokStmt
