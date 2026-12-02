/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokProp516.lean : Unconditional proof of P1 Proposition 5.16 (`Stmt_Prop5_16`):
for every `k ≥ 3` and `1 ≤ N ≤ 2k`,
  r_k(N) = N     if N < k,
           N - 1 if k ≤ N ≤ 2k - 2, or (N = 2k - 1 and k is odd),
           N - 2 if (N = 2k - 1 and k is even), or N = 2k.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokStatements

namespace GrokStmt

open FV142B

private theorem le_extremalNumber_of_apFree {k N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hfree : OAI.APFree (S : Set ℕ) k) :
    S.card ≤ OAI.extremalNumber k N := by
  classical
  unfold OAI.extremalNumber
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfree⟩)

private theorem extremalNumber_le_of_forall {k N B : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → OAI.APFree (S : Set ℕ) k → S.card ≤ B) :
    OAI.extremalNumber k N ≤ B := by
  classical
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact h S hS.1 hS.2

/-- Endpoints of any `k`-term progression contained in `Finset.Icc 1 N` (`k ≥ 1`). -/
private theorem ap_endpoints_in_Icc {k N a d : ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k) (hsub : S ⊆ Finset.Icc 1 N) (hall : ∀ i < k, a + i * d ∈ (S : Set ℕ)) :
    1 ≤ a ∧ a + (k - 1) * d ≤ N := by
  have h0 : a ∈ Finset.Icc 1 N := by
    have := hall 0 (by omega)
    simpa using hsub (Finset.mem_coe.mp this)
  have hlast : a + (k - 1) * d ∈ Finset.Icc 1 N := by
    have := hall (k - 1) (by omega)
    exact hsub (Finset.mem_coe.mp this)
  exact ⟨(Finset.mem_Icc.mp h0).1, (Finset.mem_Icc.mp hlast).2⟩

/-- Any `k`-AP-free subset omits at least one element of any `k`-term block `{a, a+1, …, a+k-1}`. -/
private theorem exists_missing_in_block {k a : ℕ} {S : Finset ℕ}
    (hfree : OAI.APFree (S : Set ℕ) k) :
    ∃ x, a ≤ x ∧ x < a + k ∧ x ∉ S := by
  by_contra h
  push Not at h
  apply hfree
  refine ⟨a, 1, Nat.one_pos, fun i hi => ?_⟩
  have := h (a + i) (by omega) (by omega)
  simpa using this

/-- If `k ≤ N`, every `k`-AP-free subset of `Icc 1 N` has cardinality at most `N - 1`. -/
private theorem card_le_sub_one_of_k_le {k N : ℕ} {S : Finset ℕ}
    (hN : k ≤ N) (hsub : S ⊆ Finset.Icc 1 N) (hfree : OAI.APFree (S : Set ℕ) k) :
    S.card ≤ N - 1 := by
  classical
  obtain ⟨x, hx1, hxk, hxS⟩ := exists_missing_in_block (a := 1) hfree
  have hxIcc : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
  have hsub' : S ⊆ (Finset.Icc 1 N).erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun hyx => hxS (hyx ▸ hy), hsub hy⟩
  calc S.card ≤ ((Finset.Icc 1 N).erase x).card := Finset.card_le_card hsub'
    _ = (Finset.Icc 1 N).card - 1 := Finset.card_erase_of_mem hxIcc
    _ = N - 1 := by simp

/-- Case 1: `N < k` gives `maxCard k N = N`. -/
theorem prop5_16_lt {k N : ℕ} (hk : 2 ≤ k) (hN : N < k) : maxCard k N = N := by
  rw [maxCard_eq_extremalNumber hk]
  apply le_antisymm (extremalNumber_le k N)
  have hfree : OAI.APFree ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) k := by
    rintro ⟨a, d, hd, hall⟩
    obtain ⟨ha, hlast⟩ := ap_endpoints_in_Icc (by omega) Finset.Subset.rfl hall
    have hmul : (k - 1) * 1 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd
    omega
  simpa using le_extremalNumber_of_apFree Finset.Subset.rfl hfree

/-- Case 2: `k ≤ N ≤ 2k - 2` gives `maxCard k N = N - 1`. -/
theorem prop5_16_mid {k N : ℕ} (hk : 3 ≤ k) (hlo : k ≤ N) (hhi : N ≤ 2 * k - 2) :
    maxCard k N = N - 1 := by
  classical
  rw [maxCard_eq_extremalNumber (by omega)]
  apply le_antisymm
  · exact extremalNumber_le_of_forall fun S hsub hfree =>
      card_le_sub_one_of_k_le hlo hsub hfree
  · set S := (Finset.Icc 1 N).erase k
    have hsub : S ⊆ Finset.Icc 1 N := Finset.erase_subset k _
    have hfree : OAI.APFree (S : Set ℕ) k := by
      rintro ⟨a, d, hd, hall⟩
      obtain ⟨ha, hlast⟩ := ap_endpoints_in_Icc (by omega) hsub hall
      have hd1 : d = 1 := by
        by_contra hne
        have hd2 : 2 ≤ d := by omega
        have hmul : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd2
        omega
      subst hd1
      have hmem := hall (k - a) (by omega)
      have heq : a + (k - a) * 1 = k := by omega
      rw [heq] at hmem
      exact (Finset.mem_erase.mp (Finset.mem_coe.mp hmem)).1 rfl
    have hkIcc : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hlo⟩
    have hcard : S.card = N - 1 := by
      rw [Finset.card_erase_of_mem hkIcc]
      simp
    exact hcard ▸ le_extremalNumber_of_apFree hsub hfree

/-- Case 3: `N = 2k - 1` and `k` odd gives `maxCard k (2k - 1) = 2k - 2`. -/
theorem prop5_16_odd {k : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    maxCard k (2 * k - 1) = (2 * k - 1) - 1 := by
  classical
  rw [maxCard_eq_extremalNumber (by omega)]
  apply le_antisymm
  · exact extremalNumber_le_of_forall fun S hsub hfree =>
      card_le_sub_one_of_k_le (by omega) hsub hfree
  · set S := (Finset.Icc 1 (2 * k - 1)).erase k
    have hsub : S ⊆ Finset.Icc 1 (2 * k - 1) := Finset.erase_subset k _
    have hfree : OAI.APFree (S : Set ℕ) k := by
      rintro ⟨a, d, hd, hall⟩
      obtain ⟨ha, hlast⟩ := ap_endpoints_in_Icc (by omega) hsub hall
      have hd_le : d ≤ 2 := by
        by_contra hgt
        have hd3 : 3 ≤ d := by omega
        have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
        omega
      have hd_cases : d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl
      · have hmem := hall (k - a) (by omega)
        have heq : a + (k - a) * 1 = k := by omega
        rw [heq] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_coe.mp hmem)).1 rfl
      · have ha1 : a = 1 := by omega
        subst ha1
        have hmem := hall ((k - 1) / 2) (by omega)
        have heq : 1 + (k - 1) / 2 * 2 = k := by omega
        rw [heq] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_coe.mp hmem)).1 rfl
    have hkIcc : k ∈ Finset.Icc 1 (2 * k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard : S.card = (2 * k - 1) - 1 := by
      rw [Finset.card_erase_of_mem hkIcc]
      simp
    exact hcard ▸ le_extremalNumber_of_apFree hsub hfree

/-- Case 4: `N = 2k - 1` and `k` even gives `maxCard k (2k - 1) = 2k - 3`. -/
theorem prop5_16_even {k : ℕ} (hk : 3 ≤ k) (heven : k % 2 = 0) :
    maxCard k (2 * k - 1) = (2 * k - 1) - 2 := by
  classical
  rw [maxCard_eq_extremalNumber (by omega)]
  apply le_antisymm
  · apply extremalNumber_le_of_forall
    intro S hsub hfree
    by_contra hgt
    have hcard_ge : 2 * k - 2 ≤ S.card := by omega
    have hdiff_le : (Finset.Icc 1 (2 * k - 1) \ S).card ≤ 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      simp only [Nat.card_Icc]
      omega
    obtain ⟨x, hx1, hxk, hxS⟩ := exists_missing_in_block (a := 1) hfree
    have hxIcc : x ∈ Finset.Icc 1 (2 * k - 1) := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    have huniq : ∀ z ∈ Finset.Icc 1 (2 * k - 1), z ≠ x → z ∈ S := by
      intro z hzIcc hzx
      by_contra hzS
      have hpair : ({x, z} : Finset ℕ) ⊆ Finset.Icc 1 (2 * k - 1) \ S := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_sdiff.mpr ⟨hxIcc, hxS⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_sdiff.mpr ⟨hzIcc, hzS⟩
      have h2 : 2 ≤ (Finset.Icc 1 (2 * k - 1) \ S).card := by
        simpa [Finset.card_pair (Ne.symm hzx)] using Finset.card_le_card hpair
      omega
    by_cases hxeq : x = k
    · apply hfree
      refine ⟨1, 2, by decide, fun i hi => ?_⟩
      have hzIcc : 1 + i * 2 ∈ Finset.Icc 1 (2 * k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hne : 1 + i * 2 ≠ x := by omega
      exact Finset.mem_coe.mpr (huniq _ hzIcc hne)
    · apply hfree
      refine ⟨x + 1, 1, Nat.one_pos, fun i hi => ?_⟩
      have hzIcc : x + 1 + i * 1 ∈ Finset.Icc 1 (2 * k - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hne : x + 1 + i * 1 ≠ x := by omega
      exact Finset.mem_coe.mpr (huniq _ hzIcc hne)
  · set S := ((Finset.Icc 1 (2 * k - 1)).erase k).erase 1
    have hsub : S ⊆ Finset.Icc 1 (2 * k - 1) :=
      (Finset.erase_subset 1 _).trans (Finset.erase_subset k _)
    have hfree : OAI.APFree (S : Set ℕ) k := by
      rintro ⟨a, d, hd, hall⟩
      obtain ⟨ha, hlast⟩ := ap_endpoints_in_Icc (by omega) hsub hall
      have hd_le : d ≤ 2 := by
        by_contra hgt
        have hd3 : 3 ≤ d := by omega
        have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
        omega
      have hd_cases : d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl
      · have hmem := hall (k - a) (by omega)
        have heq : a + (k - a) * 1 = k := by omega
        rw [heq] at hmem
        have hmem' := Finset.mem_erase.mp (Finset.mem_coe.mp hmem)
        exact (Finset.mem_erase.mp hmem'.2).1 rfl
      · have ha1 : a = 1 := by omega
        subst ha1
        have hmem := hall 0 (by omega)
        have heq : 1 + 0 * 2 = 1 := by omega
        rw [heq] at hmem
        exact (Finset.mem_erase.mp (Finset.mem_coe.mp hmem)).1 rfl
    have hkIcc : k ∈ Finset.Icc 1 (2 * k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1mem : 1 ∈ (Finset.Icc 1 (2 * k - 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hcard : S.card = (2 * k - 1) - 2 := by
      rw [Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem hkIcc]
      simp only [Nat.card_Icc]
      omega
    exact hcard ▸ le_extremalNumber_of_apFree hsub hfree

/-- Case 5: `N = 2k` gives `maxCard k (2k) = 2k - 2`. -/
theorem prop5_16_two_mul {k : ℕ} (hk : 3 ≤ k) :
    maxCard k (2 * k) = 2 * k - 2 := by
  classical
  rw [maxCard_eq_extremalNumber (by omega)]
  apply le_antisymm
  · apply extremalNumber_le_of_forall
    intro S hsub hfree
    obtain ⟨x, hx1, hxk, hxS⟩ := exists_missing_in_block (a := 1) hfree
    obtain ⟨y, hy1, hyk, hyS⟩ := exists_missing_in_block (a := k + 1) hfree
    have hxy : y ≠ x := by omega
    have hxIcc : x ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.mpr ⟨hx1, by omega⟩
    have hyMem : y ∈ (Finset.Icc 1 (2 * k)).erase x :=
      Finset.mem_erase.mpr ⟨hxy, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hsub' : S ⊆ ((Finset.Icc 1 (2 * k)).erase x).erase y := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun hzy => hyS (hzy ▸ hz),
        Finset.mem_erase.mpr ⟨fun hzx => hxS (hzx ▸ hz), hsub hz⟩⟩
    calc S.card ≤ (((Finset.Icc 1 (2 * k)).erase x).erase y).card := Finset.card_le_card hsub'
      _ = ((Finset.Icc 1 (2 * k)).erase x).card - 1 := Finset.card_erase_of_mem hyMem
      _ = (Finset.Icc 1 (2 * k)).card - 1 - 1 := by rw [Finset.card_erase_of_mem hxIcc]
      _ = 2 * k - 2 := by simp only [Nat.card_Icc]; omega
  · set S := ((Finset.Icc 1 (2 * k)).erase k).erase (k + 1)
    have hsub : S ⊆ Finset.Icc 1 (2 * k) :=
      (Finset.erase_subset (k + 1) _).trans (Finset.erase_subset k _)
    have hnotk : k ∉ S := fun hkS =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp hkS).2).1 rfl
    have hnotk1 : k + 1 ∉ S := fun hkS =>
      (Finset.mem_erase.mp hkS).1 rfl
    have hfree : OAI.APFree (S : Set ℕ) k := by
      rintro ⟨a, d, hd, hall⟩
      obtain ⟨ha, hlast⟩ := ap_endpoints_in_Icc (by omega) hsub hall
      have hd_le : d ≤ 2 := by
        by_contra hgt
        have hd3 : 3 ≤ d := by omega
        have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
        omega
      have hd_cases : d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl
      · by_cases hak : a ≤ k
        · have hmem := hall (k - a) (by omega)
          have heq : a + (k - a) * 1 = k := by omega
          rw [heq] at hmem
          exact hnotk (Finset.mem_coe.mp hmem)
        · have ha_eq : a = k + 1 := by omega
          subst ha_eq
          have hmem := hall 0 (by omega)
          have heq : k + 1 + 0 * 1 = k + 1 := by omega
          rw [heq] at hmem
          exact hnotk1 (Finset.mem_coe.mp hmem)
      · have ha_cases : a = 1 ∨ a = 2 := by omega
        rcases ha_cases with rfl | rfl
        · by_cases hpar : k % 2 = 1
          · have hmem := hall ((k - 1) / 2) (by omega)
            have heq : 1 + (k - 1) / 2 * 2 = k := by omega
            rw [heq] at hmem
            exact hnotk (Finset.mem_coe.mp hmem)
          · have hmem := hall (k / 2) (by omega)
            have heq : 1 + k / 2 * 2 = k + 1 := by omega
            rw [heq] at hmem
            exact hnotk1 (Finset.mem_coe.mp hmem)
        · by_cases hpar : k % 2 = 0
          · have hmem := hall ((k - 2) / 2) (by omega)
            have heq : 2 + (k - 2) / 2 * 2 = k := by omega
            rw [heq] at hmem
            exact hnotk (Finset.mem_coe.mp hmem)
          · have hmem := hall ((k - 1) / 2) (by omega)
            have heq : 2 + (k - 1) / 2 * 2 = k + 1 := by omega
            rw [heq] at hmem
            exact hnotk1 (Finset.mem_coe.mp hmem)
    have hkIcc : k ∈ Finset.Icc 1 (2 * k) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1Mem : k + 1 ∈ (Finset.Icc 1 (2 * k)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hcard : S.card = 2 * k - 2 := by
      rw [Finset.card_erase_of_mem hk1Mem, Finset.card_erase_of_mem hkIcc]
      simp only [Nat.card_Icc]
      omega
    exact hcard ▸ le_extremalNumber_of_apFree hsub hfree

/-- **P1 Proposition 5.16 (unconditional):** exact formula for `r_k(N)` in the opposite regime
`k ≥ 3`, `1 ≤ N ≤ 2k`. -/
theorem prop5_16 : Stmt_Prop5_16 := by
  intro k N hk hN1 hN2
  by_cases hlt : N < k
  · rw [if_pos hlt]
    exact prop5_16_lt (by omega) hlt
  · rw [if_neg hlt]
    by_cases hmid : N ≤ 2 * k - 2
    · rw [if_pos (Or.inl hmid)]
      exact prop5_16_mid hk (by omega) hmid
    · by_cases h2k1 : N = 2 * k - 1
      · subst h2k1
        by_cases hodd : k % 2 = 1
        · rw [if_pos (Or.inr ⟨rfl, hodd⟩)]
          exact prop5_16_odd hk hodd
        · rw [if_neg (by omega)]
          exact prop5_16_even hk (by omega)
      · have h2k : N = 2 * k := by omega
        subst h2k
        rw [if_neg (by omega)]
        exact prop5_16_two_mul hk

end GrokStmt

#print axioms GrokStmt.prop5_16_lt
#print axioms GrokStmt.prop5_16_mid
#print axioms GrokStmt.prop5_16_odd
#print axioms GrokStmt.prop5_16_even
#print axioms GrokStmt.prop5_16_two_mul
#print axioms GrokStmt.prop5_16
