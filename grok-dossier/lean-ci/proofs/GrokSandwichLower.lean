/-
SPDX-License-Identifier: Apache-2.0
Grok seat, round 5, 30 Nov 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.
P1 Theorem 5.3, lower half (periodic block construction), and the full sandwich `thm5_3 : Stmt_Thm5_3`.
Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokStatements

open Filter Topology

namespace GrokStmt
open FV142B

/-- An extremal 3-AP-free subset of {1,…,n} in the `OAI` sense exists. -/
theorem exists_extremal (n : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    OAI.APFree (A : Set ℕ) 3 ∧ A.card = OAI.extremalNumber 3 n := by
  classical
  have hne : (((Finset.Icc 1 n).powerset).filter fun S : Finset ℕ ↦ OAI.APFree (S : Set ℕ) 3).Nonempty :=
    ⟨∅, by simp [OAI.APFree, OAI.HasAP]; exact fun _ _ => ⟨0, by norm_num⟩⟩
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  refine ⟨A, hA.1, hA.2, ?_⟩
  unfold OAI.extremalNumber
  convert he.symm

/-- t copies of S0 ⊆ {0,…,n-1}, the j-th shifted by j·L. -/
def blocks (S0 : Finset ℕ) (L t : ℕ) : Finset ℕ :=
  (Finset.range t ×ˢ S0).image (fun p => L * p.1 + p.2)

theorem mem_blocks {S0 : Finset ℕ} {L t x : ℕ} :
    x ∈ blocks S0 L t ↔ ∃ j < t, ∃ s ∈ S0, x = L * j + s := by
  simp only [blocks, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, s, ⟨hj, hs⟩, rfl⟩; exact ⟨j, hj, s, hs, rfl⟩
  · rintro ⟨j, hj, s, hs, rfl⟩; exact ⟨j, s, ⟨hj, hs⟩, rfl⟩

theorem card_blocks {S0 : Finset ℕ} {n L t : ℕ} (hS : S0 ⊆ Finset.range n) (hnL : n ≤ L) :
    (blocks S0 L t).card = t * S0.card := by
  rw [blocks, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨j, s⟩ hp ⟨j', s'⟩ hq h
  simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio, Finset.mem_coe] at hp hq h
  have hs : s < L := lt_of_lt_of_le (Finset.mem_range.mp (hS hp.2)) hnL
  have hs' : s' < L := lt_of_lt_of_le (Finset.mem_range.mp (hS hq.2)) hnL
  have hL : 0 < L := by omega
  have h1 : (L * j + s) / L = j := by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hs, add_zero]
  have h2 : (L * j' + s') / L = j' := by rw [Nat.mul_add_div hL, Nat.div_eq_of_lt hs', add_zero]
  have hj : j = j' := by rw [← h1, ← h2, h]
  subst hj
  simp only [Prod.mk.injEq, true_and]
  omega

theorem blocks_subset {S0 : Finset ℕ} {n L t : ℕ} (hS : S0 ⊆ Finset.range n) (hnL : n ≤ L) :
    blocks S0 L t ⊆ Finset.range (L * t) := by
  intro x hx
  obtain ⟨j, hj, s, hs, rfl⟩ := mem_blocks.mp hx
  have := Finset.mem_range.mp (hS hs)
  have h3 : L * (j + 1) ≤ L * t := Nat.mul_le_mul_left L hj
  rw [Finset.mem_range]; rw [Nat.mul_succ] at h3; omega

/-- Two elements of `blocks S0 (n+D) t` at distance between 1 and D lie in the same block. -/
theorem same_block {n D j j' s s' d : ℕ} (hs : s < n) (hs' : s' < n)
    (hd : d ≤ D) (h : (n + D) * j + s + d = (n + D) * j' + s') : j = j' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · have : (n + D) * (j + 1) ≤ (n + D) * j' := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_succ] at this; omega
  · exact heq
  · have : (n + D) * (j' + 1) ≤ (n + D) * j := Nat.mul_le_mul_left _ hgt
    rw [Nat.mul_succ] at this; omega

theorem blocks_free {S0 : Finset ℕ} {n D t : ℕ} (hS : S0 ⊆ Finset.range n)
    (hfree : ∀ a d : ℕ, 0 < d → ¬ ∀ i < 3, a + i * d ∈ S0) : BDFree 3 D (blocks S0 (n + D) t) := by
  intro a d h1 h2 hall
  obtain ⟨j0, -, s0, hs0, e0⟩ := mem_blocks.mp (hall 0 (by norm_num))
  obtain ⟨j1, -, s1, hs1, e1⟩ := mem_blocks.mp (hall 1 (by norm_num))
  obtain ⟨j2, -, s2, hs2, e2⟩ := mem_blocks.mp (hall 2 (by norm_num))
  have r0 := Finset.mem_range.mp (hS hs0); have r1 := Finset.mem_range.mp (hS hs1)
  have r2 := Finset.mem_range.mp (hS hs2)
  have ja : j0 = j1 := same_block r0 r1 h2 (by omega)
  have jb : j1 = j2 := same_block r1 r2 h2 (by omega)
  subst ja; subst jb
  apply hfree s0 d h1
  intro i hi
  interval_cases i
  · simpa using hs0
  · have : s0 + 1 * d = s1 := by omega
    rw [this]; exact hs1
  · have : s0 + 2 * d = s2 := by omega
    rw [this]; exact hs2

/-- P1 Theorem 5.3, lower half: r_3(n)/(n+D) ≤ β_3(D) for every n, when D ≥ 1. -/
theorem sandwich_lower {D : ℕ} (hD : 1 ≤ D) (n : ℕ) :
    (maxCard 3 n : ℝ) / (n + D) ≤ beta 3 D := by
  classical
  obtain ⟨A, hA, hfreeA, hcard⟩ := exists_extremal n
  rw [maxCard_eq_extremalNumber (by norm_num), ← hcard]
  set S0 := A.image (· - 1) with hS0
  have hinj : Set.InjOn (· - 1) (A : Set ℕ) := by
    intro x hx y hy hxy
    have := Finset.mem_Icc.mp (hA hx); have := Finset.mem_Icc.mp (hA hy)
    simp only at hxy; omega
  have hcard0 : S0.card = A.card := Finset.card_image_of_injOn hinj
  have hsub : S0 ⊆ Finset.range n := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_Icc.mp (hA hx); exact Finset.mem_range.mpr (by omega)
  have hfree0 : ∀ a d : ℕ, 0 < d → ¬ ∀ i < 3, a + i * d ∈ S0 := by
    intro a d hd hall
    apply hfreeA
    refine ⟨a + 1, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hall i hi)
    have := Finset.mem_Icc.mp (hA hx)
    have : a + 1 + i * d = x := by omega
    rw [this]; exact hx
  set L := n + D with hL
  have hLpos : (0 : ℝ) < L := by positivity
  have key : ∀ t : ℕ, t * A.card ≤ f 3 D (L * t) := by
    intro t
    apply le_csSup (f_bdd 3 D (L * t))
    refine ⟨blocks S0 L t, blocks_subset hsub (by omega), blocks_free hsub hfree0, ?_⟩
    rw [card_blocks hsub (by omega), hcard0]
  have ht : Tendsto (fun t : ℕ => (f 3 D (L * t) : ℝ) / ((L * t : ℕ) : ℝ)) atTop (𝓝 (beta 3 D)) :=
    (tendsto_beta 3 D).comp (tendsto_id.const_mul_atTop' (by omega : 0 < L))
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with t ht1
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hk : ((t * A.card : ℕ) : ℝ) ≤ f 3 D (L * t) := by exact_mod_cast key t
  push_cast at hk ⊢
  have hLc : (L : ℝ) = n + D := by rw [hL]; push_cast; ring
  rw [hLc]
  have hnD : (0 : ℝ) ≤ n + D := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hk hnD]

/-- P1 Theorem 5.3 (sandwich), proved in full. -/
theorem thm5_3 : Stmt_Thm5_3 := fun _ hD =>
  ⟨fun n => sandwich_lower hD n, fun _ hm1 hm => sandwich_upper hm1 hm⟩

end GrokStmt
