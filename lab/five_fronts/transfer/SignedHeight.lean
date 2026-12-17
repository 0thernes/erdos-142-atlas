-- SPDX-License-Identifier: Apache-2.0
import RowMemoryBehrend.Defs

/-! A finite ordered list of row energies can be converted to one lattice-block
height. Application to the corrected signed-memory tower is in the paper.
The compact exception sets and the profile estimates for that application
are analytic input, not postulates or theorems of this file. -/

open MeasureTheory Set RowMemoryBehrend

namespace SignedHeight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Triple (n : ℕ) := Vec n × Vec n × Vec n

def gap (w : Vec n → Vec n) (t : Triple n) (i : Fin n) : ℝ :=
  2 * (w t.1 i)^2 + 2 * (w t.2.2 i)^2 - 4 * (w t.2.1 i)^2

def energy (w : Vec n → Vec n) (k : Fin n) (t : Triple n) : ℝ :=
  ∑ i : Fin n, if i ≤ k then gap w t i else 0

def dist2 (c : ℕ) (x z : Vec n) (i : Fin n) : ℝ :=
  ((c : ℝ) * (x i - z i) - round ((c : ℝ) * (x i - z i)))^2

theorem compact_gap (w : Vec n → Vec n) (E : Fin n → Set (Triple n))
    (hc : ∀ k, IsCompact (E k)) (he : ∀ k, ContinuousOn (energy w k) (E k))
    (hp : ∀ k, ∀ t ∈ E k, 0 < energy w k t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k, ∀ t ∈ E k, δ ≤ energy w k t := by
  have h : ∀ s : Finset (Fin n), ∃ δ : ℝ, 0 < δ ∧
      ∀ k ∈ s, ∀ t ∈ E k, δ ≤ energy w k t := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert k s _ ih =>
      obtain ⟨a, ha, hs⟩ := ih
      by_cases hn : (E k).Nonempty
      · obtain ⟨u, hu, hu'⟩ := (hc k).exists_isMinOn hn (he k)
        refine ⟨min a (energy w k u), lt_min ha (hp k u hu), ?_⟩
        intro j hj t ht
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact (min_le_right _ _).trans (hu' ht)
        · exact (min_le_left _ _).trans (hs j h t ht)
      · refine ⟨a, ha, ?_⟩
        intro j hj t ht
        rcases Finset.mem_insert.mp hj with rfl|h
        · exact False.elim (hn ⟨t, ht⟩)
        · exact hs j h t ht
  simpa using h Finset.univ

def wt (a : ℝ) (k : Fin n) : ℝ := a ^ (n - k.val)

theorem ordered_bound {a δ : ℝ} (ha : 1 ≤ a)
    (hbig : 5 * (n : ℝ) ≤ a * δ) (k : Fin n) (D : Fin n → ℝ)
    (hlo : ∀ i, -4 ≤ D i) (hn : ∀ i ≤ k, 0 ≤ D i)
    (hs : δ ≤ ∑ i, if i ≤ k then D i else 0) :
    (n : ℝ) ≤ ∑ i, wt a i * D i := by
  let b := a ^ (n - k.val - 1)
  have hb : 1 ≤ b := one_le_pow₀ ha
  have hb0 : 0 ≤ b := by linarith
  have he : a * b = wt a k := by
    unfold wt
    conv => rhs; rw [show n - k.val = n - k.val - 1 + 1 by omega]
    exact (pow_succ' a _).symm
  have hpoint : ∀ i, wt a k * (if i ≤ k then D i else 0) - b * 4 ≤ wt a i * D i := by
    intro i
    by_cases h : i ≤ k
    · rw [ite_eq_left h]
      have h' : wt a k ≤ wt a i := pow_le_pow_right₀ ha (Nat.sub_le_sub_left h n)
      exact le_trans (sub_le_self _ (by positivity)) (mul_le_mul_of_nonneg_right h' (hn i h))
    · rw [ite_eq_right h, mul_zero, zero_sub]
      have hi : wt a i ≤ b := pow_le_pow_right₀ ha (by omega)
      have hi0 : 0 ≤ wt a i := le_trans zero_le_one (one_le_pow₀ ha)
      have := mul_le_mul_of_nonneg_left (hlo i) hi0
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ wt a k from
    le_trans zero_le_one (one_le_pow₀ ha))
  rw [← he] at hsum h1
  have h2 := mul_le_mul_of_nonneg_left hbig hb0
  have h3 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- A sufficient condition for a lattice block, phrased in terms of individual
rows and the first exceptional row of each modular progression. -/
theorem compact_row_block {T : Set (Vec n)} (w : Vec n → Vec n) (c : ℕ)
    (hT : T ⊆ Set.pi univ (fun _ => Ico (0:ℝ) 1)) (hm : MeasurableSet T)
    (hw : Measurable w) (hw1 : ∀ x ∈ T, ∀ i, |w x i| ≤ 1)
    (E : Fin n → Set (Triple n)) (hc : ∀ k, IsCompact (E k))
    (he : ∀ k, ContinuousOn (energy w k) (E k))
    (hp : ∀ k, ∀ t ∈ E k, 0 < energy w k t)
    (hrows : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, (∀ i, ∃ m : ℤ, x i + z i - 2*y i = m) →
      (∀ i, dist2 c x z i ≤ (c:ℝ)^2 * gap w (x,y,z) i ∧ 0 ≤ gap w (x,y,z) i) ∨
      ∃ k, (x,y,z) ∈ E k ∧ ∀ i ≤ k, 0 ≤ gap w (x,y,z) i) :
    ∃ f, IsLatticeBlock c T f := by
  obtain ⟨δ,hδ,hsep⟩ := compact_gap w E hc he hp
  let a := 1 + 5 * (n:ℝ) / δ
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have hbig : 5 * (n:ℝ) ≤ a * δ := (div_le_iff₀ hδ).mp (le_add_of_nonneg_left zero_le_one)
  let C := (c:ℝ)^2 + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (sq_nonneg _)
  have hC0 : 0 ≤ C := by linarith
  have hwt : ∀ i : Fin n, 1 ≤ wt a i := fun _ => one_le_pow₀ ha
  have hwt0 : ∀ i : Fin n, 0 ≤ wt a i := fun i => le_trans zero_le_one (hwt i)
  let f := fun x => C * ∑ i : Fin n, wt a i * (2 * w x i ^ 2)
  refine ⟨f, hT, hm, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · refine ⟨C * ∑ i : Fin n, wt a i * 2, ?_⟩
    intro x hx
    have hfx : 0 ≤ f x := mul_nonneg hC0
      (Finset.sum_nonneg fun i _ => mul_nonneg (hwt0 i) (by positivity))
    rw [abs_of_nonneg hfx]
    apply mul_le_mul_of_nonneg_left _ hC0
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hwt0 i)
    have hsq := pow_le_pow_left₀ (abs_nonneg (w x i)) (hw1 x hx i) 2
    rw [sq_abs, one_pow] at hsq
    linarith
  · intro x hx y hy z hz hap
    have claim : ∑ i, dist2 c x z i ≤ C * ∑ i : Fin n, wt a i * gap w (x,y,z) i := by
      rcases hrows x hx y hy z hz hap with good | ⟨k, hk, hn⟩
      · rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        apply (good i).1.trans
        have hi : gap w (x,y,z) i ≤ wt a i * gap w (x,y,z) i :=
          le_mul_of_one_le_left (good i).2 (hwt i)
        exact mul_le_mul (show (c:ℝ)^2 ≤ C by unfold C; linarith) hi (good i).2 hC0
      · have hlo : ∀ i, -4 ≤ gap w (x,y,z) i := by
          intro i
          have hsq := pow_le_pow_left₀ (abs_nonneg (w y i)) (hw1 y hy i) 2
          rw [sq_abs, one_pow] at hsq
          simp only [gap]
          nlinarith [sq_nonneg (w x i), sq_nonneg (w z i)]
        have ht := ordered_bound ha hbig k _ hlo hn (hsep k _ hk)
        have hu : ∑ i, dist2 c x z i ≤ ∑ _i : Fin n, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round ((c:ℝ)*(x i-z i))) 2
          rw [sq_abs] at hh
          unfold dist2
          linarith
        simp at hu
        exact hu.trans (ht.trans (le_mul_of_one_le_left (le_trans (by positivity) ht) hC))
    change 2 * f y + ∑ i, dist2 c x z i ≤ f x + f z
    have ident : C * ∑ i : Fin n, wt a i * gap w (x,y,z) i = f x + f z - 2*f y := by
      simp only [f, gap, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith

end
#print axioms compact_gap
#print axioms ordered_bound
#print axioms compact_row_block
end SignedHeight
