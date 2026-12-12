import Profile
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
namespace Peak
open Uniform (r)

private noncomputable def grid (i : ℕ) : ℝ :=
  let p := (i.unpair.2).unpair
  min 1 ((p.2 : ℝ) / ((p.1 : ℝ) + 1))

private theorem grid_bounds (i : ℕ) : 0 ≤ grid i ∧ grid i ≤ 1 := by
  unfold grid
  exact ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)), min_le_left _ _⟩

/-- The same set realizes every target in the unit interval along each of a
countable family of prescribed unbounded sets of lengths. -/
theorem clusterFamily (S : List Nat) (M : Nat) (hS : Good S M)
    (E : ℕ → ℕ → Prop) (he : ∀ t, Unbounded (E t)) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
      ∀ (t : ℕ) (x : ℝ), 0 ≤ x → x ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ b : ℕ,
        ∃ n, b < n ∧ E t n ∧ |(card A n : ℝ) / r n - x| < ε := by
  obtain ⟨A, free, inf, eq, H, first, hit⟩ :=
    profile S M hS (fun i => E i.unpair.1) (fun _ => he _) grid grid_bounds
  have heights (i : ℕ) : i ≤ H i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hit i).2.1)
  refine ⟨A, free, inf, eq, ?_⟩
  intro t x hx hx' ε hε b
  obtain ⟨q, hq⟩ := exists_nat_gt (3 / ε)
  let j := q + b + 1
  let D := (j : ℝ) + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have small : 3 / D < ε := by
    have h : (q : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (by unfold j; omega)
    have u : 3 / ε < D := by unfold D; linarith
    rw [div_lt_iff₀ hd, mul_comm]
    exact (div_lt_iff₀ hε).mp u
  let k := ⌊x * D⌋₊
  let i := Nat.pair t (Nat.pair j k)
  have ji : j ≤ i := Nat.le_trans (Nat.left_le_pair j k) (Nat.right_le_pair t _)
  obtain ⟨en, _, _, acc⟩ := hit i
  refine ⟨H i, Nat.lt_of_lt_of_le (by unfold j at ji; omega) (heights i), ?_, ?_⟩
  · simpa only [i, Nat.unpair_pair] using en
  · have low : (k : ℝ) / D ≤ x := (div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg hx hd.le))
    have gr : grid i = (k : ℝ) / D := by
      unfold grid i
      simp only [Nat.unpair_pair]
      exact min_eq_right (le_trans low hx')
    have approx : |grid i - x| ≤ 1 / D := by
      rw [gr, abs_of_nonpos (sub_nonpos.mpr low), neg_sub, sub_le_iff_le_add, ← add_div]
      apply (le_div_iff₀ hd).mpr
      rw [add_comm]
      exact (Nat.lt_floor_add_one (x * D)).le
    have bound : 2 / ((i : ℝ)+1) ≤ 2 / D :=
      div_le_div_of_nonneg_left (by norm_num) hd (add_le_add_left (Nat.cast_le.mpr ji) _)
    calc
      _ ≤ |(card A (H i) : ℝ) / r (H i) - grid i| + |grid i - x| := abs_sub_le _ _ _
      _ ≤ 2 / D + 1 / D := add_le_add (le_trans acc bound) approx
      _ < ε := by rw [← add_div, show (2 : ℝ) + 1 = 3 by norm_num]; exact small

/-- Every normalized prefix ratio in the closed unit interval is a cluster value. -/
theorem cluster (S : List Nat) (M : Nat) (hS : Good S M)
    (E : ℕ → Prop) (he : Unbounded E) :
    ∃ A : Nat → Prop, Avoids A ∧ Unbounded A ∧ (∀ x, x < M → (A x ↔ x ∈ S)) ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ b : ℕ,
        ∃ n, b < n ∧ E n ∧ |(card A n : ℝ) / r n - x| < ε := by
  obtain ⟨A, free, inf, eq, hits⟩ := clusterFamily S M hS (fun _ => E) (fun _ => he)
  exact ⟨A, free, inf, eq, hits 0⟩

#print axioms clusterFamily
#print axioms cluster
end Peak
