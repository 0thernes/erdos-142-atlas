import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
A nonnegative real polynomial interpolating the identity at 0 through k−1.
The interpolation construction is due to Fawzi et al.
-/

namespace EdgeTransfer
noncomputable section
open Polynomial Finset

private theorem prefix_bound (r : ℕ) (x : ℝ) (hl : r ≤ x) (hu : x ≤ (r : ℝ) + 1) :
    (∏ i ∈ range r, |((i : ℝ) + 1) - x|) ≤ ∏ i ∈ range r, ((i : ℝ) + 1) := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    push_cast at hl hu
    have h := ih (x - 1) (by linarith) (by linarith)
    rw [prod_range_succ', prod_range_succ]
    have shift (i : ℕ) : (((i + 1 : ℕ) : ℝ) + 1) - x = (i : ℝ) + 1 - (x - 1) := by
      push_cast
      ring
    simp_rw [shift]
    have hr : 0 ≤ (r : ℝ) := by positivity
    have hb : |((0 : ℕ) : ℝ) + 1 - x| ≤ (r : ℝ) + 1 := by
      push_cast
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul h hb (abs_nonneg _) (prod_nonneg fun i _ => by positivity)

private def factor (i : ℕ) (x : ℝ) : ℝ :=
  (((i : ℝ) + 1) - x) / ((i : ℝ) + 1)

private theorem middle_bound (r s : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hl : r ≤ x) (hu : x ≤ (r : ℝ) + 1) :
    |∏ i ∈ range (r+s), factor i x| ≤ 1 := by
  induction s with
  | zero =>
    rw [Nat.add_zero]
    unfold factor
    rw [prod_div_distrib, abs_div]
    have hd : 0 < ∏ i ∈ range r, ((i : ℝ) + 1) := prod_pos fun _ _ => by positivity
    rw [abs_of_pos hd, div_le_one hd]
    have ha (n : ℕ) : |∏ i ∈ range n, (((i : ℝ) + 1) - x)| =
        ∏ i ∈ range n, |((i : ℝ) + 1) - x| := by
      induction n with
      | zero => simp
      | succ n ih => rw [prod_range_succ, prod_range_succ, abs_mul, ih]
    rw [ha]
    exact prefix_bound r x hl hu
  | succ s ih =>
    rw [← Nat.add_assoc, prod_range_succ, abs_mul]
    have hb : |factor (r+s) x| ≤ 1 := by
      unfold factor
      have hs : 0 ≤ (s : ℝ) := by positivity
      have hn : 0 ≤ ((r+s : ℕ) : ℝ) + 1 - x := by push_cast; linarith
      have hd : 0 < ((r+s : ℕ) : ℝ) + 1 := by positivity
      rw [abs_of_nonneg (div_nonneg hn hd.le), div_le_one hd]
      linarith
    exact (mul_le_mul ih hb (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem left_bound (t : ℕ) (x : ℝ) (hx : x ≤ 0) :
    1 ≤ ∏ i ∈ range t, factor i x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hb : 1 ≤ factor t x := by
      unfold factor
      rw [le_div_iff₀ (by positivity : 0 < (t : ℝ) + 1)]
      linarith
    rw [prod_range_succ]
    exact one_le_mul_of_one_le_of_one_le ih hb

private theorem right_bound (t : ℕ) (ht : Odd t) (x : ℝ) (hx : t ≤ x) :
    (∏ i ∈ range t, factor i x) ≤ 0 := by
  have h : 0 ≤ ∏ i ∈ range t, -factor i x := by
    refine prod_nonneg fun i hi => neg_nonneg.mpr ?_
    have hle : (i : ℝ) + 1 ≤ (t : ℝ) := by
      exact_mod_cast (show i + 1 ≤ t from mem_range.mp hi)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle.trans hx)) (by positivity)
  have he : (∏ i ∈ range t, factor i x) = ∏ i ∈ range t, (-1 : ℝ) * (-factor i x) := by
    simp
  rw [he, prod_mul_distrib, prod_const, card_range, ht.neg_one_pow, neg_one_mul]
  exact neg_nonpos.mpr h

private def affine (i : ℕ) : ℝ[X] :=
  (C ((i : ℝ) + 1) - X) * C ((i : ℝ) + 1)⁻¹

private theorem degree_bound (t : ℕ) : (∏ i ∈ range t, affine i).natDegree ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    unfold affine
    refine natDegree_mul_le.trans ?_
    have h := natDegree_sub_le (C ((t : ℝ) + 1)) X
    simp only [natDegree_C, natDegree_X] at h ⊢
    omega

/-- Fawzi et al.'s univariate interpolation with a bound on the natural degree. -/
theorem interpolate (k : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*((k+1)/2) ∧ (∀ x : ℝ, 0 ≤ p.eval x) ∧
      (∀ i : ℕ, i < k → p.eval (i : ℝ) = (i : ℝ)) := by
  let t := 2*((k+1)/2) - 1
  have ht : Odd t := by rw [Nat.odd_iff]; unfold t; omega
  let p : ℝ[X] := X * (1 - ∏ i ∈ range t, affine i)
  have he (x : ℝ) : p.eval x = x * (1 - ∏ i ∈ range t, factor i x) := by
    simp only [p, eval_mul, eval_X, eval_sub, eval_one, eval_prod, affine, eval_C, factor,
      div_eq_mul_inv]
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold p
    refine natDegree_mul_le.trans ?_
    have h := natDegree_sub_le (1 : ℝ[X]) (∏ i ∈ range t, affine i)
    have hd := degree_bound t
    rw [natDegree_one] at h
    rw [natDegree_X]
    unfold t at *
    omega
  · intro x
    rw [he]
    rcases le_total x 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (left_bound t x h))
    refine mul_nonneg h (sub_nonneg.mpr ?_)
    rcases lt_or_ge x (t : ℝ) with hlt | hge
    · have hr := (Nat.floor_lt h).mpr hlt
      have hm := middle_bound ⌊x⌋₊ (t - ⌊x⌋₊) x h (Nat.floor_le h) (Nat.lt_floor_add_one x).le
      rw [Nat.add_sub_of_le hr.le] at hm
      exact (le_abs_self _).trans hm
    · exact (right_bound t ht x hge).trans zero_le_one
  · intro i hi
    rw [he]
    cases i with
    | zero => simp
    | succ i =>
      have hj : i ∈ range t := mem_range.mpr (by unfold t; omega)
      have hz : factor i ((i+1 : ℕ) : ℝ) = 0 := by simp [factor]
      rw [prod_eq_zero hj hz, sub_zero, mul_one]

#print axioms interpolate

end
end EdgeTransfer
