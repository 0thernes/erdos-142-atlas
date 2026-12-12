import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A decreasing average for subadditive interval counts

The smoothing inequality bounds the gap between a single density and its
decreasing majorant by the loss of the majorant over one doubling.
Only the zero, subadditivity and monotonicity fields are needed here.
-/

open Finset
noncomputable section
namespace APBudget

structure Profile (r : ℕ → ℝ) : Prop where
  zero : r 0 = 0
  pos : ∀ n, 0 < n → 0 < r n
  mono : Monotone r
  add : ∀ m n, r (m+n) ≤ r m + r n
  triple : ∀ n, 2 * r n ≤ r (3*n)

/-- The weighted mean of the first n densities, with weights i. -/
def B (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (∑ i ∈ range (n+1), r i) / ((n : ℝ) * (n+1))

variable {r : ℕ → ℝ}

private theorem clearB (r : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * (n+1) * B r n = 2 * (∑ i ∈ range (n+1), r i) := by
  unfold B
  exact mul_div_cancel₀ _ (by positivity)

theorem upper (p : Profile r) {n : ℕ} (hn : 0 < n) : r n ≤ (n : ℝ) * B r n := by
  have bound : (∑ _i ∈ range (n+1), r n) ≤
      ∑ i ∈ range (n+1), (r i + r (n+1-1-i)) := by
    refine sum_le_sum fun i hi => ?_
    have h : i + (n+1-1-i) = n := by
      rw [mem_range] at hi
      omega
    have he := p.add i (n+1-1-i)
    rw [h] at he
    exact he
  rw [sum_add_distrib, sum_range_reflect, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at bound
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
  linarith only [bound, clearB r hn]

theorem lower (p : Profile r) {n : ℕ} (hn : 0 < n) : (n : ℝ) * B r n ≤ 2 * r n := by
  have bound : (∑ i ∈ range (n+1), r i) ≤ ∑ _i ∈ range (n+1), r n := by
    refine sum_le_sum fun i hi => p.mono ?_
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at bound
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
  linarith only [bound, clearB r hn]

private theorem antiStep (p : Profile r) {n : ℕ} (hn : 0 < n) :
    B r (n+1) ≤ B r n := by
  have hu := upper p (Nat.succ_pos n)
  have hs := clearB r (Nat.succ_pos n)
  rw [sum_range_succ] at hs
  simp only [Nat.cast_succ] at hu hs
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n * (n + 1) by positivity)
  linarith only [hu, hs, clearB r hn]

theorem anti (p : Profile r) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : B r n ≤ B r m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact (antiStep p (hm.trans_le h)).trans ih

private theorem sumDouble (p : Profile r) (n : ℕ) :
    (∑ i ∈ range (2*n+1), r i) ≤ 2 * (∑ i ∈ range (n+1), r i) + n * r n := by
  have bound : (∑ i ∈ range n, r (n+1+i)) ≤ ∑ i ∈ range n, (r n + r (i+1)) := by
    refine sum_le_sum fun i _ => ?_
    rw [show n+1+i = n+(i+1) by omega]
    exact p.add _ _
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at bound
  have hs := sum_range_succ' r n
  rw [p.zero, add_zero] at hs
  rw [show 2*n+1 = n+1+n by omega, sum_range_add]
  linarith only [bound, hs]

theorem smooth (p : Profile r) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * B r n - r n ≤ 3 * n * (B r n - B r (2*n)) := by
  have hd := clearB r (show 0 < 2*n by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hd
  have star : (n : ℝ) * B r n - r n ≤ (2 * n + 1) * (B r n - B r (2*n)) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
    linarith only [sumDouble p n, clearB r hn, hd]
  have nonneg := sub_nonneg.mpr (anti p hn (show n ≤ 2*n by omega))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  exact star.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) nonneg)

#print axioms upper
#print axioms lower
#print axioms anti
#print axioms smooth

end APBudget
