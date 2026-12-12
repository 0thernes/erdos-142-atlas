-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite law dominating the output of every frequency map

For any finite family of randomized maps on a nonempty finite set, there
is a positive probability law such that applying any one map with uniform
randomness increases the probability of each point by at most twice the
size of the family.  The law is a finite geometric mixture of walks.
The number of states affects the length of the mixture only.

Instantiate W with the space of frequency tuples, A with the finite
collection of shift patterns and T with the space of random shifts.
-/

open Finset
open scoped Classical

noncomputable section
namespace Frequency

variable {W A T : Type*} [Fintype W] [Fintype A] [Fintype T]
variable (F : A → W → T → W)

/-- Unnormalised mass delivered by one randomized map. -/
def push (a : A) (v : W → ℝ) (y : W) : ℝ :=
  ∑ t : T, ∑ x : W, if F a x t = y then v x else 0

private def step (v : W → ℝ) (y : W) : ℝ := ∑ a : A, push F a v y

private def degree (A T : Type*) [Fintype A] [Fintype T] : ℝ :=
  (Fintype.card A : ℝ) * (Fintype.card T : ℝ)

omit [Fintype A] in
private theorem push_nonneg (a : A) {v : W → ℝ} (hv : ∀ x, 0 ≤ v x) (y : W) :
    0 ≤ push F a v y := by
  unfold push
  refine sum_nonneg fun t _ => sum_nonneg fun x _ => ?_
  split
  · exact hv x
  · exact le_rfl

omit [Fintype A] in
private theorem push_total (a : A) (v : W → ℝ) :
    ∑ y, push F a v y = (Fintype.card T : ℝ) * ∑ x, v x := by
  unfold push
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext t
    rw [sum_comm]
  simp [nsmul_eq_mul]

private theorem step_total (v : W → ℝ) :
    ∑ y, step F v y = degree A T * ∑ x, v x := by
  unfold step
  rw [sum_comm]
  simp [push_total, degree, nsmul_eq_mul, mul_assoc]

private theorem step_linear (v w : W → ℝ) (c : ℝ) (y : W) :
    step F (fun x => c * v x + w x) y = c * step F v y + step F w y := by
  unfold step push
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
  by_cases h : F a x t = y <;> simp [h]

/-- Counting measure after n steps, with no division by the degree. -/
private def walk : ℕ → W → ℝ
  | 0 => fun _ => 1
  | n + 1 => step F (walk n)

private theorem walk_nonneg (n : ℕ) (x : W) : 0 ≤ walk F n x := by
  induction n generalizing x with
  | zero => simp [walk]
  | succ n ih => exact sum_nonneg fun a _ => push_nonneg F a ih x

private theorem walk_total (n : ℕ) :
    ∑ x, walk F n x = degree A T ^ n * (Fintype.card W : ℝ) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, step_total, ih, pow_succ]
    ring

/-- The k-th walk has weight (2D)^(n-k), where D is the number of
(action, seed) pairs. Thus its total mass is proportional to 2^(-k). -/
private def mix : ℕ → W → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => (2 * degree A T) * mix n x + walk F (n + 1) x

private theorem balance (n : ℕ) (y : W) :
    step F (mix F n) y + (2 * degree A T) ^ (n + 1) =
    (2 * degree A T) * mix F n y + walk F (n + 1) y := by
  induction n with
  | zero =>
    rw [mix, walk, walk]
    simp [add_comm]
  | succ n ih =>
    rw [mix, step_linear, pow_succ _ (n + 1)]
    change _ = _ + step F (walk F (n + 1)) y
    linarith only [congrArg (fun z : ℝ => (2 * degree A T) * z) ih]

private theorem tail_bound (n : ℕ) (hn : Fintype.card W ≤ n) (y : W) :
    walk F (n + 1) y ≤ (2 * degree A T) ^ (n + 1) := by
  have hd : 0 ≤ degree A T := by unfold degree; positivity
  have hcard : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have hh : Fintype.card W ≤ 2 ^ (n + 1) :=
      le_trans (Nat.le_succ_of_le hn) Nat.lt_two_pow_self.le
    exact_mod_cast hh
  calc
    _ ≤ ∑ x, walk F (n + 1) x :=
      single_le_sum (f := walk F (n + 1)) (fun x _ => walk_nonneg F _ x) (mem_univ y)
    _ = degree A T ^ (n + 1) * (Fintype.card W : ℝ) := walk_total F _
    _ ≤ degree A T ^ (n + 1) * (2 : ℝ) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hcard (pow_nonneg hd _)
    _ = _ := by rw [mul_comm, mul_pow]

variable [Nonempty W] [Nonempty A] [Nonempty T]

omit [Nonempty W] in
private theorem mix_pos (n : ℕ) (x : W) : 0 < mix F n x := by
  have hd : 0 < degree A T := by unfold degree; positivity
  induction n with
  | zero => simp [mix]
  | succ n ih =>
    rw [mix]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) ih) (walk_nonneg F _ _)

/-- There is a strictly positive probability measure on W which dominates
every image of itself under a uniform seed, with factor 2 times the number
of maps. This factor is independent of both W and T. -/
theorem finite_domination :
    ∃ μ : W → ℝ, (∀ x, 0 < μ x) ∧ (∑ x, μ x) = 1 ∧
      ∀ (a : A) (y : W), push F a μ y / (Fintype.card T : ℝ) ≤
        2 * (Fintype.card A : ℝ) * μ y := by
  let n := Fintype.card W
  let v := mix F n
  let Z := ∑ x, v x
  have hv : ∀ x, 0 < v x := mix_pos F n
  have hZ : 0 < Z := sum_pos (fun x _ => hv x) univ_nonempty
  refine ⟨fun x => v x / Z, fun x => div_pos (hv x) hZ, ?_, ?_⟩
  · rw [← sum_div]
    exact div_self hZ.ne'
  intro a y
  have hsingle : push F a v y ≤ step F v y :=
    single_le_sum (f := fun b => push F b v y)
      (fun b _ => push_nonneg F b (fun x => (hv x).le) y) (mem_univ a)
  have hbound : push F a v y ≤ (2 * degree A T) * v y := by
    have hb := balance F n y
    have ht := tail_bound F n le_rfl y
    unfold v at *
    linarith
  have hdiv : push F a (fun x => v x / Z) y = push F a v y / Z := by
    unfold push
    simp only [sum_div]
    refine sum_congr rfl fun t _ => sum_congr rfl fun x _ => ?_
    by_cases h : F a x t = y <;> simp [h]
  rw [hdiv, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2 * degree A T) * v y / Z := div_le_div_of_nonneg_right hbound hZ.le
    _ = _ := by unfold degree; ring

omit [Fintype A] [Nonempty W] [Nonempty A] [Nonempty T] in
private theorem push_pairing (a : A) (v g : W → ℝ) :
    ∑ y, push F a v y * g y = ∑ x, v x * ∑ t, g (F a x t) := by
  unfold push
  simp only [sum_mul, mul_sum]
  conv_lhs =>
    rw [sum_comm]
    arg 2
    ext t
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp [ite_mul]

/-- The same universal law controls expectations of all nonnegative test
functions, including squared moduli of arbitrary Fourier transforms. -/
theorem finite_test_domination :
    ∃ μ : W → ℝ, (∀ x, 0 < μ x) ∧ (∑ x, μ x) = 1 ∧
      ∀ (a : A) (g : W → ℝ), (∀ x, 0 ≤ g x) →
        (∑ x, μ x * ((∑ t, g (F a x t)) / (Fintype.card T : ℝ))) ≤
          2 * (Fintype.card A : ℝ) * (∑ x, μ x * g x) := by
  obtain ⟨μ, hμ, hmass, hdom⟩ := finite_domination F
  refine ⟨μ, hμ, hmass, ?_⟩
  intro a g hg
  calc
    _ = (∑ y, push F a μ y * g y) / (Fintype.card T : ℝ) := by
      rw [push_pairing, sum_div]
      simp only [mul_div_assoc]
    _ = ∑ y, (push F a μ y / (Fintype.card T : ℝ)) * g y := by
      rw [sum_div]
      simp only [div_mul_eq_mul_div]
    _ ≤ ∑ y, (2 * (Fintype.card A : ℝ) * μ y) * g y :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hdom a y) (hg y)
    _ = _ := by rw [mul_sum]; simp only [mul_assoc]

end Frequency

#print axioms Frequency.finite_domination
#print axioms Frequency.finite_test_domination
