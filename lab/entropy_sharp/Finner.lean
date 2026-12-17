/- SPDX-License-Identifier: Apache-2.0
   The read-twice case of Finner's inequality on a uniform Boolean cube.
   Each site is integrated by a two-point Cauchy–Schwarz inequality.
   No independence between factors is assumed.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset

namespace E1.Finner
variable {V ι : Type*}

/-- Mean over a uniform random subset of U. -/
noncomputable def avg (U : Finset V) (f : Finset V → ℝ) : ℝ :=
  (∑ s ∈ U.powerset, f s) / 2 ^ U.card

theorem avg_nonneg (U : Finset V) {f : Finset V → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ avg U f :=
  div_nonneg (sum_nonneg fun s _ => h s) (by positivity)

theorem avg_mono (U : Finset V) {f g : Finset V → ℝ} (h : ∀ s, f s ≤ g s) :
    avg U f ≤ avg U g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => h s) (by positivity)

theorem avg_insert [DecidableEq V] {U : Finset V} {x : V} (hx : x ∉ U)
    (f : Finset V → ℝ) :
    avg (insert x U) f = avg U (fun s => (f s + f (insert x s)) / 2) := by
  unfold avg
  rw [sum_powerset_insert hx, card_insert_of_notMem hx, pow_succ]
  simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  ring

private noncomputable def rms (a b : ℝ) : ℝ := Real.sqrt ((a^2+b^2)/2)

private theorem rms_sq (a b : ℝ) : (rms a b)^2 = (a^2+b^2)/2 :=
  Real.sq_sqrt (by positivity)

private theorem rms_self {a : ℝ} (ha : 0 ≤ a) : rms a a = a := by
  unfold rms
  rw [show (a^2+a^2)/2 = a^2 by ring, Real.sqrt_sq ha]

/-- Cauchy–Schwarz for the factors that can change at a given site. -/
private theorem at_most_two (J : Finset ι) (h : J.card ≤ 2) (a b : ι → ℝ) :
    ((∏ i ∈ J, a i) + (∏ i ∈ J, b i)) / 2 ≤ ∏ i ∈ J, rms (a i) (b i) := by
  classical
  rcases (show J.card = 0 ∨ J.card = 1 ∨ J.card = 2 by omega) with h0 | h1 | h2
  · rw [card_eq_zero.mp h0]
    norm_num
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h1
    simp only [prod_singleton]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_nonneg (a i - b i)]
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    rw [prod_pair hij, prod_pair hij, prod_pair hij]
    apply le_of_sq_le_sq _ (by unfold rms; positivity)
    rw [mul_pow, rms_sq, rms_sq]
    nlinarith only [sq_nonneg (a i * b j - a j * b i)]

private theorem integrate_one (I : Finset ι) (p : ι → Prop) [DecidablePred p]
    (a b : ι → ℝ) (nn : ∀ i ∈ I, 0 ≤ a i) (fixed : ∀ i ∈ I, ¬ p i → a i = b i)
    (two : (I.filter p).card ≤ 2) :
    ((∏ i ∈ I, a i) + (∏ i ∈ I, b i)) / 2 ≤ ∏ i ∈ I, rms (a i) (b i) := by
  let K := I.filter fun i => ¬ p i
  have eq : ∀ i ∈ K, a i = b i := fun i hi =>
    fixed i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have eq₁ : (∏ i ∈ K, b i) = ∏ i ∈ K, a i :=
    prod_congr rfl fun i hi => (eq i hi).symm
  have eq₂ : (∏ i ∈ K, rms (a i) (b i)) = ∏ i ∈ K, a i := by
    refine prod_congr rfl fun i hi => ?_
    rw [← eq i hi, rms_self (nn i (mem_filter.mp hi).1)]
  rw [← prod_filter_mul_prod_filter_not I p a, ← prod_filter_mul_prod_filter_not I p b,
    ← prod_filter_mul_prod_filter_not I p (fun i => rms (a i) (b i)), eq₁, eq₂,
    ← add_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (at_most_two _ two a b)
    (prod_nonneg fun i hi => nn i (mem_filter.mp hi).1)

/-- Each site belongs to at most two of the supports D i. The square of
    the mean product is bounded by the product of the second moments. -/
theorem read_twice [DecidableEq V] (U : Finset V) (I : Finset ι)
    (D : ι → Finset V) (f : ι → Finset V → ℝ)
    (nn : ∀ i ∈ I, ∀ s, 0 ≤ f i s)
    (dep : ∀ i ∈ I, ∀ s t, s ∩ D i = t ∩ D i → f i s = f i t)
    (two : ∀ x ∈ U, (I.filter fun i => x ∈ D i).card ≤ 2) :
    (avg U fun s => ∏ i ∈ I, f i s)^2 ≤ ∏ i ∈ I, avg U (fun s => (f i s)^2) := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [avg, prod_pow]
  | @insert x U hx ih =>
    let g := fun i s => rms (f i s) (f i (insert x s))
    have ng : ∀ i ∈ I, ∀ s, 0 ≤ g i s := fun _ _ _ => Real.sqrt_nonneg _
    have dg : ∀ i ∈ I, ∀ s t, s ∩ D i = t ∩ D i → g i s = g i t := by
      intro i hi s t h
      refine congrArg₂ rms (dep i hi s t h) (dep i hi _ _ ?_)
      ext y
      have hy := show y ∈ s ∩ D i ↔ y ∈ t ∩ D i by rw [h]
      simp only [mem_inter, mem_insert] at hy ⊢
      by_cases he : y = x
      · simp [he]
      · simpa only [he, false_or] using hy
    have localBound : avg (insert x U) (fun s => ∏ i ∈ I, f i s) ≤
        avg U (fun s => ∏ i ∈ I, g i s) := by
      rw [avg_insert hx]
      apply avg_mono
      intro s
      refine integrate_one I (fun i => x ∈ D i) (fun i => f i s)
        (fun i => f i (insert x s)) (fun i hi => nn i hi s) ?_ (two x (mem_insert_self _ _))
      intro i hi hn
      apply dep i hi
      ext y
      by_cases he : y = x
      · simp [he, hn]
      · simp [he]
    have pos : 0 ≤ avg (insert x U) (fun s => ∏ i ∈ I, f i s) :=
      avg_nonneg _ fun s => prod_nonneg fun i hi => nn i hi s
    refine ((sq_le_sq₀ pos (pos.trans localBound)).mpr localBound).trans ?_
    refine (ih g ng dg (fun y hy => two y (mem_insert_of_mem hy))).trans_eq ?_
    refine prod_congr rfl fun i _ => ?_
    rw [avg_insert hx]
    simp only [g, rms_sq]

#print axioms read_twice
end E1.Finner
