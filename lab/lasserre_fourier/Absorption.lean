-- SPDX-License-Identifier: Apache-2.0
import LasserreUniversalBarrier

/-!
# Absorbing mask errors in a finite Boolean moment matrix

An exact, conditional criterion for the atlas model. The small parameter is p = 1/d.
For the order-three specialization the singleton density is 3p/4.
All energies, signed errors and quadratic forms may be multiplied by a common
positive denominator. The model tests all integer vectors. No particular mask
construction or uniform bound on its total cost is assumed to exist here.

Replay with Lean 4.35.0 and the atlas source lean/LasserreUniversalBarrier.lean
(using the same directory for both files and their build outputs)

    lean -j1 -o LasserreUniversalBarrier.olean LasserreUniversalBarrier.lean
    LEAN_PATH=. lean -j1 Absorption.lean

In PowerShell use $env:LEAN_PATH = (Get-Location).Path and then lean -j1 Absorption.lean.
This file uses only the atlas module and Lean core.
-/

set_option autoImplicit false
namespace LasserreMask
open LasserreUniversalBarrier

/-- Squaring can compare an arbitrary integer against a nonnegative bound. -/
private theorem le_of_sq {a b : Int} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_cases h' : a ≤ b
  · exact h'
  have hpos := Int.mul_pos (show 0 < a - b by omega) (show 0 < a + b by omega)
  have heq : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by grind
  omega

private theorem square_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  by_cases hx : 0 ≤ x
  · exact Int.pow_nonneg hx
  · rw [show x ^ 2 = (-x) ^ 2 by grind]
    exact Int.pow_nonneg (by omega)

/-- Finite integer Cauchy–Schwarz. Repeated indices count with multiplicity. -/
theorem sum_cauchy {α : Type} (L : List α) (x y : α → Int) :
    (sumList L (fun i => x i * y i)) ^ 2 ≤
      sumList L (fun i => x i ^ 2) * sumList L (fun i => y i ^ 2) := by
  have cross (a b : Int) (R : List α) :
      2 * a * b * sumList R (fun i => x i * y i) ≤
      a ^ 2 * sumList R (fun i => y i ^ 2) +
      b ^ 2 * sumList R (fun i => x i ^ 2) := by
    induction R with
    | nil => simp [sumList]
    | cons i R ih =>
      have hs := square_nonneg (a * y i - b * x i)
      rw [show (a * y i - b * x i) ^ 2 =
        a ^ 2 * y i ^ 2 + b ^ 2 * x i ^ 2 - 2 * a * b * (x i * y i) by grind] at hs
      simp only [sumList, Int.mul_add]
      omega
  induction L with
  | nil => simp [sumList]
  | cons i R ih =>
    have h := cross (x i) (y i) R
    simp only [sumList]
    generalize sumList R (fun j => x j * y j) = S at *
    generalize sumList R (fun j => x j ^ 2) = X at *
    generalize sumList R (fun j => y j ^ 2) = Y at *
    rw [show (x i * y i + S) ^ 2 =
      x i ^ 2 * y i ^ 2 + 2 * x i * y i * S + S ^ 2 by grind]
    rw [show (x i ^ 2 + X) * (y i ^ 2 + Y) =
      x i ^ 2 * y i ^ 2 + (x i ^ 2 * Y + y i ^ 2 * X) + X * Y by grind]
    omega

/-- Squared error for a scaled pairing with bounded left and right energies. -/
theorem pair_bound {α : Type} (L : List α) (x y : α → Int)
    {e c A B d : Int} {s : Nat}
    (he : e = c * d ^ s * sumList L (fun i => x i * y i))
    (ha : sumList L (fun i => x i ^ 2) ≤ A)
    (hb : sumList L (fun i => y i ^ 2) ≤ B) :
    e ^ 2 ≤ c ^ 2 * A * B * d ^ (2 * s) := by
  have hnn (f : α → Int) : 0 ≤ sumList L (fun i => f i ^ 2) :=
    sumList_nonneg (fun i _ => square_nonneg (f i))
  have hxy := Int.le_trans (sum_cauchy L x y)
    (Int.mul_le_mul ha hb (hnn y) (Int.le_trans (hnn x) ha))
  rw [he, Int.mul_pow]
  have h := Int.mul_le_mul_of_nonneg_left hxy (square_nonneg (c * d ^ s))
  rw [Nat.two_mul, Int.pow_add]
  refine Int.le_trans h ?_
  exact Int.le_of_eq (by grind)

/-- An error with adjacent energy exponents loses a factor of √d.
The inequality is written without division or square roots. -/
theorem error_bound {Q A B e c C d : Int} {s : Nat}
    (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hd : C ^ 2 ≤ d)
    (hAq : d ^ s * A ≤ Q) (hBq : d ^ (s + 1) * B ≤ Q)
    (he : e ^ 2 ≤ c ^ 2 * A * B * d ^ (2 * s)) :
    -(C * e) ≤ c * Q := by
  have hd0 : 0 ≤ d := by
    have := square_nonneg C
    omega
  have hab := Int.mul_le_mul hAq hBq
    (Int.mul_nonneg (Int.pow_nonneg hd0) hB) hQ
  apply le_of_sq (Int.mul_nonneg hc hQ)
  calc
    (-(C * e)) ^ 2 = C ^ 2 * e ^ 2 := by grind
    _ ≤ d * (c ^ 2 * A * B * d ^ (2 * s)) :=
      Int.mul_le_mul hd he (square_nonneg e) hd0
    _ = c ^ 2 * (d ^ s * A * (d ^ (s + 1) * B)) := by
      rw [Nat.two_mul, Int.pow_add, Int.pow_succ]
      grind
    _ ≤ c ^ 2 * (Q * Q) := Int.mul_le_mul_of_nonneg_left hab (square_nonneg c)
    _ = (c * Q) ^ 2 := by grind

/-- A finite expansion of a quadratic form into a nonnegative reference energy
and signed errors. The common scale allows exact clearing of denominators.
This criterion is conditional. For an already nonnegative value one could
trivially take every error to be zero. To use it as a proof of positivity,
construct the reference form and the error bounds independently. -/
def Expansion {ι : Type} (terms : List ι) (cost : ι → Int) (s : ι → Nat)
    (d value : Int) : Prop :=
  ∃ (scale Q : Int) (A B e : ι → Int),
    0 < scale ∧ 0 ≤ Q ∧
    scale * value = Q + sumList terms e ∧
    ∀ i ∈ terms,
      0 ≤ A i ∧ 0 ≤ B i ∧
      d ^ s i * A i ≤ Q ∧ d ^ (s i + 1) * B i ≤ Q ∧
      e i ^ 2 ≤ cost i ^ 2 * A i * B i * d ^ (2 * s i)

/-- A budget bound that retains the unused part of the reference energy. -/
theorem energy_bound {ι : Type} {terms : List ι} {cost : ι → Int} {s : ι → Nat}
    {d C : Int} (hd : C ^ 2 ≤ d)
    (hc : ∀ i ∈ terms, 0 ≤ cost i)
    {Q : Int} {A B e : ι → Int} (hQ : 0 ≤ Q)
    (hterm : ∀ i ∈ terms, 0 ≤ A i ∧ 0 ≤ B i ∧
      d ^ s i * A i ≤ Q ∧ d ^ (s i + 1) * B i ≤ Q ∧
      e i ^ 2 ≤ cost i ^ 2 * A i * B i * d ^ (2 * s i)) :
    (C - sumList terms cost) * Q ≤ C * (Q + sumList terms e) := by
  have hsum : sumList terms (fun i => -(C * e i)) ≤
      sumList terms (fun i => cost i * Q) := by
    apply sumList_le
    intro i hi
    obtain ⟨_, hb, haQ, hbQ, he⟩ := hterm i hi
    exact error_bound hQ (hc i hi) hb hd haQ hbQ he
  rw [sumList_neg, sumList_mul_left, sumList_mul_right] at hsum
  rw [Int.sub_mul, Int.mul_add]
  omega

/-- At d = 4C² or larger, the quadratic form retains at least half the
reference energy, independently of the number of rows. -/
theorem half_energy {ι : Type} {terms : List ι} {cost : ι → Int} {s : ι → Nat}
    {d C : Int} (hC : 0 < C) (hd : 4 * C ^ 2 ≤ d)
    (hc : ∀ i ∈ terms, 0 ≤ cost i) (hbudget : sumList terms cost ≤ C)
    {Q : Int} {A B e : ι → Int} (hQ : 0 ≤ Q)
    (hterm : ∀ i ∈ terms, 0 ≤ A i ∧ 0 ≤ B i ∧
      d ^ s i * A i ≤ Q ∧ d ^ (s i + 1) * B i ≤ Q ∧
      e i ^ 2 ≤ cost i ^ 2 * A i * B i * d ^ (2 * s i)) :
    Q ≤ 2 * (Q + sumList terms e) := by
  have h2 : (2 * C) ^ 2 ≤ d := by rw [Int.mul_pow]; exact hd
  have he := energy_bound h2 hc hQ hterm
  have hcost := Int.mul_le_mul_of_nonneg_right hbudget hQ
  apply Int.le_of_mul_le_mul_left _ hC
  rw [Int.sub_mul, Int.mul_assoc] at he
  rw [← Int.mul_assoc C, Int.mul_comm C 2]
  omega

/-- At the boundary d = C² the form is still positive semidefinite. -/
theorem absorb {ι : Type} {terms : List ι} {cost : ι → Int} {s : ι → Nat}
    {d C value : Int} (hC : 0 < C) (hd : C ^ 2 ≤ d)
    (hc : ∀ i ∈ terms, 0 ≤ cost i) (hbudget : sumList terms cost ≤ C)
    (hx : Expansion terms cost s d value) : 0 ≤ value := by
  obtain ⟨scale, Q, A, B, e, hscale, hQ, heq, hterm⟩ := hx
  have hmin := energy_bound hd hc hQ hterm
  have hcost := Int.mul_nonneg (show 0 ≤ C - sumList terms cost by omega) hQ
  apply Int.le_of_mul_le_mul_left _ hscale
  rw [Int.mul_zero, heq]
  apply Int.le_of_mul_le_mul_left _ hC
  rw [Int.mul_zero]
  exact Int.le_trans hcost hmin

private theorem kap_mono {k : Nat} {I U : List Nat}
    (h : ∀ x ∈ I, x ∈ U) (hi : hasKAP k I = true) : hasKAP k U = true := by
  simp only [hasKAP, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hasAPFrom, List.all_eq_true, List.contains_iff_mem] at hi ⊢
  obtain ⟨a, ha, b, hb, hab, hsteps⟩ := hi
  exact ⟨a, h a ha, b, h b hb, hab, fun j hj => h _ (hsteps j hj)⟩

/-- Delete rows containing a forbidden progression. -/
def active (k : Nat) (v : List Nat → Int) (I : List Nat) : Int :=
  if hasKAP k I then 0 else v I

theorem quad_active (r k N : Nat) (μ v : List Nat → Int)
    (hzero : ∀ U, hasKAP k U = true → μ U = 0) :
    quadLasserre r N μ v = quadLasserre r N μ (active k v) := by
  unfold quadLasserre
  apply sumList_congr
  intro I _
  apply sumList_congr
  intro J _
  by_cases hi : hasKAP k I = true
  · have hu := kap_mono (U := unionSorted I J)
      (fun x hx => (mem_unionSorted_iff I J x).mpr (.inl hx)) hi
    rw [hzero _ hu, Int.mul_zero, Int.mul_zero]
  by_cases hj : hasKAP k J = true
  · have hu := kap_mono (U := unionSorted I J)
      (fun x hx => (mem_unionSorted_iff I J x).mpr (.inr hx)) hj
    rw [hzero _ hu, Int.mul_zero, Int.mul_zero]
  simp [active, hi, hj]

/-- Conditional feasibility in the exact atlas model. The test vector in
the expansion need only be supported on rows avoiding k-APs. The singleton
hypothesis gives objective N·w/u after normalizing by D, when u > 0. -/
theorem feasible_of_expansion {ι : Type} {terms : List ι} {cost : ι → Int} {s : ι → Nat}
    {d C u w : Int} {r k N D : Nat} {μ : List Nat → Int}
    (hC : 0 < C) (hd : C ^ 2 ≤ d)
    (hc : ∀ i ∈ terms, 0 ≤ cost i) (hbudget : sumList terms cost ≤ C)
    (hD : 0 < D) (hnorm : μ [] = (D : Int))
    (hzero : ∀ U, hasKAP k U = true → μ U = 0)
    (hpos : ∀ U, 0 ≤ μ U)
    (hsingle : ∀ i < N, u * μ [i] = w * (D : Int))
    (hx : ∀ v : List Nat → Int, (∀ I, hasKAP k I = true → v I = 0) →
      Expansion terms cost s d (quadLasserre r N μ v)) :
    FeasibleLasserrePos r k N D μ ∧
      u * sumObjLasserre N μ = (N : Int) * (w * (D : Int)) := by
  constructor
  · refine ⟨⟨hD, hnorm, fun U _ _ _ hu => hzero U hu, ?_⟩, hpos⟩
    intro v
    rw [quad_active r k N μ v hzero]
    apply absorb hC hd hc hbudget
    apply hx
    intro I hi
    simp [active, hi]
  · unfold sumObjLasserre
    rw [← sumList_mul_left]
    calc
      _ = sumList (List.range N) (fun _ => w * (D : Int)) :=
        sumList_congr (fun i hi => hsingle i (List.mem_range.mp hi))
      _ = _ := by rw [sumList_const, List.length_range]

/-- At order three on triples, the choice d = 4C² and singleton density
3/(4d) gives an exact objective of 3N/(16C²). This is a conditional finite
statement. To infer a uniform linear lower bound one must construct μ and
prove all expansion hypotheses for every N with a common positive C. -/
theorem order_three {ι : Type} {terms : List ι} {cost : ι → Int} {s : ι → Nat}
    {C : Int} {N D : Nat} {μ : List Nat → Int} (hC : 0 < C)
    (hc : ∀ i ∈ terms, 0 ≤ cost i) (hbudget : sumList terms cost ≤ C)
    (hD : 0 < D) (hnorm : μ [] = (D : Int))
    (hzero : ∀ U, hasKAP 3 U = true → μ U = 0)
    (hpos : ∀ U, 0 ≤ μ U)
    (hsingle : ∀ i < N, 16 * C ^ 2 * μ [i] = 3 * (D : Int))
    (hx : ∀ v : List Nat → Int, (∀ I, hasKAP 3 I = true → v I = 0) →
      Expansion terms cost s (4 * C ^ 2) (quadLasserre 3 N μ v)) :
    FeasibleLasserrePos 3 3 N D μ ∧
      16 * C ^ 2 * sumObjLasserre N μ = (N : Int) * (3 * (D : Int)) := by
  have hsq := square_nonneg C
  exact feasible_of_expansion hC (show C ^ 2 ≤ 4 * C ^ 2 by omega)
    hc hbudget hD hnorm hzero hpos hsingle hx

/-- A negative error saturating the half-energy estimate. -/
example : Expansion [()] (fun _ => 1) (fun _ => 0) 4 2 := by
  refine ⟨1, 4, fun _ => 4, fun _ => 1, fun _ => -2, by decide, by decide, by decide, ?_⟩
  intro i _
  cases i
  decide

/-- Dropping the budget constraint allows a negative quadratic value. -/
example : Expansion [()] (fun _ => 2) (fun _ => 0) 1 (-1) := by
  refine ⟨1, 1, fun _ => 1, fun _ => 1, fun _ => -2, by decide, by decide, by decide, ?_⟩
  intro i _
  cases i
  decide

end LasserreMask

#print axioms LasserreMask.feasible_of_expansion
#print axioms LasserreMask.sum_cauchy
#print axioms LasserreMask.pair_bound
#print axioms LasserreMask.half_energy
#print axioms LasserreMask.order_three
