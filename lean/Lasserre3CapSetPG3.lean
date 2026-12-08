-- SPDX-License-Identifier: Apache-2.0

import Lasserre3CapSetPG3Pullback

/-!
# Critical-Diagonal Degree-6 Sum-of-Squares (Order-3 Lasserre) Barrier on the Cap-Set Problem `F_3^n`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
Lean 4.35.0 formalization.

## Main Theorems
1. `indicator_feasibleL3PlusF3`: Literal soundness of the Order-3 Lasserre (degree-6 SoS)
   cap-set relaxation `FeasibleL3PlusF3` — every true cap set `A ⊆ F_3^n` induces a feasible
   degree-6 Boolean moment vector `indMu A` with objective equal to `|A|`.
2. `lasserre3_capset_pg3_all_n`: **Critical-diagonal (`r = k = 3`) Degree-6 SoS Cap-Set Barrier** —
   for **every** dimension `n : Nat`, the explicit Projective-Grassmannian `PG(n, 3)` moment vector
   `muPG3 n` at integer denominator `D_FULL = 25,412,184 = 7^6 · 216` (`p = 1/7, q = 1/6`) satisfies:
   - `FeasibleL3PlusF3 n 25412184 (muPG3 n)` (exact normalization, set-indexed symmetry, exact
     affine-line ideal vanishing `x_a x_b x_c = 0` on all subsets containing an affine line,
     nonnegative moments, and exact positive semidefiniteness `quadL3 n (muPG3 n) v ≥ 0` for EVERY `v`), AND
   - `7 * sumObj3 n (muPG3 n) = (3 ^ n : Int) * 25412184`, i.e.,
     $$L_3\bigl(H_3(\mathbb{F}_3^n)\bigr) \;\ge\; L_3^+\bigl(H_3(\mathbb{F}_3^n)\bigr) \;\ge\; \frac{3^n}{7} \qquad (\forall n \in \mathbb{N}).$$
3. `lasserre3_capset_exponential_gap`: Combined with the Ellenberg–Gijswijt / Croot–Lev–Pach bound
   `r_3(F_3^n) ≤ 2.756^n`, for EVERY `n ≥ 23`:
   `7 * (2756 : Int) ^ n < (3 ^ n : Int) * (1000 : Int) ^ n`.
4. Concrete non-vacuity (`n = 0, 1, 2, 3`, explicit 4-cap `[0, 1, 3, 4]` in `F_3^2`) and negative
   tamper controls (broken line vanishing and naive `p = 1/3` Order-3 PSD failure on `F_3^2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPG3

open Lasserre2Cert
open Lasserre2CapSetBarrier
open Lasserre3CapSetPG3Data
open Lasserre3CapSetPG3Blocks
open Lasserre3CapSetPG3Greedy
open Lasserre3CapSetPG3Pullback

/-! ## Section 1. Literal Order-3 Lasserre (Degree-6 SoS) Relaxation on `H_3(F_3^n)` -/

/-- Exact sum over all canonical line-free rows `I ⊆ [0, 3^n)` of size `≤ 3`. -/
def sumRows3 (n : Nat) (f : List Nat → Int) : Int :=
  f [] +
  sumRange (3 ^ n) (fun a => f [a]) +
  sumRange (3 ^ n) (fun a => sumRange (3 ^ n) (fun b => if a < b then f [a, b] else 0)) +
  sumRange (3 ^ n) (fun a => sumRange (3 ^ n) (fun b => sumRange (3 ^ n) (fun c =>
    if a < b ∧ b < c ∧ c ≠ f3Third n a b then f [a, b, c] else 0)))

/-- Order-3 Lasserre (degree-6 SoS) moment quadratic form `v^T M_3(μ) v`. -/
def quadL3 (n : Nat) (mu : List Nat → Int) (v : List Nat → Int) : Int :=
  sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * mu (I ++ J)))

/-- Linear objective `∑_{x ∈ F_3^n} μ({x})`. -/
def sumObj3 (n : Nat) (mu : List Nat → Int) : Int :=
  sumRange (3 ^ n) (fun x => mu [x])

/-- Exact Order-3 Lasserre (`L_3`) feasibility on `H_3(F_3^n)` at integer denominator `D > 0`. -/
def FeasibleL3F3 (n : Nat) (D : Int) (mu : List Nat → Int) : Prop :=
  0 < D ∧
  mu [] = D ∧
  (∀ U V : List Nat, (∀ z, z ∈ U ↔ z ∈ V) → mu U = mu V) ∧
  (∀ U : List Nat, ∀ a b, a < 3 ^ n → b < 3 ^ n → a ≠ b →
    a ∈ U → b ∈ U → f3Third n a b ∈ U → mu U = 0) ∧
  (∀ v : List Nat → Int, 0 ≤ quadL3 n mu v)

/-- Stronger nonnegativity-constrained Order-3 Lasserre (`L_3^+`) feasibility. -/
def FeasibleL3PlusF3 (n : Nat) (D : Int) (mu : List Nat → Int) : Prop :=
  FeasibleL3F3 n D mu ∧ (∀ U : List Nat, 0 ≤ mu U)

/-! ### Elementary `sumRows3` Algebra -/

theorem sumRows3_add (n : Nat) (f g : List Nat → Int) :
    sumRows3 n (fun I => f I + g I) = sumRows3 n f + sumRows3 n g := by
  unfold sumRows3
  have h2 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then f [a, b] + g [a, b] else 0)) =
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then f [a, b] else 0)) +
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then g [a, b] else 0)) := by
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun a _ => ?_)
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun b _ => ?_)
    split <;> omega
  have h3 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
              if a < b ∧ b < c ∧ c ≠ f3Third n a b then f [a, b, c] + g [a, b, c] else 0))) =
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
              if a < b ∧ b < c ∧ c ≠ f3Third n a b then f [a, b, c] else 0))) +
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
              if a < b ∧ b < c ∧ c ≠ f3Third n a b then g [a, b, c] else 0))) := by
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun a _ => ?_)
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun b _ => ?_)
    rw [← sumRange_add_fn]
    refine sumRange_congr (fun c _ => ?_)
    split <;> omega
  rw [sumRange_add_fn, h2, h3]; dsimp only; omega

theorem sumRows3_mul_left (n : Nat) (c : Int) (f : List Nat → Int) :
    sumRows3 n (fun I => c * f I) = c * sumRows3 n f := by
  unfold sumRows3
  have h2 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then c * f [a, b] else 0)) =
            c * sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then f [a, b] else 0)) := by
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun a _ => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun b _ => ?_)
    split <;> simp
  have h3 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c0 =>
              if a < b ∧ b < c0 ∧ c0 ≠ f3Third n a b then c * f [a, b, c0] else 0))) =
            c * sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c0 =>
              if a < b ∧ b < c0 ∧ c0 ≠ f3Third n a b then f [a, b, c0] else 0))) := by
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun a _ => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun b _ => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun c0 _ => ?_)
    split <;> simp
  rw [sumRange_mul_left, h2, h3]; grind

theorem sumRows3_mul_right (n : Nat) (f : List Nat → Int) (c : Int) :
    sumRows3 n (fun I => f I * c) = sumRows3 n f * c := by
  have h : (fun I => f I * c) = (fun I => c * f I) := funext (fun I => Int.mul_comm _ _)
  rw [h, sumRows3_mul_left, Int.mul_comm]

theorem sumRows3_congr_valid (n : Nat) {f g : List Nat → Int}
    (h : ∀ I, isLineFreeSmall n I → f I = g I) :
    sumRows3 n f = sumRows3 n g := by
  unfold sumRows3
  have h0 : f [] = g [] := h [] trivial
  have h1 : sumRange (3^n) (fun a => f [a]) = sumRange (3^n) (fun a => g [a]) :=
    sumRange_congr (fun a ha => h [a] ha)
  have h2 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then f [a, b] else 0)) =
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then g [a, b] else 0)) := by
    refine sumRange_congr (fun a ha => sumRange_congr (fun b hb => ?_))
    split
    · rename_i hab; exact h [a, b] ⟨ha, hb, by omega⟩
    · rfl
  have h3 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
              if a < b ∧ b < c ∧ c ≠ f3Third n a b then f [a, b, c] else 0))) =
            sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
              if a < b ∧ b < c ∧ c ≠ f3Third n a b then g [a, b, c] else 0))) := by
    refine sumRange_congr (fun a ha => sumRange_congr (fun b hb => sumRange_congr (fun c hc => ?_)))
    split
    · rename_i hcond
      exact h [a, b, c] ⟨ha, hb, hc, by omega, by omega, by omega, fun heq => hcond.2.2 heq.symm⟩
    · rfl
  rw [h0, h1, h2, h3]

theorem sumRange_sumRows3_swap (M n : Nat) (f : Nat → List Nat → Int) :
    sumRange M (fun m => sumRows3 n (fun I => f m I)) =
    sumRows3 n (fun I => sumRange M (fun m => f m I)) := by
  induction M with
  | zero =>
    have h0 : sumRows3 n (fun _ => (0 : Int)) = 0 := by
      unfold sumRows3
      have z1 : sumRange (3^n) (fun _ => (0 : Int)) = 0 := sumRange_eq_zero (fun _ _ => rfl)
      have z2 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => if a < b then (0 : Int) else 0)) = 0 :=
        sumRange_eq_zero (fun a _ => sumRange_eq_zero (fun b _ => by split <;> rfl))
      have z3 : sumRange (3^n) (fun a => sumRange (3^n) (fun b => sumRange (3^n) (fun c =>
          if a < b ∧ b < c ∧ c ≠ f3Third n a b then (0 : Int) else 0))) = 0 :=
        sumRange_eq_zero (fun a _ => sumRange_eq_zero (fun b _ => sumRange_eq_zero (fun c _ => by split <;> rfl)))
      rw [z1, z2, z3]; rfl
    simp [sumRange, h0]
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRows3_add]
    refine sumRows3_congr_valid n (fun I _ => by rw [sumRange_succ])

theorem sumRows3_sq_expand (n : Nat) (v c : List Nat → Int) :
    (sumRows3 n (fun I => v I * c I)) * (sumRows3 n (fun J => v J * c J)) =
    sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * (c I * c J))) := by
  rw [← sumRows3_mul_right]
  refine sumRows3_congr_valid n (fun I _ => ?_)
  rw [← sumRows3_mul_left]
  refine sumRows3_congr_valid n (fun J _ => ?_)
  grind

theorem sumRange_single_val' {N k : Nat} (hk : k < N) (c : Int) :
    sumRange N (fun i => if i = k then c else 0) = c := by
  induction N with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRange k (fun i => if i = k then c else 0) = 0 :=
        sumRange_eq_zero (fun i hi => ite_eq_right (by omega))
      rw [hz, ite_eq_left rfl, Int.zero_add]
    · rw [ite_eq_right (fun h => hkm h.symm), ih (by omega), Int.add_zero]

theorem sumRows3_bilinear_opt (n K : Nat) (B : Nat → Nat → Int)
    (v : List Nat → Int) (f : List Nat → Option Nat)
    (hf : ∀ I, isLineFreeSmall n I → ∀ p, f I = some p → p < K) :
    sumRange K (fun p => sumRange K (fun q =>
      sumRows3 n (fun I => if f I == some p then v I else 0) *
      sumRows3 n (fun J => if f J == some q then v J else 0) * B p q)) =
    sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
      match f I, f J with
      | some p, some q => B p q
      | _, _ => 0)) := by
  have h1 : ∀ p q,
      sumRows3 n (fun I => if f I == some p then v I else 0) *
      sumRows3 n (fun J => if f J == some q then v J else 0) * B p q =
      sumRows3 n (fun I => sumRows3 n (fun J =>
        v I * v J * ((if f I == some p then (1 : Int) else 0) * (if f J == some q then (1 : Int) else 0) * B p q))) := by
    intro p q
    rw [Int.mul_assoc, ← sumRows3_mul_right]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [← sumRows3_mul_right, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    by_cases hI : f I == some p <;> by_cases hJ : f J == some q <;> simp [hI, hJ, Int.mul_assoc]
  have h2 : sumRange K (fun p => sumRange K (fun q =>
      sumRows3 n (fun I => if f I == some p then v I else 0) *
      sumRows3 n (fun J => if f J == some q then v J else 0) * B p q)) =
    sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
      sumRange K (fun p => sumRange K (fun q =>
        (if f I == some p then (1 : Int) else 0) * (if f J == some q then (1 : Int) else 0) * B p q)))) := by
    rw [sumRange_congr (fun p _ => sumRange_congr (fun q _ => h1 p q))]
    rw [sumRange_congr (fun p _ => sumRange_sumRows3_swap K n _), sumRange_sumRows3_swap K n _]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_congr (fun p _ => sumRange_sumRows3_swap K n _), sumRange_sumRows3_swap K n _]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun p _ => ?_)
    rw [← sumRange_mul_left]
  rw [h2]
  refine sumRows3_congr_valid n (fun I hI => sumRows3_congr_valid n (fun J hJ => ?_))
  congr 1
  cases hfI : f I with
  | none =>
    refine sumRange_eq_zero (fun p _ => sumRange_eq_zero (fun q _ => by simp))
  | some p0 =>
    have hp0 : p0 < K := hf I hI p0 hfI
    cases hfJ : f J with
    | none =>
      refine sumRange_eq_zero (fun p _ => sumRange_eq_zero (fun q _ => by simp))
    | some q0 =>
      have hq0 : q0 < K := hf J hJ q0 hfJ
      have hinner : ∀ p, p < K →
          sumRange K (fun q => (if (some p0 == some p) = true then (1 : Int) else 0) *
            (if (some q0 == some q) = true then (1 : Int) else 0) * B p q) =
          if p = p0 then B p0 q0 else 0 := by
        intro p _
        by_cases hpp : p = p0
        · subst hpp
          have hq : ∀ q, q < K →
              (if (some p == some p) = true then (1 : Int) else 0) *
              (if (some q0 == some q) = true then (1 : Int) else 0) * B p q =
              if q = q0 then B p q0 else 0 := by
            intro q _
            by_cases hqq : q = q0
            · subst hqq; simp
            · have hbf : (some q0 == some q) = false := beq_false_of_ne (fun h => hqq (Option.some.inj h).symm)
              simp [hqq, hbf]
          rw [sumRange_congr hq, sumRange_single_val' hq0, ite_eq_left rfl]
        · have hbf : (some p0 == some p) = false := beq_false_of_ne (fun h => hpp (Option.some.inj h).symm)
          rw [ite_eq_right hpp]
          exact sumRange_eq_zero (fun q _ => by simp [hbf])
      rw [sumRange_congr hinner, sumRange_single_val' hp0]

/-! ### Literal Soundness: Every True Cap Set `A ⊆ F_3^n` is `FeasibleL3PlusF3` -/

/-- Exact cap-set predicate on `A : Nat → Bool` over `F_3^n`. -/
def IsCapSetF3 (n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a b, a < 3 ^ n → b < 3 ^ n → a ≠ b → A a = true → A b = true → A (f3Third n a b) = false

/-- Exact Boolean indicator moment vector `indMu A U = ∏_{x ∈ U} 1_A(x)`. -/
def indMu (A : Nat → Bool) (U : List Nat) : Int :=
  if U.all A then 1 else 0

/-- **LITERAL SOUNDNESS THEOREM**: Every cap set `A ⊆ F_3^n` induces a feasible Order-3
    Lasserre (`L_3^+`) moment vector `indMu A` with objective equal to `|A|`. -/
theorem indicator_feasibleL3PlusF3 (n : Nat) (A : Nat → Bool) (hA : IsCapSetF3 n A) :
    FeasibleL3PlusF3 n 1 (indMu A) ∧
    sumObj3 n (indMu A) = sumRange (3 ^ n) (fun x => if A x then 1 else 0) := by
  refine ⟨⟨⟨by omega, rfl, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro U V hUV
    unfold indMu
    have hall : U.all A = V.all A := by
      cases h1 : U.all A <;> cases h2 : V.all A
      · rfl
      · exfalso
        have hU : ∀ x ∈ U, A x = true := fun x hx => List.all_eq_true.mp h2 x ((hUV x).mp hx)
        have := List.all_eq_true.mpr hU; rw [h1] at this; cases this
      · exfalso
        have hV : ∀ x ∈ V, A x = true := fun x hx => List.all_eq_true.mp h1 x ((hUV x).mpr hx)
        have := List.all_eq_true.mpr hV; rw [h2] at this; cases this
      · rfl
    rw [hall]
  · intro U a b ha hb hab haU hbU htU
    unfold indMu
    by_cases hall : U.all A = true
    · exfalso
      have hAa := List.all_eq_true.mp hall a haU
      have hAb := List.all_eq_true.mp hall b hbU
      have hAt := List.all_eq_true.mp hall (f3Third n a b) htU
      have hF := hA a b ha hb hab hAa hAb
      rw [hF] at hAt; cases hAt
    · simp [hall]
  · intro v
    have hmul : ∀ I J, indMu A (I ++ J) = indMu A I * indMu A J := by
      intro I J; unfold indMu; rw [List.all_append]
      cases I.all A <;> cases J.all A <;> decide
    unfold quadL3
    have hq : sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * indMu A (I ++ J))) =
              sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * (indMu A I * indMu A J))) :=
      sumRows3_congr_valid n (fun I _ => sumRows3_congr_valid n (fun J _ => by rw [hmul]))
    rw [hq, ← sumRows3_sq_expand]
    exact Lasserre2CapSetBarrier.sq_nonneg _
  · intro U; unfold indMu; split <;> omega
  · unfold sumObj3 indMu
    refine sumRange_congr (fun x _ => by simp)

/-! ## Section 2. Ideal Vanishing & Linear Objective of `muPG3` -/

private theorem mem_pairsOf_of_mem_ne {L : List Nat} {a b : Nat} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    (a, b) ∈ pairsOf L ∨ (b, a) ∈ pairsOf L := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [pairsOf, List.mem_append, List.mem_map]
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hab
      | tail _ hb' => left; left; exact ⟨b, hb', rfl⟩
    | tail _ ha' =>
      cases hb with
      | head => right; left; exact ⟨a, ha', rfl⟩
      | tail _ hb' =>
        cases ih ha' hb' with
        | inl h => left; right; exact h
        | inr h => right; right; exact h

private theorem elem_of_mem {z : Nat} {L : List Nat} (h : z ∈ L) : L.elem z = true := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.elem_cons]
    cases h with
    | head => simp
    | tail _ h' => rw [ih h']; cases z == x <;> rfl

theorem muPG3_line_zero (n : Nat) (U : List Nat) (a b : Nat) (_ha : a < 3 ^ n) (_hb : b < 3 ^ n)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∈ U) (htU : f3Third n a b ∈ U) :
    muPG3 n U = 0 := by
  unfold muPG3 muPG3Core
  have hS := canonSet U
  have haS : a ∈ canonSet U := (mem_canonSet a U).mpr haU
  have hbS : b ∈ canonSet U := (mem_canonSet b U).mpr hbU
  have htS : f3Third n a b ∈ canonSet U := (mem_canonSet (f3Third n a b) U).mpr htU
  have hT : f3Third n a b ∈ thirdsOf n (canonSet U) := by
    unfold thirdsOf
    cases mem_pairsOf_of_mem_ne haS hbS hab with
    | inl hp => exact List.mem_map.mpr ⟨(a, b), hp, rfl⟩
    | inr hp => exact List.mem_map.mpr ⟨(b, a), hp, f3Third_comm n b a⟩
  have hLine : hasF3LineBool n (canonSet U) = true := by
    unfold hasF3LineBool
    exact List.any_eq_true.mpr ⟨f3Third n a b, hT, elem_of_mem htS⟩
  rw [ite_eq_left hLine]

theorem sumObj3_muPG3 (n : Nat) :
    7 * sumObj3 n (muPG3 n) = (3 ^ n : Int) * 25412184 := by
  unfold sumObj3
  have hconst : ∀ N : Nat, sumRange N (fun _ => (3630312 : Int)) = (N : Int) * 3630312 := by
    intro N; induction N with
    | zero => rfl
    | succ m ih => rw [sumRange_succ, ih]; omega
  have hpow : ∀ k : Nat, ((3 ^ k : Nat) : Int) = (3 : Int) ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => rw [Nat.pow_succ, Int.pow_succ, ← ih]; omega
  have h1 : sumRange (3 ^ n) (fun x => muPG3 n [x]) = (3 ^ n : Int) * 3630312 := by
    rw [sumRange_congr (fun x _ => muPG3_singleton n x), hconst, hpow]
  rw [h1]; omega

/-! ## Section 3. The 6-Term `PG(n, 3)` Frame-Averaged Quadratic Form (`≥ 0`) -/

def linIndep2 (n u w : Nat) : Prop :=
  u ≠ 0 ∧ w ≠ 0 ∧ w ≠ u ∧ w ≠ f3Neg n u

instance (n u w : Nat) : Decidable (linIndep2 n u w) := by
  unfold linIndep2; infer_instance

/-- Direction index `0..7` of a triple `A` inside an ordered 2D linear frame `(u, w)` (`linIndep2 n u w`). -/
def linfIdxOpt (n u w : Nat) (A : RowAff) : Option Nat :=
  if A.size == 3 then
    let d0 := u; let d1 := f3Neg n u
    let d2 := w; let d3 := f3Neg n w
    let d4 := f3Add n u w; let d5 := f3Neg n d4
    let d6 := f3Sub n u w; let d7 := f3Neg n d6
    let inW (d : Nat) :=
      d == d0 || d == d1 || d == d2 || d == d3 || d == d4 || d == d5 || d == d6 || d == d7
    if inW A.d01 && inW A.d02 then
      if A.s3 == d0 then some 0
      else if A.s3 == d1 then some 1
      else if A.s3 == d2 then some 2
      else if A.s3 == d3 then some 3
      else if A.s3 == d4 then some 4
      else if A.s3 == d5 then some 5
      else if A.s3 == d6 then some 6
      else some 7
    else none
  else none

/-- Coordinate `0..8 = 3*y + z` of `x` in ordered affine 2-plane frame `(o, u, w)` (`pt y z = o + y*w + z*u`). -/
def planeCoordOpt (n o u w x : Nat) : Option Nat :=
  let o1 := f3Add n o w
  let o2 := f3Sub n o w
  if x == o then some 0
  else if x == f3Add n o u then some 1
  else if x == f3Sub n o u then some 2
  else if x == o1 then some 3
  else if x == f3Add n o1 u then some 4
  else if x == f3Sub n o1 u then some 5
  else if x == o2 then some 6
  else if x == f3Add n o2 u then some 7
  else if x == f3Sub n o2 u then some 8
  else none

/-- Flat `(o, t)` index `0..71` (`9*o + t`) of a triple `A` in ordered affine 2-plane frame `(o, u, w)`. -/
def planeOTIdxOpt (n o u w : Nat) (A : RowAff) : Option Nat :=
  if A.size == 3 then
    match planeCoordOpt n o u w A.p0, planeCoordOpt n o u w A.p1, planeCoordOpt n o u w A.p2 with
    | some c0, some c1, some c2 =>
      let ot := triToOT c0 c1 c2
      some (9 * ot.1 + ot.2)
    | _, _, _ => none
  else none

/-- Flat 72x72 entry wrapper around `qConv` (`k = 9*o + t`). -/
def qp72Entry (k1 k2 : Nat) : Int :=
  qConv (k1 / 9) (k2 / 9) (f3Sub2 (k1 % 9) (k2 % 9))

theorem quadQP72_flat_nonneg (w : Nat → Int) :
    0 ≤ sumRange 72 (fun k1 => sumRange 72 (fun k2 => w k1 * w k2 * qp72Entry k1 k2)) := by
  have hsplit : ∀ (f : Nat → Int),
      sumRange 72 f = sumRange 8 (fun o => sumRange 9 (fun t => f (9 * o + t))) := by
    intro f
    have hgen : ∀ m, sumRange (9 * m) f = sumRange m (fun o => sumRange 9 (fun t => f (9 * o + t))) := by
      intro m; induction m with
      | zero => rfl
      | succ m' ih =>
        have h9 : ∀ k, sumRange (9 * m' + k) f = sumRange (9 * m') f + sumRange k (fun t => f (9 * m' + t)) := by
          intro k; induction k with
          | zero => simp [sumRange]
          | succ k' ihk => rw [← Nat.add_assoc, sumRange_succ, ihk, Int.add_assoc]; rfl
        rw [Nat.mul_succ, h9 9, ih]
        symm; exact sumRange_succ m' (fun o => sumRange 9 (fun t => f (9 * o + t)))
    exact hgen 8
  rw [hsplit]
  have h1 : ∀ o1, o1 < 8 →
      sumRange 9 (fun t1 => sumRange 72 (fun k2 => w (9 * o1 + t1) * w k2 * qp72Entry (9 * o1 + t1) k2)) =
      sumRange 9 (fun t1 => sumRange 8 (fun o2 => sumRange 9 (fun t2 =>
        w (9 * o1 + t1) * w (9 * o2 + t2) * qConv o1 o2 (f3Sub2 t1 t2)))) := by
    intro o1 _
    refine sumRange_congr (fun t1 ht1 => ?_)
    rw [hsplit]
    refine sumRange_congr (fun o2 _ => sumRange_congr (fun t2 ht2 => ?_))
    unfold qp72Entry
    have hd1 : (9 * o1 + t1) / 9 = o1 := by omega
    have hm1 : (9 * o1 + t1) % 9 = t1 := by omega
    have hd2 : (9 * o2 + t2) / 9 = o2 := by omega
    have hm2 : (9 * o2 + t2) % 9 = t2 := by omega
    rw [hd1, hm1, hd2, hm2]
  rw [sumRange_congr h1]
  exact quadQP72_nonneg (fun o t => w (9 * o + t))

/-- The 6 frame-averaged non-negative quadratic forms whose sum equals `432 * quadL3 n (muPG3 n) v`. -/
def pg3FrameForm (n : Nat) (v : List Nat → Int) : Int :=
  let qEmpty := 93312 * (sumRows3 n (fun I => v I * c0List I)) * (sumRows3 n (fun I => v I * c0List I))
  let qFin := 432 * sumRange (3 ^ n) (fun z =>
    (sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I))) *
    (sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I))))
  let qInf := 216 * sumRange (3 ^ n) (fun d =>
    (sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I))) *
    (sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I))))
  let qLine := 72 * sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u =>
    if u ≠ 0 then
      quadQL18 (fun p => sumRows3 n (fun I =>
        if lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I) == some p then v I else 0))
    else 0))
  let qLinf := 9 * sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
    if linIndep2 n u w then
      quadQLi8 (fun i => sumRows3 n (fun I =>
        if linfIdxOpt n u w (mkRowAff n I) == some i then v I else 0))
    else 0))
  let qPlane := sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
    if linIndep2 n u w then
      sumRange 72 (fun k1 => sumRange 72 (fun k2 =>
        sumRows3 n (fun I => if planeOTIdxOpt n o u w (mkRowAff n I) == some k1 then v I else 0) *
        sumRows3 n (fun J => if planeOTIdxOpt n o u w (mkRowAff n J) == some k2 then v J else 0) *
        qp72Entry k1 k2))
    else 0)))
  qEmpty + qFin + qInf + qLine + qLinf + qPlane

theorem pg3FrameForm_nonneg (n : Nat) (v : List Nat → Int) : 0 ≤ pg3FrameForm n v := by
  unfold pg3FrameForm
  have h1 : 0 ≤ 93312 * (sumRows3 n (fun I => v I * c0List I)) * (sumRows3 n (fun I => v I * c0List I)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (Lasserre2CapSetBarrier.sq_nonneg _)
  have h2 : 0 ≤ 432 * sumRange (3 ^ n) (fun z =>
      (sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I))) *
      (sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I)))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2CapSetBarrier.sq_nonneg _))
  have h3 : 0 ≤ 216 * sumRange (3 ^ n) (fun d =>
      (sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I))) *
      (sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I)))) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => Lasserre2CapSetBarrier.sq_nonneg _))
  have h4 : 0 ≤ 72 * sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u =>
      if u ≠ 0 then
        quadQL18 (fun p => sumRows3 n (fun I =>
          if lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I) == some p then v I else 0))
      else 0)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by
      split; exact quadQL18_nonneg _; omega)))
  have h5 : 0 ≤ 9 * sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
      if linIndep2 n u w then
        quadQLi8 (fun i => sumRows3 n (fun I =>
          if linfIdxOpt n u w (mkRowAff n I) == some i then v I else 0))
      else 0)) :=
    Int.mul_nonneg (by decide) (sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by
      split; exact quadQLi8_nonneg _; omega)))
  have h6 : 0 ≤ sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
      if linIndep2 n u w then
        sumRange 72 (fun k1 => sumRange 72 (fun k2 =>
          sumRows3 n (fun I => if planeOTIdxOpt n o u w (mkRowAff n I) == some k1 then v I else 0) *
          sumRows3 n (fun J => if planeOTIdxOpt n o u w (mkRowAff n J) == some k2 then v J else 0) *
          qp72Entry k1 k2))
      else 0))) :=
    sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by
      split; exact quadQP72_flat_nonneg _; omega)))
  dsimp only; omega

/-! ### Exact Bilinear Kernel `kTotal n I J` of `pg3FrameForm` -/

def kEmpty (I J : List Nat) : Int := 93312 * (c0List I * c0List J)

def kFin (n : Nat) (I J : List Nat) : Int :=
  432 * sumRange (3 ^ n) (fun z => cFinAff z (mkRowAff n I) * cFinAff z (mkRowAff n J))

def kInf (n : Nat) (I J : List Nat) : Int :=
  216 * sumRange (3 ^ n) (fun d => cInfAff d (mkRowAff n I) * cInfAff d (mkRowAff n J))

def kLine (n : Nat) (I J : List Nat) : Int :=
  72 * sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u =>
    if u ≠ 0 then
      match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I),
            lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
      | some pI, some pJ => qlEntry pI pJ
      | _, _ => 0
    else 0))

def kLinf (n : Nat) (I J : List Nat) : Int :=
  9 * sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
    if linIndep2 n u w then
      match linfIdxOpt n u w (mkRowAff n I), linfIdxOpt n u w (mkRowAff n J) with
      | some i, some j => qliEntry i j
      | _, _ => 0
    else 0))

def kPlane (n : Nat) (I J : List Nat) : Int :=
  sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
    if linIndep2 n u w then
      match planeOTIdxOpt n o u w (mkRowAff n I), planeOTIdxOpt n o u w (mkRowAff n J) with
      | some k1, some k2 => qp72Entry k1 k2
      | _, _ => 0
    else 0)))

def kTotal (n : Nat) (I J : List Nat) : Int :=
  kEmpty I J + kFin n I J + kInf n I J + kLine n I J + kLinf n I J + kPlane n I J

/-! ## Section 4. Finite `F_3^1` / `F_3^2` Kernel-Verified Symmetry & Invariance Checks -/

private def qlSymmCheck : Bool :=
  checkAllNat 18 (fun a => checkAllNat 18 (fun b => decide (qlEntry a b = qlEntry b a)))
private theorem qlSymmCheck_true : qlSymmCheck = true := by decide

theorem qlEntry_symm {a b : Nat} (ha : a < 18) (hb : b < 18) : qlEntry a b = qlEntry b a := by
  have h1 := checkAllNat_spec qlSymmCheck_true a ha
  exact of_decide_eq_true (checkAllNat_spec h1 b hb)

theorem qlEntry_s3Swap01 {a b : Nat} (ha : a < 18) (hb : b < 18) :
    qlEntry (s3Swap01 a) (s3Swap01 b) = qlEntry a b := by
  have h1 := checkAllNat_spec qlS3InvCheck_true a ha
  have h2 := checkAllNat_spec h1 b hb
  exact (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).1).symm

theorem qlEntry_s3Cycle {a b : Nat} (ha : a < 18) (hb : b < 18) :
    qlEntry (s3Cycle a) (s3Cycle b) = qlEntry a b := by
  have h1 := checkAllNat_spec qlS3InvCheck_true a ha
  have h2 := checkAllNat_spec h1 b hb
  exact (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).2).symm

theorem qliEntry_symm (i j : Nat) : qliEntry i j = qliEntry j i := by
  unfold qliEntry
  by_cases hij : i = j <;> by_cases hd : i / 2 = j / 2 <;> simp [hij, hd, Eq.comm]

private def f3Sub2AntisymmCheck : Bool :=
  checkAllNat 9 (fun t1 => checkAllNat 9 (fun t2 =>
    decide (f3Sub2 0 (f3Sub2 t1 t2) = f3Sub2 t2 t1)))
private theorem f3Sub2AntisymmCheck_true : f3Sub2AntisymmCheck = true := by decide

theorem qp72Entry_symm {k1 k2 : Nat} (h1 : k1 < 72) (h2 : k2 < 72) :
    qp72Entry k1 k2 = qp72Entry k2 k1 := by
  unfold qp72Entry
  have ho1 : k1 / 9 < 8 := by omega
  have ho2 : k2 / 9 < 8 := by omega
  have ht1 : k1 % 9 < 9 := by omega
  have ht2 : k2 % 9 < 9 := by omega
  have hsub : f3Sub2 (k1 % 9) (k2 % 9) < 9 := by
    unfold f3Sub2; dsimp only
    have a : (3 + k1 % 9 / 3 - k2 % 9 / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    have b : (3 + k1 % 9 % 3 - k2 % 9 % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hs := checkAllNat_spec qConvSymCheck_true (k1 / 9) ho1
  have hs2 := checkAllNat_spec hs (k2 / 9) ho2
  have hs3 := of_decide_eq_true (checkAllNat_spec hs2 (f3Sub2 (k1 % 9) (k2 % 9)) hsub)
  have ha := checkAllNat_spec f3Sub2AntisymmCheck_true (k1 % 9) ht1
  have ha2 := of_decide_eq_true (checkAllNat_spec ha (k2 % 9) ht2)
  rw [hs3, ha2]

private theorem profIdxOf_lt (k t0 t1 t2 : Nat) (is4 : Bool) : profIdxOf k t0 t1 t2 is4 < 18 := by
  unfold profIdxOf; repeat (first | split | omega)

private theorem lineProfAff_lt (z0 z1 z2 u : Nat) (A : RowAff) {p : Nat}
    (hp : lineProfAff z0 z1 z2 u A = some p) : p < 18 := by
  unfold lineProfAff at hp
  cases hs : A.size with
  | zero => rw [hs] at hp; cases hp
  | succ k1 => cases k1 with
    | zero => rw [hs] at hp; cases hp
    | succ k2 => cases k2 with
      | zero =>
        rw [hs] at hp; dsimp only at hp
        by_cases hcond : ((z0 == A.p0 || z0 == A.p1 || z0 == A.t01) &&
                          (z1 == A.p0 || z1 == A.p1 || z1 == A.t01) &&
                          (z2 == A.p0 || z2 == A.p1 || z2 == A.t01)) = true
        · rw [ite_eq_left hcond] at hp; cases hp; exact profIdxOf_lt _ _ _ _ _
        · rw [ite_eq_right hcond] at hp; cases hp
      | succ k3 => cases k3 with
        | zero =>
          rw [hs] at hp; dsimp only at hp
          by_cases hcond : ((z0 == A.p0 || z0 == A.p1 || z0 == A.p2 || z0 == A.t01 || z0 == A.t02 || z0 == A.t12 || z0 == A.q0 || z0 == A.q1 || z0 == A.q2) &&
                            (z1 == A.p0 || z1 == A.p1 || z1 == A.p2 || z1 == A.t01 || z1 == A.t02 || z1 == A.t12 || z1 == A.q0 || z1 == A.q1 || z1 == A.q2) &&
                            (z2 == A.p0 || z2 == A.p1 || z2 == A.p2 || z2 == A.t01 || z2 == A.t02 || z2 == A.t12 || z2 == A.q0 || z2 == A.q1 || z2 == A.q2)) = true
          · rw [ite_eq_left hcond] at hp; cases hp; exact profIdxOf_lt _ _ _ _ _
          · rw [ite_eq_right hcond] at hp; cases hp
        | succ _ => rw [hs] at hp; cases hp

private theorem linfIdxOpt_lt (n u w : Nat) (A : RowAff) {i : Nat}
    (hi : linfIdxOpt n u w A = some i) : i < 8 := by
  unfold linfIdxOpt at hi; dsimp only at hi
  repeat (first | split at hi | (simp only [Option.some.injEq] at hi; omega) | cases hi)

private def triToOTRangeCheck : Bool :=
  checkAllNat 9 (fun a => checkAllNat 9 (fun b => checkAllNat 9 (fun c =>
    let ot := triToOT a b c
    decide (ot.1 < 8 ∧ ot.2 < 9))))
private theorem triToOTRangeCheck_true : triToOTRangeCheck = true := by decide

private theorem planeCoordOpt_lt (n o u w x : Nat) {c : Nat}
    (hc : planeCoordOpt n o u w x = some c) : c < 9 := by
  unfold planeCoordOpt at hc; dsimp only at hc
  repeat (first | split at hc | (simp only [Option.some.injEq] at hc; omega) | cases hc)

private theorem planeOTIdxOpt_lt (n o u w : Nat) (A : RowAff) {k : Nat}
    (hk : planeOTIdxOpt n o u w A = some k) : k < 72 := by
  unfold planeOTIdxOpt at hk
  split at hk
  · cases h0 : planeCoordOpt n o u w A.p0 with
    | none => rw [h0] at hk; cases hk
    | some c0 =>
      cases h1 : planeCoordOpt n o u w A.p1 with
      | none => rw [h0, h1] at hk; cases hk
      | some c1 =>
        cases h2 : planeCoordOpt n o u w A.p2 with
        | none => rw [h0, h1, h2] at hk; cases hk
        | some c2 =>
          rw [h0, h1, h2] at hk; simp only [Option.some.injEq] at hk
          have hr1 := checkAllNat_spec triToOTRangeCheck_true c0 (planeCoordOpt_lt n o u w A.p0 h0)
          have hr2 := checkAllNat_spec hr1 c1 (planeCoordOpt_lt n o u w A.p1 h1)
          have hr3 := of_decide_eq_true (checkAllNat_spec hr2 c2 (planeCoordOpt_lt n o u w A.p2 h2))
          omega
  · cases hk

/-- Expand `pg3FrameForm n v` into `sumRows3 I (sumRows3 J (v I * v J * kTotal n I J))`! -/
theorem pg3FrameForm_eq_sumRows3 (n : Nat) (v : List Nat → Int) :
    pg3FrameForm n v =
    sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kTotal n I J)) := by
  unfold pg3FrameForm; dsimp only
  have hmul_sr : ∀ (M : Nat) (A B : Int) (g : Nat → Int),
      A * sumRange M (fun i => B * g i) = B * (A * sumRange M g) := fun M A B g => by
    rw [sumRange_mul_left]; grind
  have hmul_sr2 : ∀ (M : Nat) (A B : Int) (g : Nat → Nat → Int),
      A * sumRange M (fun i => sumRange M (fun j => B * g i j)) =
      B * (A * sumRange M (fun i => sumRange M (fun j => g i j))) := fun M A B g => by
    have h1 : ∀ i, sumRange M (fun j => B * g i j) = B * sumRange M (fun j => g i j) :=
      fun i => sumRange_mul_left M B _
    rw [sumRange_congr (fun i _ => h1 i), sumRange_mul_left]; grind
  -- 1. qEmpty
  have hEmpty :
      93312 * sumRows3 n (fun I => v I * c0List I) * sumRows3 n (fun I => v I * c0List I) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kEmpty I J)) := by
    rw [Int.mul_assoc, sumRows3_sq_expand, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => by unfold kEmpty; grind)
  -- 2. qFin
  have hFin :
      432 * sumRange (3 ^ n) (fun z =>
        sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I)) *
        sumRows3 n (fun I => v I * cFinAff z (mkRowAff n I))) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kFin n I J)) := by
    rw [sumRange_congr (fun z _ => sumRows3_sq_expand n v (fun I => cFinAff z (mkRowAff n I)))]
    rw [sumRange_sumRows3_swap, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_sumRows3_swap, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    unfold kFin; exact hmul_sr (3 ^ n) 432 (v I * v J) _
  -- 3. qInf
  have hInf :
      216 * sumRange (3 ^ n) (fun d =>
        sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I)) *
        sumRows3 n (fun I => v I * cInfAff d (mkRowAff n I))) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kInf n I J)) := by
    rw [sumRange_congr (fun d _ => sumRows3_sq_expand n v (fun I => cInfAff d (mkRowAff n I)))]
    rw [sumRange_sumRows3_swap, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_sumRows3_swap, ← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    unfold kInf; exact hmul_sr (3 ^ n) 216 (v I * v J) _
  -- 4. qLine
  have hLine :
      72 * sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u =>
        if u ≠ 0 then
          quadQL18 (fun p => sumRows3 n (fun I =>
            if lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I) == some p then v I else 0))
        else 0)) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kLine n I J)) := by
    have hstep : ∀ o u,
        (if u ≠ 0 then
          quadQL18 (fun p => sumRows3 n (fun I =>
            if lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I) == some p then v I else 0))
         else 0) =
        sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
          (if u ≠ 0 then
            match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I),
                  lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
            | some pI, some pJ => qlEntry pI pJ
            | _, _ => 0
           else 0))) := by
      intro o u
      by_cases hu : u ≠ 0
      · rw [ite_eq_left hu]
        have hinner :
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              (if u ≠ 0 then
                match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I),
                      lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
                | some pI, some pJ => qlEntry pI pJ | _, _ => 0 else 0))) =
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I),
                    lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
              | some pI, some pJ => qlEntry pI pJ | _, _ => 0)) :=
          sumRows3_congr_valid n (fun I _ => sumRows3_congr_valid n (fun J _ => by rw [ite_eq_left hu]))
        rw [hinner]; unfold quadQL18
        exact sumRows3_bilinear_opt n 18 qlEntry v (fun I => lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I))
          (fun I _ p hp => lineProfAff_lt _ _ _ _ _ hp)
      · simp only [hu, ↓reduceIte, Int.mul_zero]
        have hz : ∀ (g : List Nat → Int), (∀ I, g I = 0) → sumRows3 n g = 0 := by
          intro g hg
          have h0 : sumRows3 n g = sumRows3 n (fun _ => (0 : Int)) := sumRows3_congr_valid n (fun I _ => hg I)
          rw [h0]; unfold sumRows3
          rw [sumRange_eq_zero (fun _ _ => rfl),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)))]
          rfl
        exact (hz _ (fun I => hz _ (fun J => rfl))).symm
    rw [sumRange_congr (fun o _ => sumRange_congr (fun u _ => hstep o u))]
    rw [sumRange_congr (fun o _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_congr (fun o _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    unfold kLine; exact hmul_sr2 (3 ^ n) 72 (v I * v J) _
  -- 5. qLinf
  have hLinf :
      9 * sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
        if linIndep2 n u w then
          quadQLi8 (fun i => sumRows3 n (fun I =>
            if linfIdxOpt n u w (mkRowAff n I) == some i then v I else 0))
        else 0)) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kLinf n I J)) := by
    have hstep : ∀ u w,
        (if linIndep2 n u w then
          quadQLi8 (fun i => sumRows3 n (fun I =>
            if linfIdxOpt n u w (mkRowAff n I) == some i then v I else 0))
         else 0) =
        sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
          (if linIndep2 n u w then
            match linfIdxOpt n u w (mkRowAff n I), linfIdxOpt n u w (mkRowAff n J) with
            | some i, some j => qliEntry i j
            | _, _ => 0
           else 0))) := by
      intro u w
      by_cases hi : linIndep2 n u w
      · rw [ite_eq_left hi]
        have hinner :
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              (if linIndep2 n u w then
                match linfIdxOpt n u w (mkRowAff n I), linfIdxOpt n u w (mkRowAff n J) with
                | some i, some j => qliEntry i j | _, _ => 0 else 0))) =
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              match linfIdxOpt n u w (mkRowAff n I), linfIdxOpt n u w (mkRowAff n J) with
              | some i, some j => qliEntry i j | _, _ => 0)) :=
          sumRows3_congr_valid n (fun I _ => sumRows3_congr_valid n (fun J _ => by rw [ite_eq_left hi]))
        rw [hinner]; unfold quadQLi8
        exact sumRows3_bilinear_opt n 8 qliEntry v (fun I => linfIdxOpt n u w (mkRowAff n I))
          (fun I _ i h => linfIdxOpt_lt n u w _ h)
      · simp only [hi, ↓reduceIte, Int.mul_zero]
        have hz : ∀ (g : List Nat → Int), (∀ I, g I = 0) → sumRows3 n g = 0 := by
          intro g hg
          have h0 : sumRows3 n g = sumRows3 n (fun _ => (0 : Int)) := sumRows3_congr_valid n (fun I _ => hg I)
          rw [h0]; unfold sumRows3
          rw [sumRange_eq_zero (fun _ _ => rfl),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)))]
          rfl
        exact (hz _ (fun I => hz _ (fun J => rfl))).symm
    rw [sumRange_congr (fun u _ => sumRange_congr (fun w _ => hstep u w))]
    rw [sumRange_congr (fun u _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_congr (fun u _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    unfold kLinf; exact hmul_sr2 (3 ^ n) 9 (v I * v J) _
  -- 6. qPlane
  have hPlane :
      sumRange (3 ^ n) (fun o => sumRange (3 ^ n) (fun u => sumRange (3 ^ n) (fun w =>
        if linIndep2 n u w then
          sumRange 72 (fun k1 => sumRange 72 (fun k2 =>
            sumRows3 n (fun I => if planeOTIdxOpt n o u w (mkRowAff n I) == some k1 then v I else 0) *
            sumRows3 n (fun J => if planeOTIdxOpt n o u w (mkRowAff n J) == some k2 then v J else 0) *
            qp72Entry k1 k2))
        else 0))) =
      sumRows3 n (fun I => sumRows3 n (fun J => v I * v J * kPlane n I J)) := by
    have hstep : ∀ o u w,
        (if linIndep2 n u w then
          sumRange 72 (fun k1 => sumRange 72 (fun k2 =>
            sumRows3 n (fun I => if planeOTIdxOpt n o u w (mkRowAff n I) == some k1 then v I else 0) *
            sumRows3 n (fun J => if planeOTIdxOpt n o u w (mkRowAff n J) == some k2 then v J else 0) *
            qp72Entry k1 k2))
         else 0) =
        sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
          (if linIndep2 n u w then
            match planeOTIdxOpt n o u w (mkRowAff n I), planeOTIdxOpt n o u w (mkRowAff n J) with
            | some k1, some k2 => qp72Entry k1 k2
            | _, _ => 0
           else 0))) := by
      intro o u w
      by_cases hi : linIndep2 n u w
      · rw [ite_eq_left hi]
        have hinner :
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              (if linIndep2 n u w then
                match planeOTIdxOpt n o u w (mkRowAff n I), planeOTIdxOpt n o u w (mkRowAff n J) with
                | some k1, some k2 => qp72Entry k1 k2 | _, _ => 0 else 0))) =
            sumRows3 n (fun I => sumRows3 n (fun J => v I * v J *
              match planeOTIdxOpt n o u w (mkRowAff n I), planeOTIdxOpt n o u w (mkRowAff n J) with
              | some k1, some k2 => qp72Entry k1 k2 | _, _ => 0)) :=
          sumRows3_congr_valid n (fun I _ => sumRows3_congr_valid n (fun J _ => by rw [ite_eq_left hi]))
        rw [hinner]
        exact sumRows3_bilinear_opt n 72 qp72Entry v (fun I => planeOTIdxOpt n o u w (mkRowAff n I))
          (fun I _ k h => planeOTIdxOpt_lt n o u w _ h)
      · simp only [hi, ↓reduceIte, Int.mul_zero]
        have hz : ∀ (g : List Nat → Int), (∀ I, g I = 0) → sumRows3 n g = 0 := by
          intro g hg
          have h0 : sumRows3 n g = sumRows3 n (fun _ => (0 : Int)) := sumRows3_congr_valid n (fun I _ => hg I)
          rw [h0]; unfold sumRows3
          rw [sumRange_eq_zero (fun _ _ => rfl),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)),
              sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => by split <;> rfl)))]
          rfl
        exact (hz _ (fun I => hz _ (fun J => rfl))).symm
    rw [sumRange_congr (fun o _ => sumRange_congr (fun u _ => sumRange_congr (fun w _ => hstep o u w)))]
    rw [sumRange_congr (fun o _ => sumRange_congr (fun u _ => sumRange_sumRows3_swap (3^n) n _))]
    rw [sumRange_congr (fun o _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    refine sumRows3_congr_valid n (fun I _ => ?_)
    rw [sumRange_congr (fun o _ => sumRange_congr (fun u _ => sumRange_sumRows3_swap (3^n) n _))]
    rw [sumRange_congr (fun o _ => sumRange_sumRows3_swap (3^n) n _), sumRange_sumRows3_swap (3^n) n _]
    refine sumRows3_congr_valid n (fun J _ => ?_)
    unfold kPlane
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun o _ => ?_)
    rw [← sumRange_mul_left]
    refine sumRange_congr (fun u _ => ?_)
    rw [← sumRange_mul_left]
  rw [hEmpty, hFin, hInf, hLine, hLinf, hPlane]
  rw [← sumRows3_add, ← sumRows3_add, ← sumRows3_add, ← sumRows3_add, ← sumRows3_add]
  refine sumRows3_congr_valid n (fun I _ => ?_)
  rw [← sumRows3_add, ← sumRows3_add, ← sumRows3_add, ← sumRows3_add, ← sumRows3_add]
  refine sumRows3_congr_valid n (fun J _ => by unfold kTotal; grind)

/-- Manifest symmetry of the frame-averaged kernel `kTotal n I J = kTotal n J I`! -/
theorem kTotal_symm (n : Nat) (I J : List Nat) : kTotal n I J = kTotal n J I := by
  unfold kTotal
  have h1 : kEmpty I J = kEmpty J I := by unfold kEmpty; grind
  have h2 : kFin n I J = kFin n J I := by
    unfold kFin; congr 1; exact sumRange_congr (fun _ _ => Int.mul_comm _ _)
  have h3 : kInf n I J = kInf n J I := by
    unfold kInf; congr 1; exact sumRange_congr (fun _ _ => Int.mul_comm _ _)
  have h4 : kLine n I J = kLine n J I := by
    unfold kLine; congr 1
    refine sumRange_congr (fun o _ => sumRange_congr (fun u _ => ?_))
    split
    · cases hI : lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n I) with
      | none => cases lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) <;> rfl
      | some pI =>
        cases hJ : lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
        | none => rfl
        | some pJ => exact qlEntry_symm (lineProfAff_lt _ _ _ _ _ hI) (lineProfAff_lt _ _ _ _ _ hJ)
    · rfl
  have h5 : kLinf n I J = kLinf n J I := by
    unfold kLinf; congr 1
    refine sumRange_congr (fun u _ => sumRange_congr (fun w _ => ?_))
    split
    · cases linfIdxOpt n u w (mkRowAff n I) with
      | none => cases linfIdxOpt n u w (mkRowAff n J) <;> rfl
      | some i =>
        cases linfIdxOpt n u w (mkRowAff n J) with
        | none => rfl
        | some j => exact qliEntry_symm i j
    · rfl
  have h6 : kPlane n I J = kPlane n J I := by
    unfold kPlane
    refine sumRange_congr (fun o _ => sumRange_congr (fun u _ => sumRange_congr (fun w _ => ?_)))
    split
    · cases hI : planeOTIdxOpt n o u w (mkRowAff n I) with
      | none => cases planeOTIdxOpt n o u w (mkRowAff n J) <;> rfl
      | some k1 =>
        cases hJ : planeOTIdxOpt n o u w (mkRowAff n J) with
        | none => rfl
        | some k2 => exact qp72Entry_symm (planeOTIdxOpt_lt n o u w _ hI) (planeOTIdxOpt_lt n o u w _ hJ)
    · rfl
  rw [h1, h2, h3, h4, h5, h6]

/-! ## Section 5. Exact Collapse `kTotal n I J = 216 * pg3Closed n I J` (`|I| ≤ |J| ≤ 3`) -/

private def findImg (φ : Nat → Nat) (z : Nat) : Nat → Option Nat
  | 0 => none
  | k' + 1 => if z == φ k' then some k' else findImg φ z k'

/-- Exact sum over `sumRange N` of a function supported on an injective image of `[0, M)`. -/
private theorem sumRange_supported_on_image {N M : Nat} (φ : Nat → Nat) (f : Nat → Int)
    (hφlt : ∀ c, c < M → φ c < N)
    (hinj : ∀ c1 c2, c1 < M → c2 < M → φ c1 = φ c2 → c1 = c2)
    (hsupp : ∀ z, z < N → (∀ c, c < M → z ≠ φ c) → f z = 0) :
    sumRange N f = sumRange M (fun c => f (φ c)) := by
  have hpt : ∀ z, z < N → f z = sumRange M (fun c => if z = φ c then f (φ c) else 0) := by
    intro z hz
    have hfs : ∀ k c, findImg φ z k = some c → c < k ∧ z = φ c := by
      intro k; induction k with
      | zero => intro c h; simp [findImg] at h
      | succ k' ih =>
        intro c h; unfold findImg at h
        by_cases he : z = φ k'
        · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨Nat.lt_succ_self k', he⟩
        · rw [beq_false_of_ne he] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases ih c h with ⟨hl, heq⟩; exact ⟨Nat.lt_succ_of_lt hl, heq⟩
    have hfn : ∀ k, findImg φ z k = none → ∀ c, c < k → z ≠ φ c := by
      intro k; induction k with
      | zero => intro _ c hc; omega
      | succ k' ih =>
        intro h c hc; unfold findImg at h
        by_cases he : z = φ k'
        · simp only [he, beq_self_eq_true, ↓reduceIte] at h; cases h
        · rw [beq_false_of_ne he] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          by_cases hck : c = k'
          · subst hck; exact he
          · exact ih h c (by omega)
    cases hf : findImg φ z M with
    | some c0 =>
      rcases hfs M c0 hf with ⟨hc0, hz0⟩
      rw [hz0]
      have hc : ∀ c, c < M → (if φ c0 = φ c then f (φ c) else 0) = (if c = c0 then f (φ c0) else 0) := by
        intro c hc
        by_cases hcc : c = c0
        · subst hcc; simp
        · have hne : φ c0 ≠ φ c := fun heq => hcc (hinj c0 c hc0 hc heq).symm
          rw [ite_eq_right hne, ite_eq_right hcc]
      rw [sumRange_congr hc, sumRange_single_val' hc0]
    | none =>
      have hnone := hfn M hf
      rw [hsupp z hz hnone]
      exact (sumRange_eq_zero (fun c hc => ite_eq_right (hnone c hc))).symm
  rw [sumRange_congr hpt, sumRange_swap]
  refine sumRange_congr (fun c hc => ?_)
  exact sumRange_single_val' (hφlt c hc) (f (φ c))

/-- Basis builders for `|I| = 2` (`[a, b]`) and `|I| = 3` (`[a, b, c]`) line-free rows! -/
private theorem basis_of_pair {n a b : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hab : a ≠ b) :
    let B := [f3Sub n b a]
    F3Indep n B ∧
    f3AffMap n a B 0 = a ∧ f3AffMap n a B 1 = b ∧ f3AffMap n a B 2 = f3Third n a b ∧
    f3LinComb n B 0 = 0 ∧ f3LinComb n B 1 = f3Sub n b a ∧ f3LinComb n B 2 = f3Sub n a b := by
  let w1 := f3Sub n b a
  have hI1 : F3Indep n [w1] :=
    f3Indep_extend (f3Indep_nil n) (f3Sub_lt n b a) (fun c hc => by
      simp at hc; subst hc; simp only [f3LinComb]
      intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h.symm).symm)
  have hl1 : f3LinComb n [w1] 1 = w1 := f3LinComb_append_pow n [] (fun _ h => nomatch h) w1 (f3Sub_lt n b a)
  have hl2 : f3LinComb n [w1] 2 = f3Sub n a b := by
    have h2 : f3LinComb n [w1] 2 = f3Neg n w1 := by simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n w1)]
    rw [h2, f3Neg_sub n b a ha]
  have hf1 : f3AffMap n a [w1] 1 = b := by
    unfold f3AffMap; rw [hl1]; dsimp only [w1]; unfold f3Sub
    rw [f3Add_comm n b (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n b hb]
  have hf2 : f3AffMap n a [w1] 2 = f3Third n a b := by
    have ht := f3AffMap_third n a [w1] ha hI1.1 0 1
    rw [f3AffMap_zero n a [w1] ha, hf1] at ht
    simpa [f3Third, f3Add, f3Neg] using ht.symm
  exact ⟨hI1, f3AffMap_zero n a [w1] ha, hf1, hf2, f3LinComb_zero n [w1], hl1, hl2⟩

private theorem basis_of_tri {n a b c : Nat} (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnl : f3Third n a b ≠ c) :
    let B := [f3Sub n b a, f3Sub n c a]
    let Φ := f3AffMap n a B
    let L := f3LinComb n B
    F3Indep n B ∧
    (Φ 0 = a ∧ Φ 1 = b ∧ Φ 2 = f3Third n a b ∧ Φ 3 = c ∧ Φ 4 = f3Para4 n b c a ∧
     Φ 5 = f3Para4 n a c b ∧ Φ 6 = f3Third n a c ∧ Φ 7 = f3Para4 n a b c ∧ Φ 8 = f3Third n b c) ∧
    (L 0 = 0 ∧ L 1 = f3Sub n b a ∧ L 2 = f3Sub n a b ∧ L 3 = f3Sub n c a ∧
     L 4 = f3Sum3 n a b c ∧ L 5 = f3Sub n c b ∧ L 6 = f3Sub n a c ∧
     L 7 = f3Sub n b c ∧ L 8 = f3Neg n (f3Sum3 n a b c)) := by
  let w1 := f3Sub n b a; let w2 := f3Sub n c a
  have hI1 : F3Indep n [w1] := (basis_of_pair ha hb hab).1
  have hnot2 : ∀ k, k < 3 ^ [w1].length → f3LinComb n [w1] k ≠ w2 := by
    intro k hk heq; simp at hk
    match k with
    | 0 => rw [f3LinComb_zero] at heq; exact hac ((f3Sub_eq_zero_iff hc ha).mp heq.symm).symm
    | 1 =>
      rw [(basis_of_pair ha hb hab).2.2.2.2.2.1] at heq
      have hsub := (f3Sub_eq_iff_add ha hb ha hc).mp heq
      rw [f3Add_comm n a c] at hsub
      exact hbc (f3Add_cancel_right hb hc hsub)
    | 2 =>
      rw [(basis_of_pair ha hb hab).2.2.2.2.2.2] at heq
      have hadd := (f3Sub_eq_iff_add hb ha ha hc).mp heq
      rw [f3Add_self_eq_neg] at hadd
      have hsum0 : f3Add n (f3Add n a b) c = 0 := by rw [f3Add_assoc, ← hadd, f3Add_neg_self]
      exact hnl ((f3Third_eq_iff ha hb hc).mpr hsum0)
    | _ + 3 => omega
  have hI2 : F3Indep n [w1, w2] := f3Indep_extend hI1 (f3Sub_lt n c a) hnot2
  let B := [w1, w2]
  have hf0 : f3AffMap n a B 0 = a := f3AffMap_zero n a B ha
  have hf1 : f3AffMap n a B 1 = b := by
    unfold f3AffMap
    have h1 : f3LinComb n B 1 = f3LinComb n [w1] 1 := f3LinComb_append_lt n [w1] hI1.1 w2 1 (f3Sub_lt n c a) (by simp)
    rw [h1]; exact (basis_of_pair ha hb hab).2.2.1
  have hf3 : f3AffMap n a B 3 = c := by
    unfold f3AffMap
    have h3 : f3LinComb n B 3 = w2 := f3LinComb_append_pow n [w1] hI1.1 w2 (f3Sub_lt n c a)
    rw [h3]; dsimp only [w2]; unfold f3Sub
    rw [f3Add_comm n c (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n c hc]
  -- All other 6 points and 8 directions follow instantaneously from f3AffMap_third/para4/sub/sum3!!
  have hft : ∀ x y, f3Third n (f3AffMap n a B x) (f3AffMap n a B y) = f3AffMap n a B (f3Third 2 x y) :=
    f3AffMap_third n a B ha hI2.1
  have hfp : ∀ x y z, f3Para4 n (f3AffMap n a B x) (f3AffMap n a B y) (f3AffMap n a B z) = f3AffMap n a B (f3Para4 2 x y z) :=
    f3AffMap_para4 n a B ha hI2.1
  have hfs : ∀ x y, f3Sub n (f3AffMap n a B x) (f3AffMap n a B y) = f3LinComb n B (f3Sub 2 x y) :=
    f3AffMap_sub n a B hI2.1
  have hfs3 : f3Sum3 n (f3AffMap n a B 0) (f3AffMap n a B 1) (f3AffMap n a B 3) = f3LinComb n B (f3Sum3 2 0 1 3) :=
    f3AffMap_sum3 n a B hI2.1 0 1 3
  have hf2 : f3AffMap n a B 2 = f3Third n a b := by have := hft 0 1; rw [hf0, hf1] at this; exact this.symm
  have hf6 : f3AffMap n a B 6 = f3Third n a c := by have := hft 0 3; rw [hf0, hf3] at this; exact this.symm
  have hf8 : f3AffMap n a B 8 = f3Third n b c := by have := hft 1 3; rw [hf1, hf3] at this; exact this.symm
  have hf4 : f3AffMap n a B 4 = f3Para4 n b c a := by have := hfp 1 3 0; rw [hf0, hf1, hf3] at this; exact this.symm
  have hf5 : f3AffMap n a B 5 = f3Para4 n a c b := by have := hfp 0 3 1; rw [hf0, hf1, hf3] at this; exact this.symm
  have hf7 : f3AffMap n a B 7 = f3Para4 n a b c := by have := hfp 0 1 3; rw [hf0, hf1, hf3] at this; exact this.symm
  have hl0 : f3LinComb n B 0 = 0 := f3LinComb_zero n B
  have hl1 : f3LinComb n B 1 = f3Sub n b a := by have := hfs 1 0; rw [hf1, hf0] at this; exact this.symm
  have hl2 : f3LinComb n B 2 = f3Sub n a b := by have := hfs 0 1; rw [hf0, hf1] at this; exact this.symm
  have hl3 : f3LinComb n B 3 = f3Sub n c a := by have := hfs 3 0; rw [hf3, hf0] at this; exact this.symm
  have hl6 : f3LinComb n B 6 = f3Sub n a c := by have := hfs 0 3; rw [hf0, hf3] at this; exact this.symm
  have hl5 : f3LinComb n B 5 = f3Sub n c b := by have := hfs 3 1; rw [hf3, hf1] at this; exact this.symm
  have hl7 : f3LinComb n B 7 = f3Sub n b c := by have := hfs 1 3; rw [hf1, hf3] at this; exact this.symm
  have hl4 : f3LinComb n B 4 = f3Sum3 n a b c := by rw [hf0, hf1, hf3] at hfs3; exact hfs3.symm
  have hl8 : f3LinComb n B 8 = f3Neg n (f3Sum3 n a b c) := by
    have := f3LinComb_neg n B hI2.1 4
    rw [hl4] at this
    simpa [B, f3Neg] using this
  exact ⟨hI2, ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩, ⟨hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩⟩

/-! ### Exact `S_3` Line-Frame Action & `GL(2, 3)` Plane-Frame Action (`by decide` on `F_3^1`/`F_3^2`) -/

private def lineProfS3F31Check : Bool :=
  let A := mkRowAff 1 [0, 1]
  checkAllNat 3 (fun o => checkAllNat 3 (fun u =>
    if u == 0 then true else
      let z0 := o; let z1 := f3Add 1 o u; let z2 := f3Sub 1 o u
      let p := lineProfAff z0 z1 z2 u A
      let pSw := lineProfAff z1 z0 z2 (f3Neg 1 u) A
      let pCy := lineProfAff z1 z2 z0 u A
      decide (pSw = p.map s3Swap01 ∧ pCy = p.map s3Cycle)))
private theorem lineProfS3F31Check_true : lineProfS3F31Check = true := by decide

private def lineProfS3F32Check : Bool :=
  let A := mkRowAff 2 [0, 1, 3]
  checkAllNat 9 (fun o => checkAllNat 9 (fun u =>
    if u == 0 then true else
      let z0 := o; let z1 := f3Add 2 o u; let z2 := f3Sub 2 o u
      let p := lineProfAff z0 z1 z2 u A
      let pSw := lineProfAff z1 z0 z2 (f3Neg 2 u) A
      let pCy := lineProfAff z1 z2 z0 u A
      decide (pSw = p.map s3Swap01 ∧ pCy = p.map s3Cycle)))
private theorem lineProfS3F32Check_true : lineProfS3F32Check = true := by decide

/-- Universal `S_3` line-profile equivariance for EVERY `n : Nat`, EVERY line-free `R` (`|R| ≤ 3`),
    and EVERY ordered affine line `(z0, z1, z2) = (o, o+u, o-u)` (`u ≠ 0`)! -/
private theorem lineProfAff_s3_all_n (n : Nat) (R : List Nat) (hR : isLineFreeSmall n R)
    (o u : Nat) (_ho : o < 3 ^ n) (hu : u < 3 ^ n) (hu0 : u ≠ 0) :
    let z0 := o; let z1 := f3Add n o u; let z2 := f3Sub n o u
    lineProfAff z1 z0 z2 (f3Neg n u) (mkRowAff n R) = (lineProfAff z0 z1 z2 u (mkRowAff n R)).map s3Swap01 ∧
    lineProfAff z1 z2 z0 u (mkRowAff n R) = (lineProfAff z0 z1 z2 u (mkRowAff n R)).map s3Cycle := by
  intro z0 z1 z2
  -- Helper: check if a list of 3 points falls in aff(R); if not, ALL 3 permutations return `none`!
  match R with
  | [] | [_] | _::_::_::_::_ => simp [mkRowAff, lineProfAff]
  | [a, b] =>
    rcases hR with ⟨ha, hb, hab⟩
    rcases basis_of_pair ha hb hab with ⟨hI1, hf0, hf1, hf2, hl0, hl1, hl2⟩
    let B := [f3Sub n b a]; let Φ := f3AffMap n a B; let L := f3LinComb n B
    -- Case split: is `z0` in `{a, b, t01}` AND `z1` in `{a, b, t01}`?
    -- If either fails, `inL z0 && inL z1 && inL z2` is false for ALL permutations of `(z0, z1, z2)`!
    let t01 := f3Third n a b
    let inL (z : Nat) := z == a || z == b || z == t01
    have hperm_inL : (inL z1 && inL z0 && inL z2) = (inL z0 && inL z1 && inL z2) ∧
                     (inL z1 && inL z2 && inL z0) = (inL z0 && inL z1 && inL z2) := by
      cases inL z0 <;> cases inL z1 <;> cases inL z2 <;> decide
    by_cases hin : (inL z0 && inL z1 && inL z2) = true
    · have hin' : inL z0 = true ∧ inL z1 = true := by
        cases h0 : inL z0 <;> cases h1 : inL z1 <;> simp [h0, h1] at hin; exact ⟨rfl, rfl⟩
      have hex : ∀ z, inL z = true → ∃ c, c < 3 ∧ Φ c = z := by
        intro z hz; simp only [inL, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with (rfl | rfl) | rfl
        · exact ⟨0, by decide, hf0⟩
        · exact ⟨1, by decide, hf1⟩
        · exact ⟨2, by decide, hf2⟩
      rcases hex z0 hin'.1 with ⟨c0, hc0, heq0⟩
      rcases hex z1 hin'.2 with ⟨c1, hc1, heq1⟩
      let u0 := f3Sub 1 c1 c0
      have hu0_lt : u0 < 3 := f3Sub_lt 1 c1 c0
      have hu_eq : L u0 = u := by
        have hsub := f3AffMap_sub n a B hI1.1 c1 c0
        change f3Sub n (Φ c1) (Φ c0) = L (f3Sub 1 c1 c0) at hsub
        rw [heq1, heq0] at hsub
        dsimp only [z1, z0] at hsub
        have hz10 : f3Sub n (f3Add n o u) o = u := by
          unfold f3Sub; rw [f3Add_comm n o u, f3Add_assoc, f3Add_neg_self, f3Add_zero n u hu]
        rw [hz10] at hsub; exact hsub.symm
      have hu0_ne : u0 ≠ 0 := by intro h0; rw [h0] at hu_eq; dsimp only [L] at hu_eq; rw [hl0] at hu_eq; exact hu0 hu_eq.symm
      have hz1_eq : z1 = Φ (f3Add 1 c0 u0) := by
        dsimp only [z1]; dsimp only [z0] at heq0; rw [← heq0, ← hu_eq]; unfold Φ L f3AffMap
        rw [f3Add_assoc, ← f3LinComb_add n B hI1.1 c0 u0]; rfl
      have hz2_eq : z2 = Φ (f3Sub 1 c0 u0) := by
        dsimp only [z2]; dsimp only [z0] at heq0; rw [← heq0, ← hu_eq]; unfold Φ L f3AffMap f3Sub
        rw [f3Add_assoc, ← f3LinComb_neg n B hI1.1 u0, show B.length = 1 from rfl, ← f3LinComb_add n B hI1.1 c0 (f3Neg 1 u0)]; rfl
      have hnu_eq : f3Neg n u = L (f3Neg 1 u0) := by rw [← hu_eq]; exact (f3LinComb_neg n B hI1.1 u0).symm
      -- Pull back all 3 `lineProfAff` calls to `F_3^1` via `Φ`!
      have hΦeq : ∀ x y, x < 3 → y < 3 → (Φ x == Φ y) = (x == y) := by
        intro x y hx hy; by_cases h : x = y
        · subst h; simp
        · rw [beq_false_of_ne (fun he => h (f3AffMap_inj hI1 hx hy he)), beq_false_of_ne h]
      have hA1 : mkRowAff n [a, b] = ⟨2, Φ 0, Φ 1, 0, Φ 2, 0, 0, 0, 0, 0, L 2, L 1, 0, 0, 0, 0, 0, 0⟩ := by
        unfold mkRowAff; dsimp only [Φ, L, B]; rw [hf0, hf1, hf2, hl1, hl2]
      have hlp : ∀ p0 p1 p2 d, p0 < 3 → p1 < 3 → p2 < 3 →
          lineProfAff (Φ p0) (Φ p1) (Φ p2) d (mkRowAff n [a, b]) =
          lineProfAff p0 p1 p2 0 (mkRowAff 1 [0, 1]) := by
        intro p0 p1 p2 d hp0 hp1 hp2
        rw [hA1]
        simp only [lineProfAff,
          hΦeq p0 0 hp0 (by decide), hΦeq p0 1 hp0 (by decide), hΦeq p0 2 hp0 (by decide),
          hΦeq p1 0 hp1 (by decide), hΦeq p1 1 hp1 (by decide), hΦeq p1 2 hp1 (by decide),
          hΦeq p2 0 hp2 (by decide), hΦeq p2 1 hp2 (by decide), hΦeq p2 2 hp2 (by decide)]
        rfl
      have hck := checkAllNat_spec (checkAllNat_spec lineProfS3F31Check_true c0 hc0) u0 hu0_lt
      rw [beq_false_of_ne hu0_ne] at hck; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
      have hl_irrel : ∀ p0 p1 p2 d1 d2, lineProfAff p0 p1 p2 d1 (mkRowAff 1 [0, 1]) = lineProfAff p0 p1 p2 d2 (mkRowAff 1 [0, 1]) := by
        intro _ _ _ _ _; rfl
      rw [← heq0, hz1_eq, hz2_eq,
          hlp c0 _ _ u hc0 (f3Add_lt 1 c0 u0) (f3Sub_lt 1 c0 u0),
          hlp _ c0 _ (f3Neg n u) (f3Add_lt 1 c0 u0) hc0 (f3Sub_lt 1 c0 u0),
          hlp _ _ c0 u (f3Add_lt 1 c0 u0) (f3Sub_lt 1 c0 u0) hc0]
      rw [hl_irrel _ _ _ 0 u0, hl_irrel _ _ _ 0 (f3Neg 1 u0)]
      exact hck
    · have h1 : lineProfAff z0 z1 z2 u (mkRowAff n [a, b]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inL z0 && inL z1 && inL z2) = true then _ else none) = none
        rw [ite_eq_right hin]
      have h2 : lineProfAff z1 z0 z2 (f3Neg n u) (mkRowAff n [a, b]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inL z1 && inL z0 && inL z2) = true then _ else none) = none
        rw [hperm_inL.1, ite_eq_right hin]
      have h3 : lineProfAff z1 z2 z0 u (mkRowAff n [a, b]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inL z1 && inL z2 && inL z0) = true then _ else none) = none
        rw [hperm_inL.2, ite_eq_right hin]
      rw [h1, h2, h3]; exact ⟨rfl, rfl⟩
  | [a, b, c] =>
    rcases hR with ⟨ha, hb, hc, hab, hac, hbc, hnl⟩
    rcases basis_of_tri ha hb hc hab hac hbc hnl with ⟨hI2, hF, hL⟩
    let B := [f3Sub n b a, f3Sub n c a]; let Φ := f3AffMap n a B; let L := f3LinComb n B
    let A := mkRowAff n [a, b, c]
    let inP (z : Nat) :=
      z == A.p0 || z == A.p1 || z == A.p2 ||
      z == A.t01 || z == A.t02 || z == A.t12 ||
      z == A.q0 || z == A.q1 || z == A.q2
    have hperm_inP : (inP z1 && inP z0 && inP z2) = (inP z0 && inP z1 && inP z2) ∧
                     (inP z1 && inP z2 && inP z0) = (inP z0 && inP z1 && inP z2) := by
      cases inP z0 <;> cases inP z1 <;> cases inP z2 <;> decide
    by_cases hin : (inP z0 && inP z1 && inP z2) = true
    · have hin' : inP z0 = true ∧ inP z1 = true := by
        cases h0 : inP z0 <;> cases h1 : inP z1 <;> simp [h0, h1] at hin; exact ⟨rfl, rfl⟩
      have hex : ∀ z, inP z = true → ∃ k, k < 9 ∧ Φ k = z := by
        intro z hz; simp only [inP, A, mkRowAff, Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
        · exact ⟨0, by decide, hF.1⟩
        · exact ⟨1, by decide, hF.2.1⟩
        · exact ⟨3, by decide, hF.2.2.2.1⟩
        · exact ⟨2, by decide, hF.2.2.1⟩
        · exact ⟨6, by decide, hF.2.2.2.2.2.2.1⟩
        · exact ⟨8, by decide, hF.2.2.2.2.2.2.2.2⟩
        · exact ⟨7, by decide, hF.2.2.2.2.2.2.2.1⟩
        · exact ⟨5, by decide, hF.2.2.2.2.2.1⟩
        · exact ⟨4, by decide, hF.2.2.2.2.1⟩
      rcases hex z0 hin'.1 with ⟨c0, hc0, heq0⟩
      rcases hex z1 hin'.2 with ⟨c1, hc1, heq1⟩
      let u0 := f3Sub 2 c1 c0
      have hu0_lt : u0 < 9 := f3Sub_lt 2 c1 c0
      have hu_eq : L u0 = u := by
        have hsub := f3AffMap_sub n a B hI2.1 c1 c0
        change f3Sub n (Φ c1) (Φ c0) = L (f3Sub 2 c1 c0) at hsub
        rw [heq1, heq0] at hsub
        dsimp only [z1, z0] at hsub
        have hz10 : f3Sub n (f3Add n o u) o = u := by
          unfold f3Sub; rw [f3Add_comm n o u, f3Add_assoc, f3Add_neg_self, f3Add_zero n u hu]
        rw [hz10] at hsub; exact hsub.symm
      have hu0_ne : u0 ≠ 0 := by intro h0; rw [h0] at hu_eq; dsimp only [L] at hu_eq; rw [hL.1] at hu_eq; exact hu0 hu_eq.symm
      have hz1_eq : z1 = Φ (f3Add 2 c0 u0) := by
        dsimp only [z1]; dsimp only [z0] at heq0; rw [← heq0, ← hu_eq]; unfold Φ L f3AffMap
        rw [f3Add_assoc, ← f3LinComb_add n B hI2.1 c0 u0]; rfl
      have hz2_eq : z2 = Φ (f3Sub 2 c0 u0) := by
        dsimp only [z2]; dsimp only [z0] at heq0; rw [← heq0, ← hu_eq]; unfold Φ L f3AffMap f3Sub
        rw [f3Add_assoc, ← f3LinComb_neg n B hI2.1 u0, show B.length = 2 from rfl, ← f3LinComb_add n B hI2.1 c0 (f3Neg 2 u0)]; rfl
      have hnu_eq : f3Neg n u = L (f3Neg 2 u0) := by rw [← hu_eq]; exact (f3LinComb_neg n B hI2.1 u0).symm
      have hΦeq : ∀ x y, x < 9 → y < 9 → (Φ x == Φ y) = (x == y) := by
        intro x y hx hy; by_cases h : x = y
        · subst h; simp
        · rw [beq_false_of_ne (fun he => h (f3AffMap_inj hI2 hx hy he)), beq_false_of_ne h]
      have hLeq : ∀ x y, x < 9 → y < 9 → (L x == L y) = (x == y) := by
        intro x y hx hy; by_cases h : x = y
        · subst h; simp
        · rw [beq_false_of_ne (fun he => h (hI2.2 x y hx hy he)), beq_false_of_ne h]
      have hA2 : mkRowAff n [a, b, c] = ⟨3, Φ 0, Φ 1, Φ 3, Φ 2, Φ 6, Φ 8, Φ 7, Φ 5, Φ 4,
          L 2, L 1, L 6, L 3, L 7, L 5, L 4, L 8⟩ := by
        unfold mkRowAff; dsimp only [Φ, L, B]
        rw [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2,
            hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
            hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2]
      have hlp : ∀ p0 p1 p2 d, p0 < 9 → p1 < 9 → p2 < 9 → d < 9 →
          lineProfAff (Φ p0) (Φ p1) (Φ p2) (L d) (mkRowAff n [a, b, c]) =
          lineProfAff p0 p1 p2 d (mkRowAff 2 [0, 1, 3]) := by
        intro p0 p1 p2 d hp0 hp1 hp2 hd
        rw [hA2]
        simp only [lineProfAff,
          hΦeq p0 0 hp0 (by decide), hΦeq p0 1 hp0 (by decide), hΦeq p0 3 hp0 (by decide),
          hΦeq p0 2 hp0 (by decide), hΦeq p0 6 hp0 (by decide), hΦeq p0 8 hp0 (by decide),
          hΦeq p0 7 hp0 (by decide), hΦeq p0 5 hp0 (by decide), hΦeq p0 4 hp0 (by decide),
          hΦeq p1 0 hp1 (by decide), hΦeq p1 1 hp1 (by decide), hΦeq p1 3 hp1 (by decide),
          hΦeq p1 2 hp1 (by decide), hΦeq p1 6 hp1 (by decide), hΦeq p1 8 hp1 (by decide),
          hΦeq p1 7 hp1 (by decide), hΦeq p1 5 hp1 (by decide), hΦeq p1 4 hp1 (by decide),
          hΦeq p2 0 hp2 (by decide), hΦeq p2 1 hp2 (by decide), hΦeq p2 3 hp2 (by decide),
          hΦeq p2 2 hp2 (by decide), hΦeq p2 6 hp2 (by decide), hΦeq p2 8 hp2 (by decide),
          hΦeq p2 7 hp2 (by decide), hΦeq p2 5 hp2 (by decide), hΦeq p2 4 hp2 (by decide),
          hLeq d 4 hd (by decide), hLeq d 8 hd (by decide)]
        rfl
      have hck := checkAllNat_spec (checkAllNat_spec lineProfS3F32Check_true c0 hc0) u0 hu0_lt
      rw [beq_false_of_ne hu0_ne] at hck; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hck
      rw [← heq0, hz1_eq, hz2_eq, hnu_eq, ← hu_eq,
          hlp c0 _ _ u0 hc0 (f3Add_lt 2 c0 u0) (f3Sub_lt 2 c0 u0) hu0_lt,
          hlp _ c0 _ (f3Neg 2 u0) (f3Add_lt 2 c0 u0) hc0 (f3Sub_lt 2 c0 u0) (f3Neg_lt 2 u0),
          hlp _ _ c0 u0 (f3Add_lt 2 c0 u0) (f3Sub_lt 2 c0 u0) hc0 hu0_lt]
      exact hck
    · have h1 : lineProfAff z0 z1 z2 u (mkRowAff n [a, b, c]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inP z0 && inP z1 && inP z2) = true then _ else none) = none
        rw [ite_eq_right hin]
      have h2 : lineProfAff z1 z0 z2 (f3Neg n u) (mkRowAff n [a, b, c]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inP z1 && inP z0 && inP z2) = true then _ else none) = none
        rw [hperm_inP.1, ite_eq_right hin]
      have h3 : lineProfAff z1 z2 z0 u (mkRowAff n [a, b, c]) = none := by
        unfold lineProfAff mkRowAff
        change (if (inP z1 && inP z2 && inP z0) = true then _ else none) = none
        rw [hperm_inP.2, ite_eq_right hin]
      rw [h1, h2, h3]; exact ⟨rfl, rfl⟩

/-- Exact 6-frame invariance of `qlEntry (lineProfAff ... I) (lineProfAff ... J)` on any affine line! -/
private theorem ql_six_frames_eq (n : Nat) (I J : List Nat) (hI : isLineFreeSmall n I) (hJ : isLineFreeSmall n J)
    (o u : Nat) (ho : o < 3 ^ n) (hu : u < 3 ^ n) (hu0 : u ≠ 0) :
    let val (o' u' : Nat) : Int :=
      match lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n I),
            lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n J) with
      | some pI, some pJ => qlEntry pI pJ
      | _, _ => 0
    let z0 := o; let z1 := f3Add n o u; let z2 := f3Sub n o u; let nu := f3Neg n u
    val z0 u + val z0 nu + val z1 u + val z1 nu + val z2 u + val z2 nu = 6 * val z0 u := by
  intro val z0 z1 z2 nu
  have hnu_lt : nu < 3 ^ n := f3Neg_lt n u
  have hnu0 : nu ≠ 0 := by
    intro h0; have h1 : f3Neg n u = 0 := h0
    have := f3Neg_neg n u hu; rw [h1, f3Neg_zero] at this; exact hu0 this.symm
  -- Arithmetic of the 6 ordered frames of `{z0, z1, z2}`!
  have hz0_add_nu : f3Add n z0 nu = z2 := rfl
  have hz0_sub_nu : f3Sub n z0 nu = z1 := by dsimp only [z0, z1, nu]; unfold f3Sub; rw [f3Neg_neg n u hu]
  have hz1_add_u : f3Add n z1 u = z2 := by
    dsimp only [z1, z2]; unfold f3Sub; rw [f3Add_assoc, f3Add_self_eq_neg]
  have hz1_sub_u : f3Sub n z1 u = z0 := by
    dsimp only [z1, z0]; unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n o ho]
  have hz1_add_nu : f3Add n z1 nu = z0 := hz1_sub_u
  have hz1_sub_nu : f3Sub n z1 nu = z2 := by
    dsimp only [z1, z2, nu]; unfold f3Sub; rw [f3Neg_neg n u hu, f3Add_assoc, f3Add_self_eq_neg]
  have hz2_add_u : f3Add n z2 u = z0 := by
    dsimp only [z2, z0]; unfold f3Sub; rw [f3Add_assoc, f3Add_comm n (f3Neg n u) u, f3Add_neg_self, f3Add_zero n o ho]
  have hz2_sub_u : f3Sub n z2 u = z1 := by
    dsimp only [z2, z1]; unfold f3Sub; rw [f3Add_assoc, f3Add_self_eq_neg, f3Neg_neg n u hu]
  have hz2_add_nu : f3Add n z2 nu = z1 := hz2_sub_u
  have hz2_sub_nu : f3Sub n z2 nu = z0 := by
    dsimp only [z2, z0, nu]; unfold f3Sub; rw [f3Neg_neg n u hu, f3Add_assoc, f3Add_comm n (f3Neg n u) u, f3Add_neg_self, f3Add_zero n o ho]
  -- Helper: swapping `z0 ↔ z1` (and `u ↦ -u`) preserves `val`, and cycling `(z0, z1, z2) ↦ (z1, z2, z0)` preserves `val`!
  have hSwap : ∀ o' u', o' < 3^n → u' < 3^n → u' ≠ 0 →
      val (f3Add n o' u') (f3Neg n u') = val o' u' := by
    intro o' u' ho' hu' hu'0
    dsimp only [val]
    have ha1 : f3Add n (f3Add n o' u') (f3Neg n u') = o' := by
      rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n o' ho']
    have hs1 : f3Sub n (f3Add n o' u') (f3Neg n u') = f3Sub n o' u' := by
      unfold f3Sub; rw [f3Neg_neg n u' hu', f3Add_assoc, f3Add_self_eq_neg]
    rw [ha1, hs1, (lineProfAff_s3_all_n n I hI o' u' ho' hu' hu'0).1,
        (lineProfAff_s3_all_n n J hJ o' u' ho' hu' hu'0).1]
    cases hpI : lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n I) with
    | none => rfl
    | some pI =>
      cases hpJ : lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n J) with
      | none => rfl
      | some pJ =>
        simp only [Option.map_some]
        exact qlEntry_s3Swap01 (lineProfAff_lt _ _ _ _ _ hpI) (lineProfAff_lt _ _ _ _ _ hpJ)
  have hCyc : ∀ o' u', o' < 3^n → u' < 3^n → u' ≠ 0 →
      val (f3Add n o' u') u' = val o' u' := by
    intro o' u' ho' hu' hu'0
    dsimp only [val]
    have ha1 : f3Add n (f3Add n o' u') u' = f3Sub n o' u' := by
      unfold f3Sub; rw [f3Add_assoc, f3Add_self_eq_neg]
    have hs1 : f3Sub n (f3Add n o' u') u' = o' := by
      unfold f3Sub; rw [f3Add_assoc, f3Add_neg_self, f3Add_zero n o' ho']
    rw [ha1, hs1, (lineProfAff_s3_all_n n I hI o' u' ho' hu' hu'0).2,
        (lineProfAff_s3_all_n n J hJ o' u' ho' hu' hu'0).2]
    cases hpI : lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n I) with
    | none => rfl
    | some pI =>
      cases hpJ : lineProfAff o' (f3Add n o' u') (f3Sub n o' u') u' (mkRowAff n J) with
      | none => rfl
      | some pJ =>
        simp only [Option.map_some]
        exact qlEntry_s3Cycle (lineProfAff_lt _ _ _ _ _ hpI) (lineProfAff_lt _ _ _ _ _ hpJ)
  have e1 : val z1 u = val z0 u := hCyc o u ho hu hu0
  have e2 : val z1 nu = val z0 u := hSwap o u ho hu hu0
  have e3 : val z2 u = val z0 u := by
    have h := hCyc z1 u (f3Add_lt n o u) hu hu0
    rw [hz1_add_u] at h; rw [h, e1]
  have e4 : val z0 nu = val z0 u := by
    have h := hCyc z1 nu (f3Add_lt n o u) hnu_lt hnu0
    rw [hz1_add_nu] at h; rw [h, e2]
  have e5 : val z2 nu = val z0 u := by
    have h := hCyc z0 nu ho hnu_lt hnu0
    rw [hz0_add_nu] at h; rw [h, e4]
  rw [e1, e2, e3, e4, e5]; omega

/-! ### Exact `F_3^2` `GL(2, 3)` Plane-Frame Invariance (`3,456` Kernel Checks!) -/

private def f32OpsMatchCheck : Bool :=
  checkAllNat 9 (fun a => checkAllNat 9 (fun b =>
    decide (f3Add 2 a b = f3Add2 a b ∧ f3Sub 2 a b = f3Sub2 a b)))
private theorem f32OpsMatchCheck_true : f32OpsMatchCheck = true := by decide

private def planeCoord2ShiftCheck : Bool :=
  checkAllNat 9 (fun o => checkAllNat 9 (fun u => checkAllNat 9 (fun w =>
    if !(u != 0 && w != 0 && w != u && w != f3Neg 2 u) then true
    else
      match planeCoordOpt 2 0 u w o with
      | none => false
      | some co =>
        checkAllNat 9 (fun x =>
          match planeCoordOpt 2 o u w x, planeCoordOpt 2 0 u w x with
          | some cx, some cx0 => decide (cx = f3Sub2 cx0 co)
          | _, _ => false))))
private theorem planeCoord2ShiftCheck_true : planeCoord2ShiftCheck = true := by decide

private def triToOTPermShiftCheck : Bool :=
  checkAllNat 9 (fun a => checkAllNat 9 (fun b => checkAllNat 9 (fun c =>
    if a == b || a == c || b == c || c == f3Third 2 a b then true
    else
      let ot := triToOT a b c
      let p1 := triToOT b a c
      let p2 := triToOT a c b
      decide (p1 = ot ∧ p2 = ot) &&
      checkAllNat 9 (fun s =>
        let ots := triToOT (f3Add2 a s) (f3Add2 b s) (f3Add2 c s)
        decide (ots.1 = ot.1 ∧ ots.2 = f3Add2 ot.2 s)))))
private theorem triToOTPermShiftCheck_true : triToOTPermShiftCheck = true := by decide

private def gl23Frames2 : List (Nat × Nat) :=
  (List.range 9).flatMap (fun u =>
    (List.range 9).filterMap (fun w =>
      if u != 0 && w != 0 && w != u && w != f3Neg 2 u then some (u, w) else none))

private def nonColTris2 : List (Nat × Nat × Nat) :=
  (List.range 9).flatMap (fun a =>
    (List.range 9).flatMap (fun b =>
      (List.range 9).filterMap (fun c =>
        if a < b && b < c && c != f3Third 2 a b then some (a, b, c) else none)))

private def qConvGL48Check : Bool :=
  let otA0 := triToOT 0 1 3
  gl23Frames2.all (fun (u, w) =>
    match planeCoordOpt 2 0 u w 0, planeCoordOpt 2 0 u w 1, planeCoordOpt 2 0 u w 3 with
    | some a0, some a1, some a2 =>
      let otA := triToOT a0 a1 a2
      nonColTris2.all (fun (c0, c1, c2) =>
        let otB0 := triToOT c0 c1 c2
        match planeCoordOpt 2 0 u w c0, planeCoordOpt 2 0 u w c1, planeCoordOpt 2 0 u w c2 with
        | some b0, some b1, some b2 =>
          let otB := triToOT b0 b1 b2
          decide (qConv otA.1 otB.1 (f3Sub2 otA.2 otB.2) = qConv otA0.1 otB0.1 (f3Sub2 otA0.2 otB0.2))
        | _, _, _ => false)
    | _, _, _ => false)
private theorem qConvGL48Check_true : qConvGL48Check = true := by decide

private def f3Sub2ShiftCheck : Bool :=
  checkAllNat 9 (fun t1 => checkAllNat 9 (fun t2 => checkAllNat 9 (fun s =>
    decide (f3Sub2 (f3Add2 t1 s) (f3Add2 t2 s) = f3Sub2 t1 t2 ∧
            f3Add2 t1 (f3Sub2 0 s) = f3Sub2 t1 s))))
private theorem f3Sub2ShiftCheck_true : f3Sub2ShiftCheck = true := by decide

private theorem triToOT_perm_all {a b c a' b' c' : Nat}
    (ha : a < 9) (hb : b < 9) (hc : c < 9)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnl : c ≠ f3Third 2 a b)
    (hperm : ([a, b, c] : List Nat).Perm [a', b', c']) :
    triToOT a' b' c' = triToOT a b c := by
  have h1 : ∀ x y z, x < 9 → y < 9 → z < 9 → x ≠ y → x ≠ z → y ≠ z → z ≠ f3Third 2 x y →
      triToOT y x z = triToOT x y z ∧ triToOT x z y = triToOT x y z := by
    intro x y z hx hy hz hxy hxz hyz hnl'
    have hck := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTPermShiftCheck_true x hx) y hy) z hz
    rw [beq_false_of_ne hxy, beq_false_of_ne hxz, beq_false_of_ne hyz, beq_false_of_ne hnl'] at hck
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact hck.1
  -- Enumerate all 6 permutations of `[a, b, c]` via membership of `a', b', c'`!
  have ha' : a' ∈ [a, b, c] := hperm.symm.subset (by simp)
  have hb' : b' ∈ [a, b, c] := hperm.symm.subset (by simp)
  have hc' : c' ∈ [a, b, c] := hperm.symm.subset (by simp)
  have hnd : ([a', b', c'] : List Nat).Nodup := hperm.nodup_iff.mp (by simp [hab, hac, hbc])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hab' : a' ≠ b' := hnd.1.1
  have hac' : a' ≠ c' := hnd.1.2
  have hbc' : b' ≠ c' := hnd.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb' hc'
  have hsw1 := (h1 a b c ha hb hc hab hac hbc hnl).1
  have hsw2 := (h1 a b c ha hb hc hab hac hbc hnl).2
  have hnl_bac : c ≠ f3Third 2 b a := by rw [f3Third_comm]; exact hnl
  have hnl_acb : b ≠ f3Third 2 a c := by
    intro heq; apply hnl; have := (f3Third_eq_iff ha hc hb).mp heq.symm
    rw [f3Add_assoc, f3Add_comm 2 c b, ← f3Add_assoc] at this
    exact ((f3Third_eq_iff ha hb hc).mpr this).symm
  have hnl_bca : a ≠ f3Third 2 b c := by
    intro heq; apply hnl; have := (f3Third_eq_iff (n := 2) (a := b) (b := c) (c := a) hb hc ha).mp heq.symm
    rw [f3Add_comm 2 (f3Add 2 b c) a, ← f3Add_assoc, f3Add_comm 2 a b, f3Add_comm 2 b a] at this
    exact ((f3Third_eq_iff (n := 2) (a := a) (b := b) (c := c) ha hb hc).mpr this).symm
  have hsw3 := (h1 b a c hb ha hc hab.symm hbc hac hnl_bac).2
  have hsw4 := (h1 a c b ha hc hb hac hab hbc.symm hnl_acb).1
  have hsw5 := (h1 b c a hb hc ha hbc hab.symm hac.symm hnl_bca).1
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab' | exact absurd rfl hac' | exact absurd rfl hbc'
    | rfl
    | exact hsw1 | exact hsw2
    | exact hsw3.trans hsw1 | exact hsw4.trans hsw2
    | exact hsw5.trans (hsw3.trans hsw1)

/-- For EVERY affine 2-frame `(o, u, w)` of `F_3^2` (`o < 9`, `linIndep2 2 u w`) and EVERY non-collinear
    triple `(c0, c1, c2)` in `F_3^2`, the plane kernel equals `qConv (triToOT 0 1 3) (triToOT c0 c1 c2)`! -/
private theorem plane_frame_f32_eq {o u w c0 c1 c2 : Nat}
    (ho : o < 9) (hu : u < 9) (hw : w < 9) (hli : linIndep2 2 u w)
    (hc0 : c0 < 9) (hc1 : c1 < 9) (hc2 : c2 < 9)
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) (hnl : f3Third 2 c0 c1 ≠ c2) :
    (match planeOTIdxOpt 2 o u w (mkRowAff 2 [0, 1, 3]),
           planeOTIdxOpt 2 o u w (mkRowAff 2 [c0, c1, c2]) with
     | some k1, some k2 => qp72Entry k1 k2
     | _, _ => 0)
    = qConv (triToOT 0 1 3).1 (triToOT c0 c1 c2).1 (f3Sub2 (triToOT 0 1 3).2 (triToOT c0 c1 c2).2) := by
  have hli_b : (u != 0 && w != 0 && w != u && w != f3Neg 2 u) = true := by
    simp [bne, beq_false_of_ne hli.1, beq_false_of_ne hli.2.1, beq_false_of_ne hli.2.2.1, beq_false_of_ne hli.2.2.2]
  -- Extract shift law from `planeCoord2ShiftCheck_true`!
  have hsh := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec planeCoord2ShiftCheck_true o ho) u hu) w hw
  rw [hli_b] at hsh; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsh
  cases hco : planeCoordOpt 2 0 u w o with
  | none => rw [hco] at hsh; cases hsh
  | some co =>
    rw [hco] at hsh; dsimp only at hsh
    have hco_lt : co < 9 := planeCoordOpt_lt 2 0 u w o hco
    have hcoord : ∀ x, x < 9 → ∃ cx0, cx0 < 9 ∧ planeCoordOpt 2 0 u w x = some cx0 ∧
        planeCoordOpt 2 o u w x = some (f3Sub2 cx0 co) := by
      intro x hx
      have hx' := checkAllNat_spec hsh x hx
      cases h1 : planeCoordOpt 2 o u w x with
      | none => rw [h1] at hx'; cases hx'
      | some cx =>
        cases h2 : planeCoordOpt 2 0 u w x with
        | none => rw [h1, h2] at hx'; cases hx'
        | some cx0 =>
          rw [h1, h2] at hx'; simp only [decide_eq_true_eq] at hx'
          exact ⟨cx0, planeCoordOpt_lt 2 0 u w x h2, rfl, by rw [← hx']⟩
    rcases hcoord 0 (by decide) with ⟨a0, ha0, ha0_0, ha0_o⟩
    rcases hcoord 1 (by decide) with ⟨a1, ha1, ha1_0, ha1_o⟩
    rcases hcoord 3 (by decide) with ⟨a2, ha2, ha2_0, ha2_o⟩
    rcases hcoord c0 hc0 with ⟨b0, hb0, hb0_0, hb0_o⟩
    rcases hcoord c1 hc1 with ⟨b1, hb1, hb1_0, hb1_o⟩
    rcases hcoord c2 hc2 with ⟨b2, hb2, hb2_0, hb2_o⟩
    -- Unfold `planeOTIdxOpt` and simplify `qp72Entry`!
    unfold planeOTIdxOpt mkRowAff
    simp only [beq_self_eq_true, ↓reduceIte, ha0_o, ha1_o, ha2_o, hb0_o, hb1_o, hb2_o]
    -- Show `qp72Entry (9*o1 + t1) (9*o2 + t2) = qConv o1 o2 (f3Sub2 t1 t2)`!
    have hqp : ∀ x0 x1 x2 y0 y1 y2, x0 < 9 → x1 < 9 → x2 < 9 → y0 < 9 → y1 < 9 → y2 < 9 →
        qp72Entry (9 * (triToOT x0 x1 x2).1 + (triToOT x0 x1 x2).2)
                  (9 * (triToOT y0 y1 y2).1 + (triToOT y0 y1 y2).2) =
        qConv (triToOT x0 x1 x2).1 (triToOT y0 y1 y2).1 (f3Sub2 (triToOT x0 x1 x2).2 (triToOT y0 y1 y2).2) := by
      intro x0 x1 x2 y0 y1 y2 hx0 hx1 hx2 hy0 hy1 hy2
      have rx := of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTRangeCheck_true x0 hx0) x1 hx1) x2 hx2)
      have ry := of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTRangeCheck_true y0 hy0) y1 hy1) y2 hy2)
      unfold qp72Entry
      have d1 : (9 * (triToOT x0 x1 x2).1 + (triToOT x0 x1 x2).2) / 9 = (triToOT x0 x1 x2).1 := by omega
      have m1 : (9 * (triToOT x0 x1 x2).1 + (triToOT x0 x1 x2).2) % 9 = (triToOT x0 x1 x2).2 := by omega
      have d2 : (9 * (triToOT y0 y1 y2).1 + (triToOT y0 y1 y2).2) / 9 = (triToOT y0 y1 y2).1 := by omega
      have m2 : (9 * (triToOT y0 y1 y2).1 + (triToOT y0 y1 y2).2) % 9 = (triToOT y0 y1 y2).2 := by omega
      rw [d1, m1, d2, m2]
    have hsub9 : ∀ x, x < 9 → f3Sub2 x co < 9 := fun x _ => by
      unfold f3Sub2; dsimp only
      have p1 : (3 + x / 3 - co / 3) % 3 < 3 := Nat.mod_lt _ (by decide)
      have p2 : (3 + x % 3 - co % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
      omega
    rw [hqp _ _ _ _ _ _ (hsub9 a0 ha0) (hsub9 a1 ha1) (hsub9 a2 ha2) (hsub9 b0 hb0) (hsub9 b1 hb1) (hsub9 b2 hb2)]
    -- Sort `(c0, c1, c2)` into `(s0, s1, s2)` with `s0 < s1 < s2`!
    have hsort : ∃ s0 s1 s2, s0 < s1 ∧ s1 < s2 ∧ s2 < 9 ∧ s2 ≠ f3Third 2 s0 s1 ∧
        ([c0, c1, c2] : List Nat).Perm [s0, s1, s2] := by
      have hnl' : c2 ≠ f3Third 2 c0 c1 := hnl.symm
      have hnl_120 : c0 ≠ f3Third 2 c1 c2 := fun heq => hnl' (by
        have h := (f3Third_eq_iff (n := 2) (a := c1) (b := c2) (c := c0) hc1 hc2 hc0).mp heq.symm
        rw [f3Add_comm 2 (f3Add 2 c1 c2) c0, ← f3Add_assoc] at h
        exact ((f3Third_eq_iff (n := 2) (a := c0) (b := c1) (c := c2) hc0 hc1 hc2).mpr h).symm)
      have hnl_021 : c1 ≠ f3Third 2 c0 c2 := fun heq => hnl' (by
        have h := (f3Third_eq_iff (n := 2) (a := c0) (b := c2) (c := c1) hc0 hc2 hc1).mp heq.symm
        rw [f3Add_assoc, f3Add_comm 2 c2 c1, ← f3Add_assoc] at h
        exact ((f3Third_eq_iff (n := 2) (a := c0) (b := c1) (c := c2) hc0 hc1 hc2).mpr h).symm)
      by_cases h01l : c0 < c1
      · by_cases h12l : c1 < c2
        · exact ⟨c0, c1, c2, h01l, h12l, hc2, hnl', List.Perm.refl _⟩
        · by_cases h02l : c0 < c2
          · exact ⟨c0, c2, c1, h02l, by omega, hc1, hnl_021, List.Perm.cons c0 (List.Perm.swap c2 c1 [])⟩
          · exact ⟨c2, c0, c1, by omega, h01l, hc1, by rw [f3Third_comm]; exact hnl_021,
              (List.Perm.cons c0 (List.Perm.swap c2 c1 [])).trans (List.Perm.swap c2 c0 [c1])⟩
      · by_cases h02l : c0 < c2
        · exact ⟨c1, c0, c2, by omega, h02l, hc2, by rw [f3Third_comm]; exact hnl', List.Perm.swap c1 c0 [c2]⟩
        · by_cases h12l : c1 < c2
          · exact ⟨c1, c2, c0, h12l, by omega, hc0, hnl_120,
              (List.Perm.swap c1 c0 [c2]).trans (List.Perm.cons c1 (List.Perm.swap c2 c0 []))⟩
          · exact ⟨c2, c1, c0, by omega, by omega, hc0, by rw [f3Third_comm]; exact hnl_120,
              ((List.Perm.swap c1 c0 [c2]).trans (List.Perm.cons c1 (List.Perm.swap c2 c0 []))).trans (List.Perm.swap c2 c1 [c0])⟩
    rcases hsort with ⟨s0, s1, s2, hs01, hs12, hs2, hsnl, hperm⟩
    -- Notice `planeCoordOpt 2 0 u w` is a linear bijection on `F_3^2`, so `(a0, a1, a2)` and `(b0, b1, b2)` are non-collinear!
    -- Apply `qConvGL48Check_true` to `(u, w)` and `(s0, s1, s2)`!
    have hmemF : (u, w) ∈ gl23Frames2 := by
      unfold gl23Frames2
      refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_filterMap.mpr ⟨w, List.mem_range.mpr hw, ?_⟩⟩
      rw [hli_b]; rfl
    have hmemT : (s0, s1, s2) ∈ nonColTris2 := by
      unfold nonColTris2
      refine List.mem_flatMap.mpr ⟨s0, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨s1, List.mem_range.mpr (by omega),
          List.mem_filterMap.mpr ⟨s2, List.mem_range.mpr hs2, ?_⟩⟩⟩
      have hcond : (s0 < s1 && s1 < s2 && s2 != f3Third 2 s0 s1) = true := by
        simp [hs01, hs12, bne, beq_false_of_ne hsnl]
      rw [hcond]; rfl
    have hgl := List.all_eq_true.mp qConvGL48Check_true (u, w) hmemF
    dsimp only at hgl; rw [ha0_0, ha1_0, ha2_0] at hgl; dsimp only at hgl
    have hglT := List.all_eq_true.mp hgl (s0, s1, s2) hmemT
    rcases hcoord s0 (by omega) with ⟨d0, hd0, hd0_0, _⟩
    rcases hcoord s1 (by omega) with ⟨d1, hd1, hd1_0, _⟩
    rcases hcoord s2 hs2 with ⟨d2, hd2, hd2_0, _⟩
    dsimp only at hglT; rw [hd0_0, hd1_0, hd2_0] at hglT; simp only [decide_eq_true_eq] at hglT
    -- Now cancel the shift `-co` on `(a0,a1,a2)` and `(b0,b1,b2)` using `triToOTPermShiftCheck_true` + `f3Sub2ShiftCheck_true`!
    -- Helper: `planeCoordOpt 2 0 u w` preserves non-collinearity!
    have hlin_nc : ∀ x0 x1 x2 y0 y1 y2, x0 < 9 → x1 < 9 → x2 < 9 →
        x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → x2 ≠ f3Third 2 x0 x1 →
        planeCoordOpt 2 0 u w x0 = some y0 → planeCoordOpt 2 0 u w x1 = some y1 → planeCoordOpt 2 0 u w x2 = some y2 →
        y0 ≠ y1 ∧ y0 ≠ y2 ∧ y1 ≠ y2 ∧ y2 ≠ f3Third 2 y0 y1 := by
      -- Pull back via `pt y z = y*w + z*u` (since `planeCoordOpt` is the exact inverse of `pt`!)
      intro x0 x1 x2 y0 y1 y2 hx0 hx1 hx2 hx01 hx02 hx12 hxnl hy0 hy1 hy2
      have hpt : ∀ x y, x < 9 → planeCoordOpt 2 0 u w x = some y →
          x = f3Add 2 (f3Scale 2 (y % 3) u) (f3Scale 2 (y / 3) w) := by
        have hck : checkAllNat 9 (fun u0 => checkAllNat 9 (fun w0 => checkAllNat 9 (fun x0 =>
            match planeCoordOpt 2 0 u0 w0 x0 with
            | none => true
            | some y0 => decide (x0 = f3Add 2 (f3Scale 2 (y0 % 3) u0) (f3Scale 2 (y0 / 3) w0))))) = true := by decide
        intro x y hx hp
        have h := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec hck u hu) w hw) x hx
        rw [hp] at h; exact of_decide_eq_true h
      have hx0e := hpt x0 y0 hx0 hy0; have hx1e := hpt x1 y1 hx1 hy1; have hx2e := hpt x2 y2 hx2 hy2
      refine ⟨fun h => hx01 (by rw [hx0e, hx1e, h]), fun h => hx02 (by rw [hx0e, hx2e, h]),
              fun h => hx12 (by rw [hx1e, hx2e, h]), fun h => hxnl ?_⟩
      -- If `y2 = f3Third 2 y0 y1`, then `x2 = f3Third 2 x0 x1` because `pt` is `f3LinComb 2 [u, w]`!
      have hpt_lc : ∀ y, f3Add 2 (f3Scale 2 (y % 3) u) (f3Scale 2 (y / 3) w) = f3LinComb 2 [u, w] y := by
        intro y; simp only [f3LinComb, f3Add_zero 2 _ (f3Scale_lt 2 _ w hw)]
        have hy9 : (y / 3) % 3 = y / 3 → True := fun _ => trivial
        congr 1; unfold f3Scale; rw [Nat.mod_mod]
      rw [hpt_lc] at hx0e hx1e hx2e
      have hB : ∀ v ∈ ([u, w] : List Nat), v < 3 ^ 2 := fun v hv => by simp at hv; rcases hv with rfl | rfl <;> assumption
      rw [hx2e, h, ← f3Third_eq_of_lt (r := 2) (m := 2) (Nat.le_refl 2) (planeCoordOpt_lt 2 0 u w x0 hy0) (planeCoordOpt_lt 2 0 u w x1 hy1)]
      rw [hx0e, hx1e]; unfold f3Third
      rw [← f3LinComb_add 2 [u, w] hB y0 y1, ← f3LinComb_neg 2 [u, w] hB]
      rfl
    have hncA := hlin_nc 0 1 3 a0 a1 a2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ha0_0 ha1_0 ha2_0
    have hncB := hlin_nc c0 c1 c2 b0 b1 b2 hc0 hc1 hc2 h01 h02 h12 hnl.symm hb0_0 hb1_0 hb2_0
    -- Shift invariance of `triToOT` by `s = f3Sub2 0 co`!
    let s := f3Sub2 0 co
    have hs_lt : s < 9 := by
      have hck : checkAllNat 9 (fun c => decide (f3Sub2 0 c < 9)) = true := by decide
      exact of_decide_eq_true (checkAllNat_spec hck co hco_lt)
    have hadd_s : ∀ x, x < 9 → f3Sub2 x co = f3Add2 x s := fun x hx =>
      (of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec f3Sub2ShiftCheck_true x hx) 0 (by decide)) co hco_lt)).2.symm
    have hsh_tri : ∀ x0 x1 x2, x0 < 9 → x1 < 9 → x2 < 9 →
        x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → x2 ≠ f3Third 2 x0 x1 →
        (triToOT (f3Sub2 x0 co) (f3Sub2 x1 co) (f3Sub2 x2 co)).1 = (triToOT x0 x1 x2).1 ∧
        (triToOT (f3Sub2 x0 co) (f3Sub2 x1 co) (f3Sub2 x2 co)).2 = f3Add2 (triToOT x0 x1 x2).2 s := by
      intro x0 x1 x2 hx0 hx1 hx2 h1 h2 h3 h4
      rw [hadd_s x0 hx0, hadd_s x1 hx1, hadd_s x2 hx2]
      have hck := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTPermShiftCheck_true x0 hx0) x1 hx1) x2 hx2
      rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4] at hck
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
      exact of_decide_eq_true (checkAllNat_spec hck.2 s hs_lt)
    have hshA := hsh_tri a0 a1 a2 ha0 ha1 ha2 hncA.1 hncA.2.1 hncA.2.2.1 hncA.2.2.2
    have hshB := hsh_tri b0 b1 b2 hb0 hb1 hb2 hncB.1 hncB.2.1 hncB.2.2.1 hncB.2.2.2
    have hrtA := of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTRangeCheck_true a0 ha0) a1 ha1) a2 ha2)
    have hrtB := of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec triToOTRangeCheck_true b0 hb0) b1 hb1) b2 hb2)
    have hsub_cancel : f3Sub2 (f3Add2 (triToOT a0 a1 a2).2 s) (f3Add2 (triToOT b0 b1 b2).2 s) =
                       f3Sub2 (triToOT a0 a1 a2).2 (triToOT b0 b1 b2).2 :=
      (of_decide_eq_true (checkAllNat_spec (checkAllNat_spec (checkAllNat_spec f3Sub2ShiftCheck_true _ hrtA.2) _ hrtB.2) s hs_lt)).1
    rw [hshA.1, hshA.2, hshB.1, hshB.2, hsub_cancel]
    -- Finally permute `[b0, b1, b2]` to `[d0, d1, d2]` and `[c0, c1, c2]` to `[s0, s1, s2]`!
    have hpermB : ([b0, b1, b2] : List Nat).Perm [d0, d1, d2] := by
      have hm := hperm.map (planeCoordOpt 2 0 u w)
      simp only [List.map_cons, List.map_nil, hb0_0, hb1_0, hb2_0, hd0_0, hd1_0, hd2_0] at hm
      -- Extract `Perm` under `Option.some`!
      have hsome_perm : ∀ {l1 l2 : List Nat}, (l1.map Option.some).Perm (l2.map Option.some) → l1.Perm l2 := by
        intro l1 l2 hp
        have hmap_id : ∀ l : List Nat, (l.map Option.some).map (fun o => o.getD 0) = l := by
          intro l; induction l with | nil => rfl | cons a tl ih => simp [ih]
        have := hp.map (fun o => o.getD 0)
        rw [hmap_id, hmap_id] at this
        exact this
      exact hsome_perm hm
    have hB_eq : triToOT b0 b1 b2 = triToOT d0 d1 d2 :=
      (triToOT_perm_all hb0 hb1 hb2 hncB.1 hncB.2.1 hncB.2.2.1 hncB.2.2.2 hpermB).symm
    have hC_eq : triToOT c0 c1 c2 = triToOT s0 s1 s2 :=
      (triToOT_perm_all hc0 hc1 hc2 h01 h02 h12 hnl.symm hperm).symm
    rw [hB_eq, hC_eq]
    exact hglT

/-! ### Exact Term-by-Term Collapse `kTotal n I J = 216 * pg3Closed n I J` (`|I| ≤ |J| ≤ 3`) -/

set_option maxHeartbeats 2000000 in
theorem kTotal_eq_pg3Closed (n : Nat) (I J : List Nat)
    (hI : isLineFreeSmall n I) (hJ : isLineFreeSmall n J) (hle : I.length ≤ J.length) :
    kTotal n I J = 216 * pg3Closed n I J := by
  -- Helper: evaluate a sum over `[0, 3^n)` supported on `Φ : F_3^r ↪ F_3^n` (`r = 1` or `2`).
  have hsum_aff1 : ∀ {a b : Nat} (ha : a < 3^n) (hb : b < 3^n) (hab : a ≠ b) (f : Nat → Int),
      (∀ z, z < 3^n → z ≠ a → z ≠ b → z ≠ f3Third n a b → f z = 0) →
      sumRange (3^n) f = f a + f b + f (f3Third n a b) := by
    intro a b ha hb hab f hsupp
    rcases basis_of_pair ha hb hab with ⟨hI1, hf0, hf1, hf2, _, _, _⟩
    let Φ := f3AffMap n a [f3Sub n b a]
    rw [sumRange_supported_on_image (M := 3) Φ f (fun _ _ => f3AffMap_lt n _ _ _)
      (fun c1 c2 h1 h2 he => f3AffMap_inj hI1 h1 h2 he)
      (fun z hz hnot => hsupp z hz (by rw [← hf0]; exact hnot 0 (by decide))
        (by rw [← hf1]; exact hnot 1 (by decide)) (by rw [← hf2]; exact hnot 2 (by decide)))]
    dsimp only [Φ]; simp only [sumRange, Int.zero_add, hf0, hf1, hf2]
  have hsum_dir1 : ∀ {a b : Nat} (ha : a < 3^n) (hb : b < 3^n) (hab : a ≠ b) (f : Nat → Int),
      f 0 = 0 → (∀ d, d < 3^n → d ≠ f3Sub n b a → d ≠ f3Sub n a b → f d = 0) →
      sumRange (3^n) f = f (f3Sub n b a) + f (f3Sub n a b) := by
    intro a b ha hb hab f hf0 hsupp
    rcases basis_of_pair ha hb hab with ⟨hI1, _, _, _, hl0, hl1, hl2⟩
    let L := f3LinComb n [f3Sub n b a]
    rw [sumRange_supported_on_image (M := 3) L f (fun _ _ => f3LinComb_lt n _ hI1.1 _)
      (fun c1 c2 h1 h2 he => hI1.2 c1 c2 h1 h2 he)
      (fun d hd hnot => hsupp d hd (by rw [← hl1]; exact hnot 1 (by decide)) (by rw [← hl2]; exact hnot 2 (by decide)))]
    dsimp only [L]; simp only [sumRange, Int.zero_add, hl0, hl1, hl2, hf0]
  have hsum_aff2 : ∀ {a b c : Nat} (ha : a < 3^n) (hb : b < 3^n) (hc : c < 3^n)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnl : f3Third n a b ≠ c) (f : Nat → Int),
      (∀ z, z < 3^n →
        z ≠ a → z ≠ b → z ≠ c → z ≠ f3Third n a b → z ≠ f3Third n a c → z ≠ f3Third n b c →
        z ≠ f3Para4 n a b c → z ≠ f3Para4 n a c b → z ≠ f3Para4 n b c a → f z = 0) →
      sumRange (3^n) f =
        sumRange 9 (fun k => f (f3AffMap n a [f3Sub n b a, f3Sub n c a] k)) := by
    intro a b c ha hb hc hab hac hbc hnl f hsupp
    rcases basis_of_tri ha hb hc hab hac hbc hnl with ⟨hI2, hF, _⟩
    exact sumRange_supported_on_image (M := 9) (f3AffMap n a [f3Sub n b a, f3Sub n c a]) f
      (fun _ _ => f3AffMap_lt n _ _ _) (fun c1 c2 h1 h2 he => f3AffMap_inj hI2 h1 h2 he)
      (fun z hz hnot => hsupp z hz
        (by rw [← hF.1]; exact hnot 0 (by decide))
        (by rw [← hF.2.1]; exact hnot 1 (by decide))
        (by rw [← hF.2.2.2.1]; exact hnot 3 (by decide))
        (by rw [← hF.2.2.1]; exact hnot 2 (by decide))
        (by rw [← hF.2.2.2.2.2.2.1]; exact hnot 6 (by decide))
        (by rw [← hF.2.2.2.2.2.2.2.2]; exact hnot 8 (by decide))
        (by rw [← hF.2.2.2.2.2.2.2.1]; exact hnot 7 (by decide))
        (by rw [← hF.2.2.2.2.2.1]; exact hnot 5 (by decide))
        (by rw [← hF.2.2.2.2.1]; exact hnot 4 (by decide)))
  have hsum_dir2 : ∀ {a b c : Nat} (ha : a < 3^n) (hb : b < 3^n) (hc : c < 3^n)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hnl : f3Third n a b ≠ c) (f : Nat → Int),
      f 0 = 0 →
      (∀ d, d < 3^n →
        d ≠ f3Sub n b a → d ≠ f3Sub n a b → d ≠ f3Sub n c a → d ≠ f3Sub n a c →
        d ≠ f3Sub n c b → d ≠ f3Sub n b c → d ≠ f3Sum3 n a b c → d ≠ f3Neg n (f3Sum3 n a b c) → f d = 0) →
      sumRange (3^n) f =
        sumRange 9 (fun k => f (f3LinComb n [f3Sub n b a, f3Sub n c a] k)) := by
    intro a b c ha hb hc hab hac hbc hnl f hf0 hsupp
    rcases basis_of_tri ha hb hc hab hac hbc hnl with ⟨hI2, _, hL⟩
    exact sumRange_supported_on_image (M := 9) (f3LinComb n [f3Sub n b a, f3Sub n c a]) f
      (fun _ _ => f3LinComb_lt n _ hI2.1 _) (fun c1 c2 h1 h2 he => hI2.2 c1 c2 h1 h2 he)
      (fun d hd hnot => by
        by_cases hd0 : d = 0
        · rw [hd0]; exact hf0
        · exact hsupp d hd
            (by rw [← hL.2.1]; exact hnot 1 (by decide))
            (by rw [← hL.2.2.1]; exact hnot 2 (by decide))
            (by rw [← hL.2.2.2.1]; exact hnot 3 (by decide))
            (by rw [← hL.2.2.2.2.2.2.1]; exact hnot 6 (by decide))
            (by rw [← hL.2.2.2.2.2.1]; exact hnot 5 (by decide))
            (by rw [← hL.2.2.2.2.2.2.2.1]; exact hnot 7 (by decide))
            (by rw [← hL.2.2.2.2.1]; exact hnot 4 (by decide))
            (by rw [← hL.2.2.2.2.2.2.2.2]; exact hnot 8 (by decide)))
  -- Dispatch on the 4 cases of `I` (`|I| = 0, 1, 2, 3`)!
  unfold kTotal pg3Closed
  match I with
  | [] =>
    have zFin : kFin n [] J = 0 := by unfold kFin; simp [mkRowAff, cFinAff, sumRange_eq_zero]
    have zInf : kInf n [] J = 0 := by unfold kInf; simp [mkRowAff, cInfAff, sumRange_eq_zero]
    have zLine : kLine n [] J = 0 := by
      unfold kLine; simp [mkRowAff, lineProfAff]
      rw [sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    have zLinf : kLinf n [] J = 0 := by
      unfold kLinf; simp [mkRowAff, linfIdxOpt]
      rw [sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    have zPlane : kPlane n [] J = 0 := by
      unfold kPlane; simp [mkRowAff, planeOTIdxOpt]
      exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl)))
    have hszI : (mkRowAff n []).size = 0 := rfl
    rw [zFin, zInf, zLine, zLinf, zPlane]; unfold kEmpty; dsimp only; rw [hszI]
    simp only [show ((0 : Nat) == 3) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_assoc]
    have hite0 : (if (mkRowAff n J).size < 2 then (0 : Int) else 0) = 0 := by split <;> rfl
    rw [hite0]; omega
  | [a] =>
    have ha : a < 3^n := hI
    have hFin : kFin n [a] J = 432 * (cFinAff a (mkRowAff n [a]) * cFinAff a (mkRowAff n J)) := by
      unfold kFin; congr 1
      have h1 : ∀ z, z < 3^n → cFinAff z (mkRowAff n [a]) * cFinAff z (mkRowAff n J) =
          if z = a then cFinAff a (mkRowAff n [a]) * cFinAff a (mkRowAff n J) else 0 := by
        intro z _; by_cases hza : z = a
        · subst hza; simp
        · simp [hza, cFinAff, mkRowAff, beq_false_of_ne hza]
      rw [sumRange_congr h1, sumRange_single_val' ha]
    have zInf : kInf n [a] J = 0 := by
      unfold kInf; simp [mkRowAff, cInfAff]
      rw [sumRange_eq_zero (fun _ _ => rfl)]; rfl
    have zLine : kLine n [a] J = 0 := by
      unfold kLine; simp [mkRowAff, lineProfAff]
      rw [sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    have zLinf : kLinf n [a] J = 0 := by
      unfold kLinf; simp [mkRowAff, linfIdxOpt]
      rw [sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    have zPlane : kPlane n [a] J = 0 := by
      unfold kPlane; simp [mkRowAff, planeOTIdxOpt]
      exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl)))
    have hszI : (mkRowAff n [a]).size = 1 := rfl
    have hp0I : (mkRowAff n [a]).p0 = a := rfl
    rw [hFin, zInf, zLine, zLinf, zPlane]; unfold kEmpty; dsimp only; rw [hszI, hp0I]
    simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_assoc]
    have hite0 : (if (mkRowAff n J).size < 2 then (0 : Int) else 0) = 0 := by split <;> rfl
    rw [hite0]; omega
  | [a, b] =>
    rcases hI with ⟨ha, hb, hab⟩
    rcases basis_of_pair ha hb hab with ⟨hI1, hf0, hf1, hf2, hl0, hl1, hl2⟩
    have hFin : kFin n [a, b] J = 432 * (
        cFinAff a (mkRowAff n [a, b]) * cFinAff a (mkRowAff n J) +
        cFinAff b (mkRowAff n [a, b]) * cFinAff b (mkRowAff n J) +
        cFinAff (f3Third n a b) (mkRowAff n [a, b]) * cFinAff (f3Third n a b) (mkRowAff n J)) := by
      unfold kFin; congr 1
      refine hsum_aff1 ha hb hab _ (fun z _ hza hzb hzt => ?_)
      simp [cFinAff, mkRowAff, beq_false_of_ne hza, beq_false_of_ne hzb, beq_false_of_ne hzt]
    have hInf : kInf n [a, b] J = 216 * (42 * (cInfAff (f3Sub n a b) (mkRowAff n J) + cInfAff (f3Sub n b a) (mkRowAff n J))) := by
      unfold kInf; congr 1
      have hd0 : cInfAff 0 (mkRowAff n [a, b]) * cInfAff 0 (mkRowAff n J) = 0 := by simp [cInfAff]
      rw [hsum_dir1 ha hb hab (fun d => cInfAff d (mkRowAff n [a, b]) * cInfAff d (mkRowAff n J)) hd0 (fun d _ hd1 hd2 => by
        simp [cInfAff, mkRowAff, beq_false_of_ne hd1, beq_false_of_ne hd2])]
      have hba_ne : f3Sub n b a ≠ 0 := by intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
      have hab_ne : f3Sub n a b ≠ 0 := by intro h; exact hab ((f3Sub_eq_zero_iff ha hb).mp h)
      simp only [cInfAff, mkRowAff, beq_false_of_ne hba_ne, beq_false_of_ne hab_ne, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
      omega
    have hLine : kLine n [a, b] J = 432 * (
        if (mkRowAff n J).size < 2 then 0
        else match lineProfAff a b (f3Third n a b) (f3Sub n b a) (mkRowAff n [a, b]),
                   lineProfAff a b (f3Third n a b) (f3Sub n b a) (mkRowAff n J) with
             | some pI, some pJ => qlEntry pI pJ
             | _, _ => 0) := by
      have hJsz : ¬ ((mkRowAff n J).size < 2) := by
        match J with
        | [] | [_] => simp at hle
        | [_, _] | [_, _, _] => simp [mkRowAff]
        | _::_::_::_::_ => exact False.elim hJ
      rw [ite_eq_right hJsz]
      unfold kLine
      -- Outer sum over `o` supported on `{a, b, t01}`!
      have ho_supp : ∀ o, o < 3^n → o ≠ a → o ≠ b → o ≠ f3Third n a b →
          sumRange (3^n) (fun u => if u ≠ 0 then
            match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n [a, b]),
                  lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
            | some pI, some pJ => qlEntry pI pJ | _, _ => 0 else 0) = 0 := by
        intro o _ hoa hob hot
        refine sumRange_eq_zero (fun u _ => ?_)
        split
        · simp [lineProfAff, mkRowAff, beq_false_of_ne hoa, beq_false_of_ne hob, beq_false_of_ne hot]
        · rfl
      rw [hsum_aff1 ha hb hab _ ho_supp]
      -- For each `o ∈ {a, b, t01}`, inner sum over `u` supported on `{b-a, a-b}`!
      have hu_supp : ∀ o, (o = a ∨ o = b ∨ o = f3Third n a b) →
          sumRange (3^n) (fun u => if u ≠ 0 then
            match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n [a, b]),
                  lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n J) with
            | some pI, some pJ => qlEntry pI pJ | _, _ => 0 else 0) =
          (match lineProfAff o (f3Add n o (f3Sub n b a)) (f3Sub n o (f3Sub n b a)) (f3Sub n b a) (mkRowAff n [a, b]),
                 lineProfAff o (f3Add n o (f3Sub n b a)) (f3Sub n o (f3Sub n b a)) (f3Sub n b a) (mkRowAff n J) with
           | some pI, some pJ => qlEntry pI pJ | _, _ => 0) +
          (match lineProfAff o (f3Add n o (f3Sub n a b)) (f3Sub n o (f3Sub n a b)) (f3Sub n a b) (mkRowAff n [a, b]),
                 lineProfAff o (f3Add n o (f3Sub n a b)) (f3Sub n o (f3Sub n a b)) (f3Sub n a b) (mkRowAff n J) with
           | some pI, some pJ => qlEntry pI pJ | _, _ => 0) := by
        intro o ho
        have hba_ne : f3Sub n b a ≠ 0 := by intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
        have hab_ne : f3Sub n a b ≠ 0 := by intro h; exact hab ((f3Sub_eq_zero_iff ha hb).mp h)
        rw [hsum_dir1 ha hb hab _ (by simp) (fun d hd hd1 hd2 => ?_)]
        · simp [hba_ne, hab_ne]
        · by_cases hd0 : d = 0
          · simp [hd0]
          · rw [ite_eq_left hd0]
            -- If `o + d ∈ {a, b, t01}` then `d = (o+d) - o ∈ {0, b-a, a-b}`, contradiction!
            have hnot_in : (f3Add n o d == a || f3Add n o d == b || f3Add n o d == f3Third n a b) = false := by
              have hne : ∀ x, (x = a ∨ x = b ∨ x = f3Third n a b) → f3Add n o d ≠ x := by
                intro x hx heq
                have hcx : ∃ c, c < 3 ∧ f3AffMap n a [f3Sub n b a] c = x := by
                  rcases hx with rfl | rfl | rfl
                  · exact ⟨0, by decide, hf0⟩
                  · exact ⟨1, by decide, hf1⟩
                  · exact ⟨2, by decide, hf2⟩
                have hco : ∃ c, c < 3 ∧ f3AffMap n a [f3Sub n b a] c = o := by
                  rcases ho with rfl | rfl | rfl
                  · exact ⟨0, by decide, hf0⟩
                  · exact ⟨1, by decide, hf1⟩
                  · exact ⟨2, by decide, hf2⟩
                rcases hcx with ⟨cx, hcx, rfl⟩; rcases hco with ⟨co, hco, rfl⟩
                have hsub := f3AffMap_sub n a [f3Sub n b a] hI1.1 cx co
                rw [← heq] at hsub
                have hz : f3Sub n (f3Add n (f3AffMap n a [f3Sub n b a] co) d) (f3AffMap n a [f3Sub n b a] co) = d := by
                  unfold f3Sub; rw [f3Add_comm n _ d, f3Add_assoc, f3Add_neg_self, f3Add_zero n d hd]
                rw [hz] at hsub
                change d = f3LinComb n [f3Sub n b a] (f3Sub 1 cx co) at hsub
                have hlt : f3Sub 1 cx co < 3 := f3Sub_lt 1 cx co
                match hsc : f3Sub 1 cx co with
                | 0 => rw [hsc, hl0] at hsub; exact hd0 hsub
                | 1 => rw [hsc, hl1] at hsub; exact hd1 hsub
                | 2 => rw [hsc, hl2] at hsub; exact hd2 hsub
                | _ + 3 => omega
              rw [beq_false_of_ne (hne a (Or.inl rfl)),
                  beq_false_of_ne (hne b (Or.inr (Or.inl rfl))),
                  beq_false_of_ne (hne (f3Third n a b) (Or.inr (Or.inr rfl)))]; rfl
            unfold lineProfAff mkRowAff; simp only [hnot_in, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hu_supp a (Or.inl rfl), hu_supp b (Or.inr (Or.inl rfl)), hu_supp (f3Third n a b) (Or.inr (Or.inr rfl))]
      have hba_ne : f3Sub n b a ≠ 0 := by intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h).symm
      have h6 := ql_six_frames_eq n [a, b] J ⟨ha, hb, hab⟩ hJ a (f3Sub n b a) ha (f3Sub_lt n b a) hba_ne
      have hab_add : f3Add n a (f3Sub n b a) = b := by
        unfold f3Sub; rw [f3Add_comm n b (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n b hb]
      have hab_sub : f3Sub n a (f3Sub n b a) = f3Third n a b := by
        have h2 : f3Add n (f3AffMap n a [f3Sub n b a] 0) (f3Neg n (f3LinComb n [f3Sub n b a] 1)) =
            f3AffMap n a [f3Sub n b a] 2 := by
          unfold f3AffMap
          rw [f3LinComb_zero, f3Add_zero n a ha, ← f3LinComb_neg n [f3Sub n b a] hI1.1]
          rfl
        rw [hf0, hl1, hf2] at h2; exact h2
      have hneg_ba : f3Neg n (f3Sub n b a) = f3Sub n a b := f3Neg_sub n b a ha
      dsimp only at h6
      rw [hab_add, hab_sub, hneg_ba] at h6
      rw [hab_add, hab_sub]
      omega
    have zLinf : kLinf n [a, b] J = 0 := by
      unfold kLinf; simp [mkRowAff, linfIdxOpt]
      rw [sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))]; rfl
    have zPlane : kPlane n [a, b] J = 0 := by
      unfold kPlane; simp [mkRowAff, planeOTIdxOpt]
      exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl)))
    have hszI : (mkRowAff n [a, b]).size = 2 := rfl
    have hp0I : (mkRowAff n [a, b]).p0 = a := rfl
    have hp1I : (mkRowAff n [a, b]).p1 = b := rfl
    have ht01I : (mkRowAff n [a, b]).t01 = f3Third n a b := rfl
    have hd01I : (mkRowAff n [a, b]).d01 = f3Sub n a b := rfl
    have hd10I : (mkRowAff n [a, b]).d10 = f3Sub n b a := rfl
    have hEq4 : ∀ (x0 x1 x2 x3 y0 y1 y2 y3 : Int),
        x0 = y0 → x1 = y1 → x2 = y2 → x3 = y3 →
        93312 * x0 + 432 * x1 + 216 * x2 + 432 * x3 + 0 + 0 =
        216 * (2 * (216 * y0 + y1 + y3 + 0 + 0) + y2) := by intros; subst_vars; omega
    rw [hFin, hInf, hLine, zLinf, zPlane]; unfold kEmpty; dsimp only
    rw [hszI, hp0I, hp1I, ht01I, hd01I, hd10I]
    simp only [show ((2 : Nat) == 3) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_assoc]
    refine hEq4 _ _ _ _ _ _ _ _ rfl rfl rfl ?_
    split
    · rfl
    · cases lineProfAff a b (f3Third n a b) (f3Sub n b a) (mkRowAff n [a, b]) <;>
      cases lineProfAff a b (f3Third n a b) (f3Sub n b a) (mkRowAff n J) <;> rfl
  | [a, b, c] =>
    rcases hI with ⟨ha, hb, hc, hab, hac, hbc, hnl⟩
    rcases basis_of_tri ha hb hc hab hac hbc hnl with ⟨hI2, hF, hL⟩
    let B := [f3Sub n b a, f3Sub n c a]; let Φ := f3AffMap n a B; let L := f3LinComb n B
    have hA2 : mkRowAff n [a, b, c] = ⟨3, Φ 0, Φ 1, Φ 3, Φ 2, Φ 6, Φ 8, Φ 7, Φ 5, Φ 4,
        L 2, L 1, L 6, L 3, L 7, L 5, L 4, L 8⟩ := by
      unfold mkRowAff; dsimp only [Φ, L, B]
      rw [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
          hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2,
          hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
          hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2]
    -- Because `|I| = 3 ≤ |J|`, `J` MUST ALSO BE A TRIPLE `[d, e, f]`!!
    match J with
    | [] | [_] | [_, _] => simp at hle
    | _::_::_::_::_ => exact False.elim hJ
    | [d, e, f] =>
      have hJ3 : isLineFreeSmall n [d, e, f] := hJ
      rcases hJ with ⟨hd, he, hf, hde, hdf, hef, hnlJ⟩
      -- 1. kFin
      have hFin : kFin n [a, b, c] [d, e, f] = 432 * (
          36 * (cFinAff a (mkRowAff n [d, e, f]) + cFinAff b (mkRowAff n [d, e, f]) + cFinAff c (mkRowAff n [d, e, f])) -
          6 * (cFinAff (f3Third n a b) (mkRowAff n [d, e, f]) + cFinAff (f3Third n a c) (mkRowAff n [d, e, f]) + cFinAff (f3Third n b c) (mkRowAff n [d, e, f])) +
          (cFinAff (f3Para4 n a b c) (mkRowAff n [d, e, f]) + cFinAff (f3Para4 n a c b) (mkRowAff n [d, e, f]) + cFinAff (f3Para4 n b c a) (mkRowAff n [d, e, f]))) := by
        unfold kFin; congr 1
        rw [hsum_aff2 ha hb hc hab hac hbc hnl _ (fun z _ h0 h1 h2 h3 h4 h5 h6 h7 h8 => by
          simp [cFinAff, mkRowAff, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8])]
        have hΦeq : ∀ x y, x < 9 → y < 9 → (Φ x == Φ y) = (x == y) := by
          intro x y hx hy; by_cases h : x = y
          · subst h; simp
          · rw [beq_false_of_ne (fun heq => h (f3AffMap_inj hI2 hx hy heq)), beq_false_of_ne h]
        have hval : ∀ k, k < 9 → cFinAff (Φ k) (mkRowAff n [a, b, c]) =
            match k with | 0 | 1 | 3 => 36 | 2 | 6 | 8 => -6 | _ => 1 := by
          intro k hk
          rw [hA2]
          simp only [cFinAff,
            hΦeq k 0 hk (by decide), hΦeq k 1 hk (by decide), hΦeq k 3 hk (by decide),
            hΦeq k 2 hk (by decide), hΦeq k 6 hk (by decide), hΦeq k 8 hk (by decide),
            hΦeq k 7 hk (by decide), hΦeq k 5 hk (by decide), hΦeq k 4 hk (by decide)]
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
          | _ + 9 => omega
        rw [sumRange_congr (fun k hk => by rw [show f3AffMap n a [f3Sub n b a, f3Sub n c a] k = Φ k from rfl, hval k hk])]
        simp only [sumRange, Int.zero_add]
        dsimp only [Φ, B]
        rw [hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
            hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2]
        omega
      -- 2. kInf
      have hInf : kInf n [a, b, c] [d, e, f] = 216 * (
          6 * (cInfAff (f3Sub n a b) (mkRowAff n [d, e, f]) + cInfAff (f3Sub n b a) (mkRowAff n [d, e, f]) +
               cInfAff (f3Sub n a c) (mkRowAff n [d, e, f]) + cInfAff (f3Sub n c a) (mkRowAff n [d, e, f]) +
               cInfAff (f3Sub n b c) (mkRowAff n [d, e, f]) + cInfAff (f3Sub n c b) (mkRowAff n [d, e, f])) -
          (cInfAff (f3Sum3 n a b c) (mkRowAff n [d, e, f]) + cInfAff (f3Neg n (f3Sum3 n a b c)) (mkRowAff n [d, e, f]))) := by
        unfold kInf; congr 1
        have hd0 : cInfAff 0 (mkRowAff n [a, b, c]) * cInfAff 0 (mkRowAff n [d, e, f]) = 0 := by simp [cInfAff]
        rw [hsum_dir2 ha hb hc hab hac hbc hnl (fun x => cInfAff x (mkRowAff n [a, b, c]) * cInfAff x (mkRowAff n [d, e, f])) hd0 (fun x _ h1 h2 h3 h4 h5 h6 h7 h8 => by
          simp [cInfAff, mkRowAff, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
                beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8])]
        have hLeq : ∀ x y, x < 9 → y < 9 → (L x == L y) = (x == y) := by
          intro x y hx hy; by_cases h : x = y
          · subst h; simp
          · rw [beq_false_of_ne (fun heq => h (hI2.2 x y hx hy heq)), beq_false_of_ne h]
        have hval : ∀ k, k < 9 → cInfAff (L k) (mkRowAff n [a, b, c]) =
            match k with | 0 => 0 | 4 | 8 => -1 | _ => 6 := by
          intro k hk
          rw [hA2]
          have hL0eq : (L k == 0) = (k == 0) := by
            have := hLeq k 0 hk (by decide); dsimp only [L, B] at this; rw [hL.1] at this; exact this
          simp only [cInfAff, hL0eq,
            hLeq k 1 hk (by decide), hLeq k 2 hk (by decide),
            hLeq k 3 hk (by decide), hLeq k 4 hk (by decide), hLeq k 5 hk (by decide),
            hLeq k 6 hk (by decide), hLeq k 7 hk (by decide), hLeq k 8 hk (by decide)]
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
          | _ + 9 => omega
        rw [sumRange_congr (fun k hk => by rw [show f3LinComb n [f3Sub n b a, f3Sub n c a] k = L k from rfl, hval k hk])]
        simp only [sumRange, Int.zero_add]
        dsimp only [L, B]
        rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1,
            hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2]
        omega
      -- 3. kLine (72 ordered line frames of P(I) = 12 lines x 6 frames!)
      have hLine : kLine n [a, b, c] [d, e, f] = 432 * (
          let A := mkRowAff n [a, b, c]; let B' := mkRowAff n [d, e, f]
          let addL (z0 z1 z2 u : Nat) : Int :=
            match lineProfAff z0 z1 z2 u A, lineProfAff z0 z1 z2 u B' with
            | some pI, some pJ => qlEntry pI pJ | _, _ => 0
          addL A.p0 A.p1 A.t01 A.d10 + addL A.p2 A.q2 A.q1 A.d10 + addL A.t02 A.q0 A.t12 A.d10 +
          addL A.p0 A.p2 A.t02 A.d20 + addL A.p1 A.q2 A.q0 A.d20 + addL A.t01 A.q1 A.t12 A.d20 +
          addL A.p1 A.p2 A.t12 A.d21 + addL A.p0 A.q1 A.q0 A.d21 + addL A.t01 A.q2 A.t02 A.d21 +
          addL A.p0 A.q2 A.t12 A.s3  + addL A.p1 A.q1 A.t02 A.s3  + addL A.p2 A.q0 A.t01 A.s3) := by
        unfold kLine
        let gL (o u : Nat) : Int :=
          if u ≠ 0 then
            match lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n [a, b, c]),
                  lineProfAff o (f3Add n o u) (f3Sub n o u) u (mkRowAff n [d, e, f]) with
            | some pI, some pJ => qlEntry pI pJ | _, _ => 0
          else 0
        have ho_supp : ∀ o, o < 3^n →
            o ≠ a → o ≠ b → o ≠ c → o ≠ f3Third n a b → o ≠ f3Third n a c → o ≠ f3Third n b c →
            o ≠ f3Para4 n a b c → o ≠ f3Para4 n a c b → o ≠ f3Para4 n b c a →
            sumRange (3^n) (fun u => gL o u) = 0 := by
          intro o _ h0 h1 h2 h3 h4 h5 h6 h7 h8
          refine sumRange_eq_zero (fun u _ => ?_)
          dsimp only [gL]; split
          · simp [lineProfAff, mkRowAff, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                  beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                  beq_false_of_ne h6, beq_false_of_ne h7, beq_false_of_ne h8]
          · rfl
        have hstep1 : sumRange (3^n) (fun o => sumRange (3^n) (fun u => gL o u)) =
            sumRange 9 (fun k => sumRange (3^n) (fun u => gL (Φ k) u)) :=
          hsum_aff2 ha hb hc hab hac hbc hnl _ ho_supp
        have hu_supp : ∀ k, k < 9 → sumRange (3^n) (fun u => gL (Φ k) u) = sumRange 9 (fun m => gL (Φ k) (L m)) := by
          intro k hk
          refine hsum_dir2 ha hb hc hab hac hbc hnl (fun u => gL (Φ k) u) (by simp [gL]) (fun u hu h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
          by_cases hu0 : u = 0
          · simp [gL, hu0]
          · dsimp only [gL]; rw [ite_eq_left hu0]
            -- If `Φ k + u ∈ P(I)`, then `u = Φ c - Φ k = L(c - k)` for some `c < 9`, contradicting `h1..h8`!
            have hnot_in : ∀ c0, c0 < 9 → f3Add n (Φ k) u ≠ Φ c0 := by
              intro c0 hc0 heq
              have hsub := f3AffMap_sub n a B hI2.1 c0 k
              change f3Sub n (Φ c0) (Φ k) = L (f3Sub 2 c0 k) at hsub
              rw [← heq] at hsub
              have hz : f3Sub n (f3Add n (Φ k) u) (Φ k) = u := by
                unfold f3Sub; rw [f3Add_comm n _ u, f3Add_assoc, f3Add_neg_self, f3Add_zero n u hu]
              rw [hz] at hsub
              dsimp only [L, B] at hsub
              have hlt : f3Sub 2 c0 k < 9 := f3Sub_lt 2 c0 k
              match hsc : f3Sub 2 c0 k with
              | 0 => rw [hsc, hL.1] at hsub; exact hu0 hsub
              | 1 => rw [hsc, hL.2.1] at hsub; exact h1 hsub
              | 2 => rw [hsc, hL.2.2.1] at hsub; exact h2 hsub
              | 3 => rw [hsc, hL.2.2.2.1] at hsub; exact h3 hsub
              | 4 => rw [hsc, hL.2.2.2.2.1] at hsub; exact h7 hsub
              | 5 => rw [hsc, hL.2.2.2.2.2.1] at hsub; exact h5 hsub
              | 6 => rw [hsc, hL.2.2.2.2.2.2.1] at hsub; exact h4 hsub
              | 7 => rw [hsc, hL.2.2.2.2.2.2.2.1] at hsub; exact h6 hsub
              | 8 => rw [hsc, hL.2.2.2.2.2.2.2.2] at hsub; exact h8 hsub
              | _ + 9 => omega
            rw [hA2]
            unfold lineProfAff
            simp only [beq_false_of_ne (hnot_in 0 (by decide)), beq_false_of_ne (hnot_in 1 (by decide)),
                beq_false_of_ne (hnot_in 3 (by decide)), beq_false_of_ne (hnot_in 2 (by decide)),
                beq_false_of_ne (hnot_in 6 (by decide)), beq_false_of_ne (hnot_in 8 (by decide)),
                beq_false_of_ne (hnot_in 7 (by decide)), beq_false_of_ne (hnot_in 5 (by decide)),
                beq_false_of_ne (hnot_in 4 (by decide)), Bool.or_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hstep1, sumRange_congr hu_supp]
        -- Group the `9 x 8 = 72` nonzero pairs `(k, m)` into the 12 affine lines × 6 frames!
        have hnz : ∀ m, 0 < m → m < 9 → L m ≠ 0 := by
          intro m hm0 hm9 heq; dsimp only [L, B] at heq; rw [← hL.1] at heq
          have := hI2.2 m 0 (by simp; omega) (by simp) heq; omega
        have h6L : ∀ k0 m0, k0 < 9 → 0 < m0 → m0 < 9 →
            gL (Φ k0) (L m0) + gL (Φ k0) (L (f3Neg 2 m0)) +
            gL (Φ (f3Add 2 k0 m0)) (L m0) + gL (Φ (f3Add 2 k0 m0)) (L (f3Neg 2 m0)) +
            gL (Φ (f3Sub 2 k0 m0)) (L m0) + gL (Φ (f3Sub 2 k0 m0)) (L (f3Neg 2 m0)) =
            6 * match lineProfAff (Φ k0) (Φ (f3Add 2 k0 m0)) (Φ (f3Sub 2 k0 m0)) (L m0) (mkRowAff n [a, b, c]),
                      lineProfAff (Φ k0) (Φ (f3Add 2 k0 m0)) (Φ (f3Sub 2 k0 m0)) (L m0) (mkRowAff n [d, e, f]) with
                | some pI, some pJ => qlEntry pI pJ | _, _ => 0 := by
          intro k0 m0 _ hm0 hm9
          have hne := hnz m0 hm0 hm9
          have hneg_ne : f3Neg n (L m0) ≠ 0 := by
            intro h0; have := f3Neg_neg n (L m0) (f3LinComb_lt n B hI2.1 m0)
            rw [h0, f3Neg_zero] at this; exact hne this.symm
          have hadd_eq : f3Add n (Φ k0) (L m0) = Φ (f3Add 2 k0 m0) := by
            unfold Φ L f3AffMap; rw [f3Add_assoc, ← f3LinComb_add n B hI2.1 k0 m0]; rfl
          have hsub_eq : f3Sub n (Φ k0) (L m0) = Φ (f3Sub 2 k0 m0) := by
            unfold Φ L f3AffMap f3Sub; rw [f3Add_assoc, ← f3LinComb_neg n B hI2.1 m0, show B.length = 2 from rfl, ← f3LinComb_add n B hI2.1 k0 (f3Neg 2 m0)]; rfl
          have hneg_eq : L (f3Neg 2 m0) = f3Neg n (L m0) := f3LinComb_neg n B hI2.1 m0
          have h6 := ql_six_frames_eq n [a, b, c] [d, e, f] ⟨ha, hb, hc, hab, hac, hbc, hnl⟩ hJ3
            (Φ k0) (L m0) (f3AffMap_lt n a B k0) (f3LinComb_lt n B hI2.1 m0) hne
          dsimp only [gL]
          simp only [hneg_eq, ite_eq_left hne, ite_eq_left hneg_ne]
          dsimp only at h6
          rw [hadd_eq, hsub_eq] at h6 ⊢
          exact h6
        have h00 : ∀ k, gL (Φ k) (L 0) = 0 := fun k => by simp [gL, L, B, hL.1]
        have h6L' : ∀ k0 k1 k2 m0 m1, k0 < 9 → 0 < m0 → m0 < 9 →
            f3Add 2 k0 m0 = k1 → f3Sub 2 k0 m0 = k2 → f3Neg 2 m0 = m1 →
            gL (Φ k0) (L m0) + gL (Φ k0) (L m1) +
            gL (Φ k1) (L m0) + gL (Φ k1) (L m1) +
            gL (Φ k2) (L m0) + gL (Φ k2) (L m1) =
            6 * match lineProfAff (Φ k0) (Φ k1) (Φ k2) (L m0) (mkRowAff n [a, b, c]),
                      lineProfAff (Φ k0) (Φ k1) (Φ k2) (L m0) (mkRowAff n [d, e, f]) with
                | some pI, some pJ => qlEntry pI pJ | _, _ => 0 := by
          intro k0 k1 k2 m0 m1 hk0 hm0 hm9 h1 h2 h3
          subst h1 h2 h3; exact h6L k0 m0 hk0 hm0 hm9
        have l1  := h6L' 0 1 2 1 2 (by decide) (by decide) (by decide) rfl rfl rfl
        have l2  := h6L' 3 4 5 1 2 (by decide) (by decide) (by decide) rfl rfl rfl
        have l3  := h6L' 6 7 8 1 2 (by decide) (by decide) (by decide) rfl rfl rfl
        have l4  := h6L' 0 3 6 3 6 (by decide) (by decide) (by decide) rfl rfl rfl
        have l5  := h6L' 1 4 7 3 6 (by decide) (by decide) (by decide) rfl rfl rfl
        have l6  := h6L' 2 5 8 3 6 (by decide) (by decide) (by decide) rfl rfl rfl
        have l7  := h6L' 1 3 8 5 7 (by decide) (by decide) (by decide) rfl rfl rfl
        have l8  := h6L' 0 5 7 5 7 (by decide) (by decide) (by decide) rfl rfl rfl
        have l9  := h6L' 2 4 6 5 7 (by decide) (by decide) (by decide) rfl rfl rfl
        have l10 := h6L' 0 4 8 4 8 (by decide) (by decide) (by decide) rfl rfl rfl
        have l11 := h6L' 1 5 6 4 8 (by decide) (by decide) (by decide) rfl rfl rfl
        have l12 := h6L' 3 7 2 4 8 (by decide) (by decide) (by decide) rfl rfl rfl
        simp only [sumRange, Int.zero_add, h00]
        rw [show (mkRowAff n [a, b, c]).p0 = Φ 0 from hF.1.symm,
            show (mkRowAff n [a, b, c]).p1 = Φ 1 from hF.2.1.symm,
            show (mkRowAff n [a, b, c]).t01 = Φ 2 from hF.2.2.1.symm,
            show (mkRowAff n [a, b, c]).p2 = Φ 3 from hF.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).q2 = Φ 4 from hF.2.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).q1 = Φ 5 from hF.2.2.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).t02 = Φ 6 from hF.2.2.2.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).q0 = Φ 7 from hF.2.2.2.2.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).t12 = Φ 8 from hF.2.2.2.2.2.2.2.2.symm,
            show (mkRowAff n [a, b, c]).d10 = L 1 from hL.2.1.symm,
            show (mkRowAff n [a, b, c]).d20 = L 3 from hL.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).d21 = L 5 from hL.2.2.2.2.2.1.symm,
            show (mkRowAff n [a, b, c]).s3 = L 4 from hL.2.2.2.2.1.symm]
        omega
      -- Helper: `F3Indep n [u, w]` from `linIndep2 n u w`, and `span2_eq_of_indep`!
      have hIuw_of_li : ∀ u w, u < 3^n → w < 3^n → linIndep2 n u w → F3Indep n [u, w] := by
        intro u w hu hw hli
        have hIu : F3Indep n [u] := f3Indep_extend (f3Indep_nil n) hu (fun k hk => by
          simp at hk; subst hk; simp only [f3LinComb]; exact hli.1.symm)
        refine f3Indep_extend hIu hw (fun k hk heq => ?_)
        simp at hk; match k with
        | 0 => rw [f3LinComb_zero] at heq; exact hli.2.1 heq.symm
        | 1 =>
          have : f3LinComb n [u] 1 = u := f3LinComb_append_pow n [] (fun _ h => nomatch h) u hu
          rw [this] at heq; exact hli.2.2.1 heq.symm
        | 2 =>
          have : f3LinComb n [u] 2 = f3Neg n u := by simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n u)]
          rw [this] at heq; exact hli.2.2.2 heq.symm
        | _ + 3 => omega
      have hlin_scale2 : ∀ (V : List Nat) (hV : ∀ v ∈ V, v < 3^n) (d x : Nat),
          f3LinComb n V (f3Scale V.length d x) = f3Scale n d (f3LinComb n V x) := by
        intro V hV d x; unfold f3Scale
        have hd : d % 3 < 3 := Nat.mod_lt d (by decide)
        generalize d % 3 = r at hd ⊢
        match r with
        | 0 => exact f3LinComb_zero n V
        | 1 => rfl
        | 2 => exact f3LinComb_neg n V hV x
        | _ + 3 => omega
      have hspan2_eq : ∀ u w, u < 3^n → w < 3^n → linIndep2 n u w →
          (∃ c1, c1 < 9 ∧ f3LinComb n [u, w] c1 = L 1) →
          (∃ c2, c2 < 9 ∧ f3LinComb n [u, w] c2 = L 3) →
          (∃ ku, 0 < ku ∧ ku < 9 ∧ u = L ku) ∧ (∃ kw, 0 < kw ∧ kw < 9 ∧ w = L kw) := by
        intro u w hu hw hli ⟨c1, hc1, he1⟩ ⟨c2, hc2, he2⟩
        have hIuw := hIuw_of_li u w hu hw hli
        have hcomp : ∀ k, k < 9 → f3LinComb n [u, w] (f3LinComb 2 [c1, c2] k) = L k := by
          intro k hk
          have h1 : f3LinComb 2 [c1, c2] k = f3Add 2 (f3Scale 2 (k % 3) c1) (f3Scale 2 (k / 3) c2) := by
            simp only [f3LinComb, f3Add_zero 2 _ (f3Scale_lt 2 _ c2 hc2)]
            have : (k / 3) % 3 = k / 3 := Nat.mod_eq_of_lt (by omega)
            rw [this]
          rw [h1, show (2 : Nat) = [u, w].length from rfl, f3LinComb_add n [u, w] hIuw.1,
              hlin_scale2 [u, w] hIuw.1, hlin_scale2 [u, w] hIuw.1, he1, he2]
          have hB1 : L 1 = f3Sub n b a := hL.2.1
          have hB3 : L 3 = f3Sub n c a := hL.2.2.2.1
          rw [hB1, hB3]
          dsimp only [L, B]; simp only [f3LinComb, f3Add_zero n _ (f3Scale_lt n _ _ (f3Sub_lt n c a))]
          have : (k / 3) % 3 = k / 3 := Nat.mod_eq_of_lt (by omega)
          rw [this]
        -- Since `L` is injective on `0..8`, `c1, c2` are linearly independent in `F_3^2`!
        have hc12_indep : ∀ k1 k2, k1 < 9 → k2 < 9 → f3LinComb 2 [c1, c2] k1 = f3LinComb 2 [c1, c2] k2 → k1 = k2 := by
          intro k1 k2 hk1 hk2 heq
          have h := congrArg (f3LinComb n [u, w]) heq
          rw [hcomp k1 hk1, hcomp k2 hk2] at h
          exact hI2.2 k1 k2 hk1 hk2 h
        -- Decidable surjectivity of any injective `f3LinComb 2 [c1, c2]` on `[0..8]`!
        have hsurj : ∀ target, 0 < target → target < 9 → ∃ k, 0 < k ∧ k < 9 ∧ f3LinComb 2 [c1, c2] k = target := by
          intro target ht0 ht9
          -- Check directly: `c1, c2` must satisfy `linIndep2 2 c1 c2`!
          have hc1_ne : c1 ≠ 0 := by
            intro h0; have : f3LinComb 2 [c1, c2] 1 = f3LinComb 2 [c1, c2] 0 := by simp [f3LinComb, f3Scale, h0]
            have := hc12_indep 1 0 (by decide) (by decide) this; omega
          have hc2_ne : c2 ≠ 0 := by
            intro h0; have : f3LinComb 2 [c1, c2] 3 = f3LinComb 2 [c1, c2] 0 := by simp [f3LinComb, f3Scale, h0]
            have := hc12_indep 3 0 (by decide) (by decide) this; omega
          have hc2_ne1 : c2 ≠ c1 := by
            intro h0; have : f3LinComb 2 [c1, c2] 3 = f3LinComb 2 [c1, c2] 1 := by
              simp [f3LinComb, f3Scale, h0, f3Zero_add 2 c1 hc1, f3Add_zero 2 c1 hc1, f3Add_zero 2 0 (by decide)]
            have := hc12_indep 3 1 (by decide) (by decide) this; omega
          have hc2_nen : c2 ≠ f3Neg 2 c1 := by
            intro h0; have : f3LinComb 2 [c1, c2] 4 = f3LinComb 2 [c1, c2] 0 := by
              simp [f3LinComb, f3Scale, h0, f3Add_zero 2 _ (f3Neg_lt 2 c1), f3Add_neg_self, f3Add_zero 2 0 (by decide)]
            have := hc12_indep 4 0 (by decide) (by decide) this; omega
          -- Search `k ∈ [1..8]` via `findCoord`!
          have hfin : ∀ a1 a2 t0, a1 < 9 → a2 < 9 → 0 < t0 → t0 < 9 →
              a1 ≠ 0 → a2 ≠ 0 → a2 ≠ a1 → a2 ≠ f3Neg 2 a1 →
              (findCoord 2 [a1, a2] t0 9).isSome = true := by
            have hck : checkAllNat 9 (fun a1 => checkAllNat 9 (fun a2 => checkAllNat 9 (fun t0 =>
                if a1 == 0 || a2 == 0 || a2 == a1 || a2 == f3Neg 2 a1 || t0 == 0 then true
                else (findCoord 2 [a1, a2] t0 9).isSome))) = true := by decide
            intro a1 a2 t0 ha1 ha2 ht0' ht9' h1 h2 h3 h4
            have h := checkAllNat_spec (checkAllNat_spec (checkAllNat_spec hck a1 ha1) a2 ha2) t0 ht9'
            rw [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
                beq_false_of_ne (by omega : t0 ≠ 0)] at h
            simpa using h
          have his := hfin c1 c2 target hc1 hc2 ht0 ht9 hc1_ne hc2_ne hc2_ne1 hc2_nen
          cases hfc : findCoord 2 [c1, c2] target 9 with
          | none => rw [hfc] at his; cases his
          | some k =>
            rcases findCoord_some hfc with ⟨hk9, hkv⟩
            have hk0 : 0 < k := by
              by_cases hkz : k = 0
              · subst hkz; rw [f3LinComb_zero] at hkv; omega
              · omega
            exact ⟨k, hk0, hk9, hkv⟩
        rcases hsurj 1 (by decide) (by decide) with ⟨ku, hku0, hku9, hkuv⟩
        rcases hsurj 3 (by decide) (by decide) with ⟨kw, hkw0, hkw9, hkwv⟩
        have hu_eq : u = L ku := by
          rw [← hcomp ku hku9, hkuv]; simp [f3LinComb, f3Scale, f3Add_zero n u hu, f3Add_zero n 0 (pow3_pos n)]
        have hw_eq : w = L kw := by
          rw [← hcomp kw hkw9, hkwv]; simp [f3LinComb, f3Scale, f3Add_zero n w hw, f3Zero_add n w hw]
        exact ⟨⟨ku, hku0, hku9, hu_eq⟩, ⟨kw, hkw0, hkw9, hw_eq⟩⟩
      -- 4. kLinf (48 ordered linear bases `(u, w)` of `W(I)`!)
      have hLinf : kLinf n [a, b, c] [d, e, f] = 432 * (
          let A := mkRowAff n [a, b, c]; let B' := mkRowAff n [d, e, f]
          let inD (x : Nat) :=
            x == A.d01 || x == A.d10 || x == A.d02 || x == A.d20 ||
            x == A.d12 || x == A.d21 || x == A.s3 || x == A.ns3
          if inD B'.d01 && inD B'.d02 then
            if A.s3 == B'.s3 then 77 else if A.s3 == B'.ns3 then -31 else 18
          else 0) := by
        unfold kLinf
        let fLi (u w : Nat) : Int :=
          if linIndep2 n u w then
            match linfIdxOpt n u w (mkRowAff n [a, b, c]), linfIdxOpt n u w (mkRowAff n [d, e, f]) with
            | some i, some j => qliEntry i j | _, _ => 0
          else 0
        have hLeq : ∀ x y, x < 9 → y < 9 → (L x == L y) = (x == y) := by
          intro x y hx hy; by_cases h : x = y
          · subst h; simp
          · rw [beq_false_of_ne (fun heq => h (hI2.2 x y hx hy heq)), beq_false_of_ne h]
        have hsupp_uw : ∀ u w, u < 3^n → w < 3^n → linIndep2 n u w →
            (linfIdxOpt n u w (mkRowAff n [a, b, c])).isSome = true →
            (∃ ku, 0 < ku ∧ ku < 9 ∧ u = L ku) ∧ (∃ kw, 0 < kw ∧ kw < 9 ∧ w = L kw) := by
          intro u w hu hw hli hsome
          have hIuw := hIuw_of_li u w hu hw hli
          unfold linfIdxOpt mkRowAff at hsome
          simp only [beq_self_eq_true, ↓reduceIte] at hsome
          split at hsome
          · rename_i hinW
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinW
            have hLuw : ∀ x, (((((((x = u ∨ x = f3Neg n u) ∨ x = w) ∨ x = f3Neg n w) ∨
                x = f3Add n u w) ∨ x = f3Neg n (f3Add n u w)) ∨ x = f3Sub n u w) ∨ x = f3Neg n (f3Sub n u w)) →
                ∃ c0, c0 < 9 ∧ f3LinComb n [u, w] c0 = x := by
              intro x hx
              have h1 : f3LinComb n [u, w] 1 = u := by simp [f3LinComb, f3Scale, f3Add_zero n u hu, f3Add_zero n 0 (pow3_pos n)]
              have h2 : f3LinComb n [u, w] 2 = f3Neg n u := by simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n u), f3Add_zero n 0 (pow3_pos n)]
              have h3 : f3LinComb n [u, w] 3 = w := by simp [f3LinComb, f3Scale, f3Zero_add n w hw, f3Add_zero n w hw]
              have h6 : f3LinComb n [u, w] 6 = f3Neg n w := by simp [f3LinComb, f3Scale, f3Zero_add n _ (f3Neg_lt n w), f3Add_zero n _ (f3Neg_lt n w)]
              have h4 : f3LinComb n [u, w] 4 = f3Add n u w := by simp [f3LinComb, f3Scale, f3Add_zero n w hw]
              have h8 : f3LinComb n [u, w] 8 = f3Neg n (f3Add n u w) := by
                have := f3LinComb_neg n [u, w] hIuw.1 4; rw [h4] at this; simpa [f3Neg] using this
              have h7 : f3LinComb n [u, w] 7 = f3Sub n u w := by simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n w), f3Sub]
              have h5 : f3LinComb n [u, w] 5 = f3Neg n (f3Sub n u w) := by
                have := f3LinComb_neg n [u, w] hIuw.1 7; rw [h7] at this; simpa [f3Neg] using this
              rcases hx with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
              · exact ⟨1, by decide, h1⟩
              · exact ⟨2, by decide, h2⟩
              · exact ⟨3, by decide, h3⟩
              · exact ⟨6, by decide, h6⟩
              · exact ⟨4, by decide, h4⟩
              · exact ⟨8, by decide, h8⟩
              · exact ⟨7, by decide, h7⟩
              · exact ⟨5, by decide, h5⟩
            rcases hLuw _ hinW.1 with ⟨c1, hc1, he1⟩
            rcases hLuw _ hinW.2 with ⟨c2, hc2, he2⟩
            -- `f3Sub n a b = L 2 = -(L 1)` and `f3Sub n a c = L 6 = -(L 3)`, so negate `c1, c2`!
            have hc1' : f3LinComb n [u, w] (f3Neg 2 c1) = L 1 := by
              rw [show (2 : Nat) = [u, w].length from rfl, f3LinComb_neg n [u, w] hIuw.1, he1, f3Neg_sub n a b hb, ← hL.2.1]
            have hc2' : f3LinComb n [u, w] (f3Neg 2 c2) = L 3 := by
              rw [show (2 : Nat) = [u, w].length from rfl, f3LinComb_neg n [u, w] hIuw.1, he2, f3Neg_sub n a c hc, ← hL.2.2.2.1]
            exact hspan2_eq u w hu hw hli ⟨f3Neg 2 c1, f3Neg_lt 2 c1, hc1'⟩ ⟨f3Neg 2 c2, f3Neg_lt 2 c2, hc2'⟩
          · cases hsome
        -- Collapse outer sum over `u` and inner sum over `w` to `L 0..L 8`!
        have hcol1 : sumRange (3^n) (fun u => sumRange (3^n) (fun w => fLi u w)) =
            sumRange 9 (fun ku => sumRange (3^n) (fun w => fLi (L ku) w)) := by
          refine hsum_dir2 ha hb hc hab hac hbc hnl _
            (sumRange_eq_zero (fun w _ => by simp [fLi, linIndep2]))
            (fun u hu h1 h2 h3 h4 h5 h6 h7 h8 => sumRange_eq_zero (fun w hw => ?_))
          dsimp only [fLi]; split
          · rename_i hli
            cases hi : linfIdxOpt n u w (mkRowAff n [a, b, c]) with
            | none => rfl
            | some i =>
              exfalso
              rcases (hsupp_uw u w hu hw hli (by rw [hi]; rfl)).1 with ⟨ku, hku0, hku9, hueq⟩
              match ku with
              | 0 => omega
              | 1 => exact h1 (hueq.trans hL.2.1)
              | 2 => exact h2 (hueq.trans hL.2.2.1)
              | 3 => exact h3 (hueq.trans hL.2.2.2.1)
              | 4 => exact h7 (hueq.trans hL.2.2.2.2.1)
              | 5 => exact h5 (hueq.trans hL.2.2.2.2.2.1)
              | 6 => exact h4 (hueq.trans hL.2.2.2.2.2.2.1)
              | 7 => exact h6 (hueq.trans hL.2.2.2.2.2.2.2.1)
              | 8 => exact h8 (hueq.trans hL.2.2.2.2.2.2.2.2)
              | _ + 9 => omega
          · rfl
        have hcol2 : ∀ ku, ku < 9 → sumRange (3^n) (fun w => fLi (L ku) w) = sumRange 9 (fun kw => fLi (L ku) (L kw)) := by
          intro ku hku
          refine hsum_dir2 ha hb hc hab hac hbc hnl _ (by simp [fLi, linIndep2])
            (fun w hw h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
          dsimp only [fLi]; split
          · rename_i hli
            cases hi : linfIdxOpt n (L ku) w (mkRowAff n [a, b, c]) with
            | none => rfl
            | some i =>
              exfalso
              rcases (hsupp_uw (L ku) w (f3LinComb_lt n B hI2.1 ku) hw hli (by rw [hi]; rfl)).2 with ⟨kw, hkw0, hkw9, hweq⟩
              match kw with
              | 0 => omega
              | 1 => exact h1 (hweq.trans hL.2.1)
              | 2 => exact h2 (hweq.trans hL.2.2.1)
              | 3 => exact h3 (hweq.trans hL.2.2.2.1)
              | 4 => exact h7 (hweq.trans hL.2.2.2.2.1)
              | 5 => exact h5 (hweq.trans hL.2.2.2.2.2.1)
              | 6 => exact h4 (hweq.trans hL.2.2.2.2.2.2.1)
              | 7 => exact h6 (hweq.trans hL.2.2.2.2.2.2.2.1)
              | 8 => exact h8 (hweq.trans hL.2.2.2.2.2.2.2.2)
              | _ + 9 => omega
          · rfl
        rw [hcol1, sumRange_congr hcol2]
        -- Now evaluate `fLi (L ku) (L kw)` for every `ku, kw < 9`!
        let A := mkRowAff n [a, b, c]; let B' := mkRowAff n [d, e, f]
        let inD (x : Nat) :=
          x == A.d01 || x == A.d10 || x == A.d02 || x == A.d20 ||
          x == A.d12 || x == A.d21 || x == A.s3 || x == A.ns3
        -- For every `(ku, kw)` with `linIndep2 2 ku kw`, the 8 nonzero dirs of `(L ku, L kw)` ARE `{L 1..L 8}`!
        have hdir8_perm : ∀ ku kw, ku < 9 → kw < 9 → linIndep2 2 ku kw →
            ∀ x, (x == L ku || x == f3Neg n (L ku) || x == L kw || x == f3Neg n (L kw) ||
                  x == f3Add n (L ku) (L kw) || x == f3Neg n (f3Add n (L ku) (L kw)) ||
                  x == f3Sub n (L ku) (L kw) || x == f3Neg n (f3Sub n (L ku) (L kw))) = inD x := by
          intro ku kw hku hkw hli x
          rw [← f3LinComb_neg n B hI2.1 ku, ← f3LinComb_neg n B hI2.1 kw,
              ← f3LinComb_add n B hI2.1 ku kw, show B.length = 2 from rfl, ← f3LinComb_neg n B hI2.1 (f3Add 2 ku kw),
              ← f3LinComb_sub n B hI2.1 ku kw, show B.length = 2 from rfl, ← f3LinComb_neg n B hI2.1 (f3Sub 2 ku kw),
              show B.length = 2 from rfl]
          have hmem_set : ∀ c0, 0 < c0 → c0 < 9 →
              c0 ∈ [ku, f3Neg 2 ku, kw, f3Neg 2 kw, f3Add 2 ku kw, f3Neg 2 (f3Add 2 ku kw), f3Sub 2 ku kw, f3Neg 2 (f3Sub 2 ku kw)] := by
            have hck : checkAllNat 9 (fun u0 => checkAllNat 9 (fun w0 =>
                if !(u0 != 0 && w0 != 0 && w0 != u0 && w0 != f3Neg 2 u0) then true
                else
                  let ds := [u0, f3Neg 2 u0, w0, f3Neg 2 w0, f3Add 2 u0 w0, f3Neg 2 (f3Add 2 u0 w0), f3Sub 2 u0 w0, f3Neg 2 (f3Sub 2 u0 w0)]
                  checkAllNat 9 (fun c0 => if c0 == 0 then true else ds.elem c0))) = true := by decide
            intro c0 hc0 hc9
            have h := checkAllNat_spec (checkAllNat_spec hck ku hku) kw hkw
            have hlib : (ku != 0 && kw != 0 && kw != ku && kw != f3Neg 2 ku) = true := by
              simp [bne, beq_false_of_ne hli.1, beq_false_of_ne hli.2.1, beq_false_of_ne hli.2.2.1, beq_false_of_ne hli.2.2.2]
            rw [hlib] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have h2 := checkAllNat_spec h c0 hc9
            rw [beq_false_of_ne (by omega : c0 ≠ 0)] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
            have helem : ∀ {x : Nat} {L : List Nat}, L.elem x = true → x ∈ L := by
              intro x L hL; induction L with
              | nil => simp at hL
              | cons y ys ih =>
                simp only [List.elem_cons] at hL
                by_cases hxy : x = y
                · subst hxy; exact List.Mem.head ys
                · rw [beq_false_of_ne hxy] at hL; exact List.Mem.tail y (ih hL)
            exact helem h2
          have hmem_nz : ∀ c0 ∈ [ku, f3Neg 2 ku, kw, f3Neg 2 kw, f3Add 2 ku kw, f3Neg 2 (f3Add 2 ku kw), f3Sub 2 ku kw, f3Neg 2 (f3Sub 2 ku kw)],
              0 < c0 ∧ c0 < 9 := by
            have hck : checkAllNat 9 (fun u0 => checkAllNat 9 (fun w0 =>
                if !(u0 != 0 && w0 != 0 && w0 != u0 && w0 != f3Neg 2 u0) then true
                else
                  let ds := [u0, f3Neg 2 u0, w0, f3Neg 2 w0, f3Add 2 u0 w0, f3Neg 2 (f3Add 2 u0 w0), f3Sub 2 u0 w0, f3Neg 2 (f3Sub 2 u0 w0)]
                  ds.all (fun c0 => decide (0 < c0 ∧ c0 < 9)))) = true := by decide
            have h := checkAllNat_spec (checkAllNat_spec hck ku hku) kw hkw
            have hlib : (ku != 0 && kw != 0 && kw != ku && kw != f3Neg 2 ku) = true := by
              simp [bne, beq_false_of_ne hli.1, beq_false_of_ne hli.2.1, beq_false_of_ne hli.2.2.1, beq_false_of_ne hli.2.2.2]
            rw [hlib] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            intro c0 hc0; exact of_decide_eq_true (List.all_eq_true.mp h c0 hc0)
          -- Compare both Booleans by `cases`!
          dsimp only [inD, A]
          rw [hA2]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, beq_iff_eq]
          constructor
          · intro hx
            have hex : ∃ c0 ∈ [ku, f3Neg 2 ku, kw, f3Neg 2 kw, f3Add 2 ku kw, f3Neg 2 (f3Add 2 ku kw), f3Sub 2 ku kw, f3Neg 2 (f3Sub 2 ku kw)], x = L c0 := by
              rcases hx with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> exact ⟨_, by simp, rfl⟩
            rcases hex with ⟨c0, hc0, rfl⟩
            rcases hmem_nz c0 hc0 with ⟨h0, h9⟩
            match c0 with
            | 0 => omega
            | 1 => left; left; left; left; left; left; right; rfl
            | 2 => left; left; left; left; left; left; left; rfl
            | 3 => left; left; left; left; right; rfl
            | 4 => left; right; rfl
            | 5 => left; left; right; rfl
            | 6 => left; left; left; left; left; right; rfl
            | 7 => left; left; left; right; rfl
            | 8 => right; rfl
            | _ + 9 => omega
          · intro hx
            have hex : ∃ c0, 0 < c0 ∧ c0 < 9 ∧ x = L c0 := by
              rcases hx with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
              · exact ⟨2, by decide, by decide, rfl⟩
              · exact ⟨1, by decide, by decide, rfl⟩
              · exact ⟨6, by decide, by decide, rfl⟩
              · exact ⟨3, by decide, by decide, rfl⟩
              · exact ⟨7, by decide, by decide, rfl⟩
              · exact ⟨5, by decide, by decide, rfl⟩
              · exact ⟨4, by decide, by decide, rfl⟩
              · exact ⟨8, by decide, by decide, rfl⟩
            rcases hex with ⟨c0, h0, h9, rfl⟩
            have hm := hmem_set c0 h0 h9
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · left; left; left; left; left; left; left; rfl
            · left; left; left; left; left; left; right; rfl
            · left; left; left; left; left; right; rfl
            · left; left; left; left; right; rfl
            · left; left; left; right; rfl
            · left; left; right; rfl
            · left; right; rfl
            · right; rfl
        have hli_iff : ∀ ku kw, ku < 9 → kw < 9 → (linIndep2 n (L ku) (L kw) ↔ linIndep2 2 ku kw) := by
          intro ku kw hku hkw
          have hL0 : L 0 = 0 := hL.1
          have hLneg : f3Neg n (L ku) = L (f3Neg 2 ku) := (f3LinComb_neg n B hI2.1 ku).symm
          have hkuB : ku < 3 ^ B.length := by simpa [B] using hku
          have hkwB : kw < 3 ^ B.length := by simpa [B] using hkw
          have h0B : 0 < 3 ^ B.length := by simp [B]
          have hnB : f3Neg 2 ku < 3 ^ B.length := by simpa [B] using f3Neg_lt 2 ku
          unfold linIndep2
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨fun h => h1 (by rw [h, hL0]), fun h => h2 (by rw [h, hL0]),
                    fun h => h3 (by rw [h]), fun h => h4 (by rw [hLneg, h])⟩
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨fun h => h1 (hI2.2 ku 0 hkuB h0B (h.trans hL0.symm)),
                    fun h => h2 (hI2.2 kw 0 hkwB h0B (h.trans hL0.symm)),
                    fun h => h3 (hI2.2 kw ku hkwB hkuB h),
                    fun h => h4 (hI2.2 kw (f3Neg 2 ku) hkwB hnB (h.trans hLneg))⟩
        -- Exact constant evaluation on every valid `(ku, kw)`!
        have hval_li : ∀ ku kw, ku < 9 → kw < 9 →
            fLi (L ku) (L kw) =
            if linIndep2 2 ku kw then
              if inD B'.d01 && inD B'.d02 then
                if A.s3 == B'.s3 then 77 else if A.s3 == B'.ns3 then -31 else 18
              else 0
            else 0 := by
          intro ku kw hku hkw
          dsimp only [fLi]
          by_cases hli : linIndep2 2 ku kw
          · have hlin : linIndep2 n (L ku) (L kw) := (hli_iff ku kw hku hkw).mpr hli
            rw [ite_eq_left hlin, ite_eq_left hli]
            by_cases hinB : (inD B'.d01 && inD B'.d02) = true
            · rw [ite_eq_left hinB]
              -- Both `B'.d01` and `B'.d02` are in `{L 1..L 8}`, so `B'.s3 = -(B'.d01 + B'.d02) = L ks` for some `0 < ks < 9`!
              have hinB' := Bool.and_eq_true _ _ |>.mp hinB
              have hexD : ∀ x, inD x = true → ∃ c0, 0 < c0 ∧ c0 < 9 ∧ x = L c0 := by
                intro x hx; dsimp only [inD, A] at hx; rw [hA2] at hx
                simp only [Bool.or_eq_true, beq_iff_eq] at hx
                rcases hx with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
                · exact ⟨2, by decide, by decide, rfl⟩
                · exact ⟨1, by decide, by decide, rfl⟩
                · exact ⟨6, by decide, by decide, rfl⟩
                · exact ⟨3, by decide, by decide, rfl⟩
                · exact ⟨7, by decide, by decide, rfl⟩
                · exact ⟨5, by decide, by decide, rfl⟩
                · exact ⟨4, by decide, by decide, rfl⟩
                · exact ⟨8, by decide, by decide, rfl⟩
              rcases hexD B'.d01 hinB'.1 with ⟨k1, hk10, hk19, hk1e⟩
              rcases hexD B'.d02 hinB'.2 with ⟨k2, hk20, hk29, hk2e⟩
              have hs3_eq : B'.s3 = f3Neg n (f3Add n B'.d01 B'.d02) := by
                dsimp only [B', mkRowAff]; unfold f3Sum3 f3Sub
                rw [f3Neg_add, f3Neg_add, f3Neg_add, f3Neg_neg n e he, f3Neg_neg n f hf]
                rw [f3Add_assoc n (f3Neg n d) e, f3Add_comm n e (f3Add n (f3Neg n d) f),
                    ← f3Add_assoc n (f3Neg n d), ← f3Add_assoc n (f3Neg n d),
                    f3Add_self_eq_neg, f3Neg_neg n d hd,
                    f3Add_assoc n d f e, f3Add_comm n f e, ← f3Add_assoc n d e f]
              let ks := f3Neg 2 (f3Add 2 k1 k2)
              have hks9 : ks < 9 := f3Neg_lt 2 _
              have hBs3 : B'.s3 = L ks := by
                dsimp only [L, ks]
                rw [hs3_eq, hk1e, hk2e, show (2 : Nat) = B.length from rfl,
                    ← f3LinComb_add n B hI2.1 k1 k2, ← f3LinComb_neg n B hI2.1]
              have hBns3 : B'.ns3 = L (f3Neg 2 ks) := by
                change f3Neg n B'.s3 = L (f3Neg 2 ks)
                rw [hBs3]; exact (f3LinComb_neg n B hI2.1 ks).symm
              have hks0 : ks ≠ 0 := by
                intro h0; rw [h0] at hBs3; dsimp only [L, B] at hBs3; rw [hL.1] at hBs3
                exact hnlJ ((f3Third_eq_iff hd he hf).mpr hBs3)
              -- Evaluate `linfIdxOpt` via `hdir8_perm` + `hLeq` + 384-case `decide`!
              have hA_in1 : inD (mkRowAff n [a, b, c]).d01 = true := by simp [inD, A]
              have hA_in2 : inD (mkRowAff n [a, b, c]).d02 = true := by simp [inD, A]
              have hB_in1 : inD (mkRowAff n [d, e, f]).d01 = true := hinB'.1
              have hB_in2 : inD (mkRowAff n [d, e, f]).d02 = true := hinB'.2
              have hlinf_eq : ∀ s0, 0 < s0 → s0 < 9 →
                  (let idx (s : Nat) : Nat :=
                    if s == ku then 0 else if s == f3Neg 2 ku then 1
                    else if s == kw then 2 else if s == f3Neg 2 kw then 3
                    else if s == f3Add 2 ku kw then 4 else if s == f3Neg 2 (f3Add 2 ku kw) then 5
                    else if s == f3Sub 2 ku kw then 6 else 7
                   qliEntry (idx 4) (idx s0) = if 4 == s0 then 77 else if 8 == s0 then -31 else 18) := by
                have hck : checkAllNat 9 (fun u0 => checkAllNat 9 (fun w0 =>
                    if !(u0 != 0 && w0 != 0 && w0 != u0 && w0 != f3Neg 2 u0) then true
                    else
                      let idx (s : Nat) : Nat :=
                        if s == u0 then 0 else if s == f3Neg 2 u0 then 1
                        else if s == w0 then 2 else if s == f3Neg 2 w0 then 3
                        else if s == f3Add 2 u0 w0 then 4 else if s == f3Neg 2 (f3Add 2 u0 w0) then 5
                        else if s == f3Sub 2 u0 w0 then 6 else 7
                      checkAllNat 9 (fun s0 => if s0 == 0 then true else
                        decide (qliEntry (idx 4) (idx s0) = if 4 == s0 then 77 else if 8 == s0 then -31 else 18)))) = true := by decide
                intro s0 hs0 hs9
                have h := checkAllNat_spec (checkAllNat_spec hck ku hku) kw hkw
                have hlib : (ku != 0 && kw != 0 && kw != ku && kw != f3Neg 2 ku) = true := by
                  simp [bne, beq_false_of_ne hli.1, beq_false_of_ne hli.2.1, beq_false_of_ne hli.2.2.1, beq_false_of_ne hli.2.2.2]
                rw [hlib] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                have h2 := checkAllNat_spec h s0 hs9
                rw [beq_false_of_ne (by omega : s0 ≠ 0)] at h2
                simpa using h2
              have hAs3 : (mkRowAff n [a, b, c]).s3 = L 4 := hL.2.2.2.2.1.symm
              -- Rewrite `linfIdxOpt` on both `A` and `B'`!
              unfold linfIdxOpt
              have hszA : (mkRowAff n [a, b, c]).size = 3 := rfl
              have hszB : (mkRowAff n [d, e, f]).size = 3 := rfl
              change (match (if (mkRowAff n [a, b, c]).size == 3 then _ else none),
                            (if (mkRowAff n [d, e, f]).size == 3 then _ else none) with
                      | some i, some j => qliEntry i j | _, _ => 0) = _
              dsimp only
              simp only [hszA, hszB, beq_self_eq_true, ↓reduceIte,
                         hdir8_perm ku kw hku hkw hli, hA_in1, hA_in2, hB_in1, hB_in2, Bool.and_self]
              rw [hAs3, show (mkRowAff n [d, e, f]).s3 = L ks from hBs3,
                  show (mkRowAff n [d, e, f]).ns3 = L (f3Neg 2 ks) from hBns3,
                  ← f3LinComb_neg n B hI2.1 ku, ← f3LinComb_neg n B hI2.1 kw,
                  ← f3LinComb_add n B hI2.1 ku kw, show B.length = 2 from rfl,
                  ← f3LinComb_neg n B hI2.1 (f3Add 2 ku kw),
                  ← f3LinComb_sub n B hI2.1 ku kw, show B.length = 2 from rfl,
                  hLeq 4 ku (by decide) hku, hLeq 4 (f3Neg 2 ku) (by decide) (f3Neg_lt 2 ku),
                  hLeq 4 kw (by decide) hkw, hLeq 4 (f3Neg 2 kw) (by decide) (f3Neg_lt 2 kw),
                  hLeq 4 (f3Add 2 ku kw) (by decide) (f3Add_lt 2 ku kw),
                  hLeq 4 (f3Neg 2 (f3Add 2 ku kw)) (by decide) (f3Neg_lt 2 _),
                  hLeq 4 (f3Sub 2 ku kw) (by decide) (f3Sub_lt 2 ku kw),
                  hLeq ks ku hks9 hku, hLeq ks (f3Neg 2 ku) hks9 (f3Neg_lt 2 ku),
                  hLeq ks kw hks9 hkw, hLeq ks (f3Neg 2 kw) hks9 (f3Neg_lt 2 kw),
                  hLeq ks (f3Add 2 ku kw) hks9 (f3Add_lt 2 ku kw),
                  hLeq ks (f3Neg 2 (f3Add 2 ku kw)) hks9 (f3Neg_lt 2 _),
                  hLeq ks (f3Sub 2 ku kw) hks9 (f3Sub_lt 2 ku kw),
                  hLeq 4 ks (by decide) hks9, hLeq 4 (f3Neg 2 ks) (by decide) (f3Neg_lt 2 ks)]
              have h4neg : (4 == f3Neg 2 ks) = (8 == ks) := by
                match ks with
                | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
                | _ + 9 => omega
              rw [h4neg]
              have hsome : ∀ (c : Bool) (t e : Nat), (if c = true then some t else some e) = some (if c = true then t else e) := by
                intro c t e; cases c <;> rfl
              simp only [hsome]
              exact hlinf_eq ks (by omega) hks9
            · rw [ite_eq_right hinB]
              have hBnone : linfIdxOpt n (L ku) (L kw) B' = none := by
                unfold linfIdxOpt
                have hszB : B'.size = 3 := rfl
                rw [hszB]; simp only [beq_self_eq_true, ↓reduceIte, hdir8_perm ku kw hku hkw hli, hinB, Bool.false_eq_true]
              change (match linfIdxOpt n (L ku) (L kw) A, linfIdxOpt n (L ku) (L kw) B' with | some i, some j => qliEntry i j | _, _ => 0) = 0
              rw [hBnone]; cases linfIdxOpt n (L ku) (L kw) A <;> rfl
          · have hlin : ¬ linIndep2 n (L ku) (L kw) := fun h => hli ((hli_iff ku kw hku hkw).mp h)
            rw [ite_eq_right hlin, ite_eq_right hli]
        rw [sumRange_congr (fun ku hku => sumRange_congr (fun kw hkw => hval_li ku kw hku hkw))]
        -- Sum constant `C` over the 48 pairs `(ku, kw)` with `linIndep2 2 ku kw`: `9 * (48 * C) = 432 * C`!
        have hcnt48 : ∀ (C : Int),
            sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then C else 0)) = 48 * C := by
          intro C
          have h1 : sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then C else 0)) =
              C * sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then (1 : Int) else 0)) := by
            rw [← sumRange_mul_left]
            refine sumRange_congr (fun ku _ => ?_)
            rw [← sumRange_mul_left]
            refine sumRange_congr (fun kw _ => by split <;> simp)
          have h48 : sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then (1 : Int) else 0)) = 48 := by decide
          rw [h1, h48, Int.mul_comm]
        rw [hcnt48]; dsimp only [A, B', inD]; omega
      -- 5. kPlane (432 ordered affine 2-frames `(o, u, w)` of `P(I)`!)
      have hPlane : kPlane n [a, b, c] [d, e, f] = 432 * (
          let A := mkRowAff n [a, b, c]; let B' := mkRowAff n [d, e, f]
          let coordOf (x : Nat) : Option Nat :=
            if x == A.p0 then some 0 else if x == A.p1 then some 1 else if x == A.t01 then some 2
            else if x == A.p2 then some 3 else if x == A.q2 then some 4 else if x == A.q1 then some 5
            else if x == A.t02 then some 6 else if x == A.q0 then some 7 else if x == A.t12 then some 8
            else none
          match coordOf B'.p0, coordOf B'.p1, coordOf B'.p2 with
          | some c0, some c1, some c2 =>
            let (o1, t1) := triToOT 0 1 3; let (o2, t2) := triToOT c0 c1 c2
            qConv o1 o2 (f3Sub2 t1 t2)
          | _, _, _ => 0) := by
        unfold kPlane
        let fPl (o u w : Nat) : Int :=
          if linIndep2 n u w then
            match planeOTIdxOpt n o u w (mkRowAff n [a, b, c]),
                  planeOTIdxOpt n o u w (mkRowAff n [d, e, f]) with
            | some k1, some k2 => qp72Entry k1 k2 | _, _ => 0
          else 0
        -- Helper: `planeCoordOpt n o u w x = some c` iff `x = f3AffMap n o [u, w] c` (`c < 9`)!
        have hpc_eq : ∀ o u w x c0, o < 3^n → u < 3^n → w < 3^n →
            planeCoordOpt n o u w x = some c0 → x = f3AffMap n o [u, w] c0 := by
          intro o u w x c0 ho hu hw hpc
          unfold planeCoordOpt at hpc
          have h0 : f3AffMap n o [u, w] 0 = o := f3AffMap_zero n o [u, w] ho
          have h1 : f3AffMap n o [u, w] 1 = f3Add n o u := by simp [f3AffMap, f3LinComb, f3Scale, f3Add_zero n u hu, f3Add_zero n 0 (pow3_pos n)]
          have h2 : f3AffMap n o [u, w] 2 = f3Sub n o u := by simp [f3AffMap, f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n u), f3Add_zero n 0 (pow3_pos n), f3Sub]
          have h3 : f3AffMap n o [u, w] 3 = f3Add n o w := by simp [f3AffMap, f3LinComb, f3Scale, f3Zero_add n w hw, f3Add_zero n w hw]
          have h4 : f3AffMap n o [u, w] 4 = f3Add n (f3Add n o w) u := by
            simp only [f3AffMap, f3LinComb, f3Scale, f3Add_zero n w hw]
            rw [f3Add_assoc, f3Add_comm n w u, ← f3Add_assoc]
          have h5 : f3AffMap n o [u, w] 5 = f3Sub n (f3Add n o w) u := by
            simp only [f3AffMap, f3LinComb, f3Scale, f3Add_zero n w hw, f3Sub]
            rw [f3Add_assoc, f3Add_comm n w (f3Neg n u), ← f3Add_assoc]
          have h6 : f3AffMap n o [u, w] 6 = f3Sub n o w := by
            simp [f3AffMap, f3LinComb, f3Scale, f3Zero_add n _ (f3Neg_lt n w), f3Add_zero n _ (f3Neg_lt n w), f3Sub]
          have h7 : f3AffMap n o [u, w] 7 = f3Add n (f3Sub n o w) u := by
            change f3Add n o (f3Add n u (f3Add n (f3Neg n w) 0)) = f3Add n (f3Add n o (f3Neg n w)) u
            rw [f3Add_zero n _ (f3Neg_lt n w), f3Add_comm n u (f3Neg n w), ← f3Add_assoc]
          have h8 : f3AffMap n o [u, w] 8 = f3Sub n (f3Sub n o w) u := by
            change f3Add n o (f3Add n (f3Neg n u) (f3Add n (f3Neg n w) 0)) = f3Add n (f3Add n o (f3Neg n w)) (f3Neg n u)
            rw [f3Add_zero n _ (f3Neg_lt n w), f3Add_comm n (f3Neg n u) (f3Neg n w), ← f3Add_assoc]
          dsimp only at hpc
          by_cases e0 : x = o
          · simp only [e0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e0.trans h0.symm
          · simp only [beq_false_of_ne e0, Bool.false_eq_true, ↓reduceIte] at hpc
            by_cases e1 : x = f3Add n o u
            · simp only [e1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e1.trans h1.symm
            · simp only [beq_false_of_ne e1, Bool.false_eq_true, ↓reduceIte] at hpc
              by_cases e2 : x = f3Sub n o u
              · simp only [e2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e2.trans h2.symm
              · simp only [beq_false_of_ne e2, Bool.false_eq_true, ↓reduceIte] at hpc
                by_cases e3 : x = f3Add n o w
                · simp only [e3, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e3.trans h3.symm
                · simp only [beq_false_of_ne e3, Bool.false_eq_true, ↓reduceIte] at hpc
                  by_cases e4 : x = f3Add n (f3Add n o w) u
                  · simp only [e4, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e4.trans h4.symm
                  · simp only [beq_false_of_ne e4, Bool.false_eq_true, ↓reduceIte] at hpc
                    by_cases e5 : x = f3Sub n (f3Add n o w) u
                    · simp only [e5, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e5.trans h5.symm
                    · simp only [beq_false_of_ne e5, Bool.false_eq_true, ↓reduceIte] at hpc
                      by_cases e6 : x = f3Sub n o w
                      · simp only [e6, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e6.trans h6.symm
                      · simp only [beq_false_of_ne e6, Bool.false_eq_true, ↓reduceIte] at hpc
                        by_cases e7 : x = f3Add n (f3Sub n o w) u
                        · simp only [e7, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e7.trans h7.symm
                        · simp only [beq_false_of_ne e7, Bool.false_eq_true, ↓reduceIte] at hpc
                          by_cases e8 : x = f3Sub n (f3Sub n o w) u
                          · simp only [e8, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hpc; subst hpc; exact e8.trans h8.symm
                          · simp only [beq_false_of_ne e8, Bool.false_eq_true, ↓reduceIte] at hpc; cases hpc
        -- If `planeOTIdxOpt n o u w A = some _`, then `u = L ku, w = L kw, o = Φ ko`!
        have hsupp_ouw : ∀ o u w, o < 3^n → u < 3^n → w < 3^n → linIndep2 n u w →
            (planeOTIdxOpt n o u w (mkRowAff n [a, b, c])).isSome = true →
            (∃ ko, ko < 9 ∧ o = Φ ko) ∧ (∃ ku, 0 < ku ∧ ku < 9 ∧ u = L ku) ∧ (∃ kw, 0 < kw ∧ kw < 9 ∧ w = L kw) := by
          intro o u w ho hu hw hli hsome
          have hIuw := hIuw_of_li u w hu hw hli
          unfold planeOTIdxOpt mkRowAff at hsome
          simp only [beq_self_eq_true, ↓reduceIte] at hsome
          cases h0 : planeCoordOpt n o u w a with
          | none => rw [h0] at hsome; cases hsome
          | some c0 =>
            cases h1 : planeCoordOpt n o u w b with
            | none => rw [h0, h1] at hsome; cases hsome
            | some c1 =>
              cases h2 : planeCoordOpt n o u w c with
              | none => rw [h0, h1, h2] at hsome; cases hsome
              | some c2 =>
                have hae := hpc_eq o u w a c0 ho hu hw h0
                have hbe := hpc_eq o u w b c1 ho hu hw h1
                have hce := hpc_eq o u w c c2 ho hu hw h2
                have hb1 : f3LinComb n [u, w] (f3Sub 2 c1 c0) = L 1 := by
                  dsimp only [L, B]; rw [hL.2.1, hae, hbe, f3AffMap_sub n o [u, w] hIuw.1 c1 c0]; rfl
                have hb2 : f3LinComb n [u, w] (f3Sub 2 c2 c0) = L 3 := by
                  dsimp only [L, B]; rw [hL.2.2.2.1, hae, hce, f3AffMap_sub n o [u, w] hIuw.1 c2 c0]; rfl
                rcases hspan2_eq u w hu hw hli ⟨f3Sub 2 c1 c0, f3Sub_lt 2 c1 c0, hb1⟩ ⟨f3Sub 2 c2 c0, f3Sub_lt 2 c2 c0, hb2⟩ with ⟨⟨ku, hku0, hku9, hueq⟩, ⟨kw, hkw0, hkw9, hweq⟩⟩
                -- Also `o = a - L_uw c0 = a + L_uw (-c0) ∈ Φ(F_3^2)`!
                have ho_eq : o = Φ (f3Neg 2 (f3Add 2 (f3Scale 2 (c0 % 3) ku) (f3Scale 2 (c0 / 3) kw))) := by
                  have hc0lt := planeCoordOpt_lt n o u w a h0
                  have hsub_oa : f3Sub n o a = f3Neg n (f3LinComb n [u, w] c0) := by
                    rw [hae]; unfold f3AffMap f3Sub
                    rw [f3Neg_add, f3Add_comm n (f3Neg n o), ← f3Add_assoc, f3Add_comm n o, f3Add_assoc, f3Add_neg_self, f3Add_zero n _ (f3Neg_lt n _)]
                  have hluw_eq : f3LinComb n [u, w] c0 = f3LinComb n B (f3Add 2 (f3Scale 2 (c0 % 3) ku) (f3Scale 2 (c0 / 3) kw)) := by
                    rw [show (2 : Nat) = B.length from rfl, f3LinComb_add n B hI2.1,
                        hlin_scale2 B hI2.1, hlin_scale2 B hI2.1]
                    change f3LinComb n [u, w] c0 = f3Add n (f3Scale n (c0 % 3) (L ku)) (f3Scale n (c0 / 3) (L kw))
                    rw [← hueq, ← hweq]
                    simp only [f3LinComb, f3Add_zero n _ (f3Scale_lt n _ w hw)]
                    have : (c0 / 3) % 3 = c0 / 3 := Nat.mod_eq_of_lt (by omega)
                    rw [this]
                  unfold Φ f3AffMap
                  rw [show (2 : Nat) = B.length from rfl, f3LinComb_neg n B hI2.1, show B.length = 2 from rfl, ← hluw_eq, ← hsub_oa]
                  unfold f3Sub; rw [f3Add_comm n o (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n o ho]
                exact ⟨⟨_, f3Neg_lt 2 _, ho_eq⟩, ⟨ku, hku0, hku9, hueq⟩, ⟨kw, hkw0, hkw9, hweq⟩⟩
        -- Collapse the triple sum over `(o, u, w)` to `(Φ ko, L ku, L kw)` (`ko, ku, kw < 9`)!
        have hcO : sumRange (3^n) (fun o => sumRange (3^n) (fun u => sumRange (3^n) (fun w => fPl o u w))) =
            sumRange 9 (fun ko => sumRange (3^n) (fun u => sumRange (3^n) (fun w => fPl (Φ ko) u w))) := by
          refine hsum_aff2 ha hb hc hab hac hbc hnl _ (fun o ho h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
            sumRange_eq_zero (fun u hu => sumRange_eq_zero (fun w hw => ?_)))
          dsimp only [fPl]; split
          · rename_i hli
            cases hk : planeOTIdxOpt n o u w (mkRowAff n [a, b, c]) with
            | none => rfl
            | some k1 =>
              exfalso
              rcases (hsupp_ouw o u w ho hu hw hli (by rw [hk]; rfl)).1 with ⟨ko, hko9, hoeq⟩
              match ko with
              | 0 => exact h0 (hoeq.trans hF.1)
              | 1 => exact h1 (hoeq.trans hF.2.1)
              | 2 => exact h3 (hoeq.trans hF.2.2.1)
              | 3 => exact h2 (hoeq.trans hF.2.2.2.1)
              | 4 => exact h8 (hoeq.trans hF.2.2.2.2.1)
              | 5 => exact h7 (hoeq.trans hF.2.2.2.2.2.1)
              | 6 => exact h4 (hoeq.trans hF.2.2.2.2.2.2.1)
              | 7 => exact h6 (hoeq.trans hF.2.2.2.2.2.2.2.1)
              | 8 => exact h5 (hoeq.trans hF.2.2.2.2.2.2.2.2)
              | _ + 9 => omega
          · rfl
        have hcU : ∀ ko, ko < 9 →
            sumRange (3^n) (fun u => sumRange (3^n) (fun w => fPl (Φ ko) u w)) =
            sumRange 9 (fun ku => sumRange (3^n) (fun w => fPl (Φ ko) (L ku) w)) := by
          intro ko hko
          refine hsum_dir2 ha hb hc hab hac hbc hnl _
            (sumRange_eq_zero (fun w _ => by simp [fPl, linIndep2]))
            (fun u hu h1 h2 h3 h4 h5 h6 h7 h8 => sumRange_eq_zero (fun w hw => ?_))
          dsimp only [fPl]; split
          · rename_i hli
            cases hk : planeOTIdxOpt n (Φ ko) u w (mkRowAff n [a, b, c]) with
            | none => rfl
            | some k1 =>
              exfalso
              rcases (hsupp_ouw (Φ ko) u w (f3AffMap_lt n a B ko) hu hw hli (by rw [hk]; rfl)).2.1 with ⟨ku, hku0, hku9, hueq⟩
              match ku with
              | 0 => omega
              | 1 => exact h1 (hueq.trans hL.2.1)
              | 2 => exact h2 (hueq.trans hL.2.2.1)
              | 3 => exact h3 (hueq.trans hL.2.2.2.1)
              | 4 => exact h7 (hueq.trans hL.2.2.2.2.1)
              | 5 => exact h5 (hueq.trans hL.2.2.2.2.2.1)
              | 6 => exact h4 (hueq.trans hL.2.2.2.2.2.2.1)
              | 7 => exact h6 (hueq.trans hL.2.2.2.2.2.2.2.1)
              | 8 => exact h8 (hueq.trans hL.2.2.2.2.2.2.2.2)
              | _ + 9 => omega
          · rfl
        have hcW : ∀ ko ku, ko < 9 → ku < 9 →
            sumRange (3^n) (fun w => fPl (Φ ko) (L ku) w) =
            sumRange 9 (fun kw => fPl (Φ ko) (L ku) (L kw)) := by
          intro ko ku hko hku
          refine hsum_dir2 ha hb hc hab hac hbc hnl _ (by simp [fPl, linIndep2])
            (fun w hw h1 h2 h3 h4 h5 h6 h7 h8 => ?_)
          dsimp only [fPl]; split
          · rename_i hli
            cases hk : planeOTIdxOpt n (Φ ko) (L ku) w (mkRowAff n [a, b, c]) with
            | none => rfl
            | some k1 =>
              exfalso
              rcases (hsupp_ouw (Φ ko) (L ku) w (f3AffMap_lt n a B ko) (f3LinComb_lt n B hI2.1 ku) hw hli (by rw [hk]; rfl)).2.2 with ⟨kw, hkw0, hkw9, hweq⟩
              match kw with
              | 0 => omega
              | 1 => exact h1 (hweq.trans hL.2.1)
              | 2 => exact h2 (hweq.trans hL.2.2.1)
              | 3 => exact h3 (hweq.trans hL.2.2.2.1)
              | 4 => exact h7 (hweq.trans hL.2.2.2.2.1)
              | 5 => exact h5 (hweq.trans hL.2.2.2.2.2.1)
              | 6 => exact h4 (hweq.trans hL.2.2.2.2.2.2.1)
              | 7 => exact h6 (hweq.trans hL.2.2.2.2.2.2.2.1)
              | 8 => exact h8 (hweq.trans hL.2.2.2.2.2.2.2.2)
              | _ + 9 => omega
          · rfl
        rw [hcO, sumRange_congr hcU, sumRange_congr (fun ko hko => sumRange_congr (fun ku hku => hcW ko ku hko hku))]
        -- Pullback `planeCoordOpt` along `Φ`!
        have hΦeq : ∀ x y, x < 9 → y < 9 → (Φ x == Φ y) = (x == y) := by
          intro x y hx hy; by_cases h : x = y
          · subst h; simp
          · rw [beq_false_of_ne (fun heq => h (f3AffMap_inj hI2 hx hy heq)), beq_false_of_ne h]
        have hpc_pull : ∀ ko ku kw x, ko < 9 → ku < 9 → kw < 9 → x < 9 →
            planeCoordOpt n (Φ ko) (L ku) (L kw) (Φ x) = planeCoordOpt 2 ko ku kw x := by
          intro ko ku kw x hko hku hkw hx
          have hadd : ∀ p d, f3Add n (Φ p) (L d) = Φ (f3Add 2 p d) := fun p d => by
            unfold Φ L f3AffMap; rw [f3Add_assoc, ← f3LinComb_add n B hI2.1 p d]; rfl
          have hsub : ∀ p d, f3Sub n (Φ p) (L d) = Φ (f3Sub 2 p d) := fun p d => by
            unfold Φ L f3AffMap f3Sub
            rw [f3Add_assoc, ← f3LinComb_neg n B hI2.1 d, show B.length = 2 from rfl, ← f3LinComb_add n B hI2.1 p (f3Neg 2 d)]; rfl
          unfold planeCoordOpt; dsimp only
          rw [hadd ko kw, hsub ko kw, hadd ko ku, hsub ko ku,
              hadd (f3Add 2 ko kw) ku, hsub (f3Add 2 ko kw) ku,
              hadd (f3Sub 2 ko kw) ku, hsub (f3Sub 2 ko kw) ku,
              hΦeq x ko hx hko, hΦeq x _ hx (f3Add_lt 2 ko ku), hΦeq x _ hx (f3Sub_lt 2 ko ku),
              hΦeq x _ hx (f3Add_lt 2 ko kw), hΦeq x _ hx (f3Add_lt 2 _ ku), hΦeq x _ hx (f3Sub_lt 2 _ ku),
              hΦeq x _ hx (f3Sub_lt 2 ko kw), hΦeq x _ hx (f3Add_lt 2 _ ku), hΦeq x _ hx (f3Sub_lt 2 _ ku)]
        have hpc_none : ∀ ko ku kw x, ko < 9 → ku < 9 → kw < 9 → (∀ c0, c0 < 9 → x ≠ Φ c0) →
            planeCoordOpt n (Φ ko) (L ku) (L kw) x = none := by
          intro ko ku kw x hko hku hkw hnot
          have hadd : ∀ p d, f3Add n (Φ p) (L d) = Φ (f3Add 2 p d) := fun p d => by
            unfold Φ L f3AffMap; rw [f3Add_assoc, ← f3LinComb_add n B hI2.1 p d]; rfl
          have hsub : ∀ p d, f3Sub n (Φ p) (L d) = Φ (f3Sub 2 p d) := fun p d => by
            unfold Φ L f3AffMap f3Sub
            rw [f3Add_assoc, ← f3LinComb_neg n B hI2.1 d, show B.length = 2 from rfl, ← f3LinComb_add n B hI2.1 p (f3Neg 2 d)]; rfl
          unfold planeCoordOpt; dsimp only
          rw [hadd ko kw, hsub ko kw, hadd ko ku, hsub ko ku,
              hadd (f3Add 2 ko kw) ku, hsub (f3Add 2 ko kw) ku,
              hadd (f3Sub 2 ko kw) ku, hsub (f3Sub 2 ko kw) ku,
              beq_false_of_ne (hnot ko hko), beq_false_of_ne (hnot _ (f3Add_lt 2 ko ku)),
              beq_false_of_ne (hnot _ (f3Sub_lt 2 ko ku)), beq_false_of_ne (hnot _ (f3Add_lt 2 ko kw)),
              beq_false_of_ne (hnot _ (f3Add_lt 2 _ ku)), beq_false_of_ne (hnot _ (f3Sub_lt 2 _ ku)),
              beq_false_of_ne (hnot _ (f3Sub_lt 2 ko kw)), beq_false_of_ne (hnot _ (f3Add_lt 2 _ ku)),
              beq_false_of_ne (hnot _ (f3Sub_lt 2 _ ku))]
          simp
        have hli_iff : ∀ ku kw, ku < 9 → kw < 9 → (linIndep2 n (L ku) (L kw) ↔ linIndep2 2 ku kw) := by
          intro ku kw hku hkw
          have hL0 : L 0 = 0 := hL.1
          have hLneg : f3Neg n (L ku) = L (f3Neg 2 ku) := (f3LinComb_neg n B hI2.1 ku).symm
          have hkuB : ku < 3 ^ B.length := by simpa [B] using hku
          have hkwB : kw < 3 ^ B.length := by simpa [B] using hkw
          have h0B : 0 < 3 ^ B.length := by simp [B]
          have hnB : f3Neg 2 ku < 3 ^ B.length := by simpa [B] using f3Neg_lt 2 ku
          unfold linIndep2
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨fun h => h1 (by rw [h, hL0]), fun h => h2 (by rw [h, hL0]),
                    fun h => h3 (by rw [h]), fun h => h4 (by rw [hLneg, h])⟩
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨fun h => h1 (hI2.2 ku 0 hkuB h0B (h.trans hL0.symm)),
                    fun h => h2 (hI2.2 kw 0 hkwB h0B (h.trans hL0.symm)),
                    fun h => h3 (hI2.2 kw ku hkwB hkuB h),
                    fun h => h4 (hI2.2 kw (f3Neg 2 ku) hkwB hnB (h.trans hLneg))⟩
        let A := mkRowAff n [a, b, c]; let B' := mkRowAff n [d, e, f]
        let coordOf (x : Nat) : Option Nat :=
          if x == A.p0 then some 0 else if x == A.p1 then some 1 else if x == A.t01 then some 2
          else if x == A.p2 then some 3 else if x == A.q2 then some 4 else if x == A.q1 then some 5
          else if x == A.t02 then some 6 else if x == A.q0 then some 7 else if x == A.t12 then some 8
          else none
        have hcoord_some : ∀ x c0, coordOf x = some c0 → c0 < 9 ∧ x = Φ c0 := by
          intro x c0 hco; dsimp only [coordOf, A] at hco; simp only [hA2] at hco
          by_cases e0 : x = Φ 0
          · simp only [e0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e0⟩
          · simp only [beq_false_of_ne e0, Bool.false_eq_true, ↓reduceIte] at hco
            by_cases e1 : x = Φ 1
            · simp only [e1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e1⟩
            · simp only [beq_false_of_ne e1, Bool.false_eq_true, ↓reduceIte] at hco
              by_cases e2 : x = Φ 2
              · simp only [e2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e2⟩
              · simp only [beq_false_of_ne e2, Bool.false_eq_true, ↓reduceIte] at hco
                by_cases e3 : x = Φ 3
                · simp only [e3, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e3⟩
                · simp only [beq_false_of_ne e3, Bool.false_eq_true, ↓reduceIte] at hco
                  by_cases e4 : x = Φ 4
                  · simp only [e4, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e4⟩
                  · simp only [beq_false_of_ne e4, Bool.false_eq_true, ↓reduceIte] at hco
                    by_cases e5 : x = Φ 5
                    · simp only [e5, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e5⟩
                    · simp only [beq_false_of_ne e5, Bool.false_eq_true, ↓reduceIte] at hco
                      by_cases e6 : x = Φ 6
                      · simp only [e6, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e6⟩
                      · simp only [beq_false_of_ne e6, Bool.false_eq_true, ↓reduceIte] at hco
                        by_cases e7 : x = Φ 7
                        · simp only [e7, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e7⟩
                        · simp only [beq_false_of_ne e7, Bool.false_eq_true, ↓reduceIte] at hco
                          by_cases e8 : x = Φ 8
                          · simp only [e8, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hco; subst hco; exact ⟨by decide, e8⟩
                          · simp only [beq_false_of_ne e8, Bool.false_eq_true, ↓reduceIte] at hco; cases hco
        have hcoord_none : ∀ x, coordOf x = none → ∀ c0, c0 < 9 → x ≠ Φ c0 := by
          intro x hco c0 hc0 heq
          dsimp only [coordOf, A] at hco; simp only [hA2, heq] at hco
          rw [hΦeq c0 0 hc0 (by decide), hΦeq c0 1 hc0 (by decide), hΦeq c0 2 hc0 (by decide),
              hΦeq c0 3 hc0 (by decide), hΦeq c0 4 hc0 (by decide), hΦeq c0 5 hc0 (by decide),
              hΦeq c0 6 hc0 (by decide), hΦeq c0 7 hc0 (by decide), hΦeq c0 8 hc0 (by decide)] at hco
          match c0 with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp at hco
          | _ + 9 => omega
        -- Case split on `coordOf d, coordOf e, coordOf f`!
        cases hc0 : coordOf d with
        | none =>
          have h0 : ∀ ko ku kw, ko < 9 → ku < 9 → kw < 9 → fPl (Φ ko) (L ku) (L kw) = 0 := by
            intro ko ku kw hko hku hkw; dsimp only [fPl]; split
            · have hnone : planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [d, e, f]) = none := by
                unfold planeOTIdxOpt mkRowAff; simp only [beq_self_eq_true, ↓reduceIte,
                  hpc_none ko ku kw d hko hku hkw (hcoord_none d hc0)]
              rw [hnone]; cases planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [a, b, c]) <;> rfl
            · rfl
          rw [sumRange_eq_zero (fun ko hko => sumRange_eq_zero (fun ku hku => sumRange_eq_zero (fun kw hkw => h0 ko ku kw hko hku hkw)))]
          change (0 : Int) = 432 * match coordOf d, coordOf e, coordOf f with | some _, some _, some _ => _ | _, _, _ => 0
          rw [hc0]; rfl
        | some c0 =>
          cases hc1 : coordOf e with
          | none =>
            have h0 : ∀ ko ku kw, ko < 9 → ku < 9 → kw < 9 → fPl (Φ ko) (L ku) (L kw) = 0 := by
              intro ko ku kw hko hku hkw; dsimp only [fPl]; split
              · have hnone : planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [d, e, f]) = none := by
                  unfold planeOTIdxOpt mkRowAff; simp only [beq_self_eq_true, ↓reduceIte,
                    hpc_none ko ku kw e hko hku hkw (hcoord_none e hc1)]
                  cases planeCoordOpt n (Φ ko) (L ku) (L kw) d <;> rfl
                rw [hnone]; cases planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [a, b, c]) <;> rfl
              · rfl
            rw [sumRange_eq_zero (fun ko hko => sumRange_eq_zero (fun ku hku => sumRange_eq_zero (fun kw hkw => h0 ko ku kw hko hku hkw)))]
            change (0 : Int) = 432 * match coordOf d, coordOf e, coordOf f with | some _, some _, some _ => _ | _, _, _ => 0
            rw [hc0, hc1]; rfl
          | some c1 =>
            cases hc2 : coordOf f with
            | none =>
              have h0 : ∀ ko ku kw, ko < 9 → ku < 9 → kw < 9 → fPl (Φ ko) (L ku) (L kw) = 0 := by
                intro ko ku kw hko hku hkw; dsimp only [fPl]; split
                · have hnone : planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [d, e, f]) = none := by
                    unfold planeOTIdxOpt mkRowAff; simp only [beq_self_eq_true, ↓reduceIte,
                      hpc_none ko ku kw f hko hku hkw (hcoord_none f hc2)]
                    cases planeCoordOpt n (Φ ko) (L ku) (L kw) d <;> cases planeCoordOpt n (Φ ko) (L ku) (L kw) e <;> rfl
                  rw [hnone]; cases planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [a, b, c]) <;> rfl
                · rfl
              rw [sumRange_eq_zero (fun ko hko => sumRange_eq_zero (fun ku hku => sumRange_eq_zero (fun kw hkw => h0 ko ku kw hko hku hkw)))]
              change (0 : Int) = 432 * match coordOf d, coordOf e, coordOf f with | some _, some _, some _ => _ | _, _, _ => 0
              rw [hc0, hc1, hc2]; rfl
            | some c2 =>
              rcases hcoord_some d c0 hc0 with ⟨hc0lt, hdeq⟩
              rcases hcoord_some e c1 hc1 with ⟨hc1lt, heeq⟩
              rcases hcoord_some f c2 hc2 with ⟨hc2lt, hfeq⟩
              have hc01 : c0 ≠ c1 := fun h => hde (by rw [hdeq, heeq, h])
              have hc02 : c0 ≠ c2 := fun h => hdf (by rw [hdeq, hfeq, h])
              have hc12 : c1 ≠ c2 := fun h => hef (by rw [heeq, hfeq, h])
              have hcnl : f3Third 2 c0 c1 ≠ c2 := fun h => hnlJ (by
                rw [hdeq, heeq, hfeq, f3AffMap_third n a B ha hI2.1 c0 c1]; change Φ (f3Third 2 c0 c1) = Φ c2; rw [h])
              have hval_pl : ∀ ko ku kw, ko < 9 → ku < 9 → kw < 9 →
                  fPl (Φ ko) (L ku) (L kw) =
                  if linIndep2 2 ku kw then
                    qConv (triToOT 0 1 3).1 (triToOT c0 c1 c2).1 (f3Sub2 (triToOT 0 1 3).2 (triToOT c0 c1 c2).2)
                  else 0 := by
                intro ko ku kw hko hku hkw
                dsimp only [fPl]
                by_cases hli : linIndep2 2 ku kw
                · rw [ite_eq_left ((hli_iff ku kw hku hkw).mpr hli), ite_eq_left hli]
                  have hA_pull : planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [a, b, c]) =
                      planeOTIdxOpt 2 ko ku kw (mkRowAff 2 [0, 1, 3]) := by
                    rw [hA2]; unfold planeOTIdxOpt; dsimp only
                    simp only [beq_self_eq_true, ↓reduceIte,
                               hpc_pull ko ku kw 0 hko hku hkw (by decide),
                               hpc_pull ko ku kw 1 hko hku hkw (by decide),
                               hpc_pull ko ku kw 3 hko hku hkw (by decide)]
                    rfl
                  have hB_pull : planeOTIdxOpt n (Φ ko) (L ku) (L kw) (mkRowAff n [d, e, f]) =
                      planeOTIdxOpt 2 ko ku kw (mkRowAff 2 [c0, c1, c2]) := by
                    unfold planeOTIdxOpt mkRowAff
                    simp only [beq_self_eq_true, ↓reduceIte, hdeq, heeq, hfeq,
                               hpc_pull ko ku kw c0 hko hku hkw hc0lt,
                               hpc_pull ko ku kw c1 hko hku hkw hc1lt,
                               hpc_pull ko ku kw c2 hko hku hkw hc2lt]
                  rw [hA_pull, hB_pull]
                  exact plane_frame_f32_eq hko hku hkw hli hc0lt hc1lt hc2lt hc01 hc02 hc12 hcnl
                · rw [ite_eq_right (fun h => hli ((hli_iff ku kw hku hkw).mp h)), ite_eq_right hli]
              rw [sumRange_congr (fun ko hko => sumRange_congr (fun ku hku => sumRange_congr (fun kw hkw => hval_pl ko ku kw hko hku hkw)))]
              have hcnt432 : ∀ (C : Int),
                  sumRange 9 (fun _ => sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then C else 0))) = 432 * C := by
                intro C
                have h1 : ∀ (_ko : Nat), sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then C else 0)) = 48 * C := by
                  intro _
                  have hmul : sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then C else 0)) =
                      C * sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then (1 : Int) else 0)) := by
                    rw [← sumRange_mul_left]; refine sumRange_congr (fun _ _ => ?_)
                    rw [← sumRange_mul_left]; refine sumRange_congr (fun _ _ => by split <;> simp)
                  have h48 : sumRange 9 (fun ku => sumRange 9 (fun kw => if linIndep2 2 ku kw then (1 : Int) else 0)) = 48 := by decide
                  rw [hmul, h48, Int.mul_comm]
                rw [sumRange_congr (fun ko _ => h1 ko)]
                simp only [sumRange]; omega
              rw [hcnt432]
              change 432 * qConv (triToOT 0 1 3).1 (triToOT c0 c1 c2).1 (f3Sub2 (triToOT 0 1 3).2 (triToOT c0 c1 c2).2) =
                     432 * match coordOf d, coordOf e, coordOf f with | some x0, some x1, some x2 => _ | _, _, _ => 0
              rw [hc0, hc1, hc2]
      -- Combine all 6 terms for `|I| = |J| = 3`!
      have hEq6 : ∀ (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : Int),
          x0 = y0 → x1 = y1 → x2 = y2 → x3 = y3 → x4 = y4 → x5 = y5 →
          93312 * x0 + 432 * x1 + 216 * x2 + 432 * x3 + 432 * x4 + 432 * x5 =
          216 * (2 * (216 * y0 + y1 + y3 + y4 + y5) + y2) := by intros; subst_vars; omega
      rw [hFin, hInf, hLine, hLinf, hPlane]
      unfold kEmpty; dsimp only
      have hsz3 : (mkRowAff n [a, b, c]).size = 3 := rfl
      have hsz3J : (mkRowAff n [d, e, f]).size = 3 := rfl
      rw [hsz3, hsz3J]
      simp only [show ¬ (3 < 2) by decide, show ((3 : Nat) == 3) = true from rfl, Bool.and_self, ↓reduceIte, Int.mul_assoc]
      refine hEq6 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl ?_ rfl ?_
      · have hadd : ∀ {a1 b1 a2 b2 : Int}, a1 = b1 → a2 = b2 → a1 + a2 = b1 + b2 := fun h1 h2 => by rw [h1, h2]
        let A0 := mkRowAff n [a, b, c]; let B0 := mkRowAff n [d, e, f]
        refine hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
        · cases lineProfAff A0.p0  A0.p1  A0.t01 A0.d10 A0 <;> cases lineProfAff A0.p0  A0.p1  A0.t01 A0.d10 B0 <;> rfl
        · cases lineProfAff A0.p2  A0.q2  A0.q1  A0.d10 A0 <;> cases lineProfAff A0.p2  A0.q2  A0.q1  A0.d10 B0 <;> rfl
        · cases lineProfAff A0.t02 A0.q0  A0.t12 A0.d10 A0 <;> cases lineProfAff A0.t02 A0.q0  A0.t12 A0.d10 B0 <;> rfl
        · cases lineProfAff A0.p0  A0.p2  A0.t02 A0.d20 A0 <;> cases lineProfAff A0.p0  A0.p2  A0.t02 A0.d20 B0 <;> rfl
        · cases lineProfAff A0.p1  A0.q2  A0.q0  A0.d20 A0 <;> cases lineProfAff A0.p1  A0.q2  A0.q0  A0.d20 B0 <;> rfl
        · cases lineProfAff A0.t01 A0.q1  A0.t12 A0.d20 A0 <;> cases lineProfAff A0.t01 A0.q1  A0.t12 A0.d20 B0 <;> rfl
        · cases lineProfAff A0.p1  A0.p2  A0.t12 A0.d21 A0 <;> cases lineProfAff A0.p1  A0.p2  A0.t12 A0.d21 B0 <;> rfl
        · cases lineProfAff A0.p0  A0.q1  A0.q0  A0.d21 A0 <;> cases lineProfAff A0.p0  A0.q1  A0.q0  A0.d21 B0 <;> rfl
        · cases lineProfAff A0.t01 A0.q2  A0.t02 A0.d21 A0 <;> cases lineProfAff A0.t01 A0.q2  A0.t02 A0.d21 B0 <;> rfl
        · cases lineProfAff A0.p0  A0.q2  A0.t12 A0.s3  A0 <;> cases lineProfAff A0.p0  A0.q2  A0.t12 A0.s3  B0 <;> rfl
        · cases lineProfAff A0.p1  A0.q1  A0.t02 A0.s3  A0 <;> cases lineProfAff A0.p1  A0.q1  A0.t02 A0.s3  B0 <;> rfl
        · cases lineProfAff A0.p2  A0.q0  A0.t01 A0.s3  A0 <;> cases lineProfAff A0.p2  A0.q0  A0.t01 A0.s3  B0 <;> rfl
      · cases (if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).p0 then some 0
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).p1 then some 1
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).t01 then some 2
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).p2 then some 3
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).q2 then some 4
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).q1 then some 5
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).t02 then some 6
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).q0 then some 7
               else if (mkRowAff n [d, e, f]).p0 == (mkRowAff n [a, b, c]).t12 then some 8 else none) <;>
        cases (if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).p0 then some 0
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).p1 then some 1
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).t01 then some 2
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).p2 then some 3
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).q2 then some 4
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).q1 then some 5
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).t02 then some 6
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).q0 then some 7
               else if (mkRowAff n [d, e, f]).p1 == (mkRowAff n [a, b, c]).t12 then some 8 else none) <;>
        cases (if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).p0 then some 0
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).p1 then some 1
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).t01 then some 2
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).p2 then some 3
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).q2 then some 4
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).q1 then some 5
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).t02 then some 6
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).q0 then some 7
               else if (mkRowAff n [d, e, f]).p2 == (mkRowAff n [a, b, c]).t12 then some 8 else none) <;> rfl
  | _::_::_::_::_ => exact False.elim hI

/-! ## Section 6. Master All-Dimension PSD & Headline Theorems -/

/-- For EVERY dimension `n : Nat` and EVERY line-free `I, J` (`|I|, |J| ≤ 3`),
    `kTotal n I J = 432 * muPG3 n (I ++ J)` (using manifest symmetry when `|I| > |J|`)! -/
theorem kTotal_eq_muPG3_all_n (n : Nat) (I J : List Nat)
    (hI : isLineFreeSmall n I) (hJ : isLineFreeSmall n J) :
    kTotal n I J = 432 * muPG3 n (I ++ J) := by
  by_cases hle : I.length ≤ J.length
  · rw [kTotal_eq_pg3Closed n I J hI hJ hle, pg3Closed_eq_muPG3_all_n n I J hI hJ hle]; omega
  · have hle' : J.length ≤ I.length := by omega
    rw [kTotal_symm n I J, kTotal_eq_pg3Closed n J I hJ hI hle', pg3Closed_eq_muPG3_all_n n J I hJ hI hle']
    have hext : muPG3 n (J ++ I) = muPG3 n (I ++ J) :=
      muPG3_ext n (fun z => by simp only [List.mem_append, or_comm])
    rw [hext]; omega

private theorem pos_mul_nonneg_inv {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hlt : x < 0 := by omega
    have hmul : c * x < 0 := Int.mul_neg_of_pos_of_neg hc hlt
    omega

/-- **EXACT ALL-DIMENSION DEGREE-6 PSD THEOREM**:
    `∀ n : Nat, ∀ v : List Nat → Int, 0 ≤ quadL3 n (muPG3 n) v`! -/
theorem quadL3_muPG3_nonneg (n : Nat) (v : List Nat → Int) :
    0 ≤ quadL3 n (muPG3 n) v := by
  refine pos_mul_nonneg_inv (c := 432) (by decide) ?_
  have hEq : 432 * quadL3 n (muPG3 n) v = pg3FrameForm n v := by
    rw [pg3FrameForm_eq_sumRows3 n v]
    unfold quadL3
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun I hI => ?_)
    rw [← sumRows3_mul_left]
    refine sumRows3_congr_valid n (fun J hJ => ?_)
    rw [kTotal_eq_muPG3_all_n n I J hI hJ]; grind
  rw [hEq]
  exact pg3FrameForm_nonneg n v

/-- **HEADLINE THEOREM (LINK 1 — CRITICAL-DIAGONAL `r = k = 3` DEGREE-6 SoS CAP-SET BARRIER)**:
    For **every** dimension `n : Nat`, the Projective-Grassmannian moment vector `muPG3 n`
    at denominator `D_FULL = 25,412,184` is feasible for the full Order-3 nonnegativity-constrained
    Lasserre relaxation `L_3^+(H_3(F_3^n))` and achieves exact value `3^n / 7`! -/
theorem lasserre3_capset_pg3_all_n (n : Nat) :
    FeasibleL3PlusF3 n 25412184 (muPG3 n) ∧
    7 * sumObj3 n (muPG3 n) = (3 ^ n : Int) * 25412184 := by
  refine ⟨⟨⟨by decide, muPG3_nil n, fun _ _ h => muPG3_ext n h,
            fun U a b ha hb hab haU hbU htU => muPG3_line_zero n U a b ha hb hab haU hbU htU,
            fun v => quadL3_muPG3_nonneg n v⟩,
          fun U => muPG3_nonneg n U⟩,
          sumObj3_muPG3 n⟩

/-- **EXPONENTIAL DEGREE-6 SoS INTEGRALITY GAP AGAINST ELLENBERG–GIJSWIJT (`∀ n ≥ 23`)**:
    Since `r_3(F_3^n) ≤ (2756 / 1000)^n` (Ellenberg–Gijswijt 2017) and `L_3^+(H_3(F_3^n)) ≥ 3^n / 7`,
    for EVERY `n ≥ 23`, `(3^n / 7) > (2756 / 1000)^n`, growing exponentially as `(1/7) * (3000/2756)^n`! -/
theorem lasserre3_capset_exponential_gap (n : Nat) (hn : 23 ≤ n) :
    7 * (2756 : Int) ^ n < (3 ^ n : Int) * (1000 : Int) ^ n := by
  have hbase : 7 * (2756 : Int) ^ 23 < (3 ^ 23 : Int) * (1000 : Int) ^ 23 := by decide
  have hstep : ∀ k, 7 * (2756 : Int) ^ (23 + k) < (3 ^ (23 + k) : Int) * (1000 : Int) ^ (23 + k) := by
    intro k; induction k with
    | zero => exact hbase
    | succ m ih =>
      have hp1 : (2756 : Int) ^ (23 + (m + 1)) = (2756 : Int) ^ (23 + m) * 2756 := by
        rw [← Nat.add_assoc, Int.pow_succ]
      have hp2 : (3 : Int) ^ (23 + (m + 1)) * (1000 : Int) ^ (23 + (m + 1)) =
                 ((3 : Int) ^ (23 + m) * (1000 : Int) ^ (23 + m)) * 3000 := by
        rw [← Nat.add_assoc, Int.pow_succ, Int.pow_succ]; grind
      rw [hp1, hp2]
      have hpos : (0 : Int) < (3 : Int) ^ (23 + m) * (1000 : Int) ^ (23 + m) :=
        Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
      have hmul : (7 * (2756 : Int) ^ (23 + m)) * 2756 < ((3 : Int) ^ (23 + m) * (1000 : Int) ^ (23 + m)) * 2756 :=
        Int.mul_lt_mul_of_pos_right ih (by decide)
      grind
  have heq : n = 23 + (n - 23) := by omega
  rw [heq]; exact hstep (n - 23)

/-! ## Section 7. Concrete Non-Vacuity & Negative Tamper Controls -/

/-- Concrete 4-cap `{0, 1, 3, 4}` in `F_3^2` satisfies `FeasibleL3PlusF3` with objective `4`. -/
theorem nonvacuity_cap4_f32 :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
    FeasibleL3PlusF3 2 1 (indMu A) ∧ sumObj3 2 (indMu A) = 4 := by
  intro A
  have hCap : IsCapSetF3 2 A := by
    have hck : checkAllNat 9 (fun a => checkAllNat 9 (fun b =>
        if a == b || !(A a && A b) then true else !A (f3Third 2 a b))) = true := by decide
    intro a b ha hb hab hAa hAb
    have h := checkAllNat_spec (checkAllNat_spec hck a ha) b hb
    rw [beq_false_of_ne hab, hAa, hAb] at h; simpa using h
  have h := indicator_feasibleL3PlusF3 2 A hCap
  refine ⟨h.1, ?_⟩
  rw [h.2]; decide

/-- Concrete non-vacuity of `lasserre3_capset_pg3_all_n` at `n = 0, 1, 2, 3`. -/
theorem nonvacuity_pg3_small_dims :
    sumObj3 0 (muPG3 0) = 3630312 ∧
    sumObj3 1 (muPG3 1) = 10890936 ∧
    sumObj3 2 (muPG3 2) = 32672808 ∧
    sumObj3 3 (muPG3 3) = 98018424 := by
  have h0 := sumObj3_muPG3 0; have p0 : (3 : Int) ^ 0 = 1 := rfl; rw [p0] at h0
  have h1 := sumObj3_muPG3 1; have p1 : (3 : Int) ^ 1 = 3 := rfl; rw [p1] at h1
  have h2 := sumObj3_muPG3 2; have p2 : (3 : Int) ^ 2 = 9 := rfl; rw [p2] at h2
  have h3 := sumObj3_muPG3 3; have p3 : (3 : Int) ^ 3 = 27 := rfl; rw [p3] at h3
  omega

/-- Negative tamper control 1: constant `mu ≡ 1` violates affine-line ideal vanishing on `F_3^1`. -/
theorem tamper_const_one_not_feasible : ¬ FeasibleL3F3 1 1 (fun _ => 1) := by
  intro hF
  have hz := hF.2.2.2.1 [0, 1, 2] 0 1 (by decide) (by decide) (by decide) (by simp) (by simp) (by decide)
  exact absurd hz (by decide)

/-- Negative tamper control 2: naive Degree-6 Bernoulli `p = 1/2` (which passes Order-1 `L_1` and
    exceeds `r_3(F_3^2) = 4` with value `9/2`) FAILS Order-3 PSD (`quadL3 = -8 < 0`) already on `F_3^2`! -/
def muNaiveHalf (n : Nat) (U : List Nat) : Int :=
  let S := canonSet U
  if hasF3LineBool n S then 0
  else match S.length with
    | 0 => 64 | 1 => 32 | 2 => 16 | 3 => 8 | 4 => 4 | 5 => 2 | 6 => 1 | _ => 0

theorem tamper_naive_half_fails_L3_n2 : ¬ FeasibleL3F3 2 64 (muNaiveHalf 2) := by
  intro hF
  let v : List Nat → Int := fun R =>
    if R == [0, 1] then 2
    else if R == [0, 1, 3] || R == [0, 1, 4] || R == [0, 1, 5] ||
            R == [0, 1, 6] || R == [0, 1, 7] || R == [0, 1, 8] then -1
    else 0
  -- Collapse `sumRows3 2 (fun I => v I * g I)` directly to its 7-term support (0.01s kernel check)!
  have hsup : ∀ (g : List Nat → Int),
      sumRows3 2 (fun I => v I * g I) =
      2 * g [0, 1] - g [0, 1, 3] - g [0, 1, 4] - g [0, 1, 5] - g [0, 1, 6] - g [0, 1, 7] - g [0, 1, 8] := by
    intro g
    unfold sumRows3
    have h0 : v [] * g [] = 0 := by simp [v]
    have h1 : sumRange 9 (fun a => v [a] * g [a]) = 0 := sumRange_eq_zero (fun a _ => by simp [v])
    have h2 : sumRange 9 (fun a => sumRange 9 (fun b => if a < b then v [a, b] * g [a, b] else 0)) = 2 * g [0, 1] := by
      have ha : ∀ a, a < 9 → sumRange 9 (fun b => if a < b then v [a, b] * g [a, b] else 0) =
          if a = 0 then 2 * g [0, 1] else 0 := by
        intro a ha
        by_cases ha0 : a = 0
        · subst ha0
          have hb : ∀ b, b < 9 → (if 0 < b then v [0, b] * g [0, b] else 0) = if b = 1 then 2 * g [0, 1] else 0 := by
            intro b hb; match b with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [v] | _ + 9 => omega
          rw [sumRange_congr hb, sumRange_single_val' (by decide), ite_eq_left rfl]
        · rw [ite_eq_right ha0]
          refine sumRange_eq_zero (fun b _ => by split; simp [v, ha0]; rfl)
      rw [sumRange_congr ha, sumRange_single_val' (by decide)]
    have h3 : sumRange 9 (fun a => sumRange 9 (fun b => sumRange 9 (fun c =>
        if a < b ∧ b < c ∧ c ≠ f3Third 2 a b then v [a, b, c] * g [a, b, c] else 0))) =
        -(g [0, 1, 3] + g [0, 1, 4] + g [0, 1, 5] + g [0, 1, 6] + g [0, 1, 7] + g [0, 1, 8]) := by
      have ha : ∀ a, a < 9 → sumRange 9 (fun b => sumRange 9 (fun c =>
          if a < b ∧ b < c ∧ c ≠ f3Third 2 a b then v [a, b, c] * g [a, b, c] else 0)) =
          if a = 0 then -(g [0, 1, 3] + g [0, 1, 4] + g [0, 1, 5] + g [0, 1, 6] + g [0, 1, 7] + g [0, 1, 8]) else 0 := by
        intro a ha
        by_cases ha0 : a = 0
        · subst ha0
          have hb : ∀ b, b < 9 → sumRange 9 (fun c =>
              if 0 < b ∧ b < c ∧ c ≠ f3Third 2 0 b then v [0, b, c] * g [0, b, c] else 0) =
              if b = 1 then -(g [0, 1, 3] + g [0, 1, 4] + g [0, 1, 5] + g [0, 1, 6] + g [0, 1, 7] + g [0, 1, 8]) else 0 := by
            intro b hb
            by_cases hb1 : b = 1
            · subst hb1; rw [ite_eq_left rfl]
              have hc : ∀ c, c < 9 → (if 0 < 1 ∧ 1 < c ∧ c ≠ f3Third 2 0 1 then v [0, 1, c] * g [0, 1, c] else 0) =
                  match c with | 3 | 4 | 5 | 6 | 7 | 8 => -g [0, 1, c] | _ => 0 := by
                intro c hc; match c with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [v, f3Third, f3Add, f3Neg] | _ + 9 => omega
              rw [sumRange_congr hc]; simp only [sumRange]; omega
            · rw [ite_eq_right hb1]
              refine sumRange_eq_zero (fun c _ => by split; simp [v, hb1]; rfl)
          rw [sumRange_congr hb, sumRange_single_val' (by decide), ite_eq_left rfl]
        · rw [ite_eq_right ha0]
          refine sumRange_eq_zero (fun b _ => sumRange_eq_zero (fun c _ => by
            split; simp [v, ha0]; rfl))
      rw [sumRange_congr ha, sumRange_single_val' (by decide)]
    dsimp only
    rw [show 3 ^ 2 = 9 from rfl, h0, h1, h2, h3]
    omega
  have hq : quadL3 2 (muNaiveHalf 2) v = -8 := by
    unfold quadL3
    have hmul : ∀ I, sumRows3 2 (fun J => v I * v J * muNaiveHalf 2 (I ++ J)) =
        v I * sumRows3 2 (fun J => v J * muNaiveHalf 2 (I ++ J)) := by
      intro I; rw [← sumRows3_mul_left]; refine sumRows3_congr_valid 2 (fun J _ => by grind)
    rw [sumRows3_congr_valid 2 (fun I _ => hmul I), hsup]
    rw [hsup, hsup, hsup, hsup, hsup, hsup, hsup]
    decide
  have hpos := hF.2.2.2.2 v
  omega

end Lasserre3CapSetPG3

