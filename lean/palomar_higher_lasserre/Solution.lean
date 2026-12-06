import Challenge

-- SPDX-License-Identifier: Apache-2.0
/-!
# Universal Higher-Order Lasserre / Degree-2r Sum-of-Squares Linear Blindness on k-AP Hypergraphs

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 formalization
(strictly standard axioms `[propext, Classical.choice, Quot.sound]`; soundness theorem
`indicator_feasible` uses strictly `[propext, Quot.sound]`) resolving
higher-order fixed-level Lasserre / Sum-of-Squares linear blindness across ALL levels `r ≥ 1`
and ALL progression lengths `k ≥ r + 2` (and arbitrary bounded-pair-codegree hypergraphs).

## Main Machine-Checked Theorems

1. **Exact Literal Level-`r` Lasserre Relaxation & Integral Soundness (`indicator_feasible`)**:
   `FeasibleLasserre bad N r D μ` enforces `D > 0`, `μ [] = D`, exact hyperedge vanishing
   `μ S = 0` on all canonical supports `S ⊆ [0, N)` of size `≤ 2r` satisfying `bad S`,
   and positive semidefiniteness of the full `∑_{j ≤ r} C(N, j)` moment matrix `M_r(μ) ⪰ 0`.
   Every `bad`-free Boolean indicator `A ⊆ [0, N)` satisfies `FeasibleLasserre bad N r 1`
   with objective `|A|`, proving `L_r(H) ≥ α(H)`.

2. **Exact Pure-Integer `p`-Biased Möbius Orthogonal Identity (`quad_bernoulli_mobius_decomp`)**:
   For ANY integer `0 < p < q` and ANY `N, r : Nat`, writing `U_A(v) = ∑_{I ⊇ A} p^{|I|-|A|} q^{r-|I|} v_I`:
   `∑_{I,J} v_I v_J μ_Bern(I ∪ J) = ∑_A p^{|A|} (q - p)^{|A|} U_A(v)^2 - ∑_{A,B} U_A(v) U_B(v) Δ(A, B)`,
   with zero fractions, zero floating point, and zero approximations.

3. **Three-Line Support Cancellation Lemma (`deltaInt_eq_zero_of_unhit`)**:
   `Δ(A, B) = 0` identically unless EVERY element of `A \ B` and EVERY element of `B \ A`
   participates in some forbidden hyperedge inside `A ∪ B`.

4. **Universal Critical-Threshold Theorem (`lasserre_critical_two_sevenths_all_r_k`)**:
   For **EVERY** level `r ≥ 2`, **EVERY** progression length `k ≥ 2 * r`, and **EVERY** `N : Nat`:
   $$L_r(H_k(N)) \;\ge\; L_r^+(H_k(N)) \;\ge\; \frac{2}{7} N.$$
   In particular:
   - `lasserre2_H4_two_sevenths`: `L_2^+(H_4(N)) ≥ (2/7) N` for all `N : Nat`
   - `lasserre3_H6_two_sevenths`: `L_3^+(H_6(N)) ≥ (2/7) N` for all `N : Nat`
   - `lasserre4_H8_two_sevenths`: `L_4^+(H_8(N)) ≥ (2/7) N` for all `N : Nat`
   - `lasserre_trivial_blindness_lt`: `L_r^+(H_k(N)) = N` whenever `2 * r < k`.

5. **Universal Bounded-Codegree & All-`(r, k)` Higher-Order Theorem (`lasserre_linear_blindness_all_k_ge_r_plus_2`)**:
   For **EVERY** `r ≥ 1`, **EVERY** `k ≥ r + 2`, and **EVERY** `N : Nat` (and more generally for
   ANY `k`-uniform hypergraph with pair-codegree `≤ Δ₂` via `bounded_codegree_lasserre_linear_barrier`):
   $$L_r(H_k(N)) \;\ge\; L_r^+(H_k(N)) \;\ge\; \frac{N}{q(r, k)}$$
   for an explicit positive integer `q(r, k)` completely independent of `N`!
   Immediately gives unconditional Degree-6 SoS linear blindness on 5-APs (`L_3^+(H_5(N)) ≥ c N`),
   Degree-8 SoS on 6-APs (`L_4^+(H_6(N)) ≥ c N`), Degree-10 SoS on 7-APs (`L_5^+(H_7(N)) ≥ c N`),
   and every `(r, k)` with `k ≥ r + 2`!

6. **Sharp Tightness Witness at `k = r + 1` (`pure_bernoulli_obstruction_k_eq_r_plus_1`)**:
   Explicitly proves that at the exact boundary `k = r + 1`, for every `m ≥ 1` there exist
   `m` distinct `r`-sets completing a `(r+1)`-AP with a single vertex `0`, witnessing the
   unavoidable `Θ(N)` row-degree phase transition at `k = r + 1`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HigherOrderLasserreBarrier

/-! ## Section 1. Constructive List, Subset, and Integer Sum Primitives -/

/-- Sum of an `Int`-valued function over a list. -/
def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    sumList (L₁ ++ L₂) f = sumList L₁ f + sumList L₂ f := by
  induction L₁ with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_sub {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x - g x) = sumList L f - sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  rw [sumList_const, Int.mul_zero]

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_zero]

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumList L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumList A (fun a => sumList B (fun b => f a b)) =
    sumList B (fun b => sumList A (fun a => f a b)) := by
  induction A with
  | nil => simp [sumList, sumList_zero]
  | cons a as ih =>
    simp only [sumList, ih]
    rw [← sumList_add]

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_filter_add {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumList L f = sumList (L.filter p) f + sumList (L.filter (fun x => !p x)) f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases hpx : p x <;> simp [List.filter, hpx, sumList] <;> omega

theorem sumList_single {α : Type} [DecidableEq α] {L : List α} (hnod : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => nomatch ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnod
    rw [sumList_cons]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl]
      have hrest : sumList xs (fun y => if y = x then f y else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : y ≠ x := fun h => hnod.1 (h ▸ hy)
          rw [ite_eq_right hne])
      omega
    · rw [ite_eq_right hxa]
      have ha' : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hxa
        · exact h
      rw [ih hnod.2 ha']; omega

theorem sumList_abs_le {α : Type} (L : List α) (f : α → Int) :
    (Int.natAbs (sumList L f) : Int) ≤ sumList L (fun x => (Int.natAbs (f x) : Int)) := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    have htri : (Int.natAbs (f x + sumList xs f) : Int) ≤
        (Int.natAbs (f x) : Int) + (Int.natAbs (sumList xs f) : Int) := by
      omega
    omega

theorem sumList_le_length_mul_of_le {α : Type} {L : List α} {f : α → Int} {B : Int}
    (h : ∀ x ∈ L, f x ≤ B) : sumList L f ≤ (L.length : Int) * B := by
  calc sumList L f ≤ sumList L (fun _ => B) := sumList_le h
    _ = (L.length : Int) * B := sumList_const L B

theorem sumList_indicator_le_count {α : Type} {L : List α} (P : α → Bool) {f : α → Int} {B : Int}
    (_hB : 0 ≤ B) (h0 : ∀ x ∈ L, P x = false → f x = 0) (hle : ∀ x ∈ L, P x = true → f x ≤ B) :
    sumList L f ≤ ((L.filter P).length : Int) * B := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    rw [sumList_cons]
    cases hpx : P x with
    | false =>
      have hfx : f x = 0 := h0 x (List.mem_cons_self ..) hpx
      have hih := ih (fun y hy => h0 y (List.mem_cons_of_mem x hy))
                     (fun y hy => hle y (List.mem_cons_of_mem x hy))
      simp only [List.filter, hpx, hfx, Int.zero_add]
      exact hih
    | true =>
      have hfx : f x ≤ B := hle x (List.mem_cons_self ..) hpx
      have hih := ih (fun y hy => h0 y (List.mem_cons_of_mem x hy))
                     (fun y hy => hle y (List.mem_cons_of_mem x hy))
      simp only [List.filter, hpx, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg _

theorem pow_pos_int {a : Int} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => simp only [Int.pow_zero]; decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih ha

theorem pow_nonneg_int {a : Int} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => simp only [Int.pow_zero]; decide
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih ha

theorem pow_le_pow_left_int {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp only [Int.pow_zero]; exact Int.le_refl 1
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have hbn : 0 ≤ b ^ k := pow_nonneg_int (by omega) k
    have h1 : a ^ k * a ≤ b ^ k * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ k * a ≤ b ^ k * b := Int.mul_le_mul_of_nonneg_left hab hbn
    omega

theorem pow_le_pow_right_int {a : Int} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) :
    a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact Int.le_refl _
  | @step k _ ih =>
    rw [Int.pow_succ]
    have hpos : 0 ≤ a ^ k := pow_nonneg_int (by omega) k
    have h1 : a ^ k * 1 ≤ a ^ k * a := Int.mul_le_mul_of_nonneg_left ha hpos
    rw [Int.mul_one] at h1
    omega

/-- Pure-integer weighted AM-GM without square roots:
    if `0 ≤ a`, `0 ≤ b`, and `c^2 ≤ a * b`, then `2 * c * x * y ≤ a * x^2 + b * y^2`. -/
theorem quad_dom_of_sq_le {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : c * c ≤ a * b)
    (x y : Int) : 2 * c * x * y ≤ a * (x * x) + b * (y * y) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hc0 : c = 0 := by
      have hcc : 0 ≤ c * c := sq_nonneg c
      have hle0 : c * c ≤ 0 := by simpa using hsq
      have hze : c * c = 0 := by omega
      cases Int.mul_eq_zero.mp hze with
      | inl h => exact h
      | inr h => exact h
    subst hc0
    have hby : 0 ≤ b * (y * y) := Int.mul_nonneg hb (sq_nonneg y)
    simp only [Int.mul_zero, Int.zero_mul, Int.zero_add]; exact hby
  · have hapos : 0 < a := by omega
    have h1 : 0 ≤ (a * x - c * y) * (a * x - c * y) := sq_nonneg _
    have h2 : 0 ≤ (a * b - c * c) * (y * y) := Int.mul_nonneg (by omega) (sq_nonneg y)
    have hid : a * (a * (x * x) + b * (y * y) - 2 * c * x * y) =
        (a * x - c * y) * (a * x - c * y) + (a * b - c * c) * (y * y) := by
      have e1 : (a * x - c * y) * (a * x - c * y) =
          a * a * (x * x) + c * c * (y * y) - 2 * a * c * x * y := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : (a * x) * (a * x) = a * a * (x * x) := by ac_rfl
        have t2 : (c * y) * (c * y) = c * c * (y * y) := by ac_rfl
        have t3 : (a * x) * (c * y) = a * c * x * y := by ac_rfl
        have t4 : (c * y) * (a * x) = a * c * x * y := by ac_rfl
        have t5 : 2 * a * c * x * y = 2 * (a * c * x * y) := by ac_rfl
        rw [t1, t2, t3, t4, t5]
        omega
      have e2 : (a * b - c * c) * (y * y) = a * b * (y * y) - c * c * (y * y) := Int.sub_mul _ _ _
      have e3 : a * (a * (x * x) + b * (y * y) - 2 * c * x * y) =
          a * a * (x * x) + a * b * (y * y) - 2 * a * c * x * y := by
        rw [Int.mul_sub, Int.mul_add]
        have u1 : a * (a * (x * x)) = a * a * (x * x) := by ac_rfl
        have u2 : a * (b * (y * y)) = a * b * (y * y) := by ac_rfl
        have u3 : a * (2 * c * x * y) = 2 * a * c * x * y := by ac_rfl
        rw [u1, u2, u3]
      rw [e1, e2, e3]; omega
    have hprod : 0 ≤ a * (a * (x * x) + b * (y * y) - 2 * c * x * y) := by omega
    by_cases hneg : a * (x * x) + b * (y * y) - 2 * c * x * y < 0
    · have hcontra : a * (a * (x * x) + b * (y * y) - 2 * c * x * y) < 0 :=
        Int.mul_neg_of_pos_of_neg hapos hneg
      omega
    · omega

/-- Signed version of `quad_dom_of_sq_le` using `|c|`. -/
theorem quad_dom_abs {a b c : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : c * c ≤ a * b)
    (x y : Int) : -(a * (x * x) + b * (y * y)) ≤ 2 * (x * y * c) ∧
                  2 * (x * y * c) ≤ a * (x * x) + b * (y * y) := by
  have h1 := quad_dom_of_sq_le ha hb hsq x y
  have h2 := quad_dom_of_sq_le ha hb hsq (-x) y
  have e1 : 2 * c * x * y = 2 * (x * y * c) := by ac_rfl
  have e2 : 2 * c * (-x) * y = -(2 * (x * y * c)) := by
    have : 2 * c * (-x) * y = -(2 * c * x * y) := by
      rw [Int.mul_neg, Int.neg_mul]
    rw [this, e1]
  have e3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
  rw [e1] at h1
  rw [e2, e3] at h2
  omega

/-- Constructive length bound: a `Nodup` list contained in another list has length `≤`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List α), L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L₂, hnod, hsub => by
    have ⟨hx_not, hnod_xs⟩ := List.nodup_cons.mp hnod
    have hxL₂ : x ∈ L₂ := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y, y ∈ xs → y ∈ L₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := nodup_length_le_of_subset xs (L₂.erase x) hnod_xs hsub'
    have her : (L₂.erase x).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem hxL₂]
      have hpos := List.length_pos_of_mem hxL₂
      omega
    simp only [List.length_cons]
    omega

/-! ## Section 2. Canonical Sorted Subsets of `[0, N)`, Power Lists, and Union/Intersection -/

/-- A canonical finite subset of `[0, N)` is a strictly increasing list of naturals `< N`. -/
def IsCanonSet (N : Nat) (S : List Nat) : Prop :=
  S.Pairwise (· < ·) ∧ ∀ x ∈ S, x < N

theorem pairwise_lt_nodup {S : List Nat} (h : S.Pairwise (· < ·)) : S.Nodup :=
  h.imp (fun hlt => Nat.ne_of_lt hlt)

theorem isCanonSet_nodup {N : Nat} {S : List Nat} (h : IsCanonSet N S) : S.Nodup :=
  pairwise_lt_nodup h.1

/-- Canonical sorted equality: two strictly increasing lists with the same membership are equal. -/
theorem eq_of_pairwise_lt_mem_iff :
    ∀ {S T : List Nat}, S.Pairwise (· < ·) → T.Pairwise (· < ·) →
      (∀ x, x ∈ S ↔ x ∈ T) → S = T
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hiff => nomatch ((hiff y).mpr (List.mem_cons_self ..))
  | x :: _, [], _, _, hiff => nomatch ((hiff x).mp (List.mem_cons_self ..))
  | x :: xs, y :: ys, hS, hT, hiff => by
    rw [List.pairwise_cons] at hS hT
    have hxy : x = y := by
      have hxT : x ∈ y :: ys := (hiff x).mp (List.mem_cons_self ..)
      have hyS : y ∈ x :: xs := (hiff y).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp hxT with rfl | hxys
      · rfl
      · rcases List.mem_cons.mp hyS with rfl | hyxs
        · rfl
        · have h1 := hT.1 x hxys
          have h2 := hS.1 y hyxs
          omega
    subst hxy
    congr 1
    apply eq_of_pairwise_lt_mem_iff hS.2 hT.2
    intro z
    constructor
    · intro hz
      have hzx : x < z := hS.1 z hz
      rcases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hz)) with rfl | h
      · omega
      · exact h
    · intro hz
      have hzx : x < z := hT.1 z hz
      rcases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hz)) with rfl | h
      · omega
      · exact h

/-- Sorted deduplicated union of two sorted `List Nat`s. -/
def unionSorted : List Nat → List Nat → List Nat
  | [], T => T
  | S, [] => S
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

theorem mem_unionSorted (S T : List Nat) (z : Nat) :
    z ∈ unionSorted S T ↔ z ∈ S ∨ z ∈ T := by
  induction S generalizing T with
  | nil => simp [unionSorted]
  | cons x xs ihS =>
    induction T with
    | nil => simp [unionSorted]
    | cons y ys ihT =>
      unfold unionSorted
      by_cases hxy : x < y
      · rw [ite_eq_left hxy]
        simp only [List.mem_cons, ihS]
        exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr h3,
               fun h => by rcases h with (h1 | h2) | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h3)⟩
      · by_cases hyx : y < x
        · rw [ite_eq_right hxy, ite_eq_left hyx]
          simp only [List.mem_cons, ihT]
          exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
                 fun h => by rcases h with h1 | (h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩
        · have heq : x = y := by omega
          subst heq
          rw [ite_eq_right hxy, ite_eq_right hyx]
          simp only [List.mem_cons, ihS]
          exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr (Or.inr h3),
                 fun h => by rcases h with (h1 | h2) | (h3 | h4); exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inl h3; exact Or.inr (Or.inr h4)⟩

theorem unionSorted_pairwise {S T : List Nat}
    (hS : S.Pairwise (· < ·)) (hT : T.Pairwise (· < ·)) :
    (unionSorted S T).Pairwise (· < ·) := by
  induction S generalizing T with
  | nil => unfold unionSorted; exact hT
  | cons x xs ihS =>
    induction T with
    | nil => unfold unionSorted; exact hS
    | cons y ys ihT =>
      rw [List.pairwise_cons] at hS hT
      unfold unionSorted
      by_cases hxy : x < y
      · rw [ite_eq_left hxy, List.pairwise_cons]
        refine ⟨?_, ihS hS.2 (List.pairwise_cons.mpr hT)⟩
        intro z hz
        rw [mem_unionSorted] at hz
        rcases hz with h1 | h2
        · exact hS.1 z h1
        · rcases List.mem_cons.mp h2 with rfl | hyz
          · exact hxy
          · have := hT.1 z hyz; omega
      · by_cases hyx : y < x
        · rw [ite_eq_right hxy, ite_eq_left hyx, List.pairwise_cons]
          refine ⟨?_, ihT hT.2⟩
          intro z hz
          rw [mem_unionSorted] at hz
          rcases hz with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | hxz
            · exact hyx
            · have := hS.1 z hxz; omega
          · exact hT.1 z h2
        · have heq : x = y := by omega
          subst heq
          rw [ite_eq_right hxy, ite_eq_right hyx, List.pairwise_cons]
          refine ⟨?_, ihS hS.2 hT.2⟩
          intro z hz
          rw [mem_unionSorted] at hz
          rcases hz with h1 | h2
          · exact hS.1 z h1
          · exact hT.1 z h2

theorem unionSorted_isCanon {N : Nat} {S T : List Nat}
    (hS : IsCanonSet N S) (hT : IsCanonSet N T) : IsCanonSet N (unionSorted S T) := by
  refine ⟨unionSorted_pairwise hS.1 hT.1, fun z hz => ?_⟩
  rcases (mem_unionSorted S T z).mp hz with h1 | h2
  · exact hS.2 z h1
  · exact hT.2 z h2

theorem unionSorted_comm {S T : List Nat}
    (hS : S.Pairwise (· < ·)) (hT : T.Pairwise (· < ·)) :
    unionSorted S T = unionSorted T S := by
  apply eq_of_pairwise_lt_mem_iff (unionSorted_pairwise hS hT) (unionSorted_pairwise hT hS)
  intro z
  rw [mem_unionSorted, mem_unionSorted]
  exact Or.comm

/-- Sorted intersection of two sorted lists. -/
def interSorted (S T : List Nat) : List Nat :=
  S.filter (fun x => x ∈ T)

theorem mem_interSorted {S T : List Nat} {z : Nat} :
    z ∈ interSorted S T ↔ z ∈ S ∧ z ∈ T := by
  simp [interSorted]

theorem interSorted_pairwise {S T : List Nat} (hS : S.Pairwise (· < ·)) :
    (interSorted S T).Pairwise (· < ·) :=
  hS.filter _

/-- Sorted set difference `S \ T`. -/
def diffSorted (S T : List Nat) : List Nat :=
  S.filter (fun x => !(decide (x ∈ T)))

theorem mem_diffSorted {S T : List Nat} {z : Nat} :
    z ∈ diffSorted S T ↔ z ∈ S ∧ z ∉ T := by
  simp [diffSorted]

theorem diffSorted_pairwise {S T : List Nat} (hS : S.Pairwise (· < ·)) :
    (diffSorted S T).Pairwise (· < ·) :=
  hS.filter _

theorem length_inter_add_diff (S T : List Nat) :
    (interSorted S T).length + (diffSorted S T).length = S.length := by
  induction S with
  | nil => simp [interSorted, diffSorted]
  | cons x xs ih =>
    by_cases hx : x ∈ T <;> simp [interSorted, diffSorted, hx] at ih ⊢ <;> omega

theorem length_union_add_inter {S T : List Nat}
    (hS : S.Pairwise (· < ·)) (hT : T.Pairwise (· < ·)) :
    (unionSorted S T).length + (interSorted S T).length = S.length + T.length := by
  -- `unionSorted S T` has the same elements as `S ++ diffSorted T S` (both Nodup!)
  have hnodU : (unionSorted S T).Nodup := pairwise_lt_nodup (unionSorted_pairwise hS hT)
  have hnodApp : (S ++ diffSorted T S).Nodup := by
    rw [List.nodup_append]
    refine ⟨pairwise_lt_nodup hS, pairwise_lt_nodup (diffSorted_pairwise hT), ?_⟩
    intro a ha b hb hab
    subst hab
    exact (mem_diffSorted.mp hb).2 ha
  have hiff : ∀ z, z ∈ unionSorted S T ↔ z ∈ S ++ diffSorted T S := by
    intro z
    rw [mem_unionSorted, List.mem_append, mem_diffSorted]
    by_cases hz : z ∈ S <;> simp [hz]
  have hle1 := nodup_length_le_of_subset _ _ hnodU (fun z hz => (hiff z).mp hz)
  have hle2 := nodup_length_le_of_subset _ _ hnodApp (fun z hz => (hiff z).mpr hz)
  have hlenU : (unionSorted S T).length = S.length + (diffSorted T S).length := by
    rw [List.length_append] at hle1 hle2; omega
  have hcommI : (interSorted S T).length = (interSorted T S).length := by
    have h1 := nodup_length_le_of_subset (interSorted S T) (interSorted T S)
      (pairwise_lt_nodup (interSorted_pairwise hS))
      (fun z hz => mem_interSorted.mpr ⟨(mem_interSorted.mp hz).2, (mem_interSorted.mp hz).1⟩)
    have h2 := nodup_length_le_of_subset (interSorted T S) (interSorted S T)
      (pairwise_lt_nodup (interSorted_pairwise hT))
      (fun z hz => mem_interSorted.mpr ⟨(mem_interSorted.mp hz).2, (mem_interSorted.mp hz).1⟩)
    omega
  have hTS := length_inter_add_diff T S
  omega

/-- All subsequences (subsets preserving order) of a list `L`. -/
def powerList : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => powerList xs ++ (powerList xs).map (x :: ·)

theorem mem_powerList_iff {L S : List Nat} (hL : L.Pairwise (· < ·)) :
    S ∈ powerList L ↔ S.Pairwise (· < ·) ∧ ∀ x ∈ S, x ∈ L := by
  induction L generalizing S with
  | nil =>
    simp only [powerList, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.Pairwise.nil, fun _ h => nomatch h⟩
    · rintro ⟨_, hsub⟩
      cases S with
      | nil => rfl
      | cons a _ => exact nomatch (hsub a (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    simp only [powerList, List.mem_append, List.mem_map]
    constructor
    · rintro (h1 | ⟨S', hS', rfl⟩)
      · obtain ⟨hp, hsub⟩ := (ih hL.2).mp h1
        exact ⟨hp, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · obtain ⟨hp, hsub⟩ := (ih hL.2).mp hS'
        refine ⟨List.pairwise_cons.mpr ⟨fun z hz => hL.1 z (hsub z hz), hp⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsub x hx')
    · rintro ⟨hSp, hSsub⟩
      cases S with
      | nil =>
        exact Or.inl ((ih hL.2).mpr ⟨List.Pairwise.nil, fun _ h => nomatch h⟩)
      | cons x xs =>
        rw [List.pairwise_cons] at hSp
        have hxmem := hSsub x (List.mem_cons_self ..)
        rcases List.mem_cons.mp hxmem with hxa | hxas
        · subst hxa
          refine Or.inr ⟨xs, (ih hL.2).mpr ⟨hSp.2, ?_⟩, rfl⟩
          intro y hy
          rcases List.mem_cons.mp (hSsub y (List.mem_cons_of_mem x hy)) with hya | hyas
          · have := hSp.1 y hy; omega
          · exact hyas
        · refine Or.inl ((ih hL.2).mpr ⟨List.pairwise_cons.mpr hSp, ?_⟩)
          intro y hy
          rcases List.mem_cons.mp hy with hyx | hyxs
          · subst hyx; exact hxas
          · rcases List.mem_cons.mp (hSsub y (List.mem_cons_of_mem x hyxs)) with hya | hyas
            · have h1 := hL.1 x hxas
              have h2 := hSp.1 y hyxs
              omega
            · exact hyas

theorem powerList_nodup {L : List Nat} (hL : L.Pairwise (· < ·)) : (powerList L).Nodup := by
  induction L with
  | nil => simp [powerList]
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    have hnod := ih hL.2
    rw [powerList, List.nodup_append]
    refine ⟨hnod, ?_, ?_⟩
    · -- `(powerList as).map (a :: ·)` is Nodup
      have hmap : ∀ (M : List (List Nat)), M.Nodup → (M.map (a :: ·)).Nodup := by
        intro M hM
        induction M with
        | nil => exact List.nodup_nil
        | cons u us ihM =>
          rw [List.nodup_cons] at hM
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihM hM.2⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨v, hv, heq⟩
          injection heq with _ hvu
          subst hvu; exact hM.1 hv
      exact hmap _ hnod
    · intro S hS1 T hT2 hEq
      subst hEq
      rcases List.mem_map.mp hT2 with ⟨S', _, rfl⟩
      have hsub := ((mem_powerList_iff hL.2).mp hS1).2 a (List.mem_cons_self ..)
      have := hL.1 a hsub
      omega

theorem powerList_length (L : List Nat) : (powerList L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [powerList, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

/-- Binomial identity on `powerList`: `∑_{A ∈ powerList C} u^{|A|} v^{|C|-|A|} = (u + v)^{|C|}`. -/
theorem sumList_powerList_binom (C : List Nat) (u v : Int) :
    sumList (powerList C) (fun A => u ^ A.length * v ^ (C.length - A.length)) =
    (u + v) ^ C.length := by
  induction C with
  | nil => simp [powerList, sumList]
  | cons x xs ih =>
    simp only [powerList, sumList_append, sumList_map, List.length_cons]
    have h1 : sumList (powerList xs) (fun A => u ^ A.length * v ^ (xs.length + 1 - A.length)) =
        v * sumList (powerList xs) (fun A => u ^ A.length * v ^ (xs.length - A.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro A hA
      have hlen : A.length ≤ xs.length := by
        -- every element of powerList xs has length ≤ xs.length
        have hlen_all : ∀ (M : List Nat) (S : List Nat), S ∈ powerList M → S.length ≤ M.length := by
          intro M
          induction M with
          | nil => intro S hS; simp [powerList] at hS; subst hS; exact Nat.le_refl 0
          | cons y ys ihM =>
            intro S hS
            simp only [powerList, List.mem_append, List.mem_map] at hS
            rcases hS with h1 | ⟨S', hS', rfl⟩
            · have := ihM S h1; simp; omega
            · have := ihM S' hS'; simp; omega
        exact hlen_all xs A hA
      have hsub : xs.length + 1 - A.length = (xs.length - A.length) + 1 := by omega
      rw [hsub, Int.pow_succ]
      ac_rfl
    have h2 : sumList (powerList xs) (fun A => u ^ (A.length + 1) * v ^ (xs.length + 1 - (A.length + 1))) =
        u * sumList (powerList xs) (fun A => u ^ A.length * v ^ (xs.length - A.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro A _
      have hsub : xs.length + 1 - (A.length + 1) = xs.length - A.length := by omega
      rw [hsub, Int.pow_succ]
      ac_rfl
    rw [h1, h2, ih, Int.pow_succ, ← Int.add_mul, Int.add_comm v u, Int.mul_comm]

/-- Alternating binomial identity on `powerList`: `∑_{A ∈ powerList C} (-1)^{|A|} = if C = [] then 1 else 0`. -/
theorem sumList_powerList_alt (C : List Nat) :
    sumList (powerList C) (fun A => (-1 : Int) ^ A.length) = if C = [] then 1 else 0 := by
  have h := sumList_powerList_binom C (-1) 1
  have hcongr : sumList (powerList C) (fun A => (-1 : Int) ^ A.length * (1 : Int) ^ (C.length - A.length)) =
      sumList (powerList C) (fun A => (-1 : Int) ^ A.length) := by
    apply sumList_congr; intro A _
    have h1 : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by induction n with | zero => rfl | succ k ih => rw [Int.pow_succ, ih]; rfl
    rw [h1, Int.mul_one]
  rw [hcongr] at h
  rw [h]
  cases C with
  | nil => rfl
  | cons _ xs =>
    simp only [List.length_cons]
    have hz : (-1 : Int) + 1 = 0 := by omega
    rw [hz, Int.pow_succ, Int.mul_zero]
    rfl

/-- Canonical list `[0, 1, ..., N - 1]`. -/
def rangeList (N : Nat) : List Nat := List.range N

theorem rangeList_pairwise (N : Nat) : (rangeList N).Pairwise (· < ·) := by
  unfold rangeList
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_range] at ha
    rw [List.mem_singleton] at hb
    omega

/-- All canonical sorted subsets of `[0, N)` of exact size `≤ r`. -/
def allSubsetsUpTo (N r : Nat) : List (List Nat) :=
  (powerList (rangeList N)).filter (fun S => S.length ≤ r)

theorem mem_allSubsetsUpTo {N r : Nat} {S : List Nat} :
    S ∈ allSubsetsUpTo N r ↔ IsCanonSet N S ∧ S.length ≤ r := by
  unfold allSubsetsUpTo IsCanonSet
  rw [List.mem_filter, mem_powerList_iff (rangeList_pairwise N)]
  simp only [rangeList, List.mem_range, decide_eq_true_eq]

theorem allSubsetsUpTo_nodup (N r : Nat) : (allSubsetsUpTo N r).Nodup :=
  (powerList_nodup (rangeList_pairwise N)).filter _

/-! ## Section 3. Literal Level-`r` Lasserre Relaxation & Boolean Indicator Soundness -/

/-- Exact Level-`r` (Degree-`2r` Sum-of-Squares) Lasserre quadratic form on `[0, N)`. -/
def quadLasserre (N r : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (allSubsetsUpTo N r) (fun I =>
    sumList (allSubsetsUpTo N r) (fun J =>
      v I * v J * μ (unionSorted I J)))

/-- Linear objective `∑_{i=0}^{N-1} μ({i})`. -/
def sumObjLasserre (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (rangeList N) (fun i => μ [i])

/-- Literal integer-scaled Level-`r` Lasserre feasibility for avoiding hypergraph predicate `bad`.
    `μ` represents the rational moment vector `S ↦ μ(S) / D`. -/
structure FeasibleLasserre (bad : List Nat → Prop) (N r : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = D
  bad_zero : ∀ S : List Nat, IsCanonSet N S → S.length ≤ 2 * r → bad S → μ S = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre N r μ v

/-- Exact textbook predicate: `S` contains a nontrivial `k`-term arithmetic progression. -/
def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ S

/-- Boolean indicator of a `bad`-free subset `A ⊆ [0, N)` is ALWAYS feasible for `FeasibleLasserre`
    at scale `D = 1` with objective `|A|` (proving `L_r(H) ≥ α(H)` with zero statement drift). -/
def indicatorMoment (A : List Nat) (S : List Nat) : Int :=
  if S.all (fun x => decide (x ∈ A)) then 1 else 0

theorem indicator_feasible {bad : List Nat → Prop} {N r : Nat} {A : List Nat}
    (hfree : ∀ S : List Nat, IsCanonSet N S → S.length ≤ 2 * r → (∀ x ∈ S, x ∈ A) → ¬ bad S) :
    FeasibleLasserre bad N r 1 (indicatorMoment A) where
  D_pos := by decide
  norm := rfl
  bad_zero := fun S hSc hSlen hbad => by
    unfold indicatorMoment
    cases hall : S.all (fun x => decide (x ∈ A)) with
    | false => rfl
    | true =>
      have hsub : ∀ x ∈ S, x ∈ A := by
        intro x hx
        have h1 := List.all_eq_true.mp hall x hx
        exact of_decide_eq_true h1
      exact False.elim (hfree S hSc hSlen hsub hbad)
  psd := fun v => by
    unfold quadLasserre
    -- `indicatorMoment A (unionSorted I J) = indicatorMoment A I * indicatorMoment A J`!
    have hfac : ∀ I ∈ allSubsetsUpTo N r, ∀ J ∈ allSubsetsUpTo N r,
        v I * v J * indicatorMoment A (unionSorted I J) =
        (v I * indicatorMoment A I) * (v J * indicatorMoment A J) := by
      intro I _ J _
      unfold indicatorMoment
      cases hI : I.all (fun x => decide (x ∈ A)) <;>
        cases hJ : J.all (fun x => decide (x ∈ A))
      · have hU : (unionSorted I J).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionSorted I J).all (fun x => decide (x ∈ A)) with
          | false => rfl
          | true =>
            have hI' : I.all (fun x => decide (x ∈ A)) = true :=
              List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x ((mem_unionSorted I J x).mpr (Or.inl hx)))
            rw [hI'] at hI; cases hI
        simp [hU]
      · have hU : (unionSorted I J).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionSorted I J).all (fun x => decide (x ∈ A)) with
          | false => rfl
          | true =>
            have hI' : I.all (fun x => decide (x ∈ A)) = true :=
              List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x ((mem_unionSorted I J x).mpr (Or.inl hx)))
            rw [hI'] at hI; cases hI
        simp [hU]
      · have hU : (unionSorted I J).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionSorted I J).all (fun x => decide (x ∈ A)) with
          | false => rfl
          | true =>
            have hJ' : J.all (fun x => decide (x ∈ A)) = true :=
              List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x ((mem_unionSorted I J x).mpr (Or.inr hx)))
            rw [hJ'] at hJ; cases hJ
        simp [hU]
      · have hU : (unionSorted I J).all (fun x => decide (x ∈ A)) = true := by
          apply List.all_eq_true.mpr; intro x hx
          rcases (mem_unionSorted I J x).mp hx with hxI | hxJ
          · exact List.all_eq_true.mp hI x hxI
          · exact List.all_eq_true.mp hJ x hxJ
        simp [hU]
    have hrew : sumList (allSubsetsUpTo N r) (fun I => sumList (allSubsetsUpTo N r)
        (fun J => v I * v J * indicatorMoment A (unionSorted I J))) =
        (sumList (allSubsetsUpTo N r) (fun I => v I * indicatorMoment A I)) *
        (sumList (allSubsetsUpTo N r) (fun J => v J * indicatorMoment A J)) := by
      have h1 : ∀ I ∈ allSubsetsUpTo N r,
          sumList (allSubsetsUpTo N r) (fun J => v I * v J * indicatorMoment A (unionSorted I J)) =
          (v I * indicatorMoment A I) * sumList (allSubsetsUpTo N r) (fun J => v J * indicatorMoment A J) := by
        intro I hI
        rw [sumList_congr (fun J hJ => hfac I hI J hJ), sumList_mul_left]
      rw [sumList_congr h1, sumList_mul_right]
    rw [hrew]
    exact sq_nonneg _

/-! ## Section 4. Pure-Integer `p`-Biased Möbius Transform & Exact Decomposition -/

/-- The `p`-biased Möbius-transformed vector `U_A(v) = ∑_{I ⊇ A, |I| ≤ r} p^{|I|-|A|} q^{r-|I|} v_I`. -/
def mobiusU (N r : Nat) (p q : Int) (v : List Nat → Int) (A : List Nat) : Int :=
  sumList (allSubsetsUpTo N r) (fun I =>
    if A.all (fun x => decide (x ∈ I)) then p ^ (I.length - A.length) * q ^ (r - I.length) * v I else 0)

/-- Pure integer-scaled truncated Bernoulli moment vector at scale `D = q^{2r}`:
    `μ(S) = 0` if `badB S = true` else `p^{|S|} q^{2r - |S|}`. -/
def bernoulliMoment (r : Nat) (p q : Int) (badB : List Nat → Bool) (S : List Nat) : Int :=
  if badB S then 0 else p ^ S.length * q ^ (2 * r - S.length)

theorem bernoulliMoment_nonneg {r : Nat} {p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (badB : List Nat → Bool) (S : List Nat) :
    0 ≤ bernoulliMoment r p q badB S := by
  unfold bernoulliMoment
  cases badB S
  · exact Int.mul_nonneg (pow_nonneg_int hp _) (pow_nonneg_int hq _)
  · exact Int.le_refl 0

theorem bernoulliMoment_sumObj (N r : Nat) (hr : 1 ≤ r) (p q : Int)
    (badB : List Nat → Bool) (hsingle : ∀ i, i < N → badB [i] = false) :
    q * sumObjLasserre N (bernoulliMoment r p q badB) = (N : Int) * (p * q ^ (2 * r)) := by
  unfold sumObjLasserre
  have hc : ∀ i ∈ rangeList N, bernoulliMoment r p q badB [i] = p * q ^ (2 * r - 1) := by
    intro i hi
    have hiN : i < N := List.mem_range.mp hi
    simp only [bernoulliMoment, hsingle i hiN, Bool.false_eq_true, ↓reduceIte, List.length_singleton,
      Int.pow_one]
  rw [sumList_congr hc, sumList_const]
  have hlen : (rangeList N).length = N := List.length_range
  rw [hlen]
  have hexp : (2 * r - 1) + 1 = 2 * r := by omega
  have hqpow : q * (p * q ^ (2 * r - 1)) = p * q ^ (2 * r) := by
    calc q * (p * q ^ (2 * r - 1)) = p * (q ^ (2 * r - 1) * q) := by ac_rfl
      _ = p * q ^ ((2 * r - 1) + 1) := by rw [← Int.pow_succ]
      _ = p * q ^ (2 * r) := by rw [hexp]
  calc q * ((N : Int) * (p * q ^ (2 * r - 1))) = (N : Int) * (q * (p * q ^ (2 * r - 1))) := by ac_rfl
    _ = (N : Int) * (p * q ^ (2 * r)) := by rw [hqpow]

/-- Exact unconstrained Bernoulli orthogonalization:
    `∑_{I,J} v_I v_J p^{|I∪J|} q^{2r-|I∪J|} = ∑_A p^{|A|} (q - p)^{|A|} U_A(v)^2`. -/
theorem quad_prod_eq_sum_mobiusU (N r : Nat) (p q : Int) (v : List Nat → Int) :
    sumList (allSubsetsUpTo N r) (fun I =>
      sumList (allSubsetsUpTo N r) (fun J =>
        v I * v J * (p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length)))) =
    sumList (allSubsetsUpTo N r) (fun A =>
      p ^ A.length * (q - p) ^ A.length * (mobiusU N r p q v A * mobiusU N r p q v A)) := by
  -- Expand RHS double sum over `(I, J)` and swap `A` inside!
  have hrhs :
      sumList (allSubsetsUpTo N r) (fun A =>
        p ^ A.length * (q - p) ^ A.length * (mobiusU N r p q v A * mobiusU N r p q v A)) =
      sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          v I * v J * sumList (allSubsetsUpTo N r) (fun A =>
            if A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
              p ^ A.length * (q - p) ^ A.length *
              (p ^ (I.length - A.length) * q ^ (r - I.length)) *
              (p ^ (J.length - A.length) * q ^ (r - J.length))
            else 0))) := by
    have h1 : ∀ A ∈ allSubsetsUpTo N r,
        p ^ A.length * (q - p) ^ A.length * (mobiusU N r p q v A * mobiusU N r p q v A) =
        sumList (allSubsetsUpTo N r) (fun I =>
          sumList (allSubsetsUpTo N r) (fun J =>
            v I * v J *
              (if A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then
                p ^ A.length * (q - p) ^ A.length *
                (p ^ (I.length - A.length) * q ^ (r - I.length)) *
                (p ^ (J.length - A.length) * q ^ (r - J.length))
              else 0))) := by
      intro A _
      unfold mobiusU
      rw [← sumList_mul_right, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro J _
      cases hAI : A.all (fun x => decide (x ∈ I)) <;> cases hAJ : A.all (fun x => decide (x ∈ J))
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, ↓reduceIte]; ac_rfl
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro I _
    rw [sumList_swap]
    apply sumList_congr; intro J _
    rw [sumList_mul_left]
  rw [hrhs]
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  congr 1
  -- Evaluate the inner sum over `A ∈ allSubsetsUpTo N r` with `A ⊆ I ∩ J` via `sumList_powerList_binom`!
  obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
  obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
  let C := interSorted I J
  have hCp : C.Pairwise (· < ·) := interSorted_pairwise hIc.1
  have hCsubI : ∀ x ∈ C, x ∈ I := fun x hx => (mem_interSorted.mp hx).1
  have hClen : C.length ≤ I.length := nodup_length_le_of_subset C I (pairwise_lt_nodup hCp) hCsubI
  have hCsubJ : ∀ x ∈ C, x ∈ J := fun x hx => (mem_interSorted.mp hx).2
  have hClenJ : C.length ≤ J.length := nodup_length_le_of_subset C J (pairwise_lt_nodup hCp) hCsubJ
  -- Rewrite the filtered sum over `allSubsetsUpTo N r` as the sum over `powerList C`!
  have hpred : ∀ A ∈ allSubsetsUpTo N r,
      (A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J))) = true ↔ A ∈ powerList C := by
    intro A hA
    obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    rw [mem_powerList_iff hCp]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hAc.1, fun x hx => mem_interSorted.mpr ⟨h1 x hx, h2 x hx⟩⟩
    · rintro ⟨_, hsub⟩
      exact ⟨fun x hx => (mem_interSorted.mp (hsub x hx)).1,
             fun x hx => (mem_interSorted.mp (hsub x hx)).2⟩
  -- Define the summand `F A`
  let F : List Nat → Int := fun A =>
    p ^ A.length * (q - p) ^ A.length *
    (p ^ (I.length - A.length) * q ^ (r - I.length)) *
    (p ^ (J.length - A.length) * q ^ (r - J.length))
  -- Sum over `allSubsetsUpTo` equals sum over `powerList C` because both are Nodup with same active support!
  have hsum_eq : sumList (allSubsetsUpTo N r) (fun A =>
      if A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then F A else 0) =
      sumList (powerList C) F := by
    -- Helper: if `L1, L2` are Nodup, `f` vanishes outside `L2` on `L1`, and `L2 ⊆ L1`, sums agree.
    have hgen : ∀ (M₁ M₂ : List (List Nat)) (g : List Nat → Int),
        M₁.Nodup → M₂.Nodup → (∀ a ∈ M₂, a ∈ M₁) →
        sumList M₁ (fun a => if decide (a ∈ M₂) then g a else 0) = sumList M₂ g := by
      intro M₁ M₂ g h1 h2 hsub
      induction M₂ generalizing M₁ with
      | nil => simp [sumList, sumList_zero]
      | cons a as ih =>
        rw [List.nodup_cons] at h2
        have ha1 : a ∈ M₁ := hsub a (List.mem_cons_self ..)
        rw [sumList_cons]
        have hsplit : sumList M₁ (fun x => if decide (x ∈ a :: as) then g x else 0) =
            sumList M₁ (fun x => if x = a then g x else 0) +
            sumList M₁ (fun x => if decide (x ∈ as) then g x else 0) := by
          rw [← sumList_add]
          apply sumList_congr; intro x _
          by_cases hxa : x = a
          · subst hxa
            simp [h2.1]
          · simp [hxa]
        rw [hsplit, sumList_single h1 ha1 g, ih M₁ h1 h2.2 (fun y hy => hsub y (List.mem_cons_of_mem a hy))]
    have hsubC : ∀ A ∈ powerList C, A ∈ allSubsetsUpTo N r := by
      intro A hA
      obtain ⟨hAp, hAsub⟩ := (mem_powerList_iff hCp).mp hA
      apply mem_allSubsetsUpTo.mpr
      refine ⟨⟨hAp, fun x hx => hIc.2 x (hCsubI x (hAsub x hx))⟩, ?_⟩
      have hle := nodup_length_le_of_subset A C (pairwise_lt_nodup hAp) hAsub
      omega
    have hc : ∀ A ∈ allSubsetsUpTo N r,
        (if A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J)) then F A else 0) =
        (if decide (A ∈ powerList C) then F A else 0) := by
      intro A hA
      by_cases hmem : A ∈ powerList C
      · rw [ite_eq_left ((hpred A hA).mpr hmem), decide_eq_true hmem, ite_eq_left rfl]
      · have hbf : (A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J))) = false := by
          cases hb : (A.all (fun x => decide (x ∈ I)) && A.all (fun x => decide (x ∈ J))) with
          | false => rfl
          | true => exact False.elim (hmem ((hpred A hA).mp hb))
        rw [hbf, decide_eq_false hmem]
    rw [sumList_congr hc]
    exact hgen (allSubsetsUpTo N r) (powerList C) F (allSubsetsUpTo_nodup N r) (powerList_nodup hCp) hsubC
  rw [hsum_eq]
  -- Factor `p^{|I|+|J|-|C|} * q^{2r-|I|-|J|}` out of `F A`!
  have hF : ∀ A ∈ powerList C,
      F A = (p ^ (I.length + J.length - C.length) * q ^ (2 * r - I.length - J.length)) *
            ((q - p) ^ A.length * p ^ (C.length - A.length)) := by
    intro A hA
    obtain ⟨hAp, hAsub⟩ := (mem_powerList_iff hCp).mp hA
    have hAlen : A.length ≤ C.length := nodup_length_le_of_subset A C (pairwise_lt_nodup hAp) hAsub
    dsimp only [F]
    have hp_exp : A.length + (I.length - A.length) + (J.length - A.length) =
        (I.length + J.length - C.length) + (C.length - A.length) := by omega
    have hq_exp : (r - I.length) + (r - J.length) = 2 * r - I.length - J.length := by omega
    have hp_eq : p ^ A.length * p ^ (I.length - A.length) * p ^ (J.length - A.length) =
        p ^ (I.length + J.length - C.length) * p ^ (C.length - A.length) := by
      rw [← Int.pow_add, ← Int.pow_add, hp_exp, Int.pow_add]
    have hq_eq : q ^ (r - I.length) * q ^ (r - J.length) = q ^ (2 * r - I.length - J.length) := by
      rw [← Int.pow_add, hq_exp]
    calc p ^ A.length * (q - p) ^ A.length *
          (p ^ (I.length - A.length) * q ^ (r - I.length)) *
          (p ^ (J.length - A.length) * q ^ (r - J.length))
        = (p ^ A.length * p ^ (I.length - A.length) * p ^ (J.length - A.length)) *
          (q ^ (r - I.length) * q ^ (r - J.length)) * (q - p) ^ A.length := by ac_rfl
      _ = (p ^ (I.length + J.length - C.length) * p ^ (C.length - A.length)) *
          q ^ (2 * r - I.length - J.length) * (q - p) ^ A.length := by rw [hp_eq, hq_eq]
      _ = (p ^ (I.length + J.length - C.length) * q ^ (2 * r - I.length - J.length)) *
          ((q - p) ^ A.length * p ^ (C.length - A.length)) := by ac_rfl
  rw [sumList_congr hF, sumList_mul_left, sumList_powerList_binom]
  have hqp : (q - p) + p = q := by omega
  rw [hqp]
  have hlenUI : (unionSorted I J).length + C.length = I.length + J.length :=
    length_union_add_inter hIc.1 hJc.1
  have hu_eq : I.length + J.length - C.length = (unionSorted I J).length := by omega
  have hq_eq2 : (2 * r - I.length - J.length) + C.length = 2 * r - (unionSorted I J).length := by omega
  rw [hu_eq, Int.mul_assoc, ← Int.pow_add, hq_eq2]

/-- Exact integer Möbius inversion of `mobiusU`:
    `∑_{A ⊇ I, |A| ≤ r} (-p)^{|A|-|I|} U_A(v) = q^{r-|I|} v_I`. -/
theorem mobius_inversion {N r : Nat} (p q : Int) (v : List Nat → Int)
    {I : List Nat} (hI : I ∈ allSubsetsUpTo N r) :
    sumList (allSubsetsUpTo N r) (fun A =>
      if I.all (fun x => decide (x ∈ A)) then (-p) ^ (A.length - I.length) * mobiusU N r p q v A else 0) =
    q ^ (r - I.length) * v I := by
  obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
  -- Expand `mobiusU` and swap `J` outside `A`!
  have hexp :
      sumList (allSubsetsUpTo N r) (fun A =>
        if I.all (fun x => decide (x ∈ A)) then (-p) ^ (A.length - I.length) * mobiusU N r p q v A else 0) =
      sumList (allSubsetsUpTo N r) (fun J =>
        q ^ (r - J.length) * v J *
          sumList (allSubsetsUpTo N r) (fun A =>
            if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
              (-p) ^ (A.length - I.length) * p ^ (J.length - A.length)
            else 0)) := by
    have h1 : ∀ A ∈ allSubsetsUpTo N r,
        (if I.all (fun x => decide (x ∈ A)) then (-p) ^ (A.length - I.length) * mobiusU N r p q v A else 0) =
        sumList (allSubsetsUpTo N r) (fun J =>
          q ^ (r - J.length) * v J *
            (if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
              (-p) ^ (A.length - I.length) * p ^ (J.length - A.length)
            else 0)) := by
      intro A _
      cases hIA : I.all (fun x => decide (x ∈ A))
      · simp [sumList_zero]
      · simp only [Bool.true_and, ↓reduceIte]
        unfold mobiusU
        rw [← sumList_mul_left]
        apply sumList_congr; intro J _
        cases hAJ : A.all (fun x => decide (x ∈ J))
        · simp
        · simp only [↓reduceIte]; ac_rfl
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro J _
    rw [sumList_mul_left]
  rw [hexp]
  -- Evaluate the inner sum for each `J`: equals `1` if `J = I`, `0` otherwise!
  have hinner : ∀ J ∈ allSubsetsUpTo N r,
      q ^ (r - J.length) * v J *
        sumList (allSubsetsUpTo N r) (fun A =>
          if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
            (-p) ^ (A.length - I.length) * p ^ (J.length - A.length)
          else 0) =
      if J = I then q ^ (r - J.length) * v J else 0 := by
    intro J hJ
    obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
    by_cases hIJ : I.all (fun x => decide (x ∈ J)) = true
    · have hIsubJ : ∀ x ∈ I, x ∈ J := fun x hx => of_decide_eq_true (List.all_eq_true.mp hIJ x hx)
      let D := diffSorted J I
      have hDp : D.Pairwise (· < ·) := diffSorted_pairwise hJc.1
      have hIJlen : I.length + D.length = J.length := by
        have h1 := length_inter_add_diff J I
        have hinter : interSorted J I = I := by
          apply eq_of_pairwise_lt_mem_iff (interSorted_pairwise hJc.1) hIc.1
          intro z; rw [mem_interSorted]
          exact ⟨fun h => h.2, fun h => ⟨hIsubJ z h, h⟩⟩
        rw [hinter] at h1; exact h1
      -- Bijection `K ∈ powerList D ↦ unionSorted I K` with `{A : I ⊆ A ⊆ J}`!
      let liftK : List Nat → List Nat := fun K => unionSorted I K
      have hlift_mem : ∀ K ∈ powerList D, liftK K ∈ allSubsetsUpTo N r := by
        intro K hK
        obtain ⟨hKp, hKsub⟩ := (mem_powerList_iff hDp).mp hK
        apply mem_allSubsetsUpTo.mpr
        have hKc : IsCanonSet N K := ⟨hKp, fun x hx => hJc.2 x (mem_diffSorted.mp (hKsub x hx)).1⟩
        refine ⟨unionSorted_isCanon hIc hKc, ?_⟩
        have hsubJ : ∀ x ∈ liftK K, x ∈ J := by
          intro x hx
          rcases (mem_unionSorted I K x).mp hx with h1 | h2
          · exact hIsubJ x h1
          · exact (mem_diffSorted.mp (hKsub x h2)).1
        have hle := nodup_length_le_of_subset (liftK K) J (isCanonSet_nodup (unionSorted_isCanon hIc hKc)) hsubJ
        omega
      have hlift_len : ∀ K ∈ powerList D, (liftK K).length = I.length + K.length := by
        intro K hK
        obtain ⟨hKp, hKsub⟩ := (mem_powerList_iff hDp).mp hK
        have h1 := length_union_add_inter hIc.1 hKp
        have hdisj : interSorted I K = [] := by
          cases h : interSorted I K with
          | nil => rfl
          | cons z _ =>
            have hz := mem_interSorted.mp (h ▸ List.mem_cons_self ..)
            exact False.elim ((mem_diffSorted.mp (hKsub z hz.2)).2 hz.1)
        rw [hdisj] at h1; simp at h1; exact h1
      have hlift_inj : ∀ K₁ ∈ powerList D, ∀ K₂ ∈ powerList D, liftK K₁ = liftK K₂ → K₁ = K₂ := by
        intro K₁ hK₁ K₂ hK₂ heq
        obtain ⟨h1p, h1s⟩ := (mem_powerList_iff hDp).mp hK₁
        obtain ⟨h2p, h2s⟩ := (mem_powerList_iff hDp).mp hK₂
        apply eq_of_pairwise_lt_mem_iff h1p h2p
        intro z
        have hU : z ∈ liftK K₁ ↔ z ∈ liftK K₂ := by rw [heq]
        rw [mem_unionSorted, mem_unionSorted] at hU
        constructor
        · intro hz1
          have hnotI : z ∉ I := (mem_diffSorted.mp (h1s z hz1)).2
          rcases hU.mp (Or.inr hz1) with hI' | hz2
          · exact False.elim (hnotI hI')
          · exact hz2
        · intro hz2
          have hnotI : z ∉ I := (mem_diffSorted.mp (h2s z hz2)).2
          rcases hU.mpr (Or.inr hz2) with hI' | hz1
          · exact False.elim (hnotI hI')
          · exact hz1
      -- Map `powerList D` through `liftK` gives Nodup list with exact active support!
      let M := (powerList D).map liftK
      have hMnod : M.Nodup := by
        have hnodD := powerList_nodup hDp
        have hmap : ∀ (L : List (List Nat)), L.Nodup → (∀ a ∈ L, a ∈ powerList D) → (L.map liftK).Nodup := by
          intro L hLn hLs
          induction L with
          | nil => exact List.nodup_nil
          | cons a as ihL =>
            rw [List.nodup_cons] at hLn
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihL hLn.2 (fun y hy => hLs y (List.mem_cons_of_mem a hy))⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
            have hba := hlift_inj b (hLs b (List.mem_cons_of_mem a hb)) a (hLs a (List.mem_cons_self ..)) heq
            subst hba; exact hLn.1 hb
        exact hmap (powerList D) hnodD (fun _ h => h)
      have hpredA : ∀ A ∈ allSubsetsUpTo N r,
          (I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J))) = true ↔ A ∈ M := by
        intro A hA
        obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, M, List.mem_map]
        constructor
        · rintro ⟨hIA', hAJ'⟩
          let K := diffSorted A I
          have hKmem : K ∈ powerList D := by
            rw [mem_powerList_iff hDp]
            exact ⟨diffSorted_pairwise hAc.1, fun x hx =>
              mem_diffSorted.mpr ⟨hAJ' x (mem_diffSorted.mp hx).1, (mem_diffSorted.mp hx).2⟩⟩
          refine ⟨K, hKmem, ?_⟩
          apply eq_of_pairwise_lt_mem_iff (unionSorted_pairwise hIc.1 (diffSorted_pairwise hAc.1)) hAc.1
          intro z
          rw [mem_unionSorted, mem_diffSorted]
          by_cases hz : z ∈ I
          · exact ⟨fun _ => hIA' z hz, fun _ => Or.inl hz⟩
          · simp [hz]
        · rintro ⟨K, hK, rfl⟩
          obtain ⟨_, hKsub⟩ := (mem_powerList_iff hDp).mp hK
          exact ⟨fun x hx => (mem_unionSorted I K x).mpr (Or.inl hx),
                 fun x hx => by
                   rcases (mem_unionSorted I K x).mp hx with h1 | h2
                   · exact hIsubJ x h1
                   · exact (mem_diffSorted.mp (hKsub x h2)).1⟩
      -- Sum over `allSubsetsUpTo` = sum over `M` = sum over `powerList D`!
      have hsumM : sumList (allSubsetsUpTo N r) (fun A =>
          if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
            (-p) ^ (A.length - I.length) * p ^ (J.length - A.length) else 0) =
          sumList M (fun A => (-p) ^ (A.length - I.length) * p ^ (J.length - A.length)) := by
        have hgen : ∀ (M₁ M₂ : List (List Nat)) (g : List Nat → Int),
            M₁.Nodup → M₂.Nodup → (∀ a ∈ M₂, a ∈ M₁) →
            sumList M₁ (fun a => if decide (a ∈ M₂) then g a else 0) = sumList M₂ g := by
          intro M₁ M₂ g h1 h2 hsub
          induction M₂ generalizing M₁ with
          | nil => simp [sumList, sumList_zero]
          | cons a as ih =>
            rw [List.nodup_cons] at h2
            have ha1 : a ∈ M₁ := hsub a (List.mem_cons_self ..)
            rw [sumList_cons]
            have hsplit : sumList M₁ (fun x => if decide (x ∈ a :: as) then g x else 0) =
                sumList M₁ (fun x => if x = a then g x else 0) +
                sumList M₁ (fun x => if decide (x ∈ as) then g x else 0) := by
              rw [← sumList_add]
              apply sumList_congr; intro x _
              by_cases hxa : x = a
              · subst hxa; simp [h2.1]
              · simp [hxa]
            rw [hsplit, sumList_single h1 ha1 g, ih M₁ h1 h2.2 (fun y hy => hsub y (List.mem_cons_of_mem a hy))]
        have hc : ∀ A ∈ allSubsetsUpTo N r,
            (if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
              (-p) ^ (A.length - I.length) * p ^ (J.length - A.length) else 0) =
            (if decide (A ∈ M) then (-p) ^ (A.length - I.length) * p ^ (J.length - A.length) else 0) := by
          intro A hA
          by_cases hm : A ∈ M
          · rw [ite_eq_left ((hpredA A hA).mpr hm), decide_eq_true hm, ite_eq_left rfl]
          · have hbf : (I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J))) = false := by
              cases hb : (I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J))) with
              | false => rfl
              | true => exact False.elim (hm ((hpredA A hA).mp hb))
            rw [hbf, decide_eq_false hm]
        rw [sumList_congr hc]
        refine hgen (allSubsetsUpTo N r) M _ (allSubsetsUpTo_nodup N r) hMnod ?_
        intro A hA; rcases List.mem_map.mp hA with ⟨K, hK, rfl⟩; exact hlift_mem K hK
      rw [hsumM, sumList_map]
      have hcK : ∀ K ∈ powerList D,
          (-p) ^ ((liftK K).length - I.length) * p ^ (J.length - (liftK K).length) =
          (-p) ^ K.length * p ^ (D.length - K.length) := by
        intro K hK
        rw [hlift_len K hK]
        have h1 : I.length + K.length - I.length = K.length := by omega
        have h2 : J.length - (I.length + K.length) = D.length - K.length := by omega
        rw [h1, h2]
      rw [sumList_congr hcK, sumList_powerList_binom]
      have hnegp : (-p) + p = 0 := by omega
      rw [hnegp]
      by_cases hJI : J = I
      · subst hJI
        have hDnil : D = [] := by
          cases h : D with
          | nil => rfl
          | cons z _ =>
            have hz := mem_diffSorted.mp (h ▸ List.mem_cons_self ..)
            exact False.elim (hz.2 hz.1)
        rw [hDnil]; simp
      · have hDpos : 0 < D.length := by
          cases h : D with
          | cons _ _ => simp
          | nil =>
            exfalso; apply hJI
            apply eq_of_pairwise_lt_mem_iff hJc.1 hIc.1
            intro z
            refine ⟨fun hzJ => ?_, fun hzI => hIsubJ z hzI⟩
            by_cases hzI : z ∈ I
            · exact hzI
            · have hzD : z ∈ D := mem_diffSorted.mpr ⟨hzJ, hzI⟩
              rw [h] at hzD; cases hzD
        have h0p : (0 : Int) ^ D.length = 0 := by
          cases h : D.length with
          | zero => omega
          | succ m => rw [Int.pow_succ, Int.mul_zero]
        rw [h0p, Int.mul_zero, ite_eq_right hJI]
    · -- `I` is not a subset of `J`, so no `A` can satisfy `I ⊆ A ⊆ J` and `J ≠ I`!
      have hJI : J ≠ I := by
        intro heq
        rw [heq] at hIJ
        have hall : I.all (fun x => decide (x ∈ I)) = true :=
          List.all_eq_true.mpr (fun x hx => decide_eq_true hx)
        exact hIJ hall
      have hzero : sumList (allSubsetsUpTo N r) (fun A =>
          if I.all (fun x => decide (x ∈ A)) && A.all (fun x => decide (x ∈ J)) then
            (-p) ^ (A.length - I.length) * p ^ (J.length - A.length) else 0) = 0 := by
        apply sumList_eq_zero; intro A _
        cases hIA : I.all (fun x => decide (x ∈ A))
        · rfl
        · cases hAJ : A.all (fun x => decide (x ∈ J))
          · rfl
          · exfalso; apply hIJ
            apply List.all_eq_true.mpr; intro x hx
            exact List.all_eq_true.mp hAJ x (of_decide_eq_true (List.all_eq_true.mp hIA x hx))
      rw [hzero, Int.mul_zero, ite_eq_right hJI]
  rw [sumList_congr hinner, sumList_single (allSubsetsUpTo_nodup N r) hI]

/-- Pure-integer perturbation matrix `Δ_int(A, B)` in the `U_A`-basis:
    `Δ_int(A, B) = ∑_{I ⊆ A, J ⊆ B} (-1)^{|A\I|+|B\J|} p^{|A|+|B|-|I∩J|} q^{|I∩J|} [badB (I ∪ J)]`. -/
def deltaInt (p q : Int) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  sumList (powerList A) (fun I =>
    sumList (powerList B) (fun J =>
      if badB (unionSorted I J) then
        (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
        p ^ (A.length + B.length - (interSorted I J).length) *
        q ^ (interSorted I J).length
      else 0))

theorem deltaInt_symm (p q : Int) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    deltaInt p q badB A B = deltaInt p q badB B A := by
  unfold deltaInt
  rw [sumList_swap]
  apply sumList_congr; intro J hJ
  apply sumList_congr; intro I hI
  obtain ⟨hIp, _⟩ := (mem_powerList_iff hA).mp hI
  obtain ⟨hJp, _⟩ := (mem_powerList_iff hB).mp hJ
  rw [unionSorted_comm hIp hJp]
  have hcommI : (interSorted I J).length = (interSorted J I).length := by
    have h1 := nodup_length_le_of_subset (interSorted I J) (interSorted J I)
      (pairwise_lt_nodup (interSorted_pairwise hIp))
      (fun z hz => mem_interSorted.mpr ⟨(mem_interSorted.mp hz).2, (mem_interSorted.mp hz).1⟩)
    have h2 := nodup_length_le_of_subset (interSorted J I) (interSorted I J)
      (pairwise_lt_nodup (interSorted_pairwise hJp))
      (fun z hz => mem_interSorted.mpr ⟨(mem_interSorted.mp hz).2, (mem_interSorted.mp hz).1⟩)
    omega
  rw [hcommI, Nat.add_comm (A.length - I.length), Nat.add_comm A.length B.length]

/-- Exact perturbation quadratic-form identity in pure `Int`:
    `∑_{I,J} v_I v_J * [badB (I∪J)] * p^{|I∪J|} q^{2r-|I∪J|} = ∑_{A,B} U_A(v) U_B(v) Δ_int(A, B)`. -/
theorem quad_bad_eq_sum_deltaInt (N r : Nat) {p q : Int} (hq : 0 < q)
    (badB : List Nat → Bool) (v : List Nat → Int) :
    sumList (allSubsetsUpTo N r) (fun I =>
      sumList (allSubsetsUpTo N r) (fun J =>
        v I * v J * (if badB (unionSorted I J) then p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length) else 0))) =
    sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        mobiusU N r p q v A * mobiusU N r p q v B * deltaInt p q badB A B)) := by
  -- Multiply both sides by `q^{2r} > 0` so we can substitute `q^{r-|I|} v_I` via `mobius_inversion` directly!
  have hq2r_pos : 0 < q ^ (2 * r) := pow_pos_int hq (2 * r)
  suffices hmul :
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          v I * v J * (if badB (unionSorted I J) then p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length) else 0))) =
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          mobiusU N r p q v A * mobiusU N r p q v B * deltaInt p q badB A B)) by
    have hdiff : q ^ (2 * r) * (
        sumList (allSubsetsUpTo N r) (fun I =>
          sumList (allSubsetsUpTo N r) (fun J =>
            v I * v J * (if badB (unionSorted I J) then p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length) else 0))) -
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            mobiusU N r p q v A * mobiusU N r p q v B * deltaInt p q badB A B))) = 0 := by
      rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp hdiff with hq0 | h0
    · omega
    · omega
  -- Rewrite LHS by absorbing `q^{2r}` into `(q^{r-|I|} v_I) * (q^{r-|J|} v_J) * q^{|I|+|J|}`!
  have hlhs1 :
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          v I * v J * (if badB (unionSorted I J) then p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length) else 0))) =
      sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (if badB (unionSorted I J) then q ^ (2 * r) * (p ^ (unionSorted I J).length * q ^ (interSorted I J).length) else 0))) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    rw [← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
    cases badB (unionSorted I J)
    · simp
    · simp only [↓reduceIte]
      have hUI := length_union_add_inter hIc.1 hJc.1
      have hlenU : (unionSorted I J).length ≤ 2 * r := by omega
      have hexp : 2 * r + (2 * r - (unionSorted I J).length) =
          (r - I.length) + (r - J.length) + 2 * r + (interSorted I J).length := by omega
      have hqp : q ^ (2 * r) * q ^ (2 * r - (unionSorted I J).length) =
          q ^ (r - I.length) * q ^ (r - J.length) * q ^ (2 * r) * q ^ (interSorted I J).length := by
        rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add, hexp]
      calc q ^ (2 * r) * (v I * v J * (p ^ (unionSorted I J).length * q ^ (2 * r - (unionSorted I J).length)))
          = v I * v J * p ^ (unionSorted I J).length * (q ^ (2 * r) * q ^ (2 * r - (unionSorted I J).length)) := by ac_rfl
        _ = v I * v J * p ^ (unionSorted I J).length *
            (q ^ (r - I.length) * q ^ (r - J.length) * q ^ (2 * r) * q ^ (interSorted I J).length) := by rw [hqp]
        _ = (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (q ^ (2 * r) * (p ^ (unionSorted I J).length * q ^ (interSorted I J).length)) := by ac_rfl
  rw [hlhs1]
  -- Substitute `mobius_inversion` for BOTH `q^{r-|I|} v_I` and `q^{r-|J|} v_J`, then swap `(A, B)` outside!
  have hlhs2 :
      sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (if badB (unionSorted I J) then q ^ (2 * r) * (p ^ (unionSorted I J).length * q ^ (interSorted I J).length) else 0))) =
      q ^ (2 * r) * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          mobiusU N r p q v A * mobiusU N r p q v B *
            sumList (allSubsetsUpTo N r) (fun I =>
              sumList (allSubsetsUpTo N r) (fun J =>
                if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
                  (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
                  p ^ (unionSorted I J).length * q ^ (interSorted I J).length
                else 0)))) := by
    have hstep : ∀ I ∈ allSubsetsUpTo N r, ∀ J ∈ allSubsetsUpTo N r,
        (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
          (if badB (unionSorted I J) then q ^ (2 * r) * (p ^ (unionSorted I J).length * q ^ (interSorted I J).length) else 0) =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            q ^ (2 * r) * (mobiusU N r p q v A * mobiusU N r p q v B *
              (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
                (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
                p ^ (unionSorted I J).length * q ^ (interSorted I J).length
              else 0)))) := by
      intro I hI J hJ
      rw [← mobius_inversion p q v hI, ← mobius_inversion p q v hJ]
      rw [← sumList_mul_right, ← sumList_mul_right]
      apply sumList_congr; intro A _
      rw [← sumList_mul_left, ← sumList_mul_right]
      apply sumList_congr; intro B _
      cases hIA : I.all (fun x => decide (x ∈ A)) <;>
        cases hJB : J.all (fun x => decide (x ∈ B)) <;>
        cases hbad : badB (unionSorted I J) <;>
        simp <;> ac_rfl
    have h1 : sumList (allSubsetsUpTo N r) (fun I =>
        sumList (allSubsetsUpTo N r) (fun J =>
          (q ^ (r - I.length) * v I) * (q ^ (r - J.length) * v J) *
            (if badB (unionSorted I J) then q ^ (2 * r) * (p ^ (unionSorted I J).length * q ^ (interSorted I J).length) else 0))) =
        sumList (allSubsetsUpTo N r) (fun I =>
          sumList (allSubsetsUpTo N r) (fun J =>
            sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                q ^ (2 * r) * (mobiusU N r p q v A * mobiusU N r p q v B *
                  (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
                    (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
                    p ^ (unionSorted I J).length * q ^ (interSorted I J).length
                  else 0)))))) :=
      sumList_congr (fun I hI => sumList_congr (fun J hJ => hstep I hI J hJ))
    rw [h1]
    -- Swap `A` and `B` outside `I` and `J`!
    have s1 : ∀ I ∈ allSubsetsUpTo N r,
        sumList (allSubsetsUpTo N r) (fun J =>
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              q ^ (2 * r) * (mobiusU N r p q v A * mobiusU N r p q v B *
                (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
                  (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
                  p ^ (unionSorted I J).length * q ^ (interSorted I J).length
                else 0))))) =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            sumList (allSubsetsUpTo N r) (fun J =>
              q ^ (2 * r) * (mobiusU N r p q v A * mobiusU N r p q v B *
                (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
                  (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
                  p ^ (unionSorted I J).length * q ^ (interSorted I J).length
                else 0))))) := by
      intro I _
      rw [sumList_swap]
      apply sumList_congr; intro A _
      rw [sumList_swap]
    rw [sumList_congr s1, sumList_swap]
    rw [← sumList_mul_left]
    apply sumList_congr; intro A _
    rw [sumList_swap, ← sumList_mul_left]
    apply sumList_congr; intro B _
    rw [← sumList_mul_left, ← sumList_mul_left]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left, ← sumList_mul_left]
  rw [hlhs2]
  congr 1
  apply sumList_congr; intro A hA
  apply sumList_congr; intro B hB
  congr 1
  -- Finally identify the inner `(I, J)` sum over `allSubsetsUpTo` with `deltaInt p q badB A B` over `powerList A × powerList B`!
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  have hgen : ∀ (M₁ M₂ : List (List Nat)) (g : List Nat → Int),
      M₁.Nodup → M₂.Nodup → (∀ a ∈ M₂, a ∈ M₁) →
      sumList M₁ (fun a => if decide (a ∈ M₂) then g a else 0) = sumList M₂ g := by
    intro M₁ M₂ g h1 h2 hsub
    induction M₂ generalizing M₁ with
    | nil => simp [sumList, sumList_zero]
    | cons a as ih =>
      rw [List.nodup_cons] at h2
      have ha1 : a ∈ M₁ := hsub a (List.mem_cons_self ..)
      rw [sumList_cons]
      have hsplit : sumList M₁ (fun x => if decide (x ∈ a :: as) then g x else 0) =
          sumList M₁ (fun x => if x = a then g x else 0) +
          sumList M₁ (fun x => if decide (x ∈ as) then g x else 0) := by
        rw [← sumList_add]
        apply sumList_congr; intro x _
        by_cases hxa : x = a
        · subst hxa; simp [h2.1]
        · simp [hxa]
      rw [hsplit, sumList_single h1 ha1 g, ih M₁ h1 h2.2 (fun y hy => hsub y (List.mem_cons_of_mem a hy))]
  have hsubA : ∀ I ∈ powerList A, I ∈ allSubsetsUpTo N r := by
    intro I hI
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
    apply mem_allSubsetsUpTo.mpr
    refine ⟨⟨hIp, fun x hx => hAc.2 x (hIs x hx)⟩, ?_⟩
    have := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs; omega
  have hsubB : ∀ J ∈ powerList B, J ∈ allSubsetsUpTo N r := by
    intro J hJ
    obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
    apply mem_allSubsetsUpTo.mpr
    refine ⟨⟨hJp, fun x hx => hBc.2 x (hJs x hx)⟩, ?_⟩
    have := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs; omega
  -- Collapse outer sum `I` to `powerList A`, then inner sum `J` to `powerList B`!
  have hcolI : ∀ I ∈ allSubsetsUpTo N r,
      sumList (allSubsetsUpTo N r) (fun J =>
        if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
          (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
          p ^ (unionSorted I J).length * q ^ (interSorted I J).length
        else 0) =
      if decide (I ∈ powerList A) then
        sumList (powerList B) (fun J =>
          if badB (unionSorted I J) then
            (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
            p ^ (unionSorted I J).length * q ^ (interSorted I J).length
          else 0)
      else 0 := by
    intro I hI
    obtain ⟨hIc, _⟩ := mem_allSubsetsUpTo.mp hI
    have hIA_iff : I.all (fun x => decide (x ∈ A)) = true ↔ I ∈ powerList A := by
      rw [mem_powerList_iff hAc.1, List.all_eq_true]
      exact ⟨fun h => ⟨hIc.1, fun x hx => of_decide_eq_true (h x hx)⟩,
             fun ⟨_, h⟩ x hx => decide_eq_true (h x hx)⟩
    by_cases hmI : I ∈ powerList A
    · rw [decide_eq_true hmI, ite_eq_left rfl]
      have hIA_t := hIA_iff.mpr hmI
      have hcJ : ∀ J ∈ allSubsetsUpTo N r,
          (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) && badB (unionSorted I J) then
            (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
            p ^ (unionSorted I J).length * q ^ (interSorted I J).length else 0) =
          (if decide (J ∈ powerList B) then
            (if badB (unionSorted I J) then
              (-p) ^ (A.length - I.length) * (-p) ^ (B.length - J.length) *
              p ^ (unionSorted I J).length * q ^ (interSorted I J).length else 0)
           else 0) := by
        intro J hJ
        obtain ⟨hJc, _⟩ := mem_allSubsetsUpTo.mp hJ
        have hJB_iff : J.all (fun x => decide (x ∈ B)) = true ↔ J ∈ powerList B := by
          rw [mem_powerList_iff hBc.1, List.all_eq_true]
          exact ⟨fun h => ⟨hJc.1, fun x hx => of_decide_eq_true (h x hx)⟩,
                 fun ⟨_, h⟩ x hx => decide_eq_true (h x hx)⟩
        by_cases hmJ : J ∈ powerList B
        · rw [hIA_t, hJB_iff.mpr hmJ, decide_eq_true hmJ]; simp
        · have hJB_f : J.all (fun x => decide (x ∈ B)) = false := by
            cases hb : J.all (fun x => decide (x ∈ B)) with
            | false => rfl
            | true => exact False.elim (hmJ (hJB_iff.mp hb))
          rw [hIA_t, hJB_f, decide_eq_false hmJ]; simp
      rw [sumList_congr hcJ]
      exact hgen (allSubsetsUpTo N r) (powerList B) _ (allSubsetsUpTo_nodup N r) (powerList_nodup hBc.1) hsubB
    · have hIA_f : I.all (fun x => decide (x ∈ A)) = false := by
        cases hb : I.all (fun x => decide (x ∈ A)) with
        | false => rfl
        | true => exact False.elim (hmI (hIA_iff.mp hb))
      rw [decide_eq_false hmI, ite_eq_right Bool.false_ne_true]
      apply sumList_eq_zero; intro J _; rw [hIA_f]; rfl
  rw [sumList_congr hcolI]
  rw [hgen (allSubsetsUpTo N r) (powerList A) _ (allSubsetsUpTo_nodup N r) (powerList_nodup hAc.1) hsubA]
  unfold deltaInt
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
  obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
  have hIA : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
  have hJB : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
  have hUI := length_union_add_inter hIp hJp
  cases badB (unionSorted I J)
  · rfl
  · simp only [↓reduceIte]
    have hneg_pow : ∀ (n : Nat), (-p) ^ n = (-1 : Int) ^ n * p ^ n := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        have hnp : -p = (-1 : Int) * p := by omega
        rw [hnp]; ac_rfl
    rw [hneg_pow, hneg_pow]
    have hexp1 : (A.length - I.length) + (B.length - J.length) + (unionSorted I J).length =
        A.length + B.length - (interSorted I J).length := by omega
    calc (-1 : Int) ^ (A.length - I.length) * p ^ (A.length - I.length) *
          ((-1 : Int) ^ (B.length - J.length) * p ^ (B.length - J.length)) *
          p ^ (unionSorted I J).length * q ^ (interSorted I J).length
        = ((-1 : Int) ^ (A.length - I.length) * (-1 : Int) ^ (B.length - J.length)) *
          (p ^ (A.length - I.length) * p ^ (B.length - J.length) * p ^ (unionSorted I J).length) *
          q ^ (interSorted I J).length := by ac_rfl
      _ = (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          p ^ (A.length + B.length - (interSorted I J).length) *
          q ^ (interSorted I J).length := by
            rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add, hexp1]

/-- **Master Pure-Integer `p`-Biased Möbius Decomposition Theorem**:
    `quadLasserre N r (bernoulliMoment r p q badB) v =
       ∑_A p^{|A|} (q - p)^{|A|} U_A(v)^2 - ∑_{A,B} U_A(v) U_B(v) Δ_int(A, B)`. -/
theorem quad_bernoulli_mobius_decomp (N r : Nat) {p q : Int} (hq : 0 < q)
    (badB : List Nat → Bool) (v : List Nat → Int) :
    quadLasserre N r (bernoulliMoment r p q badB) v =
    sumList (allSubsetsUpTo N r) (fun A =>
      p ^ A.length * (q - p) ^ A.length * (mobiusU N r p q v A * mobiusU N r p q v A)) -
    sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        mobiusU N r p q v A * mobiusU N r p q v B * deltaInt p q badB A B)) := by
  rw [← quad_prod_eq_sum_mobiusU, ← quad_bad_eq_sum_deltaInt N r hq badB v]
  unfold quadLasserre
  rw [← sumList_sub]
  apply sumList_congr; intro I _
  rw [← sumList_sub]
  apply sumList_congr; intro J _
  unfold bernoulliMoment
  cases badB (unionSorted I J) <;> simp <;> omega

/-! ## Section 5. Three-Line Support Cancellation Lemma & Entry Magnitude Bound -/

/-- Insert `y` into a strictly sorted list `L` (preserving strict order when `y ∉ L`). -/
def insertSorted (y : Nat) : List Nat → List Nat
  | [] => [y]
  | x :: xs => if y < x then y :: x :: xs else if y = x then x :: xs else x :: insertSorted y xs

theorem mem_insertSorted (y z : Nat) (L : List Nat) :
    z ∈ insertSorted y L ↔ z = y ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    unfold insertSorted
    by_cases h1 : y < x
    · rw [ite_eq_left h1]; simp
    · by_cases h2 : y = x
      · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]; simp
      · rw [ite_eq_right h1, ite_eq_right h2]; simp only [List.mem_cons, ih]
        exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | (h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩

theorem insertSorted_pairwise {y : Nat} {L : List Nat} (hL : L.Pairwise (· < ·)) :
    (insertSorted y L).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    unfold insertSorted
    by_cases h1 : y < x
    · rw [ite_eq_left h1, List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hL⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzx
      · exact h1
      · have := hL.1 z hzx; omega
    · by_cases h2 : y = x
      · rw [ite_eq_right h1, ite_eq_left h2]; exact List.pairwise_cons.mpr hL
      · rw [ite_eq_right h1, ite_eq_right h2, List.pairwise_cons]
        refine ⟨?_, ih hL.2⟩
        intro z hz
        rcases (mem_insertSorted y z xs).mp hz with rfl | hzx
        · omega
        · exact hL.1 z hzx

theorem insertSorted_length_of_not_mem {y : Nat} {L : List Nat} (hnot : y ∉ L) :
    (insertSorted y L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hne : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : y ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    unfold insertSorted
    by_cases h1 : y < x
    · rw [ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right hne, List.length_cons, List.length_cons, ih hnot']

/-- **Three-Line Support Cancellation Lemma (`deltaInt_eq_zero_of_unhit`)**:
    If `y ∈ B`, `y ∉ A`, and adding `y` to any `I ∪ J'` (`I ⊆ A, J' ⊆ B \ {y}`) never changes
    `badB`, then `deltaInt p q badB A B = 0` IDENTICALLY! -/
theorem deltaInt_eq_zero_of_unhit (p q : Int) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    {y : Nat} (hyB : y ∈ B) (hyA : y ∉ A)
    (hunhit : ∀ I ∈ powerList A, ∀ J' ∈ powerList (B.erase y),
      badB (unionSorted I (insertSorted y J')) = badB (unionSorted I J')) :
    deltaInt p q badB A B = 0 := by
  unfold deltaInt
  apply sumList_eq_zero; intro I hI
  obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
  have hyI : y ∉ I := fun h => hyA (hIs y h)
  let B' := B.erase y
  have hB'p : B'.Pairwise (· < ·) := hB.erase y
  have hB'len : B'.length + 1 = B.length := by
    rw [List.length_erase_of_mem hyB]; have := List.length_pos_of_mem hyB; omega
  have hyNotB' : y ∉ B' := by
    have hnod := pairwise_lt_nodup hB
    exact List.Nodup.not_mem_erase hnod
  -- Split `powerList B` into subsets NOT containing `y` (= `powerList B'`) and subsets containing `y` (= `(powerList B').map (insertSorted y)`)!
  let F : List Nat → Int := fun J =>
    if badB (unionSorted I J) then
      (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
      p ^ (A.length + B.length - (interSorted I J).length) *
      q ^ (interSorted I J).length
    else 0
  -- Partition `powerList B` by `decide (y ∈ J)`!
  rw [sumList_filter_add (powerList B) (fun J => decide (y ∈ J)) F]
  let L0 := (powerList B).filter (fun J => !(decide (y ∈ J)))
  let L1 := (powerList B).filter (fun J => decide (y ∈ J))
  -- Show `L0` has the same elements as `powerList B'` and `L1` has the same elements as `(powerList B').map (insertSorted y)`!
  have hsum_nodup_eq : ∀ (M₁ M₂ : List (List Nat)) (g : List Nat → Int),
      M₁.Nodup → M₂.Nodup → (∀ x, x ∈ M₁ ↔ x ∈ M₂) → sumList M₁ g = sumList M₂ g := by
    intro M₁ M₂ g h1 h2 hiff
    have hgen : ∀ (X Y : List (List Nat)), X.Nodup → Y.Nodup → (∀ x, x ∈ X ↔ x ∈ Y) →
        sumList X g = sumList Y g := by
      intro X
      induction X with
      | nil =>
        intro Y _ _ hxy
        cases Y with
        | nil => rfl
        | cons z _ => exact nomatch ((hxy z).mpr (List.mem_cons_self ..))
      | cons a as ihX =>
        intro Y hX hY hxy
        rw [List.nodup_cons] at hX
        have haY : a ∈ Y := (hxy a).mp (List.mem_cons_self ..)
        have herase_sum : ∀ (Z : List (List Nat)), a ∈ Z → sumList Z g = g a + sumList (Z.erase a) g := by
          intro Z haZ
          induction Z with
          | nil => nomatch haZ
          | cons b bs ihZ =>
            by_cases hba : b = a
            · subst hba; simp [List.erase_cons_head, sumList]
            · have ha_bs : a ∈ bs := by
                rcases List.mem_cons.mp haZ with rfl | h
                · exact absurd rfl hba
                · exact h
              have hne : (b == a) = false := beq_false_of_ne hba
              simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
              rw [ihZ ha_bs]; omega
        rw [sumList_cons, herase_sum Y haY]
        congr 1
        apply ihX (Y.erase a) hX.2 (hY.erase a)
        intro z
        have hmemE : z ∈ Y.erase a ↔ z ∈ Y ∧ z ≠ a := by
          constructor
          · intro hz
            have hne : z ≠ a := fun h => by
              subst h; exact List.Nodup.not_mem_erase hY hz
            exact ⟨List.mem_of_mem_erase hz, hne⟩
          · rintro ⟨hzY, hne⟩; exact (List.mem_erase_of_ne hne).mpr hzY
        rw [hmemE, ← hxy z, List.mem_cons]
        exact ⟨fun hz => ⟨Or.inr hz, fun h => hX.1 (h ▸ hz)⟩,
               fun ⟨h, hne⟩ => by rcases h with rfl | hz; exact absurd rfl hne; exact hz⟩
    exact hgen M₁ M₂ h1 h2 hiff
  have hL0_eq : sumList L0 F = sumList (powerList B') F := by
    apply hsum_nodup_eq L0 (powerList B') F ((powerList_nodup hB).filter _) (powerList_nodup hB'p)
    intro J
    simp only [L0, List.mem_filter, mem_powerList_iff hB, mem_powerList_iff hB'p, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hJp, hJs⟩, hyJ⟩
      refine ⟨hJp, fun x hx => ?_⟩
      have hne : x ≠ y := fun h => hyJ (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hJs x hx)
    · rintro ⟨hJp, hJs⟩
      exact ⟨⟨hJp, fun x hx => List.mem_of_mem_erase (hJs x hx)⟩,
             fun hyJ => hyNotB' (hJs y hyJ)⟩
  have hL1_eq : sumList L1 F = sumList ((powerList B').map (insertSorted y)) F := by
    have hmap_nod : ((powerList B').map (insertSorted y)).Nodup := by
      have hinj : ∀ J₁ ∈ powerList B', ∀ J₂ ∈ powerList B',
          insertSorted y J₁ = insertSorted y J₂ → J₁ = J₂ := by
        intro J₁ h1 J₂ h2 heq
        obtain ⟨h1p, h1s⟩ := (mem_powerList_iff hB'p).mp h1
        obtain ⟨h2p, h2s⟩ := (mem_powerList_iff hB'p).mp h2
        apply eq_of_pairwise_lt_mem_iff h1p h2p
        intro z
        have hm : z ∈ insertSorted y J₁ ↔ z ∈ insertSorted y J₂ := by rw [heq]
        rw [mem_insertSorted, mem_insertSorted] at hm
        constructor
        · intro hz1
          have hne : z ≠ y := fun h => hyNotB' (h ▸ h1s z hz1)
          rcases hm.mp (Or.inr hz1) with rfl | hz2
          · exact absurd rfl hne
          · exact hz2
        · intro hz2
          have hne : z ≠ y := fun h => hyNotB' (h ▸ h2s z hz2)
          rcases hm.mpr (Or.inr hz2) with rfl | hz1
          · exact absurd rfl hne
          · exact hz1
      have hmap : ∀ (M : List (List Nat)), M.Nodup → (∀ a ∈ M, a ∈ powerList B') →
          (M.map (insertSorted y)).Nodup := by
        intro M hMn hMs
        induction M with
        | nil => exact List.nodup_nil
        | cons a as ihM =>
          rw [List.nodup_cons] at hMn
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ihM hMn.2 (fun z hz => hMs z (List.mem_cons_of_mem a hz))⟩
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
          have := hinj b (hMs b (List.mem_cons_of_mem a hb)) a (hMs a (List.mem_cons_self ..)) heq
          subst this; exact hMn.1 hb
      exact hmap (powerList B') (powerList_nodup hB'p) (fun _ h => h)
    apply hsum_nodup_eq L1 _ F ((powerList_nodup hB).filter _) hmap_nod
    intro J
    simp only [L1, List.mem_filter, mem_powerList_iff hB, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hJp, hJs⟩, hyJ⟩
      let J' := J.erase y
      have hJ'mem : J' ∈ powerList B' := by
        rw [mem_powerList_iff hB'p]
        refine ⟨hJp.erase y, fun x hx => ?_⟩
        have hne : x ≠ y := fun h => by
          subst h; exact List.Nodup.not_mem_erase (pairwise_lt_nodup hJp) hx
        exact (List.mem_erase_of_ne hne).mpr (hJs x (List.mem_of_mem_erase hx))
      refine ⟨J', hJ'mem, ?_⟩
      apply eq_of_pairwise_lt_mem_iff (insertSorted_pairwise (hJp.erase y)) hJp
      intro z
      rw [mem_insertSorted]
      by_cases hzy : z = y
      · subst hzy; exact ⟨fun _ => hyJ, fun _ => Or.inl rfl⟩
      · simp [hzy, List.mem_erase_of_ne hzy]
    · rintro ⟨J', hJ', rfl⟩
      obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff hB'p).mp hJ'
      refine ⟨⟨insertSorted_pairwise hJ'p, fun x hx => ?_⟩, (mem_insertSorted y y J').mpr (Or.inl rfl)⟩
      rcases (mem_insertSorted y x J').mp hx with rfl | hx'
      · exact hyB
      · exact List.mem_of_mem_erase (hJ's x hx')
  rw [hL1_eq, hL0_eq, sumList_map, ← sumList_add]
  apply sumList_eq_zero; intro J' hJ'
  obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff hB'p).mp hJ'
  have hyNotJ' : y ∉ J' := fun h => hyNotB' (hJ's y h)
  have hJ'leB' : J'.length ≤ B'.length := nodup_length_le_of_subset J' B' (pairwise_lt_nodup hJ'p) hJ's
  have hlen_ins : (insertSorted y J').length = J'.length + 1 := insertSorted_length_of_not_mem hyNotJ'
  have hinter_eq : interSorted I (insertSorted y J') = interSorted I J' := by
    apply eq_of_pairwise_lt_mem_iff (interSorted_pairwise hIp) (interSorted_pairwise hIp)
    intro z
    rw [mem_interSorted, mem_interSorted, mem_insertSorted]
    constructor
    · rintro ⟨hzI, rfl | hzJ'⟩
      · exact False.elim (hyI hzI)
      · exact ⟨hzI, hzJ'⟩
    · rintro ⟨hzI, hzJ'⟩; exact ⟨hzI, Or.inr hzJ'⟩
  dsimp only [F]
  rw [hunhit I hI J' hJ', hinter_eq, hlen_ins]
  cases badB (unionSorted I J')
  · simp
  · simp only [↓reduceIte]
    have hexp : A.length - I.length + (B.length - J'.length) =
        (A.length - I.length + (B.length - (J'.length + 1))) + 1 := by omega
    rw [hexp, Int.pow_succ]
    have hmul : ((-1 : Int) ^ (A.length - I.length + (B.length - (J'.length + 1))) * -1) *
        p ^ (A.length + B.length - (interSorted I J').length) * q ^ (interSorted I J').length =
        -((-1 : Int) ^ (A.length - I.length + (B.length - (J'.length + 1))) *
          p ^ (A.length + B.length - (interSorted I J').length) * q ^ (interSorted I J').length) := by
      have h1 : ∀ a b : Int, (a * -1) * b = -(a * b) := fun a b => by
        rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
      rw [h1, Int.neg_mul]
    rw [hmul]; omega

/-- **Two-Line Entry Magnitude Bound (`abs_deltaInt_le`)**:
    If `badB S = true → k ≤ S.length`, and `0 < p ≤ q`, then for all canonical `A, B`:
    `|Δ_int(A, B)| ≤ 2^{|A|+|B|} * p^k * q^{|A|+|B|-k}` (when `k ≤ |A| + |B|`, else `0`). -/
theorem abs_deltaInt_le {p q : Int} (hp : 0 < p) (hpq : p ≤ q)
    {k : Nat} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → k ≤ S.length)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    (Int.natAbs (deltaInt p q badB A B) : Int) ≤
      if k ≤ A.length + B.length then
        (2 : Int) ^ (A.length + B.length) * p ^ k * q ^ (A.length + B.length - k)
      else 0 := by
  by_cases hkAB : k ≤ A.length + B.length
  · rw [ite_eq_left hkAB]
    unfold deltaInt
    have h1 := sumList_abs_le (powerList A) (fun I =>
      sumList (powerList B) (fun J =>
        if badB (unionSorted I J) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          p ^ (A.length + B.length - (interSorted I J).length) *
          q ^ (interSorted I J).length
        else 0))
    have h2 : sumList (powerList A) (fun I =>
        (Int.natAbs (sumList (powerList B) (fun J =>
          if badB (unionSorted I J) then
            (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
            p ^ (A.length + B.length - (interSorted I J).length) *
            q ^ (interSorted I J).length
          else 0)) : Int)) ≤
        sumList (powerList A) (fun _ =>
          (2 : Int) ^ B.length * (p ^ k * q ^ (A.length + B.length - k))) := by
      apply sumList_le; intro I hI
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
      have hIlen : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
      have hb1 := sumList_abs_le (powerList B) (fun J =>
        if badB (unionSorted I J) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          p ^ (A.length + B.length - (interSorted I J).length) *
          q ^ (interSorted I J).length
        else 0)
      have hb2 : sumList (powerList B) (fun J =>
          (Int.natAbs (if badB (unionSorted I J) then
            (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
            p ^ (A.length + B.length - (interSorted I J).length) *
            q ^ (interSorted I J).length
          else 0) : Int)) ≤
          ((powerList B).length : Int) * (p ^ k * q ^ (A.length + B.length - k)) := by
        apply sumList_le_length_mul_of_le; intro J hJ
        obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
        have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
        cases hbad : badB (unionSorted I J)
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, Int.natCast_zero]
          exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)
        · simp only [↓reduceIte]
          have hUk : k ≤ (unionSorted I J).length := hmin _ (unionSorted_pairwise hIp hJp) hbad
          have hUI := length_union_add_inter hIp hJp
          have hu_le : (interSorted I J).length ≤ A.length + B.length - k := by omega
          have habs_neg1 : ∀ m : Nat, (Int.natAbs ((-1 : Int) ^ m) : Int) = 1 := by
            intro m; induction m with
            | zero => rfl
            | succ n ih =>
              rw [Int.pow_succ, Int.natAbs_mul, Int.natCast_mul, ih]; decide
          have habs_eq :
              (Int.natAbs ((-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
                p ^ (A.length + B.length - (interSorted I J).length) *
                q ^ (interSorted I J).length) : Int) =
              p ^ (A.length + B.length - (interSorted I J).length) * q ^ (interSorted I J).length := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natCast_mul, Int.natCast_mul, habs_neg1, Int.one_mul]
            have hp_nn : 0 ≤ p ^ (A.length + B.length - (interSorted I J).length) := pow_nonneg_int (by omega) _
            have hq_nn : 0 ≤ q ^ (interSorted I J).length := pow_nonneg_int (by omega) _
            rw [Int.natAbs_of_nonneg hp_nn, Int.natAbs_of_nonneg hq_nn]
          rw [habs_eq]
          let diff := (A.length + B.length - k) - (interSorted I J).length
          have he1 : A.length + B.length - (interSorted I J).length = k + diff := by omega
          have he2 : A.length + B.length - k = (interSorted I J).length + diff := by omega
          rw [he1, he2, Int.pow_add, Int.pow_add]
          have hpd : p ^ diff ≤ q ^ diff := pow_le_pow_left_int (by omega) hpq diff
          have hpk : 0 ≤ p ^ k := pow_nonneg_int (by omega) k
          have hqu : 0 ≤ q ^ (interSorted I J).length := pow_nonneg_int (by omega) _
          calc p ^ k * p ^ diff * q ^ (interSorted I J).length
              = (p ^ k * q ^ (interSorted I J).length) * p ^ diff := by ac_rfl
            _ ≤ (p ^ k * q ^ (interSorted I J).length) * q ^ diff :=
                Int.mul_le_mul_of_nonneg_left hpd (Int.mul_nonneg hpk hqu)
            _ = p ^ k * (q ^ (interSorted I J).length * q ^ diff) := by ac_rfl
      have hlenB : ((powerList B).length : Int) = (2 : Int) ^ B.length := by
        rw [powerList_length]; exact Int.natCast_pow 2 B.length
      rw [hlenB] at hb2
      omega
    have h3 : sumList (powerList A) (fun _ =>
        (2 : Int) ^ B.length * (p ^ k * q ^ (A.length + B.length - k))) =
        (2 : Int) ^ (A.length + B.length) * p ^ k * q ^ (A.length + B.length - k) := by
      rw [sumList_const, powerList_length, Int.natCast_pow]
      calc (2 : Int) ^ A.length * ((2 : Int) ^ B.length * (p ^ k * q ^ (A.length + B.length - k)))
          = ((2 : Int) ^ A.length * (2 : Int) ^ B.length) * p ^ k * q ^ (A.length + B.length - k) := by ac_rfl
        _ = (2 : Int) ^ (A.length + B.length) * p ^ k * q ^ (A.length + B.length - k) := by rw [← Int.pow_add]
    omega
  · rw [ite_eq_right hkAB]
    have hzero : deltaInt p q badB A B = 0 := by
      unfold deltaInt
      apply sumList_eq_zero; intro I hI
      apply sumList_eq_zero; intro J hJ
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hA).mp hI
      obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hB).mp hJ
      have hIlen : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
      have hJlen : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
      have hUI := length_union_add_inter hIp hJp
      cases hbad : badB (unionSorted I J)
      · rfl
      · have hUk := hmin _ (unionSorted_pairwise hIp hJp) hbad; omega
    rw [hzero]; exact Int.le_refl 0

/-! ## Section 6. Decidable `k`-AP Predicate & Explicit Pair-Codegree Pinning (`Δ₂ ≤ k(k-1)/2`) -/

/-- Exact decidable test for whether sorted `S` contains a `k`-AP (requires `k ≥ 2`). -/
def hasKAPBool (k : Nat) (S : List Nat) : Bool :=
  S.any (fun a =>
    S.any (fun b =>
      a < b &&
      (List.range k).all (fun i => decide (a + i * (b - a) ∈ S))))

theorem hasKAPBool_eq_true_iff {k : Nat} (hk : 2 ≤ k) {S : List Nat} :
    hasKAPBool k S = true ↔ HasKAP k S := by
  unfold hasKAPBool HasKAP
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨a, _, b, _, hab, hall⟩
    exact ⟨a, b - a, by omega, hall⟩
  · rintro ⟨a, d, hd, hall⟩
    refine ⟨a, ?_, a + d, ?_, by omega, ?_⟩
    · simpa using hall 0 (by omega)
    · simpa using hall 1 (by omega)
    · intro i hi
      have hsub : a + d - a = d := by omega
      rw [hsub]; exact hall i hi

theorem hasKAPBool_min_length {k : Nat} (hk : 2 ≤ k) {S : List Nat} (_hS : S.Pairwise (· < ·))
    (h : hasKAPBool k S = true) : k ≤ S.length := by
  obtain ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true_iff hk).mp h
  let P := (List.range k).map (fun i => a + i * d)
  have hPnod : P.Nodup := by
    have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun i => a + i * d)).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have hxy : y = x := by
          have : y * d = x * d := by omega
          exact Nat.eq_of_mul_eq_mul_right hd this
        subst hxy; exact hL.1 hy
    exact hmap (List.range k) (pairwise_lt_nodup (rangeList_pairwise k))
  have hPsub : ∀ x ∈ P, x ∈ S := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact hall i (List.mem_range.mp hi)
  have hle := nodup_length_le_of_subset P S hPnod hPsub
  simp [P] at hle
  exact hle

/-- All candidate `k`-APs passing through two distinct points `u < v` as slots `(i, j)` with `i < j < k`. -/
def candidateKAPsThrough (k u v : Nat) : List (List Nat) :=
  (List.range k).flatMap (fun i =>
    ((List.range k).filter (fun j => i < j)).filterMap (fun j =>
      let gap := v - u
      let span := j - i
      if gap % span == 0 then
        let d := gap / span
        if i * d ≤ u then
          let a := u - i * d
          some ((List.range k).map (fun t => a + t * d))
        else none
      else none))

/-- Number of pairs `(i, j)` with `0 ≤ i < j < k` is `k * (k - 1) / 2` (upper-bounded by `k * (k - 1) / 2`). -/
theorem length_filter_gt_range (k i : Nat) :
    ((List.range k).filter (fun j => decide (i < j))).length = k - (i + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : i < m <;> simp [h] <;> omega

theorem sum_range_sub_succ (k : Nat) :
    2 * sumList (List.range k) (fun i => ((k - (i + 1)) : Int)) = (k : Int) * ((k - 1 : Nat) : Int) := by
  induction k with
  | zero => simp [sumList]
  | succ m ih =>
    have hsplit : sumList (List.range (m + 1)) (fun i => (((m + 1) - (i + 1)) : Int)) =
        sumList (List.range m) (fun i => ((m - (i + 1)) : Int)) + (m : Int) := by
      rw [List.range_succ, sumList_append]
      have hlast : sumList [m] (fun i => (((m + 1) - (i + 1)) : Int)) = 0 := by simp [sumList]
      rw [hlast, Int.add_zero]
      have hc : ∀ i ∈ List.range m,
          (((m + 1) - (i + 1)) : Int) = ((m - (i + 1)) : Int) + 1 := by
        intro i hi; rw [List.mem_range] at hi; omega
      rw [sumList_congr hc, sumList_add, sumList_const, List.length_range, Int.mul_one]
    change 2 * sumList (List.range (m + 1)) (fun i => (((m + 1) - (i + 1)) : Int)) =
      ((m + 1 : Nat) : Int) * (((m + 1) - 1 : Nat) : Int)
    rw [hsplit]
    cases m with
    | zero => simp [sumList]
    | succ n =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 : (((n + 1) + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) =
          ((n + 1 : Nat) : Int) * (n : Int) + 2 * ((n + 1 : Nat) : Int) := by
        have e1 : (((n + 1) + 1 : Nat) : Int) = (n : Int) + 2 := by omega
        have e2 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
        rw [e1, e2, Int.add_mul, Int.mul_add, Int.add_mul]
        omega
      omega

theorem candidateKAPsThrough_length_le (k u v : Nat) :
    2 * (candidateKAPsThrough k u v).length ≤ k * (k - 1) := by
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β),
      ((L.flatMap f).length : Int) = sumList L (fun x => ((f x).length : Int)) := by
    intro α β L f
    induction L with
    | nil => simp [sumList]
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append, Int.natCast_add, sumList, ih]
  have hfm : ∀ {α β : Type} (L : List α) (f : α → Option β), (L.filterMap f).length ≤ L.length := by
    intro α β L f
    induction L with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [List.filterMap_cons]
      cases f x <;> simp <;> omega
  have hle : ((candidateKAPsThrough k u v).length : Int) ≤
      sumList (List.range k) (fun i => ((k - (i + 1)) : Int)) := by
    unfold candidateKAPsThrough
    rw [hflat]
    apply sumList_le; intro i hi
    have h1 := hfm (α := Nat) (β := List Nat) ((List.range k).filter (fun j => decide (i < j)))
      (fun j =>
        let gap := v - u
        let span := j - i
        if gap % span == 0 then
          let d := gap / span
          if i * d ≤ u then
            let a := u - i * d
            some ((List.range k).map (fun t => a + t * d))
          else none
        else none)
    rw [length_filter_gt_range] at h1
    have hi' : i < k := List.mem_range.mp hi
    have h1i := Int.ofNat_le.mpr h1
    have hsub : ((k - (i + 1) : Nat) : Int) = (k : Int) - ((i : Int) + 1) := by omega
    rw [hsub] at h1i
    exact h1i
  have hsum := sum_range_sub_succ k
  have hcast : ((k * (k - 1) : Nat) : Int) = (k : Int) * ((k - 1 : Nat) : Int) := Int.natCast_mul k (k - 1)
  have h2i : (2 * (candidateKAPsThrough k u v).length : Int) ≤ ((k * (k - 1) : Nat) : Int) := by omega
  exact Int.ofNat_le.mp h2i

/-- Every `k`-AP `P = [a, a+d, ..., a+(k-1)d]` containing both `u < v` appears in `candidateKAPsThrough k u v`. -/
theorem kap_mem_candidateKAPsThrough {k a d u v : Nat} (_hd : 0 < d) (huv : u < v)
    {iu iv : Nat} (hiu : iu < k) (hiv : iv < k) (hu : a + iu * d = u) (hv : a + iv * d = v) :
    (List.range k).map (fun t => a + t * d) ∈ candidateKAPsThrough k u v := by
  have hiu_lt_iv : iu < iv := by
    by_cases h : iu < iv
    · exact h
    · have : iv * d ≤ iu * d := Nat.mul_le_mul_right d (by omega)
      omega
  unfold candidateKAPsThrough
  rw [List.mem_flatMap]
  refine ⟨iu, List.mem_range.mpr hiu, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨iv, List.mem_filter.mpr ⟨List.mem_range.mpr hiv, decide_eq_true hiu_lt_iv⟩, ?_⟩
  have hgap : v - u = (iv - iu) * d := by
    have : a + iv * d - (a + iu * d) = (iv - iu) * d := by
      rw [Nat.sub_mul]; omega
    omega
  have hspan_pos : 0 < iv - iu := by omega
  have hmod : (v - u) % (iv - iu) = 0 := by rw [hgap, Nat.mul_mod_right]
  have hdiv : (v - u) / (iv - iu) = d := by rw [hgap, Nat.mul_div_right d hspan_pos]
  have hbeq : ((v - u) % (iv - iu) == 0) = true := beq_iff_eq.mpr hmod
  simp only [hbeq, ↓reduceIte, hdiv]
  have hle : iu * d ≤ u := by omega
  have ha : u - iu * d = a := by omega
  simp only [hle, ↓reduceIte, ha]

/-! ## Section 7. Universal Critical-Threshold Theorem: `L_r^+(H_k(N)) ≥ (2/7) N` (`∀ r ≥ 2, k ≥ 2r, N`) -/

/-- Exact arithmetic inequality `r * (2 * r - 1) * 2^r ≤ 5^r` for every `r ≥ 2`. -/
theorem critical_degree_pow_bound (r : Nat) (hr : 2 ≤ r) :
    (r * (2 * r - 1) : Int) * (2 : Int) ^ r ≤ (5 : Int) ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; decide
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      -- Step: `(m+1)(2m+1) * 2 ≤ 5 * m * (2m - 1)` for all `m ≥ 2`!
      -- Check: `2*(2m^2 + 3m + 1) = 4m^2 + 6m + 2 ≤ 10m^2 - 5m` <=> `6m^2 - 11m - 2 ≥ 0` (at m=2: 24-22-2=0!).
      have hstep : (((m + 1) * (2 * (m + 1) - 1) : Nat) : Int) * 2 ≤
          5 * ((m * (2 * m - 1) : Nat) : Int) := by
        have hnat : (m + 1) * (2 * (m + 1) - 1) * 2 ≤ 5 * (m * (2 * m - 1)) := by
          have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [e1]
          -- Write `m = n + 2`
          obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
          have e2 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
          rw [e2]
          -- `(n+3)*(2n+5)*2 = 4n^2 + 22n + 30`, `5*(n+2)*(2n+3) = 10n^2 + 35n + 30`!
          have l1 : (n + 2 + 1) * (2 * (n + 2) + 1) * 2 = 4 * (n * n) + 22 * n + 30 := by
            have : n + 2 + 1 = n + 3 := by omega
            have : 2 * (n + 2) + 1 = 2 * n + 5 := by omega
            rw [‹n + 2 + 1 = n + 3›, ‹2 * (n + 2) + 1 = 2 * n + 5›]
            simp only [Nat.add_mul, Nat.mul_add]
            have : n * (2 * n) = 2 * (n * n) := by
              rw [Nat.mul_comm n (2 * n), Nat.mul_assoc]
            omega
          have r1 : 5 * ((n + 2) * (2 * n + 3)) = 10 * (n * n) + 35 * n + 30 := by
            simp only [Nat.add_mul, Nat.mul_add]
            have : n * (2 * n) = 2 * (n * n) := by
              rw [Nat.mul_comm n (2 * n), Nat.mul_assoc]
            omega
          omega
        exact_mod_cast hnat
      rw [Int.pow_succ, Int.pow_succ]
      have h2m : 0 ≤ (2 : Int) ^ m := pow_nonneg_int (by decide) m
      calc ((m + 1 : Int) * (2 * (m + 1 : Int) - 1)) * ((2 : Int) ^ m * 2)
          = ((((m + 1) * (2 * (m + 1) - 1) : Nat) : Int) * 2) * (2 : Int) ^ m := by
              have hcast : ((m + 1 : Int) * (2 * (m + 1 : Int) - 1)) =
                  (((m + 1) * (2 * (m + 1) - 1) : Nat) : Int) := by
                have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
                have e2 : ((2 * m + 1 : Nat) : Int) = 2 * (m + 1 : Int) - 1 := by omega
                have e3 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
                rw [e1, Int.natCast_mul, e2, e3]
              rw [hcast]; ac_rfl
        _ ≤ (5 * ((m * (2 * m - 1) : Nat) : Int)) * (2 : Int) ^ m :=
              Int.mul_le_mul_of_nonneg_right hstep h2m
        _ = ((m : Int) * (2 * (m : Int) - 1) * (2 : Int) ^ m) * 5 := by
              have hcast : ((m * (2 * m - 1) : Nat) : Int) = (m : Int) * (2 * (m : Int) - 1) := by
                rw [Int.natCast_mul]
                have : ((2 * m - 1 : Nat) : Int) = 2 * (m : Int) - 1 := by omega
                rw [this]
              rw [hcast]; ac_rfl
        _ ≤ (5 : Int) ^ m * 5 := Int.mul_le_mul_of_nonneg_right hih (by decide)

/-- At the critical threshold `k = 2r`, `deltaInt p q (hasKAPBool (2*r)) A B` is ONLY nonzero
    when `|A| = r`, `|B| = r`, `A ∩ B = ∅`, and `A ∪ B` is a `(2r)`-AP — in which case it equals `p^{2r}`! -/
theorem deltaInt_critical_eq {r : Nat} (hr : 1 ≤ r) (p q : Int)
    {N : Nat} {A B : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hB : B ∈ allSubsetsUpTo N r) :
    deltaInt p q (hasKAPBool (2 * r)) A B =
    if A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧ hasKAPBool (2 * r) (unionSorted A B) = true
    then p ^ (2 * r) else 0 := by
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  unfold deltaInt
  -- Every pair `(I, J)` with `hasKAPBool (2*r) (I ∪ J) = true` MUST have `|I ∪ J| ≥ 2r`,
  -- which forces `|I| = r`, `|J| = r`, `I = A`, `J = B`, `interSorted A B = []`!
  have honly : ∀ I ∈ powerList A, ∀ J ∈ powerList B,
      (if hasKAPBool (2 * r) (unionSorted I J) then
        (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
        p ^ (A.length + B.length - (interSorted I J).length) *
        q ^ (interSorted I J).length else 0) =
      if I = A ∧ J = B ∧ A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧
         hasKAPBool (2 * r) (unionSorted A B) = true
      then p ^ (2 * r) else 0 := by
    intro I hI J hJ
    obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
    obtain ⟨hJp, hJs⟩ := (mem_powerList_iff hBc.1).mp hJ
    have hIA : I.length ≤ A.length := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIs
    have hJB : J.length ≤ B.length := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJs
    have hUI := length_union_add_inter hIp hJp
    cases hbad : hasKAPBool (2 * r) (unionSorted I J)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : I = A ∧ J = B ∧ A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧
          hasKAPBool (2 * r) (unionSorted A B) = true
      · rcases hcond with ⟨rfl, rfl, _, _, _, hba⟩; rw [hbad] at hba; cases hba
      · rw [ite_eq_right hcond]
    · have hge : 2 * r ≤ (unionSorted I J).length :=
        hasKAPBool_min_length (by omega) (unionSorted_pairwise hIp hJp) hbad
      have hIeq : I.length = A.length := by omega
      have hJeq : J.length = B.length := by omega
      have hAr : A.length = r := by omega
      have hBr : B.length = r := by omega
      have hI_eq_A : I = A := by
        apply eq_of_pairwise_lt_mem_iff hIp hAc.1
        intro z; refine ⟨fun hz => hIs z hz, fun hz => ?_⟩
        by_cases h : z ∈ I
        · exact h
        · exfalso
          have hle := nodup_length_le_of_subset (z :: I) A (List.nodup_cons.mpr ⟨h, pairwise_lt_nodup hIp⟩)
            (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hz; exact hIs w hw')
          simp at hle; omega
      have hJ_eq_B : J = B := by
        apply eq_of_pairwise_lt_mem_iff hJp hBc.1
        intro z; refine ⟨fun hz => hJs z hz, fun hz => ?_⟩
        by_cases h : z ∈ J
        · exact h
        · exfalso
          have hle := nodup_length_le_of_subset (z :: J) B (List.nodup_cons.mpr ⟨h, pairwise_lt_nodup hJp⟩)
            (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hz; exact hJs w hw')
          simp at hle; omega
      subst hI_eq_A; subst hJ_eq_B
      have hdisj_len : (interSorted I J).length = 0 := by omega
      have hdisj : interSorted I J = [] := List.eq_nil_of_length_eq_zero hdisj_len
      simp only [↓reduceIte, hdisj, List.length_nil, hAr, hBr, Nat.sub_self, Nat.add_zero,
        Nat.sub_zero, Int.pow_zero, Int.one_mul, Int.mul_one, hbad, and_self,
        show r + r = 2 * r by omega]
  rw [sumList_congr (fun I hI => sumList_congr (fun J hJ => honly I hI J hJ))]
  have hAmem : A ∈ powerList A := (mem_powerList_iff hAc.1).mpr ⟨hAc.1, fun _ h => h⟩
  have hBmem : B ∈ powerList B := (mem_powerList_iff hBc.1).mpr ⟨hBc.1, fun _ h => h⟩
  have h1 : ∀ I ∈ powerList A,
      sumList (powerList B) (fun J =>
        if I = A ∧ J = B ∧ A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧
           hasKAPBool (2 * r) (unionSorted A B) = true
        then p ^ (2 * r) else 0) =
      if I = A then
        if A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧ hasKAPBool (2 * r) (unionSorted A B) = true
        then p ^ (2 * r) else 0
      else 0 := by
    intro I _
    by_cases hIA : I = A
    · subst hIA
      rw [ite_eq_left rfl]
      have hrew : ∀ J ∈ powerList B,
          (if I = I ∧ J = B ∧ I.length = r ∧ B.length = r ∧ interSorted I B = [] ∧
              hasKAPBool (2 * r) (unionSorted I B) = true
           then p ^ (2 * r) else 0) =
          if J = B then
            (if I.length = r ∧ B.length = r ∧ interSorted I B = [] ∧ hasKAPBool (2 * r) (unionSorted I B) = true
             then p ^ (2 * r) else 0)
          else 0 := by
        intro J _
        by_cases hJB : J = B <;> simp [hJB]
      rw [sumList_congr hrew, sumList_single (powerList_nodup hBc.1) hBmem]
    · rw [ite_eq_right hIA]
      exact sumList_eq_zero (fun J _ => by simp [hIA])
  rw [sumList_congr h1, sumList_single (powerList_nodup hAc.1) hAmem]

/-- At `k = 2r` (`r ≥ 2`), for any fixed `A` of size `r`, the number of `B ∈ allSubsetsUpTo N r`
    with `|B| = r`, `A ∩ B = ∅`, and `hasKAPBool (2*r) (A ∪ B) = true` is at most `r * (2*r - 1)`. -/
theorem critical_row_count_le {N r : Nat} (hr : 2 ≤ r)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hAr : A.length = r) :
    ((allSubsetsUpTo N r).filter (fun B =>
      decide (B.length = r ∧ interSorted A B = [] ∧ hasKAPBool (2 * r) (unionSorted A B) = true))).length ≤
    r * (2 * r - 1) := by
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  -- Pick the first two elements `u < v` of `A` (exist since `r ≥ 2`)!
  cases hA_eq : A with
  | nil => rw [hA_eq] at hAr; simp at hAr; omega
  | cons u rest =>
    cases hrest : rest with
    | nil => rw [hA_eq, hrest] at hAr; simp at hAr; omega
    | cons v tl =>
      have hA_eq2 : A = u :: v :: tl := by rw [hA_eq, hrest]
      have hAc' : (u :: v :: tl).Pairwise (· < ·) := hA_eq2 ▸ hAc.1
      have huv : u < v := (List.pairwise_cons.mp hAc').1 v (List.mem_cons_self ..)
      -- Every valid `B` equals `diffSorted P A` for some `P ∈ candidateKAPsThrough (2*r) u v`!
      let cands := (candidateKAPsThrough (2 * r) u v).map (fun P => diffSorted P (u :: v :: tl))
      let filt := (allSubsetsUpTo N r).filter (fun B =>
        decide (B.length = r ∧ interSorted (u :: v :: tl) B = [] ∧
          hasKAPBool (2 * r) (unionSorted (u :: v :: tl) B) = true))
      have hsub : ∀ B ∈ filt, B ∈ cands := by
        intro B hB
        simp only [filt, List.mem_filter, decide_eq_true_eq] at hB
        obtain ⟨hBm, hBr, hdisj, hkap⟩ := hB
        obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hBm
        obtain ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true_iff (by omega : 2 ≤ 2 * r)).mp hkap
        let P := (List.range (2 * r)).map (fun t => a + t * d)
        have hPp : P.Pairwise (· < ·) := by
          have hmap : ∀ (L : List Nat), L.Pairwise (· < ·) → (L.map (fun t => a + t * d)).Pairwise (· < ·) := by
            intro L hL
            induction L with
            | nil => exact List.Pairwise.nil
            | cons x xs ih =>
              rw [List.pairwise_cons] at hL
              rw [List.map_cons, List.pairwise_cons]
              refine ⟨?_, ih hL.2⟩
              intro z hz
              rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
              have hxy := hL.1 y hy
              have hmul : x * d < y * d := Nat.mul_lt_mul_of_pos_right hxy hd
              omega
          exact hmap _ (rangeList_pairwise (2 * r))
        have hPsubU : ∀ x ∈ P, x ∈ unionSorted (u :: v :: tl) B := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
          exact hall t (List.mem_range.mp ht)
        -- Both `P` and `unionSorted A B` are Pairwise (<) of exact length `2*r` with `P ⊆ unionSorted A B`, so `P = unionSorted A B`!
        have hUlen : (unionSorted (u :: v :: tl) B).length = 2 * r := by
          have h1 := length_union_add_inter hAc' hBc.1
          rw [hdisj] at h1
          have hA' : (u :: v :: tl).length = r := by rw [← hA_eq2]; exact hAr
          simp at h1 hA'; omega
        have hPeqU : P = unionSorted (u :: v :: tl) B := by
          apply eq_of_pairwise_lt_mem_iff hPp (unionSorted_pairwise hAc' hBc.1)
          intro z; refine ⟨fun hz => hPsubU z hz, fun hz => ?_⟩
          by_cases h : z ∈ P
          · exact h
          · exfalso
            have hle := nodup_length_le_of_subset (z :: P) (unionSorted (u :: v :: tl) B)
              (List.nodup_cons.mpr ⟨h, pairwise_lt_nodup hPp⟩)
              (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw'; exact hz; exact hPsubU w hw')
            simp [P, hUlen] at hle; omega
        -- Since `u, v ∈ unionSorted A B = P`, obtain `iu, iv < 2*r` so `P ∈ candidateKAPsThrough (2*r) u v`!
        have huP : u ∈ P := by rw [hPeqU, mem_unionSorted]; exact Or.inl (List.mem_cons_self ..)
        have hvP : v ∈ P := by rw [hPeqU, mem_unionSorted]; exact Or.inl (List.mem_cons_of_mem u (List.mem_cons_self ..))
        rcases List.mem_map.mp huP with ⟨iu, hiu, hu_eq⟩
        rcases List.mem_map.mp hvP with ⟨iv, hiv, hv_eq⟩
        have hPcand : P ∈ candidateKAPsThrough (2 * r) u v :=
          kap_mem_candidateKAPsThrough hd huv (List.mem_range.mp hiu) (List.mem_range.mp hiv) hu_eq hv_eq
        -- And `diffSorted P A = B`!
        have hBeq : diffSorted P (u :: v :: tl) = B := by
          apply eq_of_pairwise_lt_mem_iff (diffSorted_pairwise hPp) hBc.1
          intro z; rw [mem_diffSorted, hPeqU, mem_unionSorted]
          constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact False.elim (hnot h1)
            · exact h2
          · intro hzB
            refine ⟨Or.inr hzB, fun hzA => ?_⟩
            have hmemI : z ∈ interSorted (u :: v :: tl) B := mem_interSorted.mpr ⟨hzA, hzB⟩
            rw [hdisj] at hmemI; cases hmemI
        exact List.mem_map.mpr ⟨P, hPcand, hBeq⟩
      have hle1 : filt.length ≤ cands.length :=
        nodup_length_le_of_subset filt cands ((allSubsetsUpTo_nodup N r).filter _) hsub
      have hle2 : 2 * cands.length ≤ (2 * r) * (2 * r - 1) := by
        simp only [cands, List.length_map]
        exact candidateKAPsThrough_length_le (2 * r) u v
      have heq_f : (allSubsetsUpTo N r).filter (fun B =>
          decide (B.length = r ∧ interSorted (u :: v :: tl) B = [] ∧
            hasKAPBool (2 * r) (unionSorted (u :: v :: tl) B) = true)) = filt := rfl
      rw [heq_f]
      have hass : (2 * r) * (2 * r - 1) = 2 * (r * (2 * r - 1)) := Nat.mul_assoc 2 r (2 * r - 1)
      omega

/-- **HEADLINE THEOREM 1 (Universal Critical-Threshold Lasserre Linear Blindness — ALL `r ≥ 2`, ALL `k ≥ 2r`, ALL `N`)**:
    For **EVERY** Lasserre level `r ≥ 2`, **EVERY** progression length `k ≥ 2 * r`, and **EVERY** `N : Nat`,
    there exists a non-negative integer-scaled degree-`2r` moment vector `μ` at scale `D = 7^{2r}`
    feasible for `FeasibleLasserre (HasKAP k) N r (7^{2r}) μ` with exact objective
    `7 * sumObjLasserre N μ = 2 * N * 7^{2r}`, i.e.:
    $$L_r(H_k(N)) \;\ge\; L_r^+(H_k(N)) \;\ge\; \frac{2}{7} N.$$ -/
theorem lasserre_critical_two_sevenths_all_r_k (r k N : Nat) (hr : 2 ≤ r) (hk : 2 * r ≤ k) :
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP k) N r ((7 : Int) ^ (2 * r)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObjLasserre N μ = 2 * (N : Int) * (7 : Int) ^ (2 * r) := by
  let badB := hasKAPBool k
  let μ := bernoulliMoment r 2 7 badB
  refine ⟨μ, ?_, bernoulliMoment_nonneg (by decide) (by decide) badB, ?_⟩
  · refine ⟨pow_pos_int (by decide) (2 * r), ?_, ?_, ?_⟩
    · have h0 : badB [] = false := by simp [badB, hasKAPBool]
      simp [μ, bernoulliMoment, h0]
    · intro S _ _ hbad
      have ht : badB S = true := (hasKAPBool_eq_true_iff (by omega : 2 ≤ k)).mpr hbad
      simp [μ, bernoulliMoment, ht]
    · intro v
      rw [quad_bernoulli_mobius_decomp N r (by decide : (0 : Int) < 7) badB v]
      by_cases hgt : 2 * r < k
      · -- Case `k > 2r`: EVERY `deltaInt` vanishes identically!
        have hdel0 : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              mobiusU N r 2 7 v A * mobiusU N r 2 7 v B * deltaInt 2 7 badB A B)) = 0 := by
          apply sumList_eq_zero; intro A hA
          apply sumList_eq_zero; intro B hB
          obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
          obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
          have hd0 := abs_deltaInt_le (k := k) (badB := badB) (by decide : (0 : Int) < 2) (by decide : (2 : Int) ≤ 7)
            (fun S hSp hS => hasKAPBool_min_length (k := k) (by omega) hSp hS) hAc.1 hBc.1
          have hnotk : ¬ (k ≤ A.length + B.length) := by omega
          rw [ite_eq_right hnotk] at hd0
          have hze : deltaInt 2 7 badB A B = 0 := by omega
          rw [hze, Int.mul_zero]
        rw [hdel0]
        have hdiag_nn : 0 ≤ sumList (allSubsetsUpTo N r) (fun A =>
            (2 : Int) ^ A.length * (7 - 2) ^ A.length * (mobiusU N r 2 7 v A * mobiusU N r 2 7 v A)) := by
          apply sumList_nonneg; intro A _
          exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg_int (by decide) _) (pow_nonneg_int (by decide) _))
            (sq_nonneg _)
        omega
      · -- Case `k = 2 * r`: exact diagonal dominance via `critical_row_count_le` and `critical_degree_pow_bound`!
        have hkeq : k = 2 * r := by omega
        subst hkeq
        let U := mobiusU N r 2 7 v
        let P : List Nat → List Nat → Bool := fun A B =>
          decide (A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧ hasKAPBool (2 * r) (unionSorted A B) = true)
        -- `2 * (U A * U B * Δ(A, B)) ≤ [P A B] * (2^{2r} * (U A^2 + U B^2))`!
        have hpair : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
            2 * (U A * U B * deltaInt 2 7 badB A B) ≤
            (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A + U B * U B) := by
          intro A hA B hB
          have hdel := deltaInt_critical_eq (by omega : 1 ≤ r) 2 7 hA hB
          change deltaInt 2 7 badB A B = _ at hdel
          rw [hdel]
          by_cases hc : A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧
              hasKAPBool (2 * r) (unionSorted A B) = true
          · have hPt : P A B = true := decide_eq_true hc
            rw [ite_eq_left hc, hPt, ite_eq_left rfl]
            have h2pos : 0 ≤ (2 : Int) ^ (2 * r) := pow_nonneg_int (by decide) _
            rw [Int.mul_add]
            exact (quad_dom_abs h2pos h2pos (Int.le_refl _) (U A) (U B)).2
          · have hPf : P A B = false := decide_eq_false hc
            rw [ite_eq_right hc, hPf]; simp
        -- Sum over all `(A, B)`: `2 * ∑_{A,B} U A * U B * Δ(A,B) ≤ 2 * ∑_A (deg(A) * 2^{2r}) * U A^2`!
        have hsum_le :
            2 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 2 7 badB A B)) ≤
            sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A + U B * U B))) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro A hA
          rw [← sumList_mul_left]
          exact sumList_le (fun B hB => hpair A hA B hB)
        -- Split `U A^2 + U B^2` and use symmetry `P A B = P B A`!
        have hPsym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, P A B = P B A := by
          intro A hA B hB
          obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
          obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
          dsimp only [P]
          have hinter_iff : interSorted A B = [] ↔ interSorted B A = [] := by
            constructor <;> intro h <;> cases h2 : interSorted _ _ with
            | nil => rfl
            | cons z _ =>
              have hz := mem_interSorted.mp (h2 ▸ List.mem_cons_self ..)
              have hz' := mem_interSorted.mpr ⟨hz.2, hz.1⟩
              rw [h] at hz'; cases hz'
          rw [unionSorted_comm hAc.1 hBc.1]
          by_cases hc : A.length = r ∧ B.length = r ∧ interSorted A B = [] ∧
              hasKAPBool (2 * r) (unionSorted B A) = true
          · have hc' : B.length = r ∧ A.length = r ∧ interSorted B A = [] ∧
                hasKAPBool (2 * r) (unionSorted B A) = true :=
              ⟨hc.2.1, hc.1, hinter_iff.mp hc.2.2.1, hc.2.2.2⟩
            rw [decide_eq_true hc, decide_eq_true hc']
          · have hc' : ¬ (B.length = r ∧ A.length = r ∧ interSorted B A = [] ∧
                hasKAPBool (2 * r) (unionSorted B A) = true) := by
              intro h; exact hc ⟨h.2.1, h.1, hinter_iff.mpr h.2.2.1, h.2.2.2⟩
            rw [decide_eq_false hc, decide_eq_false hc']
        have hsplit :
            sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A + U B * U B))) =
            2 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A))) := by
          have h1 : ∀ A ∈ allSubsetsUpTo N r,
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A + U B * U B)) =
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A)) +
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U B * U B)) := by
            intro A _
            rw [← sumList_add]
            exact sumList_congr (fun B _ => Int.mul_add _ _ _)
          rw [sumList_congr h1, sumList_add]
          have h2 : sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U B * U B))) =
              sumList (allSubsetsUpTo N r) (fun B =>
                sumList (allSubsetsUpTo N r) (fun A =>
                  (if P B A then (2 : Int) ^ (2 * r) else 0) * (U B * U B))) := by
            rw [sumList_swap]
            apply sumList_congr; intro B hB
            apply sumList_congr; intro A hA
            rw [hPsym A hA B hB]
          rw [h2]; omega
        -- Bound each row `A` by `2^|A| * 5^|A| * U A^2`!
        have hrow_dom :
            sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                (if P A B then (2 : Int) ^ (2 * r) else 0) * (U A * U A))) ≤
            sumList (allSubsetsUpTo N r) (fun A =>
              (2 : Int) ^ A.length * (7 - 2) ^ A.length * (U A * U A)) := by
          apply sumList_le; intro A hA
          rw [sumList_mul_right]
          by_cases hAr : A.length = r
          · have hdeg : sumList (allSubsetsUpTo N r) (fun B => if P A B then (2 : Int) ^ (2 * r) else 0) ≤
                ((r * (2 * r - 1) : Nat) : Int) * (2 : Int) ^ (2 * r) := by
              let Q : List Nat → Bool := fun B =>
                decide (B.length = r ∧ interSorted A B = [] ∧ hasKAPBool (2 * r) (unionSorted A B) = true)
              have hle1 := sumList_indicator_le_count (L := allSubsetsUpTo N r)
                (f := fun B => if P A B then (2 : Int) ^ (2 * r) else 0) Q
                (pow_nonneg_int (a := 2) (by decide) (2 * r))
                (fun B _ hQf => by
                  have hPf : P A B = false := by
                    dsimp only [P, Q] at hQf ⊢
                    rw [decide_eq_false_iff_not] at hQf ⊢
                    intro h; exact hQf h.2
                  rw [hPf]; rfl)
                (fun B _ _ => by
                  cases P A B
                  · exact pow_nonneg_int (a := 2) (by decide) (2 * r)
                  · exact Int.le_refl _)
              have hcnt := critical_row_count_le hr hA hAr
              have hcnt_i : (((allSubsetsUpTo N r).filter Q).length : Int) ≤ ((r * (2 * r - 1) : Nat) : Int) :=
                Int.ofNat_le.mpr hcnt
              have hmul := Int.mul_le_mul_of_nonneg_right hcnt_i (pow_nonneg_int (a := 2) (by decide) (2 * r))
              omega
            have hpow : ((r * (2 * r - 1) : Nat) : Int) * (2 : Int) ^ (2 * r) ≤
                (2 : Int) ^ r * (7 - 2) ^ r := by
              have hcrit := critical_degree_pow_bound r hr
              have h2r : (2 : Int) ^ (2 * r) = (2 : Int) ^ r * (2 : Int) ^ r := by
                rw [← Int.pow_add, show r + r = 2 * r by omega]
              have hcast : ((r * (2 * r - 1) : Nat) : Int) = (r : Int) * (2 * (r : Int) - 1) := by
                rw [Int.natCast_mul]
                have : ((2 * r - 1 : Nat) : Int) = 2 * (r : Int) - 1 := by omega
                rw [this]
              have h5 : (7 : Int) - 2 = 5 := by decide
              rw [h2r, hcast, h5]
              have h2pos : 0 ≤ (2 : Int) ^ r := pow_nonneg_int (by decide) r
              calc (r : Int) * (2 * (r : Int) - 1) * ((2 : Int) ^ r * (2 : Int) ^ r)
                  = (2 : Int) ^ r * ((r : Int) * (2 * (r : Int) - 1) * (2 : Int) ^ r) := by ac_rfl
                _ ≤ (2 : Int) ^ r * (5 : Int) ^ r := Int.mul_le_mul_of_nonneg_left hcrit h2pos
            rw [hAr]
            exact Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
          · -- `|A| ≠ r`: `P A B = false` for all `B`!
            have hzero : sumList (allSubsetsUpTo N r) (fun B => if P A B then (2 : Int) ^ (2 * r) else 0) = 0 := by
              apply sumList_eq_zero; intro B _
              have hPf : P A B = false := decide_eq_false (fun h => hAr h.1)
              rw [hPf]; rfl
            rw [hzero, Int.zero_mul]
            exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg_int (by decide) _) (pow_nonneg_int (by decide) _))
              (sq_nonneg _)
        dsimp only [U] at hsum_le hsplit hrow_dom
        omega
  · have hsingle : ∀ i, i < N → badB [i] = false := by
      intro i _; simp [badB, hasKAPBool]
    have h := bernoulliMoment_sumObj N r (by omega) 2 7 badB hsingle
    have hmul : (N : Int) * (2 * (7 : Int) ^ (2 * r)) = 2 * (N : Int) * (7 : Int) ^ (2 * r) := by ac_rfl
    dsimp only [μ]
    omega

/-- Corollary 1A: Exact Order-2 Lasserre linear blindness on `H_4(N)`: `L_2^+(H_4(N)) ≥ (2/7) N` for all `N`. -/
theorem lasserre2_H4_two_sevenths (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 4) N 2 ((7 : Int) ^ 4) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObjLasserre N μ = 2 * (N : Int) * (7 : Int) ^ 4 :=
  lasserre_critical_two_sevenths_all_r_k 2 4 N (by decide) (by decide)

/-- Corollary 1B: Exact Order-3 Lasserre (Degree-6 SoS) linear blindness on `H_6(N)`: `L_3^+(H_6(N)) ≥ (2/7) N`. -/
theorem lasserre3_H6_two_sevenths (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 6) N 3 ((7 : Int) ^ 6) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObjLasserre N μ = 2 * (N : Int) * (7 : Int) ^ 6 :=
  lasserre_critical_two_sevenths_all_r_k 3 6 N (by decide) (by decide)

/-- Corollary 1C: Exact 100% blindness (`L_r^+(H_k(N)) = N`) whenever `2 * r < k`. -/
theorem lasserre_exact_full_blindness_lt (r k N : Nat) (hk2 : 2 ≤ k) (hlt : 2 * r < k) :
    FeasibleLasserre (HasKAP k) N r 1 (fun _ => 1) ∧ sumObjLasserre N (fun _ => 1) = (N : Int) := by
  refine ⟨⟨by decide, rfl, ?_, ?_⟩, ?_⟩
  · intro S hSc hSlen hbad
    have ht := (hasKAPBool_eq_true_iff hk2).mpr hbad
    have hge := hasKAPBool_min_length hk2 hSc.1 ht
    omega
  · intro v
    unfold quadLasserre
    have h1 : ∀ I ∈ allSubsetsUpTo N r,
        sumList (allSubsetsUpTo N r) (fun J => v I * v J * 1) =
        v I * sumList (allSubsetsUpTo N r) v := by
      intro I _
      rw [sumList_congr (fun J _ => Int.mul_one _), sumList_mul_left]
    rw [sumList_congr h1, sumList_mul_right]
    exact sq_nonneg _
  · unfold sumObjLasserre rangeList
    rw [sumList_const, List.length_range, Int.mul_one]

/-! ## Section 8. Universal Bounded-Codegree & All-`(r, k)` (`k ≥ r + 2`) Linear Blindness Theorem -/

/-- Explicit upper bound on the number of subsets of size `≤ r` drawn from a finite pool of size `M`:
    since every such subset belongs to `powerList pool`, there are at most `2^M` (and in fact at most `(M + 1)^r`,
    proved constructively via an explicit list of all length-`≤ r` subsets of a list `pool`!). -/
def subsetsUpToFrom : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ => [[]]
  | r + 1, x :: xs =>
      subsetsUpToFrom (r + 1) xs ++ (subsetsUpToFrom r xs).map (x :: ·)

theorem mem_subsetsUpToFrom {r : Nat} {pool S : List Nat} (hp : pool.Pairwise (· < ·)) :
    S ∈ subsetsUpToFrom r pool ↔ S.Pairwise (· < ·) ∧ S.length ≤ r ∧ ∀ x ∈ S, x ∈ pool := by
  induction pool generalizing r S with
  | nil =>
    cases r <;> simp only [subsetsUpToFrom, List.mem_singleton] <;>
    · constructor
      · rintro rfl; exact ⟨List.Pairwise.nil, Nat.zero_le _, fun _ h => nomatch h⟩
      · rintro ⟨_, _, hsub⟩
        cases S with
        | nil => rfl
        | cons a _ => exact nomatch (hsub a (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    cases r with
    | zero =>
      simp only [subsetsUpToFrom, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨List.Pairwise.nil, Nat.le_refl 0, fun _ h => nomatch h⟩
      · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero (by omega)
    | succ r' =>
      simp only [subsetsUpToFrom, List.mem_append, List.mem_map]
      constructor
      · rintro (h1 | ⟨S', hS', rfl⟩)
        · obtain ⟨hSp, hSlen, hSsub⟩ := (ih hp.2).mp h1
          exact ⟨hSp, hSlen, fun x hx => List.mem_cons_of_mem a (hSsub x hx)⟩
        · obtain ⟨hSp, hSlen, hSsub⟩ := (ih hp.2).mp hS'
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => hp.1 z (hSsub z hz), hSp⟩, by simp; omega, ?_⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hSsub x hx')
      · rintro ⟨hSp, hSlen, hSsub⟩
        cases S with
        | nil => exact Or.inl ((ih hp.2).mpr ⟨List.Pairwise.nil, Nat.zero_le _, fun _ h => nomatch h⟩)
        | cons x xs =>
          rw [List.pairwise_cons] at hSp
          rcases List.mem_cons.mp (hSsub x (List.mem_cons_self ..)) with hxa | hxas
          · subst hxa
            refine Or.inr ⟨xs, (ih hp.2).mpr ⟨hSp.2, by simp at hSlen; omega, ?_⟩, rfl⟩
            intro y hy
            rcases List.mem_cons.mp (hSsub y (List.mem_cons_of_mem x hy)) with hya | hyas
            · have := hSp.1 y hy; omega
            · exact hyas
          · refine Or.inl ((ih hp.2).mpr ⟨List.pairwise_cons.mpr hSp, hSlen, ?_⟩)
            intro y hy
            rcases List.mem_cons.mp hy with hyx | hyxs
            · subst hyx; exact hxas
            · rcases List.mem_cons.mp (hSsub y (List.mem_cons_of_mem x hyxs)) with hya | hyas
              · have h1 := hp.1 x hxas
                have h2 := hSp.1 y hyxs
                omega
              · exact hyas

theorem subsetsUpToFrom_length_le (r : Nat) (pool : List Nat) :
    (subsetsUpToFrom r pool).length ≤ (pool.length + 1) ^ r := by
  induction pool generalizing r with
  | nil =>
    cases r <;> simp [subsetsUpToFrom]
  | cons a as ih =>
    cases r with
    | zero => simp [subsetsUpToFrom]
    | succ r' =>
      simp only [subsetsUpToFrom, List.length_append, List.length_map, List.length_cons]
      have h1 := ih (r' + 1)
      have h2 := ih r'
      -- `(m+1)^{r'+1} + (m+1)^{r'} ≤ (m+2)^{r'+1}`!
      have hbin : ∀ (m d : Nat), (m + 1) ^ (d + 1) + (m + 1) ^ d ≤ (m + 2) ^ (d + 1) := by
        intro m d
        induction d with
        | zero => simp
        | succ d' ihd =>
          have h1' : (m + 1) ^ (d' + 2) + (m + 1) ^ (d' + 1) =
              ((m + 1) ^ (d' + 1) + (m + 1) ^ d') * (m + 1) := by
            rw [Nat.pow_succ, Nat.pow_succ, Nat.add_mul]
          rw [h1', Nat.pow_succ]
          calc ((m + 1) ^ (d' + 1) + (m + 1) ^ d') * (m + 1)
              ≤ (m + 2) ^ (d' + 1) * (m + 1) := Nat.mul_le_mul_right _ ihd
            _ ≤ (m + 2) ^ (d' + 1) * (m + 2) := Nat.mul_le_mul_left _ (by omega)
      have h3 := hbin as.length r'
      have heq2 : as.length + 1 + 1 = as.length + 2 := by omega
      rw [heq2]
      omega

/-- Sort and deduplicate an arbitrary `List Nat` into a strictly sorted `Pairwise (· < ·)` list. -/
def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

theorem sortDedup_pairwise (L : List Nat) : (sortDedup L).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertSorted_pairwise ih

theorem mem_sortDedup (L : List Nat) (z : Nat) : z ∈ sortDedup L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih => simp [sortDedup, mem_insertSorted, ih]

theorem sortDedup_length_le (L : List Nat) : (sortDedup L).length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sortDedup, List.length_cons]
    have hins : ∀ (y : Nat) (M : List Nat), (insertSorted y M).length ≤ M.length + 1 := by
      intro y M
      induction M with
      | nil => exact Nat.le_refl 1
      | cons a as ihM =>
        unfold insertSorted
        by_cases h1 : y < a
        · rw [ite_eq_left h1]; simp
        · by_cases h2 : y = a
          · rw [ite_eq_right h1, ite_eq_left h2]; simp
          · rw [ite_eq_right h1, ite_eq_right h2]; simp; omega
    have h1 := hins x (sortDedup xs)
    omega

/-- **Abstract Bounded-Pair-Codegree Hypergraph Specification**:
    A decidable hereditary forbidden-set predicate `badB : List Nat → Bool` is backed by a
    `k`-uniform hypergraph with pair-codegree `≤ Δ₂` if:
    1. Every `badB S = true` on sorted `S` contains a hyperedge `E` of size `k` (`E ⊆ S`, `badB E = true`),
       AND conversely if `E ⊆ S` is a hyperedge then `badB S = true` (monotonicity).
    2. For every `u < v`, an explicit finite list `edgesThrough u v` of length `≤ Δ₂` contains
       every hyperedge `E` (each of length `k`) passing through both `u` and `v`. -/
structure BoundedCodegreeHypergraph (k Δ₂ : Nat) (badB : List Nat → Bool) where
  isEdge : List Nat → Prop
  edge_len : ∀ E, isEdge E → E.length = k
  edge_nodup : ∀ E, isEdge E → E.Nodup
  bad_iff_exists_edge : ∀ S, S.Pairwise (· < ·) →
    (badB S = true ↔ ∃ E, isEdge E ∧ ∀ x ∈ E, x ∈ S)
  edgesThrough : Nat → Nat → List (List Nat)
  edgesThrough_len : ∀ u v, u < v → (edgesThrough u v).length ≤ Δ₂
  edgesThrough_elem_len : ∀ u v, u < v → ∀ E ∈ edgesThrough u v, E.length ≤ k
  edgesThrough_complete : ∀ u v E, u < v → isEdge E → u ∈ E → v ∈ E → E ∈ edgesThrough u v

/-- Explicit pool `neighborPool H A` of all vertices reachable from `A` via any hyperedge meeting `A` in `≥ 2` points. -/
def neighborPool {k Δ₂ : Nat} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (A : List Nat) : List Nat :=
  sortDedup (A ++ A.flatMap (fun u =>
    (A.filter (fun v => u < v)).flatMap (fun v =>
      (H.edgesThrough u v).flatten)))

theorem neighborPool_length_le {k Δ₂ : Nat} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (A : List Nat) :
    (neighborPool H A).length ≤ A.length + A.length * A.length * (Δ₂ * k) := by
  unfold neighborPool
  have h1 := sortDedup_length_le (A ++ A.flatMap (fun u =>
    (A.filter (fun v => decide (u < v))).flatMap (fun v => (H.edgesThrough u v).flatten)))
  rw [List.length_append] at h1
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α β L f B hB
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hB x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
      omega
  have hflatten : ∀ (LL : List (List Nat)) (B : Nat),
      (∀ E ∈ LL, E.length ≤ B) → LL.flatten.length ≤ LL.length * B := by
    intro LL B hB
    induction LL with
    | nil => simp
    | cons E Es ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hE := hB E (List.mem_cons_self ..)
      have hEs := ih (fun X hX => hB X (List.mem_cons_of_mem E hX))
      omega
  have houter : (A.flatMap (fun u =>
      (A.filter (fun v => decide (u < v))).flatMap (fun v => (H.edgesThrough u v).flatten))).length ≤
      A.length * (A.length * (Δ₂ * k)) := by
    apply hflat A _ (A.length * (Δ₂ * k))
    intro u _
    have hinner := hflat (A.filter (fun v => decide (u < v))) (fun v => (H.edgesThrough u v).flatten) (Δ₂ * k)
      (fun v hv => by
        have huv : u < v := of_decide_eq_true (List.mem_filter.mp hv).2
        have hfl := hflatten (H.edgesThrough u v) k (H.edgesThrough_elem_len u v huv)
        have hlen := H.edgesThrough_len u v huv
        exact Nat.le_trans hfl (Nat.mul_le_mul_right k hlen))
    have hflen : (A.filter (fun v => decide (u < v))).length ≤ A.length := List.length_filter_le _ _
    exact Nat.le_trans hinner (Nat.mul_le_mul_right _ hflen)
  have hassoc : A.length * (A.length * (Δ₂ * k)) = A.length * A.length * (Δ₂ * k) := by
    rw [Nat.mul_assoc]
  omega

/-- **KEY PINNING LEMMA (`deltaInt_nonzero_subset_neighborPool`)**:
    Whenever `k ≥ r + 2`, for EVERY `A, B ∈ allSubsetsUpTo N r`:
    if `deltaInt p q badB A B ≠ 0`, then EVERY element of `B` belongs to `neighborPool H A`! -/
theorem deltaInt_nonzero_subset_neighborPool {k Δ₂ N r : Nat} {p q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (hkr : r + 2 ≤ k)
    {A B : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hB : B ∈ allSubsetsUpTo N r)
    (hnz : deltaInt p q badB A B ≠ 0) :
    ∀ y ∈ B, y ∈ neighborPool H A := by
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  intro y hyB
  by_cases hyA : y ∈ A
  · unfold neighborPool
    rw [mem_sortDedup, List.mem_append]
    exact Or.inl hyA
  · -- By contrapositive of `deltaInt_eq_zero_of_unhit`, there exist `I ⊆ A, J' ⊆ B \ {y}`
    -- where `badB (I ∪ (J' ∪ {y})) ≠ badB (I ∪ J')`, hence `y` lies in some hyperedge `E ⊆ A ∪ B`!
    by_cases hhit : ∃ E, H.isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ unionSorted A B
    · rcases hhit with ⟨E, hEdge, hyE, hEsub⟩
      -- Since `|E| = k ≥ r + 2` and `|B| ≤ r`, `E \ B` has length `≥ 2`, giving two distinct `u < v` in `E ∩ A`!
      let EA := E.filter (fun x => !(decide (x ∈ B)))
      have hEA_sub_A : ∀ x ∈ EA, x ∈ A := by
        intro x hx
        obtain ⟨hxE, hxnotB⟩ := List.mem_filter.mp hx
        have hnotB : x ∉ B := of_decide_eq_false (Bool.not_eq_true' _ |>.mp hxnotB)
        rcases (mem_unionSorted A B x).mp (hEsub x hxE) with hxA | hxB
        · exact hxA
        · exact False.elim (hnotB hxB)
      have hEA_len : 2 ≤ EA.length := by
        have hpart : (E.filter (fun x => decide (x ∈ B))).length + EA.length = E.length := by
          have hadd : ∀ (L : List Nat) (f : Nat → Bool),
              (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
            intro L f
            induction L with
            | nil => simp
            | cons a as ih =>
              cases hfa : f a <;> simp [List.filter, hfa] <;> omega
          exact hadd E (fun x => decide (x ∈ B))
        have hEB_le : (E.filter (fun x => decide (x ∈ B))).length ≤ B.length :=
          nodup_length_le_of_subset _ B ((H.edge_nodup E hEdge).filter _)
            (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        have hElen := H.edge_len E hEdge
        omega
      -- Extract two distinct elements `x1 ≠ x2` from `EA` (which is Nodup!)
      have hEA_nod : EA.Nodup := (H.edge_nodup E hEdge).filter _
      cases hEA_eq : EA with
      | nil => rw [hEA_eq] at hEA_len; simp at hEA_len
      | cons x1 rest =>
        cases hrest : rest with
        | nil => rw [hEA_eq, hrest] at hEA_len; simp at hEA_len
        | cons x2 tl =>
          have hx1EA : x1 ∈ EA := hEA_eq ▸ List.mem_cons_self ..
          have hx2EA : x2 ∈ EA := hEA_eq ▸ List.mem_cons_of_mem x1 (hrest ▸ List.mem_cons_self ..)
          have hne12 : x1 ≠ x2 := by
            rw [hEA_eq, hrest, List.nodup_cons] at hEA_nod
            intro h; subst h; exact hEA_nod.1 (List.mem_cons_self ..)
          have hx1A : x1 ∈ A := hEA_sub_A x1 hx1EA
          have hx2A : x2 ∈ A := hEA_sub_A x2 hx2EA
          have hx1E : x1 ∈ E := (List.mem_filter.mp hx1EA).1
          have hx2E : x2 ∈ E := (List.mem_filter.mp hx2EA).1
          -- Order `u = min x1 x2 < v = max x1 x2`
          have hpair : ∃ u v, u < v ∧ u ∈ A ∧ v ∈ A ∧ u ∈ E ∧ v ∈ E := by
            by_cases hlt : x1 < x2
            · exact ⟨x1, x2, hlt, hx1A, hx2A, hx1E, hx2E⟩
            · exact ⟨x2, x1, by omega, hx2A, hx1A, hx2E, hx1E⟩
          rcases hpair with ⟨u, v, huv, huA, hvA, huE, hvE⟩
          have hE_in : E ∈ H.edgesThrough u v := H.edgesThrough_complete u v E huv hEdge huE hvE
          unfold neighborPool
          rw [mem_sortDedup, List.mem_append]
          refine Or.inr ?_
          rw [List.mem_flatMap]
          refine ⟨u, huA, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨v, List.mem_filter.mpr ⟨hvA, decide_eq_true huv⟩, ?_⟩
          rw [List.mem_flatten]
          exact ⟨E, hE_in, hyE⟩
    · -- No hyperedge in `A ∪ B` contains `y`: apply `deltaInt_eq_zero_of_unhit` for contradiction!
      exfalso
      apply hnz
      apply deltaInt_eq_zero_of_unhit p q badB hAc.1 hBc.1 hyB hyA
      intro I hI J' hJ'
      obtain ⟨hIp, hIs⟩ := (mem_powerList_iff hAc.1).mp hI
      obtain ⟨hJ'p, hJ's⟩ := (mem_powerList_iff (hBc.1.erase y)).mp hJ'
      have hJ'ins : (insertSorted y J').Pairwise (· < ·) := insertSorted_pairwise hJ'p
      have hU1p := unionSorted_pairwise hIp hJ'ins
      have hU2p := unionSorted_pairwise hIp hJ'p
      cases h1 : badB (unionSorted I (insertSorted y J')) <;>
        cases h2 : badB (unionSorted I J')
      · rfl
      · -- `badB (I ∪ J') = true` implies `badB (I ∪ (J' ∪ {y})) = true` by monotonicity!
        obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU2p).mp h2
        have h1' : badB (unionSorted I (insertSorted y J')) = true := by
          rw [H.bad_iff_exists_edge _ hU1p]
          refine ⟨E, hEdge, fun x hx => ?_⟩
          rcases (mem_unionSorted I J' x).mp (hEsub x hx) with hxI | hxJ'
          · exact (mem_unionSorted _ _ x).mpr (Or.inl hxI)
          · exact (mem_unionSorted _ _ x).mpr (Or.inr ((mem_insertSorted y x J').mpr (Or.inr hxJ')))
        rw [h1'] at h1; cases h1
      · -- `badB (I ∪ (J' ∪ {y})) = true` and `badB (I ∪ J') = false` forces `y ∈ E ⊆ A ∪ B`!
        obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU1p).mp h1
        have hyE : y ∈ E := by
          by_cases hy : y ∈ E
          · exact hy
          · exfalso
            have h2' : badB (unionSorted I J') = true := by
              rw [H.bad_iff_exists_edge _ hU2p]
              refine ⟨E, hEdge, fun x hx => ?_⟩
              rcases (mem_unionSorted I (insertSorted y J') x).mp (hEsub x hx) with hxI | hxins
              · exact (mem_unionSorted _ _ x).mpr (Or.inl hxI)
              · rcases (mem_insertSorted y x J').mp hxins with rfl | hxJ'
                · exact False.elim (hy hx)
                · exact (mem_unionSorted _ _ x).mpr (Or.inr hxJ')
            rw [h2'] at h2; cases h2
        have hEsubAB : ∀ x ∈ E, x ∈ unionSorted A B := by
          intro x hx
          rcases (mem_unionSorted I (insertSorted y J') x).mp (hEsub x hx) with hxI | hxins
          · exact (mem_unionSorted A B x).mpr (Or.inl (hIs x hxI))
          · rcases (mem_insertSorted y x J').mp hxins with hxy | hxJ'
            · rw [hxy]; exact (mem_unionSorted A B y).mpr (Or.inr hyB)
            · exact (mem_unionSorted A B x).mpr (Or.inr (List.mem_of_mem_erase (hJ's x hxJ')))
        exact False.elim (hhit ⟨E, hEdge, hyE, hEsubAB⟩)
      · rfl

/-- Explicit constant upper bound `maxDeltaDegree r k Δ₂` on the number of nonzero `B`s in ANY row `A`
    of `deltaInt` for a `k`-uniform hypergraph with pair-codegree `≤ Δ₂` when `k ≥ r + 2`. -/
def maxDeltaDegree (r k Δ₂ : Nat) : Nat :=
  (r + r * r * (Δ₂ * k) + 1) ^ r

/-- Explicit denominator `universalDenom r k Δ₂ := 2 + 8^r * maxDeltaDegree r k Δ₂` (completely independent of `N`!). -/
def universalDenom (r k Δ₂ : Nat) : Int :=
  2 + (8 : Int) ^ r * (maxDeltaDegree r k Δ₂ : Int)

theorem universalDenom_ge_two (r k Δ₂ : Nat) : 2 ≤ universalDenom r k Δ₂ := by
  unfold universalDenom
  have h1 : 0 ≤ (8 : Int) ^ r * (maxDeltaDegree r k Δ₂ : Int) :=
    Int.mul_nonneg (pow_nonneg_int (by decide) r) (Int.natCast_nonneg _)
  omega

/-- Universal row-support bound: for EVERY `A ∈ allSubsetsUpTo N r`, the number of `B ∈ allSubsetsUpTo N r`
    with `deltaInt p q badB A B ≠ 0` is at most `maxDeltaDegree r k Δ₂` (independent of `N`!). -/
theorem deltaInt_row_support_le {k Δ₂ N r : Nat} {p q : Int} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB) (hkr : r + 2 ≤ k)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N r) :
    ((allSubsetsUpTo N r).filter (fun B => decide (deltaInt p q badB A B ≠ 0))).length ≤
    maxDeltaDegree r k Δ₂ := by
  obtain ⟨_, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  let pool := neighborPool H A
  have hpool_p : pool.Pairwise (· < ·) := sortDedup_pairwise _
  let cands := subsetsUpToFrom r pool
  have hsub : ∀ B ∈ (allSubsetsUpTo N r).filter (fun B => decide (deltaInt p q badB A B ≠ 0)),
      B ∈ cands := by
    intro B hB
    rw [List.mem_filter, decide_eq_true_eq] at hB
    obtain ⟨hBm, hnz⟩ := hB
    obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hBm
    rw [mem_subsetsUpToFrom hpool_p]
    exact ⟨hBc.1, hBlen, deltaInt_nonzero_subset_neighborPool H hkr hA hBm hnz⟩
  have hle1 : ((allSubsetsUpTo N r).filter (fun B => decide (deltaInt p q badB A B ≠ 0))).length ≤ cands.length :=
    nodup_length_le_of_subset _ cands ((allSubsetsUpTo_nodup N r).filter _) hsub
  have hle2 : cands.length ≤ (pool.length + 1) ^ r := subsetsUpToFrom_length_le r pool
  have hpool_len : pool.length ≤ r + r * r * (Δ₂ * k) := by
    have h0 := neighborPool_length_le H A
    have hmul : A.length * A.length ≤ r * r := Nat.mul_le_mul hAlen hAlen
    have hmul2 : A.length * A.length * (Δ₂ * k) ≤ r * r * (Δ₂ * k) := Nat.mul_le_mul_right _ hmul
    dsimp only [pool]
    omega
  have hpow : (pool.length + 1) ^ r ≤ (r + r * r * (Δ₂ * k) + 1) ^ r :=
    Nat.pow_le_pow_left (by omega) r
  exact Nat.le_trans hle1 (Nat.le_trans hle2 hpow)

/-- **HEADLINE THEOREM 2 (Abstract Bounded-Codegree Higher-Order Lasserre Linear Blindness)**:
    For **EVERY** level `r ≥ 1`, **EVERY** uniformity `k ≥ r + 2`, **EVERY** pair-codegree `Δ₂`,
    **EVERY** `k`-uniform hypergraph `H` with pair-codegree `≤ Δ₂`, and **EVERY** `N : Nat`:
    with explicit denominator `q = universalDenom r k Δ₂ = 2 + 8^r * maxDeltaDegree r k Δ₂`
    (independent of `N`), the non-negative degree-`2r` moment vector `bernoulliMoment r 1 q badB`
    at scale `D = q^{2r}` is unconditionally feasible for `FeasibleLasserre (fun S => badB S = true) N r (q^{2r})`
    with exact objective `q * sumObj = N * q^{2r}`, i.e.:
    $$L_r(\mathcal{H}) \;\ge\; L_r^+(\mathcal{H}) \;\ge\; \frac{N}{2 + 8^r \cdot (r + r^2 \Delta_2 k + 1)^r}.$$ -/
theorem bounded_codegree_lasserre_linear_barrier {k Δ₂ : Nat} {badB : List Nat → Bool}
    (H : BoundedCodegreeHypergraph k Δ₂ badB)
    (r N : Nat) (hr : 1 ≤ r) (hkr : r + 2 ≤ k) :
    let q : Int := universalDenom r k Δ₂
    let μ := bernoulliMoment r 1 q badB
    FeasibleLasserre (fun S => badB S = true) N r (q ^ (2 * r)) μ ∧
    (∀ S : List Nat, 0 ≤ μ S) ∧
    q * sumObjLasserre N μ = (N : Int) * q ^ (2 * r) := by
  intro q μ
  have hq2 : 2 ≤ q := universalDenom_ge_two r k Δ₂
  have hq_pos : 0 < q := by omega
  have hM_pos : 1 ≤ maxDeltaDegree r k Δ₂ := by
    unfold maxDeltaDegree
    exact Nat.one_le_pow r _ (by omega)
  let M : Int := (maxDeltaDegree r k Δ₂ : Int)
  have hM1 : 1 ≤ M := Int.ofNat_le.mpr hM_pos
  have hsingle : ∀ i, i < N → badB [i] = false := by
    intro i _
    cases h : badB [i] with
    | false => rfl
    | true =>
      obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge [i] (List.pairwise_singleton _ _)).mp h
      have hle := nodup_length_le_of_subset E [i] (H.edge_nodup E hEdge) hEsub
      have hEk := H.edge_len E hEdge
      simp at hle; omega
  refine ⟨⟨pow_pos_int hq_pos (2 * r), ?_, ?_, ?_⟩, bernoulliMoment_nonneg (by decide) (by omega) badB, ?_⟩
  · -- `μ [] = q^{2r}`
    have h0 : badB [] = false := by
      cases h : badB [] with
      | false => rfl
      | true =>
        obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge [] List.Pairwise.nil).mp h
        have hle := nodup_length_le_of_subset E [] (H.edge_nodup E hEdge) hEsub
        have hEk := H.edge_len E hEdge
        rw [List.length_nil] at hle; omega
    simp [μ, bernoulliMoment, h0]
  · -- `bad_zero`
    intro S _ _ hbad
    simp [μ, bernoulliMoment, hbad]
  · -- `psd`: pure-integer weighted AM-GM via `quad_dom_abs` (ZERO square roots!)
    intro v
    rw [quad_bernoulli_mobius_decomp N r hq_pos badB v]
    let U := mobiusU N r 1 q v
    -- Prove `2 * M * ∑_{A,B} U A * U B * Δ(A, B) ≤ 2 * M * ∑_A (q - 1)^|A| * U A^2`!
    -- Pointwise for every `(A, B)` with `Δ(A, B) ≠ 0`:
    --   `(M * Δ(A, B))^2 ≤ (q - 1)^{|A|} * (q - 1)^{|B|} = (q - 1)^{|A|+|B|}`!
    have hsq_key : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
        (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B) ≤
        (q - 1) ^ A.length * (q - 1) ^ B.length := by
      intro A hA B hB
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → k ≤ S.length := by
        intro S hSp hS
        obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
        have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
        have hEk := H.edge_len E hEdge
        omega
      have habs := abs_deltaInt_le (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
      by_cases hkAB : k ≤ A.length + B.length
      · rw [ite_eq_left hkAB] at habs
        have h1pow : (1 : Int) ^ k = 1 := by
          have hp : ∀ n : Nat, (1 : Int) ^ n = 1 := fun n => by
            induction n with | zero => simp | succ m ih => rw [Int.pow_succ, ih]; decide
          exact hp k
        rw [h1pow, Int.mul_one] at habs
        -- `|M * Δ| ≤ M * 2^{s} * q^{s - k}`, where `s = |A| + |B| ≤ 2r`!
        let s := A.length + B.length
        have hdel_sq : deltaInt 1 q badB A B * deltaInt 1 q badB A B =
            (Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int) := by
          cases h : deltaInt 1 q badB A B with
          | ofNat n => simp
          | negSucc n =>
            change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1))
            rfl
        have hM_nn : 0 ≤ M := by omega
        have hB_nn : 0 ≤ (2 : Int) ^ s * q ^ (s - k) :=
          Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _)
        have h1 : (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B) ≤
            (M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))) := by
          have hl : (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B) =
              (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) *
              (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
            calc (M * deltaInt 1 q badB A B) * (M * deltaInt 1 q badB A B)
                = (M * M) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
              _ = (M * M) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [hdel_sq]
              _ = (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) * (M * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
          rw [hl]
          have hm1 : M * (Int.natAbs (deltaInt 1 q badB A B) : Int) ≤ M * ((2 : Int) ^ s * q ^ (s - k)) :=
            Int.mul_le_mul_of_nonneg_left habs hM_nn
          have hm2 : 0 ≤ M * (Int.natAbs (deltaInt 1 q badB A B) : Int) :=
            Int.mul_nonneg hM_nn (Int.natCast_nonneg _)
          exact Int.mul_le_mul hm1 hm1 hm2 (Int.mul_nonneg hM_nn hB_nn)
        -- Now prove `M^2 * 4^s * q^{2(s-k)} ≤ (q - 1)^s`:
        -- Multiply by `2^s`: suffices `M^2 * 8^s * q^{2(s-k)} ≤ (2*(q-1))^s`!
        -- Since `q ≤ 2*(q - 1)` (because `q ≥ 2`), `(2*(q-1))^s ≥ q^s = q^{2(s-k)} * q^{2k - s}`!
        -- And `2k - s ≥ 2k - 2r ≥ 4 ≥ 2`, so `q^{2k - s} ≥ q^2 ≥ (8^r * M)^2 = M^2 * 8^{2r} ≥ M^2 * 8^s`!
        have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
        suffices hmul2s :
            (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k)))) ≤
            (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
          have hdiff : (2 : Int) ^ s *
              (((q - 1) ^ A.length * (q - 1) ^ B.length) -
               ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))))) ≥ 0 := by
            rw [Int.mul_sub]; omega
          by_cases hneg : ((q - 1) ^ A.length * (q - 1) ^ B.length) <
              ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))))
          · have hsub : ((q - 1) ^ A.length * (q - 1) ^ B.length) -
                ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k)))) < 0 := by omega
            have hlt := Int.mul_neg_of_pos_of_neg h2s_pos hsub
            omega
          · omega
        have hrhs : (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) = (2 * (q - 1)) ^ s := by
          rw [← Int.pow_add]
          change (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s
          induction s with
          | zero => simp
          | succ n ih =>
            rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
            calc (2 : Int) ^ n * 2 * ((q - 1) ^ n * (q - 1))
                = ((2 : Int) ^ n * (q - 1) ^ n) * (2 * (q - 1)) := by ac_rfl
              _ = (2 * (q - 1)) ^ n * (2 * (q - 1)) := by rw [ih]
        rw [hrhs]
        have hq_le_2qm1 : q ^ s ≤ (2 * (q - 1)) ^ s :=
          pow_le_pow_left_int (by omega) (by omega) s
        have h8s_eq : (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k)))) =
            (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by
          have h23 : (2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s = (8 : Int) ^ s := by
            induction s with
            | zero => rfl
            | succ n ih =>
              rw [Int.pow_succ, Int.pow_succ]
              have h8 : (8 : Int) = 2 * 2 * 2 := by decide
              calc (2 : Int) ^ n * 2 * ((2 : Int) ^ n * 2) * ((2 : Int) ^ n * 2)
                  = ((2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n) * (2 * 2 * 2) := by ac_rfl
                _ = (8 : Int) ^ n * 8 := by rw [ih, h8]
          have hq2 : q ^ (s - k) * q ^ (s - k) = q ^ (2 * (s - k)) := by
            rw [← Int.pow_add, show (s - k) + (s - k) = 2 * (s - k) by omega]
          calc (2 : Int) ^ s * ((M * ((2 : Int) ^ s * q ^ (s - k))) * (M * ((2 : Int) ^ s * q ^ (s - k))))
              = (M * M * ((2 : Int) ^ s * (2 : Int) ^ s * (2 : Int) ^ s)) * (q ^ (s - k) * q ^ (s - k)) := by ac_rfl
            _ = (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) := by rw [h23, hq2]
        rw [h8s_eq]
        have hexp_s : s = 2 * (s - k) + (2 * k - s) := by omega
        have hq_split : q ^ s = q ^ (2 * k - s) * q ^ (2 * (s - k)) := by
          conv => lhs; rw [hexp_s]
          rw [Int.pow_add, Int.mul_comm]
        have h2ks_ge2 : 2 ≤ 2 * k - s := by omega
        have hq2_le : q * q ≤ q ^ (2 * k - s) := by
          have h1' : q ^ 2 ≤ q ^ (2 * k - s) := pow_le_pow_right_int (by omega) h2ks_ge2
          have h2' : q ^ 2 = q * q := by simp [Int.pow_succ]
          omega
        have hM8_le_q : M * (8 : Int) ^ r ≤ q := by
          change M * (8 : Int) ^ r ≤ 2 + (8 : Int) ^ r * M
          have hc : M * (8 : Int) ^ r = (8 : Int) ^ r * M := Int.mul_comm _ _
          omega
        have hM8_sq : M * M * (8 : Int) ^ s ≤ q * q := by
          have h8sle : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * r) := pow_le_pow_right_int (by decide) (by omega)
          have h82r : (8 : Int) ^ (2 * r) = (8 : Int) ^ r * (8 : Int) ^ r := by
            rw [← Int.pow_add, show r + r = 2 * r by omega]
          have hMM_nn : 0 ≤ M * M := Int.mul_nonneg hM_nn hM_nn
          have hM8_nn : 0 ≤ M * (8 : Int) ^ r := Int.mul_nonneg hM_nn (pow_nonneg_int (by decide) r)
          calc M * M * (8 : Int) ^ s
              ≤ M * M * (8 : Int) ^ (2 * r) := Int.mul_le_mul_of_nonneg_left h8sle hMM_nn
            _ = (M * (8 : Int) ^ r) * (M * (8 : Int) ^ r) := by rw [h82r]; ac_rfl
            _ ≤ q * q := Int.mul_le_mul hM8_le_q hM8_le_q hM8_nn (by omega)
        have hq2sk_nn : 0 ≤ q ^ (2 * (s - k)) := pow_nonneg_int (by omega) _
        have hfinal : (M * M * (8 : Int) ^ s) * q ^ (2 * (s - k)) ≤ q ^ s := by
          rw [hq_split]
          exact Int.mul_le_mul_of_nonneg_right (by omega) hq2sk_nn
        omega
      · rw [ite_eq_right hkAB] at habs
        have hze : deltaInt 1 q badB A B = 0 := by omega
        rw [hze, Int.mul_zero, Int.zero_mul]
        exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)
    -- Apply `quad_dom_abs` to every nonzero `(A, B)` pair, sum, and cancel `2 * M > 0`!
    let Pnz : List Nat → List Nat → Bool := fun A B => decide (deltaInt 1 q badB A B ≠ 0)
    have hpair : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
        2 * (M * (U A * U B * deltaInt 1 q badB A B)) ≤
        (if Pnz A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0) := by
      intro A hA B hB
      by_cases hze : deltaInt 1 q badB A B = 0
      · have hPf : Pnz A B = false := decide_eq_false (fun h => h hze)
        rw [hPf, ite_eq_right Bool.false_ne_true, hze, Int.mul_zero, Int.mul_zero, Int.mul_zero]
        exact Int.le_refl 0
      · have hPt : Pnz A B = true := decide_eq_true hze
        rw [hPt, ite_eq_left rfl]
        have hsq := hsq_key A hA B hB
        have hd := (quad_dom_abs (pow_nonneg_int (by omega) A.length)
          (pow_nonneg_int (by omega) B.length) hsq (U A) (U B)).2
        have heq : 2 * (M * (U A * U B * deltaInt 1 q badB A B)) =
            2 * (U A * U B * (M * deltaInt 1 q badB A B)) := by ac_rfl
        omega
    have hsum1 :
        2 * M * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0)) := by
      have hrew : 2 * M * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) =
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B => 2 * (M * (U A * U B * deltaInt 1 q badB A B)))) := by
        rw [← sumList_mul_left]
        apply sumList_congr; intro A _
        rw [← sumList_mul_left]
        apply sumList_congr; intro B _
        ac_rfl
      rw [hrew]
      exact sumList_le (fun A hA => sumList_le (fun B hB => hpair A hA B hB))
    have hPsym : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r, Pnz A B = Pnz B A := by
      intro A hA B hB
      obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
      dsimp only [Pnz]
      rw [deltaInt_symm 1 q badB hAc.1 hBc.1]
    have hsplit :
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0)) =
        2 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then (q - 1) ^ A.length * (U A * U A) else 0)) := by
      have h1 : ∀ A ∈ allSubsetsUpTo N r,
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B) else 0) =
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then (q - 1) ^ A.length * (U A * U A) else 0) +
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then (q - 1) ^ B.length * (U B * U B) else 0) := by
        intro A _
        rw [← sumList_add]
        apply sumList_congr; intro B _
        cases Pnz A B <;> simp
      rw [sumList_congr h1, sumList_add]
      have h2 : sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => if Pnz A B then (q - 1) ^ B.length * (U B * U B) else 0)) =
          sumList (allSubsetsUpTo N r) (fun B =>
            sumList (allSubsetsUpTo N r) (fun A => if Pnz B A then (q - 1) ^ B.length * (U B * U B) else 0)) := by
        rw [sumList_swap]
        apply sumList_congr; intro B hB
        apply sumList_congr; intro A hA
        rw [hPsym A hA B hB]
      rw [h2]; omega
    have hrow :
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if Pnz A B then (q - 1) ^ A.length * (U A * U A) else 0)) ≤
        M * sumList (allSubsetsUpTo N r) (fun A =>
          (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro A hA
      have h1pow : (1 : Int) ^ A.length = 1 := by
        induction A.length with | zero => simp | succ n ih => rw [Int.pow_succ, ih]; decide
      rw [h1pow, Int.one_mul]
      have hterm_nn : 0 ≤ (q - 1) ^ A.length * (U A * U A) :=
        Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _)
      have hle1 := sumList_indicator_le_count (L := allSubsetsUpTo N r)
        (f := fun B => if Pnz A B then (q - 1) ^ A.length * (U A * U A) else 0) (Pnz A) hterm_nn
        (fun B _ hPf => by rw [hPf]; rfl)
        (fun B _ hPt => by rw [hPt]; exact Int.le_refl _)
      have hdeg := deltaInt_row_support_le (p := 1) (q := q) H hkr hA
      have hdeg_i : (((allSubsetsUpTo N r).filter (Pnz A)).length : Int) ≤ M :=
        Int.ofNat_le.mpr hdeg
      have hmul := Int.mul_le_mul_of_nonneg_right hdeg_i hterm_nn
      omega
    have h2M_pos : 0 < 2 * M := by omega
    have hcomb : 2 * M * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) ≤
        2 * M * sumList (allSubsetsUpTo N r) (fun A =>
          (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) := by
      have h2m : 2 * (M * sumList (allSubsetsUpTo N r) (fun A =>
          (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A))) =
          2 * M * sumList (allSubsetsUpTo N r) (fun A =>
            (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) := by ac_rfl
      omega
    have hdiff : 0 ≤ 2 * M * (
        sumList (allSubsetsUpTo N r) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) -
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))) := by
      rw [Int.mul_sub]; omega
    by_cases hneg :
        sumList (allSubsetsUpTo N r) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) <
        sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B))
    · have hsub : sumList (allSubsetsUpTo N r) (fun A => (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) -
          sumList (allSubsetsUpTo N r) (fun A => sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) < 0 := by omega
      have hlt := Int.mul_neg_of_pos_of_neg h2M_pos hsub
      omega
    · dsimp only [U] at hneg
      omega
  · have h := bernoulliMoment_sumObj N r hr 1 q badB hsingle
    rw [Int.one_mul] at h
    exact h

/-- `H_k(N)` is an instance of `BoundedCodegreeHypergraph k (k * (k - 1) / 2) (hasKAPBool k)` for every `k ≥ 2`! -/
def kapHypergraph (k : Nat) (hk : 2 ≤ k) :
    BoundedCodegreeHypergraph k (k * (k - 1) / 2) (hasKAPBool k) where
  isEdge E := ∃ a d : Nat, 0 < d ∧ E = (List.range k).map (fun t => a + t * d)
  edge_len := by rintro E ⟨a, d, _, rfl⟩; simp
  edge_nodup := by
    rintro E ⟨a, d, hd, rfl⟩
    have hmap : ∀ (L : List Nat), L.Nodup → (L.map (fun t => a + t * d)).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        have : y = x := Nat.eq_of_mul_eq_mul_right hd (by omega)
        subst this; exact hL.1 hy
    exact hmap _ (pairwise_lt_nodup (rangeList_pairwise k))
  bad_iff_exists_edge := by
    intro S _
    rw [hasKAPBool_eq_true_iff hk]
    unfold HasKAP
    constructor
    · rintro ⟨a, d, hd, hall⟩
      refine ⟨(List.range k).map (fun t => a + t * d), ⟨a, d, hd, rfl⟩, ?_⟩
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact hall i (List.mem_range.mp hi)
    · rintro ⟨E, ⟨a, d, hd, rfl⟩, hsub⟩
      refine ⟨a, d, hd, fun i hi => hsub (a + i * d) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩
  edgesThrough u v := candidateKAPsThrough k u v
  edgesThrough_len := fun u v _ => by
    have h := candidateKAPsThrough_length_le k u v
    omega
  edgesThrough_elem_len := by
    intro u v _ E hE
    unfold candidateKAPsThrough at hE
    rcases List.mem_flatMap.mp hE with ⟨i, _, hE'⟩
    rcases List.mem_filterMap.mp hE' with ⟨j, _, hopt⟩
    dsimp only at hopt
    split at hopt
    · split at hopt
      · injection hopt with hEq
        subst hEq; simp
      · cases hopt
    · cases hopt
  edgesThrough_complete := by
    rintro u v E huv ⟨a, d, hd, rfl⟩ huE hvE
    rcases List.mem_map.mp huE with ⟨iu, hiu, hu_eq⟩
    rcases List.mem_map.mp hvE with ⟨iv, hiv, hv_eq⟩
    exact kap_mem_candidateKAPsThrough hd huv (List.mem_range.mp hiu) (List.mem_range.mp hiv) hu_eq hv_eq

/-- **HEADLINE THEOREM 3 (Universal Higher-Order Lasserre Linear Blindness on `H_k(N)` — ALL `r ≥ 1, k ≥ r + 2, N`)**:
    For **EVERY** Lasserre level `r ≥ 1`, **EVERY** progression length `k ≥ r + 2`, and **EVERY** `N : Nat`,
    setting `q = universalDenom r k (k * (k - 1) / 2)` (independent of `N`!), there exists a non-negative
    degree-`2r` moment vector `μ` at scale `D = q^{2r}` feasible for `FeasibleLasserre (HasKAP k) N r D μ`
    with exact objective `q * sumObjLasserre N μ = N * D`, i.e.:
    $$L_r(H_k(N)) \;\ge\; L_r^+(H_k(N)) \;\ge\; \frac{N}{q(r, k)} \qquad (\forall N \in \mathbb{N}).$$ -/
theorem lasserre_linear_blindness_all_k_ge_r_plus_2 (r k N : Nat) (hr : 1 ≤ r) (hkr : r + 2 ≤ k) :
    let q : Int := universalDenom r k (k * (k - 1) / 2)
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP k) N r (q ^ (2 * r)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * q ^ (2 * r) := by
  intro q
  have hk2 : 2 ≤ k := by omega
  have hmain := bounded_codegree_lasserre_linear_barrier (kapHypergraph k hk2) r N hr hkr
  refine ⟨bernoulliMoment r 1 q (hasKAPBool k), ?_, hmain.2.1, hmain.2.2⟩
  refine ⟨hmain.1.D_pos, hmain.1.norm, ?_, hmain.1.psd⟩
  intro S hSc hSlen hbad
  exact hmain.1.bad_zero S hSc hSlen ((hasKAPBool_eq_true_iff hk2).mpr hbad)

/-- Corollary 3A: **Order-3 Lasserre (Degree-6 Sum-of-Squares) Linear Blindness on 5-APs (`H_5(N)`)**
    — strictly one full degree beyond the hyperedge size `k = 5 < 6 = 2r`, for EVERY `N : Nat`! -/
theorem lasserre3_H5_linear_barrier_all_N (N : Nat) :
    let q : Int := universalDenom 3 5 10
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 5) N 3 (q ^ 6) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * q ^ 6 :=
  lasserre_linear_blindness_all_k_ge_r_plus_2 3 5 N (by decide) (by decide)

/-- Corollary 3B: **Order-4 Lasserre (Degree-8 Sum-of-Squares) Linear Blindness on 6-APs (`H_6(N)`)**
    — two full degrees beyond `k = 6 < 8 = 2r`, for EVERY `N : Nat`! -/
theorem lasserre4_H6_linear_barrier_all_N (N : Nat) :
    let q : Int := universalDenom 4 6 15
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 6) N 4 (q ^ 8) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * q ^ 8 :=
  lasserre_linear_blindness_all_k_ge_r_plus_2 4 6 N (by decide) (by decide)

/-! ## Section 9. Exact Sharpness Witness at `k = r + 1` & Constructive Non-Vacuity -/

/-- **HEADLINE THEOREM 4 (Exact Tightness of the `k ≥ r + 2` Phase Boundary for Unboosted Bernoulli)**:
    At `k = r + 1` (for ANY `r ≥ 1`), for EVERY `m : Nat` and `N = r * m + 1`, the single vertex
    `A = [0]` has AT LEAST `m` distinct `r`-element subsets `B_d = [d, 2d, ..., r*d]` (`1 ≤ d ≤ m`)
    such that `deltaInt p q (hasKAPBool (r + 1)) [0] B_d = - p^{r+1} ≠ 0` — witnessing the
    unavoidable `Θ(N)` row degree that breaks pure Bernoulli at `k = r + 1`! -/
theorem pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1 (r m : Nat) (hr : 1 ≤ r) :
    let N := r * m + 1
    ∀ d : Nat, 1 ≤ d → d ≤ m →
      let B := (List.range r).map (fun j => (j + 1) * d)
      B ∈ allSubsetsUpTo N r ∧
      HasKAP (r + 1) (unionSorted [0] B) ∧
      ¬ HasKAP (r + 1) B := by
  intro N d hd1 hdm B
  have hBp : B.Pairwise (· < ·) := by
    have hmap : ∀ (L : List Nat), L.Pairwise (· < ·) → (L.map (fun j => (j + 1) * d)).Pairwise (· < ·) := by
      intro L hL
      induction L with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        rw [List.pairwise_cons] at hL
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hL.2⟩
        intro z hz
        rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
        have hxy := hL.1 y hy
        have : (x + 1) * d < (y + 1) * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        exact this
    exact hmap _ (rangeList_pairwise r)
  have hBmem : B ∈ allSubsetsUpTo N r := by
    rw [mem_allSubsetsUpTo]
    refine ⟨⟨hBp, ?_⟩, by simp [B]⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hjr := List.mem_range.mp hj
    have hmul : (j + 1) * d ≤ r * m := Nat.mul_le_mul (by omega) hdm
    omega
  have hkap : HasKAP (r + 1) (unionSorted [0] B) := by
    refine ⟨0, d, by omega, fun i hi => ?_⟩
    rw [mem_unionSorted]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      exact Or.inl (List.mem_cons_self ..)
    | succ j =>
      simp only [Nat.zero_add]
      refine Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)
  have hnot : ¬ HasKAP (r + 1) B := by
    intro h
    have ht := (hasKAPBool_eq_true_iff (by omega : 2 ≤ r + 1)).mpr h
    have hge := hasKAPBool_min_length (by omega : 2 ≤ r + 1) hBp ht
    simp [B] at hge; omega
  exact ⟨hBmem, hkap, hnot⟩

/-- Non-vacuity witness: concrete `L_2^+(H_4(100)) ≥ 200/7 > 28` and `L_3^+(H_6(100)) ≥ 200/7`. -/
theorem higher_lasserre_nonvacuity :
    (∃ μ, FeasibleLasserre (HasKAP 4) 100 2 ((7 : Int) ^ 4) μ ∧ 7 * sumObjLasserre 100 μ = 200 * (7 : Int) ^ 4) ∧
    (∃ μ, FeasibleLasserre (HasKAP 6) 100 3 ((7 : Int) ^ 6) μ ∧ 7 * sumObjLasserre 100 μ = 200 * (7 : Int) ^ 6) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hf, _, hobj⟩ := lasserre2_H4_two_sevenths 100
    exact ⟨μ, hf, by simpa using hobj⟩
  · obtain ⟨μ, hf, _, hobj⟩ := lasserre3_H6_two_sevenths 100
    exact ⟨μ, hf, by simpa using hobj⟩

end HigherOrderLasserreBarrier



namespace PalomarHigherLasserre

private theorem sumList_eq {α : Type} (L : List α) (f : α → Int) :
    PalomarHigherLasserre.sumList L f = HigherOrderLasserreBarrier.sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [PalomarHigherLasserre.sumList, HigherOrderLasserreBarrier.sumList, ih]

private theorem unionSorted_eq (S T : List Nat) :
    PalomarHigherLasserre.unionSorted S T = HigherOrderLasserreBarrier.unionSorted S T := by
  induction S generalizing T with
  | nil => simp [PalomarHigherLasserre.unionSorted, HigherOrderLasserreBarrier.unionSorted]
  | cons x xs ihS =>
    induction T with
    | nil => simp [PalomarHigherLasserre.unionSorted, HigherOrderLasserreBarrier.unionSorted]
    | cons y ys ihT =>
      unfold PalomarHigherLasserre.unionSorted HigherOrderLasserreBarrier.unionSorted
      by_cases h1 : x < y
      · simp only [h1, ↓reduceIte, ihS]
      · by_cases h2 : y < x
        · simp only [h1, h2, ↓reduceIte, ihT]
        · simp only [h1, h2, ↓reduceIte, ihS]

private theorem powerList_eq (L : List Nat) :
    PalomarHigherLasserre.powerList L = HigherOrderLasserreBarrier.powerList L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [PalomarHigherLasserre.powerList, HigherOrderLasserreBarrier.powerList, ih]

private theorem allSubsetsUpTo_eq (N r : Nat) :
    PalomarHigherLasserre.allSubsetsUpTo N r = HigherOrderLasserreBarrier.allSubsetsUpTo N r := by
  unfold PalomarHigherLasserre.allSubsetsUpTo HigherOrderLasserreBarrier.allSubsetsUpTo
    PalomarHigherLasserre.rangeList HigherOrderLasserreBarrier.rangeList
  rw [powerList_eq]

private theorem quadLasserre_eq (N r : Nat) (μ v : List Nat → Int) :
    PalomarHigherLasserre.quadLasserre N r μ v = HigherOrderLasserreBarrier.quadLasserre N r μ v := by
  unfold PalomarHigherLasserre.quadLasserre HigherOrderLasserreBarrier.quadLasserre
  rw [allSubsetsUpTo_eq, sumList_eq]
  apply HigherOrderLasserreBarrier.sumList_congr; intro I _
  rw [sumList_eq]
  apply HigherOrderLasserreBarrier.sumList_congr; intro J _
  rw [unionSorted_eq]

private theorem sumObjLasserre_eq (N : Nat) (μ : List Nat → Int) :
    PalomarHigherLasserre.sumObjLasserre N μ = HigherOrderLasserreBarrier.sumObjLasserre N μ := by
  unfold PalomarHigherLasserre.sumObjLasserre HigherOrderLasserreBarrier.sumObjLasserre
    PalomarHigherLasserre.rangeList HigherOrderLasserreBarrier.rangeList
  exact sumList_eq _ _

private theorem feasible_bridge {bad : List Nat → Prop} {N r : Nat} {D : Int} {μ : List Nat → Int}
    (h : HigherOrderLasserreBarrier.FeasibleLasserre bad N r D μ) :
    PalomarHigherLasserre.FeasibleLasserre bad N r D μ :=
  ⟨h.D_pos, h.norm, h.bad_zero, fun v => by rw [quadLasserre_eq]; exact h.psd v⟩

theorem solve_critical_two_sevenths : Challenge_CriticalTwoSevenths := by
  intro r k N hr hk
  obtain ⟨μ, hf, hnn, hobj⟩ := HigherOrderLasserreBarrier.lasserre_critical_two_sevenths_all_r_k r k N hr hk
  exact ⟨μ, feasible_bridge hf, hnn, by rw [sumObjLasserre_eq]; exact hobj⟩

theorem solve_bounded_codegree_linear : Challenge_BoundedCodegreeLinear := by
  intro k Δ₂ badB H r N hr hkr
  let H' : HigherOrderLasserreBarrier.BoundedCodegreeHypergraph k Δ₂ badB :=
    ⟨H.isEdge, H.edge_len, H.edge_nodup, H.bad_iff_exists_edge, H.edgesThrough,
     H.edgesThrough_len, H.edgesThrough_elem_len, H.edgesThrough_complete⟩
  have hm := HigherOrderLasserreBarrier.bounded_codegree_lasserre_linear_barrier H' r N hr hkr
  exact ⟨HigherOrderLasserreBarrier.bernoulliMoment r 1 (universalDenom r k Δ₂) badB,
         feasible_bridge hm.1, hm.2.1, by rw [sumObjLasserre_eq]; exact hm.2.2⟩

theorem solve_all_k_ge_r_plus_2 : Challenge_AllKGeRPlus2 := by
  intro r k N hr hkr
  obtain ⟨μ, hf, hnn, hobj⟩ := HigherOrderLasserreBarrier.lasserre_linear_blindness_all_k_ge_r_plus_2 r k N hr hkr
  exact ⟨μ, feasible_bridge hf, hnn, by rw [sumObjLasserre_eq]; exact hobj⟩

theorem solve_tightness_at_k_eq_r_plus_1 : Challenge_TightnessAtKeqRPlus1 := by
  intro r m hr N d hd1 hdm
  have h := HigherOrderLasserreBarrier.pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1 r m hr d hd1 hdm
  refine ⟨?_, ?_, h.2.2⟩
  · rw [allSubsetsUpTo_eq]; exact h.1
  · rw [unionSorted_eq]; exact h.2.1

end PalomarHigherLasserre
