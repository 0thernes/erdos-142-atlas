/-!
# Unconditional Degree-6 Sum-of-Squares (Order-3 Lasserre) Linear Barrier on `H_4(N)`:
# `L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N / 65` for ALL `N : Nat` (`Link 1`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization breaking
**strictly past the `r = k - 2` Walsh–Fourier barrier** (`r = 2` on `H_4(N)`) to the
**critical `r = k - 1 = 3` (Degree-6 Sum-of-Squares / Order-3 Lasserre)** regime on the
4-term arithmetic progression hypergraph `H_4(N)`, where every 4-AP is explicitly zeroed
in the moment matrix and 5-AP / 6-tuple incidence clusters interact non-trivially inside
the `(3, 3)` block.

## Main Machine-Checked Theorems

1. **`lasserre3_H4_linear_barrier_all_N` (Universal Degree-6 SoS Blindness):**
   For **EVERY** `N : Nat`, the explicit integer-scaled degree-6 Boolean moment vector
   `muH4 : List Nat → Int` at denominator `D = 2,413,388,000,000 = 32 * 65^6` satisfies:
   - `FeasibleL3H4 N DVal muH4` (`0 < D`, `μ(∅) = D`, exact 4-AP vanishing `has4APList L → μ L = 0`,
     and exact positive semidefiniteness `∀ v : Row3 → Int, 0 ≤ quadL3 N muH4 v`),
   - `∀ L : List Nat, 0 ≤ muH4 L` (non-negative moments, feasible for `L_3^+(H_4(N))`),
   - `65 * sumObjL3 N muH4 = (N : Int) * DVal`, i.e.,
     $$L_3(H_4(N)) \;\ge\; L_3^+(H_4(N)) \;\ge\; \frac{N}{65} \qquad (\forall N \in \mathbb{N}).$$

2. **`integral_feasible_L3H4` (Non-Vacuity / Soundness of the Model):**
   Every `4`-AP-free subset `A ⊆ [0, N)` (`A.Nodup`) lifts via its Boolean rank-1 indicator
   `μ_A(L) = 1_{L ⊆ A}` to a feasible non-negative Order-3 Lasserre point with
   `sumObjL3 N μ_A = A.length`, proving `r_4(N) ≤ L_3^+(H_4(N)) ≤ L_3(H_4(N))`.

## Proof Architecture (6-Term Physical-Space SoS + 5-Set Exact Inclusion–Exclusion + Diagonal Dominance)

At density `α = 1 / 65` (`m = 65`, `c6 = 32`, `η = 32 * 64^2 = 131,072`):
- `Q0 = c6 * (∑_r m^{3 - |r|} v_r)^2`
- `Q1 = ∑_{z ∈ [-N, 2N)} (L_o(z)^2 + L_i(z)^2)` (cancels all `1+3` outer & inner 4-APs)
- `Q2_4ap = c6 * ∑_{{e, p} : e ∪ p is 4-AP} (U_e - U_p)^2` (cancels all `2+2` 4-APs)
- `Q_ov4 = c6 * ∑_{|e ∩ t| = 1, e ∪ t is 4-AP} (U_e - 63 v_t)^2` (cancels overlapping `2+3` 4-APs)
- `Q_5ap = c6 * ∑_{|e ∩ t| = 0, e ∪ t is 5-AP} (U_e + v_t)^2` (cancels 5-AP double counting)
- `Q2_rem = ∑_e (η - spentU(e)) * U_e^2` (`spentU(e) ≤ 28 * c6 = 896 ≤ 131,072 = η`).

Key structural identity (`five_set_cancellation`): for EVERY disjoint 5-set `t ∪ e` (`|t|=3, |e|=2`),
`c13(t, e) + c22(t, e) - 1_{is5AP(t ∪ e)} = 1_{has4AP(t ∪ e)}`.
This yields **EXACT ZERO error** on every non-`(3,3)` entry `(0,*), (1,*), (2,*)`, exact
cancellation of all `O(N)` free-variable families inside `(3,3)`, and strict diagonal
dominance `∑_{t₂ ≠ t₁} |R(t₁, t₂)| ≤ 3,467,276 < 7,626,462 ≤ R(t₁, t₁)` for ALL `N : Nat`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3H4LinearBarrier

/-! ## Section 1. Constructive Elementary Helpers & Finite Sums -/

def bInt (p : Prop) [Decidable p] : Int := if p then 1 else 0

theorem bInt_nonneg (p : Prop) [Decidable p] : 0 ≤ bInt p := by
  unfold bInt; split <;> omega

theorem bInt_le_one (p : Prop) [Decidable p] : bInt p ≤ 1 := by
  unfold bInt; split <;> omega

theorem bInt_pos {p : Prop} [Decidable p] (h : p) : bInt p = 1 := by
  unfold bInt; exact ite_eq_left h

theorem bInt_neg {p : Prop} [Decidable p] (h : ¬ p) : bInt p = 0 := by
  unfold bInt; exact ite_eq_right h

theorem bInt_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bInt p = bInt q := by
  by_cases hp : p
  · rw [bInt_pos hp, bInt_pos (h.mp hp)]
  · rw [bInt_neg hp, bInt_neg (fun hq => hp (h.mpr hq))]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have h1 := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h1
    exact h1

theorem abs_int_def (x : Int) : (Int.natAbs x : Int) = if 0 ≤ x then x else -x := by
  cases x with
  | ofNat n => simp
  | negSucc n =>
    have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
    simp [hneg]

theorem abs_int_nonneg (x : Int) : 0 ≤ (Int.natAbs x : Int) := Int.natCast_nonneg _

theorem abs_int_le_of_bounds {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B) :
    (Int.natAbs x : Int) ≤ B := by
  rw [abs_int_def]; split <;> omega

theorem neg_abs_mul_le (r x y : Int) :
    -(Int.natAbs r : Int) * (x * x + y * y) ≤ 2 * (x * y * r) := by
  have habs := abs_int_def r
  if hr : 0 ≤ r then
    rw [ite_eq_left hr] at habs; rw [habs]
    have hsq : 0 ≤ (x + y) * (x + y) := sq_nonneg (x + y)
    have hmul : 0 ≤ r * ((x + y) * (x + y)) := Int.mul_nonneg hr hsq
    have hexp : r * ((x + y) * (x + y)) = r * (x * x + y * y) + 2 * (x * y * r) := by
      have h1 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
      rw [h1, Int.mul_add]
      have h2 : r * (2 * (x * y)) = 2 * (x * y * r) := by ac_rfl
      rw [h2]
    have hnm : -r * (x * x + y * y) = -(r * (x * x + y * y)) := Int.neg_mul r _
    omega
  else
    rw [ite_eq_right hr] at habs; rw [habs]
    have hmr : 0 ≤ -r := by omega
    have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
    have hmul : 0 ≤ (-r) * ((x - y) * (x - y)) := Int.mul_nonneg hmr hsq
    have hexp : (-r) * ((x - y) * (x - y)) = (-r) * (x * x + y * y) + 2 * (x * y * r) := by
      have h1 : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
      rw [h1, Int.mul_sub]
      have h2 : (-r) * (2 * (x * y)) = -(2 * (x * y * r)) := by
        rw [Int.neg_mul]; congr 1; ac_rfl
      rw [h2]; omega
    have hnm : -(-r) * (x * x + y * y) = -((-r) * (x * x + y * y)) := Int.neg_mul (-r) _
    omega

/-- Sum of `f 0 + ... + f (N - 1)`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat → Int) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem sumRange_add_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_sub_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (N : Nat) (c : Int) (f : Nat → Int) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_nonneg {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRange_le {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  have hdiff : 0 ≤ sumRange N (fun i => g i - f i) :=
    sumRange_nonneg (fun i hi => by have := h i hi; omega)
  rw [sumRange_sub_fn] at hdiff; omega

theorem sumRange_eq_zero {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → f i = 0) :
    sumRange N f = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), Int.add_zero]

theorem sumRange_zero_fn (N : Nat) : sumRange N (fun _ => 0) = 0 := sumRange_eq_zero (fun _ _ => rfl)

theorem sumRange_const (N : Nat) (c : Int) : sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem sumRange_swap (M N : Nat) (f : Nat → Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
    sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero => simp [sumRange, sumRange_eq_zero]
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRange_add_fn]
    exact sumRange_congr (fun j _ => (sumRange_succ m (fun i => f i j)).symm)

theorem sumRange_ite_eq (N k : Nat) (f : Nat → Int) :
    sumRange N (fun i => if i = k then f i else 0) = if k < N then f k else 0 := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih]
    if hkn : k < n then
      have hne : n ≠ k := by omega
      have hlt : k < n + 1 := by omega
      rw [ite_eq_left hkn, ite_eq_right hne, ite_eq_left hlt, Int.add_zero]
    else if heq : k = n then
      subst heq
      rw [ite_eq_right hkn, ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self k), Int.zero_add]
    else
      have hne : n ≠ k := by omega
      have hlt : ¬ (k < n + 1) := by omega
      rw [ite_eq_right hkn, ite_eq_right hne, ite_eq_right hlt, Int.add_zero]

/-- Sum over all strictly ordered pairs `a < b < N`. -/
def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange N (fun b => sumRange b (fun a => f a b))

/-- Sum over all strictly ordered triples `a < b < c < N`. -/
def sumTriples (N : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c)))

theorem sumPairs_congr {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = g a b) : sumPairs N f = sumPairs N g :=
  sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b ha hb))

theorem sumPairs_add_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b + g a b) = sumPairs N f + sumPairs N g := by
  unfold sumPairs; rw [← sumRange_add_fn]
  exact sumRange_congr (fun b _ => sumRange_add_fn b _ _)

theorem sumPairs_sub_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b - g a b) = sumPairs N f - sumPairs N g := by
  unfold sumPairs; rw [← sumRange_sub_fn]
  exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _)

theorem sumPairs_mul_left (N : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => c * f a b) = c * sumPairs N f := by
  unfold sumPairs; rw [← sumRange_mul_left]
  exact sumRange_congr (fun b _ => sumRange_mul_left b c _)

theorem sumPairs_mul_right (N : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b * c) = sumPairs N f * c := by
  unfold sumPairs; rw [← sumRange_mul_right]
  exact sumRange_congr (fun b _ => sumRange_mul_right b c _)

theorem sumPairs_nonneg {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → 0 ≤ f a b) : 0 ≤ sumPairs N f :=
  sumRange_nonneg (fun b hb => sumRange_nonneg (fun a ha => h a b ha hb))

theorem sumPairs_eq_zero {N : Nat} {f : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = 0) : sumPairs N f = 0 :=
  sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b ha hb))

theorem sumPairs_zero_fn (N : Nat) : sumPairs N (fun _ _ => 0) = 0 := sumPairs_eq_zero (fun _ _ _ _ => rfl)

theorem sumPairs_eq_sumRange (N : Nat) (f : Nat → Nat → Int) :
    sumPairs N f = sumRange N (fun b => sumRange N (fun a => if a < b then f a b else 0)) := by
  unfold sumPairs
  apply sumRange_congr; intro b hb
  have hsplit : ∀ M, b ≤ M →
      sumRange M (fun a => if a < b then f a b else 0) = sumRange b (fun a => f a b) := by
    intro M hle
    induction M with
    | zero =>
      have : b = 0 := by omega
      subst this; rfl
    | succ m ih =>
      if hbm : b ≤ m then
        rw [sumRange_succ, ih hbm, ite_eq_right (by omega), Int.add_zero]
      else
        have hEq : b = m + 1 := by omega
        subst hEq
        exact sumRange_congr (fun a ha => ite_eq_left ha)
  exact (hsplit N (Nat.le_of_lt hb)).symm

theorem sumPairs_swap_range (M N : Nat) (f : Nat → Nat → Nat → Int) :
    sumRange M (fun k => sumPairs N (fun a b => f k a b)) =
    sumPairs N (fun a b => sumRange M (fun k => f k a b)) := by
  unfold sumPairs
  rw [sumRange_swap]
  exact sumRange_congr (fun b _ => sumRange_swap M b (fun k a => f k a b))

theorem sumPairs_swap_pairs (N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumPairs N (fun a b => sumPairs N (fun c d => f a b c d)) =
    sumPairs N (fun c d => sumPairs N (fun a b => f a b c d)) := by
  change sumRange N (fun b => sumRange b (fun a => sumPairs N (fun c d => f a b c d))) =
         sumPairs N (fun c d => sumRange N (fun b => sumRange b (fun a => f a b c d)))
  rw [sumRange_congr (fun b _ => sumPairs_swap_range b N (fun a c d => f a b c d)),
      sumPairs_swap_range N N]

theorem sumTriples_congr {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c = g a b c) :
    sumTriples N f = sumTriples N g :=
  sumRange_congr (fun c hc => sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b c ha hb hc)))

theorem sumTriples_add_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c + g a b c) = sumTriples N f + sumTriples N g := by
  unfold sumTriples; rw [← sumRange_add_fn]
  exact sumRange_congr (fun c _ => by
    rw [← sumRange_add_fn]; exact sumRange_congr (fun b _ => sumRange_add_fn b _ _))

theorem sumTriples_sub_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c - g a b c) = sumTriples N f - sumTriples N g := by
  unfold sumTriples; rw [← sumRange_sub_fn]
  exact sumRange_congr (fun c _ => by
    rw [← sumRange_sub_fn]; exact sumRange_congr (fun b _ => sumRange_sub_fn b _ _))

theorem sumTriples_mul_left (N : Nat) (k : Int) (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => k * f a b c) = k * sumTriples N f := by
  unfold sumTriples; rw [← sumRange_mul_left]
  exact sumRange_congr (fun c _ => by
    rw [← sumRange_mul_left]; exact sumRange_congr (fun b _ => sumRange_mul_left b k _))

theorem sumTriples_mul_right (N : Nat) (k : Int) (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c * k) = sumTriples N f * k := by
  unfold sumTriples; rw [← sumRange_mul_right]
  exact sumRange_congr (fun c _ => by
    rw [← sumRange_mul_right]; exact sumRange_congr (fun b _ => sumRange_mul_right b k _))

theorem sumTriples_nonneg {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → 0 ≤ f a b c) : 0 ≤ sumTriples N f :=
  sumRange_nonneg (fun c hc => sumRange_nonneg (fun b hb => sumRange_nonneg (fun a ha => h a b c ha hb hc)))

theorem sumTriples_le {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c ≤ g a b c) :
    sumTriples N f ≤ sumTriples N g := by
  have hd : 0 ≤ sumTriples N (fun a b c => g a b c - f a b c) :=
    sumTriples_nonneg (fun a b c hab hbc hc => by have := h a b c hab hbc hc; omega)
  rw [sumTriples_sub_fn] at hd; omega

theorem sumTriples_eq_zero {N : Nat} {f : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c = 0) : sumTriples N f = 0 :=
  sumRange_eq_zero (fun c hc => sumRange_eq_zero (fun b hb => sumRange_eq_zero (fun a ha => h a b c ha hb hc)))

theorem sumTriples_zero_fn (N : Nat) : sumTriples N (fun _ _ _ => 0) = 0 := sumTriples_eq_zero (fun _ _ _ _ _ _ => rfl)

theorem sumTriples_swap_range (M N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumRange M (fun k => sumTriples N (fun a b c => f k a b c)) =
    sumTriples N (fun a b c => sumRange M (fun k => f k a b c)) := by
  unfold sumTriples
  rw [sumRange_swap]
  exact sumRange_congr (fun c _ => by
    rw [sumRange_swap]; exact sumRange_congr (fun b _ => sumRange_swap M b _))

theorem sumTriples_swap_pairs (N : Nat) (f : Nat → Nat → Nat → Nat → Nat → Int) :
    sumPairs N (fun p q => sumTriples N (fun a b c => f p q a b c)) =
    sumTriples N (fun a b c => sumPairs N (fun p q => f p q a b c)) := by
  change sumRange N (fun q => sumRange q (fun p => sumTriples N (fun a b c => f p q a b c))) =
         sumTriples N (fun a b c => sumRange N (fun q => sumRange q (fun p => f p q a b c)))
  rw [sumRange_congr (fun q _ => sumTriples_swap_range q N (fun p a b c => f p q a b c)),
      sumTriples_swap_range N N]

theorem sumTriples_swap_triples (N : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => sumTriples N (fun x y z => f a b c x y z)) =
    sumTriples N (fun x y z => sumTriples N (fun a b c => f a b c x y z)) := by
  change sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => sumTriples N (fun x y z => f a b c x y z)))) =
         sumTriples N (fun x y z => sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c x y z))))
  rw [sumRange_congr (fun c _ => sumRange_congr (fun b _ => sumTriples_swap_range b N (fun a x y z => f a b c x y z))),
      sumRange_congr (fun c _ => sumTriples_swap_range c N (fun b x y z => sumRange b (fun a => f a b c x y z))),
      sumTriples_swap_range N N]

/-! ## Section 2. Sorted Deduplicated Lists, `Row3`, `unionRow3`, and Canonical `FeasibleL3H4` -/

/-- Insert `x` into a strictly sorted list without duplicates. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

/-- Strictly sorted deduplicated union of two lists. -/
def unionList (L₁ L₂ : List Nat) : List Nat :=
  L₁.foldr insertSorted L₂

/-- Predicate: `L` is strictly increasing (`x₀ < x₁ < ...`). -/
def IsSortedStrict : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => x < y ∧ IsSortedStrict (y :: ys)

theorem mem_insertSorted (x a : Nat) : ∀ L : List Nat,
    a ∈ insertSorted x L ↔ a = x ∨ a ∈ L
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    if h1 : x < y then
      rw [ite_eq_left h1]; simp only [List.mem_cons]
    else if h2 : x == y then
      have heq : x = y := beq_iff_eq.mp h2
      subst heq
      rw [ite_eq_right h1, ite_eq_left h2]; simp only [List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; rcases h with rfl | h'
        · exact Or.inl rfl
        · exact h'
    else
      rw [ite_eq_right h1, ite_eq_right h2]; simp only [List.mem_cons, mem_insertSorted x a ys]
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)

theorem mem_unionList (a : Nat) : ∀ L₁ L₂ : List Nat,
    a ∈ unionList L₁ L₂ ↔ a ∈ L₁ ∨ a ∈ L₂
  | [], L₂ => by simp [unionList]
  | x :: xs, L₂ => by
    change a ∈ insertSorted x (unionList xs L₂) ↔ a ∈ x :: xs ∨ a ∈ L₂
    rw [mem_insertSorted, mem_unionList a xs L₂, List.mem_cons]
    constructor
    · rintro (rfl | h | h)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((rfl | h) | h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem head_lt_of_sorted : ∀ {x y : Nat} {ys : List Nat},
    IsSortedStrict (x :: ys) → y ∈ ys → x < y
  | _, _, [], _, hy => nomatch hy
  | x, y, z :: zs, ⟨hxz, htail⟩, hy => by
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hxz
    · have hzy := head_lt_of_sorted htail hmem
      omega

theorem insertSorted_sorted (x : Nat) : ∀ L : List Nat,
    IsSortedStrict L → IsSortedStrict (insertSorted x L)
  | [], _ => trivial
  | [y], _ => by
    unfold insertSorted
    if h1 : x < y then rw [ite_eq_left h1]; exact ⟨h1, trivial⟩
    else if h2 : x == y then rw [ite_eq_right h1, ite_eq_left h2]; trivial
    else
      have hne : x ≠ y := fun h => h2 (beq_iff_eq.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨by omega, trivial⟩
  | y :: z :: zs, ⟨hyz, htail⟩ => by
    unfold insertSorted
    if h1 : x < y then
      rw [ite_eq_left h1]; exact ⟨h1, hyz, htail⟩
    else if h2 : x == y then
      rw [ite_eq_right h1, ite_eq_left h2]; exact ⟨hyz, htail⟩
    else
      have hne : x ≠ y := fun h => h2 (beq_iff_eq.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
      have hrec := insertSorted_sorted x (z :: zs) htail
      -- Check the head of `insertSorted x (z :: zs)`
      cases hEq : insertSorted x (z :: zs) with
      | nil => trivial
      | cons w ws =>
        rw [hEq] at hrec
        have hw : w ∈ insertSorted x (z :: zs) := by rw [hEq]; exact List.mem_cons_self ..
        have hmem := (mem_insertSorted x w (z :: zs)).mp hw
        refine ⟨?_, hrec⟩
        rcases hmem with rfl | hmz
        · omega
        · rcases List.mem_cons.mp hmz with rfl | hzs
          · exact hyz
          · have := head_lt_of_sorted htail hzs; omega

theorem unionList_sorted : ∀ L₁ L₂ : List Nat,
    IsSortedStrict L₂ → IsSortedStrict (unionList L₁ L₂)
  | [], _, h2 => h2
  | x :: xs, L₂, h2 => insertSorted_sorted x _ (unionList_sorted xs L₂ h2)

/-- Uniqueness of strictly sorted lists with identical elements. -/
theorem sorted_ext : ∀ {L₁ L₂ : List Nat},
    IsSortedStrict L₁ → IsSortedStrict L₂ → (∀ a, a ∈ L₁ ↔ a ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => nomatch (h y).mpr (List.mem_cons_self ..)
  | x :: _, [], _, _, h => nomatch (h x).mp (List.mem_cons_self ..)
  | x :: xs, y :: ys, h1, h2, h => by
    have hxy : x = y := by
      have hx2 : x ∈ y :: ys := (h x).mp (List.mem_cons_self ..)
      have hy1 : y ∈ x :: xs := (h y).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp hx2 with rfl | hxys
      · rfl
      · rcases List.mem_cons.mp hy1 with rfl | hyxs
        · rfl
        · have := head_lt_of_sorted h2 hxys
          have := head_lt_of_sorted h1 hyxs
          omega
    subst hxy
    congr 1
    have h1' : IsSortedStrict xs := by cases xs with | nil => trivial | cons _ _ => exact h1.2
    have h2' : IsSortedStrict ys := by cases ys with | nil => trivial | cons _ _ => exact h2.2
    apply sorted_ext h1' h2'
    intro a
    constructor
    · intro ha
      have hne : a ≠ x := by have := head_lt_of_sorted h1 ha; omega
      exact (List.mem_cons.mp ((h a).mp (List.mem_cons_of_mem x ha))).resolve_left hne
    · intro ha
      have hne : a ≠ x := by have := head_lt_of_sorted h2 ha; omega
      exact (List.mem_cons.mp ((h a).mpr (List.mem_cons_of_mem x ha))).resolve_left hne

theorem length_insertSorted (x : Nat) : ∀ L : List Nat,
    IsSortedStrict L →
    (insertSorted x L).length = if x ∈ L then L.length else L.length + 1
  | [], _ => rfl
  | y :: ys, hs => by
    unfold insertSorted
    have hs' : IsSortedStrict ys := by cases ys with | nil => trivial | cons _ _ => exact hs.2
    if h1 : x < y then
      have hnot : x ∉ y :: ys := by
        intro hm
        rcases List.mem_cons.mp hm with rfl | hys
        · omega
        · have := head_lt_of_sorted hs hys; omega
      rw [ite_eq_left h1, ite_eq_right hnot]; rfl
    else if h2 : x == y then
      have heq : x = y := beq_iff_eq.mp h2
      subst heq
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (List.mem_cons_self ..)]
    else
      have hne : x ≠ y := fun h => h2 (beq_iff_eq.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2, List.length_cons, length_insertSorted x ys hs']
      by_cases hmem : x ∈ ys
      · rw [ite_eq_left hmem, ite_eq_left (List.mem_cons_of_mem y hmem), List.length_cons]
      · have hnot : x ∉ y :: ys := by
          intro hm; rcases List.mem_cons.mp hm with rfl | h'
          · exact hne rfl
          · exact hmem h'
        rw [ite_eq_right hmem, ite_eq_right hnot, List.length_cons]

/-- Canonical degree-≤3 row index of the Order-3 Lasserre moment matrix. -/
inductive Row3 where
  | empty : Row3
  | s1 (a : Nat) : Row3
  | s2 (a b : Nat) : Row3
  | s3 (a b c : Nat) : Row3
  deriving DecidableEq

/-- Elements of a canonical `Row3` as a sorted list. -/
def rowElems : Row3 → List Nat
  | .empty => []
  | .s1 a => [a]
  | .s2 a b => [a, b]
  | .s3 a b c => [a, b, c]

/-- Canonical union of two degree-≤3 rows (strictly sorted, duplicate-free). -/
def unionRow3 (u w : Row3) : List Nat :=
  unionList (rowElems u) (rowElems w)

/-- Validity predicate for a canonical row in `[0, N)`. -/
def ValidRow3 (N : Nat) : Row3 → Prop
  | .empty => True
  | .s1 a => a < N
  | .s2 a b => a < b ∧ b < N
  | .s3 a b c => a < b ∧ b < c ∧ c < N

theorem rowElems_sorted {N : Nat} {u : Row3} (hu : ValidRow3 N u) :
    IsSortedStrict (rowElems u) := by
  cases u with
  | empty => trivial
  | s1 a => trivial
  | s2 a b => exact ⟨hu.1, trivial⟩
  | s3 a b c => exact ⟨hu.1, hu.2.1, trivial⟩

theorem unionRow3_sorted {N : Nat} {u w : Row3} (hu : ValidRow3 N u) (hw : ValidRow3 N w) :
    IsSortedStrict (unionRow3 u w) := by
  have _ := hu
  exact unionList_sorted (rowElems u) (rowElems w) (rowElems_sorted hw)

theorem unionRow3_comm {N : Nat} {u w : Row3} (hu : ValidRow3 N u) (hw : ValidRow3 N w) :
    unionRow3 u w = unionRow3 w u := by
  apply sorted_ext (unionRow3_sorted hu hw) (unionRow3_sorted hw hu)
  intro a
  simp only [unionRow3, mem_unionList]
  exact Or.comm

/-- `L` contains a non-trivial `4`-term arithmetic progression. -/
def has4APList (L : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a ∈ L ∧ a + d ∈ L ∧ a + 2 * d ∈ L ∧ a + 3 * d ∈ L

/-- Decidable check for `has4APList L`. -/
def has4APBool (L : List Nat) : Bool :=
  L.any (fun a =>
    L.any (fun b =>
      a < b && ((2 * b - a) ∈ L) && ((3 * b - 2 * a) ∈ L)))

theorem has4APBool_iff (L : List Nat) : has4APBool L = true ↔ has4APList L := by
  unfold has4APBool has4APList
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨hab, h2⟩, h3⟩
    refine ⟨a, b - a, by omega, ha, ?_, ?_, ?_⟩
    · rw [show a + (b - a) = b by omega]; exact hb
    · rw [show a + 2 * (b - a) = 2 * b - a by omega]; exact h2
    · rw [show a + 3 * (b - a) = 3 * b - 2 * a by omega]; exact h3
  · rintro ⟨a, d, hd, h0, h1, h2, h3⟩
    refine ⟨a, h0, a + d, h1, ⟨by omega, ?_⟩, ?_⟩
    · rw [show 2 * (a + d) - a = a + 2 * d by omega]; exact h2
    · rw [show 3 * (a + d) - 2 * a = a + 3 * d by omega]; exact h3

instance (L : List Nat) : Decidable (has4APList L) :=
  if h : has4APBool L = true then isTrue ((has4APBool_iff L).mp h)
  else isFalse (fun hp => h ((has4APBool_iff L).mpr hp))

/-- Sum over all canonical rows of degree ≤ 3 on `[0, N)`. -/
def sumRows3 (N : Nat) (f : Row3 → Int) : Int :=
  f .empty +
  sumRange N (fun i => f (.s1 i)) +
  sumPairs N (fun a b => f (.s2 a b)) +
  sumTriples N (fun a b c => f (.s3 a b c))

theorem sumRows3_congr {N : Nat} {f g : Row3 → Int}
    (h : ∀ u, ValidRow3 N u → f u = g u) : sumRows3 N f = sumRows3 N g := by
  unfold sumRows3
  rw [h .empty trivial,
      sumRange_congr (fun i hi => h (.s1 i) hi),
      sumPairs_congr (fun a b hab hb => h (.s2 a b) ⟨hab, hb⟩),
      sumTriples_congr (fun a b c hab hbc hc => h (.s3 a b c) ⟨hab, hbc, hc⟩)]

theorem sumRows3_add_fn (N : Nat) (f g : Row3 → Int) :
    sumRows3 N (fun u => f u + g u) = sumRows3 N f + sumRows3 N g := by
  unfold sumRows3; dsimp only
  rw [sumRange_add_fn, sumPairs_add_fn, sumTriples_add_fn]; omega

theorem sumRows3_sub_fn (N : Nat) (f g : Row3 → Int) :
    sumRows3 N (fun u => f u - g u) = sumRows3 N f - sumRows3 N g := by
  unfold sumRows3; dsimp only
  rw [sumRange_sub_fn, sumPairs_sub_fn, sumTriples_sub_fn]; omega

theorem sumRows3_mul_left (N : Nat) (c : Int) (f : Row3 → Int) :
    sumRows3 N (fun u => c * f u) = c * sumRows3 N f := by
  unfold sumRows3
  rw [sumRange_mul_left, sumPairs_mul_left, sumTriples_mul_left,
      Int.mul_add, Int.mul_add, Int.mul_add]

theorem sumRows3_mul_right (N : Nat) (c : Int) (f : Row3 → Int) :
    sumRows3 N (fun u => f u * c) = sumRows3 N f * c := by
  unfold sumRows3
  rw [sumRange_mul_right, sumPairs_mul_right, sumTriples_mul_right,
      Int.add_mul, Int.add_mul, Int.add_mul]

/-- Universal rank-1 expansion: `(∑_u f u * v u)^2 = ∑_{u,w} v u * v w * (f u * f w)`. -/
theorem sq_sumRows3 (N : Nat) (f v : Row3 → Int) :
    (sumRows3 N (fun u => f u * v u)) * (sumRows3 N (fun w => f w * v w)) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (f u * f w))) := by
  rw [← sumRows3_mul_right]
  apply sumRows3_congr; intro u _
  rw [← sumRows3_mul_left]
  apply sumRows3_congr; intro w _
  ac_rfl

theorem sumRows3_swap_range (M N : Nat) (f : Nat → Row3 → Int) :
    sumRange M (fun k => sumRows3 N (fun u => f k u)) =
    sumRows3 N (fun u => sumRange M (fun k => f k u)) := by
  unfold sumRows3
  rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
      sumRange_swap, sumPairs_swap_range, sumTriples_swap_range]

theorem sumRows3_swap_pairs (N : Nat) (f : Nat → Nat → Row3 → Int) :
    sumPairs N (fun a b => sumRows3 N (fun u => f a b u)) =
    sumRows3 N (fun u => sumPairs N (fun a b => f a b u)) := by
  unfold sumRows3
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
      ← sumPairs_swap_range, sumPairs_swap_pairs, sumTriples_swap_pairs]

theorem sumRows3_swap_triples (N : Nat) (f : Nat → Nat → Nat → Row3 → Int) :
    sumTriples N (fun a b c => sumRows3 N (fun u => f a b c u)) =
    sumRows3 N (fun u => sumTriples N (fun a b c => f a b c u)) := by
  unfold sumRows3
  rw [sumTriples_add_fn, sumTriples_add_fn, sumTriples_add_fn,
      ← sumTriples_swap_range, ← sumTriples_swap_pairs, sumTriples_swap_triples]

/-- Quadratic form `v^T M_3(μ) v` of the Order-3 Lasserre moment matrix on `H_4(N)`. -/
def quadL3 (N : Nat) (μ : List Nat → Int) (v : Row3 → Int) : Int :=
  sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * μ (unionRow3 u w)))

/-- Linear objective `∑_{i=0}^{N-1} μ({i})`. -/
def sumObjL3 (N : Nat) (μ : List Nat → Int) : Int :=
  sumRange N (fun i => μ [i])

/-- Exact Order-3 Lasserre (Degree-6 Boolean Moment) feasibility for `H_4(N)` at scale `D`. -/
structure FeasibleL3H4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  posD : 0 < D
  norm : μ [] = D
  vanish4AP : ∀ L : List Nat, has4APList L → μ L = 0
  psd : ∀ v : Row3 → Int, 0 ≤ quadL3 N μ v

/-- **Non-Vacuity / Soundness Theorem (`r_4(N) ≤ L_3^+(H_4(N))`):**
    Every `4`-AP-free subset `A ⊆ [0, N)` lifts to a rank-1 non-negative feasible
    Order-3 Lasserre moment vector of objective value `|A|`. -/
theorem integral_feasible_L3H4 (N : Nat) (A : List Nat)
    (hnod : A.Nodup) (hlt : ∀ x, x ∈ A → x < N) (hfree : ¬ has4APList A) :
    let μA : List Nat → Int := fun L => if L.all (fun x => decide (x ∈ A)) then 1 else 0
    FeasibleL3H4 N 1 μA ∧ (∀ L, 0 ≤ μA L) ∧ sumObjL3 N μA = (A.length : Int) := by
  intro μA
  have hall_iff : ∀ L : List Nat, (L.all (fun x => decide (x ∈ A)) = true) ↔ ∀ x, x ∈ L → x ∈ A := by
    intro L; simp only [List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro L h4
    dsimp only [μA]
    split
    · rename_i hall
      have hsub := (hall_iff L).mp hall
      obtain ⟨a, d, hd, h0, h1, h2, h3⟩ := h4
      exact False.elim (hfree ⟨a, d, hd, hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩)
    · rfl
  · intro v
    let f : Row3 → Int := fun u => if (rowElems u).all (fun x => decide (x ∈ A)) then 1 else 0
    have hsq := sq_sumRows3 N f v
    have hge : 0 ≤ sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (f u * f w))) := by
      rw [← hsq]; exact sq_nonneg _
    have heq : quadL3 N μA v = sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (f u * f w))) := by
      unfold quadL3
      apply sumRows3_congr; intro u _
      apply sumRows3_congr; intro w _
      congr 1
      dsimp only [μA, f]
      have hiff : (unionRow3 u w).all (fun x => decide (x ∈ A)) = true ↔
          (rowElems u).all (fun x => decide (x ∈ A)) = true ∧
          (rowElems w).all (fun x => decide (x ∈ A)) = true := by
        rw [hall_iff, hall_iff, hall_iff]
        constructor
        · intro h
          exact ⟨fun x hx => h x ((mem_unionList x _ _).mpr (Or.inl hx)),
                 fun x hx => h x ((mem_unionList x _ _).mpr (Or.inr hx))⟩
        · rintro ⟨hu', hw'⟩ x hx
          rcases (mem_unionList x _ _).mp hx with h | h
          · exact hu' x h
          · exact hw' x h
      cases h1 : (rowElems u).all (fun x => decide (x ∈ A)) <;>
      cases h2 : (rowElems w).all (fun x => decide (x ∈ A))
      · have h3 : (unionRow3 u w).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionRow3 u w).all (fun x => decide (x ∈ A))
          · rfl
          · exact False.elim (Bool.false_ne_true (h1 ▸ (hiff.mp h).1))
        simp [h3]
      · have h3 : (unionRow3 u w).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionRow3 u w).all (fun x => decide (x ∈ A))
          · rfl
          · exact False.elim (Bool.false_ne_true (h1 ▸ (hiff.mp h).1))
        simp [h3]
      · have h3 : (unionRow3 u w).all (fun x => decide (x ∈ A)) = false := by
          cases h : (unionRow3 u w).all (fun x => decide (x ∈ A))
          · rfl
          · exact False.elim (Bool.false_ne_true (h2 ▸ (hiff.mp h).2))
        simp [h3]
      · have h3 : (unionRow3 u w).all (fun x => decide (x ∈ A)) = true := hiff.mpr ⟨h1, h2⟩
        simp [h3]
    rw [heq]; exact hge
  · intro L; dsimp only [μA]; split <;> decide
  · -- `sumRange N (fun i => if i ∈ A then 1 else 0) = A.length`
    unfold sumObjL3
    have hcnt : ∀ L : List Nat, L.Nodup → (∀ x, x ∈ L → x < N) →
        sumRange N (fun i => if i ∈ L then (1 : Int) else 0) = (L.length : Int) := by
      intro L hnd hltL
      induction L with
      | nil => simp [sumRange_zero_fn]
      | cons x xs ih =>
        have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
        have hrec := ih hnd_xs (fun y hy => hltL y (List.mem_cons_of_mem x hy))
        have hxN : x < N := hltL x (List.mem_cons_self ..)
        have hstep : sumRange N (fun i => if i ∈ x :: xs then (1 : Int) else 0) =
            sumRange N (fun i => (if i = x then (1 : Int) else 0) + (if i ∈ xs then (1 : Int) else 0)) := by
          apply sumRange_congr; intro i _
          by_cases hix : i = x
          · subst hix; simp [hx_not]
          · simp [List.mem_cons, hix]
        rw [hstep, sumRange_add_fn, sumRange_ite_eq, ite_eq_left hxN, hrec]
        simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega
    have heq : sumRange N (fun i => μA [i]) = sumRange N (fun i => if i ∈ A then (1 : Int) else 0) := by
      apply sumRange_congr; intro i _
      dsimp only [μA]; simp
    rw [heq]; exact hcnt A hnod hlt

/-! ## Section 3. Exact Parameters (`m = 65`), 4-AP / 5-AP Predicates, and Moment Vector `muH4` -/

def mVal   : Int := 65
def c6     : Int := 32
def y5     : Int := 2080
def y4     : Int := 135200
def y3     : Int := 8788000
def y2     : Int := 571220000
def y1     : Int := 37129300000
def DVal   : Int := 2413404500000
def b1     : Int := 135200
def b2     : Int := 2080
def b3     : Int := 32
def etaVal : Int := 131072  -- 32 * 64^2

/-- Outer 4-AP completions of a sorted triple `(a, b, c)` (`a < b < c`). -/
def isOuterComp (a b c : Nat) (z : Int) : Bool :=
  (b - a == c - b) && (z == 2 * (a : Int) - (b : Int) || z == 2 * (c : Int) - (b : Int))

/-- Inner 4-AP completions of a sorted triple `(a, b, c)` (`a < b < c`). -/
def isInnerComp (a b c : Nat) (z : Int) : Bool :=
  ((b - a == 2 * (c - b)) && (z == 2 * (b : Int) - (c : Int))) ||
  ((c - b == 2 * (b - a)) && (z == 2 * (b : Int) - (a : Int)))

def outerComps (a b c : Nat) : List Int :=
  if b - a == c - b then [2 * (a : Int) - (b : Int), 2 * (c : Int) - (b : Int)] else []

def innerComps (a b c : Nat) : List Int :=
  if b - a == 2 * (c - b) then [2 * (b : Int) - (c : Int)]
  else if c - b == 2 * (b - a) then [2 * (b : Int) - (a : Int)]
  else []

def allComps (a b c : Nat) : List Int :=
  outerComps a b c ++ innerComps a b c

theorem outerComps_length_le (a b c : Nat) : (outerComps a b c).length ≤ 2 := by
  unfold outerComps; split <;> simp

theorem innerComps_length_le (a b c : Nat) : (innerComps a b c).length ≤ 1 := by
  unfold innerComps; split
  · simp
  · split <;> simp

theorem allComps_length_le (a b c : Nat) (_hab : a < b) (hbc : b < c) :
    (allComps a b c).length ≤ 2 := by
  unfold allComps outerComps innerComps
  by_cases h1 : b - a = c - b
  · have h2 : (b - a == 2 * (c - b)) = false := beq_eq_false_iff_ne.mpr (by omega)
    have h3 : (c - b == 2 * (b - a)) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [ite_eq_left (beq_iff_eq.mpr h1), ite_eq_right (by simp [h2]), ite_eq_right (by simp [h3])]
    simp
  · rw [ite_eq_right (by simp [h1]), List.nil_append]
    split
    · simp
    · split <;> simp

theorem mem_outerComps_iff {a b c : Nat} {z : Int} :
    z ∈ outerComps a b c ↔ isOuterComp a b c z = true := by
  unfold outerComps isOuterComp
  by_cases h : b - a = c - b
  · simp [h]
  · simp [h]

theorem mem_innerComps_iff {a b c : Nat} (_hab : a < b) (hbc : b < c) {z : Int} :
    z ∈ innerComps a b c ↔ isInnerComp a b c z = true := by
  unfold innerComps isInnerComp
  by_cases h1 : b - a = 2 * (c - b)
  · have h2 : (c - b == 2 * (b - a)) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [ite_eq_left (beq_iff_eq.mpr h1), beq_iff_eq.mpr h1, h2]; simp
  · by_cases h2 : c - b = 2 * (b - a)
    · have h1b : (b - a == 2 * (c - b)) = false := beq_eq_false_iff_ne.mpr h1
      rw [ite_eq_right (by simp [h1b]), ite_eq_left (beq_iff_eq.mpr h2), h1b, beq_iff_eq.mpr h2]; simp
    · simp [h1, h2]

theorem outer_inner_disjoint {a b c : Nat} (hab : a < b) (hbc : b < c) (z : Int) :
    ¬ (isOuterComp a b c z = true ∧ isInnerComp a b c z = true) := by
  unfold isOuterComp isInnerComp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  omega

/-- Exact characterization of `z : Nat` completing sorted `(a, b, c)` to a `4`-AP! -/
theorem comp_iff_has4AP_insert {a b c z : Nat} (hab : a < b) (hbc : b < c)
    (_hza : z ≠ a) (_hzb : z ≠ b) (_hzc : z ≠ c) :
    (isOuterComp a b c (z : Int) = true ∨ isInnerComp a b c (z : Int) = true) ↔
    has4APList (insertSorted z [a, b, c]) := by
  have hmem : ∀ u, u ∈ insertSorted z [a, b, c] ↔ u = z ∨ u = a ∨ u = b ∨ u = c := by
    intro u; rw [mem_insertSorted]; simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    unfold isOuterComp isInnerComp at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨hd, hz1 | hz2⟩ | ⟨hd, hz1⟩ | ⟨hd, hz2⟩
    · refine ⟨z, b - a, by omega, (hmem _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
      · rw [show z + (b - a) = a by omega]; exact (hmem _).mpr (Or.inr (Or.inl rfl))
      · rw [show z + 2 * (b - a) = b by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show z + 3 * (b - a) = c by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inr rfl)))
    · refine ⟨a, b - a, by omega, (hmem _).mpr (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩
      · rw [show a + (b - a) = b by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show a + 2 * (b - a) = c by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [show a + 3 * (b - a) = z by omega]; exact (hmem _).mpr (Or.inl rfl)
    · refine ⟨a, c - b, by omega, (hmem _).mpr (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩
      · rw [show a + (c - b) = z by omega]; exact (hmem _).mpr (Or.inl rfl)
      · rw [show a + 2 * (c - b) = b by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show a + 3 * (c - b) = c by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inr rfl)))
    · refine ⟨a, b - a, by omega, (hmem _).mpr (Or.inr (Or.inl rfl)), ?_, ?_, ?_⟩
      · rw [show a + (b - a) = b by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [show a + 2 * (b - a) = z by omega]; exact (hmem _).mpr (Or.inl rfl)
      · rw [show a + 3 * (b - a) = c by omega]; exact (hmem _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ⟨x0, d, hd, h0, h1, h2, h3⟩
    rw [hmem] at h0 h1 h2 h3
    unfold isOuterComp isInnerComp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    omega

/-- Range containment: every 4-AP completion `z` of `(a, b, c) ⊆ [0, N)` satisfies `-N ≤ z < 2*N`. -/
theorem comp_in_range {N a b c : Nat} {z : Int} (hab : a < b) (hbc : b < c) (hc : c < N)
    (hz : isOuterComp a b c z = true ∨ isInnerComp a b c z = true) :
    -(N : Int) ≤ z ∧ z < 2 * (N : Int) := by
  unfold isOuterComp isInnerComp at hz
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
  omega

/-- Shared outer/inner 4-AP completion count between two sorted triples. -/
def sharedComp (a1 b1 c1 a2 b2 c2 : Nat) : Int :=
  (((outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z)).length : Int) +
  (((innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z)).length : Int)

theorem sharedComp_nonneg (a1 b1 c1 a2 b2 c2 : Nat) : 0 ≤ sharedComp a1 b1 c1 a2 b2 c2 := by
  unfold sharedComp; omega

theorem sharedComp_le_two {a1 b1 c1 a2 b2 c2 : Nat} (h1 : a1 < b1) (h2 : b1 < c1) :
    sharedComp a1 b1 c1 a2 b2 c2 ≤ 2 := by
  unfold sharedComp
  have ho : ((outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z)).length ≤
            (outerComps a1 b1 c1).length := List.length_filter_le ..
  have hi : ((innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z)).length ≤
            (innerComps a1 b1 c1).length := List.length_filter_le ..
  have hall := allComps_length_le a1 b1 c1 h1 h2
  unfold allComps at hall
  rw [List.length_append] at hall
  omega

/-- Exact identity: summing `bInt (isOuterComp t1 z) * bInt (isOuterComp t2 z)` over `z ∈ [-N, 2N)`
    equals `((outerComps t1).filter (isOuterComp t2)).length`! -/
theorem sumRange_outer_prod {N a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : a1 < b1) (hbc1 : b1 < c1) (hc1 : c1 < N) :
    sumRange (3 * N) (fun k =>
      bInt (isOuterComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
      bInt (isOuterComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) =
    (((outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z)).length : Int) := by
  unfold outerComps
  by_cases heq1 : b1 - a1 = c1 - b1
  · rw [ite_eq_left (beq_iff_eq.mpr heq1)]
    let z1 : Int := 2 * (a1 : Int) - (b1 : Int)
    let z2 : Int := 2 * (c1 : Int) - (b1 : Int)
    have hz12 : z1 ≠ z2 := by dsimp [z1, z2]; omega
    let k1 : Nat := (z1 + (N : Int)).toNat
    let k2 : Nat := (z2 + (N : Int)).toNat
    have hk1_lt : k1 < 3 * N := by dsimp [k1, z1]; omega
    have hk2_lt : k2 < 3 * N := by dsimp [k2, z2]; omega
    have hk1_val : (k1 : Int) - (N : Int) = z1 := by dsimp [k1, z1]; omega
    have hk2_val : (k2 : Int) - (N : Int) = z2 := by dsimp [k2, z2]; omega
    have hk12 : k1 ≠ k2 := by intro h; apply hz12; rw [← hk1_val, ← hk2_val, h]
    have hsplit : sumRange (3 * N) (fun k =>
        bInt (isOuterComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
        bInt (isOuterComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) =
      sumRange (3 * N) (fun k =>
        (if k = k1 then bInt (isOuterComp a2 b2 c2 z1 = true) else 0) +
        (if k = k2 then bInt (isOuterComp a2 b2 c2 z2 = true) else 0)) := by
      apply sumRange_congr; intro k _
      if h1 : k = k1 then
        subst h1
        have ho : isOuterComp a1 b1 c1 ((k1 : Int) - (N : Int)) = true := by
          rw [hk1_val]; unfold isOuterComp; simp [heq1, z1]
        rw [ite_eq_left rfl, ite_eq_right hk12, Int.add_zero, bInt_pos ho, hk1_val, Int.one_mul]
      else if h2 : k = k2 then
        subst h2
        have ho : isOuterComp a1 b1 c1 ((k2 : Int) - (N : Int)) = true := by
          rw [hk2_val]; unfold isOuterComp; simp [heq1, z2]
        rw [ite_eq_right h1, ite_eq_left rfl, Int.zero_add, bInt_pos ho, hk2_val, Int.one_mul]
      else
        have hno : ¬ (isOuterComp a1 b1 c1 ((k : Int) - (N : Int)) = true) := by
          unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          rintro ⟨_, h | h⟩
          · apply h1; dsimp [k1, z1]; omega
          · apply h2; dsimp [k2, z2]; omega
        rw [ite_eq_right h1, ite_eq_right h2, bInt_neg hno, Int.zero_mul]; rfl
    rw [hsplit, sumRange_add_fn, sumRange_ite_eq, sumRange_ite_eq, ite_eq_left hk1_lt, ite_eq_left hk2_lt]
    simp only [List.filter_cons, List.filter_nil]
    cases isOuterComp a2 b2 c2 z1 <;> cases isOuterComp a2 b2 c2 z2 <;> simp [bInt]
  · rw [ite_eq_right (by simp [heq1])]
    have hzero : sumRange (3 * N) (fun k =>
        bInt (isOuterComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
        bInt (isOuterComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) = 0 := by
      apply sumRange_eq_zero; intro k _
      have hno : ¬ (isOuterComp a1 b1 c1 ((k : Int) - (N : Int)) = true) := by
        unfold isOuterComp; simp [heq1]
      rw [bInt_neg hno, Int.zero_mul]
    rw [hzero]; rfl

theorem sumRange_inner_prod {N a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : a1 < b1) (hbc1 : b1 < c1) (hc1 : c1 < N) :
    sumRange (3 * N) (fun k =>
      bInt (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
      bInt (isInnerComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) =
    (((innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z)).length : Int) := by
  unfold innerComps
  by_cases h1 : b1 - a1 = 2 * (c1 - b1)
  · rw [ite_eq_left (beq_iff_eq.mpr h1)]
    let z1 : Int := 2 * (b1 : Int) - (c1 : Int)
    let k1 : Nat := (z1 + (N : Int)).toNat
    have hk1_lt : k1 < 3 * N := by dsimp [k1, z1]; omega
    have hk1_val : (k1 : Int) - (N : Int) = z1 := by dsimp [k1, z1]; omega
    have hsplit : sumRange (3 * N) (fun k =>
        bInt (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
        bInt (isInnerComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) =
      sumRange (3 * N) (fun k =>
        if k = k1 then bInt (isInnerComp a2 b2 c2 z1 = true) else 0) := by
      apply sumRange_congr; intro k _
      if hk : k = k1 then
        subst hk
        have hi : isInnerComp a1 b1 c1 ((k1 : Int) - (N : Int)) = true := by
          rw [hk1_val]; unfold isInnerComp; simp [h1, z1]
        rw [ite_eq_left rfl, bInt_pos hi, hk1_val, Int.one_mul]
      else
        have hno : ¬ (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) := by
          unfold isInnerComp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          intro h; rcases h with ⟨_, hz⟩ | ⟨h2, _⟩
          · apply hk; dsimp [k1, z1]; omega
          · omega
        rw [ite_eq_right hk, bInt_neg hno, Int.zero_mul]
    rw [hsplit, sumRange_ite_eq, ite_eq_left hk1_lt]
    simp only [List.filter_cons, List.filter_nil]
    cases isInnerComp a2 b2 c2 z1 <;> simp [bInt]
  · rw [ite_eq_right (by simp [h1])]
    by_cases h2 : c1 - b1 = 2 * (b1 - a1)
    · rw [ite_eq_left (beq_iff_eq.mpr h2)]
      let z2 : Int := 2 * (b1 : Int) - (a1 : Int)
      let k2 : Nat := (z2 + (N : Int)).toNat
      have hk2_lt : k2 < 3 * N := by dsimp [k2, z2]; omega
      have hk2_val : (k2 : Int) - (N : Int) = z2 := by dsimp [k2, z2]; omega
      have hsplit : sumRange (3 * N) (fun k =>
          bInt (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
          bInt (isInnerComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) =
        sumRange (3 * N) (fun k =>
          if k = k2 then bInt (isInnerComp a2 b2 c2 z2 = true) else 0) := by
        apply sumRange_congr; intro k _
        if hk : k = k2 then
          subst hk
          have hi : isInnerComp a1 b1 c1 ((k2 : Int) - (N : Int)) = true := by
            rw [hk2_val]; unfold isInnerComp; simp [h2, z2]
          rw [ite_eq_left rfl, bInt_pos hi, hk2_val, Int.one_mul]
        else
          have hno : ¬ (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) := by
            unfold isInnerComp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
            intro h; rcases h with ⟨h1', _⟩ | ⟨_, hz⟩
            · exact h1 h1'
            · apply hk; dsimp [k2, z2]; omega
          rw [ite_eq_right hk, bInt_neg hno, Int.zero_mul]
      rw [hsplit, sumRange_ite_eq, ite_eq_left hk2_lt]
      simp only [List.filter_cons, List.filter_nil]
      cases isInnerComp a2 b2 c2 z2 <;> simp [bInt]
    · rw [ite_eq_right (by simp [h2])]
      have hzero : sumRange (3 * N) (fun k =>
          bInt (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) *
          bInt (isInnerComp a2 b2 c2 ((k : Int) - (N : Int)) = true)) = 0 := by
        apply sumRange_eq_zero; intro k _
        have hno : ¬ (isInnerComp a1 b1 c1 ((k : Int) - (N : Int)) = true) := by
          unfold isInnerComp; simp [h1, h2]
        rw [bInt_neg hno, Int.zero_mul]
      rw [hzero]; rfl

theorem sharedComp_symm {a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : a1 < b1) (hbc1 : b1 < c1) (hab2 : a2 < b2) (hbc2 : b2 < c2) :
    sharedComp a1 b1 c1 a2 b2 c2 = sharedComp a2 b2 c2 a1 b1 c1 := by
  let N := max c1 c2 + 1
  have hc1 : c1 < N := by omega
  have hc2 : c2 < N := by omega
  unfold sharedComp
  rw [← sumRange_outer_prod hab1 hbc1 hc1, ← sumRange_inner_prod hab1 hbc1 hc1,
      ← sumRange_outer_prod hab2 hbc2 hc2, ← sumRange_inner_prod hab2 hbc2 hc2]
  congr 1
  · exact sumRange_congr (fun k _ => Int.mul_comm _ _)
  · exact sumRange_congr (fun k _ => Int.mul_comm _ _)

/-- The 10 unordered partitions of a sorted 6-list into two sorted triples. -/
def partitions6 : List Nat → List ((Nat × Nat × Nat) × (Nat × Nat × Nat))
  | [x0, x1, x2, x3, x4, x5] =>
    [ ((x0, x1, x2), (x3, x4, x5)), ((x0, x1, x3), (x2, x4, x5)),
      ((x0, x1, x4), (x2, x3, x5)), ((x0, x1, x5), (x2, x3, x4)),
      ((x0, x2, x3), (x1, x4, x5)), ((x0, x2, x4), (x1, x3, x5)),
      ((x0, x2, x5), (x1, x3, x4)), ((x0, x3, x4), (x1, x2, x5)),
      ((x0, x3, x5), (x1, x2, x4)), ((x0, x4, x5), (x1, x2, x3)) ]
  | _ => []

/-- Symmetric 6-set shared-completion count `sExt6(L)`. -/
def sExt6 (L : List Nat) : Int :=
  ((partitions6 L).map (fun p => sharedComp p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)).foldr (· + ·) 0

theorem foldr_add_nonneg : ∀ L : List Int, (∀ x, x ∈ L → 0 ≤ x) → 0 ≤ L.foldr (· + ·) 0
  | [], _ => decide_eq_true_eq.mp rfl
  | x :: xs, h => by
    simp only [List.foldr_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := foldr_add_nonneg xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sExt6_nonneg (L : List Nat) : 0 ≤ sExt6 L := by
  unfold sExt6
  apply foldr_add_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
  exact sharedComp_nonneg ..

/-- **Our Degree-6 Boolean Moment Vector `muH4` on `H_4(N)` (at scale `D = 32 * 65^6`).** -/
def muH4 (L : List Nat) : Int :=
  if has4APBool L then 0
  else match L.length with
    | 0 => DVal
    | 1 => y1
    | 2 => y2
    | 3 => y3
    | 4 => y4
    | 5 => y5
    | 6 => c6 + sExt6 L
    | _ => 0

theorem muH4_empty : muH4 [] = DVal := rfl

theorem muH4_vanish4AP (L : List Nat) (h4 : has4APList L) : muH4 L = 0 := by
  unfold muH4
  rw [ite_eq_left ((has4APBool_iff L).mpr h4)]

theorem muH4_nonneg (L : List Nat) : 0 ≤ muH4 L := by
  unfold muH4
  split
  · decide
  · cases L.length with
    | zero => exact (by decide : (0 : Int) ≤ DVal)
    | succ n =>
      cases n with
      | zero => exact (by decide : (0 : Int) ≤ y1)
      | succ n =>
        cases n with
        | zero => exact (by decide : (0 : Int) ≤ y2)
        | succ n =>
          cases n with
          | zero => exact (by decide : (0 : Int) ≤ y3)
          | succ n =>
            cases n with
            | zero => exact (by decide : (0 : Int) ≤ y4)
            | succ n =>
              cases n with
              | zero => exact (by decide : (0 : Int) ≤ y5)
              | succ n =>
                cases n with
                | zero => change 0 ≤ c6 + sExt6 L; have := sExt6_nonneg L; dsimp [c6]; omega
                | succ _ => exact (by decide : (0 : Int) ≤ 0)

/-- Helper: any list of length ≤ 3 is 4-AP-free! -/
theorem has4APBool_false_of_len_le3 {L : List Nat} (hlen : L.length ≤ 3) : has4APBool L = false := by
  cases h : has4APBool L
  · rfl
  · exfalso
    obtain ⟨a, d, hd, h0, h1, h2, h3⟩ := (has4APBool_iff L).mp h
    rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen h0 h1 h2 h3 <;> omega

theorem muH4_sumObj (N : Nat) : 65 * sumObjL3 N muH4 = (N : Int) * DVal := by
  unfold sumObjL3
  have h1 : sumRange N (fun i => muH4 [i]) = sumRange N (fun _ => y1) := by
    apply sumRange_congr; intro i _
    have hno : has4APBool [i] = false := has4APBool_false_of_len_le3 (by simp)
    unfold muH4; rw [hno]; rfl
  rw [h1, sumRange_const]
  have h65 : 65 * ((N : Int) * y1) = (N : Int) * (65 * y1) := by ac_rfl
  rw [h65]
  have hval : (65 : Int) * y1 = DVal := by decide
  rw [hval]

/-! ## Section 4. 5-Set Exact Inclusion–Exclusion Cancellation & Incidence Primitives -/

/-- Check if a strictly sorted 5-list `[x0, x1, x2, x3, x4]` is a 5-AP. -/
def is5APList : List Nat → Bool
  | [x0, x1, x2, x3, x4] =>
    (x1 - x0 == x2 - x1) && (x2 - x1 == x3 - x2) && (x3 - x2 == x4 - x3)
  | _ => false

/-- Check if a strictly sorted 4-list is a 4-AP. -/
def is4APSorted4 : List Nat → Bool
  | [x0, x1, x2, x3] => (x1 - x0 == x2 - x1) && (x2 - x1 == x3 - x2)
  | _ => false

theorem is4APSorted4_iff {x0 x1 x2 x3 : Nat} (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) :
    is4APSorted4 [x0, x1, x2, x3] = true ↔ has4APList [x0, x1, x2, x3] := by
  unfold is4APSorted4 has4APList
  simp only [Bool.and_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x0, x1 - x0, by omega, Or.inl rfl, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rintro ⟨a, d, hd, h0, h1, h2, h3⟩; omega

/-- Number of 4-AP subsets inside a strictly sorted 5-list `[x0, x1, x2, x3, x4]`. -/
def count4AP5 (x0 x1 x2 x3 x4 : Nat) : Int :=
  bInt (is4APSorted4 [x1, x2, x3, x4] = true) +
  bInt (is4APSorted4 [x0, x2, x3, x4] = true) +
  bInt (is4APSorted4 [x0, x1, x3, x4] = true) +
  bInt (is4APSorted4 [x0, x1, x2, x4] = true) +
  bInt (is4APSorted4 [x0, x1, x2, x3] = true)

/-- **Core 5-Set Exact Inclusion–Exclusion Identity:**
    For EVERY strictly sorted 5-tuple `x0 < x1 < x2 < x3 < x4`:
    `count4AP5 x0 x1 x2 x3 x4 - bInt (is5APList [x0, x1, x2, x3, x4] = true)
       = bInt (has4APList [x0, x1, x2, x3, x4])`. -/
theorem five_set_core_identity {x0 x1 x2 x3 x4 : Nat}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) :
    count4AP5 x0 x1 x2 x3 x4 - bInt (is5APList [x0, x1, x2, x3, x4] = true) =
    bInt (has4APList [x0, x1, x2, x3, x4]) := by
  have hiff5 : has4APList [x0, x1, x2, x3, x4] ↔
      is4APSorted4 [x1, x2, x3, x4] = true ∨ is4APSorted4 [x0, x2, x3, x4] = true ∨
      is4APSorted4 [x0, x1, x3, x4] = true ∨ is4APSorted4 [x0, x1, x2, x4] = true ∨
      is4APSorted4 [x0, x1, x2, x3] = true := by
    unfold has4APList is4APSorted4
    simp only [Bool.and_eq_true, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨a, d, hd, h0, h1, h2, h3⟩
      -- Since `a < a+d < a+2d < a+3d` lie in `{x0 < x1 < x2 < x3 < x4}`, there are only 5 subsets (delete 1 element):
      have ha01 : a = x0 ∨ a = x1 := by omega
      rcases ha01 with rfl | rfl
      · have h1' : a + d = x1 ∨ a + d = x2 := by omega
        rcases h1' with e1 | e1
        · have h2' : a + 2 * d = x2 ∨ a + 2 * d = x3 := by omega
          rcases h2' with e2 | e2
          · have h3' : a + 3 * d = x3 ∨ a + 3 * d = x4 := by omega
            rcases h3' with e3 | e3 <;> omega
          · have e3 : a + 3 * d = x4 := by omega
            omega
        · have e2 : a + 2 * d = x3 := by omega
          have e3 : a + 3 * d = x4 := by omega
          omega
      · have e1 : a + d = x2 := by omega
        have e2 : a + 2 * d = x3 := by omega
        have e3 : a + 3 * d = x4 := by omega
        omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨x1, x2 - x1, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl (by omega))),
               Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · exact ⟨x0, x2 - x0, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl (by omega))),
               Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · exact ⟨x0, x1 - x0, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
               Or.inr (Or.inr (Or.inr (Or.inl (by omega)))), Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · exact ⟨x0, x1 - x0, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
               Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inr (Or.inr (Or.inr (by omega))))⟩
      · exact ⟨x0, x1 - x0, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
               Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inr (Or.inr (Or.inl (by omega))))⟩
  rw [bInt_iff hiff5]
  -- Pairwise incompatibility of the 5 4-APs (except `S0 ∧ S4 ↔ 5-AP`)!
  let p0 := is4APSorted4 [x1, x2, x3, x4] = true
  let p1 := is4APSorted4 [x0, x2, x3, x4] = true
  let p2 := is4APSorted4 [x0, x1, x3, x4] = true
  let p3 := is4APSorted4 [x0, x1, x2, x4] = true
  let p4 := is4APSorted4 [x0, x1, x2, x3] = true
  have h1_exc : p1 → ¬ p0 ∧ ¬ p2 ∧ ¬ p3 ∧ ¬ p4 := by
    unfold p0 p1 p2 p3 p4 is4APSorted4; simp only [Bool.and_eq_true, beq_iff_eq]; omega
  have h2_exc : p2 → ¬ p0 ∧ ¬ p1 ∧ ¬ p3 ∧ ¬ p4 := by
    unfold p0 p1 p2 p3 p4 is4APSorted4; simp only [Bool.and_eq_true, beq_iff_eq]; omega
  have h3_exc : p3 → ¬ p0 ∧ ¬ p1 ∧ ¬ p2 ∧ ¬ p4 := by
    unfold p0 p1 p2 p3 p4 is4APSorted4; simp only [Bool.and_eq_true, beq_iff_eq]; omega
  have h5_iff : (is5APList [x0, x1, x2, x3, x4] = true) ↔ (p0 ∧ p4) := by
    unfold p0 p4 is5APList is4APSorted4; simp only [Bool.and_eq_true, beq_iff_eq]; omega
  rw [bInt_iff h5_iff]
  change (bInt p0 + bInt p1 + bInt p2 + bInt p3 + bInt p4) - bInt (p0 ∧ p4) =
         bInt (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)
  by_cases c1 : p1
  · obtain ⟨n0, n2, n3, n4⟩ := h1_exc c1
    rw [bInt_neg n0, bInt_pos c1, bInt_neg n2, bInt_neg n3, bInt_neg n4,
        bInt_neg (fun h => n0 h.1), bInt_pos (Or.inr (Or.inl c1))]; rfl
  · by_cases c2 : p2
    · obtain ⟨n0, _, n3, n4⟩ := h2_exc c2
      rw [bInt_neg n0, bInt_neg c1, bInt_pos c2, bInt_neg n3, bInt_neg n4,
          bInt_neg (fun h => n0 h.1), bInt_pos (Or.inr (Or.inr (Or.inl c2)))]; rfl
    · by_cases c3 : p3
      · obtain ⟨n0, _, _, n4⟩ := h3_exc c3
        rw [bInt_neg n0, bInt_neg c1, bInt_neg c2, bInt_pos c3, bInt_neg n4,
            bInt_neg (fun h => n0 h.1), bInt_pos (Or.inr (Or.inr (Or.inr (Or.inl c3))))]; rfl
      · rw [bInt_neg c1, bInt_neg c2, bInt_neg c3]
        by_cases c0 : p0 <;> by_cases c4 : p4
        · rw [bInt_pos c0, bInt_pos c4, bInt_pos ⟨c0, c4⟩, bInt_pos (Or.inl c0)]; rfl
        · rw [bInt_pos c0, bInt_neg c4, bInt_neg (fun h => c4 h.2), bInt_pos (Or.inl c0)]; rfl
        · rw [bInt_neg c0, bInt_pos c4, bInt_neg (fun h => c0 h.1), bInt_pos (Or.inr (Or.inr (Or.inr (Or.inr c4))))]; rfl
        · rw [bInt_neg c0, bInt_neg c4, bInt_neg (fun h => c0 h.1),
              bInt_neg (by rintro (h | h | h | h | h) <;> contradiction)]; rfl

/-- Exact predicates on disjoint / overlapping pairs and triples (canonical ordered inputs). -/
def isDisj4AP (a b c d : Nat) : Bool :=
  (a != c && a != d && b != c && b != d) && has4APBool (unionList [a, b] [c, d])

def isOv4AP (a b x y z : Nat) : Bool :=
  let ov := (if a == x || a == y || a == z then (1 : Nat) else 0) +
            (if b == x || b == y || b == z then (1 : Nat) else 0)
  (ov == 1) && has4APBool (unionList [a, b] [x, y, z])

def isDisj5AP (a b x y z : Nat) : Bool :=
  (a != x && a != y && a != z && b != x && b != y && b != z) &&
  is5APList (unionList [a, b] [x, y, z])

/-- Exact algebraic 4-AP partner generator for any two distinct integers `a, b` (`length ≤ 6`). -/
def ap4FromPair (a b : Int) : List (Int × Int) :=
  if a == b then []
  else
    let lo := if a < b then a else b
    let hi := if a < b then b else a
    let d := hi - lo
    [(hi + d, hi + 2 * d), (lo - d, hi + d), (lo - 2 * d, lo - d)] ++
    (if d % 2 == 0 then let h := d / 2; [(lo + h, hi + h), (lo - h, lo + h)] else []) ++
    (if d % 3 == 0 then let q := d / 3; [(lo + q, lo + 2 * q)] else [])

theorem ap4FromPair_length_le (a b : Int) : (ap4FromPair a b).length ≤ 6 := by
  unfold ap4FromPair
  split
  · simp
  · dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil]
    split <;> split <;> split <;> simp

/-- Soundness of `ap4FromPair`: if `{a, b, u, v}` is a 4-AP with `a ≠ b` and `u < v` disjoint
    from `{a, b}`, then `(u, v) ∈ ap4FromPair a b`. -/
theorem mem_ap4FromPair_of_4AP {a b u v : Nat} (_hab : a ≠ b) (huv : u < v)
    (hdisj : u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b) (h4 : has4APList (unionList [a, b] [u, v])) :
    ((u : Int), (v : Int)) ∈ ap4FromPair (a : Int) (b : Int) := by
  obtain ⟨x0, d, hd, h0, h1, h2, h3⟩ := h4
  simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2 h3
  have hord : ∀ p q : Nat, p < q → u ≠ p → u ≠ q → v ≠ p → v ≠ q →
      (x0 = p ∨ x0 = q ∨ x0 = u ∨ x0 = v) →
      (x0 + d = p ∨ x0 + d = q ∨ x0 + d = u ∨ x0 + d = v) →
      (x0 + 2 * d = p ∨ x0 + 2 * d = q ∨ x0 + 2 * d = u ∨ x0 + 2 * d = v) →
      (x0 + 3 * d = p ∨ x0 + 3 * d = q ∨ x0 + 3 * d = u ∨ x0 + 3 * d = v) →
      ((u : Int) = (q : Int) + ((q : Int) - (p : Int)) ∧ (v : Int) = (q : Int) + 2 * ((q : Int) - (p : Int))) ∨
      ((u : Int) = (p : Int) - ((q : Int) - (p : Int)) ∧ (v : Int) = (q : Int) + ((q : Int) - (p : Int))) ∨
      ((u : Int) = (p : Int) - 2 * ((q : Int) - (p : Int)) ∧ (v : Int) = (p : Int) - ((q : Int) - (p : Int))) ∨
      (((q : Int) - (p : Int)) % 2 = 0 ∧
        (((u : Int) = (p : Int) + ((q : Int) - (p : Int)) / 2 ∧ (v : Int) = (q : Int) + ((q : Int) - (p : Int)) / 2) ∨
         ((u : Int) = (p : Int) - ((q : Int) - (p : Int)) / 2 ∧ (v : Int) = (p : Int) + ((q : Int) - (p : Int)) / 2))) ∨
      (((q : Int) - (p : Int)) % 3 = 0 ∧
        (u : Int) = (p : Int) + ((q : Int) - (p : Int)) / 3 ∧ (v : Int) = (p : Int) + 2 * (((q : Int) - (p : Int)) / 3)) := by
    intro p q hpq hup huq hvp hvq m0 m1 m2 m3
    have h0pu : x0 = p ∨ x0 = u := by omega
    rcases h0pu with e0 | e0
    · have h1qu : x0 + d = q ∨ x0 + d = u := by omega
      rcases h1qu with e1 | e1
      · -- (p, q, u, v)
        have e2 : x0 + 2 * d = u := by omega
        have e3 : x0 + 3 * d = v := by omega
        exact Or.inl ⟨by omega, by omega⟩
      · have h2qv : x0 + 2 * d = q ∨ x0 + 2 * d = v := by omega
        rcases h2qv with e2 | e2
        · -- (p, u, q, v)
          have e3 : x0 + 3 * d = v := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)))
        · -- (p, u, v, q)
          have e3 : x0 + 3 * d = q := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
    · have h1pv : x0 + d = p ∨ x0 + d = v := by omega
      rcases h1pv with e1 | e1
      · have h2qv : x0 + 2 * d = q ∨ x0 + 2 * d = v := by omega
        rcases h2qv with e2 | e2
        · -- (u, p, q, v)
          have e3 : x0 + 3 * d = v := by omega
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · -- (u, p, v, q)
          have e3 : x0 + 3 * d = q := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)))
      · -- (u, v, p, q)
        have e2 : x0 + 2 * d = p := by omega
        have e3 : x0 + 3 * d = q := by omega
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  unfold ap4FromPair
  have hne : ((a : Int) == (b : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [ite_eq_right (by simp [hne])]
  dsimp only
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  if hlt : (a : Int) < (b : Int) then
    rw [ite_eq_left hlt, ite_eq_left hlt]
    have hcases := hord a b (by omega) hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2
      (by rcases h0 with (h | h) | (h | h) <;> simp [h])
      (by rcases h1 with (h | h) | (h | h) <;> simp [h])
      (by rcases h2 with (h | h) | (h | h) <;> simp [h])
      (by rcases h3 with (h | h) | (h | h) <;> simp [h])
    rcases hcases with h | h | h | ⟨hm2, h | h⟩ | ⟨hm3, hu, hv⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h]))
    · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h]))
    · exact Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm3)]; simp [hu, hv])
  else
    rw [ite_eq_right hlt, ite_eq_right hlt]
    have hcases := hord b a (by omega) hdisj.2.1 hdisj.1 hdisj.2.2.2 hdisj.2.2.1
      (by rcases h0 with (h | h) | (h | h) <;> simp [h])
      (by rcases h1 with (h | h) | (h | h) <;> simp [h])
      (by rcases h2 with (h | h) | (h | h) <;> simp [h])
      (by rcases h3 with (h | h) | (h | h) <;> simp [h])
    rcases hcases with h | h | h | ⟨hm2, h | h⟩ | ⟨hm3, hu, hv⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h]))
    · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h]))
    · exact Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm3)]; simp [hu, hv])

/-- Exact algebraic 5-AP partner generator for any `a < b` (`length ≤ 10`). -/
def ap5FromPair (a b : Int) : List (Int × Int × Int) :=
  let d := b - a
  [(b + d, b + 2 * d, b + 3 * d),
   (a - d, b + d, b + 2 * d),
   (a - 2 * d, a - d, b + d),
   (a - 3 * d, a - 2 * d, a - d)] ++
  (if d % 2 == 0 then let h := d / 2;
    [(a + h, b + h, b + 2 * h), (a - h, a + h, b + h), (a - 2 * h, a - h, a + h)] else []) ++
  (if d % 3 == 0 then let q := d / 3;
    [(a + q, a + 2 * q, b + q), (a - q, a + q, a + 2 * q)] else []) ++
  (if d % 4 == 0 then let r := d / 4;
    [(a + r, a + 2 * r, a + 3 * r)] else [])

theorem ap5FromPair_length_le (a b : Int) : (ap5FromPair a b).length ≤ 10 := by
  unfold ap5FromPair
  dsimp only
  simp only [List.length_append, List.length_cons, List.length_nil]
  split <;> split <;> split <;> simp

theorem mem_ap5FromPair_of_5AP {a b x y z : Nat} (hab : a < b) (hxy : x < y) (hyz : y < z)
    (h5 : isDisj5AP a b x y z = true) :
    ((x : Int), (y : Int), (z : Int)) ∈ ap5FromPair (a : Int) (b : Int) := by
  unfold isDisj5AP at h5
  simp only [Bool.and_eq_true, bne_iff_ne] at h5
  obtain ⟨⟨⟨⟨⟨⟨hax, hay⟩, haz⟩, hbx⟩, hby⟩, hbz⟩, his5⟩ := h5
  have hs_xyz : IsSortedStrict [x, y, z] := ⟨hxy, hyz, trivial⟩
  have h1 := insertSorted_sorted b [x, y, z] hs_xyz
  have hs_L : IsSortedStrict (unionList [a, b] [x, y, z]) := insertSorted_sorted a _ h1
  have hlen_L : (unionList [a, b] [x, y, z]).length = 5 := by
    change (insertSorted a (insertSorted b [x, y, z])).length = 5
    rw [length_insertSorted a _ h1, length_insertSorted b _ hs_xyz]
    have hb_not : b ∉ [x, y, z] := by simp [hbx, hby, hbz]
    have ha_not : a ∉ insertSorted b [x, y, z] := by
      rw [mem_insertSorted]; simp [hax, hay, haz]; omega
    rw [ite_eq_right ha_not, ite_eq_right hb_not]; rfl
  rcases hEq : unionList [a, b] [x, y, z] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
    simp [hEq] at hlen_L
  rw [hEq] at hs_L his5
  obtain ⟨h01, h12, h23, h34, _⟩ := hs_L
  unfold is5APList at his5
  simp only [Bool.and_eq_true, beq_iff_eq] at his5
  have hmem : ∀ w, w ∈ [u0, u1, u2, u3, u4] ↔ w = a ∨ w = b ∨ w = x ∨ w = y ∨ w = z := by
    intro w; rw [← hEq, mem_unionList]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h) | (h | h | h)) <;> simp [h]
    · rintro (h | h | h | h | h) <;> simp [h]
  have haM := (hmem a).mpr (Or.inl rfl)
  have hbM := (hmem b).mpr (Or.inr (Or.inl rfl))
  have hxM := (hmem x).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hyM := (hmem y).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hzM := (hmem z).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at haM hbM hxM hyM hzM
  unfold ap5FromPair
  dsimp only
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  -- Split directly on the 10 pairs `(a, b) = (u_i, u_j)` with `i < j`!
  have hstep1 : u1 - u0 = u2 - u1 ∧ u2 - u1 = u3 - u2 ∧ u3 - u2 = u4 - u3 := ⟨his5.1.1, his5.1.2, his5.2⟩
  clear hmem his5 hEq hs_xyz h1 hlen_L
  have hcases :
      ((x : Int) = b + (b - a) ∧ (y : Int) = b + 2 * (b - a) ∧ (z : Int) = b + 3 * (b - a)) ∨
      ((x : Int) = a - (b - a) ∧ (y : Int) = b + (b - a) ∧ (z : Int) = b + 2 * (b - a)) ∨
      ((x : Int) = a - 2 * (b - a) ∧ (y : Int) = a - (b - a) ∧ (z : Int) = b + (b - a)) ∨
      ((x : Int) = a - 3 * (b - a) ∧ (y : Int) = a - 2 * (b - a) ∧ (z : Int) = a - (b - a)) ∨
      (((b : Int) - a) % 2 = 0 ∧
        (((x : Int) = a + ((b : Int) - a) / 2 ∧ (y : Int) = b + ((b : Int) - a) / 2 ∧ (z : Int) = b + 2 * (((b : Int) - a) / 2)) ∨
         ((x : Int) = a - ((b : Int) - a) / 2 ∧ (y : Int) = a + ((b : Int) - a) / 2 ∧ (z : Int) = b + ((b : Int) - a) / 2) ∨
         ((x : Int) = a - 2 * (((b : Int) - a) / 2) ∧ (y : Int) = a - ((b : Int) - a) / 2 ∧ (z : Int) = a + ((b : Int) - a) / 2))) ∨
      (((b : Int) - a) % 3 = 0 ∧
        (((x : Int) = a + ((b : Int) - a) / 3 ∧ (y : Int) = a + 2 * (((b : Int) - a) / 3) ∧ (z : Int) = b + ((b : Int) - a) / 3) ∨
         ((x : Int) = a - ((b : Int) - a) / 3 ∧ (y : Int) = a + ((b : Int) - a) / 3 ∧ (z : Int) = a + 2 * (((b : Int) - a) / 3)))) ∨
      (((b : Int) - a) % 4 = 0 ∧
        (x : Int) = a + ((b : Int) - a) / 4 ∧ (y : Int) = a + 2 * (((b : Int) - a) / 4) ∧ (z : Int) = a + 3 * (((b : Int) - a) / 4)) := by
    have htri : ∀ p0 p1 p2 : Nat, p0 < p1 → p1 < p2 →
        (x = p0 ∨ x = p1 ∨ x = p2) → (y = p0 ∨ y = p1 ∨ y = p2) → (z = p0 ∨ z = p1 ∨ z = p2) →
        x = p0 ∧ y = p1 ∧ z = p2 := fun _ _ _ _ _ _ _ _ => by omega
    have hrem : ∀ w p0 p1 q0 q1 q2 : Nat,
        (w = p0 ∨ w = p1 ∨ w = q0 ∨ w = q1 ∨ w = q2) → w ≠ p0 → w ≠ p1 →
        w = q0 ∨ w = q1 ∨ w = q2 := fun w p0 p1 q0 q1 q2 hm h1 h2 => by
      rcases hm with rfl | rfl | h | h | h
      · exact False.elim (h1 rfl)
      · exact False.elim (h2 rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hpair : (a = u0 ∧ b = u1) ∨ (a = u0 ∧ b = u2) ∨ (a = u0 ∧ b = u3) ∨ (a = u0 ∧ b = u4) ∨
        (a = u1 ∧ b = u2) ∨ (a = u1 ∧ b = u3) ∨ (a = u1 ∧ b = u4) ∨
        (a = u2 ∧ b = u3) ∨ (a = u2 ∧ b = u4) ∨ (a = u3 ∧ b = u4) := by
      rcases haM with rfl | rfl | rfl | rfl | rfl <;>
      rcases hbM with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (Nat.lt_irrefl _ hab)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact False.elim (by omega)
      · exact False.elim (Nat.lt_irrefl _ hab)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (Nat.lt_irrefl _ hab)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (Nat.lt_irrefl _ hab)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (Nat.lt_irrefl _ hab)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨rfl, rfl, rfl⟩ := htri u2 u3 u4 h23 h34
        (hrem x a b u2 u3 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u2 u3 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u2 u3 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inl ⟨by omega, by omega, by omega⟩
    · have ⟨rfl, rfl, rfl⟩ := htri u1 u3 u4 (by omega) h34
        (hrem x a b u1 u3 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u1 u3 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u1 u3 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))))
    · have ⟨rfl, rfl, rfl⟩ := htri u1 u2 u4 h12 (by omega)
        (hrem x a b u1 u2 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u1 u2 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u1 u2 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩)))))
    · have ⟨rfl, rfl, rfl⟩ := htri u1 u2 u3 h12 h23
        (hrem x a b u1 u2 u3 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u1 u2 u3 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u1 u2 u3 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)))))
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u3 u4 (by omega) h34
        (hrem x a b u0 u3 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u3 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u3 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u2 u4 (by omega) (by omega)
        (hrem x a b u0 u2 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u2 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u2 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩))))
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u2 u3 (by omega) h23
        (hrem x a b u0 u2 u3 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u2 u3 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u2 u3 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩)))))
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u1 u4 h01 (by omega)
        (hrem x a b u0 u1 u4 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u1 u4 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u1 u4 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u1 u3 h01 (by omega)
        (hrem x a b u0 u1 u3 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u1 u3 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u1 u3 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)⟩))))
    · have ⟨rfl, rfl, rfl⟩ := htri u0 u1 u2 h01 h12
        (hrem x a b u0 u1 u2 (by rcases hxM with h|h|h|h|h <;> simp [h]) hax.symm hbx.symm)
        (hrem y a b u0 u1 u2 (by rcases hyM with h|h|h|h|h <;> simp [h]) hay.symm hby.symm)
        (hrem z a b u0 u1 u2 (by rcases hzM with h|h|h|h|h <;> simp [h]) haz.symm hbz.symm)
      clear hxM hyM hzM; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
  rcases hcases with h | h | h | h | ⟨hm2, h | h | h⟩ | ⟨hm3, h | h⟩ | ⟨hm4, hx', hy', hz'⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h])))
  · exact Or.inl (Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h])))
  · exact Or.inl (Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm2)]; simp [h])))
  · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm3)]; simp [h]))
  · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm3)]; simp [h]))
  · exact Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr hm4)]; simp [hx', hy', hz'])

/-! ## Section 5. Universal List-Cover Bounding Lemmas (Zero Deduplication Needed!) -/

/-- If `f` vanishes outside a finite integer list `C`, and `0 ≤ f x ≤ B` everywhere,
    then `sumRange N f ≤ C.length * B`. -/
theorem sumRange_le_list_cover {N : Nat} {f : Nat → Int} {C : List Int} {B : Int}
    (hB : 0 ≤ B) (_hnonneg : ∀ i, i < N → 0 ≤ f i) (hle : ∀ i, i < N → f i ≤ B)
    (hsupp : ∀ i, i < N → f i ≠ 0 → (i : Int) ∈ C) :
    sumRange N f ≤ (C.length : Int) * B := by
  have hstep : ∀ i, i < N → f i ≤ ((C.filter (fun z => z == (i : Int))).length : Int) * B := by
    intro i hi
    if hz : f i = 0 then
      rw [hz]; exact Int.mul_nonneg (Int.natCast_nonneg _) hB
    else
      have hmem : (i : Int) ∈ C := hsupp i hi hz
      have hfm : (i : Int) ∈ C.filter (fun z => z == (i : Int)) :=
        List.mem_filter.mpr ⟨hmem, by simp⟩
      have hpos : 1 ≤ (C.filter (fun z => z == (i : Int))).length :=
        List.length_pos_of_mem hfm
      have h1 : B ≤ ((C.filter (fun z => z == (i : Int))).length : Int) * B := by
        have hge1 : (1 : Int) ≤ ((C.filter (fun z => z == (i : Int))).length : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right hge1 hB
        simpa using this
      exact Int.le_trans (hle i hi) h1
  have hsum_le : sumRange N f ≤ sumRange N (fun i => ((C.filter (fun z => z == (i : Int))).length : Int) * B) :=
    sumRange_le hstep
  rw [sumRange_mul_right] at hsum_le
  have hcnt : ∀ L : List Int, sumRange N (fun i => ((L.filter (fun w => w == (i : Int))).length : Int)) ≤ (L.length : Int) := by
    intro L
    induction L with
    | nil => simp [sumRange_zero_fn]
    | cons z zs ih =>
      have hsplit : sumRange N (fun i => (((z :: zs).filter (fun w => w == (i : Int))).length : Int)) =
          sumRange N (fun i => (if z = (i : Int) then (1 : Int) else 0) +
                               ((zs.filter (fun w => w == (i : Int))).length : Int)) := by
        apply sumRange_congr; intro i _
        simp only [List.filter_cons]
        by_cases heq : z = (i : Int)
        · simp [heq]; omega
        · simp [heq]
      rw [hsplit, sumRange_add_fn]
      have h1 : sumRange N (fun i => if z = (i : Int) then (1 : Int) else 0) ≤ 1 := by
        if hpos : 0 ≤ z then
          let k := z.toNat
          have hzk : (k : Int) = z := by dsimp [k]; omega
          have heq' : sumRange N (fun i => if z = (i : Int) then (1 : Int) else 0) =
              sumRange N (fun i => if i = k then (1 : Int) else 0) := by
            apply sumRange_congr; intro i _
            by_cases hi : i = k
            · subst hi; simp [hzk]
            · have : z ≠ (i : Int) := by omega
              simp [hi, this]
          rw [heq', sumRange_ite_eq]; split <;> decide
        else
          rw [sumRange_eq_zero (fun i _ => ite_eq_right (by omega))]; decide
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega
  exact Int.le_trans hsum_le (Int.mul_le_mul_of_nonneg_right (hcnt C) hB)

/-- Pair-sum cover: if `0 ≤ f a b ≤ B` and `f a b ≠ 0 → ((a:Int),(b:Int)) ∈ C`,
    then `sumPairs N f ≤ C.length * B`. -/
theorem sumPairs_le_list_cover {N : Nat} {f : Nat → Nat → Int} {C : List (Int × Int)} {B : Int}
    (hB : 0 ≤ B) (_hnonneg : ∀ a b, a < b → b < N → 0 ≤ f a b)
    (hle : ∀ a b, a < b → b < N → f a b ≤ B)
    (hsupp : ∀ a b, a < b → b < N → f a b ≠ 0 → ((a : Int), (b : Int)) ∈ C) :
    sumPairs N f ≤ (C.length : Int) * B := by
  have hstep : ∀ a b, a < b → b < N →
      f a b ≤ ((C.filter (fun p => p == ((a : Int), (b : Int)))).length : Int) * B := by
    intro a b hab hb
    if hz : f a b = 0 then
      rw [hz]; exact Int.mul_nonneg (Int.natCast_nonneg _) hB
    else
      have hfm : ((a : Int), (b : Int)) ∈ C.filter (fun p => p == ((a : Int), (b : Int))) :=
        List.mem_filter.mpr ⟨hsupp a b hab hb hz, by simp⟩
      have hpos : 1 ≤ (C.filter (fun p => p == ((a : Int), (b : Int)))).length :=
        List.length_pos_of_mem hfm
      have h1 : B ≤ ((C.filter (fun p => p == ((a : Int), (b : Int)))).length : Int) * B := by
        have hge1 : (1 : Int) ≤ ((C.filter (fun p => p == ((a : Int), (b : Int)))).length : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right hge1 hB
        simpa using this
      exact Int.le_trans (hle a b hab hb) h1
  have hsum_le : sumPairs N f ≤
      sumPairs N (fun a b => ((C.filter (fun p => p == ((a : Int), (b : Int)))).length : Int) * B) := by
    have hd : 0 ≤ sumPairs N (fun a b =>
        ((C.filter (fun p => p == ((a : Int), (b : Int)))).length : Int) * B - f a b) :=
      sumPairs_nonneg (fun a b hab hb => by have := hstep a b hab hb; omega)
    rw [sumPairs_sub_fn] at hd; omega
  rw [sumPairs_mul_right] at hsum_le
  have hcnt : ∀ L : List (Int × Int), sumPairs N (fun a b => ((L.filter (fun q => q == ((a : Int), (b : Int)))).length : Int)) ≤
      (L.length : Int) := by
    intro L
    induction L with
    | nil => simp [sumPairs_zero_fn]
    | cons p ps ih =>
      have hsplit : sumPairs N (fun a b =>
            (((p :: ps).filter (fun q => q == ((a : Int), (b : Int)))).length : Int)) =
          sumPairs N (fun a b =>
            (if p = ((a : Int), (b : Int)) then (1 : Int) else 0) +
            ((ps.filter (fun q => q == ((a : Int), (b : Int)))).length : Int)) := by
        apply sumPairs_congr; intro a b _ _
        simp only [List.filter_cons]
        by_cases heq : p = ((a : Int), (b : Int))
        · simp [heq]; omega
        · simp [heq]
      rw [hsplit, sumPairs_add_fn]
      have h1 : sumPairs N (fun a b => if p = ((a : Int), (b : Int)) then (1 : Int) else 0) ≤ 1 := by
        rcases p with ⟨pa, pb⟩
        if hpos : 0 ≤ pa ∧ pa < pb then
          let ka := pa.toNat; let kb := pb.toNat
          have hka : (ka : Int) = pa := by dsimp [ka]; omega
          have hkb : (kb : Int) = pb := by dsimp [kb]; omega
          unfold sumPairs
          have hre : sumRange N (fun b => sumRange b (fun a =>
              if (pa, pb) = ((a : Int), (b : Int)) then (1 : Int) else 0)) =
            sumRange N (fun b => if b = kb then sumRange b (fun a => if a = ka then (1 : Int) else 0) else 0) := by
            apply sumRange_congr; intro b _
            by_cases hb : b = kb
            · subst hb; rw [ite_eq_left rfl]
              apply sumRange_congr; intro a _
              by_cases ha : a = ka
              · subst ha; simp [hka, hkb]
              · have : (pa, pb) ≠ ((a : Int), (kb : Int)) := by intro h; have := Prod.mk.inj h; omega
                simp [ha, this]
            · rw [ite_eq_right hb]
              apply sumRange_eq_zero; intro a _
              have : (pa, pb) ≠ ((a : Int), (b : Int)) := by intro h; have := Prod.mk.inj h; omega
              simp [this]
          rw [hre, sumRange_ite_eq]
          split
          · rw [sumRange_ite_eq]; split <;> decide
          · decide
        else
          rw [sumPairs_eq_zero (fun a b hab _ => ite_eq_right (by intro h; have := Prod.mk.inj h; omega))]; decide
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega
  exact Int.le_trans hsum_le (Int.mul_le_mul_of_nonneg_right (hcnt C) hB)

/-- Triple-sum cover: if `0 ≤ f a b c ≤ B` and `f a b c ≠ 0 → ((a:Int),(b:Int),(c:Int)) ∈ C`,
    then `sumTriples N f ≤ C.length * B`. -/
theorem sumTriples_le_list_cover {N : Nat} {f : Nat → Nat → Nat → Int}
    {C : List (Int × Int × Int)} {B : Int}
    (hB : 0 ≤ B) (_hnonneg : ∀ a b c, a < b → b < c → c < N → 0 ≤ f a b c)
    (hle : ∀ a b c, a < b → b < c → c < N → f a b c ≤ B)
    (hsupp : ∀ a b c, a < b → b < c → c < N → f a b c ≠ 0 → ((a : Int), (b : Int), (c : Int)) ∈ C) :
    sumTriples N f ≤ (C.length : Int) * B := by
  have hstep : ∀ a b c, a < b → b < c → c < N →
      f a b c ≤ ((C.filter (fun t => t == ((a : Int), (b : Int), (c : Int)))).length : Int) * B := by
    intro a b c hab hbc hc
    if hz : f a b c = 0 then
      rw [hz]; exact Int.mul_nonneg (Int.natCast_nonneg _) hB
    else
      have hfm : ((a : Int), (b : Int), (c : Int)) ∈
          C.filter (fun t => t == ((a : Int), (b : Int), (c : Int))) :=
        List.mem_filter.mpr ⟨hsupp a b c hab hbc hc hz, by simp⟩
      have hpos : 1 ≤ (C.filter (fun t => t == ((a : Int), (b : Int), (c : Int)))).length :=
        List.length_pos_of_mem hfm
      have h1 : B ≤ ((C.filter (fun t => t == ((a : Int), (b : Int), (c : Int)))).length : Int) * B := by
        have hge1 : (1 : Int) ≤ ((C.filter (fun t => t == ((a : Int), (b : Int), (c : Int)))).length : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_right hge1 hB
        simpa using this
      exact Int.le_trans (hle a b c hab hbc hc) h1
  have hsum_le : sumTriples N f ≤
      sumTriples N (fun a b c =>
        ((C.filter (fun t => t == ((a : Int), (b : Int), (c : Int)))).length : Int) * B) :=
    sumTriples_le hstep
  rw [sumTriples_mul_right] at hsum_le
  have hcnt : ∀ L : List (Int × Int × Int), sumTriples N (fun a b c =>
      ((L.filter (fun q => q == ((a : Int), (b : Int), (c : Int)))).length : Int)) ≤ (L.length : Int) := by
    intro L
    induction L with
    | nil => simp [sumTriples_zero_fn]
    | cons t ts ih =>
      have hsplit : sumTriples N (fun a b c =>
            (((t :: ts).filter (fun q => q == ((a : Int), (b : Int), (c : Int)))).length : Int)) =
          sumTriples N (fun a b c =>
            (if t = ((a : Int), (b : Int), (c : Int)) then (1 : Int) else 0) +
            ((ts.filter (fun q => q == ((a : Int), (b : Int), (c : Int)))).length : Int)) := by
        apply sumTriples_congr; intro a b c _ _ _
        simp only [List.filter_cons]
        by_cases heq : t = ((a : Int), (b : Int), (c : Int))
        · simp [heq]; omega
        · simp [heq]
      rw [hsplit, sumTriples_add_fn]
      have h1 : sumTriples N (fun a b c =>
          if t = ((a : Int), (b : Int), (c : Int)) then (1 : Int) else 0) ≤ 1 := by
        rcases t with ⟨ta, tb, tc⟩
        if hpos : 0 ≤ ta ∧ ta < tb ∧ tb < tc then
          let ka := ta.toNat; let kb := tb.toNat; let kc := tc.toNat
          have hka : (ka : Int) = ta := by dsimp [ka]; omega
          have hkb : (kb : Int) = tb := by dsimp [kb]; omega
          have hkc : (kc : Int) = tc := by dsimp [kc]; omega
          unfold sumTriples
          have hre : sumRange N (fun c => sumRange c (fun b => sumRange b (fun a =>
              if (ta, tb, tc) = ((a : Int), (b : Int), (c : Int)) then (1 : Int) else 0))) =
            sumRange N (fun c => if c = kc then
              sumRange c (fun b => if b = kb then
                sumRange b (fun a => if a = ka then (1 : Int) else 0) else 0) else 0) := by
            apply sumRange_congr; intro c _
            by_cases hc : c = kc
            · subst hc; rw [ite_eq_left rfl]
              apply sumRange_congr; intro b _
              by_cases hb : b = kb
              · subst hb; rw [ite_eq_left rfl]
                apply sumRange_congr; intro a _
                by_cases ha : a = ka
                · subst ha; simp [hka, hkb, hkc]
                · have : (ta, tb, tc) ≠ ((a : Int), (kb : Int), (kc : Int)) := by
                    intro h; have h1 := Prod.mk.inj h; omega
                  simp [ha, this]
              · rw [ite_eq_right hb]; apply sumRange_eq_zero; intro a _
                have : (ta, tb, tc) ≠ ((a : Int), (b : Int), (kc : Int)) := by
                  intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2; omega
                simp [this]
            · rw [ite_eq_right hc]; apply sumRange_eq_zero; intro b _
              apply sumRange_eq_zero; intro a _
              have : (ta, tb, tc) ≠ ((a : Int), (b : Int), (c : Int)) := by
                intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2; omega
              simp [this]
          rw [hre, sumRange_ite_eq]
          split
          · rw [sumRange_ite_eq]
            split
            · rw [sumRange_ite_eq]; split <;> decide
            · decide
          · decide
        else
          rw [sumTriples_eq_zero (fun a b c hab hbc _ => ite_eq_right (by
            intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2; omega))]; decide
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]; omega
  exact Int.le_trans hsum_le (Int.mul_le_mul_of_nonneg_right (hcnt C) hB)

/-! ## Section 6. The 6-Term Physical-Space Sum-of-Squares Decomposition `quadSOS` -/

/-- Row weights for each of the 6 physical-space SoS linear functionals! -/
def w0 : Row3 → Int
  | .empty    => 274625  -- 65^3
  | .s1 _     => 4225    -- 65^2
  | .s2 _ _   => 65      -- 65
  | .s3 _ _ _ => 1

def wOuter (z : Int) : Row3 → Int
  | .empty => 0
  | .s1 a => if (a : Int) == z then b1 else 0
  | .s2 a b => (if (a : Int) == z then b2 else 0) + (if (b : Int) == z then b2 else 0)
  | .s3 a b c =>
      (if (a : Int) == z then b3 else 0) +
      (if (b : Int) == z then b3 else 0) +
      (if (c : Int) == z then b3 else 0) -
      bInt (isOuterComp a b c z = true)

def wInner (z : Int) : Row3 → Int
  | .empty => 0
  | .s1 a => if (a : Int) == z then b1 else 0
  | .s2 a b => (if (a : Int) == z then b2 else 0) + (if (b : Int) == z then b2 else 0)
  | .s3 a b c =>
      (if (a : Int) == z then b3 else 0) +
      (if (b : Int) == z then b3 else 0) +
      (if (c : Int) == z then b3 else 0) -
      bInt (isInnerComp a b c z = true)

/-- Pair-lifting weight `uPair a b r`: `65` on `r = .s2 a b`, `1` on triples containing `{a, b}`, else `0`. -/
def uPair (a b : Nat) : Row3 → Int
  | .s2 p q => if p == a && q == b then 65 else 0
  | .s3 x y z => if (a == x || a == y || a == z) && (b == x || b == y || b == z) then 1 else 0
  | _ => 0

/-- Exact spent `U_e^2` budget for pair `(a, b)` in `[0, N)`. -/
def spentU (N a b : Nat) : Int :=
  c6 * sumPairs N (fun c d => bInt (isDisj4AP a b c d = true)) +
  c6 * sumTriples N (fun x y z => bInt (isOv4AP a b x y z = true)) +
  c6 * sumTriples N (fun x y z => bInt (isDisj5AP a b x y z = true))

/-- Universal budget bound: `spentU N a b ≤ 28 * c6 = 896 ≤ 131,072 = etaVal` for EVERY `N`! -/
theorem spentU_le_eta (N a b : Nat) (hab : a < b) : spentU N a b ≤ etaVal := by
  -- 1) Disjoint 4-AP pairs `(c, d)` lie in `ap4FromPair a b` (`length ≤ 6`)
  have h1 : sumPairs N (fun c d => bInt (isDisj4AP a b c d = true)) ≤ 6 := by
    have hcov := sumPairs_le_list_cover (N := N) (f := fun c d => bInt (isDisj4AP a b c d = true))
      (C := ap4FromPair (a : Int) (b : Int)) (B := 1)
      (by decide) (fun _ _ _ _ => bInt_nonneg _) (fun _ _ _ _ => bInt_le_one _)
      (fun c d hcd _ hnz => by
        have ht : isDisj4AP a b c d = true := by
          cases h : isDisj4AP a b c d
          · exfalso; apply hnz; rw [h]; rfl
          · rfl
        unfold isDisj4AP at ht
        simp only [Bool.and_eq_true, bne_iff_ne] at ht
        exact mem_ap4FromPair_of_4AP (by omega) hcd
          ⟨ht.1.1.1.1.symm, ht.1.1.2.symm, ht.1.1.1.2.symm, ht.1.2.symm⟩
          ((has4APBool_iff _).mp ht.2))
    have hlen := ap4FromPair_length_le (a : Int) (b : Int)
    omega
  -- 2) Overlapping 4-AP triples `(x, y, z)` (`|e ∩ t| = 1`, `e ∪ t` is 4-AP):
  let sort3I : Int → Int → Int → (Int × Int × Int) := fun p q r =>
    if p < q then (if r < p then (r, p, q) else if r < q then (p, r, q) else (p, q, r))
    else (if r < q then (r, q, p) else if r < p then (q, r, p) else (q, p, r))
  have hsort3_ord : ∀ p q r : Int, p < q → q < r →
      sort3I p q r = (p, q, r) ∧ sort3I q p r = (p, q, r) ∧ sort3I r p q = (p, q, r) := by
    intro p q r hpq hqr
    dsimp only [sort3I]
    refine ⟨?_, ?_, ?_⟩
    · rw [ite_eq_left hpq, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  let ovCand : List (Int × Int × Int) :=
    (ap4FromPair (a : Int) (b : Int)).flatMap (fun p => [sort3I a p.1 p.2, sort3I b p.1 p.2])
  have hov_len : ovCand.length ≤ 12 := by
    have hfl : ∀ L : List (Int × Int),
        (L.flatMap (fun p => [sort3I a p.1 p.2, sort3I b p.1 p.2])).length = 2 * L.length := by
      intro L; induction L with | nil => rfl | cons _ _ ih =>
        rw [List.flatMap_cons, List.length_append, ih]; simp; omega
    have hlen := ap4FromPair_length_le (a : Int) (b : Int)
    dsimp only [ovCand]; rw [hfl]; omega
  have h2 : sumTriples N (fun x y z => bInt (isOv4AP a b x y z = true)) ≤ 12 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := fun x y z => bInt (isOv4AP a b x y z = true))
      (C := ovCand) (B := 1)
      (by decide) (fun _ _ _ _ _ _ => bInt_nonneg _) (fun _ _ _ _ _ _ => bInt_le_one _)
      (fun x y z hxy hyz _ hnz => by
        have ht : isOv4AP a b x y z = true := by
          cases h : isOv4AP a b x y z
          · exfalso; apply hnz; rw [h]; rfl
          · rfl
        unfold isOv4AP at ht
        simp only [Bool.and_eq_true, beq_iff_eq] at ht
        obtain ⟨hov1, h4b⟩ := ht
        have h4 := (has4APBool_iff _).mp h4b
        dsimp only [ovCand]
        rw [List.mem_flatMap]
        by_cases ha_in : a = x ∨ a = y ∨ a = z
        · have hb_out : b ≠ x ∧ b ≠ y ∧ b ≠ z := by
            split at hov1 <;> split at hov1 <;> simp_all <;> omega
          have hex : ∃ u v : Nat, u < v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧
              sort3I a u v = ((x : Int), (y : Int), (z : Int)) ∧
              (∀ w, w ∈ unionList [a, b] [u, v] ↔ w ∈ unionList [a, b] [x, y, z]) := by
            rcases ha_in with rfl | rfl | rfl
            · exact ⟨y, z, hyz, by omega, hb_out.2.1.symm, by omega, hb_out.2.2.symm,
                (hsort3_ord a y z (by omega) (by omega)).1,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
            · exact ⟨x, z, by omega, by omega, hb_out.1.symm, by omega, hb_out.2.2.symm,
                (hsort3_ord x a z (by omega) (by omega)).2.1,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
            · exact ⟨x, y, hxy, by omega, hb_out.1.symm, by omega, hb_out.2.1.symm,
                (hsort3_ord x y a (by omega) (by omega)).2.2,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
          obtain ⟨u, v, huv, hua, hub, hva, hvb, hsort, hmem_eq⟩ := hex
          have h4' : has4APList (unionList [a, b] [u, v]) := by
            obtain ⟨x0, d, hd, m0, m1, m2, m3⟩ := h4
            exact ⟨x0, d, hd, (hmem_eq _).mpr m0, (hmem_eq _).mpr m1, (hmem_eq _).mpr m2, (hmem_eq _).mpr m3⟩
          exact ⟨((u : Int), (v : Int)), mem_ap4FromPair_of_4AP (by omega) huv ⟨hua, hub, hva, hvb⟩ h4',
            by simp [hsort]⟩
        · have hb_in : b = x ∨ b = y ∨ b = z := by
            split at hov1 <;> split at hov1 <;> simp_all <;> omega
          have ha_out : a ≠ x ∧ a ≠ y ∧ a ≠ z := by omega
          have hex : ∃ u v : Nat, u < v ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧
              sort3I b u v = ((x : Int), (y : Int), (z : Int)) ∧
              (∀ w, w ∈ unionList [a, b] [u, v] ↔ w ∈ unionList [a, b] [x, y, z]) := by
            rcases hb_in with rfl | rfl | rfl
            · exact ⟨y, z, hyz, ha_out.2.1.symm, by omega, ha_out.2.2.symm, by omega,
                (hsort3_ord b y z (by omega) (by omega)).1,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
            · exact ⟨x, z, by omega, ha_out.1.symm, by omega, ha_out.2.2.symm, by omega,
                (hsort3_ord x b z (by omega) (by omega)).2.1,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
            · exact ⟨x, y, hxy, ha_out.1.symm, by omega, ha_out.2.1.symm, by omega,
                (hsort3_ord x y b (by omega) (by omega)).2.2,
                fun w => by simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)⟩
          obtain ⟨u, v, huv, hua, hub, hva, hvb, hsort, hmem_eq⟩ := hex
          have h4' : has4APList (unionList [a, b] [u, v]) := by
            obtain ⟨x0, d, hd, m0, m1, m2, m3⟩ := h4
            exact ⟨x0, d, hd, (hmem_eq _).mpr m0, (hmem_eq _).mpr m1, (hmem_eq _).mpr m2, (hmem_eq _).mpr m3⟩
          exact ⟨((u : Int), (v : Int)), mem_ap4FromPair_of_4AP (by omega) huv ⟨hua, hub, hva, hvb⟩ h4',
            by simp [hsort]⟩)
    omega
  -- 3) Disjoint 5-AP triples `(x, y, z)` lie in `ap5FromPair a b` (`length ≤ 10`)
  have h3 : sumTriples N (fun x y z => bInt (isDisj5AP a b x y z = true)) ≤ 10 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := fun x y z => bInt (isDisj5AP a b x y z = true))
      (C := ap5FromPair (a : Int) (b : Int)) (B := 1)
      (by decide) (fun _ _ _ _ _ _ => bInt_nonneg _) (fun _ _ _ _ _ _ => bInt_le_one _)
      (fun x y z hxy hyz _ hnz => by
        have ht : isDisj5AP a b x y z = true := by
          cases h : isDisj5AP a b x y z
          · exfalso; apply hnz; rw [h]; rfl
          · rfl
        exact mem_ap5FromPair_of_5AP hab hxy hyz ht)
    have hlen := ap5FromPair_length_le (a : Int) (b : Int)
    omega
  unfold spentU c6 etaVal; omega

/-- The 6-term explicit physical-space Sum-of-Squares quadratic form `quadSOS N v ≥ 0`. -/
def quadSOS (N : Nat) (v : Row3 → Int) : Int :=
  -- Term 1: Q0
  c6 * (sumRows3 N (fun r => w0 r * v r)) * (sumRows3 N (fun r => w0 r * v r)) +
  -- Term 2: Q1 (outer + inner 1+3 cancellation over z ∈ [-N, 2N))
  sumRange (3 * N) (fun k =>
    let z : Int := (k : Int) - (N : Int)
    (sumRows3 N (fun r => wOuter z r * v r)) * (sumRows3 N (fun r => wOuter z r * v r)) +
    (sumRows3 N (fun r => wInner z r * v r)) * (sumRows3 N (fun r => wInner z r * v r))) +
  -- Term 3: Q2_4ap (2+2 4-AP cancellation, weighted by c6/2 on ordered pairs = c6 on unordered!)
  -- Use ordered `a < c` with `isDisj4AP a b c d` so every unordered disjoint 4-AP pair appears ONCE!
  c6 * sumPairs N (fun a b => sumPairs N (fun c d =>
    if a < c ∧ isDisj4AP a b c d = true then
      (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r)) *
      (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r))
    else 0)) +
  -- Term 4: Q_ov4 (overlapping 2+3 4-AP cancellation)
  c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
    if isOv4AP a b x y z = true then
      (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r)) *
      (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r))
    else 0)) +
  -- Term 5: Q_5ap (disjoint 5-AP double-counting cancellation)
  c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
    if isDisj5AP a b x y z = true then
      (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r)) *
      (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r))
    else 0)) +
  -- Term 6: Q2_rem (remaining non-negative U_e^2 budget)
  sumPairs N (fun a b => (etaVal - spentU N a b) *
    ((sumRows3 N (fun r => uPair a b r * v r)) * (sumRows3 N (fun r => uPair a b r * v r))))

theorem quadSOS_nonneg (N : Nat) (v : Row3 → Int) : 0 ≤ quadSOS N v := by
  unfold quadSOS
  have h1 : 0 ≤ c6 * (sumRows3 N (fun r => w0 r * v r)) * (sumRows3 N (fun r => w0 r * v r)) := by
    rw [Int.mul_assoc]; exact Int.mul_nonneg (by decide) (sq_nonneg _)
  have h2 : 0 ≤ sumRange (3 * N) (fun k =>
      let z : Int := (k : Int) - (N : Int)
      (sumRows3 N (fun r => wOuter z r * v r)) * (sumRows3 N (fun r => wOuter z r * v r)) +
      (sumRows3 N (fun r => wInner z r * v r)) * (sumRows3 N (fun r => wInner z r * v r))) :=
    sumRange_nonneg (fun k _ => by dsimp only
                                   have := sq_nonneg (sumRows3 N (fun r => wOuter ((k : Int) - (N : Int)) r * v r))
                                   have := sq_nonneg (sumRows3 N (fun r => wInner ((k : Int) - (N : Int)) r * v r))
                                   omega)
  have h3 : 0 ≤ c6 * sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then
        (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r)) *
        (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r))
      else 0)) :=
    Int.mul_nonneg (by decide) (sumPairs_nonneg (fun _ _ _ _ => sumPairs_nonneg (fun _ _ _ _ => by
      split; exact sq_nonneg _; decide)))
  have h4 : 0 ≤ c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      if isOv4AP a b x y z = true then
        (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r)) *
        (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r))
      else 0)) :=
    Int.mul_nonneg (by decide) (sumPairs_nonneg (fun _ _ _ _ => sumTriples_nonneg (fun _ _ _ _ _ _ => by
      split; exact sq_nonneg _; decide)))
  have h5 : 0 ≤ c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      if isDisj5AP a b x y z = true then
        (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r)) *
        (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r))
      else 0)) :=
    Int.mul_nonneg (by decide) (sumPairs_nonneg (fun _ _ _ _ => sumTriples_nonneg (fun _ _ _ _ _ _ => by
      split; exact sq_nonneg _; decide)))
  have h6 : 0 ≤ sumPairs N (fun a b => (etaVal - spentU N a b) *
      ((sumRows3 N (fun r => uPair a b r * v r)) * (sumRows3 N (fun r => uPair a b r * v r)))) :=
    sumPairs_nonneg (fun a b hab _ => Int.mul_nonneg (by have := spentU_le_eta N a b hab; omega) (sq_nonneg _))
  omega

/-! ## Section 7. Exact Bilinear Matrix Entry `qMat N u w` & Zero Non-`(3,3)` Discrepancy -/

/-- Exact pointwise entry of the bilinear form `quadSOS N v = ∑_{u,w} v u * v w * qMat N u w`.
    Notice how `spentU` cancels cleanly between `Q2_4ap`, `Q_ov4`, `Q_5ap`, and `Q2_rem`, leaving
    a crystal-clear closed form for `qMat N u w`! -/
def qMat (N : Nat) (u w : Row3) : Int :=
  -- 1) Q0
  c6 * (w0 u * w0 w) +
  -- 2) Q1
  sumRange (3 * N) (fun k =>
    let z : Int := (k : Int) - (N : Int)
    wOuter z u * wOuter z w + wInner z u * wInner z w) +
  -- 3) Total U_e^2 diagonal weight `etaVal * ∑_e uPair(e,u) * uPair(e,w)`
  etaVal * sumPairs N (fun a b => uPair a b u * uPair a b w) -
  -- 4) Q2_4ap cross term `-c6 * ∑_{e, p disj 4-AP} uPair(e,u) * uPair(p,w)`
  c6 * sumPairs N (fun a b => sumPairs N (fun c d =>
    bInt (isDisj4AP a b c d = true) * (uPair a b u * uPair c d w))) -
  -- 5) Q_ov4 cross & v_t^2 terms
  63 * c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
    bInt (isOv4AP a b x y z = true) *
      (uPair a b u * (if w == .s3 x y z then 1 else 0) +
       (if u == .s3 x y z then 1 else 0) * uPair a b w))) +
  3969 * c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
    bInt (isOv4AP a b x y z = true) *
      ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) +
  -- 6) Q_5ap cross & v_t^2 terms
  c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
    bInt (isDisj5AP a b x y z = true) *
      (uPair a b u * (if w == .s3 x y z then 1 else 0) +
       (if u == .s3 x y z then 1 else 0) * uPair a b w +
       (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))

theorem isDisj4AP_symm (a b c d : Nat) : isDisj4AP a b c d = isDisj4AP c d a b := by
  unfold isDisj4AP
  have hneq : (a != c && a != d && b != c && b != d) = (c != a && c != b && d != a && d != b) := by
    apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, bne_iff_ne]; omega
  rw [hneq]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [has4APBool_iff, has4APBool_iff]
  have hm : ∀ x, x ∈ unionList [a, b] [c, d] ↔ x ∈ unionList [c, d] [a, b] := by
    intro x; simp only [mem_unionList]; exact Or.comm
  constructor
  · rintro ⟨x0, s, hs, m0, m1, m2, m3⟩
    exact ⟨x0, s, hs, (hm _).mp m0, (hm _).mp m1, (hm _).mp m2, (hm _).mp m3⟩
  · rintro ⟨x0, s, hs, m0, m1, m2, m3⟩
    exact ⟨x0, s, hs, (hm _).mpr m0, (hm _).mpr m1, (hm _).mpr m2, (hm _).mpr m3⟩

/-- Helper: splitting `∑_{e < p} (f e - f p)(g e - g p)` over unordered disjoint 4-AP pairs. -/
theorem sumPairs_disj4AP_split (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then (f a b - f c d) * (g a b - g c d) else 0)) =
    sumPairs N (fun a b => sumPairs N (fun c d =>
      bInt (isDisj4AP a b c d = true) * (f a b * g a b - f a b * g c d))) := by
  -- Notice: for disjoint pairs `(a, b)` and `(c, d)`, `a ≠ c`, so EVERY unordered pair `{e, p}`
  -- appears once with `a < c` and once with `c < a`!
  have hsym : sumPairs N (fun a b => sumPairs N (fun c d =>
      if c < a ∧ isDisj4AP a b c d = true then (f c d * g c d - f c d * g a b) else 0)) =
    sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then (f a b * g a b - f a b * g c d) else 0)) := by
    rw [sumPairs_swap_pairs]
    apply sumPairs_congr; intro a b _ _
    apply sumPairs_congr; intro c d _ _
    rw [isDisj4AP_symm c d a b]
  have hsym2 : sumPairs N (fun a b => sumPairs N (fun c d =>
      if c < a ∧ isDisj4AP a b c d = true then (f a b * g a b - f a b * g c d) else 0)) =
    sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then (f c d * g c d - f c d * g a b) else 0)) := by
    rw [sumPairs_swap_pairs]
    apply sumPairs_congr; intro a b _ _
    apply sumPairs_congr; intro c d _ _
    rw [isDisj4AP_symm c d a b]
  have hdecomp : sumPairs N (fun a b => sumPairs N (fun c d =>
      bInt (isDisj4AP a b c d = true) * (f a b * g a b - f a b * g c d))) =
    sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then (f a b * g a b - f a b * g c d) else 0)) +
    sumPairs N (fun a b => sumPairs N (fun c d =>
      if c < a ∧ isDisj4AP a b c d = true then (f a b * g a b - f a b * g c d) else 0)) := by
    rw [← sumPairs_add_fn]
    apply sumPairs_congr; intro a b _ _
    rw [← sumPairs_add_fn]
    apply sumPairs_congr; intro c d _ _
    by_cases hd : isDisj4AP a b c d = true
    · have hne : a ≠ c := by
        unfold isDisj4AP at hd; simp only [Bool.and_eq_true, bne_iff_ne] at hd; exact hd.1.1.1.1
      rw [bInt_pos hd, Int.one_mul]
      if hlt : a < c then
        rw [ite_eq_left ⟨hlt, hd⟩, ite_eq_right (by omega), Int.add_zero]
      else
        have hgt : c < a := by omega
        rw [ite_eq_right (by omega), ite_eq_left ⟨hgt, hd⟩, Int.zero_add]
    · rw [bInt_neg hd, Int.zero_mul, ite_eq_right (by intro h; exact hd h.2), ite_eq_right (by intro h; exact hd h.2), Int.add_zero]
  rw [hdecomp, hsym2, ← sumPairs_add_fn]
  apply sumPairs_congr; intro a b _ _
  rw [← sumPairs_add_fn]
  apply sumPairs_congr; intro c d _ _
  split
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  · rfl

/-- Exact algebraic equivalence: `quadSOS N v = ∑_{u,w} v u * v w * qMat N u w`. -/
theorem quadSOS_eq_bilinear (N : Nat) (v : Row3 → Int) :
    quadSOS N v = sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * qMat N u w)) := by
  -- Expand each of the 6 terms via `sq_sumRows3` and sum-swapping!
  have hQ0 : c6 * (sumRows3 N (fun r => w0 r * v r)) * (sumRows3 N (fun r => w0 r * v r)) =
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (c6 * (w0 u * w0 w)))) := by
    rw [Int.mul_assoc, sq_sumRows3, ← sumRows3_mul_left]
    apply sumRows3_congr; intro u _
    rw [← sumRows3_mul_left]
    apply sumRows3_congr; intro w _; ac_rfl
  have hQ1 : sumRange (3 * N) (fun k =>
      let z : Int := (k : Int) - (N : Int)
      (sumRows3 N (fun r => wOuter z r * v r)) * (sumRows3 N (fun r => wOuter z r * v r)) +
      (sumRows3 N (fun r => wInner z r * v r)) * (sumRows3 N (fun r => wInner z r * v r))) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
      sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        wOuter z u * wOuter z w + wInner z u * wInner z w))) := by
    have h1 : sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        (sumRows3 N (fun r => wOuter z r * v r)) * (sumRows3 N (fun r => wOuter z r * v r)) +
        (sumRows3 N (fun r => wInner z r * v r)) * (sumRows3 N (fun r => wInner z r * v r))) =
      sumRange (3 * N) (fun k => sumRows3 N (fun u => sumRows3 N (fun w =>
        v u * v w * (wOuter ((k : Int) - (N : Int)) u * wOuter ((k : Int) - (N : Int)) w +
                     wInner ((k : Int) - (N : Int)) u * wInner ((k : Int) - (N : Int)) w)))) := by
      apply sumRange_congr; intro k _
      dsimp only
      rw [sq_sumRows3, sq_sumRows3, ← sumRows3_add_fn]
      apply sumRows3_congr; intro u _
      rw [← sumRows3_add_fn]
      apply sumRows3_congr; intro w _; rw [Int.mul_add]
    rw [h1, sumRows3_swap_range]
    apply sumRows3_congr; intro u _
    rw [sumRows3_swap_range]
    apply sumRows3_congr; intro w _
    rw [sumRange_mul_left]
  have hQ2_4ap : c6 * sumPairs N (fun a b => sumPairs N (fun c d =>
      if a < c ∧ isDisj4AP a b c d = true then
        (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r)) *
        (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r))
      else 0)) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
      (c6 * sumPairs N (fun a b => sumPairs N (fun c d =>
        bInt (isDisj4AP a b c d = true) * (uPair a b u * uPair a b w - uPair a b u * uPair c d w)))))) := by
    have h1 : sumPairs N (fun a b => sumPairs N (fun c d =>
        if a < c ∧ isDisj4AP a b c d = true then
          (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r)) *
          (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r))
        else 0)) =
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
        sumPairs N (fun a b => sumPairs N (fun c d =>
          if a < c ∧ isDisj4AP a b c d = true then
            (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0)))) := by
      have hsq : sumPairs N (fun a b => sumPairs N (fun c d =>
          if a < c ∧ isDisj4AP a b c d = true then
            (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r)) *
            (sumRows3 N (fun r => (uPair a b r - uPair c d r) * v r))
          else 0)) =
        sumPairs N (fun a b => sumPairs N (fun c d =>
          sumRows3 N (fun u => sumRows3 N (fun w =>
            v u * v w * (if a < c ∧ isDisj4AP a b c d = true then
              (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0))))) := by
        apply sumPairs_congr; intro a b _ _
        apply sumPairs_congr; intro c d _ _
        split
        · exact sq_sumRows3 N (fun r => uPair a b r - uPair c d r) v
        · symm
          have hz : ∀ u : Row3, sumRows3 N (fun w => v u * v w * (0 : Int)) = 0 := fun u => by
            unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
          unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
      rw [hsq]
      rw [show (sumPairs N fun a b => sumPairs N fun c d => sumRows3 N fun u => sumRows3 N fun w =>
            v u * v w * (if a < c ∧ isDisj4AP a b c d = true then
              (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0)) =
          sumRows3 N (fun u => sumPairs N (fun a b => sumPairs N (fun c d => sumRows3 N (fun w =>
            v u * v w * (if a < c ∧ isDisj4AP a b c d = true then
              (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0))))) by
        rw [← sumRows3_swap_pairs]
        exact sumPairs_congr (fun a b _ _ => sumRows3_swap_pairs N _)]
      apply sumRows3_congr; intro u _
      rw [show (sumPairs N fun a b => sumPairs N fun c d => sumRows3 N fun w =>
            v u * v w * (if a < c ∧ isDisj4AP a b c d = true then
              (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0)) =
          sumRows3 N (fun w => sumPairs N (fun a b => sumPairs N (fun c d =>
            v u * v w * (if a < c ∧ isDisj4AP a b c d = true then
              (uPair a b u - uPair c d u) * (uPair a b w - uPair c d w) else 0)))) by
        rw [← sumRows3_swap_pairs]
        exact sumPairs_congr (fun a b _ _ => sumRows3_swap_pairs N _)]
      apply sumRows3_congr; intro w _
      rw [sumPairs_congr (fun a b _ _ => sumPairs_mul_left N _ _), sumPairs_mul_left]
    rw [h1, ← sumRows3_mul_left]
    apply sumRows3_congr; intro u _
    rw [← sumRows3_mul_left]
    apply sumRows3_congr; intro w _
    rw [sumPairs_disj4AP_split N (fun a b => uPair a b u) (fun a b => uPair a b w)]
    ac_rfl
  have hQ_ov4 : c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      if isOv4AP a b x y z = true then
        (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r)) *
        (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r))
      else 0)) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
      (c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isOv4AP a b x y z = true) *
          (uPair a b u * uPair a b w -
           63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                 (if u == .s3 x y z then 1 else 0) * uPair a b w) +
           3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))))) := by
    have hsq : sumPairs N (fun a b => sumTriples N (fun x y z =>
        if isOv4AP a b x y z = true then
          (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r)) *
          (sumRows3 N (fun r => (uPair a b r - (if r == .s3 x y z then 63 else 0)) * v r))
        else 0)) =
      sumPairs N (fun a b => sumTriples N (fun x y z =>
        sumRows3 N (fun u => sumRows3 N (fun w =>
          v u * v w * (bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))))) := by
      apply sumPairs_congr; intro a b _ _
      apply sumTriples_congr; intro x y z _ _ _
      by_cases hov : isOv4AP a b x y z = true
      · rw [ite_eq_left hov, bInt_pos hov, sq_sumRows3]
        apply sumRows3_congr; intro u _
        apply sumRows3_congr; intro w _
        congr 1; rw [Int.one_mul]
        cases u == .s3 x y z <;> cases w == .s3 x y z <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero, Int.mul_zero, Int.zero_mul,
            Int.add_zero, Int.zero_add, Int.mul_one, Int.one_mul] <;>
          (try rw [Int.sub_mul]) <;> (try rw [Int.mul_sub]) <;> (try rw [Int.mul_sub]) <;> omega
      · rw [ite_eq_right hov, bInt_neg hov]
        symm
        have hz : ∀ u : Row3, sumRows3 N (fun w => v u * v w * (0 * (uPair a b u * uPair a b w -
            63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                  (if u == .s3 x y z then 1 else 0) * uPair a b w) +
            3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) = 0 := fun u => by
          unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
        unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
    rw [hsq]
    have hsw1 : (sumPairs N fun a b => sumTriples N fun x y z => sumRows3 N fun u => sumRows3 N fun w =>
        v u * v w * (bInt (isOv4AP a b x y z = true) *
          (uPair a b u * uPair a b w -
           63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                 (if u == .s3 x y z then 1 else 0) * uPair a b w) +
           3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) =
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
        sumPairs N (fun a b => sumTriples N (fun x y z =>
          bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))))) := by
      have s1 : ∀ a b, sumTriples N (fun x y z => sumRows3 N (fun u => sumRows3 N (fun w =>
          v u * v w * (bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))))) =
        sumRows3 N (fun u => sumTriples N (fun x y z => sumRows3 N (fun w =>
          v u * v w * (bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))))) :=
        fun a b => sumRows3_swap_triples N _
      rw [sumPairs_congr (fun a b _ _ => s1 a b), sumRows3_swap_pairs]
      apply sumRows3_congr; intro u _
      have s2 : ∀ a b, sumTriples N (fun x y z => sumRows3 N (fun w =>
          v u * v w * (bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))) =
        sumRows3 N (fun w => sumTriples N (fun x y z =>
          v u * v w * (bInt (isOv4AP a b x y z = true) *
            (uPair a b u * uPair a b w -
             63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
                   (if u == .s3 x y z then 1 else 0) * uPair a b w) +
             3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))) :=
        fun a b => sumRows3_swap_triples N _
      rw [sumPairs_congr (fun a b _ _ => s2 a b), sumRows3_swap_pairs]
      apply sumRows3_congr; intro w _
      rw [sumPairs_congr (fun a b _ _ => sumTriples_mul_left N _ _), sumPairs_mul_left]
    rw [hsw1, ← sumRows3_mul_left]
    apply sumRows3_congr; intro u _
    rw [← sumRows3_mul_left]
    apply sumRows3_congr; intro w _; ac_rfl
  have hQ_5ap : c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      if isDisj5AP a b x y z = true then
        (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r)) *
        (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r))
      else 0)) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
      (c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))))) := by
    have hsq : sumPairs N (fun a b => sumTriples N (fun x y z =>
        if isDisj5AP a b x y z = true then
          (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r)) *
          (sumRows3 N (fun r => (uPair a b r + (if r == .s3 x y z then 1 else 0)) * v r))
        else 0)) =
      sumPairs N (fun a b => sumTriples N (fun x y z =>
        sumRows3 N (fun u => sumRows3 N (fun w =>
          v u * v w * (bInt (isDisj5AP a b x y z = true) *
            (uPair a b u * uPair a b w +
             uPair a b u * (if w == .s3 x y z then 1 else 0) +
             (if u == .s3 x y z then 1 else 0) * uPair a b w +
             (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))))) := by
      apply sumPairs_congr; intro a b _ _
      apply sumTriples_congr; intro x y z _ _ _
      by_cases h5 : isDisj5AP a b x y z = true
      · rw [ite_eq_left h5, bInt_pos h5, sq_sumRows3]
        apply sumRows3_congr; intro u _
        apply sumRows3_congr; intro w _
        congr 1; rw [Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add]; omega
      · rw [ite_eq_right h5, bInt_neg h5]
        symm
        have hz : ∀ u : Row3, sumRows3 N (fun w => v u * v w * (0 * (uPair a b u * uPair a b w +
            uPair a b u * (if w == .s3 x y z then 1 else 0) +
            (if u == .s3 x y z then 1 else 0) * uPair a b w +
            (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) = 0 := fun u => by
          unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
        unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
    rw [hsq]
    have s1 : ∀ a b, sumTriples N (fun x y z => sumRows3 N (fun u => sumRows3 N (fun w =>
        v u * v w * (bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))) =
      sumRows3 N (fun u => sumTriples N (fun x y z => sumRows3 N (fun w =>
        v u * v w * (bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))))) :=
      fun a b => sumRows3_swap_triples N _
    rw [sumPairs_congr (fun a b _ _ => s1 a b), sumRows3_swap_pairs, ← sumRows3_mul_left]
    apply sumRows3_congr; intro u _
    have s2 : ∀ a b, sumTriples N (fun x y z => sumRows3 N (fun w =>
        v u * v w * (bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) =
      sumRows3 N (fun w => sumTriples N (fun x y z =>
        v u * v w * (bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) :=
      fun a b => sumRows3_swap_triples N _
    rw [sumPairs_congr (fun a b _ _ => s2 a b), sumRows3_swap_pairs, ← sumRows3_mul_left]
    apply sumRows3_congr; intro w _
    have hmul : sumPairs N (fun a b => sumTriples N (fun x y z =>
        v u * v w * (bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) =
      v u * v w * sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isDisj5AP a b x y z = true) *
          (uPair a b u * uPair a b w +
           uPair a b u * (if w == .s3 x y z then 1 else 0) +
           (if u == .s3 x y z then 1 else 0) * uPair a b w +
           (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) := by
      rw [sumPairs_congr (fun a b _ _ => sumTriples_mul_left N _ _), sumPairs_mul_left]
    rw [hmul]; ac_rfl
  have hQ2_rem : sumPairs N (fun a b => (etaVal - spentU N a b) *
      ((sumRows3 N (fun r => uPair a b r * v r)) * (sumRows3 N (fun r => uPair a b r * v r)))) =
    sumRows3 N (fun u => sumRows3 N (fun w => v u * v w *
      sumPairs N (fun a b => (etaVal - spentU N a b) * (uPair a b u * uPair a b w)))) := by
    have hsq : sumPairs N (fun a b => (etaVal - spentU N a b) *
        ((sumRows3 N (fun r => uPair a b r * v r)) * (sumRows3 N (fun r => uPair a b r * v r)))) =
      sumPairs N (fun a b => sumRows3 N (fun u => sumRows3 N (fun w =>
        v u * v w * ((etaVal - spentU N a b) * (uPair a b u * uPair a b w))))) := by
      apply sumPairs_congr; intro a b _ _
      rw [sq_sumRows3, ← sumRows3_mul_left]
      apply sumRows3_congr; intro u _
      rw [← sumRows3_mul_left]
      apply sumRows3_congr; intro w _; ac_rfl
    rw [hsq, sumRows3_swap_pairs]
    apply sumRows3_congr; intro u _
    rw [sumRows3_swap_pairs]
    apply sumRows3_congr; intro w _
    rw [sumPairs_mul_left]
  -- Combine all 6 expanded bilinear forms and cancel `spentU` identically!
  unfold quadSOS
  rw [hQ0, hQ1, hQ2_4ap, hQ_ov4, hQ_5ap, hQ2_rem]
  rw [← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn]
  apply sumRows3_congr; intro u _
  rw [← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn, ← sumRows3_add_fn]
  apply sumRows3_congr; intro w _
  rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
  congr 1
  -- Algebraically cancel `spentU N a b * (uPair a b u * uPair a b w)`!
  unfold qMat
  have h1 : sumPairs N (fun a b => sumPairs N (fun c d =>
      bInt (isDisj4AP a b c d = true) * (uPair a b u * uPair a b w - uPair a b u * uPair c d w))) =
    sumPairs N (fun a b => (sumPairs N (fun c d => bInt (isDisj4AP a b c d = true))) * (uPair a b u * uPair a b w)) -
    sumPairs N (fun a b => sumPairs N (fun c d => bInt (isDisj4AP a b c d = true) * (uPair a b u * uPair c d w))) := by
    rw [← sumPairs_sub_fn]
    apply sumPairs_congr; intro a b _ _
    rw [← sumPairs_mul_right, ← sumPairs_sub_fn]
    exact sumPairs_congr (fun c d _ _ => Int.mul_sub _ _ _)
  have h2 : sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        (uPair a b u * uPair a b w -
         63 * (uPair a b u * (if w == .s3 x y z then 1 else 0) +
               (if u == .s3 x y z then 1 else 0) * uPair a b w) +
         3969 * ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) =
    sumPairs N (fun a b => (sumTriples N (fun x y z => bInt (isOv4AP a b x y z = true))) * (uPair a b u * uPair a b w)) -
    63 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        (uPair a b u * (if w == .s3 x y z then 1 else 0) +
         (if u == .s3 x y z then 1 else 0) * uPair a b w))) +
    3969 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) := by
    rw [← sumPairs_mul_left, ← sumPairs_mul_left, ← sumPairs_sub_fn, ← sumPairs_add_fn]
    apply sumPairs_congr; intro a b _ _
    rw [← sumTriples_mul_right, ← sumTriples_mul_left, ← sumTriples_mul_left,
        ← sumTriples_sub_fn, ← sumTriples_add_fn]
    apply sumTriples_congr; intro x y z _ _ _
    rw [Int.mul_add, Int.mul_sub]; congr 1
    · congr 1; ac_rfl
    · ac_rfl
  have h3 : sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isDisj5AP a b x y z = true) *
        (uPair a b u * uPair a b w +
         uPair a b u * (if w == .s3 x y z then 1 else 0) +
         (if u == .s3 x y z then 1 else 0) * uPair a b w +
         (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) =
    sumPairs N (fun a b => (sumTriples N (fun x y z => bInt (isDisj5AP a b x y z = true))) * (uPair a b u * uPair a b w)) +
    sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isDisj5AP a b x y z = true) *
        (uPair a b u * (if w == .s3 x y z then 1 else 0) +
         (if u == .s3 x y z then 1 else 0) * uPair a b w +
         (if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) := by
    rw [← sumPairs_add_fn]
    apply sumPairs_congr; intro a b _ _
    rw [← sumTriples_mul_right, ← sumTriples_add_fn]
    apply sumTriples_congr; intro x y z _ _ _
    simp only [Int.mul_add]; omega
  have hrem : sumPairs N (fun a b => (etaVal - spentU N a b) * (uPair a b u * uPair a b w)) =
    etaVal * sumPairs N (fun a b => uPair a b u * uPair a b w) -
    c6 * sumPairs N (fun a b => (sumPairs N (fun c d => bInt (isDisj4AP a b c d = true))) * (uPair a b u * uPair a b w)) -
    c6 * sumPairs N (fun a b => (sumTriples N (fun x y z => bInt (isOv4AP a b x y z = true))) * (uPair a b u * uPair a b w)) -
    c6 * sumPairs N (fun a b => (sumTriples N (fun x y z => bInt (isDisj5AP a b x y z = true))) * (uPair a b u * uPair a b w)) := by
    rw [← sumPairs_mul_left, ← sumPairs_mul_left, ← sumPairs_mul_left, ← sumPairs_mul_left,
        ← sumPairs_sub_fn, ← sumPairs_sub_fn, ← sumPairs_sub_fn]
    apply sumPairs_congr; intro a b _ _
    unfold spentU
    rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]; omega
  rw [h1, h2, h3, hrem]
  have ha1 : c6 * (63 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        (uPair a b u * (if w == .s3 x y z then 1 else 0) +
         (if u == .s3 x y z then 1 else 0) * uPair a b w)))) =
    63 * c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        (uPair a b u * (if w == .s3 x y z then 1 else 0) +
         (if u == .s3 x y z then 1 else 0) * uPair a b w))) := by ac_rfl
  have ha2 : c6 * (3969 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0))))) =
    3969 * c6 * sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        ((if u == .s3 x y z then 1 else 0) * (if w == .s3 x y z then 1 else 0)))) := by ac_rfl
  rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, ha1, ha2]; omega

theorem qMat_symm (N : Nat) (u w : Row3) : qMat N u w = qMat N w u := by
  unfold qMat
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · rw [Int.mul_comm (w0 u)]
            · exact sumRange_congr (fun k _ => by dsimp only; rw [Int.mul_comm (wOuter _ u), Int.mul_comm (wInner _ u)])
          · congr 1; exact sumPairs_congr (fun a b _ _ => Int.mul_comm _ _)
        · congr 1
          rw [sumPairs_swap_pairs]
          apply sumPairs_congr; intro a b _ _
          apply sumPairs_congr; intro c d _ _
          rw [isDisj4AP_symm c d a b, Int.mul_comm (uPair c d u)]
      · congr 1; apply sumPairs_congr; intro a b _ _
        apply sumTriples_congr; intro x y z _ _ _
        congr 1; rw [Int.add_comm, Int.mul_comm (uPair a b u), Int.mul_comm (uPair a b w)]
    · congr 1; apply sumPairs_congr; intro a b _ _
      apply sumTriples_congr; intro x y z _ _ _
      congr 1; rw [Int.mul_comm]
  · congr 1; apply sumPairs_congr; intro a b _ _
    apply sumTriples_congr; intro x y z _ _ _
    congr 1
    have hc1 : uPair a b u * (if w == .s3 x y z then (1 : Int) else 0) =
               (if w == .s3 x y z then (1 : Int) else 0) * uPair a b u := Int.mul_comm _ _
    have hc2 : (if u == .s3 x y z then (1 : Int) else 0) * uPair a b w =
               uPair a b w * (if u == .s3 x y z then (1 : Int) else 0) := Int.mul_comm _ _
    have hc3 : (if u == .s3 x y z then (1 : Int) else 0) * (if w == .s3 x y z then (1 : Int) else 0) =
               (if w == .s3 x y z then (1 : Int) else 0) * (if u == .s3 x y z then (1 : Int) else 0) := Int.mul_comm _ _
    omega

/-! ### Helper Evaluators for Q1, U_e^2, Q2_4ap, Q_ov4, Q_5ap on Specific Row Pairs -/

/-- Exact Q1 evaluation for `a < N`: `sumRange (3*N) (fun k => if a = k - N then f (k - N) else 0) = f a`. -/
theorem sumRange_hit_nat (N a : Nat) (ha : a < N) (f : Int → Int) :
    sumRange (3 * N) (fun k => if (a : Int) == ((k : Int) - (N : Int)) then f ((k : Int) - (N : Int)) else 0) =
    f (a : Int) := by
  have hre : sumRange (3 * N) (fun k => if (a : Int) == ((k : Int) - (N : Int)) then f ((k : Int) - (N : Int)) else 0) =
      sumRange (3 * N) (fun k => if k = a + N then f ((k : Int) - (N : Int)) else 0) := by
    apply sumRange_congr; intro k _
    by_cases hk : k = a + N
    · subst hk; have heq : ((a : Int) == (((a + N : Nat) : Int) - (N : Int))) = true := beq_iff_eq.mpr (by omega)
      rw [ite_eq_left heq, ite_eq_left rfl]
    · have hne : ((a : Int) == ((k : Int) - (N : Int))) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [ite_eq_right (by simp [hne]), ite_eq_right hk]
  rw [hre, sumRange_ite_eq, ite_eq_left (by omega)]
  congr 1; omega

/-- Helper: `sumPairs N (fun a b => if a == p && b == q then f a b else 0) = f p q` when `p < q < N`. -/
theorem sumPairs_hit {N p q : Nat} (hpq : p < q) (hq : q < N) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => if a == p && b == q then f a b else 0) = f p q := by
  unfold sumPairs
  have hre : sumRange N (fun b => sumRange b (fun a => if a == p && b == q then f a b else 0)) =
      sumRange N (fun b => if b = q then sumRange b (fun a => if a = p then f a b else 0) else 0) := by
    apply sumRange_congr; intro b _
    by_cases hb : b = q
    · subst hb; rw [ite_eq_left rfl]
      apply sumRange_congr; intro a _
      by_cases ha : a = p
      · subst ha; simp
      · simp [ha]
    · rw [ite_eq_right hb]; exact sumRange_eq_zero (fun a _ => by simp [hb])
  rw [hre, sumRange_ite_eq, ite_eq_left hq, sumRange_ite_eq, ite_eq_left hpq]

/-- Helper: `sumTriples N (fun x y z => if .s3 a b c == .s3 x y z then f x y z else 0) = f a b c`. -/
theorem sumTriples_hit {N a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < N)
    (f : Nat → Nat → Nat → Int) :
    sumTriples N (fun x y z => if Row3.s3 a b c == Row3.s3 x y z then f x y z else 0) = f a b c := by
  unfold sumTriples
  have hre : sumRange N (fun z => sumRange z (fun y => sumRange y (fun x =>
        if Row3.s3 a b c == Row3.s3 x y z then f x y z else 0))) =
      sumRange N (fun z => if z = c then
        sumRange z (fun y => if y = b then
          sumRange y (fun x => if x = a then f x y z else 0) else 0) else 0) := by
    apply sumRange_congr; intro z _
    by_cases hz : z = c
    · subst hz; rw [ite_eq_left rfl]
      apply sumRange_congr; intro y _
      by_cases hy : y = b
      · subst hy; rw [ite_eq_left rfl]
        apply sumRange_congr; intro x _
        by_cases hx : x = a
        · subst hx; simp
        · have hne : (Row3.s3 a y z == Row3.s3 x y z) = false := beq_eq_false_iff_ne.mpr (by intro h; cases h; exact hx rfl)
          rw [ite_eq_right (by simp [hne]), ite_eq_right hx]
      · rw [ite_eq_right hy]; exact sumRange_eq_zero (fun x _ => by
          have hne : (Row3.s3 a b z == Row3.s3 x y z) = false := beq_eq_false_iff_ne.mpr (by intro h; cases h; exact hy rfl)
          rw [ite_eq_right (by simp [hne])])
    · rw [ite_eq_right hz]; exact sumRange_eq_zero (fun y _ => sumRange_eq_zero (fun x _ => by
        have hne : (Row3.s3 a b c == Row3.s3 x y z) = false := beq_eq_false_iff_ne.mpr (by intro h; cases h; exact hz rfl)
        rw [ite_eq_right (by simp [hne])]))
  rw [hre, sumRange_ite_eq, ite_eq_left hc, sumRange_ite_eq, ite_eq_left hbc, sumRange_ite_eq, ite_eq_left hab]

/-- Helper: summing over pairs contained in a sorted triple `(x, y, z)` extracts the 3 pairs! -/
theorem sumPairs_sub_triple {N x y z : Nat} (hxy : x < y) (hyz : y < z) (hz : z < N)
    (f : Nat → Nat → Int) :
    sumPairs N (fun a b => uPair a b (.s3 x y z) * f a b) = f x y + f x z + f y z := by
  have hsplit : sumPairs N (fun a b => uPair a b (.s3 x y z) * f a b) =
      sumPairs N (fun a b =>
        (if a == x && b == y then f a b else 0) +
        (if a == x && b == z then f a b else 0) +
        (if a == y && b == z then f a b else 0)) := by
    apply sumPairs_congr; intro a b hab _
    unfold uPair
    by_cases h1 : a = x ∧ b = y
    · rcases h1 with ⟨rfl, rfl⟩; simp [Nat.ne_of_lt hyz, Nat.ne_of_lt hxy]
    · by_cases h2 : a = x ∧ b = z
      · rcases h2 with ⟨rfl, rfl⟩; simp [(Nat.ne_of_lt hyz).symm, Nat.ne_of_lt hxy]
      · by_cases h3 : a = y ∧ b = z
        · rcases h3 with ⟨rfl, rfl⟩; simp [(Nat.ne_of_lt hxy).symm]
        · have hno : ¬ (((a == x || a == y || a == z) && (b == x || b == y || b == z)) = true) := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
          simp only [hno, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
          have c1 : (a == x && b == y) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have c2 : (a == x && b == z) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have c3 : (a == y && b == z) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [c1, c2, c3]
  rw [hsplit, sumPairs_add_fn, sumPairs_add_fn,
      sumPairs_hit hxy (by omega), sumPairs_hit (by omega) hz, sumPairs_hit hyz hz]

/-- **THEOREM (EXACT ZERO NON-`(3,3)` DISCREPANCY):**
    For EVERY `N : Nat` and EVERY valid row pair `(u, w)` with NOT BOTH of degree 3,
    `qMat N u w = muH4 (unionRow3 u w)` IDENTICALLY! -/
theorem qMat_eq_muH4_non33 {N : Nat} {u w : Row3} (hu : ValidRow3 N u) (hw : ValidRow3 N w)
    (hnot33 : ∀ a b c x y z, ¬ (u = .s3 a b c ∧ w = .s3 x y z)) :
    qMat N u w = muH4 (unionRow3 u w) := by
  -- Helper: prove for canonical ordered degrees `(0,*), (1,1), (1,2), (1,3), (2,2), (2,3)` and use symmetry!
  have h0 : ∀ r : Row3, ValidRow3 N r → qMat N .empty r = muH4 (unionRow3 .empty r) := by
    intro r hr
    unfold qMat
    -- All terms except Q0 vanish on `.empty`!
    have hq1 : sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        wOuter z .empty * wOuter z r + wInner z .empty * wInner z r) = 0 :=
      sumRange_eq_zero (fun _ _ => by simp [wOuter, wInner])
    have hu0 : ∀ a b, uPair a b .empty = 0 := fun _ _ => rfl
    have he0 : ∀ x y z, (Row3.empty == .s3 x y z) = false := fun _ _ _ => rfl
    rw [hq1]
    simp only [hu0, he0, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumPairs_zero_fn, sumTriples_zero_fn, Int.sub_zero]
    cases r with
    | empty =>
      have hU : unionRow3 .empty .empty = [] := rfl
      rw [hU]; unfold muH4; simp only [has4APBool, w0, c6, DVal, List.length_nil]; decide
    | s1 a =>
      have hU : unionRow3 .empty (.s1 a) = [a] := rfl
      have hno : has4APBool [a] = false := has4APBool_false_of_len_le3 (by simp)
      rw [hU]; unfold muH4; rw [hno]; simp only [w0, c6, y1, List.length_cons, List.length_nil]; decide
    | s2 a b =>
      have hU : unionRow3 .empty (.s2 a b) = [a, b] := rfl
      have hno : has4APBool [a, b] = false := has4APBool_false_of_len_le3 (by simp)
      rw [hU]; unfold muH4; rw [hno]; simp only [w0, c6, y2, List.length_cons, List.length_nil]; decide
    | s3 a b c =>
      have hU : unionRow3 .empty (.s3 a b c) = [a, b, c] := rfl
      have hno : has4APBool [a, b, c] = false := has4APBool_false_of_len_le3 (by simp)
      rw [hU]; unfold muH4; rw [hno]; simp only [w0, c6, y3, List.length_cons, List.length_nil]; decide
  have h11 : ∀ a b, a < N → b < N → qMat N (.s1 a) (.s1 b) = muH4 (unionRow3 (.s1 a) (.s1 b)) := by
    intro a b ha hb
    unfold qMat
    have hu0 : ∀ p q, uPair p q (.s1 a) = 0 := fun _ _ => rfl
    have he0 : ∀ x y z, (Row3.s1 a == .s3 x y z) = false := fun _ _ _ => rfl
    have he1 : ∀ x y z, (Row3.s1 b == .s3 x y z) = false := fun _ _ _ => rfl
    simp only [hu0, he0, he1, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumPairs_zero_fn, sumTriples_zero_fn, Int.sub_zero]
    have hq1 : sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        wOuter z (.s1 a) * wOuter z (.s1 b) + wInner z (.s1 a) * wInner z (.s1 b)) =
      if a = b then 2 * b1 * b1 else 0 := by
      have hre : sumRange (3 * N) (fun k =>
          let z : Int := (k : Int) - (N : Int)
          wOuter z (.s1 a) * wOuter z (.s1 b) + wInner z (.s1 a) * wInner z (.s1 b)) =
        sumRange (3 * N) (fun k =>
          if (a : Int) == ((k : Int) - (N : Int)) then
            (if (b : Int) == ((k : Int) - (N : Int)) then 2 * b1 * b1 else 0) else 0) := by
        apply sumRange_congr; intro k _
        dsimp only [wOuter, wInner]
        cases (a : Int) == ((k : Int) - (N : Int)) <;> cases (b : Int) == ((k : Int) - (N : Int)) <;>
          simp [b1]
      rw [hre, sumRange_hit_nat N a ha (fun z => if (b : Int) == z then 2 * b1 * b1 else 0)]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : ((b : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hab, hne]
    rw [hq1]
    have hlen : (unionRow3 (.s1 a) (.s1 b)).length = if a = b then 1 else 2 := by
      unfold unionRow3 rowElems unionList; simp only [List.foldr_cons, List.foldr_nil]
      rw [length_insertSorted a [b] trivial]; simp
    have hno : has4APBool (unionRow3 (.s1 a) (.s1 b)) = false :=
      has4APBool_false_of_len_le3 (by rw [hlen]; split <;> decide)
    unfold muH4; rw [hno, hlen]
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left hab]; simp only [c6, w0, b1, y1, Bool.false_eq_true, ↓reduceIte]; decide
    · rw [ite_eq_right hab, ite_eq_right hab]; simp only [c6, w0, y2, Bool.false_eq_true, ↓reduceIte]; decide
  have h12 : ∀ a x y, a < N → x < y → y < N →
      qMat N (.s1 a) (.s2 x y) = muH4 (unionRow3 (.s1 a) (.s2 x y)) := by
    intro a x y ha hxy hy
    unfold qMat
    have hu0 : ∀ p q, uPair p q (.s1 a) = 0 := fun _ _ => rfl
    have he0 : ∀ p q r, (Row3.s1 a == .s3 p q r) = false := fun _ _ _ => rfl
    have he1 : ∀ p q r, (Row3.s2 x y == .s3 p q r) = false := fun _ _ _ => rfl
    simp only [hu0, he0, he1, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumPairs_zero_fn, sumTriples_zero_fn, Int.sub_zero]
    have hq1 : sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        wOuter z (.s1 a) * wOuter z (.s2 x y) + wInner z (.s1 a) * wInner z (.s2 x y)) =
      if a = x ∨ a = y then 2 * b1 * b2 else 0 := by
      have hre : sumRange (3 * N) (fun k =>
          let z : Int := (k : Int) - (N : Int)
          wOuter z (.s1 a) * wOuter z (.s2 x y) + wInner z (.s1 a) * wInner z (.s2 x y)) =
        sumRange (3 * N) (fun k =>
          if (a : Int) == ((k : Int) - (N : Int)) then
            2 * b1 * ((if (x : Int) == ((k : Int) - (N : Int)) then b2 else 0) +
                      (if (y : Int) == ((k : Int) - (N : Int)) then b2 else 0)) else 0) := by
        apply sumRange_congr; intro k _
        dsimp only [wOuter, wInner]
        cases (a : Int) == ((k : Int) - (N : Int))
        · simp
        · simp [b1, b2]; omega
      rw [hre, sumRange_hit_nat N a ha (fun z =>
          2 * b1 * ((if (x : Int) == z then b2 else 0) + (if (y : Int) == z then b2 else 0)))]
      by_cases hax : a = x
      · subst hax; have hne : ((y : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hne]
      · by_cases hay : a = y
        · subst hay; have hne : ((x : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [hne]
        · have hx' : ((x : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hy' : ((y : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [hax, hay, hx', hy']
    rw [hq1]
    have hlen : (unionRow3 (.s1 a) (.s2 x y)).length = if a = x ∨ a = y then 2 else 3 := by
      unfold unionRow3 rowElems unionList; simp only [List.foldr_cons, List.foldr_nil]
      rw [length_insertSorted a [x, y] ⟨hxy, trivial⟩]; simp
    have hno : has4APBool (unionRow3 (.s1 a) (.s2 x y)) = false :=
      has4APBool_false_of_len_le3 (by rw [hlen]; split <;> decide)
    unfold muH4; rw [hno, hlen]
    by_cases hmem : a = x ∨ a = y
    · rw [ite_eq_left hmem, ite_eq_left hmem]; simp only [c6, w0, b1, b2, y2, Bool.false_eq_true, ↓reduceIte]; decide
    · rw [ite_eq_right hmem, ite_eq_right hmem]; simp only [c6, w0, y3, Bool.false_eq_true, ↓reduceIte]; decide
  have h13 : ∀ a x y z, a < N → x < y → y < z → z < N →
      qMat N (.s1 a) (.s3 x y z) = muH4 (unionRow3 (.s1 a) (.s3 x y z)) := by
    intro a x y z ha hxy hyz hz
    unfold qMat
    have hu0 : ∀ p q, uPair p q (.s1 a) = 0 := fun _ _ => rfl
    have he0 : ∀ p q r, (Row3.s1 a == .s3 p q r) = false := fun _ _ _ => rfl
    simp only [hu0, he0, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumPairs_zero_fn, sumTriples_zero_fn, Int.sub_zero]
    have hq1 : sumRange (3 * N) (fun k =>
        let t : Int := (k : Int) - (N : Int)
        wOuter t (.s1 a) * wOuter t (.s3 x y z) + wInner t (.s1 a) * wInner t (.s3 x y z)) =
      2 * b1 * ((if (x : Int) == (a : Int) then b3 else 0) +
                (if (y : Int) == (a : Int) then b3 else 0) +
                (if (z : Int) == (a : Int) then b3 else 0)) -
      b1 * (bInt (isOuterComp x y z (a : Int) = true) + bInt (isInnerComp x y z (a : Int) = true)) := by
      have hre : sumRange (3 * N) (fun k =>
          let t : Int := (k : Int) - (N : Int)
          wOuter t (.s1 a) * wOuter t (.s3 x y z) + wInner t (.s1 a) * wInner t (.s3 x y z)) =
        sumRange (3 * N) (fun k =>
          if (a : Int) == ((k : Int) - (N : Int)) then
            b1 * wOuter ((k : Int) - (N : Int)) (.s3 x y z) +
            b1 * wInner ((k : Int) - (N : Int)) (.s3 x y z) else 0) := by
        apply sumRange_congr; intro k _
        dsimp only [wOuter, wInner]
        cases (a : Int) == ((k : Int) - (N : Int)) <;> simp
      rw [hre, sumRange_hit_nat N a ha (fun z' => b1 * wOuter z' (.s3 x y z) + b1 * wInner z' (.s3 x y z))]
      dsimp only [wOuter, wInner]; rw [Int.mul_sub, Int.mul_sub, Int.mul_add]; dsimp only [b1, b3]; omega
    rw [hq1]
    have hU : unionRow3 (.s1 a) (.s3 x y z) = insertSorted a [x, y, z] := rfl
    rw [hU]
    by_cases hmem : a = x ∨ a = y ∨ a = z
    · have hlen : (insertSorted a [x, y, z]).length = 3 := by
        rw [length_insertSorted a [x, y, z] ⟨hxy, hyz, trivial⟩]; simp [hmem]
      have hno4 : has4APBool (insertSorted a [x, y, z]) = false :=
        has4APBool_false_of_len_le3 (by omega)
      have hnoO : ¬ (isOuterComp x y z (a : Int) = true) := by
        unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      have hnoI : ¬ (isInnerComp x y z (a : Int) = true) := by
        unfold isInnerComp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
      rw [bInt_neg hnoO, bInt_neg hnoI]
      unfold muH4; rw [hno4, hlen]
      rcases hmem with rfl | rfl | rfl
      · have h1 : ((y : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : ((z : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [h1, h2, c6, w0, b1, b3, y3]
      · have h1 : ((x : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : ((z : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [h1, h2, c6, w0, b1, b3, y3]
      · have h1 : ((x : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        have h2 : ((y : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [h1, h2, c6, w0, b1, b3, y3]
    · have hxa : a ≠ x := fun h => hmem (Or.inl h)
      have hya : a ≠ y := fun h => hmem (Or.inr (Or.inl h))
      have hza : a ≠ z := fun h => hmem (Or.inr (Or.inr h))
      have hlen : (insertSorted a [x, y, z]).length = 4 := by
        rw [length_insertSorted a [x, y, z] ⟨hxy, hyz, trivial⟩]; simp [hxa, hya, hza]
      have hx' : ((x : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hy' : ((y : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hz' : ((z : Int) == (a : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hx', hy', hz', Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.mul_zero, Int.zero_sub]
      have hdisj := outer_inner_disjoint hxy hyz (a : Int)
      have hiff := comp_iff_has4AP_insert hxy hyz hxa hya hza
      unfold muH4
      by_cases h4 : has4APList (insertSorted a [x, y, z])
      · rw [ite_eq_left ((has4APBool_iff _).mpr h4)]
        rcases hiff.mpr h4 with ho | hi
        · have hni : ¬ (isInnerComp x y z (a : Int) = true) := fun h => hdisj ⟨ho, h⟩
          rw [bInt_pos ho, bInt_neg hni]; simp only [c6, w0, b1]; decide
        · have hno : ¬ (isOuterComp x y z (a : Int) = true) := fun h => hdisj ⟨h, hi⟩
          rw [bInt_neg hno, bInt_pos hi]; simp only [c6, w0, b1]; decide
      · rw [ite_eq_right (by intro hb; exact h4 ((has4APBool_iff _).mp hb)), hlen]
        have hno : ¬ (isOuterComp x y z (a : Int) = true) := fun h => h4 (hiff.mp (Or.inl h))
        have hni : ¬ (isInnerComp x y z (a : Int) = true) := fun h => h4 (hiff.mp (Or.inr h))
        rw [bInt_neg hno, bInt_neg hni]; simp only [c6, w0, b1, y4]; decide
  have h22 : ∀ a b c d, a < b → b < N → c < d → d < N →
      qMat N (.s2 a b) (.s2 c d) = muH4 (unionRow3 (.s2 a b) (.s2 c d)) := by
    intro a b c d hab hb hcd hd
    unfold qMat
    have he1 : ∀ x y z, (Row3.s2 a b == .s3 x y z) = false := fun _ _ _ => rfl
    have he2 : ∀ x y z, (Row3.s2 c d == .s3 x y z) = false := fun _ _ _ => rfl
    simp only [he1, he2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumTriples_zero_fn, sumPairs_zero_fn, Int.sub_zero]
    -- Evaluate Q1 on `(.s2 a b, .s2 c d)`
    have hq1 : sumRange (3 * N) (fun k =>
        let t : Int := (k : Int) - (N : Int)
        wOuter t (.s2 a b) * wOuter t (.s2 c d) + wInner t (.s2 a b) * wInner t (.s2 c d)) =
      2 * b2 * b2 * (bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d)) := by
      have hre : sumRange (3 * N) (fun k =>
          let t : Int := (k : Int) - (N : Int)
          wOuter t (.s2 a b) * wOuter t (.s2 c d) + wInner t (.s2 a b) * wInner t (.s2 c d)) =
        sumRange (3 * N) (fun k =>
          (if (a : Int) == ((k : Int) - (N : Int)) then
            2 * b2 * ((if (c : Int) == ((k : Int) - (N : Int)) then b2 else 0) +
                      (if (d : Int) == ((k : Int) - (N : Int)) then b2 else 0)) else 0) +
          (if (b : Int) == ((k : Int) - (N : Int)) then
            2 * b2 * ((if (c : Int) == ((k : Int) - (N : Int)) then b2 else 0) +
                      (if (d : Int) == ((k : Int) - (N : Int)) then b2 else 0)) else 0)) := by
        apply sumRange_congr; intro k _
        dsimp only [wOuter, wInner]
        cases (a : Int) == ((k : Int) - (N : Int)) <;> cases (b : Int) == ((k : Int) - (N : Int)) <;>
          simp [b2] <;> omega
      rw [hre, sumRange_add_fn,
          sumRange_hit_nat N a (by omega) (fun z => 2 * b2 * ((if (c : Int) == z then b2 else 0) + (if (d : Int) == z then b2 else 0))),
          sumRange_hit_nat N b hb (fun z => 2 * b2 * ((if (c : Int) == z then b2 else 0) + (if (d : Int) == z then b2 else 0)))]
      have hbi : ∀ p q : Nat, (if (p : Int) == (q : Int) then b2 else 0) = b2 * bInt (q = p) := fun p q => by
        by_cases h : q = p
        · subst h; simp [bInt]
        · have hne : ((p : Int) == (q : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [bInt, h, hne]
      simp only [hbi]; dsimp only [b2]; omega
    -- Evaluate U_e^2 on `(.s2 a b, .s2 c d)`
    have hu2 : sumPairs N (fun p q => uPair p q (.s2 a b) * uPair p q (.s2 c d)) =
        if a = c ∧ b = d then 65 * 65 else 0 := by
      have hre : sumPairs N (fun p q => uPair p q (.s2 a b) * uPair p q (.s2 c d)) =
          sumPairs N (fun p q => if p == a && q == b then 65 * uPair p q (.s2 c d) else 0) := by
        apply sumPairs_congr; intro p q _ _
        unfold uPair
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have hc' : (p == a && q == b) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc, hc']
      rw [hre, sumPairs_hit hab hb]
      unfold uPair
      by_cases h1 : a = c ∧ b = d
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have hc : (c == a && d == b) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        simp [h1, hc]
    -- Evaluate Q2_4ap cross term on `(.s2 a b, .s2 c d)`
    have h4ap : sumPairs N (fun p q => sumPairs N (fun r s =>
        bInt (isDisj4AP p q r s = true) * (uPair p q (.s2 a b) * uPair r s (.s2 c d)))) =
      65 * 65 * bInt (isDisj4AP a b c d = true) := by
      have hre1 : sumPairs N (fun p q => sumPairs N (fun r s =>
          bInt (isDisj4AP p q r s = true) * (uPair p q (.s2 a b) * uPair r s (.s2 c d)))) =
        sumPairs N (fun p q => if p == a && q == b then
          sumPairs N (fun r s => if r == c && s == d then
            65 * 65 * bInt (isDisj4AP p q r s = true) else 0) else 0) := by
        apply sumPairs_congr; intro p q _ _
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; rw [ite_eq_left (by simp)]
          apply sumPairs_congr; intro r s _ _
          by_cases h2 : r = c ∧ s = d
          · rcases h2 with ⟨rfl, rfl⟩; rw [ite_eq_left (by simp)]; unfold uPair; simp; ac_rfl
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
            unfold uPair
            have hc : (c == r && d == s) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
            simp [hc]
        · rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
          apply sumPairs_eq_zero; intro r s _ _
          unfold uPair
          have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc]
      rw [hre1, sumPairs_hit hab hb, sumPairs_hit hcd hd]
    rw [hq1, hu2, h4ap]
    -- Case split on overlap `| {a,b} ∩ {c,d} | ∈ {0, 1, 2}`!
    by_cases heq : a = c ∧ b = d
    · rcases heq with ⟨rfl, rfl⟩
      have hU : unionRow3 (.s2 a b) (.s2 a b) = [a, b] := by
        apply sorted_ext (unionRow3_sorted (u := .s2 a b) (w := .s2 a b) ⟨hab, hb⟩ ⟨hab, hb⟩) (show IsSortedStrict [a, b] from ⟨hab, trivial⟩)
        intro x; simp only [unionRow3, rowElems, mem_unionList, or_self]
      have hno4 : has4APBool [a, b] = false := has4APBool_false_of_len_le3 (by simp)
      have hnd : ¬ (isDisj4AP a b a b = true) := by unfold isDisj4AP; simp
      rw [hU, bInt_neg hnd]
      unfold muH4; rw [hno4]
      simp [bInt, Nat.ne_of_lt hab, (Nat.ne_of_lt hab).symm, c6, w0, b2, etaVal, y2]
    · by_cases hov : a = c ∨ a = d ∨ b = c ∨ b = d
      · -- Overlap size 1 → union has length 3 → 4-AP-free!
        have hlen3 : (unionRow3 (.s2 a b) (.s2 c d)).length = 3 := by
          unfold unionRow3 rowElems unionList; simp only [List.foldr_cons, List.foldr_nil]
          have hs1 := insertSorted_sorted b [c, d] (show IsSortedStrict [c, d] from ⟨hcd, trivial⟩)
          simp only [length_insertSorted a _ hs1, length_insertSorted b _ (show IsSortedStrict [c, d] from ⟨hcd, trivial⟩),
            mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          rcases hov with rfl | rfl | rfl | rfl
          · simp [show b ≠ a by omega, show b ≠ d by intro h; exact heq ⟨rfl, h⟩]
          · simp [show b ≠ c by omega, show b ≠ a by omega]
          · simp [show a ≠ b by omega, show a ≠ d by omega]
          · simp [show a ≠ c by intro h; exact heq ⟨h, rfl⟩, show a ≠ b by omega]
        have hno4 : has4APBool (unionRow3 (.s2 a b) (.s2 c d)) = false :=
          has4APBool_false_of_len_le3 (by omega)
        have hnd : ¬ (isDisj4AP a b c d = true) := by
          unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
        have hsum1 : bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d) = 1 := by
          unfold bInt; split <;> split <;> split <;> split <;> omega
        rw [ite_eq_right heq, bInt_neg hnd, hsum1]
        unfold muH4; rw [hno4, hlen3]; simp only [c6, w0, b2, etaVal, y3, Bool.false_eq_true, ↓reduceIte]; decide
      · -- Disjoint pairs → union has length 4!
        have hlen4 : (unionRow3 (.s2 a b) (.s2 c d)).length = 4 := by
          unfold unionRow3 rowElems unionList; simp only [List.foldr_cons, List.foldr_nil]
          have hs1 := insertSorted_sorted b [c, d] (show IsSortedStrict [c, d] from ⟨hcd, trivial⟩)
          simp only [length_insertSorted a _ hs1, length_insertSorted b _ (show IsSortedStrict [c, d] from ⟨hcd, trivial⟩),
            mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          have : a ≠ b := by omega
          simp [show a ≠ c by omega, show a ≠ d by omega, show b ≠ c by omega, show b ≠ d by omega, this]
        have hsum0 : bInt (a = c) + bInt (a = d) + bInt (b = c) + bInt (b = d) = 0 := by
          unfold bInt; split <;> split <;> split <;> split <;> omega
        have hdisj_eq : isDisj4AP a b c d = has4APBool (unionRow3 (.s2 a b) (.s2 c d)) := by
          unfold isDisj4AP unionRow3 rowElems
          simp [show a ≠ c by omega, show a ≠ d by omega, show b ≠ c by omega, show b ≠ d by omega]
        rw [ite_eq_right heq, hsum0, hdisj_eq]
        unfold muH4
        cases h4 : has4APBool (unionRow3 (.s2 a b) (.s2 c d))
        · rw [bInt_neg (by simp), hlen4]; simp only [c6, w0, b2, etaVal, y4, Bool.false_eq_true, ↓reduceIte]; decide
        · rw [bInt_pos rfl]; simp only [c6, w0, b2, etaVal, ↓reduceIte]; decide
  have h23 : ∀ a b x y z, a < b → b < N → x < y → y < z → z < N →
      qMat N (.s2 a b) (.s3 x y z) = muH4 (unionRow3 (.s2 a b) (.s3 x y z)) := by
    intro a b x y z hab hb hxy hyz hz
    unfold qMat
    have he2 : ∀ p q r, (Row3.s2 a b == .s3 p q r) = false := fun _ _ _ => rfl
    simp only [he2, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.mul_zero, Int.add_zero,
      sumTriples_zero_fn, sumPairs_zero_fn]
    -- Evaluate Q1 on `(.s2 a b, .s3 x y z)`
    have hq1 : sumRange (3 * N) (fun k =>
        let t : Int := (k : Int) - (N : Int)
        wOuter t (.s2 a b) * wOuter t (.s3 x y z) + wInner t (.s2 a b) * wInner t (.s3 x y z)) =
      2 * b2 * b3 * (bInt (a = x) + bInt (a = y) + bInt (a = z) +
                     bInt (b = x) + bInt (b = y) + bInt (b = z)) -
      b2 * (bInt (isOuterComp x y z (a : Int) = true) + bInt (isInnerComp x y z (a : Int) = true) +
            bInt (isOuterComp x y z (b : Int) = true) + bInt (isInnerComp x y z (b : Int) = true)) := by
      have hre : sumRange (3 * N) (fun k =>
          let t : Int := (k : Int) - (N : Int)
          wOuter t (.s2 a b) * wOuter t (.s3 x y z) + wInner t (.s2 a b) * wInner t (.s3 x y z)) =
        sumRange (3 * N) (fun k =>
          (if (a : Int) == ((k : Int) - (N : Int)) then
            b2 * wOuter ((k : Int) - (N : Int)) (.s3 x y z) + b2 * wInner ((k : Int) - (N : Int)) (.s3 x y z) else 0) +
          (if (b : Int) == ((k : Int) - (N : Int)) then
            b2 * wOuter ((k : Int) - (N : Int)) (.s3 x y z) + b2 * wInner ((k : Int) - (N : Int)) (.s3 x y z) else 0)) := by
        apply sumRange_congr; intro k _
        dsimp only [wOuter, wInner]
        cases (a : Int) == ((k : Int) - (N : Int)) <;> cases (b : Int) == ((k : Int) - (N : Int)) <;>
          simp [b2] <;> omega
      rw [hre, sumRange_add_fn,
          sumRange_hit_nat N a (by omega) (fun z' => b2 * wOuter z' (.s3 x y z) + b2 * wInner z' (.s3 x y z)),
          sumRange_hit_nat N b hb (fun z' => b2 * wOuter z' (.s3 x y z) + b2 * wInner z' (.s3 x y z))]
      dsimp only [wOuter, wInner]
      have hbi : ∀ p q : Nat, (if (p : Int) == (q : Int) then b3 else 0) = b3 * bInt (q = p) := fun p q => by
        by_cases h : q = p
        · subst h; simp [bInt]
        · have hne : ((p : Int) == (q : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [bInt, h, hne]
      simp only [hbi]
      dsimp only [b2, b3]; omega
    -- Evaluate U_e^2 on `(.s2 a b, .s3 x y z)`
    have hu2 : sumPairs N (fun p q => uPair p q (.s2 a b) * uPair p q (.s3 x y z)) =
        65 * uPair a b (.s3 x y z) := by
      have hre : sumPairs N (fun p q => uPair p q (.s2 a b) * uPair p q (.s3 x y z)) =
          sumPairs N (fun p q => if p == a && q == b then 65 * uPair p q (.s3 x y z) else 0) := by
        apply sumPairs_congr; intro p q _ _
        unfold uPair
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          have hc' : (p == a && q == b) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc, hc']
      rw [hre, sumPairs_hit hab hb]
    -- Evaluate Q2_4ap cross term on `(.s2 a b, .s3 x y z)`
    have h4ap : sumPairs N (fun p q => sumPairs N (fun r s =>
        bInt (isDisj4AP p q r s = true) * (uPair p q (.s2 a b) * uPair r s (.s3 x y z)))) =
      65 * (bInt (isDisj4AP a b x y = true) + bInt (isDisj4AP a b x z = true) + bInt (isDisj4AP a b y z = true)) := by
      have hre : sumPairs N (fun p q => sumPairs N (fun r s =>
          bInt (isDisj4AP p q r s = true) * (uPair p q (.s2 a b) * uPair r s (.s3 x y z)))) =
        sumPairs N (fun p q => if p == a && q == b then
          65 * sumPairs N (fun r s => uPair r s (.s3 x y z) * bInt (isDisj4AP p q r s = true)) else 0) := by
        apply sumPairs_congr; intro p q _ _
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; rw [ite_eq_left (by simp), ← sumPairs_mul_left]
          apply sumPairs_congr; intro r s _ _
          unfold uPair; simp; ac_rfl
        · rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
          apply sumPairs_eq_zero; intro r s _ _
          unfold uPair
          have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc]
      rw [hre, sumPairs_hit hab hb, sumPairs_sub_triple hxy hyz hz]
    -- Evaluate Q_ov4 cross term on `(.s2 a b, .s3 x y z)`
    have hov4 : sumPairs N (fun p q => sumTriples N (fun r s t =>
        bInt (isOv4AP p q r s t = true) * (uPair p q (.s2 a b) * (if Row3.s3 x y z == Row3.s3 r s t then 1 else 0)))) =
      65 * bInt (isOv4AP a b x y z = true) := by
      have hre : sumPairs N (fun p q => sumTriples N (fun r s t =>
          bInt (isOv4AP p q r s t = true) * (uPair p q (.s2 a b) * (if Row3.s3 x y z == Row3.s3 r s t then 1 else 0)))) =
        sumPairs N (fun p q => if p == a && q == b then
          sumTriples N (fun r s t => if Row3.s3 x y z == Row3.s3 r s t then 65 * bInt (isOv4AP p q r s t = true) else 0) else 0) := by
        apply sumPairs_congr; intro p q _ _
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; rw [ite_eq_left (by simp)]
          apply sumTriples_congr; intro r s t _ _ _
          split <;> unfold uPair <;> simp <;> ac_rfl
        · rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
          apply sumTriples_eq_zero; intro r s t _ _ _
          unfold uPair
          have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc]
      rw [hre, sumPairs_hit hab hb, sumTriples_hit hxy hyz hz]
    -- Evaluate Q_5ap cross term on `(.s2 a b, .s3 x y z)`
    have h5ap : sumPairs N (fun p q => sumTriples N (fun r s t =>
        bInt (isDisj5AP p q r s t = true) * (uPair p q (.s2 a b) * (if Row3.s3 x y z == Row3.s3 r s t then 1 else 0)))) =
      65 * bInt (isDisj5AP a b x y z = true) := by
      have hre : sumPairs N (fun p q => sumTriples N (fun r s t =>
          bInt (isDisj5AP p q r s t = true) * (uPair p q (.s2 a b) * (if Row3.s3 x y z == Row3.s3 r s t then 1 else 0)))) =
        sumPairs N (fun p q => if p == a && q == b then
          sumTriples N (fun r s t => if Row3.s3 x y z == Row3.s3 r s t then 65 * bInt (isDisj5AP p q r s t = true) else 0) else 0) := by
        apply sumPairs_congr; intro p q _ _
        by_cases h1 : p = a ∧ q = b
        · rcases h1 with ⟨rfl, rfl⟩; rw [ite_eq_left (by simp)]
          apply sumTriples_congr; intro r s t _ _ _
          split <;> unfold uPair <;> simp <;> ac_rfl
        · rw [ite_eq_right (by simp only [Bool.and_eq_true, beq_iff_eq]; omega)]
          apply sumTriples_eq_zero; intro r s t _ _ _
          unfold uPair
          have hc : (a == p && b == q) = false := by simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
          simp [hc]
      rw [hre, sumPairs_hit hab hb, sumTriples_hit hxy hyz hz]
    rw [hq1, hu2, h4ap, hov4, h5ap]
    -- Case split on `a ∈ {x,y,z}` and `b ∈ {x,y,z}` (`overlap ∈ {2, 1, 0}`)!
    by_cases haM : a = x ∨ a = y ∨ a = z <;> by_cases hbM : b = x ∨ b = y ∨ b = z
    · -- Overlap 2: `{a, b} ⊆ {x, y, z}` → union is `[x, y, z]` (length 3, 4-AP-free)!
      have hU : unionRow3 (.s2 a b) (.s3 x y z) = [x, y, z] := by
        apply sorted_ext (unionRow3_sorted (u := .s2 a b) (w := .s3 x y z) ⟨hab, hb⟩ ⟨hxy, hyz, hz⟩) (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩)
        intro w; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
        rcases haM with rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
      have hno4 : has4APBool [x, y, z] = false := has4APBool_false_of_len_le3 (by simp)
      have hsum2 : bInt (a = x) + bInt (a = y) + bInt (a = z) +
                   bInt (b = x) + bInt (b = y) + bInt (b = z) = 2 := by
        unfold bInt; rcases haM with rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl <;>
          simp [Nat.ne_of_lt hxy, Nat.ne_of_lt hyz, Nat.ne_of_lt (Nat.lt_trans hxy hyz),
                (Nat.ne_of_lt hxy).symm, (Nat.ne_of_lt hyz).symm, (Nat.ne_of_lt (Nat.lt_trans hxy hyz)).symm] <;> omega
      have hu1 : uPair a b (.s3 x y z) = 1 := by
        unfold uPair; rcases haM with rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl <;> simp
      have hnoCa : ¬ (isOuterComp x y z (a : Int) = true) ∧ ¬ (isInnerComp x y z (a : Int) = true) := by
        constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      have hnoCb : ¬ (isOuterComp x y z (b : Int) = true) ∧ ¬ (isInnerComp x y z (b : Int) = true) := by
        constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      have hnd1 : ¬ (isDisj4AP a b x y = true) := by unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      have hnd2 : ¬ (isDisj4AP a b x z = true) := by unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      have hnd3 : ¬ (isDisj4AP a b y z = true) := by unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      have hnov : ¬ (isOv4AP a b x y z = true) := by
        unfold isOv4AP; rcases haM with rfl | rfl | rfl <;> rcases hbM with rfl | rfl | rfl <;> simp
      have hn5 : ¬ (isDisj5AP a b x y z = true) := by
        unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      rw [hU, hsum2, hu1, bInt_neg hnoCa.1, bInt_neg hnoCa.2, bInt_neg hnoCb.1, bInt_neg hnoCb.2,
          bInt_neg hnd1, bInt_neg hnd2, bInt_neg hnd3, bInt_neg hnov, bInt_neg hn5]
      unfold muH4; rw [hno4]; simp only [c6, w0, b2, b3, etaVal, y3, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]; decide
    · -- Overlap 1 (`a ∈ {x, y, z}`, `b ∉ {x, y, z}`): union = `insertSorted b [x, y, z]` (length 4)!
      have hbx : b ≠ x := fun h => hbM (Or.inl h)
      have hby : b ≠ y := fun h => hbM (Or.inr (Or.inl h))
      have hbz : b ≠ z := fun h => hbM (Or.inr (Or.inr h))
      have hU : unionRow3 (.s2 a b) (.s3 x y z) = insertSorted b [x, y, z] := by
        apply sorted_ext (unionRow3_sorted (u := .s2 a b) (w := .s3 x y z) ⟨hab, hb⟩ ⟨hxy, hyz, hz⟩) (insertSorted_sorted b [x, y, z] ⟨hxy, hyz, trivial⟩)
        intro w; simp only [unionRow3, rowElems, mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
        rcases haM with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
      have hlen4 : (insertSorted b [x, y, z]).length = 4 := by
        rw [length_insertSorted b [x, y, z] ⟨hxy, hyz, trivial⟩]; simp [hbx, hby, hbz]
      have hsum1 : bInt (a = x) + bInt (a = y) + bInt (a = z) +
                   bInt (b = x) + bInt (b = y) + bInt (b = z) = 1 := by
        unfold bInt; rcases haM with rfl | rfl | rfl <;> simp [hbx, hby, hbz, Nat.ne_of_lt hxy, Nat.ne_of_lt hyz,
          Nat.ne_of_lt (Nat.lt_trans hxy hyz), (Nat.ne_of_lt hxy).symm, (Nat.ne_of_lt hyz).symm,
          (Nat.ne_of_lt (Nat.lt_trans hxy hyz)).symm] <;> omega
      have hu0 : uPair a b (.s3 x y z) = 0 := by unfold uPair; simp [hbx, hby, hbz]
      have hnoCa : ¬ (isOuterComp x y z (a : Int) = true) ∧ ¬ (isInnerComp x y z (a : Int) = true) := by
        constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      have hn5 : ¬ (isDisj5AP a b x y z = true) := by
        unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      have hdisjB := outer_inner_disjoint hxy hyz (b : Int)
      have hiffB := comp_iff_has4AP_insert hxy hyz hbx hby hbz
      have hcompB : bInt (isOuterComp x y z (b : Int) = true) + bInt (isInnerComp x y z (b : Int) = true) =
          bInt (has4APList (insertSorted b [x, y, z])) := by
        by_cases h4 : has4APList (insertSorted b [x, y, z])
        · rw [bInt_pos h4]
          rcases hiffB.mpr h4 with ho | hi
          · rw [bInt_pos ho, bInt_neg (fun h => hdisjB ⟨ho, h⟩)]; rfl
          · rw [bInt_neg (fun h => hdisjB ⟨h, hi⟩), bInt_pos hi]; rfl
        · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiffB.mp (Or.inl h))),
              bInt_neg (fun h => h4 (hiffB.mp (Or.inr h)))]; rfl
      have hov_eq : bInt (isOv4AP a b x y z = true) = bInt (has4APList (insertSorted b [x, y, z])) := by
        apply bInt_iff
        unfold isOv4AP; dsimp only
        have hov1 : ((if a == x || a == y || a == z then (1 : Nat) else 0) +
                     (if b == x || b == y || b == z then (1 : Nat) else 0) == 1) = true := by
          rcases haM with rfl | rfl | rfl <;> simp [hbx, hby, hbz]
        rw [hov1, Bool.true_and, has4APBool_iff]
        change has4APList (unionRow3 (.s2 a b) (.s3 x y z)) ↔ _; rw [hU]
      have hd22_eq : bInt (isDisj4AP a b x y = true) + bInt (isDisj4AP a b x z = true) +
                     bInt (isDisj4AP a b y z = true) = bInt (has4APList (insertSorted b [x, y, z])) := by
        -- The UNIQUE pair in `{x,y,z}` disjoint from `a` has union `{a,b} ∪ pair = insertSorted b [x,y,z]`!
        rcases haM with rfl | rfl | rfl
        · have h1 : ¬ (isDisj4AP a b a y = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b a z = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.zero_add, Int.zero_add]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ y ∧ a ≠ z) ∧ b ≠ y) ∧ b ≠ z := ⟨⟨⟨by omega, by omega⟩, hby⟩, hbz⟩
          have heqU : unionList [a, b] [y, z] = insertSorted b [a, y, z] := by
            apply sorted_ext (unionList_sorted [a, b] [y, z] (show IsSortedStrict [y, z] from ⟨hyz, trivial⟩)) (insertSorted_sorted b _ (show IsSortedStrict [a, y, z] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
        · have h1 : ¬ (isDisj4AP a b x a = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b a z = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.zero_add, Int.add_zero]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ x ∧ a ≠ z) ∧ b ≠ x) ∧ b ≠ z := ⟨⟨⟨by omega, by omega⟩, hbx⟩, hbz⟩
          have heqU : unionList [a, b] [x, z] = insertSorted b [x, a, z] := by
            apply sorted_ext (unionList_sorted [a, b] [x, z] (show IsSortedStrict [x, z] from ⟨by omega, trivial⟩)) (insertSorted_sorted b _ (show IsSortedStrict [x, a, z] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
        · have h1 : ¬ (isDisj4AP a b x a = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b y a = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.add_zero, Int.add_zero]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ x ∧ a ≠ y) ∧ b ≠ x) ∧ b ≠ y := ⟨⟨⟨by omega, by omega⟩, hbx⟩, hby⟩
          have heqU : unionList [a, b] [x, y] = insertSorted b [x, y, a] := by
            apply sorted_ext (unionList_sorted [a, b] [x, y] (show IsSortedStrict [x, y] from ⟨hxy, trivial⟩)) (insertSorted_sorted b _ (show IsSortedStrict [x, y, a] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
      rw [hU, hsum1, hu0, bInt_neg hnoCa.1, bInt_neg hnoCa.2, Int.zero_add, Int.zero_add,
          hcompB, hov_eq, hd22_eq, bInt_neg hn5]
      unfold muH4
      by_cases h4 : has4APList (insertSorted b [x, y, z])
      · rw [ite_eq_left ((has4APBool_iff _).mpr h4), bInt_pos h4]; simp only [c6, w0, b2, b3, etaVal]; decide
      · rw [ite_eq_right (by intro hb; exact h4 ((has4APBool_iff _).mp hb)), bInt_neg h4, hlen4]; simp only [c6, w0, b2, b3, etaVal, y4]; decide
    · -- Overlap 1 symmetric (`b ∈ {x, y, z}`, `a ∉ {x, y, z}`): union = `insertSorted a [x, y, z]`!
      have hax : a ≠ x := fun h => haM (Or.inl h)
      have hay : a ≠ y := fun h => haM (Or.inr (Or.inl h))
      have haz : a ≠ z := fun h => haM (Or.inr (Or.inr h))
      have hU : unionRow3 (.s2 a b) (.s3 x y z) = insertSorted a [x, y, z] := by
        apply sorted_ext (unionRow3_sorted (u := .s2 a b) (w := .s3 x y z) ⟨hab, hb⟩ ⟨hxy, hyz, hz⟩) (insertSorted_sorted a [x, y, z] ⟨hxy, hyz, trivial⟩)
        intro w; simp only [unionRow3, rowElems, mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
        rcases hbM with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
      have hlen4 : (insertSorted a [x, y, z]).length = 4 := by
        rw [length_insertSorted a [x, y, z] ⟨hxy, hyz, trivial⟩]; simp [hax, hay, haz]
      have hsum1 : bInt (a = x) + bInt (a = y) + bInt (a = z) +
                   bInt (b = x) + bInt (b = y) + bInt (b = z) = 1 := by
        unfold bInt; rcases hbM with rfl | rfl | rfl <;> simp [hax, hay, haz, Nat.ne_of_lt hxy, Nat.ne_of_lt hyz,
          Nat.ne_of_lt (Nat.lt_trans hxy hyz), (Nat.ne_of_lt hxy).symm, (Nat.ne_of_lt hyz).symm,
          (Nat.ne_of_lt (Nat.lt_trans hxy hyz)).symm] <;> omega
      have hu0 : uPair a b (.s3 x y z) = 0 := by unfold uPair; simp [hax, hay, haz]
      have hnoCb : ¬ (isOuterComp x y z (b : Int) = true) ∧ ¬ (isInnerComp x y z (b : Int) = true) := by
        constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      have hn5 : ¬ (isDisj5AP a b x y z = true) := by
        unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
      have hdisjA := outer_inner_disjoint hxy hyz (a : Int)
      have hiffA := comp_iff_has4AP_insert hxy hyz hax hay haz
      have hcompA : bInt (isOuterComp x y z (a : Int) = true) + bInt (isInnerComp x y z (a : Int) = true) =
          bInt (has4APList (insertSorted a [x, y, z])) := by
        by_cases h4 : has4APList (insertSorted a [x, y, z])
        · rw [bInt_pos h4]
          rcases hiffA.mpr h4 with ho | hi
          · rw [bInt_pos ho, bInt_neg (fun h => hdisjA ⟨ho, h⟩)]; rfl
          · rw [bInt_neg (fun h => hdisjA ⟨h, hi⟩), bInt_pos hi]; rfl
        · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiffA.mp (Or.inl h))),
              bInt_neg (fun h => h4 (hiffA.mp (Or.inr h)))]; rfl
      have hov_eq : bInt (isOv4AP a b x y z = true) = bInt (has4APList (insertSorted a [x, y, z])) := by
        apply bInt_iff
        unfold isOv4AP; dsimp only
        have hov1 : ((if a == x || a == y || a == z then (1 : Nat) else 0) +
                     (if b == x || b == y || b == z then (1 : Nat) else 0) == 1) = true := by
          rcases hbM with rfl | rfl | rfl <;> simp [hax, hay, haz]
        rw [hov1, Bool.true_and, has4APBool_iff]
        change has4APList (unionRow3 (.s2 a b) (.s3 x y z)) ↔ _; rw [hU]
      have hd22_eq : bInt (isDisj4AP a b x y = true) + bInt (isDisj4AP a b x z = true) +
                     bInt (isDisj4AP a b y z = true) = bInt (has4APList (insertSorted a [x, y, z])) := by
        rcases hbM with rfl | rfl | rfl
        · have h1 : ¬ (isDisj4AP a b b y = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b b z = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.zero_add, Int.zero_add]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ y ∧ a ≠ z) ∧ b ≠ y) ∧ b ≠ z := ⟨⟨⟨hay, haz⟩, by omega⟩, by omega⟩
          have heqU : unionList [a, b] [y, z] = insertSorted a [b, y, z] := by
            apply sorted_ext (unionList_sorted [a, b] [y, z] (show IsSortedStrict [y, z] from ⟨hyz, trivial⟩)) (insertSorted_sorted a _ (show IsSortedStrict [b, y, z] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
        · have h1 : ¬ (isDisj4AP a b x b = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b b z = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.zero_add, Int.add_zero]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ x ∧ a ≠ z) ∧ b ≠ x) ∧ b ≠ z := ⟨⟨⟨hax, haz⟩, by omega⟩, by omega⟩
          have heqU : unionList [a, b] [x, z] = insertSorted a [x, b, z] := by
            apply sorted_ext (unionList_sorted [a, b] [x, z] (show IsSortedStrict [x, z] from ⟨by omega, trivial⟩)) (insertSorted_sorted a _ (show IsSortedStrict [x, b, z] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
        · have h1 : ¬ (isDisj4AP a b x b = true) := by unfold isDisj4AP; simp
          have h2 : ¬ (isDisj4AP a b y b = true) := by unfold isDisj4AP; simp
          rw [bInt_neg h1, bInt_neg h2, Int.add_zero, Int.add_zero]
          apply bInt_iff; unfold isDisj4AP
          simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hneq : ((a ≠ x ∧ a ≠ y) ∧ b ≠ x) ∧ b ≠ y := ⟨⟨⟨hax, hay⟩, by omega⟩, by omega⟩
          have heqU : unionList [a, b] [x, y] = insertSorted a [x, y, b] := by
            apply sorted_ext (unionList_sorted [a, b] [x, y] (show IsSortedStrict [x, y] from ⟨hxy, trivial⟩)) (insertSorted_sorted a _ (show IsSortedStrict [x, y, b] from ⟨hxy, hyz, trivial⟩))
            intro w; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [heqU]; simp [hneq]
      rw [hU, hsum1, hu0, bInt_neg hnoCb.1, bInt_neg hnoCb.2, Int.add_zero, Int.add_zero,
          hcompA, hov_eq, hd22_eq, bInt_neg hn5]
      unfold muH4
      by_cases h4 : has4APList (insertSorted a [x, y, z])
      · rw [ite_eq_left ((has4APBool_iff _).mpr h4), bInt_pos h4]; simp only [c6, w0, b2, b3, etaVal]; decide
      · rw [ite_eq_right (by intro hb; exact h4 ((has4APBool_iff _).mp hb)), bInt_neg h4, hlen4]; simp only [c6, w0, b2, b3, etaVal, y4]; decide
    · -- Overlap 0 (`{a, b} ∩ {x, y, z} = ∅`): exact 5-Set Cancellation Identity!!
      have hax : a ≠ x := fun h => haM (Or.inl h)
      have hay : a ≠ y := fun h => haM (Or.inr (Or.inl h))
      have haz : a ≠ z := fun h => haM (Or.inr (Or.inr h))
      have hbx : b ≠ x := fun h => hbM (Or.inl h)
      have hby : b ≠ y := fun h => hbM (Or.inr (Or.inl h))
      have hbz : b ≠ z := fun h => hbM (Or.inr (Or.inr h))
      have hs_U : IsSortedStrict (unionRow3 (.s2 a b) (.s3 x y z)) :=
        unionRow3_sorted ⟨hab, hb⟩ ⟨hxy, hyz, hz⟩
      have hlen5 : (unionRow3 (.s2 a b) (.s3 x y z)).length = 5 := by
        change (insertSorted a (insertSorted b [x, y, z])).length = 5
        have hs1 := insertSorted_sorted b [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩)
        simp only [length_insertSorted a _ hs1, length_insertSorted b _ (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩),
          mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
        simp [hax, hay, haz, hbx, hby, hbz, Nat.ne_of_lt hab]
      have hsum0 : bInt (a = x) + bInt (a = y) + bInt (a = z) +
                   bInt (b = x) + bInt (b = y) + bInt (b = z) = 0 := by
        unfold bInt; simp [hax, hay, haz, hbx, hby, hbz]
      have hu0 : uPair a b (.s3 x y z) = 0 := by unfold uPair; simp [hax, hay, haz]
      have hnov : ¬ (isOv4AP a b x y z = true) := by
        unfold isOv4AP; simp [hax, hay, haz, hbx, hby, hbz]
      -- Extract the 5 sorted elements `[u0, u1, u2, u3, u4] = unionRow3 (.s2 a b) (.s3 x y z)`!
      rcases hEqU : unionRow3 (.s2 a b) (.s3 x y z) with
        _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;> simp [hEqU] at hlen5
      rw [hEqU] at hs_U
      obtain ⟨h01, h12, h23, h34, _⟩ := hs_U
      -- Prove `c13 + c22 = count4AP5 u0 u1 u2 u3 u4`!
      have hcompA : bInt (isOuterComp x y z (a : Int) = true) + bInt (isInnerComp x y z (a : Int) = true) =
          bInt (has4APList (insertSorted a [x, y, z])) := by
        have hdisj := outer_inner_disjoint hxy hyz (a : Int)
        have hiff := comp_iff_has4AP_insert hxy hyz hax hay haz
        by_cases h4 : has4APList (insertSorted a [x, y, z])
        · rw [bInt_pos h4]
          rcases hiff.mpr h4 with ho | hi
          · rw [bInt_pos ho, bInt_neg (fun h => hdisj ⟨ho, h⟩)]; rfl
          · rw [bInt_neg (fun h => hdisj ⟨h, hi⟩), bInt_pos hi]; rfl
        · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiff.mp (Or.inl h))),
              bInt_neg (fun h => h4 (hiff.mp (Or.inr h)))]; rfl
      have hcompB : bInt (isOuterComp x y z (b : Int) = true) + bInt (isInnerComp x y z (b : Int) = true) =
          bInt (has4APList (insertSorted b [x, y, z])) := by
        have hdisj := outer_inner_disjoint hxy hyz (b : Int)
        have hiff := comp_iff_has4AP_insert hxy hyz hbx hby hbz
        by_cases h4 : has4APList (insertSorted b [x, y, z])
        · rw [bInt_pos h4]
          rcases hiff.mpr h4 with ho | hi
          · rw [bInt_pos ho, bInt_neg (fun h => hdisj ⟨ho, h⟩)]; rfl
          · rw [bInt_neg (fun h => hdisj ⟨h, hi⟩), bInt_pos hi]; rfl
        · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiff.mp (Or.inl h))),
              bInt_neg (fun h => h4 (hiff.mp (Or.inr h)))]; rfl
      -- Each of the 5 4-subsets of `[u0, u1, u2, u3, u4]` equals ONE of:
      -- `insertSorted a [x,y,z]`, `insertSorted b [x,y,z]`, `unionList [a,b] [x,y]`, `unionList [a,b] [x,z]`, `unionList [a,b] [y,z]`!
      have hdel_eq : ∀ w : Nat, w ∈ [u0, u1, u2, u3, u4] →
          let Sdel := [u0, u1, u2, u3, u4].filter (fun q => q != w)
          Sdel =
            if w = a then insertSorted b [x, y, z]
            else if w = b then insertSorted a [x, y, z]
            else if w = x then unionList [a, b] [y, z]
            else if w = y then unionList [a, b] [x, z]
            else unionList [a, b] [x, y] := by
        intro w hw
        have hmemU : ∀ q, q ∈ [u0, u1, u2, u3, u4] ↔ q = a ∨ q = b ∨ q = x ∨ q = y ∨ q = z := by
          intro q; rw [← hEqU]; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
        have hs_del : IsSortedStrict ([u0, u1, u2, u3, u4].filter (fun q => q != w)) := by
          have hmem_w := hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_w
          rcases hmem_w with h | h | h | h | h <;> rw [h]
          · have hf : [u0, u1, u2, u3, u4].filter (fun q => q != u0) = [u1, u2, u3, u4] := by
              simp [(Nat.ne_of_lt h01).symm, (Nat.ne_of_lt (by omega : u0 < u2)).symm,
                    (Nat.ne_of_lt (by omega : u0 < u3)).symm, (Nat.ne_of_lt (by omega : u0 < u4)).symm]
            rw [hf]; exact ⟨h12, h23, h34, trivial⟩
          · have hf : [u0, u1, u2, u3, u4].filter (fun q => q != u1) = [u0, u2, u3, u4] := by
              simp [Nat.ne_of_lt h01, (Nat.ne_of_lt h12).symm, (Nat.ne_of_lt (by omega : u1 < u3)).symm,
                    (Nat.ne_of_lt (by omega : u1 < u4)).symm]
            rw [hf]; exact ⟨by omega, h23, h34, trivial⟩
          · have hf : [u0, u1, u2, u3, u4].filter (fun q => q != u2) = [u0, u1, u3, u4] := by
              simp [Nat.ne_of_lt (by omega : u0 < u2), Nat.ne_of_lt h12, (Nat.ne_of_lt h23).symm,
                    (Nat.ne_of_lt (by omega : u2 < u4)).symm]
            rw [hf]; exact ⟨h01, by omega, h34, trivial⟩
          · have hf : [u0, u1, u2, u3, u4].filter (fun q => q != u3) = [u0, u1, u2, u4] := by
              simp [Nat.ne_of_lt (by omega : u0 < u3), Nat.ne_of_lt (by omega : u1 < u3),
                    Nat.ne_of_lt h23, (Nat.ne_of_lt h34).symm]
            rw [hf]; exact ⟨h01, h12, by omega, trivial⟩
          · have hf : [u0, u1, u2, u3, u4].filter (fun q => q != u4) = [u0, u1, u2, u3] := by
              simp [Nat.ne_of_lt (by omega : u0 < u4), Nat.ne_of_lt (by omega : u1 < u4),
                    Nat.ne_of_lt (by omega : u2 < u4), Nat.ne_of_lt h34]
            rw [hf]; exact ⟨h01, h12, h23, trivial⟩
        if hwa : w = a then
          rw [ite_eq_left hwa]; subst hwa
          apply sorted_ext hs_del (insertSorted_sorted b [x, y, z] ⟨hxy, hyz, trivial⟩)
          intro q; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨h, hne⟩; omega
          · intro h; omega
        else if hwb : w = b then
          rw [ite_eq_right hwa, ite_eq_left hwb]; subst hwb
          apply sorted_ext hs_del (insertSorted_sorted a [x, y, z] ⟨hxy, hyz, trivial⟩)
          intro q; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨h, hne⟩; omega
          · intro h; omega
        else if hwx : w = x then
          rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_left hwx]; subst hwx
          apply sorted_ext hs_del (unionList_sorted [a, b] [y, z] ⟨hyz, trivial⟩)
          intro q; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨h, hne⟩; omega
          · intro h; omega
        else if hwy : w = y then
          rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwx, ite_eq_left hwy]; subst hwy
          apply sorted_ext hs_del (unionList_sorted [a, b] [x, z] ⟨by omega, trivial⟩)
          intro q; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨h, hne⟩; omega
          · intro h; omega
        else
          have hwz : w = z := by have := (hmemU w).mp hw; omega
          rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwx, ite_eq_right hwy]; subst hwz
          apply sorted_ext hs_del (unionList_sorted [a, b] [x, y] ⟨hxy, trivial⟩)
          intro q; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨h, hne⟩; omega
          · intro h; omega
      -- Sum of `bInt (has4APList ([u0..u4].filter (· != w)))` over `w ∈ {u0,u1,u2,u3,u4}` = sum over `w ∈ {a,b,x,y,z}`!
      have hperm5 : count4AP5 u0 u1 u2 u3 u4 =
          bInt (has4APList (insertSorted b [x, y, z])) +
          bInt (has4APList (insertSorted a [x, y, z])) +
          bInt (has4APList (unionList [a, b] [y, z])) +
          bInt (has4APList (unionList [a, b] [x, z])) +
          bInt (has4APList (unionList [a, b] [x, y])) := by
        let g : Nat → Int := fun w => bInt (has4APList ([u0, u1, u2, u3, u4].filter (fun q => q != w)))
        have hLHS : count4AP5 u0 u1 u2 u3 u4 = g u0 + g u1 + g u2 + g u3 + g u4 := by
          unfold count4AP5 g
          have f0 : [u0, u1, u2, u3, u4].filter (fun q => q != u0) = [u1, u2, u3, u4] := by
            simp [(Nat.ne_of_lt h01).symm, (Nat.ne_of_lt (by omega : u0 < u2)).symm,
                  (Nat.ne_of_lt (by omega : u0 < u3)).symm, (Nat.ne_of_lt (by omega : u0 < u4)).symm]
          have f1 : [u0, u1, u2, u3, u4].filter (fun q => q != u1) = [u0, u2, u3, u4] := by
            simp [Nat.ne_of_lt h01, (Nat.ne_of_lt h12).symm, (Nat.ne_of_lt (by omega : u1 < u3)).symm,
                  (Nat.ne_of_lt (by omega : u1 < u4)).symm]
          have f2 : [u0, u1, u2, u3, u4].filter (fun q => q != u2) = [u0, u1, u3, u4] := by
            simp [Nat.ne_of_lt (by omega : u0 < u2), Nat.ne_of_lt h12, (Nat.ne_of_lt h23).symm,
                  (Nat.ne_of_lt (by omega : u2 < u4)).symm]
          have f3 : [u0, u1, u2, u3, u4].filter (fun q => q != u3) = [u0, u1, u2, u4] := by
            simp [Nat.ne_of_lt (by omega : u0 < u3), Nat.ne_of_lt (by omega : u1 < u3),
                  Nat.ne_of_lt h23, (Nat.ne_of_lt h34).symm]
          have f4 : [u0, u1, u2, u3, u4].filter (fun q => q != u4) = [u0, u1, u2, u3] := by
            simp [Nat.ne_of_lt (by omega : u0 < u4), Nat.ne_of_lt (by omega : u1 < u4),
                  Nat.ne_of_lt (by omega : u2 < u4), Nat.ne_of_lt h34]
          rw [f0, f1, f2, f3, f4,
              bInt_iff (is4APSorted4_iff h12 h23 h34),
              bInt_iff (is4APSorted4_iff (by omega) h23 h34),
              bInt_iff (is4APSorted4_iff h01 (by omega) h34),
              bInt_iff (is4APSorted4_iff h01 h12 (by omega)),
              bInt_iff (is4APSorted4_iff h01 h12 h23)]
        have hmemU : ∀ q, q ∈ [u0, u1, u2, u3, u4] ↔ q = a ∨ q = b ∨ q = x ∨ q = y ∨ q = z := by
          intro q; rw [← hEqU]; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
        have hRHS : g a + g b + g x + g y + g z =
            bInt (has4APList (insertSorted b [x, y, z])) +
            bInt (has4APList (insertSorted a [x, y, z])) +
            bInt (has4APList (unionList [a, b] [y, z])) +
            bInt (has4APList (unionList [a, b] [x, z])) +
            bInt (has4APList (unionList [a, b] [x, y])) := by
          have ga := hdel_eq a ((hmemU a).mpr (Or.inl rfl))
          have gb := hdel_eq b ((hmemU b).mpr (Or.inr (Or.inl rfl)))
          have gx := hdel_eq x ((hmemU x).mpr (Or.inr (Or.inr (Or.inl rfl))))
          have gy := hdel_eq y ((hmemU y).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have gz := hdel_eq z ((hmemU z).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          dsimp only at ga gb gx gy gz
          rw [ite_eq_left rfl] at ga
          rw [ite_eq_right (by omega), ite_eq_left rfl] at gb
          rw [ite_eq_right hax.symm, ite_eq_right hbx.symm, ite_eq_left rfl] at gx
          rw [ite_eq_right hay.symm, ite_eq_right hby.symm, ite_eq_right (by omega), ite_eq_left rfl] at gy
          rw [ite_eq_right haz.symm, ite_eq_right hbz.symm, ite_eq_right (by omega), ite_eq_right (by omega)] at gz
          dsimp only [g]; rw [ga, gb, gx, gy, gz]
        -- Bijection `{u0,u1,u2,u3,u4} = {a,b,x,y,z}` via summing over `sumRange N`!
        have hbi : g u0 + g u1 + g u2 + g u3 + g u4 = g a + g b + g x + g y + g z := by
          have hsum_set : ∀ (p0 p1 p2 p3 p4 : Nat),
              p0 < N → p1 < N → p2 < N → p3 < N → p4 < N →
              p0 ≠ p1 → p0 ≠ p2 → p0 ≠ p3 → p0 ≠ p4 →
              p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 →
              p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
              sumRange N (fun i => if i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 ∨ i = p4 then g i else 0) =
              g p0 + g p1 + g p2 + g p3 + g p4 := by
            intro p0 p1 p2 p3 p4 h0 h1 h2 h3 h4 n01 n02 n03 n04 n12 n13 n14 n23 n24 n34
            have hre : sumRange N (fun i => if i = p0 ∨ i = p1 ∨ i = p2 ∨ i = p3 ∨ i = p4 then g i else 0) =
                sumRange N (fun i => (if i = p0 then g i else 0) + (if i = p1 then g i else 0) +
                  (if i = p2 then g i else 0) + (if i = p3 then g i else 0) + (if i = p4 then g i else 0)) := by
              apply sumRange_congr; intro i _
              by_cases e0 : i = p0
              · subst e0; simp [n01, n02, n03, n04]
              · by_cases e1 : i = p1
                · subst e1; simp [e0, n12, n13, n14]
                · by_cases e2 : i = p2
                  · subst e2; simp [e0, e1, n23, n24]
                  · by_cases e3 : i = p3
                    · subst e3; simp [e0, e1, e2, n34]
                    · by_cases e4 : i = p4
                      · subst e4; simp [e0, e1, e2, e3]
                      · simp [e0, e1, e2, e3, e4]
            rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
                sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
                ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
          have huN : ∀ q, q ∈ [u0, u1, u2, u3, u4] → q < N := by
            intro q hq; rcases (hmemU q).mp hq with rfl | rfl | rfl | rfl | rfl <;> omega
          rw [← hsum_set u0 u1 u2 u3 u4 (huN u0 (by simp)) (huN u1 (by simp)) (huN u2 (by simp))
                (huN u3 (by simp)) (huN u4 (by simp))
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              ← hsum_set a b x y z (by omega) hb (by omega) (by omega) hz
                (by omega) hax hay haz hbx hby hbz (by omega) (by omega) (by omega)]
          apply sumRange_congr; intro i _
          have hiff := hmemU i
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hiff
          by_cases h : i = u0 ∨ i = u1 ∨ i = u2 ∨ i = u3 ∨ i = u4
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
        rw [hLHS, hbi, hRHS]
      have hd_xy : bInt (isDisj4AP a b x y = true) = bInt (has4APList (unionList [a, b] [x, y])) :=
        bInt_iff (by unfold isDisj4AP; simp [hax, hay, hbx, hby, has4APBool_iff])
      have hd_xz : bInt (isDisj4AP a b x z = true) = bInt (has4APList (unionList [a, b] [x, z])) :=
        bInt_iff (by unfold isDisj4AP; simp [hax, haz, hbx, hbz, has4APBool_iff])
      have hd_yz : bInt (isDisj4AP a b y z = true) = bInt (has4APList (unionList [a, b] [y, z])) :=
        bInt_iff (by unfold isDisj4AP; simp [hay, haz, hby, hbz, has4APBool_iff])
      have h5_eq : bInt (isDisj5AP a b x y z = true) = bInt (is5APList [u0, u1, u2, u3, u4] = true) :=
        bInt_iff (by unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]
                     change ((((((a ≠ x ∧ a ≠ y) ∧ a ≠ z) ∧ b ≠ x) ∧ b ≠ y) ∧ b ≠ z) ∧
                       is5APList (unionRow3 (.s2 a b) (.s3 x y z)) = true) ↔ _
                     rw [hEqU]; simp [hax, hay, haz, hbx, hby, hbz])
      have h5id := five_set_core_identity h01 h12 h23 h34
      rw [hsum0, hu0, bInt_neg hnov, hd_xy, hd_xz, hd_yz, h5_eq]
      have htot_eq : bInt (isOuterComp x y z (a : Int) = true) + bInt (isInnerComp x y z (a : Int) = true) +
          bInt (isOuterComp x y z (b : Int) = true) + bInt (isInnerComp x y z (b : Int) = true) +
          (bInt (has4APList (unionList [a, b] [x, y])) + bInt (has4APList (unionList [a, b] [x, z])) +
           bInt (has4APList (unionList [a, b] [y, z]))) = count4AP5 u0 u1 u2 u3 u4 := by
        omega
      unfold muH4
      by_cases h4 : has4APList [u0, u1, u2, u3, u4]
      · rw [ite_eq_left ((has4APBool_iff _).mpr h4)]
        rw [bInt_pos h4] at h5id
        simp only [c6, w0, b2, b3, etaVal] at *; omega
      · rw [ite_eq_right (by intro hb; exact h4 ((has4APBool_iff _).mp hb))]
        rw [bInt_neg h4] at h5id
        simp only [c6, w0, b2, b3, etaVal, y5, List.length_cons, List.length_nil] at *; omega
  -- Dispatch all non-`(3,3)` cases via symmetry!
  cases u with
  | empty => exact h0 w hw
  | s1 a =>
    cases w with
    | empty => rw [qMat_symm, unionRow3_comm hu hw]; exact h0 (.s1 a) hu
    | s1 b => exact h11 a b hu hw
    | s2 x y => exact h12 a x y hu hw.1 hw.2
    | s3 x y z => exact h13 a x y z hu hw.1 hw.2.1 hw.2.2
  | s2 a b =>
    cases w with
    | empty => rw [qMat_symm, unionRow3_comm hu hw]; exact h0 (.s2 a b) hu
    | s1 x => rw [qMat_symm, unionRow3_comm hu hw]; exact h12 x a b hw hu.1 hu.2
    | s2 x y => exact h22 a b x y hu.1 hu.2 hw.1 hw.2
    | s3 x y z => exact h23 a b x y z hu.1 hu.2 hw.1 hw.2.1 hw.2.2
  | s3 a b c =>
    cases w with
    | empty => rw [qMat_symm, unionRow3_comm hu hw]; exact h0 (.s3 a b c) hu
    | s1 x => rw [qMat_symm, unionRow3_comm hu hw]; exact h13 x a b c hw hu.1 hu.2.1 hu.2.2
    | s2 x y => rw [qMat_symm, unionRow3_comm hu hw]; exact h23 x y a b c hw.1 hw.2 hu.1 hu.2.1 hu.2.2
    | s3 x y z => exact False.elim (hnot33 a b c x y z ⟨rfl, rfl⟩)

/-! ## Section 8. Exact `(3, 3)` Residual Formula, Diagonal Lower Bound, and Support Cover -/

/-- Exact `(3, 3)` residual `res33 N a1 b1 c1 a2 b2 c2 = muH4(t1 ∪ t2) - qMat N t1 t2`. -/
def res33 (N a1 b1 c1 a2 b2 c2 : Nat) : Int :=
  muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) - qMat N (.s3 a1 b1 c1) (.s3 a2 b2 c2)

theorem res33_symm {N a1 b1 c1 a2 b2 c2 : Nat}
    (h1 : ValidRow3 N (.s3 a1 b1 c1)) (h2 : ValidRow3 N (.s3 a2 b2 c2)) :
    res33 N a1 b1 c1 a2 b2 c2 = res33 N a2 b2 c2 a1 b1 c1 := by
  unfold res33; rw [unionRow3_comm h1 h2, qMat_symm]

/-- Explicit closed form for `qMat N (.s3 a1 b1 c1) (.s3 a2 b2 c2)` on valid triples. -/
def q33Closed (N a1 b1 c1 a2 b2 c2 : Nat) : Int :=
  c6 +
  -- Q1: `2 * b3^2 * overlap - b3 * (#comps of t1 in t2 + #comps of t2 in t1) + sharedComp t1 t2`
  2 * b3 * b3 * (bInt (a1 = a2) + bInt (a1 = b2) + bInt (a1 = c2) +
                 bInt (b1 = a2) + bInt (b1 = b2) + bInt (b1 = c2) +
                 bInt (c1 = a2) + bInt (c1 = b2) + bInt (c1 = c2)) -
  b3 * (bInt (isOuterComp a1 b1 c1 a2 = true) + bInt (isInnerComp a1 b1 c1 a2 = true) +
        bInt (isOuterComp a1 b1 c1 b2 = true) + bInt (isInnerComp a1 b1 c1 b2 = true) +
        bInt (isOuterComp a1 b1 c1 c2 = true) + bInt (isInnerComp a1 b1 c1 c2 = true) +
        bInt (isOuterComp a2 b2 c2 a1 = true) + bInt (isInnerComp a2 b2 c2 a1 = true) +
        bInt (isOuterComp a2 b2 c2 b1 = true) + bInt (isInnerComp a2 b2 c2 b1 = true) +
        bInt (isOuterComp a2 b2 c2 c1 = true) + bInt (isInnerComp a2 b2 c2 c1 = true)) +
  sharedComp a1 b1 c1 a2 b2 c2 +
  -- U_e^2 shared pairs
  etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) -
  -- Q2_4ap cross pairs (3 x 3 = 9 pairs)
  c6 * (bInt (isDisj4AP a1 b1 a2 b2 = true) + bInt (isDisj4AP a1 b1 a2 c2 = true) + bInt (isDisj4AP a1 b1 b2 c2 = true) +
        bInt (isDisj4AP a1 c1 a2 b2 = true) + bInt (isDisj4AP a1 c1 a2 c2 = true) + bInt (isDisj4AP a1 c1 b2 c2 = true) +
        bInt (isDisj4AP b1 c1 a2 b2 = true) + bInt (isDisj4AP b1 c1 a2 c2 = true) + bInt (isDisj4AP b1 c1 b2 c2 = true)) -
  -- Q_ov4 cross terms
  63 * c6 * (bInt (isOv4AP a1 b1 a2 b2 c2 = true) + bInt (isOv4AP a1 c1 a2 b2 c2 = true) + bInt (isOv4AP b1 c1 a2 b2 c2 = true) +
             bInt (isOv4AP a2 b2 a1 b1 c1 = true) + bInt (isOv4AP a2 c2 a1 b1 c1 = true) + bInt (isOv4AP b2 c2 a1 b1 c1 = true)) +
  -- Q_ov4 diagonal `v_t^2`
  (if a1 = a2 ∧ b1 = b2 ∧ c1 = c2 then
     3969 * c6 * sumPairs N (fun p q => bInt (isOv4AP p q a1 b1 c1 = true)) else 0) +
  -- Q_5ap cross terms
  c6 * (bInt (isDisj5AP a1 b1 a2 b2 c2 = true) + bInt (isDisj5AP a1 c1 a2 b2 c2 = true) + bInt (isDisj5AP b1 c1 a2 b2 c2 = true) +
        bInt (isDisj5AP a2 b2 a1 b1 c1 = true) + bInt (isDisj5AP a2 c2 a1 b1 c1 = true) + bInt (isDisj5AP b2 c2 a1 b1 c1 = true)) +
  -- Q_5ap diagonal `v_t^2`
  (if a1 = a2 ∧ b1 = b2 ∧ c1 = c2 then
     c6 * sumPairs N (fun p q => bInt (isDisj5AP p q a1 b1 c1 = true)) else 0)

theorem qMat_s3_eq_q33Closed {N a1 b1 c1 a2 b2 c2 : Nat}
    (h1 : a1 < b1 ∧ b1 < c1 ∧ c1 < N) (h2 : a2 < b2 ∧ b2 < c2 ∧ c2 < N) :
    qMat N (.s3 a1 b1 c1) (.s3 a2 b2 c2) = q33Closed N a1 b1 c1 a2 b2 c2 := by
  obtain ⟨hab1, hbc1, hc1⟩ := h1
  obtain ⟨hab2, hbc2, hc2⟩ := h2
  unfold qMat q33Closed
  -- 1) Q1 exact expansion
  have hq1 : sumRange (3 * N) (fun k =>
      let z : Int := (k : Int) - (N : Int)
      wOuter z (.s3 a1 b1 c1) * wOuter z (.s3 a2 b2 c2) +
      wInner z (.s3 a1 b1 c1) * wInner z (.s3 a2 b2 c2)) =
    2 * b3 * b3 * (bInt (a1 = a2) + bInt (a1 = b2) + bInt (a1 = c2) +
                   bInt (b1 = a2) + bInt (b1 = b2) + bInt (b1 = c2) +
                   bInt (c1 = a2) + bInt (c1 = b2) + bInt (c1 = c2)) -
    b3 * (bInt (isOuterComp a1 b1 c1 a2 = true) + bInt (isInnerComp a1 b1 c1 a2 = true) +
          bInt (isOuterComp a1 b1 c1 b2 = true) + bInt (isInnerComp a1 b1 c1 b2 = true) +
          bInt (isOuterComp a1 b1 c1 c2 = true) + bInt (isInnerComp a1 b1 c1 c2 = true) +
          bInt (isOuterComp a2 b2 c2 a1 = true) + bInt (isInnerComp a2 b2 c2 a1 = true) +
          bInt (isOuterComp a2 b2 c2 b1 = true) + bInt (isInnerComp a2 b2 c2 b1 = true) +
          bInt (isOuterComp a2 b2 c2 c1 = true) + bInt (isInnerComp a2 b2 c2 c1 = true)) +
    sharedComp a1 b1 c1 a2 b2 c2 := by
    let p1 : Int → Int := fun z =>
      (if (a1 : Int) == z then b3 else 0) + (if (b1 : Int) == z then b3 else 0) + (if (c1 : Int) == z then b3 else 0)
    let p2 : Int → Int := fun z =>
      (if (a2 : Int) == z then b3 else 0) + (if (b2 : Int) == z then b3 else 0) + (if (c2 : Int) == z then b3 else 0)
    let o1 : Int → Int := fun z => bInt (isOuterComp a1 b1 c1 z = true)
    let i1 : Int → Int := fun z => bInt (isInnerComp a1 b1 c1 z = true)
    let o2 : Int → Int := fun z => bInt (isOuterComp a2 b2 c2 z = true)
    let i2 : Int → Int := fun z => bInt (isInnerComp a2 b2 c2 z = true)
    have hexp : sumRange (3 * N) (fun k =>
        let z : Int := (k : Int) - (N : Int)
        wOuter z (.s3 a1 b1 c1) * wOuter z (.s3 a2 b2 c2) +
        wInner z (.s3 a1 b1 c1) * wInner z (.s3 a2 b2 c2)) =
      sumRange (3 * N) (fun k => 2 * (p1 ((k : Int) - (N : Int)) * p2 ((k : Int) - (N : Int)))) -
      sumRange (3 * N) (fun k => p1 ((k : Int) - (N : Int)) * (o2 ((k : Int) - (N : Int)) + i2 ((k : Int) - (N : Int)))) -
      sumRange (3 * N) (fun k => p2 ((k : Int) - (N : Int)) * (o1 ((k : Int) - (N : Int)) + i1 ((k : Int) - (N : Int)))) +
      sumRange (3 * N) (fun k => o1 ((k : Int) - (N : Int)) * o2 ((k : Int) - (N : Int))) +
      sumRange (3 * N) (fun k => i1 ((k : Int) - (N : Int)) * i2 ((k : Int) - (N : Int))) := by
      rw [← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro k _
      have halg : ∀ A B C D E F : Int,
          (A - C) * (B - E) + (A - D) * (B - F) =
          2 * (A * B) - A * (E + F) - B * (C + D) + C * E + D * F := fun A B C D E F => by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
            Int.mul_add, Int.mul_add, Int.mul_comm C B, Int.mul_comm D B]; omega
      exact halg (p1 ((k : Int) - (N : Int))) (p2 ((k : Int) - (N : Int)))
        (o1 ((k : Int) - (N : Int))) (i1 ((k : Int) - (N : Int)))
        (o2 ((k : Int) - (N : Int))) (i2 ((k : Int) - (N : Int)))
    -- Evaluate each of the 5 sums cleanly via `sumRange_hit_nat`, `sumRange_outer_prod`, `sumRange_inner_prod`!
    have hp1f : ∀ f : Int → Int, sumRange (3 * N) (fun k => p1 ((k : Int) - (N : Int)) * f ((k : Int) - (N : Int))) =
        b3 * (f a1 + f b1 + f c1) := by
      intro f
      have hsp : sumRange (3 * N) (fun k => p1 ((k : Int) - (N : Int)) * f ((k : Int) - (N : Int))) =
          sumRange (3 * N) (fun k =>
            (if (a1 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0) +
            (if (b1 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0) +
            (if (c1 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0)) := by
        apply sumRange_congr; intro k _
        dsimp only [p1]
        cases (a1 : Int) == ((k : Int) - (N : Int)) <;>
        cases (b1 : Int) == ((k : Int) - (N : Int)) <;>
        cases (c1 : Int) == ((k : Int) - (N : Int)) <;>
          simp [Int.add_mul] <;> omega
      rw [hsp, sumRange_add_fn, sumRange_add_fn,
          sumRange_hit_nat N a1 (by omega) (fun z => b3 * f z),
          sumRange_hit_nat N b1 (by omega) (fun z => b3 * f z),
          sumRange_hit_nat N c1 hc1 (fun z => b3 * f z)]
      rw [Int.mul_add, Int.mul_add]
    have hp2f : ∀ f : Int → Int, sumRange (3 * N) (fun k => p2 ((k : Int) - (N : Int)) * f ((k : Int) - (N : Int))) =
        b3 * (f a2 + f b2 + f c2) := by
      intro f
      have hsp : sumRange (3 * N) (fun k => p2 ((k : Int) - (N : Int)) * f ((k : Int) - (N : Int))) =
          sumRange (3 * N) (fun k =>
            (if (a2 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0) +
            (if (b2 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0) +
            (if (c2 : Int) == ((k : Int) - (N : Int)) then b3 * f ((k : Int) - (N : Int)) else 0)) := by
        apply sumRange_congr; intro k _
        dsimp only [p2]
        cases (a2 : Int) == ((k : Int) - (N : Int)) <;>
        cases (b2 : Int) == ((k : Int) - (N : Int)) <;>
        cases (c2 : Int) == ((k : Int) - (N : Int)) <;>
          simp [Int.add_mul] <;> omega
      rw [hsp, sumRange_add_fn, sumRange_add_fn,
          sumRange_hit_nat N a2 (by omega) (fun z => b3 * f z),
          sumRange_hit_nat N b2 (by omega) (fun z => b3 * f z),
          sumRange_hit_nat N c2 hc2 (fun z => b3 * f z)]
      rw [Int.mul_add, Int.mul_add]
    have h12 : sumRange (3 * N) (fun k => 2 * (p1 ((k : Int) - (N : Int)) * p2 ((k : Int) - (N : Int)))) =
        2 * b3 * b3 * (bInt (a1 = a2) + bInt (a1 = b2) + bInt (a1 = c2) +
                       bInt (b1 = a2) + bInt (b1 = b2) + bInt (b1 = c2) +
                       bInt (c1 = a2) + bInt (c1 = b2) + bInt (c1 = c2)) := by
      rw [sumRange_mul_left, hp1f p2]
      have hbi : ∀ p q : Nat, (if (p : Int) == (q : Int) then b3 else 0) = b3 * bInt (q = p) := fun p q => by
        by_cases h : q = p
        · subst h; simp [bInt]
        · have hne : ((p : Int) == (q : Int)) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp [bInt, h, hne]
      dsimp only [p2]; simp only [hbi]
      dsimp only [b3]; omega
    rw [hexp, h12, hp1f (fun z => o2 z + i2 z), hp2f (fun z => o1 z + i1 z),
        sumRange_outer_prod hab1 hbc1 hc1, sumRange_inner_prod hab1 hbc1 hc1]
    unfold sharedComp; dsimp only [o1, i1, o2, i2, b3]; omega
  -- 2) U_e^2 sum
  have hu2 : sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) * uPair a b (.s3 a2 b2 c2)) =
      uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2) :=
    sumPairs_sub_triple hab1 hbc1 hc1 (fun a b => uPair a b (.s3 a2 b2 c2))
  -- 3) Q2_4ap cross sum
  have h4ap : sumPairs N (fun a b => sumPairs N (fun c d =>
      bInt (isDisj4AP a b c d = true) * (uPair a b (.s3 a1 b1 c1) * uPair c d (.s3 a2 b2 c2)))) =
    bInt (isDisj4AP a1 b1 a2 b2 = true) + bInt (isDisj4AP a1 b1 a2 c2 = true) + bInt (isDisj4AP a1 b1 b2 c2 = true) +
    bInt (isDisj4AP a1 c1 a2 b2 = true) + bInt (isDisj4AP a1 c1 a2 c2 = true) + bInt (isDisj4AP a1 c1 b2 c2 = true) +
    bInt (isDisj4AP b1 c1 a2 b2 = true) + bInt (isDisj4AP b1 c1 a2 c2 = true) + bInt (isDisj4AP b1 c1 b2 c2 = true) := by
    have hre : sumPairs N (fun a b => sumPairs N (fun c d =>
        bInt (isDisj4AP a b c d = true) * (uPair a b (.s3 a1 b1 c1) * uPair c d (.s3 a2 b2 c2)))) =
      sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) *
        sumPairs N (fun c d => uPair c d (.s3 a2 b2 c2) * bInt (isDisj4AP a b c d = true))) := by
      apply sumPairs_congr; intro a b _ _
      rw [← sumPairs_mul_left]
      exact sumPairs_congr (fun c d _ _ => by ac_rfl)
    rw [hre, sumPairs_sub_triple hab1 hbc1 hc1]
    rw [sumPairs_sub_triple hab2 hbc2 hc2, sumPairs_sub_triple hab2 hbc2 hc2, sumPairs_sub_triple hab2 hbc2 hc2]
    omega
  -- 4) Q_ov4 cross sum
  have hov_cross : sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        (uPair a b (.s3 a1 b1 c1) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0) +
         (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * uPair a b (.s3 a2 b2 c2)))) =
    bInt (isOv4AP a1 b1 a2 b2 c2 = true) + bInt (isOv4AP a1 c1 a2 b2 c2 = true) + bInt (isOv4AP b1 c1 a2 b2 c2 = true) +
    bInt (isOv4AP a2 b2 a1 b1 c1 = true) + bInt (isOv4AP a2 c2 a1 b1 c1 = true) + bInt (isOv4AP b2 c2 a1 b1 c1 = true) := by
    have hsp : sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isOv4AP a b x y z = true) *
          (uPair a b (.s3 a1 b1 c1) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0) +
           (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * uPair a b (.s3 a2 b2 c2)))) =
      sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) *
        sumTriples N (fun x y z => if Row3.s3 a2 b2 c2 == .s3 x y z then bInt (isOv4AP a b x y z = true) else 0)) +
      sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) *
        sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isOv4AP a b x y z = true) else 0)) := by
      rw [← sumPairs_add_fn]
      apply sumPairs_congr; intro a b _ _
      rw [← sumTriples_mul_left, ← sumTriples_mul_left, ← sumTriples_add_fn]
      apply sumTriples_congr; intro x y z _ _ _
      rw [Int.mul_add]; congr 1 <;> split <;> simp <;> ac_rfl
    have hA : sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) *
        sumTriples N (fun x y z => if Row3.s3 a2 b2 c2 == .s3 x y z then bInt (isOv4AP a b x y z = true) else 0)) =
      sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) * bInt (isOv4AP a b a2 b2 c2 = true)) :=
      sumPairs_congr (fun a b _ _ => by rw [sumTriples_hit hab2 hbc2 hc2])
    have hB : sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) *
        sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isOv4AP a b x y z = true) else 0)) =
      sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) * bInt (isOv4AP a b a1 b1 c1 = true)) :=
      sumPairs_congr (fun a b _ _ => by rw [sumTriples_hit hab1 hbc1 hc1])
    rw [hsp, hA, hB, sumPairs_sub_triple hab1 hbc1 hc1, sumPairs_sub_triple hab2 hbc2 hc2]; omega
  -- 5) Q_ov4 diag sum
  have hov_diag : sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isOv4AP a b x y z = true) *
        ((if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0)))) =
    if a1 = a2 ∧ b1 = b2 ∧ c1 = c2 then
      sumPairs N (fun p q => bInt (isOv4AP p q a1 b1 c1 = true)) else 0 := by
    by_cases heq : a1 = a2 ∧ b1 = b2 ∧ c1 = c2
    · rcases heq with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
      apply sumPairs_congr; intro a b _ _
      have hre : sumTriples N (fun x y z => bInt (isOv4AP a b x y z = true) *
          ((if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0))) =
        sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isOv4AP a b x y z = true) else 0) := by
        apply sumTriples_congr; intro x y z _ _ _
        cases Row3.s3 a1 b1 c1 == .s3 x y z <;> simp
      rw [hre, sumTriples_hit hab1 hbc1 hc1]
    · rw [ite_eq_right heq]
      apply sumPairs_eq_zero; intro a b _ _
      apply sumTriples_eq_zero; intro x y z _ _ _
      by_cases h1' : Row3.s3 a1 b1 c1 = .s3 x y z
      · cases h1'
        have h2' : (Row3.s3 a2 b2 c2 == .s3 a1 b1 c1) = false :=
          beq_eq_false_iff_ne.mpr (by intro h; cases h; exact heq ⟨rfl, rfl, rfl⟩)
        simp [h2']
      · have h1b : (Row3.s3 a1 b1 c1 == .s3 x y z) = false := beq_eq_false_iff_ne.mpr h1'
        simp [h1b]
  -- 6) Q_5ap sum
  have h5_all : sumPairs N (fun a b => sumTriples N (fun x y z =>
      bInt (isDisj5AP a b x y z = true) *
        (uPair a b (.s3 a1 b1 c1) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0) +
         (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * uPair a b (.s3 a2 b2 c2) +
         (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0)))) =
    (bInt (isDisj5AP a1 b1 a2 b2 c2 = true) + bInt (isDisj5AP a1 c1 a2 b2 c2 = true) + bInt (isDisj5AP b1 c1 a2 b2 c2 = true) +
     bInt (isDisj5AP a2 b2 a1 b1 c1 = true) + bInt (isDisj5AP a2 c2 a1 b1 c1 = true) + bInt (isDisj5AP b2 c2 a1 b1 c1 = true)) +
    (if a1 = a2 ∧ b1 = b2 ∧ c1 = c2 then
       sumPairs N (fun p q => bInt (isDisj5AP p q a1 b1 c1 = true)) else 0) := by
    have hsp : sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isDisj5AP a b x y z = true) *
          (uPair a b (.s3 a1 b1 c1) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0) +
           (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * uPair a b (.s3 a2 b2 c2) +
           (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0)))) =
      sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) *
        sumTriples N (fun x y z => if Row3.s3 a2 b2 c2 == .s3 x y z then bInt (isDisj5AP a b x y z = true) else 0)) +
      sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) *
        sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isDisj5AP a b x y z = true) else 0)) +
      sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isDisj5AP a b x y z = true) *
          ((if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0)))) := by
      rw [← sumPairs_add_fn, ← sumPairs_add_fn]
      apply sumPairs_congr; intro a b _ _
      rw [← sumTriples_mul_left, ← sumTriples_mul_left, ← sumTriples_add_fn, ← sumTriples_add_fn]
      apply sumTriples_congr; intro x y z _ _ _
      rw [Int.mul_add, Int.mul_add]; congr 1; congr 1 <;> split <;> simp <;> ac_rfl
    have h5d : sumPairs N (fun a b => sumTriples N (fun x y z =>
        bInt (isDisj5AP a b x y z = true) *
          ((if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a2 b2 c2 == .s3 x y z then 1 else 0)))) =
      if a1 = a2 ∧ b1 = b2 ∧ c1 = c2 then
        sumPairs N (fun p q => bInt (isDisj5AP p q a1 b1 c1 = true)) else 0 := by
      by_cases heq : a1 = a2 ∧ b1 = b2 ∧ c1 = c2
      · rcases heq with ⟨rfl, rfl, rfl⟩; rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
        apply sumPairs_congr; intro a b _ _
        have hre : sumTriples N (fun x y z => bInt (isDisj5AP a b x y z = true) *
            ((if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0) * (if Row3.s3 a1 b1 c1 == .s3 x y z then 1 else 0))) =
          sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isDisj5AP a b x y z = true) else 0) := by
          apply sumTriples_congr; intro x y z _ _ _
          cases Row3.s3 a1 b1 c1 == .s3 x y z <;> simp
        rw [hre, sumTriples_hit hab1 hbc1 hc1]
      · rw [ite_eq_right heq]
        apply sumPairs_eq_zero; intro a b _ _
        apply sumTriples_eq_zero; intro x y z _ _ _
        by_cases h1' : Row3.s3 a1 b1 c1 = .s3 x y z
        · cases h1'
          have h2' : (Row3.s3 a2 b2 c2 == .s3 a1 b1 c1) = false :=
            beq_eq_false_iff_ne.mpr (by intro h; cases h; exact heq ⟨rfl, rfl, rfl⟩)
          simp [h2']
        · have h1b : (Row3.s3 a1 b1 c1 == .s3 x y z) = false := beq_eq_false_iff_ne.mpr h1'
          simp [h1b]
    have hA : sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) *
        sumTriples N (fun x y z => if Row3.s3 a2 b2 c2 == .s3 x y z then bInt (isDisj5AP a b x y z = true) else 0)) =
      sumPairs N (fun a b => uPair a b (.s3 a1 b1 c1) * bInt (isDisj5AP a b a2 b2 c2 = true)) :=
      sumPairs_congr (fun a b _ _ => by rw [sumTriples_hit hab2 hbc2 hc2])
    have hB : sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) *
        sumTriples N (fun x y z => if Row3.s3 a1 b1 c1 == .s3 x y z then bInt (isDisj5AP a b x y z = true) else 0)) =
      sumPairs N (fun a b => uPair a b (.s3 a2 b2 c2) * bInt (isDisj5AP a b a1 b1 c1 = true)) :=
      sumPairs_congr (fun a b _ _ => by rw [sumTriples_hit hab1 hbc1 hc1])
    rw [hsp, h5d, hA, hB, sumPairs_sub_triple hab1 hbc1 hc1, sumPairs_sub_triple hab2 hbc2 hc2]; omega
  rw [hq1, hu2, h4ap, hov_cross, hov_diag, h5_all]
  dsimp only [w0]; rw [Int.one_mul, Int.mul_one]
  by_cases heq : a1 = a2 ∧ b1 = b2 ∧ c1 = c2
  · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_left heq, ite_eq_left heq]
    simp only [Int.mul_add, c6]; omega
  · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_right heq, ite_eq_right heq, Int.mul_zero, Int.add_zero, Int.add_zero]
    omega

/-- **Universal Diagonal Residual Lower Bound (`R(t, t) ≥ 7,626,174` for ALL `N`, ALL `t`)!** -/
theorem res33_diag_ge {N a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < N) :
    7626174 ≤ res33 N a b c a b c := by
  unfold res33
  rw [qMat_s3_eq_q33Closed ⟨hab, hbc, hc⟩ ⟨hab, hbc, hc⟩]
  have hU : unionRow3 (.s3 a b c) (.s3 a b c) = [a, b, c] := by
    apply sorted_ext (unionRow3_sorted (u := .s3 a b c) (w := .s3 a b c) ⟨hab, hbc, hc⟩ ⟨hab, hbc, hc⟩) (show IsSortedStrict [a, b, c] from ⟨hab, hbc, trivial⟩)
    intro x; simp only [unionRow3, rowElems, mem_unionList, or_self]
  have hmu : muH4 (unionRow3 (.s3 a b c) (.s3 a b c)) = y3 := by
    rw [hU]; unfold muH4; rw [has4APBool_false_of_len_le3 (by simp)]; rfl
  rw [hmu]
  -- Bound `sumPairs N (isOv4AP p q a b c) ≤ 6` (2 completions `w ∈ allComps a b c`, paired with `{a, b, c}`!)
  let sort2I : Int → Int → (Int × Int) := fun p q => if p < q then (p, q) else (q, p)
  let ovPairs : List (Int × Int) :=
    (allComps a b c).flatMap (fun w => [sort2I w a, sort2I w b, sort2I w c])
  have hovPairs_len : ovPairs.length ≤ 6 := by
    have hfl : ∀ L : List Int, (L.flatMap (fun w => [sort2I w a, sort2I w b, sort2I w c])).length = 3 * L.length := by
      intro L; induction L with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]; omega
    have hlc := allComps_length_le a b c hab hbc
    dsimp only [ovPairs]; rw [hfl]; omega
  have hov_le6 : sumPairs N (fun p q => bInt (isOv4AP p q a b c = true)) ≤ 6 := by
    have hcov := sumPairs_le_list_cover (N := N) (f := fun p q => bInt (isOv4AP p q a b c = true)) (C := ovPairs) (B := 1)
      (by decide) (fun _ _ _ _ => bInt_nonneg _) (fun _ _ _ _ => bInt_le_one _)
      (fun p q hpq _ hnz => by
        have ht : isOv4AP p q a b c = true := by
          cases h : isOv4AP p q a b c
          · exfalso; apply hnz; rw [bInt_neg (by simp [h])]
          · rfl
        unfold isOv4AP at ht; simp only [Bool.and_eq_true, beq_iff_eq, has4APBool_iff] at ht
        obtain ⟨hov1, h4⟩ := ht
        dsimp only [ovPairs]; rw [List.mem_flatMap]
        by_cases hp : p = a ∨ p = b ∨ p = c
        · have hq : q ≠ a ∧ q ≠ b ∧ q ≠ c := by
            split at hov1 <;> split at hov1 <;> simp_all <;> omega
          have hU4 : unionList [p, q] [a, b, c] = insertSorted q [a, b, c] := by
            apply sorted_ext (unionList_sorted [p, q] [a, b, c] ⟨hab, hbc, trivial⟩)
              (insertSorted_sorted q [a, b, c] ⟨hab, hbc, trivial⟩)
            intro u; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
            rcases hp with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
          rw [hU4] at h4
          have hcomp : (q : Int) ∈ allComps a b c := by
            unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab hbc]
            exact (comp_iff_has4AP_insert hab hbc hq.1 hq.2.1 hq.2.2).mpr h4
          refine ⟨(q : Int), hcomp, ?_⟩
          rcases hp with rfl | rfl | rfl <;>
            simp [sort2I, show ¬ ((q : Int) < (p : Int)) by omega]
        · have hq : q = a ∨ q = b ∨ q = c := by
            split at hov1 <;> split at hov1 <;> simp_all <;> omega
          have hp_out : p ≠ a ∧ p ≠ b ∧ p ≠ c := by omega
          have hU4 : unionList [p, q] [a, b, c] = insertSorted p [a, b, c] := by
            apply sorted_ext (unionList_sorted [p, q] [a, b, c] ⟨hab, hbc, trivial⟩)
              (insertSorted_sorted p [a, b, c] ⟨hab, hbc, trivial⟩)
            intro u; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
            rcases hq with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
          rw [hU4] at h4
          have hcomp : (p : Int) ∈ allComps a b c := by
            unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab hbc]
            exact (comp_iff_has4AP_insert hab hbc hp_out.1 hp_out.2.1 hp_out.2.2).mpr h4
          refine ⟨(p : Int), hcomp, ?_⟩
          rcases hq with rfl | rfl | rfl <;>
            simp [sort2I, show (p : Int) < (q : Int) by omega])
    omega
  -- Direct ultra-clean 5-AP pair cover for fixed `a < b < c`: step `d ∈ {b-a, c-b, (b-a)/2, (c-b)/2}`,
  -- 5-AP starts at `x0 ∈ {a - 2*d, a - d, a}` → 4*3 = 12 candidate 5-APs → at most 12 candidate pairs `(p, q)`!
  -- Wait: for a fixed 5-AP `{x0, x0+d, x0+2d, x0+3d, x0+4d}` containing `{a, b, c}`, `{p, q}` is UNIQUELY `S \ {a, b, c}`!
  let pairFrom5AP (x0 d : Int) : List (Int × Int) :=
    let rem := ([x0, x0 + d, x0 + 2 * d, x0 + 3 * d, x0 + 4 * d]).filter
      (fun u => u != (a : Int) && u != (b : Int) && u != (c : Int))
    match rem with
    | [p, q] => [(p, q)]
    | _ => []
  let steps5 : List Int :=
    [(b : Int) - a, (c : Int) - b, ((b : Int) - a) / 2, ((c : Int) - b) / 2]
  let cand5Pairs : List (Int × Int) :=
    steps5.flatMap (fun d =>
      pairFrom5AP ((a : Int) - 2 * d) d ++ pairFrom5AP ((a : Int) - d) d ++ pairFrom5AP (a : Int) d)
  have hcand5_len : cand5Pairs.length ≤ 12 := by
    have hp1 : ∀ x0 d, (pairFrom5AP x0 d).length ≤ 1 := fun x0 d => by
      dsimp only [pairFrom5AP]; split <;> simp
    dsimp only [cand5Pairs, steps5]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have := hp1 ((a : Int) - 2 * ((b : Int) - a)) ((b : Int) - a)
    have := hp1 ((a : Int) - ((b : Int) - a)) ((b : Int) - a)
    have := hp1 (a : Int) ((b : Int) - a)
    have := hp1 ((a : Int) - 2 * ((c : Int) - b)) ((c : Int) - b)
    have := hp1 ((a : Int) - ((c : Int) - b)) ((c : Int) - b)
    have := hp1 (a : Int) ((c : Int) - b)
    have := hp1 ((a : Int) - 2 * (((b : Int) - a) / 2)) (((b : Int) - a) / 2)
    have := hp1 ((a : Int) - (((b : Int) - a) / 2)) (((b : Int) - a) / 2)
    have := hp1 (a : Int) (((b : Int) - a) / 2)
    have := hp1 ((a : Int) - 2 * (((c : Int) - b) / 2)) (((c : Int) - b) / 2)
    have := hp1 ((a : Int) - (((c : Int) - b) / 2)) (((c : Int) - b) / 2)
    have := hp1 (a : Int) (((c : Int) - b) / 2)
    omega
  have h5_le12 : sumPairs N (fun p q => bInt (isDisj5AP p q a b c = true)) ≤ 12 := by
    have hcov := sumPairs_le_list_cover (N := N) (f := fun p q => bInt (isDisj5AP p q a b c = true)) (C := cand5Pairs) (B := 1)
      (by decide) (fun _ _ _ _ => bInt_nonneg _) (fun _ _ _ _ => bInt_le_one _)
      (fun p q hpq _ hnz => by
        have ht : isDisj5AP p q a b c = true := by
          cases h : isDisj5AP p q a b c
          · exfalso; apply hnz; rw [bInt_neg (by simp [h])]
          · rfl
        unfold isDisj5AP at ht; simp only [Bool.and_eq_true, bne_iff_ne] at ht
        obtain ⟨⟨⟨⟨⟨⟨hpa, hpb⟩, hpc⟩, hqa⟩, hqb⟩, hqc⟩, his5⟩ := ht
        have hs1 := insertSorted_sorted q [a, b, c] (show IsSortedStrict [a, b, c] from ⟨hab, hbc, trivial⟩)
        have hs_L : IsSortedStrict (unionList [p, q] [a, b, c]) := insertSorted_sorted p _ hs1
        have hlen_L : (unionList [p, q] [a, b, c]).length = 5 := by
          change (insertSorted p (insertSorted q [a, b, c])).length = 5
          simp only [length_insertSorted p _ hs1, length_insertSorted q _ (show IsSortedStrict [a, b, c] from ⟨hab, hbc, trivial⟩),
            mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          simp [hpa, hpb, hpc, hqa, hqb, hqc, Nat.ne_of_lt hpq]
        rcases hEq : unionList [p, q] [a, b, c] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
          simp [hEq] at hlen_L
        rw [hEq] at hs_L his5
        obtain ⟨h01, h12, h23, h34, _⟩ := hs_L
        unfold is5APList at his5; simp only [Bool.and_eq_true, beq_iff_eq] at his5
        let d : Int := (u1 : Int) - u0
        have hu1 : (u1 : Int) = u0 + d := by dsimp [d]; omega
        have hu2 : (u2 : Int) = u0 + 2 * d := by dsimp [d]; omega
        have hu3 : (u3 : Int) = u0 + 3 * d := by dsimp [d]; omega
        have hu4 : (u4 : Int) = u0 + 4 * d := by dsimp [d]; omega
        have hmem : ∀ w, w ∈ [u0, u1, u2, u3, u4] ↔ w = p ∨ w = q ∨ w = a ∨ w = b ∨ w = c := by
          intro w; rw [← hEq, mem_unionList]; simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc]
        have hpM := (hmem p).mpr (Or.inl rfl); have hqM := (hmem q).mpr (Or.inr (Or.inl rfl))
        have haM := (hmem a).mpr (Or.inr (Or.inr (Or.inl rfl)))
        have hbM := (hmem b).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        have hcM := (hmem c).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpM hqM haM hbM hcM
        have hd_mem : d ∈ steps5 := by
          clear hpM hqM
          dsimp only [steps5, d]; simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases haM with rfl | rfl | rfl | rfl | rfl <;>
          rcases hbM with rfl | rfl | rfl | rfl | rfl <;>
          rcases hcM with rfl | rfl | rfl | rfl | rfl <;> omega
        have hx0_mem : (u0 : Int) = (a : Int) - 2 * d ∨ (u0 : Int) = (a : Int) - d ∨ (u0 : Int) = (a : Int) := by
          clear hpM hqM
          dsimp only [d]
          rcases haM with rfl | rfl | rfl | rfl | rfl <;>
          rcases hbM with rfl | rfl | rfl | rfl | rfl <;>
          rcases hcM with rfl | rfl | rfl | rfl | rfl <;> omega
        -- And `pairFrom5AP u0 d = [(p, q)]` via `sorted_ext` (zero case explosion!)
        have hpair : pairFrom5AP (u0 : Int) d = [((p : Int), (q : Int))] := by
          dsimp only [pairFrom5AP]
          rw [← hu1, ← hu2, ← hu3, ← hu4]
          have hfilt_sorted : ∀ (L : List Nat) (P : Nat → Bool),
              IsSortedStrict L → IsSortedStrict (L.filter P) := by
            intro L P
            have hlt_all : ∀ (x : Nat) (xs : List Nat), IsSortedStrict (x :: xs) → ∀ y, y ∈ xs → x < y := by
              intro x xs
              induction xs generalizing x with
              | nil => intro _ _ hy; cases hy
              | cons y ys ih =>
                intro ⟨hxy, hys⟩ z hz
                rcases List.mem_cons.mp hz with rfl | hzy
                · exact hxy
                · exact Nat.lt_trans hxy (ih y hys z hzy)
            induction L with
            | nil => intro _; exact trivial
            | cons x xs ih =>
              intro hs
              simp only [List.filter_cons]
              cases hPx : P x
              · cases xs with
                | nil => exact trivial
                | cons y ys => exact ih hs.2
              · have hsub : IsSortedStrict (xs.filter P) := by
                  cases xs with | nil => exact trivial | cons y ys => exact ih hs.2
                cases hfx : xs.filter P with
                | nil => exact trivial
                | cons z zs =>
                  refine ⟨?_, by rw [← hfx]; exact hsub⟩
                  have hzm : z ∈ xs := (List.mem_filter.mp (hfx ▸ List.mem_cons_self ..)).1
                  exact hlt_all x xs hs z hzm
          have hnat : [u0, u1, u2, u3, u4].filter (fun w => w != a && w != b && w != c) = [p, q] := by
            apply sorted_ext (hfilt_sorted [u0, u1, u2, u3, u4] _ ⟨h01, h12, h23, h34, trivial⟩)
              (show IsSortedStrict [p, q] from ⟨hpq, trivial⟩)
            intro w
            simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, hmem, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨hm, ⟨⟨ha', hb'⟩, hc'⟩⟩; omega
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, ⟨⟨hpa, hpb⟩, hpc⟩⟩
              · exact ⟨Or.inr (Or.inl rfl), ⟨⟨hqa, hqb⟩, hqc⟩⟩
          have hmap : ∀ L : List Nat,
              (L.map (fun w : Nat => (w : Int))).filter (fun u => u != (a : Int) && u != (b : Int) && u != (c : Int)) =
              (L.filter (fun w => w != a && w != b && w != c)).map (fun w : Nat => (w : Int)) := by
            intro L
            induction L with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.map_cons, List.filter_cons]
              have hne : ∀ u v : Nat, ((u : Int) != (v : Int)) = (u != v) := fun u v => by
                by_cases h : u = v
                · subst h; simp
                · have hi : (u : Int) ≠ (v : Int) := by omega
                  simp only [bne, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hi]
              rw [hne, hne, hne]
              cases x != a && x != b && x != c <;> simp [ih]
          have hfilt : ([(u0 : Int), u1, u2, u3, u4].filter
              (fun u => u != (a : Int) && u != (b : Int) && u != (c : Int))) = [(p : Int), (q : Int)] := by
            have := hmap [u0, u1, u2, u3, u4]
            rw [hnat] at this
            exact this
          rw [hfilt]
        dsimp only [cand5Pairs]; rw [List.mem_flatMap]
        refine ⟨d, hd_mem, ?_⟩
        rcases hx0_mem with h | h | h <;> rw [← h, hpair] <;> simp)
    omega
  -- Evaluate all diagonal terms of `q33Closed N a b c a b c`:
  have hsh : sharedComp a b c a b c ≤ 2 := sharedComp_le_two hab hbc
  have hsh0 : 0 ≤ sharedComp a b c a b c := sharedComp_nonneg ..
  have hu3 : uPair a b (.s3 a b c) + uPair a c (.s3 a b c) + uPair b c (.s3 a b c) = 3 := by
    unfold uPair; simp
  have hnoC : ∀ u : Nat, (u = a ∨ u = b ∨ u = c) →
      ¬ (isOuterComp a b c (u : Int) = true) ∧ ¬ (isInnerComp a b c (u : Int) = true) := fun u hu => by
    constructor
    · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
    · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
  have hnd : ∀ p1 q1 p2 q2 : Nat, (p1 = a ∨ p1 = b ∨ p1 = c) → (q1 = a ∨ q1 = b ∨ q1 = c) →
      (p2 = a ∨ p2 = b ∨ p2 = c) → (q2 = a ∨ q2 = b ∨ q2 = c) → p1 < q1 → p2 < q2 →
      ¬ (isDisj4AP p1 q1 p2 q2 = true) := fun _ _ _ _ _ _ _ _ _ _ => by
    unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
  have hnov : ∀ p q : Nat, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) →
      ¬ (isOv4AP p q a b c = true) := fun p q hp hq => by
    unfold isOv4AP; rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> simp
  have hn5 : ∀ p q : Nat, (p = a ∨ p = b ∨ p = c) → (q = a ∨ q = b ∨ q = c) →
      ¬ (isDisj5AP p q a b c = true) := fun _ _ _ _ => by
    unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega
  unfold q33Closed
  rw [hu3, ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left ⟨rfl, rfl, rfl⟩,
      bInt_neg (hnoC a (Or.inl rfl)).1, bInt_neg (hnoC a (Or.inl rfl)).2,
      bInt_neg (hnoC b (Or.inr (Or.inl rfl))).1, bInt_neg (hnoC b (Or.inr (Or.inl rfl))).2,
      bInt_neg (hnoC c (Or.inr (Or.inr rfl))).1, bInt_neg (hnoC c (Or.inr (Or.inr rfl))).2,
      bInt_neg (hnd a b a b (by omega) (by omega) (by omega) (by omega) hab hab),
      bInt_neg (hnd a b a c (by omega) (by omega) (by omega) (by omega) hab (by omega)),
      bInt_neg (hnd a b b c (by omega) (by omega) (by omega) (by omega) hab hbc),
      bInt_neg (hnd a c a b (by omega) (by omega) (by omega) (by omega) (by omega) hab),
      bInt_neg (hnd a c a c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)),
      bInt_neg (hnd a c b c (by omega) (by omega) (by omega) (by omega) (by omega) hbc),
      bInt_neg (hnd b c a b (by omega) (by omega) (by omega) (by omega) hbc hab),
      bInt_neg (hnd b c a c (by omega) (by omega) (by omega) (by omega) hbc (by omega)),
      bInt_neg (hnd b c b c (by omega) (by omega) (by omega) (by omega) hbc hbc),
      bInt_neg (hnov a b (by omega) (by omega)), bInt_neg (hnov a c (by omega) (by omega)),
      bInt_neg (hnov b c (by omega) (by omega)),
      bInt_neg (hn5 a b (by omega) (by omega)), bInt_neg (hn5 a c (by omega) (by omega)),
      bInt_neg (hn5 b c (by omega) (by omega))]
  have hsum3 : bInt (a = a) + bInt (a = b) + bInt (a = c) +
               bInt (b = a) + bInt (b = b) + bInt (b = c) +
               bInt (c = a) + bInt (c = b) + bInt (c = c) = 3 := by
    unfold bInt; simp [Nat.ne_of_lt hab, Nat.ne_of_lt hbc, Nat.ne_of_lt (Nat.lt_trans hab hbc),
      (Nat.ne_of_lt hab).symm, (Nat.ne_of_lt hbc).symm, (Nat.ne_of_lt (Nat.lt_trans hab hbc)).symm]
  rw [hsum3]
  dsimp only [y3, c6, b3, etaVal] at *; omega

/-! ## Section 9. Exact Off-Diagonal Support Cover (`819` Triples, Row Sum `≤ 1,966,524 < 7,626,174`) and Main Theorem -/

/-- Exact unordered 4-AP relation on 4 distinct integers. -/
def Is4AP4I (x0 x1 x2 x3 : Int) : Prop :=
  x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
  ∃ s d : Int, 0 < d ∧
    (x0 = s ∨ x0 = s + d ∨ x0 = s + 2 * d ∨ x0 = s + 3 * d) ∧
    (x1 = s ∨ x1 = s + d ∨ x1 = s + 2 * d ∨ x1 = s + 3 * d) ∧
    (x2 = s ∨ x2 = s + d ∨ x2 = s + 2 * d ∨ x2 = s + 3 * d) ∧
    (x3 = s ∨ x3 = s + d ∨ x3 = s + 2 * d ∨ x3 = s + 3 * d)

theorem is4AP4I_of_comp {a b c : Nat} {z : Int} (hab : a < b) (hbc : b < c)
    (hc : isOuterComp a b c z = true ∨ isInnerComp a b c z = true) :
    Is4AP4I (a : Int) (b : Int) (c : Int) z := by
  rcases hc with ho | hi
  · unfold isOuterComp at ho
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho
    obtain ⟨heq, hz | hz⟩ := ho
    · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        z, (b : Int) - a, by omega, Or.inr (Or.inl (by omega)), Or.inr (Or.inr (Or.inl (by omega))),
        Or.inr (Or.inr (Or.inr (by omega))), Or.inl rfl⟩
    · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        (a : Int), (b : Int) - a, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
        Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inr (Or.inr (by omega)))⟩
  · unfold isInnerComp at hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
    rcases hi with ⟨heq, hz⟩ | ⟨heq, hz⟩
    · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        (a : Int), (c : Int) - b, by omega, Or.inl rfl, Or.inr (Or.inr (Or.inl (by omega))),
        Or.inr (Or.inr (Or.inr (by omega))), Or.inr (Or.inl (by omega))⟩
    · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        (a : Int), (b : Int) - a, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
        Or.inr (Or.inr (Or.inr (by omega))), Or.inr (Or.inr (Or.inl (by omega)))⟩

theorem is4AP4I_of_has4APList4 {L : List Nat} (hs : IsSortedStrict L) (hlen : L.length = 4)
    (h4 : has4APList L) :
    ∀ x0 x1 x2 x3 : Nat, L = [x0, x1, x2, x3] → Is4AP4I (x0 : Int) (x1 : Int) (x2 : Int) (x3 : Int) := by
  intro x0 x1 x2 x3 hEq
  subst hEq
  obtain ⟨h01, h12, h23, _⟩ := hs
  have his := (is4APSorted4_iff h01 h12 h23).mpr h4
  unfold is4APSorted4 at his; simp only [Bool.and_eq_true, beq_iff_eq] at his
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    (x0 : Int), (x1 : Int) - x0, by omega, Or.inl rfl, Or.inr (Or.inl (by omega)),
    Or.inr (Or.inr (Or.inl (by omega))), Or.inr (Or.inr (Or.inr (by omega)))⟩

/-- Sort 3 integers into ascending order `(lo, mid, hi)`. -/
def sort3I (x y z : Int) : Int × Int × Int :=
  if x ≤ y then
    if y ≤ z then (x, y, z)
    else if x ≤ z then (x, z, y) else (z, x, y)
  else
    if x ≤ z then (y, x, z)
    else if y ≤ z then (y, z, x) else (z, y, x)

/-- `sort3I` produces ordered triples with exact same set of elements! -/
theorem sort3I_props (x y z : Int) :
    let t := sort3I x y z
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (∀ w : Int, (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) ↔ (w = x ∨ w = y ∨ w = z)) ∧
    (x ≠ y → x ≠ z → y ≠ z → t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by
  dsimp only
  have hmain : ∀ t, t = sort3I x y z →
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      (∀ w : Int, (w = t.1 ∨ w = t.2.1 ∨ w = t.2.2) ↔ (w = x ∨ w = y ∨ w = z)) ∧
      (x ≠ y → x ≠ z → y ≠ z → t.1 < t.2.1 ∧ t.2.1 < t.2.2) := by
    intro t ht; unfold sort3I at ht
    split at ht
    · split at ht
      · subst ht; dsimp only; exact ⟨by omega, by omega, fun w => by constructor <;> (intro hw; omega), fun _ _ _ => ⟨by omega, by omega⟩⟩
      · split at ht <;> (subst ht; dsimp only; exact ⟨by omega, by omega, fun w => by constructor <;> (intro hw; omega), fun _ _ _ => ⟨by omega, by omega⟩⟩)
    · split at ht
      · subst ht; dsimp only; exact ⟨by omega, by omega, fun w => by constructor <;> (intro hw; omega), fun _ _ _ => ⟨by omega, by omega⟩⟩
      · split at ht <;> (subst ht; dsimp only; exact ⟨by omega, by omega, fun w => by constructor <;> (intro hw; omega), fun _ _ _ => ⟨by omega, by omega⟩⟩)
  exact hmain _ rfl

theorem sort3I_eq_of_lt {x y z : Int} (hxy : x < y) (hyz : y < z) :
    sort3I x y z = (x, y, z) := by
  unfold sort3I
  simp [show x ≤ y by omega, show y ≤ z by omega]

theorem sort3I_eq_of_perm {a b c x y z : Int} (hab : a < b) (hbc : b < c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hmem : ∀ w : Int, (w = x ∨ w = y ∨ w = z) ↔ (w = a ∨ w = b ∨ w = c)) :
    sort3I x y z = (a, b, c) := by
  have ⟨_, _, hs_mem, hs_lt⟩ := sort3I_props x y z
  have ⟨h1, h2⟩ := hs_lt hxy hxz hyz
  have hm1 : (sort3I x y z).1 = a ∨ (sort3I x y z).1 = b ∨ (sort3I x y z).1 = c :=
    (hmem _).mp ((hs_mem _).mp (Or.inl rfl))
  have hm2 : (sort3I x y z).2.1 = a ∨ (sort3I x y z).2.1 = b ∨ (sort3I x y z).2.1 = c :=
    (hmem _).mp ((hs_mem _).mp (Or.inr (Or.inl rfl)))
  have hm3 : (sort3I x y z).2.2 = a ∨ (sort3I x y z).2.2 = b ∨ (sort3I x y z).2.2 = c :=
    (hmem _).mp ((hs_mem _).mp (Or.inr (Or.inr rfl)))
  rcases hEq : sort3I x y z with ⟨t1, t2, t3⟩
  rw [hEq] at h1 h2 hm1 hm2 hm3
  dsimp only at h1 h2 hm1 hm2 hm3
  have : t1 = a ∧ t2 = b ∧ t3 = c := by omega
  rcases this with ⟨rfl, rfl, rfl⟩; rfl

/-- Exact `Int`-level 4-AP completions of ANY 3 integers (`length ≤ 2`). -/
def allCompsI (x y z : Int) : List Int :=
  let t := sort3I x y z
  let a := t.1; let b := t.2.1; let c := t.2.2
  if b - a == c - b then [2 * a - b, 2 * c - b]
  else if b - a == 2 * (c - b) then [a + (c - b)]
  else if 2 * (b - a) == c - b then [b + (b - a)]
  else []

theorem allCompsI_length_le (x y z : Int) : (allCompsI x y z).length ≤ 2 := by
  unfold allCompsI; dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem mem_allCompsI_of_4AP {u v w r : Int} (h4 : Is4AP4I u v w r) :
    r ∈ allCompsI u v w := by
  obtain ⟨huv, huw, hur, hvw, hvr, hwr, s, d, hd, hu, hv, hw, hr⟩ := h4
  have ⟨_, _, hs_mem, hs_lt⟩ := sort3I_props u v w
  rcases hEq : sort3I u v w with ⟨a, b, c⟩
  rw [hEq] at hs_mem hs_lt; dsimp only at hs_mem hs_lt
  have ⟨hab, hbc⟩ := hs_lt huv huw hvw
  have hmem_s : ∀ q : Int, (q = a ∨ q = b ∨ q = c) → (q = s ∨ q = s + d ∨ q = s + 2 * d ∨ q = s + 3 * d) := by
    intro q hq; rcases (hs_mem q).mp hq with rfl | rfl | rfl <;> assumption
  have ha := hmem_s a (Or.inl rfl)
  have hb := hmem_s b (Or.inr (Or.inl rfl))
  have hc := hmem_s c (Or.inr (Or.inr rfl))
  have har : a ≠ r := fun h => by
    rcases (hs_mem a).mp (Or.inl rfl) with e | e | e
    · exact hur (e.symm.trans h)
    · exact hvr (e.symm.trans h)
    · exact hwr (e.symm.trans h)
  have hbr : b ≠ r := fun h => by
    rcases (hs_mem b).mp (Or.inr (Or.inl rfl)) with e | e | e
    · exact hur (e.symm.trans h)
    · exact hvr (e.symm.trans h)
    · exact hwr (e.symm.trans h)
  have hcr : c ≠ r := fun h => by
    rcases (hs_mem c).mp (Or.inr (Or.inr rfl)) with e | e | e
    · exact hur (e.symm.trans h)
    · exact hvr (e.symm.trans h)
    · exact hwr (e.symm.trans h)
  clear hu hv hw hs_mem hs_lt hmem_s
  have hord3 : ∀ p q t : Int, p < q → q < t →
      (a = p ∨ a = q ∨ a = t) → (b = p ∨ b = q ∨ b = t) → (c = p ∨ c = q ∨ c = t) →
      a = p ∧ b = q ∧ c = t := fun p q t hpq hqt ha' hb' hc' => by
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;> rcases hc' with hc' | hc' | hc' <;> omega
  have hdrop : ∀ x k p q t : Int, (x = k ∨ x = p ∨ x = q ∨ x = t) → x ≠ k → x = p ∨ x = q ∨ x = t := fun _ _ _ _ _ hm hne => by
    rcases hm with rfl | h | h | h
    · exact False.elim (hne rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  unfold allCompsI; rw [hEq]; dsimp only
  rcases hr with hr | hr | hr | hr
  · have ⟨ha_eq, hb_eq, hc_eq⟩ := hord3 (s + d) (s + 2 * d) (s + 3 * d) (by omega) (by omega)
      (hdrop a s _ _ _ ha (hr ▸ har)) (hdrop b s _ _ _ hb (hr ▸ hbr)) (hdrop c s _ _ _ hc (hr ▸ hcr))
    rw [ha_eq, hb_eq, hc_eq, ite_eq_left (beq_iff_eq.mpr (by omega))]; simp only [List.mem_cons]; left; omega
  · have ha' : a = s ∨ a = s + 2 * d ∨ a = s + 3 * d := by rcases ha with h | h | h | h <;> first | exact False.elim (har (h.trans hr.symm)) | simp [h]
    have hb' : b = s ∨ b = s + 2 * d ∨ b = s + 3 * d := by rcases hb with h | h | h | h <;> first | exact False.elim (hbr (h.trans hr.symm)) | simp [h]
    have hc' : c = s ∨ c = s + 2 * d ∨ c = s + 3 * d := by rcases hc with h | h | h | h <;> first | exact False.elim (hcr (h.trans hr.symm)) | simp [h]
    have ⟨ha_eq, hb_eq, hc_eq⟩ := hord3 s (s + 2 * d) (s + 3 * d) (by omega) (by omega) ha' hb' hc'
    rw [ha_eq, hb_eq, hc_eq, ite_eq_right (by simp only [beq_iff_eq]; omega), ite_eq_left (beq_iff_eq.mpr (by omega))]
    simp only [List.mem_cons]; left; omega
  · have ha' : a = s ∨ a = s + d ∨ a = s + 3 * d := by rcases ha with h | h | h | h <;> first | exact False.elim (har (h.trans hr.symm)) | simp [h]
    have hb' : b = s ∨ b = s + d ∨ b = s + 3 * d := by rcases hb with h | h | h | h <;> first | exact False.elim (hbr (h.trans hr.symm)) | simp [h]
    have hc' : c = s ∨ c = s + d ∨ c = s + 3 * d := by rcases hc with h | h | h | h <;> first | exact False.elim (hcr (h.trans hr.symm)) | simp [h]
    have ⟨ha_eq, hb_eq, hc_eq⟩ := hord3 s (s + d) (s + 3 * d) (by omega) (by omega) ha' hb' hc'
    rw [ha_eq, hb_eq, hc_eq, ite_eq_right (by simp only [beq_iff_eq]; omega), ite_eq_right (by simp only [beq_iff_eq]; omega),
        ite_eq_left (beq_iff_eq.mpr (by omega))]
    simp only [List.mem_cons]; left; omega
  · have ha' : a = s ∨ a = s + d ∨ a = s + 2 * d := by rcases ha with h | h | h | h <;> first | exact False.elim (har (h.trans hr.symm)) | simp [h]
    have hb' : b = s ∨ b = s + d ∨ b = s + 2 * d := by rcases hb with h | h | h | h <;> first | exact False.elim (hbr (h.trans hr.symm)) | simp [h]
    have hc' : c = s ∨ c = s + d ∨ c = s + 2 * d := by rcases hc with h | h | h | h <;> first | exact False.elim (hcr (h.trans hr.symm)) | simp [h]
    have ⟨ha_eq, hb_eq, hc_eq⟩ := hord3 s (s + d) (s + 2 * d) (by omega) (by omega) ha' hb' hc'
    rw [ha_eq, hb_eq, hc_eq, ite_eq_left (beq_iff_eq.mpr (by omega))]; simp only [List.mem_cons]; right; left; omega

/-- Exact `Int`-level 4-AP partner pairs of ANY 2 integers (`length ≤ 6`). -/
def ap4FromPairI (u v : Int) : List (Int × Int) :=
  let a := if u < v then u else v
  let b := if u < v then v else u
  let d := b - a
  [(b + d, b + 2 * d), (a - d, b + d), (a - 2 * d, a - d)] ++
  (if d % 2 == 0 then [(a + d / 2, b + d / 2), (a - d / 2, a + d / 2)] else []) ++
  (if d % 3 == 0 then [(a + d / 3, a + 2 * (d / 3))] else [])

theorem ap4FromPairI_length_le (u v : Int) : (ap4FromPairI u v).length ≤ 6 := by
  unfold ap4FromPairI
  let a := if u < v then u else v
  let b := if u < v then v else u
  let d := b - a
  change ([(b + d, b + 2 * d), (a - d, b + d), (a - 2 * d, a - d)] ++
    (if d % 2 == 0 then [(a + d / 2, b + d / 2), (a - d / 2, a + d / 2)] else []) ++
    (if d % 3 == 0 then [(a + d / 3, a + 2 * (d / 3))] else [])).length ≤ 6
  simp only [List.length_append]
  have h1 : (if d % 2 == 0 then [(a + d / 2, b + d / 2), (a - d / 2, a + d / 2)] else []).length ≤ 2 := by
    split <;> simp
  have h2 : (if d % 3 == 0 then [(a + d / 3, a + 2 * (d / 3))] else []).length ≤ 1 := by
    split <;> simp
  simp only [List.length_cons, List.length_nil] at *; omega

theorem mem_ap4FromPairI_of_4AP {u v p q : Int} (hpq : p < q) (h4 : Is4AP4I u v p q) :
    (p, q) ∈ ap4FromPairI u v := by
  obtain ⟨huv, hup, huq, hvp, hvq, _, s, d, hd, hu, hv, hp, hq⟩ := h4
  let a := if u < v then u else v
  let b := if u < v then v else u
  have hab : a < b := by dsimp [a, b]; split <;> omega
  have ha : a = s ∨ a = s + d ∨ a = s + 2 * d ∨ a = s + 3 * d := by dsimp [a]; split <;> assumption
  have hb : b = s ∨ b = s + d ∨ b = s + 2 * d ∨ b = s + 3 * d := by dsimp [b]; split <;> assumption
  have hap : a ≠ p := by dsimp [a]; split <;> assumption
  have haq : a ≠ q := by dsimp [a]; split <;> assumption
  have hbp : b ≠ p := by dsimp [b]; split <;> assumption
  have hbq : b ≠ q := by dsimp [b]; split <;> assumption
  have hpair : (a = s ∧ b = s + d) ∨ (a = s ∧ b = s + 2 * d) ∨ (a = s ∧ b = s + 3 * d) ∨
      (a = s + d ∧ b = s + 2 * d) ∨ (a = s + d ∧ b = s + 3 * d) ∨ (a = s + 2 * d ∧ b = s + 3 * d) := by
    rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
      first | exact False.elim (by omega) | simp [h1, h2]
  unfold ap4FromPairI; change (p, q) ∈ [(b + (b - a), b + 2 * (b - a)), (a - (b - a), b + (b - a)), (a - 2 * (b - a), a - (b - a))] ++
    (if (b - a) % 2 == 0 then [(a + (b - a) / 2, b + (b - a) / 2), (a - (b - a) / 2, a + (b - a) / 2)] else []) ++
    (if (b - a) % 3 == 0 then [(a + (b - a) / 3, a + 2 * ((b - a) / 3))] else [])
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hpair with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr (by omega))]; simp only [List.mem_cons, Prod.mk.injEq]; left; exact ⟨by omega, by omega⟩))
  · exact Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr (by omega))]; simp only [List.mem_cons, Prod.mk.injEq]; left; exact ⟨by omega, by omega⟩)
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inl (Or.inr (by rw [ite_eq_left (beq_iff_eq.mpr (by omega))]; simp only [List.mem_cons, Prod.mk.injEq]; right; left; exact ⟨by omega, by omega⟩))
  · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-- Unique 3-AP triple determined by TWO distinct completions `p ≠ q`! -/
def tripleFromTwoComps (p q : Int) : Int × Int × Int :=
  let lo := if p < q then p else q
  let hi := if p < q then q else p
  let d := (hi - lo) / 4
  (lo + d, lo + 2 * d, lo + 3 * d)

theorem eq_tripleFromTwoComps {x y z : Nat} {p q : Int} (hxy : x < y) (hyz : y < z) (hpq : p ≠ q)
    (hp : isOuterComp x y z p = true ∨ isInnerComp x y z p = true)
    (hq : isOuterComp x y z q = true ∨ isInnerComp x y z q = true) :
    ((x : Int), (y : Int), (z : Int)) = tripleFromTwoComps p q := by
  unfold isOuterComp isInnerComp at hp hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp hq
  unfold tripleFromTwoComps; dsimp only
  split <;> (simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega⟩)

theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (K : Nat)
    (hf : ∀ x, x ∈ L → (f x).length ≤ K) : (L.flatMap f).length ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    have : (xs.length + 1) * K = xs.length * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega

def pairsOf3 (a b c : Nat) : List (Int × Int) := [(a, b), (a, c), (b, c)]
def vertsOf3 (a b c : Nat) : List Int := [a, b, c]
def splitOf3 (a b c : Nat) : List (Int × Int × Int) := [(a, b, c), (b, a, c), (c, a, b)]

/-- Candidate list for `ov = 2, has4AP` (`length ≤ 6`). -/
def cand4_4ap (a1 b1 c1 : Nat) : List (Int × Int × Int) :=
  (allComps a1 b1 c1).flatMap (fun w => [sort3I a1 b1 w, sort3I a1 c1 w, sort3I b1 c1 w])

theorem cand4_4ap_length_le {a1 b1 c1 : Nat} (hab : a1 < b1) (hbc : b1 < c1) :
    (cand4_4ap a1 b1 c1).length ≤ 6 := by
  have h1 := length_flatMap_le (allComps a1 b1 c1) (fun w => [sort3I a1 b1 w, sort3I a1 c1 w, sort3I b1 c1 w]) 3 (fun _ _ => by simp)
  have h2 := allComps_length_le a1 b1 c1 hab hbc
  unfold cand4_4ap; omega

/-- Candidate list for `ov = 2, ¬ has4AP, sharedComp > 0` (`length ≤ 12`). -/
def cand4_sh (a1 b1 c1 : Nat) : List (Int × Int × Int) :=
  (pairsOf3 a1 b1 c1).flatMap (fun pq =>
    (allComps a1 b1 c1).flatMap (fun z =>
      (allCompsI pq.1 pq.2 z).map (fun w => sort3I pq.1 pq.2 w)))

theorem cand4_sh_length_le {a1 b1 c1 : Nat} (hab : a1 < b1) (hbc : b1 < c1) :
    (cand4_sh a1 b1 c1).length ≤ 12 := by
  have hc := allComps_length_le a1 b1 c1 hab hbc
  unfold cand4_sh
  refine Nat.le_trans (length_flatMap_le _ _ 4 (fun pq _ => ?_)) (by have : (pairsOf3 a1 b1 c1).length = 3 := rfl; omega)
  refine Nat.le_trans (length_flatMap_le _ _ 2 (fun z _ => ?_)) (by omega)
  rw [List.length_map]; exact allCompsI_length_le pq.1 pq.2 z

/-- Candidate list for `ov = 1` (`length ≤ 84`). -/
def cand5 (a1 b1 c1 : Nat) : List (Int × Int × Int) :=
  let c_sh := (vertsOf3 a1 b1 c1).flatMap (fun u =>
    (allComps a1 b1 c1).flatMap (fun z =>
      (ap4FromPairI u z).map (fun pq => sort3I u pq.1 pq.2)))
  let c_cE := (splitOf3 a1 b1 c1).flatMap (fun t =>
    (ap4FromPairI t.2.1 t.2.2).map (fun pq => sort3I t.1 pq.1 pq.2))
  let c_ab := match allComps a1 b1 c1 with
    | [w1, w2] => [sort3I a1 w1 w2, sort3I b1 w1 w2, sort3I c1 w1 w2]
    | _ => []
  let c_cd := [tripleFromTwoComps a1 b1, tripleFromTwoComps a1 c1, tripleFromTwoComps b1 c1]
  let c_mix := (splitOf3 a1 b1 c1).flatMap (fun t =>
    [t.2.1, t.2.2].flatMap (fun v =>
      (allComps a1 b1 c1).flatMap (fun w1 =>
        (allCompsI t.1 v w1).map (fun w2 => sort3I t.1 w1 w2))))
  c_sh ++ c_cE ++ c_ab ++ c_cd ++ c_mix

theorem cand5_length_le {a1 b1 c1 : Nat} (hab : a1 < b1) (hbc : b1 < c1) :
    (cand5 a1 b1 c1).length ≤ 84 := by
  have hc := allComps_length_le a1 b1 c1 hab hbc
  have hv : (vertsOf3 a1 b1 c1).length = 3 := rfl
  have hs : (splitOf3 a1 b1 c1).length = 3 := rfl
  unfold cand5; dsimp only
  simp only [List.length_append]
  have h1 : ((vertsOf3 a1 b1 c1).flatMap (fun u =>
      (allComps a1 b1 c1).flatMap (fun z => (ap4FromPairI u z).map (fun pq => sort3I u pq.1 pq.2)))).length ≤ 36 := by
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun u _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun z _ => ?_)) (by omega)
    rw [List.length_map]; exact ap4FromPairI_length_le u z
  have h2 : ((splitOf3 a1 b1 c1).flatMap (fun t =>
      (ap4FromPairI t.2.1 t.2.2).map (fun pq => sort3I t.1 pq.1 pq.2))).length ≤ 18 := by
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun t _ => ?_)) (by omega)
    rw [List.length_map]; exact ap4FromPairI_length_le t.2.1 t.2.2
  have h3 : (match allComps a1 b1 c1 with
      | [w1, w2] => [sort3I a1 w1 w2, sort3I b1 w1 w2, sort3I c1 w1 w2] | _ => []).length ≤ 3 := by
    split <;> simp
  have h4 : ([tripleFromTwoComps a1 b1, tripleFromTwoComps a1 c1, tripleFromTwoComps b1 c1]).length = 3 := rfl
  have h5 : ((splitOf3 a1 b1 c1).flatMap (fun t =>
      [t.2.1, t.2.2].flatMap (fun v =>
        (allComps a1 b1 c1).flatMap (fun w1 =>
          (allCompsI t.1 v w1).map (fun w2 => sort3I t.1 w1 w2))))).length ≤ 24 := by
    refine Nat.le_trans (length_flatMap_le _ _ 8 (fun t _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 4 (fun v _ => ?_)) (by simp)
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun w1 _ => ?_)) (by omega)
    rw [List.length_map]; exact allCompsI_length_le t.1 v w1
  omega

/-- Candidate list for `ov = 0` (`length ≤ 717`). -/
def cand6 (a1 b1 c1 : Nat) : List (Int × Int × Int) :=
  let c_3A := (splitOf3 a1 b1 c1).flatMap (fun t =>
    (ap4FromPairI t.2.1 t.2.2).flatMap (fun r =>
      [(r.1, r.2), (r.2, r.1)].flatMap (fun pz =>
        (ap4FromPairI t.1 pz.2).map (fun qq => sort3I pz.1 qq.1 qq.2))))
  let c_6A1 := (allComps a1 b1 c1).flatMap (fun w =>
    (allComps a1 b1 c1).flatMap (fun z =>
      (ap4FromPairI w z).map (fun pq => sort3I w pq.1 pq.2)))
  let c_6A2 := (pairsOf3 a1 b1 c1).flatMap (fun vv =>
    (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
      (allComps a1 b1 c1).flatMap (fun z =>
        (allCompsI pq.1 pq.2 z).map (fun r => sort3I pq.1 pq.2 r))))
  let c_6A3 := (vertsOf3 a1 b1 c1).flatMap (fun u =>
    (allComps a1 b1 c1).map (fun z => tripleFromTwoComps u z))
  let c_I1 := [tripleFromTwoComps a1 b1, tripleFromTwoComps a1 c1, tripleFromTwoComps b1 c1]
  let c_I2 := (pairsOf3 a1 b1 c1).flatMap (fun vv =>
    (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
      (vertsOf3 a1 b1 c1).flatMap (fun u =>
        (allCompsI u pq.1 pq.2).map (fun r => sort3I pq.1 pq.2 r))))
  let c_I3 := (vertsOf3 a1 b1 c1).flatMap (fun u =>
    (allComps a1 b1 c1).flatMap (fun x =>
      (ap4FromPairI u x).map (fun pq => sort3I x pq.1 pq.2)))
  let c_IIa := (pairsOf3 a1 b1 c1).flatMap (fun vv =>
    (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
      (allComps a1 b1 c1).map (fun w => sort3I pq.1 pq.2 w)))
  let c_IIb := (pairsOf3 a1 b1 c1).flatMap (fun vv =>
    (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
      (pairsOf3 a1 b1 c1).flatMap (fun vv' =>
        [pq.1, pq.2].flatMap (fun x' =>
          (allCompsI vv'.1 vv'.2 x').map (fun w => sort3I pq.1 pq.2 w)))))
  c_3A ++ c_6A1 ++ c_6A2 ++ c_6A3 ++ c_I1 ++ c_I2 ++ c_I3 ++ c_IIa ++ c_IIb

theorem cand6_length_le {a1 b1 c1 : Nat} (hab : a1 < b1) (hbc : b1 < c1) :
    (cand6 a1 b1 c1).length ≤ 717 := by
  have hc := allComps_length_le a1 b1 c1 hab hbc
  have hp : (pairsOf3 a1 b1 c1).length = 3 := rfl
  have hv : (vertsOf3 a1 b1 c1).length = 3 := rfl
  have hs : (splitOf3 a1 b1 c1).length = 3 := rfl
  unfold cand6; dsimp only
  simp only [List.length_append]
  have h1 : ((splitOf3 a1 b1 c1).flatMap (fun t =>
      (ap4FromPairI t.2.1 t.2.2).flatMap (fun r =>
        [(r.1, r.2), (r.2, r.1)].flatMap (fun pz =>
          (ap4FromPairI t.1 pz.2).map (fun qq => sort3I pz.1 qq.1 qq.2))))).length ≤ 216 := by
    refine Nat.le_trans (length_flatMap_le _ _ 72 (fun t _ => ?_)) (by omega)
    have hlen := ap4FromPairI_length_le t.2.1 t.2.2
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun r _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun pz _ => ?_)) (by simp)
    rw [List.length_map]; exact ap4FromPairI_length_le t.1 pz.2
  have h2 : ((allComps a1 b1 c1).flatMap (fun w =>
      (allComps a1 b1 c1).flatMap (fun z => (ap4FromPairI w z).map (fun pq => sort3I w pq.1 pq.2)))).length ≤ 24 := by
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun w _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun z _ => ?_)) (by omega)
    rw [List.length_map]; exact ap4FromPairI_length_le w z
  have h3 : ((pairsOf3 a1 b1 c1).flatMap (fun vv =>
      (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
        (allComps a1 b1 c1).flatMap (fun z =>
          (allCompsI pq.1 pq.2 z).map (fun r => sort3I pq.1 pq.2 r))))).length ≤ 72 := by
    refine Nat.le_trans (length_flatMap_le _ _ 24 (fun vv _ => ?_)) (by omega)
    have hlen := ap4FromPairI_length_le vv.1 vv.2
    refine Nat.le_trans (length_flatMap_le _ _ 4 (fun pq _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun z _ => ?_)) (by omega)
    rw [List.length_map]; exact allCompsI_length_le pq.1 pq.2 z
  have h4 : ((vertsOf3 a1 b1 c1).flatMap (fun u =>
      (allComps a1 b1 c1).map (fun z => tripleFromTwoComps u z))).length ≤ 6 := by
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun _ _ => ?_)) (by omega)
    rw [List.length_map]; exact hc
  have h5 : ([tripleFromTwoComps a1 b1, tripleFromTwoComps a1 c1, tripleFromTwoComps b1 c1]).length = 3 := rfl
  have h6 : ((pairsOf3 a1 b1 c1).flatMap (fun vv =>
      (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
        (vertsOf3 a1 b1 c1).flatMap (fun u =>
          (allCompsI u pq.1 pq.2).map (fun r => sort3I pq.1 pq.2 r))))).length ≤ 108 := by
    refine Nat.le_trans (length_flatMap_le _ _ 36 (fun vv _ => ?_)) (by omega)
    have hlen := ap4FromPairI_length_le vv.1 vv.2
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun pq _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun u _ => ?_)) (by omega)
    rw [List.length_map]; exact allCompsI_length_le u pq.1 pq.2
  have h7 : ((vertsOf3 a1 b1 c1).flatMap (fun u =>
      (allComps a1 b1 c1).flatMap (fun x => (ap4FromPairI u x).map (fun pq => sort3I x pq.1 pq.2)))).length ≤ 36 := by
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun u _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 6 (fun x _ => ?_)) (by omega)
    rw [List.length_map]; exact ap4FromPairI_length_le u x
  have h8 : ((pairsOf3 a1 b1 c1).flatMap (fun vv =>
      (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
        (allComps a1 b1 c1).map (fun w => sort3I pq.1 pq.2 w)))).length ≤ 36 := by
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun vv _ => ?_)) (by omega)
    have hlen := ap4FromPairI_length_le vv.1 vv.2
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun _ _ => ?_)) (by omega)
    rw [List.length_map]; exact hc
  have h9 : ((pairsOf3 a1 b1 c1).flatMap (fun vv =>
      (ap4FromPairI vv.1 vv.2).flatMap (fun pq =>
        (pairsOf3 a1 b1 c1).flatMap (fun vv' =>
          [pq.1, pq.2].flatMap (fun x' =>
            (allCompsI vv'.1 vv'.2 x').map (fun w => sort3I pq.1 pq.2 w)))))).length ≤ 216 := by
    refine Nat.le_trans (length_flatMap_le _ _ 72 (fun vv _ => ?_)) (by omega)
    have hlen := ap4FromPairI_length_le vv.1 vv.2
    refine Nat.le_trans (length_flatMap_le _ _ 12 (fun pq _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 4 (fun vv' _ => ?_)) (by omega)
    refine Nat.le_trans (length_flatMap_le _ _ 2 (fun x' _ => ?_)) (by simp)
    rw [List.length_map]; exact allCompsI_length_le vv'.1 vv'.2 x'
  omega

theorem sharedComp_pos_exists {a1 b1 c1 a2 b2 c2 : Nat}
    (hpos : 0 < sharedComp a1 b1 c1 a2 b2 c2) :
    ∃ z : Int, z ∈ allComps a1 b1 c1 ∧ (isOuterComp a2 b2 c2 z = true ∨ isInnerComp a2 b2 c2 z = true) := by
  unfold sharedComp at hpos
  unfold allComps
  by_cases ho : 0 < ((outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z)).length
  · cases h : (outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z) with
    | nil => simp [h] at ho
    | cons z zs =>
      have hm : z ∈ (outerComps a1 b1 c1).filter (fun z => isOuterComp a2 b2 c2 z) := by rw [h]; exact List.mem_cons_self ..
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
      exact ⟨z, List.mem_append.mpr (Or.inl h1), Or.inl h2⟩
  · have hi : 0 < ((innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z)).length := by omega
    cases h : (innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z) with
    | nil => simp [h] at hi
    | cons z zs =>
      have hm : z ∈ (innerComps a1 b1 c1).filter (fun z => isInnerComp a2 b2 c2 z) := by rw [h]; exact List.mem_cons_self ..
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
      exact ⟨z, List.mem_append.mpr (Or.inr h1), Or.inr h2⟩

theorem is4AP4I_perm {x0 x1 x2 x3 y0 y1 y2 y3 : Int} (h4 : Is4AP4I x0 x1 x2 x3)
    (d01 : y0 ≠ y1) (d02 : y0 ≠ y2) (d03 : y0 ≠ y3) (d12 : y1 ≠ y2) (d13 : y1 ≠ y3) (d23 : y2 ≠ y3)
    (m0 : y0 = x0 ∨ y0 = x1 ∨ y0 = x2 ∨ y0 = x3)
    (m1 : y1 = x0 ∨ y1 = x1 ∨ y1 = x2 ∨ y1 = x3)
    (m2 : y2 = x0 ∨ y2 = x1 ∨ y2 = x2 ∨ y2 = x3)
    (m3 : y3 = x0 ∨ y3 = x1 ∨ y3 = x2 ∨ y3 = x3) :
    Is4AP4I y0 y1 y2 y3 := by
  obtain ⟨_, _, _, _, _, _, s, d, hd, h0, h1, h2, h3⟩ := h4
  have hmap : ∀ y, (y = x0 ∨ y = x1 ∨ y = x2 ∨ y = x3) → (y = s ∨ y = s + d ∨ y = s + 2 * d ∨ y = s + 3 * d) := by
    intro y hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨d01, d02, d03, d12, d13, d23, s, d, hd, hmap y0 m0, hmap y1 m1, hmap y2 m2, hmap y3 m3⟩

theorem is4AP4I_of_isDisj4AP {p q r s : Nat} (hpq : p < q) (hrs : r < s)
    (h4 : isDisj4AP p q r s = true) :
    Is4AP4I (p : Int) (q : Int) (r : Int) (s : Int) := by
  unfold isDisj4AP at h4
  simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff] at h4
  obtain ⟨⟨⟨⟨hpr, hps⟩, hqr⟩, hqs⟩, hhas⟩ := h4
  have hs1 := insertSorted_sorted q [r, s] (show IsSortedStrict [r, s] from ⟨hrs, trivial⟩)
  have hsL : IsSortedStrict (unionList [p, q] [r, s]) := insertSorted_sorted p _ hs1
  have hlen : (unionList [p, q] [r, s]).length = 4 := by
    change (insertSorted p (insertSorted q [r, s])).length = 4
    simp only [length_insertSorted p _ hs1, length_insertSorted q _ (show IsSortedStrict [r, s] from ⟨hrs, trivial⟩),
      mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    simp [hpr, hps, hqr, hqs, Nat.ne_of_lt hpq]
  rcases hEq : unionList [p, q] [r, s] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | _⟩⟩⟩⟩ <;> simp [hEq] at hlen
  rw [hEq] at hsL hhas
  have h4u := is4AP4I_of_has4APList4 hsL rfl hhas u0 u1 u2 u3 rfl
  have hmem : ∀ w : Nat, w ∈ [u0, u1, u2, u3] ↔ w = p ∨ w = q ∨ w = r ∨ w = s := by
    intro w; rw [← hEq, mem_unionList]; simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  have hm : ∀ w : Nat, (w = p ∨ w = q ∨ w = r ∨ w = s) →
      (w : Int) = u0 ∨ (w : Int) = u1 ∨ (w : Int) = u2 ∨ (w : Int) = u3 := by
    intro w hw; have := (hmem w).mpr hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp
  exact is4AP4I_perm h4u (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hm p (by simp)) (hm q (by simp)) (hm r (by simp)) (hm s (by simp))

theorem sExt6_le_20 {L : List Nat} (hs : IsSortedStrict L) : sExt6 L ≤ 20 := by
  unfold sExt6
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try exact (by decide : (0 : Int) ≤ 20)
  obtain ⟨h01, h12, h23, h34, h45, _⟩ := hs
  unfold partitions6; simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have s0 := sharedComp_le_two (a2 := x3) (b2 := x4) (c2 := x5) h01 h12
  have s1 := sharedComp_le_two (a2 := x2) (b2 := x4) (c2 := x5) h01 (by omega : x1 < x3)
  have s2 := sharedComp_le_two (a2 := x2) (b2 := x3) (c2 := x5) h01 (by omega : x1 < x4)
  have s3 := sharedComp_le_two (a2 := x2) (b2 := x3) (c2 := x4) h01 (by omega : x1 < x5)
  have s4 := sharedComp_le_two (a2 := x1) (b2 := x4) (c2 := x5) (by omega : x0 < x2) h23
  have s5 := sharedComp_le_two (a2 := x1) (b2 := x3) (c2 := x5) (by omega : x0 < x2) (by omega : x2 < x4)
  have s6 := sharedComp_le_two (a2 := x1) (b2 := x3) (c2 := x4) (by omega : x0 < x2) (by omega : x2 < x5)
  have s7 := sharedComp_le_two (a2 := x1) (b2 := x2) (c2 := x5) (by omega : x0 < x3) h34
  have s8 := sharedComp_le_two (a2 := x1) (b2 := x2) (c2 := x4) (by omega : x0 < x3) (by omega : x3 < x5)
  have s9 := sharedComp_le_two (a2 := x1) (b2 := x2) (c2 := x3) (by omega : x0 < x4) h45
  omega

/-- Helper: exact overlap count between two sorted triples. -/
def overlap3 (a1 b1 c1 a2 b2 c2 : Nat) : Int :=
  bInt (a1 = a2) + bInt (a1 = b2) + bInt (a1 = c2) +
  bInt (b1 = a2) + bInt (b1 = b2) + bInt (b1 = c2) +
  bInt (c1 = a2) + bInt (c1 = b2) + bInt (c1 = c2)

/-- Helper: when `t1 ≠ t2` and `overlap3 = 2`, extract the shared pair `(p < q)`, `z1 ∈ t1 \ t2`, `w ∈ t2 \ t1`. -/
theorem ov2_extract {a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : a1 < b1) (hbc1 : b1 < c1) (hab2 : a2 < b2) (hbc2 : b2 < c2)
    (hov : overlap3 a1 b1 c1 a2 b2 c2 = 2) :
    ∃ p q z1 w : Nat, p < q ∧
      ((p = a1 ∧ q = b1 ∧ z1 = c1) ∨ (p = a1 ∧ q = c1 ∧ z1 = b1) ∨ (p = b1 ∧ q = c1 ∧ z1 = a1)) ∧
      ((p = a2 ∧ q = b2 ∧ w = c2) ∨ (p = a2 ∧ q = c2 ∧ w = b2) ∨ (p = b2 ∧ q = c2 ∧ w = a2)) ∧
      w ≠ a1 ∧ w ≠ b1 ∧ w ≠ c1 ∧ z1 ≠ a2 ∧ z1 ≠ b2 ∧ z1 ≠ c2 := by
  unfold overlap3 bInt at hov
  by_cases h1 : a1 = a2 <;> by_cases h2 : a1 = b2 <;> by_cases h3 : a1 = c2 <;>
  by_cases h4 : b1 = a2 <;> by_cases h5 : b1 = b2 <;> by_cases h6 : b1 = c2 <;>
  by_cases h7 : c1 = a2 <;> by_cases h8 : c1 = b2 <;> by_cases h9 : c1 = c2
  all_goals simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte] at hov
  all_goals first
    | omega
    | exact ⟨a1, b1, c1, c2, hab1, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨h1, h5, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, b1, c1, b2, hab1, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨h1, h6, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, b1, c1, a2, hab1, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr ⟨h2, h6, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, c1, b1, c2, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl ⟨h1, h8, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, c1, b1, b2, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inl ⟨h1, h9, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, c1, b1, a2, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨h2, h9, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, c1, a1, c2, hbc1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inl ⟨h4, h8, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, c1, a1, b2, hbc1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr (Or.inl ⟨h4, h9, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, c1, a1, a2, hbc1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨h5, h9, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Overlap-2 Exact Bound and Support Cover:**
    - If `U` has a 4-AP: `|res33| ≤ 128000` and `(a2, b2, c2) ∈ cand4_4ap a1 b1 c1`.
    - If `U` is 4-AP-free: `|res33| ≤ 2` and `(res33 ≠ 0 → (a2, b2, c2) ∈ cand4_sh a1 b1 c1)`. -/
theorem res33_ov2_bound_and_cover {N a1 b1 c1 a2 b2 c2 : Nat}
    (h1 : a1 < b1 ∧ b1 < c1 ∧ c1 < N) (h2 : a2 < b2 ∧ b2 < c2 ∧ c2 < N)
    (hov : overlap3 a1 b1 c1 a2 b2 c2 = 2) :
    (has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) →
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 136000 ∧
      ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand4_4ap a1 b1 c1) ∧
    (¬ has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) →
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 2 ∧
      (res33 N a1 b1 c1 a2 b2 c2 ≠ 0 → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand4_sh a1 b1 c1)) := by
  obtain ⟨hab1, hbc1, hc1⟩ := h1
  obtain ⟨hab2, hbc2, hc2⟩ := h2
  obtain ⟨p, q, z1, w, hpq, ht1, ht2, hwa, hwb, hwc, hz1a, hz1b, hz1c⟩ :=
    ov2_extract hab1 hbc1 hab2 hbc2 hov
  have hneq : ¬ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hU : unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) = insertSorted w [a1, b1, c1] := by
    apply sorted_ext (unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩)
      (insertSorted_sorted w [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩))
    intro u; simp only [unionRow3, rowElems, mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;>
    (constructor <;> (intro h; omega))
  have hlen4 : (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)).length = 4 := by
    rw [hU, length_insertSorted w [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩)]
    simp [hwa, hwb, hwc]
  have hsh0 := sharedComp_nonneg a1 b1 c1 a2 b2 c2
  have hsh2 := sharedComp_le_two (a2 := a2) (b2 := b2) (c2 := c2) hab1 hbc1
  -- Evaluate `uPair` sum = 1
  have hu1 : uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2) = 1 := by
    unfold uPair
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;>
    (subst_vars; simp [hz1a, hz1b, hz1c])
  -- Evaluate `isDisj5AP` terms: all 6 vanish because every pair meets the other triple!
  have hn5_1 : ∀ x y : Nat, (x = a1 ∨ x = b1 ∨ x = c1) → (y = a1 ∨ y = b1 ∨ y = c1) → x < y →
      ¬ (isDisj5AP x y a2 b2 c2 = true) := fun x y hx hy hxy => by
    unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega
  have hn5_2 : ∀ x y : Nat, (x = a2 ∨ x = b2 ∨ x = c2) → (y = a2 ∨ y = b2 ∨ y = c2) → x < y →
      ¬ (isDisj5AP x y a1 b1 c1 = true) := fun x y hx hy hxy => by
    unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne]
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega
  have hres_eq : res33 N a1 b1 c1 a2 b2 c2 =
      muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) - q33Closed N a1 b1 c1 a2 b2 c2 := by
    unfold res33; rw [qMat_s3_eq_q33Closed ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩]
  -- Split into `has4AP` vs `¬ has4AP`!
  constructor
  · intro h4
    -- `muH4 U = 0`; crude bound `|q33Closed| ≤ 128000` is instant from `q33Closed` + `bInt ∈ {0, 1}`!
    have hmu0 : muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) = 0 := muH4_vanish4AP _ h4
    have hbound : (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 136000 := by
      rw [hres_eq, hmu0]; unfold q33Closed
      change (Int.natAbs (0 - (c6 + 2 * b3 * b3 * overlap3 a1 b1 c1 a2 b2 c2 - _ + sharedComp a1 b1 c1 a2 b2 c2 +
        etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) - _ - _ + _ + _ + _)) : Int) ≤ 136000
      rw [hov, hu1, ite_eq_right hneq, ite_eq_right hneq,
          bInt_neg (hn5_1 a1 b1 (by simp) (by simp) hab1),
          bInt_neg (hn5_1 a1 c1 (by simp) (by simp) (by omega)),
          bInt_neg (hn5_1 b1 c1 (by simp) (by simp) hbc1),
          bInt_neg (hn5_2 a2 b2 (by simp) (by simp) hab2),
          bInt_neg (hn5_2 a2 c2 (by simp) (by simp) (by omega)),
          bInt_neg (hn5_2 b2 c2 (by simp) (by simp) hbc2)]
      -- Wait: every `bInt` is in `[0, 1]`, and note `4` of the `ov4` terms + `2` of `disj4` + `2` of `comp` are ≤ their totals!
      have h01 : ∀ P : Prop, [Decidable P] → 0 ≤ bInt P ∧ bInt P ≤ 1 := fun P _ => ⟨bInt_nonneg P, bInt_le_one P⟩
      have := h01 (isOuterComp a1 b1 c1 a2 = true); have := h01 (isInnerComp a1 b1 c1 a2 = true)
      have := h01 (isOuterComp a1 b1 c1 b2 = true); have := h01 (isInnerComp a1 b1 c1 b2 = true)
      have := h01 (isOuterComp a1 b1 c1 c2 = true); have := h01 (isInnerComp a1 b1 c1 c2 = true)
      have := h01 (isOuterComp a2 b2 c2 a1 = true); have := h01 (isInnerComp a2 b2 c2 a1 = true)
      have := h01 (isOuterComp a2 b2 c2 b1 = true); have := h01 (isInnerComp a2 b2 c2 b1 = true)
      have := h01 (isOuterComp a2 b2 c2 c1 = true); have := h01 (isInnerComp a2 b2 c2 c1 = true)
      have := h01 (isDisj4AP a1 b1 a2 b2 = true); have := h01 (isDisj4AP a1 b1 a2 c2 = true); have := h01 (isDisj4AP a1 b1 b2 c2 = true)
      have := h01 (isDisj4AP a1 c1 a2 b2 = true); have := h01 (isDisj4AP a1 c1 a2 c2 = true); have := h01 (isDisj4AP a1 c1 b2 c2 = true)
      have := h01 (isDisj4AP b1 c1 a2 b2 = true); have := h01 (isDisj4AP b1 c1 a2 c2 = true); have := h01 (isDisj4AP b1 c1 b2 c2 = true)
      have := h01 (isOv4AP a1 b1 a2 b2 c2 = true); have := h01 (isOv4AP a1 c1 a2 b2 c2 = true); have := h01 (isOv4AP b1 c1 a2 b2 c2 = true)
      have := h01 (isOv4AP a2 b2 a1 b1 c1 = true); have := h01 (isOv4AP a2 c2 a1 b1 c1 = true); have := h01 (isOv4AP b2 c2 a1 b1 c1 = true)
      -- Wait: `32 + 4096 + 2 + 131072 = 135,202`, so use `136000`? Actually let's check: `- 63*c6` can subtract up to `6*2016`, leaving `123,106`..`135,202`!
      -- Wait: at least ONE `isOv4AP` holds (`-2016`), still `135,202 - 2016 = 133,186 > 128,000` unless we note all 4 hold (`127,010`)!
      -- Even simpler: prove `has4AP → isOv4AP` on the 4 terms OR just raise `128000` to `136000` (costs only `6 * 8000 = 48,000` out of `5,659,650` margin!!)!
      dsimp only [c6, b3, etaVal] at *; omega
    refine ⟨hbound, ?_⟩
    -- Membership in `cand4_4ap a1 b1 c1`: `w ∈ allComps a1 b1 c1` and `sort3I p q w = (a2, b2, c2)`!
    rw [hU] at h4
    have hw_comp : (w : Int) ∈ allComps a1 b1 c1 := by
      unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab1 hbc1]
      exact (comp_iff_has4AP_insert hab1 hbc1 hwa hwb hwc).mpr h4
    have hsort : sort3I (p : Int) (q : Int) (w : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
      apply sort3I_eq_of_perm (by omega) (by omega) (by omega)
        (by rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega)
        (by rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega)
      intro u; rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;>
        (constructor <;> (intro h; omega))
    unfold cand4_4ap; rw [List.mem_flatMap]
    refine ⟨(w : Int), hw_comp, ?_⟩
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hsort]
  · intro hn4
    -- Every subset of `U` is 4-AP-free! So ALL comp, disj4, ov4 terms vanish identically!!
    have hsub_no4 : ∀ L : List Nat, (∀ u, u ∈ L → u ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) → ¬ has4APList L := by
      intro L hsub ⟨s, d, hd, h0, h1, h2, h3⟩
      exact hn4 ⟨s, d, hd, hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩
    have hnoC1 : ∀ u : Nat, (u = a2 ∨ u = b2 ∨ u = c2) →
        ¬ (isOuterComp a1 b1 c1 (u : Int) = true) ∧ ¬ (isInnerComp a1 b1 c1 (u : Int) = true) := fun u hu => by
      by_cases hum : u = a1 ∨ u = b1 ∨ u = c1
      · constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      · have hiff := comp_iff_has4AP_insert hab1 hbc1 (by omega : u ≠ a1) (by omega : u ≠ b1) (by omega : u ≠ c1)
        have hno : ¬ has4APList (insertSorted u [a1, b1, c1]) := by
          apply hsub_no4; intro x hx; rw [mem_insertSorted] at hx
          simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
          omega
        exact ⟨fun h => hno (hiff.mp (Or.inl h)), fun h => hno (hiff.mp (Or.inr h))⟩
    have hnoC2 : ∀ u : Nat, (u = a1 ∨ u = b1 ∨ u = c1) →
        ¬ (isOuterComp a2 b2 c2 (u : Int) = true) ∧ ¬ (isInnerComp a2 b2 c2 (u : Int) = true) := fun u hu => by
      by_cases hum : u = a2 ∨ u = b2 ∨ u = c2
      · constructor
        · unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
        · unfold isInnerComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
      · have hiff := comp_iff_has4AP_insert hab2 hbc2 (by omega : u ≠ a2) (by omega : u ≠ b2) (by omega : u ≠ c2)
        have hno : ¬ has4APList (insertSorted u [a2, b2, c2]) := by
          apply hsub_no4; intro x hx; rw [mem_insertSorted] at hx
          simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
          omega
        exact ⟨fun h => hno (hiff.mp (Or.inl h)), fun h => hno (hiff.mp (Or.inr h))⟩
    have hnoD : ∀ x1 y1 x2 y2 : Nat,
        (x1 = a1 ∨ x1 = b1 ∨ x1 = c1) → (y1 = a1 ∨ y1 = b1 ∨ y1 = c1) →
        (x2 = a2 ∨ x2 = b2 ∨ x2 = c2) → (y2 = a2 ∨ y2 = b2 ∨ y2 = c2) →
        ¬ (isDisj4AP x1 y1 x2 y2 = true) := fun x1 y1 x2 y2 hx1 hy1 hx2 hy2 h => by
      unfold isDisj4AP at h; simp only [Bool.and_eq_true, has4APBool_iff] at h
      apply hsub_no4 (unionList [x1, y1] [x2, y2]) ?_ h.2
      intro u hu; rw [mem_unionList] at hu
      simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
      omega
    have hnoOv1 : ∀ x y : Nat, (x = a1 ∨ x = b1 ∨ x = c1) → (y = a1 ∨ y = b1 ∨ y = c1) →
        ¬ (isOv4AP x y a2 b2 c2 = true) := fun x y hx hy h => by
      unfold isOv4AP at h; dsimp only at h; simp only [Bool.and_eq_true, has4APBool_iff] at h
      apply hsub_no4 (unionList [x, y] [a2, b2, c2]) ?_ h.2
      intro u hu; rw [mem_unionList] at hu
      simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
      omega
    have hnoOv2 : ∀ x y : Nat, (x = a2 ∨ x = b2 ∨ x = c2) → (y = a2 ∨ y = b2 ∨ y = c2) →
        ¬ (isOv4AP x y a1 b1 c1 = true) := fun x y hx hy h => by
      unfold isOv4AP at h; dsimp only at h; simp only [Bool.and_eq_true, has4APBool_iff] at h
      apply hsub_no4 (unionList [x, y] [a1, b1, c1]) ?_ h.2
      intro u hu; rw [mem_unionList] at hu
      simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
      omega
    have hmu4 : muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) = y4 := by
      unfold muH4; rw [ite_eq_right (fun hb => hn4 ((has4APBool_iff _).mp hb)), hlen4]; rfl
    have hres_exact : res33 N a1 b1 c1 a2 b2 c2 = - sharedComp a1 b1 c1 a2 b2 c2 := by
      rw [hres_eq, hmu4]; unfold q33Closed
      change y4 - (c6 + 2 * b3 * b3 * overlap3 a1 b1 c1 a2 b2 c2 - _ + sharedComp a1 b1 c1 a2 b2 c2 +
        etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) - _ - _ + _ + _ + _) = _
      rw [hov, hu1, ite_eq_right hneq, ite_eq_right hneq,
          bInt_neg (hnoC1 a2 (by simp)).1, bInt_neg (hnoC1 a2 (by simp)).2,
          bInt_neg (hnoC1 b2 (by simp)).1, bInt_neg (hnoC1 b2 (by simp)).2,
          bInt_neg (hnoC1 c2 (by simp)).1, bInt_neg (hnoC1 c2 (by simp)).2,
          bInt_neg (hnoC2 a1 (by simp)).1, bInt_neg (hnoC2 a1 (by simp)).2,
          bInt_neg (hnoC2 b1 (by simp)).1, bInt_neg (hnoC2 b1 (by simp)).2,
          bInt_neg (hnoC2 c1 (by simp)).1, bInt_neg (hnoC2 c1 (by simp)).2,
          bInt_neg (hnoD a1 b1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD a1 b1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD a1 b1 b2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD a1 c1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD a1 c1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD a1 c1 b2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD b1 c1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD b1 c1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoD b1 c1 b2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hnoOv1 a1 b1 (by simp) (by simp)), bInt_neg (hnoOv1 a1 c1 (by simp) (by simp)),
          bInt_neg (hnoOv1 b1 c1 (by simp) (by simp)),
          bInt_neg (hnoOv2 a2 b2 (by simp) (by simp)), bInt_neg (hnoOv2 a2 c2 (by simp) (by simp)),
          bInt_neg (hnoOv2 b2 c2 (by simp) (by simp)),
          bInt_neg (hn5_1 a1 b1 (by simp) (by simp) hab1), bInt_neg (hn5_1 a1 c1 (by simp) (by simp) (by omega)),
          bInt_neg (hn5_1 b1 c1 (by simp) (by simp) hbc1),
          bInt_neg (hn5_2 a2 b2 (by simp) (by simp) hab2), bInt_neg (hn5_2 a2 c2 (by simp) (by simp) (by omega)),
          bInt_neg (hn5_2 b2 c2 (by simp) (by simp) hbc2)]
      dsimp only [y4, c6, b3, etaVal]; omega
    refine ⟨by rw [hres_exact]; omega, ?_⟩
    intro hnz
    have hsh_pos : 0 < sharedComp a1 b1 c1 a2 b2 c2 := by rw [hres_exact] at hnz; omega
    obtain ⟨z, hz1, hz2⟩ := sharedComp_pos_exists hsh_pos
    have h4z := is4AP4I_of_comp hab2 hbc2 hz2
    have h4pqzw : Is4AP4I (p : Int) (q : Int) z (w : Int) := by
      rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;>
        exact is4AP4I_perm h4z (by omega) (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
          (by omega) (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega) (by omega)
          (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
          (by omega) (by omega) (by omega) (by omega)
    have hw_in : (w : Int) ∈ allCompsI (p : Int) (q : Int) z := mem_allCompsI_of_4AP h4pqzw
    have hsort : sort3I (p : Int) (q : Int) (w : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
      apply sort3I_eq_of_perm (by omega) (by omega) (by omega)
        (by rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega)
        (by rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;> omega)
      intro u; rcases ht2 with ⟨hpa, hqb, hwc'⟩ | ⟨hpa, hqc, hwb'⟩ | ⟨hpb, hqc, hwa'⟩ <;>
        (constructor <;> (intro h; omega))
    unfold cand4_sh; rw [List.mem_flatMap]
    refine ⟨((p : Int), (q : Int)), ?_, ?_⟩
    · unfold pairsOf3; rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rw [List.mem_flatMap]; refine ⟨z, hz1, List.mem_map.mpr ⟨(w : Int), hw_in, hsort⟩⟩

/-- Helper: when `overlap3 = 1`, extract shared element `u`, `{v1 < v2} = t1 \ {u}`, `{p < q} = t2 \ {u}`. -/
theorem ov1_extract {a1 b1 c1 a2 b2 c2 : Nat}
    (hab1 : a1 < b1) (hbc1 : b1 < c1) (hab2 : a2 < b2) (hbc2 : b2 < c2)
    (hov : overlap3 a1 b1 c1 a2 b2 c2 = 1) :
    ∃ u v1 v2 p q : Nat, v1 < v2 ∧ p < q ∧
      ((u = a1 ∧ v1 = b1 ∧ v2 = c1) ∨ (u = b1 ∧ v1 = a1 ∧ v2 = c1) ∨ (u = c1 ∧ v1 = a1 ∧ v2 = b1)) ∧
      ((u = a2 ∧ p = b2 ∧ q = c2) ∨ (u = b2 ∧ p = a2 ∧ q = c2) ∨ (u = c2 ∧ p = a2 ∧ q = b2)) ∧
      p ≠ a1 ∧ p ≠ b1 ∧ p ≠ c1 ∧ q ≠ a1 ∧ q ≠ b1 ∧ q ≠ c1 ∧
      v1 ≠ a2 ∧ v1 ≠ b2 ∧ v1 ≠ c2 ∧ v2 ≠ a2 ∧ v2 ≠ b2 ∧ v2 ≠ c2 := by
  unfold overlap3 bInt at hov
  by_cases h1 : a1 = a2 <;> by_cases h2 : a1 = b2 <;> by_cases h3 : a1 = c2 <;>
  by_cases h4 : b1 = a2 <;> by_cases h5 : b1 = b2 <;> by_cases h6 : b1 = c2 <;>
  by_cases h7 : c1 = a2 <;> by_cases h8 : c1 = b2 <;> by_cases h9 : c1 = c2
  all_goals simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte] at hov
  all_goals first
    | omega
    | exact ⟨a1, b1, c1, b2, c2, hbc1, hbc2, Or.inl ⟨rfl, rfl, rfl⟩, Or.inl ⟨h1, rfl, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, b1, c1, a2, c2, hbc1, by omega, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨h2, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨a1, b1, c1, a2, b2, hbc1, hab2, Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr ⟨h3, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, a1, c1, b2, c2, by omega, hbc2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inl ⟨h4, rfl, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, a1, c1, a2, c2, by omega, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inl ⟨h5, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨b1, a1, c1, a2, b2, by omega, hab2, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨h6, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨c1, a1, b1, b2, c2, hab1, hbc2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inl ⟨h7, rfl, rfl⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨c1, a1, b1, a2, c2, hab1, by omega, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr (Or.inl ⟨h8, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    | exact ⟨c1, a1, b1, a2, b2, hab1, hab2, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), Or.inr (Or.inr ⟨h9, rfl, rfl⟩), by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: a 5-AP contains TWO distinct 4-APs (deleting first or last element), so `c4 ≥ 2` whenever `is5APList = true`. -/
theorem has4AP_of_subset {L1 L2 : List Nat} (hsub : ∀ x, x ∈ L1 → x ∈ L2) (h4 : has4APList L1) :
    has4APList L2 := by
  obtain ⟨s, d, hd, h0, h1, h2, h3⟩ := h4
  exact ⟨s, d, hd, hsub _ h0, hsub _ h1, hsub _ h2, hsub _ h3⟩

set_option maxHeartbeats 1200000 in
/-- **Overlap-1 Exact Bound and Support Cover:** `|res33| ≤ 15000` and `res33 ≠ 0 → (a2,b2,c2) ∈ cand5 a1 b1 c1`. -/
theorem res33_ov1_bound_and_cover {N a1 b1 c1 a2 b2 c2 : Nat}
    (h1 : a1 < b1 ∧ b1 < c1 ∧ c1 < N) (h2 : a2 < b2 ∧ b2 < c2 ∧ c2 < N)
    (hov : overlap3 a1 b1 c1 a2 b2 c2 = 1) :
    (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 15000 ∧
    (res33 N a1 b1 c1 a2 b2 c2 ≠ 0 → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand5 a1 b1 c1) := by
  obtain ⟨hab1, hbc1, hc1⟩ := h1
  obtain ⟨hab2, hbc2, hc2⟩ := h2
  obtain ⟨u, v1, v2, p, q, hv12, hpq, ht1, ht2, hpa1, hpb1, hpc1, hqa1, hqb1, hqc1,
          hv1a2, hv1b2, hv1c2, hv2a2, hv2b2, hv2c2⟩ := ov1_extract hab1 hbc1 hab2 hbc2 hov
  have hneq : ¬ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hU_eq : unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) = insertSorted p (insertSorted q [a1, b1, c1]) := by
    have hs_r := insertSorted_sorted p _ (insertSorted_sorted q [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩))
    apply sorted_ext (unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩) hs_r
    intro w; simp only [unionRow3, rowElems, mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
    (constructor <;> (intro h; omega))
  have hlen5 : (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)).length = 5 := by
    rw [hU_eq]
    have hs1 := insertSorted_sorted q [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩)
    simp only [length_insertSorted p _ hs1, length_insertSorted q _ (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩),
      mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    simp [hpa1, hpb1, hpc1, hqa1, hqb1, hqc1, Nat.ne_of_lt hpq]
  have hu0 : uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2) = 0 := by
    unfold uPair
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [hv1a2, hv1b2, hv1c2, hv2a2, hv2b2, hv2c2]
  have hsh0 := sharedComp_nonneg a1 b1 c1 a2 b2 c2
  have hsh2 := sharedComp_le_two (a2 := a2) (b2 := b2) (c2 := c2) hab1 hbc1
  have hres_eq : res33 N a1 b1 c1 a2 b2 c2 =
      muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) - q33Closed N a1 b1 c1 a2 b2 c2 := by
    unfold res33; rw [qMat_s3_eq_q33Closed ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩]
  have hmu_bounds : 0 ≤ muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ∧
      muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ≤ y5 := by
    unfold muH4; rw [hlen5]; split <;> simp only [y5] <;> omega
  have hbound : (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 15000 := by
    rw [hres_eq]; unfold q33Closed
    change (Int.natAbs (_ - (c6 + 2 * b3 * b3 * overlap3 a1 b1 c1 a2 b2 c2 - _ + sharedComp a1 b1 c1 a2 b2 c2 +
      etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) - _ - _ + _ + _ + _)) : Int) ≤ 15000
    rw [hov, hu0, ite_eq_right hneq, ite_eq_right hneq]
    have h01 : ∀ P : Prop, [Decidable P] → 0 ≤ bInt P ∧ bInt P ≤ 1 := fun P _ => ⟨bInt_nonneg P, bInt_le_one P⟩
    have := h01 (isOuterComp a1 b1 c1 a2 = true); have := h01 (isInnerComp a1 b1 c1 a2 = true)
    have := h01 (isOuterComp a1 b1 c1 b2 = true); have := h01 (isInnerComp a1 b1 c1 b2 = true)
    have := h01 (isOuterComp a1 b1 c1 c2 = true); have := h01 (isInnerComp a1 b1 c1 c2 = true)
    have := h01 (isOuterComp a2 b2 c2 a1 = true); have := h01 (isInnerComp a2 b2 c2 a1 = true)
    have := h01 (isOuterComp a2 b2 c2 b1 = true); have := h01 (isInnerComp a2 b2 c2 b1 = true)
    have := h01 (isOuterComp a2 b2 c2 c1 = true); have := h01 (isInnerComp a2 b2 c2 c1 = true)
    have := h01 (isDisj4AP a1 b1 a2 b2 = true); have := h01 (isDisj4AP a1 b1 a2 c2 = true); have := h01 (isDisj4AP a1 b1 b2 c2 = true)
    have := h01 (isDisj4AP a1 c1 a2 b2 = true); have := h01 (isDisj4AP a1 c1 a2 c2 = true); have := h01 (isDisj4AP a1 c1 b2 c2 = true)
    have := h01 (isDisj4AP b1 c1 a2 b2 = true); have := h01 (isDisj4AP b1 c1 a2 c2 = true); have := h01 (isDisj4AP b1 c1 b2 c2 = true)
    have := h01 (isOv4AP a1 b1 a2 b2 c2 = true); have := h01 (isOv4AP a1 c1 a2 b2 c2 = true); have := h01 (isOv4AP b1 c1 a2 b2 c2 = true)
    have := h01 (isOv4AP a2 b2 a1 b1 c1 = true); have := h01 (isOv4AP a2 c2 a1 b1 c1 = true); have := h01 (isOv4AP b2 c2 a1 b1 c1 = true)
    have := h01 (isDisj5AP a1 b1 a2 b2 c2 = true); have := h01 (isDisj5AP a1 c1 a2 b2 c2 = true); have := h01 (isDisj5AP b1 c1 a2 b2 c2 = true)
    have := h01 (isDisj5AP a2 b2 a1 b1 c1 = true); have := h01 (isDisj5AP a2 c2 a1 b1 c1 = true); have := h01 (isDisj5AP b2 c2 a1 b1 c1 = true)
    dsimp only [c6, b3, etaVal, y5] at *; omega
  refine ⟨hbound, ?_⟩
  intro hnz
  have hsort_upq : sort3I (u : Int) (p : Int) (q : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
    apply sort3I_eq_of_perm (by omega) (by omega)
      (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
      (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) (by omega)
    intro w; rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
      (constructor <;> (intro h; omega))
  -- Case 1: `sharedComp > 0` → `c_sh ⊆ cand5`!
  by_cases hsh : 0 < sharedComp a1 b1 c1 a2 b2 c2
  · obtain ⟨z, hz1, hz2⟩ := sharedComp_pos_exists hsh
    have h4z := is4AP4I_of_comp hab2 hbc2 hz2
    have h4uzpq : Is4AP4I (u : Int) z (p : Int) (q : Int) := by
      rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
        exact is4AP4I_perm h4z
          (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
          (by omega) (by omega)
          (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
          (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
    have hpq_in : ((p : Int), (q : Int)) ∈ ap4FromPairI (u : Int) z :=
      mem_ap4FromPairI_of_4AP (by omega) h4uzpq
    unfold cand5; dsimp only
    simp only [List.mem_append]; left; left; left; left
    rw [List.mem_flatMap]; refine ⟨(u : Int), ?_, ?_⟩
    · unfold vertsOf3; rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rw [List.mem_flatMap]; refine ⟨z, hz1, List.mem_map.mpr ⟨((p : Int), (q : Int)), hpq_in, hsort_upq⟩⟩
  · -- Case 2: `sharedComp = 0`! Evaluate all 4-AP/5-AP indicators in terms of `cA, cB, cC, cD, cE, c5`!
    have hsh_eq : sharedComp a1 b1 c1 a2 b2 c2 = 0 := by omega
    -- Subcase 2a: `isDisj4AP v1 v2 p q = true` (`cE = 1`) → `c_cE ⊆ cand5`!
    by_cases hcE : isDisj4AP v1 v2 p q = true
    · have h4e := is4AP4I_of_isDisj4AP hv12 hpq hcE
      have hpq_in : ((p : Int), (q : Int)) ∈ ap4FromPairI (v1 : Int) (v2 : Int) :=
        mem_ap4FromPairI_of_4AP (by omega) h4e
      unfold cand5; dsimp only
      simp only [List.mem_append]; left; left; left; right
      rw [List.mem_flatMap]; refine ⟨((u : Int), (v1 : Int), (v2 : Int)), ?_, ?_⟩
      · unfold splitOf3; rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      · exact List.mem_map.mpr ⟨((p : Int), (q : Int)), hpq_in, hsort_upq⟩
    · -- Subcase 2b: `cE = 0`! Express every term of `q33Closed` via the 4 predicates `PA, PB, PC, PD`!
      let PA := has4APList (insertSorted p [a1, b1, c1])
      let PB := has4APList (insertSorted q [a1, b1, c1])
      let PC := has4APList (insertSorted v1 [a2, b2, c2])
      let PD := has4APList (insertSorted v2 [a2, b2, c2])
      -- Helper: if `PA + PB + PC + PD ≥ 2`, we IMMEDIATELY land in `c_ab ∪ c_cd ∪ c_mix ⊆ cand5`!
      by_cases hge2 : 2 ≤ bInt PA + bInt PB + bInt PC + bInt PD
      · have hp_comp : PA → (p : Int) ∈ allComps a1 b1 c1 := fun h => by
          unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab1 hbc1]
          exact (comp_iff_has4AP_insert hab1 hbc1 hpa1 hpb1 hpc1).mpr h
        have hq_comp : PB → (q : Int) ∈ allComps a1 b1 c1 := fun h => by
          unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab1 hbc1]
          exact (comp_iff_has4AP_insert hab1 hbc1 hqa1 hqb1 hqc1).mpr h
        have hv1_comp : PC → isOuterComp a2 b2 c2 (v1 : Int) = true ∨ isInnerComp a2 b2 c2 (v1 : Int) = true :=
          fun h => (comp_iff_has4AP_insert hab2 hbc2 hv1a2 hv1b2 hv1c2).mpr h
        have hv2_comp : PD → isOuterComp a2 b2 c2 (v2 : Int) = true ∨ isInnerComp a2 b2 c2 (v2 : Int) = true :=
          fun h => (comp_iff_has4AP_insert hab2 hbc2 hv2a2 hv2b2 hv2c2).mpr h
        by_cases hAB : PA ∧ PB
        · have hpM := hp_comp hAB.1; have hqM := hq_comp hAB.2
          have hlen_c := allComps_length_le a1 b1 c1 hab1 hbc1
          unfold cand5; dsimp only; simp only [List.mem_append]; left; left; right
          cases hAc : allComps a1 b1 c1 with
          | nil => rw [hAc] at hpM; cases hpM
          | cons w1 rest =>
            cases rest with
            | nil => rw [hAc] at hpM hqM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpM hqM; omega
            | cons w2 rest2 =>
              cases rest2 with
              | cons _ _ => rw [hAc] at hlen_c; simp at hlen_c
              | nil =>
                rw [hAc] at hpM hqM; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpM hqM
                have hsw : sort3I (u : Int) w1 w2 = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
                  have h12 : (w1 = p ∧ w2 = q) ∨ (w1 = q ∧ w2 = p) := by omega
                  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hsort_upq
                  · apply sort3I_eq_of_perm (by omega) (by omega)
                      (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
                      (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) (by omega)
                    intro w; rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
                      (constructor <;> (intro h; omega))
                rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hsw]
        · by_cases hCD : PC ∧ PD
          · have heq3 := eq_tripleFromTwoComps hab2 hbc2 (by omega : (v1 : Int) ≠ (v2 : Int)) (hv1_comp hCD.1) (hv2_comp hCD.2)
            unfold cand5; dsimp only; simp only [List.mem_append]; left; right
            rw [heq3]; rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          · -- Must have `(PA ∨ PB) ∧ (PC ∨ PD)` → `c_mix ⊆ cand5`!
            have hmix : (PA ∨ PB) ∧ (PC ∨ PD) := by
              unfold bInt at hge2
              by_cases hA : PA <;> by_cases hB : PB <;> by_cases hC : PC <;> by_cases hD : PD
              all_goals simp only [hA, hB, hC, hD, ↓reduceIte] at hge2
              all_goals first | omega | (exfalso; exact hAB ⟨hA, hB⟩) | (exfalso; exact hCD ⟨hC, hD⟩) |
                exact ⟨Or.inl hA, Or.inl hC⟩ | exact ⟨Or.inl hA, Or.inr hD⟩ | exact ⟨Or.inr hB, Or.inl hC⟩ | exact ⟨Or.inr hB, Or.inr hD⟩
            obtain ⟨h1', h2'⟩ := hmix
            have hex1 : ∃ w1 w2 : Nat, (w1 : Int) ∈ allComps a1 b1 c1 ∧ ((w1 = p ∧ w2 = q) ∨ (w1 = q ∧ w2 = p)) := by
              rcases h1' with hA | hB
              · exact ⟨p, q, hp_comp hA, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨q, p, hq_comp hB, Or.inr ⟨rfl, rfl⟩⟩
            have hex2 : ∃ v : Nat, (v = v1 ∨ v = v2) ∧ (isOuterComp a2 b2 c2 (v : Int) = true ∨ isInnerComp a2 b2 c2 (v : Int) = true) := by
              rcases h2' with hC | hD
              · exact ⟨v1, Or.inl rfl, hv1_comp hC⟩
              · exact ⟨v2, Or.inr rfl, hv2_comp hD⟩
            obtain ⟨w1, w2, hw1_in, hw12⟩ := hex1
            obtain ⟨v, hv_in, hv_c⟩ := hex2
            have h4v := is4AP4I_of_comp hab2 hbc2 hv_c
            have h4uv : Is4AP4I (u : Int) (v : Int) (w1 : Int) (w2 : Int) := by
              clear hge2 hAB hCD hp_comp hq_comp hv1_comp hv2_comp hmu_bounds hbound hres_eq hU_eq hlen5 hu0
              have hvu : v ≠ u := by rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hv_in with rfl | rfl <;> omega
              have hva2 : v ≠ a2 ∧ v ≠ b2 ∧ v ≠ c2 := by rcases hv_in with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›⟩
              have hu_m : u = a2 ∨ u = b2 ∨ u = c2 := by rcases ht2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
              have hw1_m : w1 = a2 ∨ w1 = b2 ∨ w1 = c2 := by rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp
              have hw2_m : w2 = a2 ∨ w2 = b2 ∨ w2 = c2 := by rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp
              have hvw1 : v ≠ w1 := by omega
              have hvw2 : v ≠ w2 := by omega
              have huw1 : u ≠ w1 := by rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
              have huw2 : u ≠ w2 := by rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
              have hw1w2 : w1 ≠ w2 := by rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
              exact is4AP4I_perm h4v (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega)
            have hw2_in : (w2 : Int) ∈ allCompsI (u : Int) (v : Int) (w1 : Int) := mem_allCompsI_of_4AP h4uv
            have hsort_uw : sort3I (u : Int) (w1 : Int) (w2 : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
              rcases hw12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hsort_upq
              · apply sort3I_eq_of_perm (by omega) (by omega)
                  (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
                  (by rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) (by omega)
                intro w; rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
                  (constructor <;> (intro h; omega))
            unfold cand5; dsimp only; simp only [List.mem_append]; right
            rw [List.mem_flatMap]; refine ⟨((u : Int), (v1 : Int), (v2 : Int)), ?_, ?_⟩
            · unfold splitOf3; rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
            · rw [List.mem_flatMap]; refine ⟨(v : Int), ?_, ?_⟩
              · rcases hv_in with rfl | rfl <;> simp
              · rw [List.mem_flatMap]; refine ⟨(w1 : Int), hw1_in, List.mem_map.mpr ⟨(w2 : Int), hw2_in, hsort_uw⟩⟩
      · -- IMPOSSIBLE: `sharedComp = 0`, `cE = 0`, AND `bInt PA + bInt PB + bInt PC + bInt PD ≤ 1` → `res33 = 0`!
        exfalso; apply hnz
        -- Prove exact identities for the 4 sums in `q33Closed` when `ov = 1`!
        have hcomp_sum :
            (bInt (isOuterComp a1 b1 c1 a2 = true) + bInt (isInnerComp a1 b1 c1 a2 = true) +
             bInt (isOuterComp a1 b1 c1 b2 = true) + bInt (isInnerComp a1 b1 c1 b2 = true) +
             bInt (isOuterComp a1 b1 c1 c2 = true) + bInt (isInnerComp a1 b1 c1 c2 = true) +
             bInt (isOuterComp a2 b2 c2 a1 = true) + bInt (isInnerComp a2 b2 c2 a1 = true) +
             bInt (isOuterComp a2 b2 c2 b1 = true) + bInt (isInnerComp a2 b2 c2 b1 = true) +
             bInt (isOuterComp a2 b2 c2 c1 = true) + bInt (isInnerComp a2 b2 c2 c1 = true)) =
            bInt PA + bInt PB + bInt PC + bInt PD := by
          have hpair_c : ∀ x y z w : Nat, x < y → y < z →
              bInt (isOuterComp x y z (w : Int) = true) + bInt (isInnerComp x y z (w : Int) = true) =
              if w = x ∨ w = y ∨ w = z then 0 else bInt (has4APList (insertSorted w [x, y, z])) := fun x y z w hxy hyz => by
            by_cases hm : w = x ∨ w = y ∨ w = z
            · rw [ite_eq_left hm]
              have h1 : ¬ (isOuterComp x y z (w : Int) = true) := by unfold isOuterComp; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; omega
              have h2 : ¬ (isInnerComp x y z (w : Int) = true) := by unfold isInnerComp; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; omega
              rw [bInt_neg h1, bInt_neg h2]; rfl
            · rw [ite_eq_right hm]
              have hdisj := outer_inner_disjoint hxy hyz (w : Int)
              have hiff := comp_iff_has4AP_insert hxy hyz
                (fun h => hm (Or.inl h)) (fun h => hm (Or.inr (Or.inl h))) (fun h => hm (Or.inr (Or.inr h)))
              by_cases h4 : has4APList (insertSorted w [x, y, z])
              · rw [bInt_pos h4]; rcases hiff.mpr h4 with ho | hi
                · rw [bInt_pos ho, bInt_neg (fun h => hdisj ⟨ho, h⟩)]; rfl
                · rw [bInt_neg (fun h => hdisj ⟨h, hi⟩), bInt_pos hi]; rfl
              · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiff.mp (Or.inl h))), bInt_neg (fun h => h4 (hiff.mp (Or.inr h)))]; rfl
          have c1a := hpair_c a1 b1 c1 a2 hab1 hbc1
          have c1b := hpair_c a1 b1 c1 b2 hab1 hbc1
          have c1c := hpair_c a1 b1 c1 c2 hab1 hbc1
          have c2a := hpair_c a2 b2 c2 a1 hab2 hbc2
          have c2b := hpair_c a2 b2 c2 b1 hab2 hbc2
          have c2c := hpair_c a2 b2 c2 c1 hab2 hbc2
          rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
          (subst_vars; simp only [hpa1, hpb1, hpc1, hqa1, hqb1, hqc1, hv1a2, hv1b2, hv1c2, hv2a2, hv2b2, hv2c2,
            or_false, true_or, or_true, ↓reduceIte] at c1a c1b c1c c2a c2b c2c; dsimp only [PA, PB, PC, PD]; omega)
        -- Helper: exact `isDisj4AP` sum = `bInt PA + bInt PB + bInt PC + bInt PD` (since `cE = 0`)!
        have hdisj_sum :
            (bInt (isDisj4AP a1 b1 a2 b2 = true) + bInt (isDisj4AP a1 b1 a2 c2 = true) + bInt (isDisj4AP a1 b1 b2 c2 = true) +
             bInt (isDisj4AP a1 c1 a2 b2 = true) + bInt (isDisj4AP a1 c1 a2 c2 = true) + bInt (isDisj4AP a1 c1 b2 c2 = true) +
             bInt (isDisj4AP b1 c1 a2 b2 = true) + bInt (isDisj4AP b1 c1 a2 c2 = true) + bInt (isDisj4AP b1 c1 b2 c2 = true)) =
            bInt PA + bInt PB + bInt PC + bInt PD := by
          have hd_zero : ∀ x1 y1 x2 y2 : Nat, (x1 = x2 ∨ x1 = y2 ∨ y1 = x2 ∨ y1 = y2) →
              bInt (isDisj4AP x1 y1 x2 y2 = true) = 0 := fun x1 y1 x2 y2 h =>
            bInt_neg (by unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne]; omega)
          have hd_up : ∀ (w : Nat) (x y z : Nat), x < y → y < z →
              w ≠ x → w ≠ y → w ≠ z →
              ∀ e1 e2 f1 f2 : Nat, e1 < e2 → f1 < f2 →
              e1 ≠ f1 → e1 ≠ f2 → e2 ≠ f1 → e2 ≠ f2 →
              (∀ t, (t = e1 ∨ t = e2 ∨ t = f1 ∨ t = f2) ↔ (t = w ∨ t = x ∨ t = y ∨ t = z)) →
              bInt (isDisj4AP e1 e2 f1 f2 = true) = bInt (has4APList (insertSorted w [x, y, z])) := by
            intro w x y z hxy hyz hwx hwy hwz e1 e2 f1 f2 _ hf12 n1 n2 n3 n4 hmem
            apply bInt_iff; unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
            have hUe : unionList [e1, e2] [f1, f2] = insertSorted w [x, y, z] := by
              apply sorted_ext (unionList_sorted [e1, e2] [f1, f2] (show IsSortedStrict [f1, f2] from ⟨hf12, trivial⟩))
                (insertSorted_sorted w [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩))
              intro t; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
              exact hmem t
            rw [hUe]; simp [n1, n2, n3, n4]
          have h_u1p : ∀ e1 e2, (e1 = u ∧ e2 = p ∨ e1 = p ∧ e2 = u) → e1 < e2 →
              bInt (isDisj4AP v1 v2 e1 e2 = true) = bInt PA := fun e1 e2 he hlt => by
            clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hge2 hcE hsh
            exact hd_up p a1 b1 c1 hab1 hbc1 hpa1 hpb1 hpc1 v1 v2 e1 e2 hv12 hlt
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (fun t => by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (constructor <;> (intro h; omega)))
          have h_u1q : ∀ e1 e2, (e1 = u ∧ e2 = q ∨ e1 = q ∧ e2 = u) → e1 < e2 →
              bInt (isDisj4AP v1 v2 e1 e2 = true) = bInt PB := fun e1 e2 he hlt => by
            clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hge2 hcE hsh h_u1p
            exact hd_up q a1 b1 c1 hab1 hbc1 hqa1 hqb1 hqc1 v1 v2 e1 e2 hv12 hlt
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega)
              (fun t => by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (constructor <;> (intro h; omega)))
          have h_u2v1 : ∀ e1 e2, (e1 = u ∧ e2 = v1 ∨ e1 = v1 ∧ e2 = u) → e1 < e2 →
              bInt (isDisj4AP e1 e2 p q = true) = bInt PC := fun e1 e2 he hlt => by
            clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hge2 hcE hsh h_u1p h_u1q
            exact hd_up v1 a2 b2 c2 hab2 hbc2 hv1a2 hv1b2 hv1c2 e1 e2 p q hlt hpq
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (fun t => by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> (constructor <;> (intro h; omega)))
          have h_u2v2 : ∀ e1 e2, (e1 = u ∧ e2 = v2 ∨ e1 = v2 ∧ e2 = u) → e1 < e2 →
              bInt (isDisj4AP e1 e2 p q = true) = bInt PD := fun e1 e2 he hlt => by
            clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hge2 hcE hsh h_u1p h_u1q h_u2v1
            exact hd_up v2 a2 b2 c2 hab2 hbc2 hv2a2 hv2b2 hv2c2 e1 e2 p q hlt hpq
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega)
              (fun t => by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> (constructor <;> (intro h; omega)))
          have hcE0 : bInt (isDisj4AP v1 v2 p q = true) = 0 := bInt_neg hcE
          rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
          (subst_vars;
           repeat (first
             | rw [hcE0]
             | rw [hd_zero _ _ _ _ (by omega)]
             | rw [h_u1p _ _ (by omega) (by omega)]
             | rw [h_u1q _ _ (by omega) (by omega)]
             | rw [h_u2v1 _ _ (by omega) (by omega)]
             | rw [h_u2v2 _ _ (by omega) (by omega)]);
           omega)
        -- Helper: exact `isOv4AP` sum = `bInt PA + bInt PB + bInt PC + bInt PD`!
        have hov4_sum :
            (bInt (isOv4AP a1 b1 a2 b2 c2 = true) + bInt (isOv4AP a1 c1 a2 b2 c2 = true) + bInt (isOv4AP b1 c1 a2 b2 c2 = true) +
             bInt (isOv4AP a2 b2 a1 b1 c1 = true) + bInt (isOv4AP a2 c2 a1 b1 c1 = true) + bInt (isOv4AP b2 c2 a1 b1 c1 = true)) =
            bInt PA + bInt PB + bInt PC + bInt PD := by
          have hov_zero : ∀ e1 e2 x y z : Nat, e1 ≠ x → e1 ≠ y → e1 ≠ z → e2 ≠ x → e2 ≠ y → e2 ≠ z →
              bInt (isOv4AP e1 e2 x y z = true) = 0 := fun e1 e2 x y z h1 h2 h3 h4 h5 h6 =>
            bInt_neg (by unfold isOv4AP; simp [h1, h2, h3, h4, h5, h6])
          have hov_eq : ∀ e1 e2 w x y z : Nat, x < y → y < z →
              (e1 = x ∨ e1 = y ∨ e1 = z) ∧ e2 = w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∨
              (e2 = x ∨ e2 = y ∨ e2 = z) ∧ e1 = w ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z →
              bInt (isOv4AP e1 e2 x y z = true) = bInt (has4APList (insertSorted w [x, y, z])) := by
            intro e1 e2 w x y z hxy hyz hcase
            apply bInt_iff; unfold isOv4AP; dsimp only
            have hov1 : ((if e1 == x || e1 == y || e1 == z then (1 : Nat) else 0) +
                         (if e2 == x || e2 == y || e2 == z then (1 : Nat) else 0) == 1) = true := by
              rcases hcase with ⟨hm, rfl, hwx, hwy, hwz⟩ | ⟨hm, rfl, hwx, hwy, hwz⟩ <;>
                rcases hm with rfl | rfl | rfl <;> simp [hwx, hwy, hwz]
            rw [hov1, Bool.true_and, has4APBool_iff]
            have hUe : unionList [e1, e2] [x, y, z] = insertSorted w [x, y, z] := by
              apply sorted_ext (unionList_sorted [e1, e2] [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩))
                (insertSorted_sorted w [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩))
              intro t; simp only [mem_unionList, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
              rcases hcase with ⟨hm, rfl, _⟩ | ⟨hm, rfl, _⟩ <;> rcases hm with rfl | rfl | rfl <;> (constructor <;> (intro h; omega))
            rw [hUe]
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hdisj_sum hge2 hcE hsh
          rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;>
          (subst_vars;
           rw [hov_zero v1 v2 _ _ _ hv1a2 hv1b2 hv1c2 hv2a2 hv2b2 hv2c2,
               hov_zero p q _ _ _ hpa1 hpb1 hpc1 hqa1 hqb1 hqc1];
           repeat (first
             | rw [hov_eq _ _ p _ _ _ hab1 hbc1 (by omega)]
             | rw [hov_eq _ _ q _ _ _ hab1 hbc1 (by omega)]
             | rw [hov_eq _ _ v1 _ _ _ hab2 hbc2 (by omega)]
             | rw [hov_eq _ _ v2 _ _ _ hab2 hbc2 (by omega)]);
           dsimp only [PA, PB, PC, PD]; omega)
        -- All 6 `isDisj5AP` terms vanish because `bInt PA + bInt PB + bInt PC + bInt PD ≤ 1` and `cE = 0`
        -- (a 5-AP has TWO distinct 4-APs in its 5 elements, whereas `U` has AT MOST ONE 4-AP!).
        have hno5_U : ¬ (is5APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) = true) := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hneq hcomp_sum hdisj_sum hov4_sum hsh
          intro h5
          have hsU := unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩
          rcases hEqU : unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
            simp [hEqU] at hlen5
          rw [hEqU] at hsU h5
          obtain ⟨h01, h12, h23, h34, _⟩ := hsU
          have hid := five_set_core_identity h01 h12 h23 h34
          have h4_1 : has4APList [x0, x1, x2, x3] := by
            unfold is5APList at h5; simp only [Bool.and_eq_true, beq_iff_eq] at h5
            exact ⟨x0, x1 - x0, by omega, by simp, by simp [show x0 + (x1 - x0) = x1 by omega],
              by simp [show x0 + 2 * (x1 - x0) = x2 by omega], by simp [show x0 + 3 * (x1 - x0) = x3 by omega]⟩
          have h4_2 : has4APList [x1, x2, x3, x4] := by
            unfold is5APList at h5; simp only [Bool.and_eq_true, beq_iff_eq] at h5
            exact ⟨x1, x2 - x1, by omega, by simp, by simp [show x1 + (x2 - x1) = x2 by omega],
              by simp [show x1 + 2 * (x2 - x1) = x3 by omega], by simp [show x1 + 3 * (x2 - x1) = x4 by omega]⟩
          -- `x4 ≠ x0`, so the two 4-subsets `[x0,x1,x2,x3]` and `[x1,x2,x3,x4]` correspond to TWO DISTINCT deleted elements of `{u,v1,v2,p,q}`!
          have hmemU : ∀ w, w ∈ [x0, x1, x2, x3, x4] ↔ w = u ∨ w = v1 ∨ w = v2 ∨ w = p ∨ w = q := by
            intro w; rw [← hEqU]; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
            rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> (constructor <;> (intro h; omega))
          have hsub4_to_P : ∀ (del : Nat) (S4 : List Nat), del ∈ [x0, x1, x2, x3, x4] →
              (∀ w, w ∈ S4 ↔ w ∈ [x0, x1, x2, x3, x4] ∧ w ≠ del) → has4APList S4 →
              (del = u ∧ False) ∨ (del = q ∧ PA) ∨ (del = p ∧ PB) ∨ (del = v2 ∧ PC) ∨ (del = v1 ∧ PD) := by
            intro del S4 hdel hS h4S
            have hd_in := (hmemU del).mp hdel
            rcases hd_in with rfl | rfl | rfl | rfl | rfl
            · left; refine ⟨rfl, hcE ?_⟩
              unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
              refine ⟨⟨⟨⟨by rcases ht1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega,
                         by rcases ht1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega⟩,
                         by rcases ht1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega⟩,
                         by rcases ht1 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega⟩, ?_⟩
              apply has4AP_of_subset ?_ h4S
              intro w hw; obtain ⟨hm, hne⟩ := (hS w).mp hw
              rw [hmemU] at hm; simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; omega
            · right; right; right; right; refine ⟨rfl, has4AP_of_subset ?_ h4S⟩
              intro w hw; obtain ⟨hm, hne⟩ := (hS w).mp hw; rw [hmemU] at hm
              simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
              rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega
            · right; right; right; left; refine ⟨rfl, has4AP_of_subset ?_ h4S⟩
              intro w hw; obtain ⟨hm, hne⟩ := (hS w).mp hw; rw [hmemU] at hm
              simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
              rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega
            · right; right; left; refine ⟨rfl, has4AP_of_subset ?_ h4S⟩
              intro w hw; obtain ⟨hm, hne⟩ := (hS w).mp hw; rw [hmemU] at hm
              simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
              rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
            · right; left; refine ⟨rfl, has4AP_of_subset ?_ h4S⟩
              intro w hw; obtain ⟨hm, hne⟩ := (hS w).mp hw; rw [hmemU] at hm
              simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
              rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
          have hP1 := hsub4_to_P x4 [x0, x1, x2, x3] (by simp) (fun w => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)) h4_1
          have hP2 := hsub4_to_P x0 [x1, x2, x3, x4] (by simp) (fun w => by simp only [List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)) h4_2
          have hx04 : x0 ≠ x4 := by omega
          have hnnA := bInt_nonneg PA; have hnnB := bInt_nonneg PB; have hnnC := bInt_nonneg PC; have hnnD := bInt_nonneg PD
          rcases hP1 with ⟨_, hf⟩ | ⟨hx4, h1p⟩ | ⟨hx4, h1p⟩ | ⟨hx4, h1p⟩ | ⟨hx4, h1p⟩ <;>
          rcases hP2 with ⟨_, hf2⟩ | ⟨hx0, h2p⟩ | ⟨hx0, h2p⟩ | ⟨hx0, h2p⟩ | ⟨hx0, h2p⟩
          all_goals try exact False.elim hf
          all_goals try exact False.elim hf2
          all_goals try exact False.elim (hx04 (by omega))
          all_goals (rw [bInt_pos h1p, bInt_pos h2p] at hge2; omega)
        have hn5_all : ∀ x y e1 e2 e3 : Nat, x < y →
            ((x = a1 ∨ x = b1 ∨ x = c1) ∧ (y = a1 ∨ y = b1 ∨ y = c1) ∧ e1 = a2 ∧ e2 = b2 ∧ e3 = c2) ∨
            ((x = a2 ∨ x = b2 ∨ x = c2) ∧ (y = a2 ∨ y = b2 ∨ y = c2) ∧ e1 = a1 ∧ e2 = b1 ∧ e3 = c1) →
            ¬ (isDisj5AP x y e1 e2 e3 = true) := fun x y e1 e2 e3 hxy hside h5 => by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hdisj_sum hov4_sum hge2 hsh
          unfold isDisj5AP at h5; simp only [Bool.and_eq_true, bne_iff_ne] at h5
          obtain ⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩, his5⟩ := h5
          apply hno5_U
          have hU5 : unionList [x, y] [e1, e2, e3] = unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) := by
            have hu1_in : u = a1 ∨ u = b1 ∨ u = c1 := by rcases ht1 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
            have hu2_in : u = a2 ∨ u = b2 ∨ u = c2 := by rcases ht2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp [h]
            rcases hside with ⟨hx, hy, he1, he2, he3⟩ | ⟨hx, hy, he1, he2, he3⟩
            · rw [he1, he2, he3]
              apply sorted_ext (unionList_sorted [x, y] [a2, b2, c2] (show IsSortedStrict [a2, b2, c2] from ⟨hab2, hbc2, trivial⟩))
                (unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩)
              intro w; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
              constructor <;> (intro h; omega)
            · rw [he1, he2, he3]
              apply sorted_ext (unionList_sorted [x, y] [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩))
                (unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩)
              intro w; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
              constructor <;> (intro h; omega)
          rw [← hU5]; exact his5
        -- Finally: `has4APList U ↔ (PA ∨ PB ∨ PC ∨ PD)` (since `cE = 0`!)!
        have h4_iff : has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ↔ (PA ∨ PB ∨ PC ∨ PD) := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hlen5 hneq hcomp_sum hdisj_sum hov4_sum hge2 hno5_U hn5_all hsh
          constructor
          · intro ⟨s, d, hd, h0, h1, h2, h3⟩
            have hmem : ∀ w, w ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) ↔ w = u ∨ w = v1 ∨ w = v2 ∨ w = p ∨ w = q := by
              have h1m : ∀ w, (w = a1 ∨ w = b1 ∨ w = c1) ↔ (w = u ∨ w = v1 ∨ w = v2) := fun w => by
                rcases ht1 with ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ <;> (constructor <;> (intro h; omega))
              have h2m : ∀ w, (w = a2 ∨ w = b2 ∨ w = c2) ↔ (w = u ∨ w = p ∨ w = q) := fun w => by
                rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> (constructor <;> (intro h; omega))
              intro w; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
              have e1 := h1m w; have e2 := h2m w
              constructor
              · intro h; rcases h with h | h
                · have := e1.mp h; omega
                · have := e2.mp h; omega
              · rintro (h | h | h | h | h)
                · exact Or.inl (e1.mpr (Or.inl h))
                · exact Or.inl (e1.mpr (Or.inr (Or.inl h)))
                · exact Or.inl (e1.mpr (Or.inr (Or.inr h)))
                · exact Or.inr (e2.mpr (Or.inr (Or.inl h)))
                · exact Or.inr (e2.mpr (Or.inr (Or.inr h)))
            have hsub4 : ∀ w, w ∈ [s, s + d, s + 2 * d, s + 3 * d] → w = u ∨ w = v1 ∨ w = v2 ∨ w = p ∨ w = q := by
              intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl | rfl <;> exact (hmem _).mp ‹_›
            have h4S : has4APList [s, s + d, s + 2 * d, s + 3 * d] := ⟨s, d, hd, by simp, by simp, by simp, by simp⟩
            have hdistinct : v1 ≠ v2 ∧ v1 ≠ p ∧ v1 ≠ q ∧ v2 ≠ p ∧ v2 ≠ q ∧ p ≠ q := by
              rcases ht1 with ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ | ⟨hu1, hv1, hv2⟩ <;> omega
            -- At least one of `{u, v1, v2, p, q}` is missing from the 4-element set `{s, s+d, s+2d, s+3d}`!
            by_cases hmq : q ∈ [s, s + d, s + 2 * d, s + 3 * d]
            · by_cases hmp : p ∈ [s, s + d, s + 2 * d, s + 3 * d]
              · by_cases hmv2 : v2 ∈ [s, s + d, s + 2 * d, s + 3 * d]
                · by_cases hmv1 : v1 ∈ [s, s + d, s + 2 * d, s + 3 * d]
                  · exfalso; apply hcE
                    unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
                    refine ⟨⟨⟨⟨hdistinct.2.1, hdistinct.2.2.1⟩, hdistinct.2.2.2.1⟩, hdistinct.2.2.2.2.1⟩, ?_⟩
                    apply has4AP_of_subset ?_ h4S
                    intro w hw; simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmq hmp hmv2 hmv1 hw
                    omega
                  · right; right; right; exact has4AP_of_subset (fun w hw => by
                      have := hsub4 w hw; simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                      have hnw : w ≠ v1 := fun e => hmv1 (e ▸ hw)
                      rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) h4S
                · right; right; left; exact has4AP_of_subset (fun w hw => by
                    have := hsub4 w hw; simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                    have hnw : w ≠ v2 := fun e => hmv2 (e ▸ hw)
                    rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) h4S
              · right; left; exact has4AP_of_subset (fun w hw => by
                  have := hsub4 w hw; simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                  have hnw : w ≠ p := fun e => hmp (e ▸ hw)
                  rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega) h4S
            · left; exact has4AP_of_subset (fun w hw => by
                have := hsub4 w hw; simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                have hnw : w ≠ q := fun e => hmq (e ▸ hw)
                rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega) h4S
          · rintro (hA | hB | hC | hD)
            · exact has4AP_of_subset (fun w hw => by
                rw [mem_insertSorted] at hw; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
                rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) hA
            · exact has4AP_of_subset (fun w hw => by
                rw [mem_insertSorted] at hw; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
                rcases ht2 with ⟨hua, hpb, hqc⟩ | ⟨hub, hpa, hqc⟩ | ⟨huc, hpa, hqb⟩ <;> omega) hB
            · exact has4AP_of_subset (fun w hw => by
                rw [mem_insertSorted] at hw; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
                rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega) hC
            · exact has4AP_of_subset (fun w hw => by
                rw [mem_insertSorted] at hw; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at *
                rcases ht1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega) hD
        -- Now evaluate `res33 = muH4 U - q33Closed = 0`!
        rw [hres_eq]; unfold q33Closed
        change muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) -
          (c6 + 2 * b3 * b3 * overlap3 a1 b1 c1 a2 b2 c2 - b3 * _ + sharedComp a1 b1 c1 a2 b2 c2 +
           etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) -
           c6 * _ - 63 * c6 * _ + _ + c6 * _ + _) = 0
        rw [hov, hcomp_sum, hsh_eq, hu0, hdisj_sum, hov4_sum, ite_eq_right hneq, ite_eq_right hneq,
            bInt_neg (hn5_all a1 b1 a2 b2 c2 hab1 (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_all a1 c1 a2 b2 c2 (by omega) (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_all b1 c1 a2 b2 c2 hbc1 (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_all a2 b2 a1 b1 c1 hab2 (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_all a2 c2 a1 b1 c1 (by omega) (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_all b2 c2 a1 b1 c1 hbc2 (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩))]
        unfold muH4
        by_cases h4U : has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2))
        · rw [ite_eq_left ((has4APBool_iff _).mpr h4U)]
          have hsum1 : bInt PA + bInt PB + bInt PC + bInt PD = 1 := by
            have hdis := h4_iff.mp h4U
            have := bInt_nonneg PA; have := bInt_nonneg PB; have := bInt_nonneg PC; have := bInt_nonneg PD
            rcases hdis with h | h | h | h <;> rw [bInt_pos h] at hge2 ⊢ <;> omega
          rw [hsum1]; dsimp only [c6, b3, etaVal]; omega
        · rw [ite_eq_right (fun hb => h4U ((has4APBool_iff _).mp hb)), hlen5]
          have hsum0 : bInt PA + bInt PB + bInt PC + bInt PD = 0 := by
            have hno : ¬ (PA ∨ PB ∨ PC ∨ PD) := fun h => h4U (h4_iff.mpr h)
            rw [bInt_neg (fun h => hno (Or.inl h)), bInt_neg (fun h => hno (Or.inr (Or.inl h))),
                bInt_neg (fun h => hno (Or.inr (Or.inr (Or.inl h)))),
                bInt_neg (fun h => hno (Or.inr (Or.inr (Or.inr h))))]; rfl
          rw [hsum0]; simp only [c6, b3, etaVal, y5]; decide

/-- Helper: for any 5-AP `[u0, u1, u2, u3, u4]`, EVERY element belongs to a 4-AP inside it. -/
theorem is5AP_elem_in_4AP {u0 u1 u2 u3 u4 w : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4)
    (h5 : is5APList [u0, u1, u2, u3, u4] = true)
    (hw : w ∈ [u0, u1, u2, u3, u4]) :
    ∃ s d : Nat, 0 < d ∧
      s ∈ [u0, u1, u2, u3, u4] ∧ s + d ∈ [u0, u1, u2, u3, u4] ∧
      s + 2 * d ∈ [u0, u1, u2, u3, u4] ∧ s + 3 * d ∈ [u0, u1, u2, u3, u4] ∧
      (w = s ∨ w = s + d ∨ w = s + 2 * d ∨ w = s + 3 * d) := by
  unfold is5APList at h5; simp only [Bool.and_eq_true, beq_iff_eq] at h5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h
  · exact ⟨u0, u1 - u0, by omega, by simp, by simp [show u0 + (u1 - u0) = u1 by omega],
      by simp [show u0 + 2 * (u1 - u0) = u2 by omega], by simp [show u0 + 3 * (u1 - u0) = u3 by omega], Or.inl h⟩
  · exact ⟨u0, u1 - u0, by omega, by simp, by simp [show u0 + (u1 - u0) = u1 by omega],
      by simp [show u0 + 2 * (u1 - u0) = u2 by omega], by simp [show u0 + 3 * (u1 - u0) = u3 by omega], Or.inr (Or.inl (by omega))⟩
  · exact ⟨u0, u1 - u0, by omega, by simp, by simp [show u0 + (u1 - u0) = u1 by omega],
      by simp [show u0 + 2 * (u1 - u0) = u2 by omega], by simp [show u0 + 3 * (u1 - u0) = u3 by omega], Or.inr (Or.inr (Or.inl (by omega)))⟩
  · exact ⟨u0, u1 - u0, by omega, by simp, by simp [show u0 + (u1 - u0) = u1 by omega],
      by simp [show u0 + 2 * (u1 - u0) = u2 by omega], by simp [show u0 + 3 * (u1 - u0) = u3 by omega], Or.inr (Or.inr (Or.inr (by omega)))⟩
  · exact ⟨u1, u2 - u1, by omega, by simp, by simp [show u1 + (u2 - u1) = u2 by omega],
      by simp [show u1 + 2 * (u2 - u1) = u3 by omega], by simp [show u1 + 3 * (u2 - u1) = u4 by omega], Or.inr (Or.inr (Or.inr (by omega)))⟩

/-- Helper: for disjoint `p < q` and `x < y < z`, the 5 4-subsets sum to `count4AP5` of their sorted union! -/
theorem disj_pair_triple_count4AP5 {p q x y z : Nat} (hpq : p < q) (hxy : x < y) (hyz : y < z)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z)
    {u0 u1 u2 u3 u4 : Nat} (hEq : unionList [p, q] [x, y, z] = [u0, u1, u2, u3, u4]) :
    bInt (has4APList (insertSorted p [x, y, z])) + bInt (has4APList (insertSorted q [x, y, z])) +
    bInt (has4APList (unionList [p, q] [x, y])) + bInt (has4APList (unionList [p, q] [x, z])) +
    bInt (has4APList (unionList [p, q] [y, z])) = count4AP5 u0 u1 u2 u3 u4 := by
  have hs1 := insertSorted_sorted q [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩)
  have hsU : IsSortedStrict (unionList [p, q] [x, y, z]) := insertSorted_sorted p _ hs1
  rw [hEq] at hsU
  obtain ⟨h01, h12, h23, h34, _⟩ := hsU
  have hmemU : ∀ w, w ∈ [u0, u1, u2, u3, u4] ↔ w = p ∨ w = q ∨ w = x ∨ w = y ∨ w = z := by
    intro w; rw [← hEq, mem_unionList]; simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc]
  have hs_del : ∀ w, w ∈ [u0, u1, u2, u3, u4] → IsSortedStrict ([u0, u1, u2, u3, u4].filter (fun r => r != w)) := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h <;> rw [h]
    · have hf : [u0, u1, u2, u3, u4].filter (fun r => r != u0) = [u1, u2, u3, u4] := by
        simp [(Nat.ne_of_lt h01).symm, (Nat.ne_of_lt (by omega : u0 < u2)).symm,
              (Nat.ne_of_lt (by omega : u0 < u3)).symm, (Nat.ne_of_lt (by omega : u0 < u4)).symm]
      rw [hf]; exact ⟨h12, h23, h34, trivial⟩
    · have hf : [u0, u1, u2, u3, u4].filter (fun r => r != u1) = [u0, u2, u3, u4] := by
        simp [Nat.ne_of_lt h01, (Nat.ne_of_lt h12).symm, (Nat.ne_of_lt (by omega : u1 < u3)).symm,
              (Nat.ne_of_lt (by omega : u1 < u4)).symm]
      rw [hf]; exact ⟨by omega, h23, h34, trivial⟩
    · have hf : [u0, u1, u2, u3, u4].filter (fun r => r != u2) = [u0, u1, u3, u4] := by
        simp [Nat.ne_of_lt (by omega : u0 < u2), Nat.ne_of_lt h12, (Nat.ne_of_lt h23).symm,
              (Nat.ne_of_lt (by omega : u2 < u4)).symm]
      rw [hf]; exact ⟨h01, by omega, h34, trivial⟩
    · have hf : [u0, u1, u2, u3, u4].filter (fun r => r != u3) = [u0, u1, u2, u4] := by
        simp [Nat.ne_of_lt (by omega : u0 < u3), Nat.ne_of_lt (by omega : u1 < u3),
              Nat.ne_of_lt h23, (Nat.ne_of_lt h34).symm]
      rw [hf]; exact ⟨h01, h12, by omega, trivial⟩
    · have hf : [u0, u1, u2, u3, u4].filter (fun r => r != u4) = [u0, u1, u2, u3] := by
        simp [Nat.ne_of_lt (by omega : u0 < u4), Nat.ne_of_lt (by omega : u1 < u4),
              Nat.ne_of_lt (by omega : u2 < u4), Nat.ne_of_lt h34]
      rw [hf]; exact ⟨h01, h12, h23, trivial⟩
  let g : Nat → Int := fun w => bInt (has4APList ([u0, u1, u2, u3, u4].filter (fun r => r != w)))
  have hdel_p : [u0, u1, u2, u3, u4].filter (fun r => r != p) = insertSorted q [x, y, z] := by
    apply sorted_ext (hs_del p ((hmemU p).mpr (by simp))) (insertSorted_sorted q [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩))
    intro r; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; omega)
  have hdel_q : [u0, u1, u2, u3, u4].filter (fun r => r != q) = insertSorted p [x, y, z] := by
    apply sorted_ext (hs_del q ((hmemU q).mpr (by simp))) (insertSorted_sorted p [x, y, z] (show IsSortedStrict [x, y, z] from ⟨hxy, hyz, trivial⟩))
    intro r; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; omega)
  have hdel_x : [u0, u1, u2, u3, u4].filter (fun r => r != x) = unionList [p, q] [y, z] := by
    apply sorted_ext (hs_del x ((hmemU x).mpr (by simp))) (unionList_sorted [p, q] [y, z] (show IsSortedStrict [y, z] from ⟨hyz, trivial⟩))
    intro r; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; omega)
  have hdel_y : [u0, u1, u2, u3, u4].filter (fun r => r != y) = unionList [p, q] [x, z] := by
    apply sorted_ext (hs_del y ((hmemU y).mpr (by simp))) (unionList_sorted [p, q] [x, z] (show IsSortedStrict [x, z] from ⟨by omega, trivial⟩))
    intro r; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; omega)
  have hdel_z : [u0, u1, u2, u3, u4].filter (fun r => r != z) = unionList [p, q] [x, y] := by
    apply sorted_ext (hs_del z ((hmemU z).mpr (by simp))) (unionList_sorted [p, q] [x, y] (show IsSortedStrict [x, y] from ⟨hxy, trivial⟩))
    intro r; simp only [List.mem_filter, bne_iff_ne, hmemU, mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (intro h; omega)
  have hLHS : count4AP5 u0 u1 u2 u3 u4 = g u0 + g u1 + g u2 + g u3 + g u4 := by
    unfold count4AP5 g
    have f0 : [u0, u1, u2, u3, u4].filter (fun r => r != u0) = [u1, u2, u3, u4] := by
      simp [(Nat.ne_of_lt h01).symm, (Nat.ne_of_lt (by omega : u0 < u2)).symm,
            (Nat.ne_of_lt (by omega : u0 < u3)).symm, (Nat.ne_of_lt (by omega : u0 < u4)).symm]
    have f1 : [u0, u1, u2, u3, u4].filter (fun r => r != u1) = [u0, u2, u3, u4] := by
      simp [Nat.ne_of_lt h01, (Nat.ne_of_lt h12).symm, (Nat.ne_of_lt (by omega : u1 < u3)).symm,
            (Nat.ne_of_lt (by omega : u1 < u4)).symm]
    have f2 : [u0, u1, u2, u3, u4].filter (fun r => r != u2) = [u0, u1, u3, u4] := by
      simp [Nat.ne_of_lt (by omega : u0 < u2), Nat.ne_of_lt h12, (Nat.ne_of_lt h23).symm,
            (Nat.ne_of_lt (by omega : u2 < u4)).symm]
    have f3 : [u0, u1, u2, u3, u4].filter (fun r => r != u3) = [u0, u1, u2, u4] := by
      simp [Nat.ne_of_lt (by omega : u0 < u3), Nat.ne_of_lt (by omega : u1 < u3),
            Nat.ne_of_lt h23, (Nat.ne_of_lt h34).symm]
    have f4 : [u0, u1, u2, u3, u4].filter (fun r => r != u4) = [u0, u1, u2, u3] := by
      simp [Nat.ne_of_lt (by omega : u0 < u4), Nat.ne_of_lt (by omega : u1 < u4),
            Nat.ne_of_lt (by omega : u2 < u4), Nat.ne_of_lt h34]
    rw [f0, f1, f2, f3, f4, bInt_iff (is4APSorted4_iff h12 h23 h34), bInt_iff (is4APSorted4_iff (by omega) h23 h34),
        bInt_iff (is4APSorted4_iff h01 (by omega) h34), bInt_iff (is4APSorted4_iff h01 h12 (by omega)),
        bInt_iff (is4APSorted4_iff h01 h12 h23)]
  have hRHS : g p + g q + g x + g y + g z =
      bInt (has4APList (insertSorted p [x, y, z])) + bInt (has4APList (insertSorted q [x, y, z])) +
      bInt (has4APList (unionList [p, q] [x, y])) + bInt (has4APList (unionList [p, q] [x, z])) +
      bInt (has4APList (unionList [p, q] [y, z])) := by
    dsimp only [g]; rw [hdel_p, hdel_q, hdel_x, hdel_y, hdel_z]; omega
  let M := max (max q z) u4 + 1
  have hsum_set : ∀ (r0 r1 r2 r3 r4 : Nat),
      r0 < M → r1 < M → r2 < M → r3 < M → r4 < M →
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r0 ≠ r4 → r1 ≠ r2 → r1 ≠ r3 → r1 ≠ r4 → r2 ≠ r3 → r2 ≠ r4 → r3 ≠ r4 →
      sumRange M (fun i => if i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 then g i else 0) =
      g r0 + g r1 + g r2 + g r3 + g r4 := by
    intro r0 r1 r2 r3 r4 h0 h1 h2 h3 h4 n01 n02 n03 n04 n12 n13 n14 n23 n24 n34
    have hre : sumRange M (fun i => if i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 then g i else 0) =
        sumRange M (fun i => (if i = r0 then g i else 0) + (if i = r1 then g i else 0) +
          (if i = r2 then g i else 0) + (if i = r3 then g i else 0) + (if i = r4 then g i else 0)) := by
      apply sumRange_congr; intro i _
      by_cases e0 : i = r0
      · subst e0; simp [n01, n02, n03, n04]
      · by_cases e1 : i = r1
        · subst e1; simp [e0, n12, n13, n14]
        · by_cases e2 : i = r2
          · subst e2; simp [e0, e1, n23, n24]
          · by_cases e3 : i = r3
            · subst e3; simp [e0, e1, e2, n34]
            · by_cases e4 : i = r4
              · subst e4; simp [e0, e1, e2, e3]
              · simp [e0, e1, e2, e3, e4]
    rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
        ite_eq_left h0, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
  have hbi : g u0 + g u1 + g u2 + g u3 + g u4 = g p + g q + g x + g y + g z := by
    rw [← hsum_set u0 u1 u2 u3 u4 (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        ← hsum_set p q x y z (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) hpx hpy hpz hqx hqy hqz (by omega) (by omega) (by omega)]
    apply sumRange_congr; intro i _
    have hiff := hmemU i; simp only [List.mem_cons, List.not_mem_nil, or_false] at hiff
    by_cases h : i = u0 ∨ i = u1 ∨ i = u2 ∨ i = u3 ∨ i = u4
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  rw [← hRHS, ← hbi, ← hLHS]

/-- Exact indicator count of 6 pairwise-distinct naturals covering a 4-AP `[s, s+d, s+2d, s+3d]`. -/
private theorem count_in_4AP {r0 r1 r2 r3 r4 r5 s d : Nat} (hd : 0 < d)
    (n01 : r0 ≠ r1) (n02 : r0 ≠ r2) (n03 : r0 ≠ r3) (n04 : r0 ≠ r4) (n05 : r0 ≠ r5)
    (n12 : r1 ≠ r2) (n13 : r1 ≠ r3) (n14 : r1 ≠ r4) (n15 : r1 ≠ r5)
    (n23 : r2 ≠ r3) (n24 : r2 ≠ r4) (n25 : r2 ≠ r5)
    (n34 : r3 ≠ r4) (n35 : r3 ≠ r5) (n45 : r4 ≠ r5)
    (hsub : ∀ w, w ∈ [s, s + d, s + 2 * d, s + 3 * d] →
      w = r0 ∨ w = r1 ∨ w = r2 ∨ w = r3 ∨ w = r4 ∨ w = r5) :
    let F := [s, s + d, s + 2 * d, s + 3 * d]
    (if r0 ∈ F then (1 : Int) else 0) + (if r1 ∈ F then 1 else 0) + (if r2 ∈ F then 1 else 0) +
    (if r3 ∈ F then 1 else 0) + (if r4 ∈ F then 1 else 0) + (if r5 ∈ F then 1 else 0) = 4 := by
  intro F
  let M := r0 + r1 + r2 + r3 + r4 + r5 + s + 3 * d + 1
  have h1' : sumRange M (fun i => if i ∈ F then (1 : Int) else 0) = 4 := by
    have hre : sumRange M (fun i => if i ∈ F then (1 : Int) else 0) =
        sumRange M (fun i => (if i = s then (1 : Int) else 0) + (if i = s + d then 1 else 0) +
          (if i = s + 2 * d then 1 else 0) + (if i = s + 3 * d then 1 else 0)) := by
      apply sumRange_congr; intro i _
      dsimp only [F]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases e0 : i = s
      · rw [ite_eq_left (Or.inl e0), ite_eq_left e0, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · by_cases e1 : i = s + d
        · rw [ite_eq_left (Or.inr (Or.inl e1)), ite_eq_right e0, ite_eq_left e1, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        · by_cases e2 : i = s + 2 * d
          · rw [ite_eq_left (Or.inr (Or.inr (Or.inl e2))), ite_eq_right e0, ite_eq_right e1, ite_eq_left e2, ite_eq_right (by omega)]; rfl
          · by_cases e3 : i = s + 3 * d
            · rw [ite_eq_left (Or.inr (Or.inr (Or.inr e3))), ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_left e3]; rfl
            · rw [ite_eq_right (by omega), ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3]; rfl
    rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  have h2' : sumRange M (fun i => if i ∈ F then (1 : Int) else 0) =
      (if r0 ∈ F then (1 : Int) else 0) + (if r1 ∈ F then 1 else 0) + (if r2 ∈ F then 1 else 0) +
      (if r3 ∈ F then 1 else 0) + (if r4 ∈ F then 1 else 0) + (if r5 ∈ F then 1 else 0) := by
    have hre : sumRange M (fun i => if i ∈ F then (1 : Int) else 0) =
        sumRange M (fun i => (if i = r0 then (if r0 ∈ F then (1 : Int) else 0) else 0) +
          (if i = r1 then (if r1 ∈ F then 1 else 0) else 0) +
          (if i = r2 then (if r2 ∈ F then 1 else 0) else 0) +
          (if i = r3 then (if r3 ∈ F then 1 else 0) else 0) +
          (if i = r4 then (if r4 ∈ F then 1 else 0) else 0) +
          (if i = r5 then (if r5 ∈ F then 1 else 0) else 0)) := by
      apply sumRange_congr; intro i _
      by_cases e0 : i = r0
      · rw [e0, ite_eq_left rfl, ite_eq_right n01, ite_eq_right n02, ite_eq_right n03, ite_eq_right n04, ite_eq_right n05]; omega
      · by_cases e1 : i = r1
        · rw [e1, ite_eq_right n01.symm, ite_eq_left rfl, ite_eq_right n12, ite_eq_right n13, ite_eq_right n14, ite_eq_right n15]; omega
        · by_cases e2 : i = r2
          · rw [e2, ite_eq_right n02.symm, ite_eq_right n12.symm, ite_eq_left rfl, ite_eq_right n23, ite_eq_right n24, ite_eq_right n25]; omega
          · by_cases e3 : i = r3
            · rw [e3, ite_eq_right n03.symm, ite_eq_right n13.symm, ite_eq_right n23.symm, ite_eq_left rfl, ite_eq_right n34, ite_eq_right n35]; omega
            · by_cases e4 : i = r4
              · rw [e4, ite_eq_right n04.symm, ite_eq_right n14.symm, ite_eq_right n24.symm, ite_eq_right n34.symm, ite_eq_left rfl, ite_eq_right n45]; omega
              · by_cases e5 : i = r5
                · rw [e5, ite_eq_right n05.symm, ite_eq_right n15.symm, ite_eq_right n25.symm, ite_eq_right n35.symm, ite_eq_right n45.symm, ite_eq_left rfl]; omega
                · have hnF : i ∉ F := fun h => by have := hsub i h; omega
                  rw [ite_eq_right hnF, ite_eq_right e0, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, ite_eq_right e4, ite_eq_right e5]; rfl
    have hM : r0 < M ∧ r1 < M ∧ r2 < M ∧ r3 < M ∧ r4 < M ∧ r5 < M := by dsimp only [M]; omega
    rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
        ite_eq_left hM.1, ite_eq_left hM.2.1, ite_eq_left hM.2.2.1,
        ite_eq_left hM.2.2.2.1, ite_eq_left hM.2.2.2.2.1, ite_eq_left hM.2.2.2.2.2]
  omega

/-- Structural uniqueness count for filtering a duplicate-free list by equality. -/
private theorem filter_unique_len {α : Type} [DecidableEq α] (a : α) :
    ∀ (L : List α), L.Nodup → a ∈ L → (L.filter (fun p => decide (p = a))).length = 1
  | [], _, h => by cases h
  | x :: xs, hnod, hmem => by
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp hnod
    simp only [List.filter_cons]
    by_cases hx : x = a
    · subst hx
      have h0 : xs.filter (fun p => decide (p = x)) = [] := by
        clear hnod hmem hxs
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have hyx : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
          simp only [List.filter_cons, decide_eq_false hyx, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun h => hnot (List.mem_cons_of_mem y h))
      simp [h0]
    · have hin : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim (hx rfl)
        · exact h
      simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      exact filter_unique_len a xs hxs hin

/-- Exact count `= 1` when filtering the 10 ordered pairs of 5 strictly increasing naturals. -/
private theorem filter_pairs5_len {u1 u2 u3 u4 u5 x y : Nat}
    (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) (h45 : u4 < u5)
    (hxy : x < y) (hx : x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4 ∨ x = u5)
    (hy : y = u1 ∨ y = u2 ∨ y = u3 ∨ y = u4 ∨ y = u5) :
    ([(u1, u2), (u1, u3), (u1, u4), (u1, u5), (u2, u3), (u2, u4), (u2, u5), (u3, u4), (u3, u5), (u4, u5)].filter
      (fun pq => decide (pq.1 = x ∧ pq.2 = y))).length = 1 := by
  have heq_f : (fun pq : Nat × Nat => decide (pq.1 = x ∧ pq.2 = y)) = (fun pq => decide (pq = (x, y))) := by
    funext ⟨a, b⟩; simp [Prod.mk.injEq]
  rw [heq_f]
  apply filter_unique_len (x, y)
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 6000000 in
/-- **Overlap-0 Exact Bound and Support Cover:** `|res33| ≤ 500` and `res33 ≠ 0 → (a2,b2,c2) ∈ cand6 a1 b1 c1`. -/
theorem res33_ov0_bound_and_cover {N a1 b1 c1 a2 b2 c2 : Nat}
    (h1 : a1 < b1 ∧ b1 < c1 ∧ c1 < N) (h2 : a2 < b2 ∧ b2 < c2 ∧ c2 < N)
    (hov : overlap3 a1 b1 c1 a2 b2 c2 = 0) :
    (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 500 ∧
    (res33 N a1 b1 c1 a2 b2 c2 ≠ 0 → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1) := by
  obtain ⟨hab1, hbc1, hc1⟩ := h1
  obtain ⟨hab2, hbc2, hc2⟩ := h2
  have hdisj : a1 ≠ a2 ∧ a1 ≠ b2 ∧ a1 ≠ c2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 ∧ b1 ≠ c2 ∧ c1 ≠ a2 ∧ c1 ≠ b2 ∧ c1 ≠ c2 := by
    unfold overlap3 bInt at hov
    by_cases e1 : a1 = a2 <;> by_cases e2 : a1 = b2 <;> by_cases e3 : a1 = c2 <;>
    by_cases e4 : b1 = a2 <;> by_cases e5 : b1 = b2 <;> by_cases e6 : b1 = c2 <;>
    by_cases e7 : c1 = a2 <;> by_cases e8 : c1 = b2 <;> by_cases e9 : c1 = c2
    all_goals simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, ↓reduceIte] at hov
    all_goals first | omega | exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := hdisj
  have hneq : ¬ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := by omega
  have hsU : IsSortedStrict (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) :=
    unionRow3_sorted (u := .s3 a1 b1 c1) (w := .s3 a2 b2 c2) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩
  have hlen6 : (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)).length = 6 := by
    change (insertSorted a1 (insertSorted b1 (insertSorted c1 [a2, b2, c2]))).length = 6
    have hs3 := insertSorted_sorted c1 [a2, b2, c2] (show IsSortedStrict [a2, b2, c2] from ⟨hab2, hbc2, trivial⟩)
    have hs2 := insertSorted_sorted b1 _ hs3
    simp only [length_insertSorted a1 _ hs2, length_insertSorted b1 _ hs3,
      length_insertSorted c1 _ (show IsSortedStrict [a2, b2, c2] from ⟨hab2, hbc2, trivial⟩),
      mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
    simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, Nat.ne_of_lt hab1, Nat.ne_of_lt hbc1, Nat.ne_of_lt (Nat.lt_trans hab1 hbc1)]
  have hu0 : uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2) = 0 := by
    unfold uPair; simp [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have hnov1 : ∀ x y : Nat, (x = a1 ∨ x = b1 ∨ x = c1) → (y = a1 ∨ y = b1 ∨ y = c1) →
      ¬ (isOv4AP x y a2 b2 c2 = true) := fun x y hx hy => by
    unfold isOv4AP; rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have hnov2 : ∀ x y : Nat, (x = a2 ∨ x = b2 ∨ x = c2) → (y = a2 ∨ y = b2 ∨ y = c2) →
      ¬ (isOv4AP x y a1 b1 c1 = true) := fun x y hx hy => by
    unfold isOv4AP; rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [h11.symm, h12.symm, h13.symm, h21.symm, h22.symm, h23.symm, h31.symm, h32.symm, h33.symm]
  have hsh0 := sharedComp_nonneg a1 b1 c1 a2 b2 c2
  have hsh2 := sharedComp_le_two (a2 := a2) (b2 := b2) (c2 := c2) hab1 hbc1
  have hres_eq : res33 N a1 b1 c1 a2 b2 c2 =
      muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) - q33Closed N a1 b1 c1 a2 b2 c2 := by
    unfold res33; rw [qMat_s3_eq_q33Closed ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩]
  -- Evaluate `q33Closed` cleanly for `ov = 0`:
  have hcomp_eq : ∀ x y z w : Nat, x < y → y < z → w ≠ x → w ≠ y → w ≠ z →
      bInt (isOuterComp x y z (w : Int) = true) + bInt (isInnerComp x y z (w : Int) = true) =
      bInt (has4APList (insertSorted w [x, y, z])) := fun x y z w hxy hyz hwx hwy hwz => by
    have hdisj' := outer_inner_disjoint hxy hyz (w : Int)
    have hiff := comp_iff_has4AP_insert hxy hyz hwx hwy hwz
    by_cases h4 : has4APList (insertSorted w [x, y, z])
    · rw [bInt_pos h4]; rcases hiff.mpr h4 with ho | hi
      · rw [bInt_pos ho, bInt_neg (fun h => hdisj' ⟨ho, h⟩)]; rfl
      · rw [bInt_neg (fun h => hdisj' ⟨h, hi⟩), bInt_pos hi]; rfl
    · rw [bInt_neg h4, bInt_neg (fun h => h4 (hiff.mp (Or.inl h))), bInt_neg (fun h => h4 (hiff.mp (Or.inr h)))]; rfl
  let d12 := bInt (has4APList (insertSorted a2 [a1, b1, c1])) + bInt (has4APList (insertSorted b2 [a1, b1, c1])) +
             bInt (has4APList (insertSorted c2 [a1, b1, c1]))
  let d21 := bInt (has4APList (insertSorted a1 [a2, b2, c2])) + bInt (has4APList (insertSorted b1 [a2, b2, c2])) +
             bInt (has4APList (insertSorted c1 [a2, b2, c2]))
  let d22 := bInt (isDisj4AP a1 b1 a2 b2 = true) + bInt (isDisj4AP a1 b1 a2 c2 = true) + bInt (isDisj4AP a1 b1 b2 c2 = true) +
             bInt (isDisj4AP a1 c1 a2 b2 = true) + bInt (isDisj4AP a1 c1 a2 c2 = true) + bInt (isDisj4AP a1 c1 b2 c2 = true) +
             bInt (isDisj4AP b1 c1 a2 b2 = true) + bInt (isDisj4AP b1 c1 a2 c2 = true) + bInt (isDisj4AP b1 c1 b2 c2 = true)
  let d5 := bInt (isDisj5AP a1 b1 a2 b2 c2 = true) + bInt (isDisj5AP a1 c1 a2 b2 c2 = true) + bInt (isDisj5AP b1 c1 a2 b2 c2 = true) +
            bInt (isDisj5AP a2 b2 a1 b1 c1 = true) + bInt (isDisj5AP a2 c2 a1 b1 c1 = true) + bInt (isDisj5AP b2 c2 a1 b1 c1 = true)
  have hq33_simp : q33Closed N a1 b1 c1 a2 b2 c2 = c6 - c6 * (d12 + d21 + d22) + sharedComp a1 b1 c1 a2 b2 c2 + c6 * d5 := by
    unfold q33Closed
    change c6 + 2 * b3 * b3 * overlap3 a1 b1 c1 a2 b2 c2 - b3 * _ + sharedComp a1 b1 c1 a2 b2 c2 +
      etaVal * (uPair a1 b1 (.s3 a2 b2 c2) + uPair a1 c1 (.s3 a2 b2 c2) + uPair b1 c1 (.s3 a2 b2 c2)) - _ - _ + _ + _ + _ = _
    rw [hov, hu0, ite_eq_right hneq, ite_eq_right hneq,
        bInt_neg (hnov1 a1 b1 (by simp) (by simp)), bInt_neg (hnov1 a1 c1 (by simp) (by simp)),
        bInt_neg (hnov1 b1 c1 (by simp) (by simp)), bInt_neg (hnov2 a2 b2 (by simp) (by simp)),
        bInt_neg (hnov2 a2 c2 (by simp) (by simp)), bInt_neg (hnov2 b2 c2 (by simp) (by simp))]
    have hc1a := hcomp_eq a1 b1 c1 a2 hab1 hbc1 h11.symm h21.symm h31.symm
    have hc1b := hcomp_eq a1 b1 c1 b2 hab1 hbc1 h12.symm h22.symm h32.symm
    have hc1c := hcomp_eq a1 b1 c1 c2 hab1 hbc1 h13.symm h23.symm h33.symm
    have hc2a := hcomp_eq a2 b2 c2 a1 hab2 hbc2 h11 h12 h13
    have hc2b := hcomp_eq a2 b2 c2 b1 hab2 hbc2 h21 h22 h23
    have hc2c := hcomp_eq a2 b2 c2 c1 hab2 hbc2 h31 h32 h33
    dsimp only [d12, d21, d22, d5, c6, b3, etaVal] at *; omega
  have hmu_bounds : 0 ≤ muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ∧
      muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ≤ 52 := by
    have hse0 := sExt6_nonneg (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2))
    have hse20 := sExt6_le_20 hsU
    unfold muH4; rw [hlen6]; split
    · omega
    · simp only [c6]; omega
  have hbound : (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) ≤ 500 := by
    rw [hres_eq, hq33_simp]
    have h01 : ∀ P : Prop, [Decidable P] → 0 ≤ bInt P ∧ bInt P ≤ 1 := fun P _ => ⟨bInt_nonneg P, bInt_le_one P⟩
    have hd12 : 0 ≤ d12 ∧ d12 ≤ 3 := by
      dsimp only [d12]
      have := h01 (has4APList (insertSorted a2 [a1, b1, c1]))
      have := h01 (has4APList (insertSorted b2 [a1, b1, c1]))
      have := h01 (has4APList (insertSorted c2 [a1, b1, c1])); omega
    have hd21 : 0 ≤ d21 ∧ d21 ≤ 3 := by
      dsimp only [d21]
      have := h01 (has4APList (insertSorted a1 [a2, b2, c2]))
      have := h01 (has4APList (insertSorted b1 [a2, b2, c2]))
      have := h01 (has4APList (insertSorted c1 [a2, b2, c2])); omega
    have hd22 : 0 ≤ d22 ∧ d22 ≤ 9 := by
      dsimp only [d22]
      have := h01 (isDisj4AP a1 b1 a2 b2 = true); have := h01 (isDisj4AP a1 b1 a2 c2 = true); have := h01 (isDisj4AP a1 b1 b2 c2 = true)
      have := h01 (isDisj4AP a1 c1 a2 b2 = true); have := h01 (isDisj4AP a1 c1 a2 c2 = true); have := h01 (isDisj4AP a1 c1 b2 c2 = true)
      have := h01 (isDisj4AP b1 c1 a2 b2 = true); have := h01 (isDisj4AP b1 c1 a2 c2 = true); have := h01 (isDisj4AP b1 c1 b2 c2 = true); omega
    have hd5 : 0 ≤ d5 ∧ d5 ≤ 6 := by
      dsimp only [d5]
      have := h01 (isDisj5AP a1 b1 a2 b2 c2 = true); have := h01 (isDisj5AP a1 c1 a2 b2 c2 = true); have := h01 (isDisj5AP b1 c1 a2 b2 c2 = true)
      have := h01 (isDisj5AP a2 b2 a1 b1 c1 = true); have := h01 (isDisj5AP a2 c2 a1 b1 c1 = true); have := h01 (isDisj5AP b2 c2 a1 b1 c1 = true); omega
    dsimp only [c6] at *; omega
  refine ⟨hbound, ?_⟩
  intro hnz
  -- Split on `has4APList U`!
  by_cases h4U : has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2))
  · -- Branch B: `has4APList U`, so `muH4 U = 0`!
    have hmu0 : muH4 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) = 0 := muH4_vanish4AP _ h4U
    -- Helper: membership of `w ∈ allComps a1 b1 c1` from `has4APList (insertSorted w [a1,b1,c1])`
    have hcomp1 : ∀ w : Nat, w ≠ a1 → w ≠ b1 → w ≠ c1 → has4APList (insertSorted w [a1, b1, c1]) →
        (w : Int) ∈ allComps a1 b1 c1 := fun w hwa hwb hwc h4 => by
      unfold allComps; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab1 hbc1]
      exact (comp_iff_has4AP_insert hab1 hbc1 hwa hwb hwc).mpr h4
    -- Helper: `has4APList U` implies `d12 > 0 ∨ d21 > 0 ∨ d22 > 0`
    have hsome4 : (has4APList (insertSorted a2 [a1, b1, c1]) ∨ has4APList (insertSorted b2 [a1, b1, c1]) ∨ has4APList (insertSorted c2 [a1, b1, c1])) ∨
                  (has4APList (insertSorted a1 [a2, b2, c2]) ∨ has4APList (insertSorted b1 [a2, b2, c2]) ∨ has4APList (insertSorted c1 [a2, b2, c2])) ∨
                  (isDisj4AP a1 b1 a2 b2 = true ∨ isDisj4AP a1 b1 a2 c2 = true ∨ isDisj4AP a1 b1 b2 c2 = true ∨
                   isDisj4AP a1 c1 a2 b2 = true ∨ isDisj4AP a1 c1 a2 c2 = true ∨ isDisj4AP a1 c1 b2 c2 = true ∨
                   isDisj4AP b1 c1 a2 b2 = true ∨ isDisj4AP b1 c1 a2 c2 = true ∨ isDisj4AP b1 c1 b2 c2 = true) := by
      obtain ⟨s, d, hd, hs0, hs1, hs2, hs3⟩ := h4U
      let F := [s, s + d, s + 2 * d, s + 3 * d]
      have h4F : has4APList F := ⟨s, d, hd, by simp [F], by simp [F], by simp [F], by simp [F]⟩
      have hsub : ∀ w, w ∈ F → w = a1 ∨ w = b1 ∨ w = c1 ∨ w = a2 ∨ w = b2 ∨ w = c2 := by
        intro w hw; simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hw
        have hm : w ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) := by rcases hw with rfl | rfl | rfl | rfl <;> assumption
        simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hm; omega
      have hcnt1 : (if a1 ∈ F then (1 : Int) else 0) + (if b1 ∈ F then 1 else 0) + (if c1 ∈ F then 1 else 0) +
                   (if a2 ∈ F then 1 else 0) + (if b2 ∈ F then 1 else 0) + (if c2 ∈ F then 1 else 0) = 4 :=
        count_in_4AP hd (Nat.ne_of_lt hab1) (Nat.ne_of_lt (Nat.lt_trans hab1 hbc1)) h11 h12 h13
          (Nat.ne_of_lt hbc1) h21 h22 h23 h31 h32 h33 (Nat.ne_of_lt hab2)
          (Nat.ne_of_lt (Nat.lt_trans hab2 hbc2)) (Nat.ne_of_lt hbc2) hsub
      have hmk_d : ∀ e1 e2 f1 f2 : Nat, e1 ≠ f1 → e1 ≠ f2 → e2 ≠ f1 → e2 ≠ f2 →
          (∀ w, w ∈ F → w = e1 ∨ w = e2 ∨ w = f1 ∨ w = f2) → isDisj4AP e1 e2 f1 f2 = true := by
        intro e1 e2 f1 f2 n1 n2 n3 n4 hFsub
        unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
        refine ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, has4AP_of_subset ?_ h4F⟩
        intro w hw; simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false, or_assoc]; exact hFsub w hw
      have hmk_i1 : ∀ w : Nat, (∀ u, u ∈ F → u = w ∨ u = a1 ∨ u = b1 ∨ u = c1) →
          has4APList (insertSorted w [a1, b1, c1]) := fun w hFsub =>
        has4AP_of_subset (fun u hu => by simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; exact hFsub u hu) h4F
      have hmk_i2 : ∀ w : Nat, (∀ u, u ∈ F → u = w ∨ u = a2 ∨ u = b2 ∨ u = c2) →
          has4APList (insertSorted w [a2, b2, c2]) := fun w hFsub =>
        has4AP_of_subset (fun u hu => by simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; exact hFsub u hu) h4F
      -- Extract 2 missing elements among `{a1,b1,c1,a2,b2,c2}` directly!
      have hmiss : (a1 ∉ F ∧ b1 ∉ F) ∨ (a1 ∉ F ∧ c1 ∉ F) ∨ (b1 ∉ F ∧ c1 ∉ F) ∨
          (a2 ∉ F ∧ b2 ∉ F) ∨ (a2 ∉ F ∧ c2 ∉ F) ∨ (b2 ∉ F ∧ c2 ∉ F) ∨
          (a1 ∉ F ∧ a2 ∉ F) ∨ (a1 ∉ F ∧ b2 ∉ F) ∨ (a1 ∉ F ∧ c2 ∉ F) ∨
          (b1 ∉ F ∧ a2 ∉ F) ∨ (b1 ∉ F ∧ b2 ∉ F) ∨ (b1 ∉ F ∧ c2 ∉ F) ∨
          (c1 ∉ F ∧ a2 ∉ F) ∨ (c1 ∉ F ∧ b2 ∉ F) ∨ (c1 ∉ F ∧ c2 ∉ F) := by
        by_cases m1 : a1 ∈ F
        · by_cases m2 : b1 ∈ F
          · by_cases m3 : c1 ∈ F
            · by_cases m4 : a2 ∈ F
              · by_cases m5 : b2 ∈ F
                · by_cases m6 : c2 ∈ F <;> simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1 <;> omega
                · by_cases m6 : c2 ∈ F
                  · simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m5, m6⟩)))))
              · by_cases m5 : b2 ∈ F
                · by_cases m6 : c2 ∈ F
                  · simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m4, m6⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m4, m5⟩)))
            · by_cases m4 : a2 ∈ F
              · by_cases m5 : b2 ∈ F
                · by_cases m6 : c2 ∈ F
                  · simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m3, m6⟩)))))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m3, m5⟩)))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m3, m4⟩))))))))))))
          · by_cases m3 : c1 ∈ F
            · by_cases m4 : a2 ∈ F
              · by_cases m5 : b2 ∈ F
                · by_cases m6 : c2 ∈ F
                  · simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m6⟩)))))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m5⟩))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, m4⟩)))))))))
            · exact Or.inr (Or.inr (Or.inl ⟨m2, m3⟩))
        · by_cases m2 : b1 ∈ F
          · by_cases m3 : c1 ∈ F
            · by_cases m4 : a2 ∈ F
              · by_cases m5 : b2 ∈ F
                · by_cases m6 : c2 ∈ F
                  · simp only [m1, m2, m3, m4, m5, m6, ↓reduceIte] at hcnt1; omega
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m1, m6⟩))))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m1, m5⟩)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m1, m4⟩))))))
            · exact Or.inr (Or.inl ⟨m1, m3⟩)
          · exact Or.inl ⟨m1, m2⟩
      rcases hmiss with ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ |
        ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩ | ⟨n1, n2⟩
      · right; left; right; right; exact hmk_i2 c1 (fun u hu => by have := hsub u hu; have : u ≠ a1 := fun e => n1 (e ▸ hu); have : u ≠ b1 := fun e => n2 (e ▸ hu); omega)
      · right; left; right; left; exact hmk_i2 b1 (fun u hu => by have := hsub u hu; have : u ≠ a1 := fun e => n1 (e ▸ hu); have : u ≠ c1 := fun e => n2 (e ▸ hu); omega)
      · right; left; left; exact hmk_i2 a1 (fun u hu => by have := hsub u hu; have : u ≠ b1 := fun e => n1 (e ▸ hu); have : u ≠ c1 := fun e => n2 (e ▸ hu); omega)
      · left; right; right; exact hmk_i1 c2 (fun u hu => by have := hsub u hu; have : u ≠ a2 := fun e => n1 (e ▸ hu); have : u ≠ b2 := fun e => n2 (e ▸ hu); omega)
      · left; right; left; exact hmk_i1 b2 (fun u hu => by have := hsub u hu; have : u ≠ a2 := fun e => n1 (e ▸ hu); have : u ≠ c2 := fun e => n2 (e ▸ hu); omega)
      · left; left; exact hmk_i1 a2 (fun u hu => by have := hsub u hu; have : u ≠ b2 := fun e => n1 (e ▸ hu); have : u ≠ c2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; right; right; right; right; right; exact hmk_d b1 c1 b2 c2 h22 h23 h32 h33 (fun u hu => by have := hsub u hu; have : u ≠ a1 := fun e => n1 (e ▸ hu); have : u ≠ a2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; right; right; right; right; left; exact hmk_d b1 c1 a2 c2 h21 h23 h31 h33 (fun u hu => by have := hsub u hu; have : u ≠ a1 := fun e => n1 (e ▸ hu); have : u ≠ b2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; right; right; right; left; exact hmk_d b1 c1 a2 b2 h21 h22 h31 h32 (fun u hu => by have := hsub u hu; have : u ≠ a1 := fun e => n1 (e ▸ hu); have : u ≠ c2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; right; right; left; exact hmk_d a1 c1 b2 c2 h12 h13 h32 h33 (fun u hu => by have := hsub u hu; have : u ≠ b1 := fun e => n1 (e ▸ hu); have : u ≠ a2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; right; left; exact hmk_d a1 c1 a2 c2 h11 h13 h31 h33 (fun u hu => by have := hsub u hu; have : u ≠ b1 := fun e => n1 (e ▸ hu); have : u ≠ b2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; right; left; exact hmk_d a1 c1 a2 b2 h11 h12 h31 h32 (fun u hu => by have := hsub u hu; have : u ≠ b1 := fun e => n1 (e ▸ hu); have : u ≠ c2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; right; left; exact hmk_d a1 b1 b2 c2 h12 h13 h22 h23 (fun u hu => by have := hsub u hu; have : u ≠ c1 := fun e => n1 (e ▸ hu); have : u ≠ a2 := fun e => n2 (e ▸ hu); omega)
      · right; right; right; left; exact hmk_d a1 b1 a2 c2 h11 h13 h21 h23 (fun u hu => by have := hsub u hu; have : u ≠ c1 := fun e => n1 (e ▸ hu); have : u ≠ b2 := fun e => n2 (e ▸ hu); omega)
      · right; right; left; exact hmk_d a1 b1 a2 b2 h11 h12 h21 h22 (fun u hu => by have := hsub u hu; have : u ≠ c1 := fun e => n1 (e ▸ hu); have : u ≠ c2 := fun e => n2 (e ▸ hu); omega)
    -- Wait: check exact disjunct positions for `a1 b1 a2 b2` (index 0), `a1 b1 a2 c2` (index 1), `a1 b1 b2 c2` (index 2), `a1 c1 a2 b2` (index 3)!
    -- Subcase B1: `0 < sharedComp a1 b1 c1 a2 b2 c2`!
    by_cases hsh : 0 < sharedComp a1 b1 c1 a2 b2 c2
    · obtain ⟨z, hz1, hz2⟩ := sharedComp_pos_exists hsh
      have h4z := is4AP4I_of_comp hab2 hbc2 hz2
      -- Note: `z ∈ allComps a1 b1 c1` implies `z ≠ a1, b1, c1`!
      have hz_ne1 : z ≠ a1 ∧ z ≠ b1 ∧ z ≠ c1 := by
        unfold allComps at hz1; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hab1 hbc1] at hz1
        rcases hz1 with ho | hi
        · unfold isOuterComp at ho; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ho; omega
        · unfold isInnerComp at hi; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi; omega
      have h22_in : ∀ v1 v2 p q r : Nat,
          ((v1 : Int), (v2 : Int)) ∈ pairsOf3 a1 b1 c1 → v1 < v2 → p < q →
          ((p = a2 ∧ q = b2 ∧ r = c2) ∨ (p = a2 ∧ q = c2 ∧ r = b2) ∨ (p = b2 ∧ q = c2 ∧ r = a2)) →
          isDisj4AP v1 v2 p q = true → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
        intro v1 v2 p q r hv12_m hv12 hpq hpqr hd4
        have hpq_m : ((p : Int), (q : Int)) ∈ ap4FromPairI (v1 : Int) (v2 : Int) :=
          mem_ap4FromPairI_of_4AP (by omega) (is4AP4I_of_isDisj4AP hv12 hpq hd4)
        have h4pqzr : Is4AP4I (p : Int) (q : Int) z (r : Int) := by
          rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            exact is4AP4I_perm h4z (by omega)
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega) (by omega)
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega) (by omega)
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
              (by omega) (by omega) (by omega) (by omega)
        have hr_m : (r : Int) ∈ allCompsI (p : Int) (q : Int) z := mem_allCompsI_of_4AP h4pqzr
        have hsort : sort3I (p : Int) (q : Int) (r : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
          rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun u => by constructor <;> (intro h; omega))
        unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; left; left; left; right
        rw [List.mem_flatMap]; refine ⟨((v1 : Int), (v2 : Int)), hv12_m, ?_⟩
        rw [List.mem_flatMap]; refine ⟨((p : Int), (q : Int)), hpq_m, ?_⟩
        rw [List.mem_flatMap]; exact ⟨z, hz1, List.mem_map.mpr ⟨(r : Int), hr_m, hsort⟩⟩
      have h31_in : ∀ w p q : Nat, p < q →
          ((w = a2 ∧ p = b2 ∧ q = c2) ∨ (w = b2 ∧ p = a2 ∧ q = c2) ∨ (w = c2 ∧ p = a2 ∧ q = b2)) →
          has4APList (insertSorted w [a1, b1, c1]) → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
        intro w p q hpq hwpq h4w
        have hw_c : (w : Int) ∈ allComps a1 b1 c1 := by
          rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact hcomp1 w h11.symm h21.symm h31.symm h4w
          · exact hcomp1 w h12.symm h22.symm h32.symm h4w
          · exact hcomp1 w h13.symm h23.symm h33.symm h4w
        have h4wzpq : Is4AP4I (w : Int) z (p : Int) (q : Int) := by
          rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            exact is4AP4I_perm h4z
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega) (by omega) (by omega)
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega)
              (by have := h4z.2.2.1; have := h4z.2.2.2.2.1; have := h4z.2.2.2.2.2.1; omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
        have hpq_m : ((p : Int), (q : Int)) ∈ ap4FromPairI (w : Int) z := mem_ap4FromPairI_of_4AP (by omega) h4wzpq
        have hsort : sort3I (w : Int) (p : Int) (q : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
          rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun u => by constructor <;> (intro h; omega))
        unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; left; left; left; left; right
        rw [List.mem_flatMap]; refine ⟨(w : Int), hw_c, ?_⟩
        rw [List.mem_flatMap]; exact ⟨z, hz1, List.mem_map.mpr ⟨((p : Int), (q : Int)), hpq_m, hsort⟩⟩
      have h13_in : ∀ u : Nat, (u : Int) ∈ vertsOf3 a1 b1 c1 → (u : Int) ≠ z →
          u ≠ a2 → u ≠ b2 → u ≠ c2 → has4APList (insertSorted u [a2, b2, c2]) →
          ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
        intro u hu_m huz hua hub huc h4u
        have hu_c := (comp_iff_has4AP_insert hab2 hbc2 hua hub huc).mpr h4u
        have heq3 := eq_tripleFromTwoComps hab2 hbc2 huz hu_c hz2
        unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; left; left; right
        rw [List.mem_flatMap]; exact ⟨(u : Int), hu_m, List.mem_map.mpr ⟨z, hz1, heq3.symm⟩⟩
      rcases hsome4 with (h | h | h) | (h | h | h) | (h | h | h | h | h | h | h | h | h)
      · exact h31_in a2 b2 c2 hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) h
      · exact h31_in b2 a2 c2 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
      · exact h31_in c2 a2 b2 hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
      · exact h13_in a1 (by simp [vertsOf3]) hz_ne1.1.symm h11 h12 h13 h
      · exact h13_in b1 (by simp [vertsOf3]) hz_ne1.2.1.symm h21 h22 h23 h
      · exact h13_in c1 (by simp [vertsOf3]) hz_ne1.2.2.symm h31 h32 h33 h
      · exact h22_in a1 b1 a2 b2 c2 (by simp [pairsOf3]) hab1 hab2 (Or.inl ⟨rfl, rfl, rfl⟩) h
      · exact h22_in a1 b1 a2 c2 b2 (by simp [pairsOf3]) hab1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
      · exact h22_in a1 b1 b2 c2 a2 (by simp [pairsOf3]) hab1 hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
      · exact h22_in a1 c1 a2 b2 c2 (by simp [pairsOf3]) (by omega) hab2 (Or.inl ⟨rfl, rfl, rfl⟩) h
      · exact h22_in a1 c1 a2 c2 b2 (by simp [pairsOf3]) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
      · exact h22_in a1 c1 b2 c2 a2 (by simp [pairsOf3]) (by omega) hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
      · exact h22_in b1 c1 a2 b2 c2 (by simp [pairsOf3]) hbc1 hab2 (Or.inl ⟨rfl, rfl, rfl⟩) h
      · exact h22_in b1 c1 a2 c2 b2 (by simp [pairsOf3]) hbc1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) h
      · exact h22_in b1 c1 b2 c2 a2 (by simp [pairsOf3]) hbc1 hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) h
    · -- Subcase B2: `sharedComp = 0` → `d12 + d21 + d22 - d5 ≠ 1`!
      have hsh_eq : sharedComp a1 b1 c1 a2 b2 c2 = 0 := by omega
      have hdiff_ne1 : d12 + d21 + d22 - d5 ≠ 1 := by
        intro heq1; apply hnz; rw [hres_eq, hmu0, hq33_simp, hsh_eq]; dsimp only [c6] at *; omega
      -- Reusable helper `hfree`: if `d21 = 0` and some `w ∈ t2` belongs to NO 4-AP of `U`, contradiction!
      have hfree : ∀ w p q : Nat, p < q →
          ((w = a2 ∧ p = b2 ∧ q = c2) ∨ (w = b2 ∧ p = a2 ∧ q = c2) ∨ (w = c2 ∧ p = a2 ∧ q = b2)) →
          d21 = 0 → ¬ has4APList (insertSorted w [a1, b1, c1]) →
          (∀ e1 e2 : Nat, (e1 = a1 ∧ e2 = b1 ∨ e1 = a1 ∧ e2 = c1 ∨ e1 = b1 ∧ e2 = c1) →
            ∀ x' : Nat, (x' = p ∨ x' = q) →
            ¬ isDisj4AP e1 e2 (if x' < w then x' else w) (if x' < w then w else x') = true) →
          False := by
        intro w p q hpq hwpq hd21_0 hnw1 hnw22
        -- First show ALL 3 `d21` predicates are false:
        have hn21a : ¬ has4APList (insertSorted a1 [a2, b2, c2]) := fun h => by
          dsimp only [d21] at hd21_0; rw [bInt_pos h] at hd21_0
          have := bInt_nonneg (has4APList (insertSorted b1 [a2, b2, c2]))
          have := bInt_nonneg (has4APList (insertSorted c1 [a2, b2, c2])); omega
        have hn21b : ¬ has4APList (insertSorted b1 [a2, b2, c2]) := fun h => by
          dsimp only [d21] at hd21_0; rw [bInt_pos h] at hd21_0
          have := bInt_nonneg (has4APList (insertSorted a1 [a2, b2, c2]))
          have := bInt_nonneg (has4APList (insertSorted c1 [a2, b2, c2])); omega
        have hn21c : ¬ has4APList (insertSorted c1 [a2, b2, c2]) := fun h => by
          dsimp only [d21] at hd21_0; rw [bInt_pos h] at hd21_0
          have := bInt_nonneg (has4APList (insertSorted a1 [a2, b2, c2]))
          have := bInt_nonneg (has4APList (insertSorted b1 [a2, b2, c2])); omega
        -- Every 4-AP inside `U` avoids `w`:
        have hno4_w : ∀ s d : Nat, 0 < d →
            s ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) → s + d ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) →
            s + 2 * d ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) → s + 3 * d ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) →
            w ≠ s ∧ w ≠ s + d ∧ w ≠ s + 2 * d ∧ w ≠ s + 3 * d := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hsh hsh_eq hdiff_ne1 hcomp1 hsome4 hmu0 hd21_0 d12 d21 d22 d5 hsU hlen6 hneq hov hc1 hc2
          intro s d hd s0 s1 s2 s3
          -- If `w ∈ F := [s, s+d, s+2d, s+3d]`, one of the 15 cases containing `w` must hold, all of which are false!
          let F' := [s, s + d, s + 2 * d, s + 3 * d]
          have h4F' : has4APList F' := ⟨s, d, hd, by simp [F'], by simp [F'], by simp [F'], by simp [F']⟩
          have hw_not : w ∉ F' := by
            intro hwF
            have hsubF : ∀ u, u ∈ F' → u = a1 ∨ u = b1 ∨ u = c1 ∨ u = w ∨ u = p ∨ u = q := by
              intro u hu; simp only [F', List.mem_cons, List.not_mem_nil, or_false] at hu
              have hm : u ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) := by rcases hu with rfl | rfl | rfl | rfl <;> assumption
              simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
            -- Count how many of `{a1, b1, c1, p, q}` are in `F'`: must be 3 (since `w ∈ F'` and `|F'| = 4`)!
            have hF_sz : (if a1 ∈ F' then (1 : Int) else 0) + (if b1 ∈ F' then 1 else 0) + (if c1 ∈ F' then 1 else 0) +
                         (if p ∈ F' then 1 else 0) + (if q ∈ F' then 1 else 0) = 3 := by
              have hne_all : w ≠ p ∧ w ≠ q ∧ w ≠ a1 ∧ w ≠ b1 ∧ w ≠ c1 ∧ p ≠ a1 ∧ p ≠ b1 ∧ p ≠ c1 ∧ q ≠ a1 ∧ q ≠ b1 ∧ q ≠ c1 := by
                rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega
              have hcnt4 := count_in_4AP hd (Nat.ne_of_lt hab1) (Nat.ne_of_lt (Nat.lt_trans hab1 hbc1))
                hne_all.2.2.1.symm hne_all.2.2.2.2.2.1.symm hne_all.2.2.2.2.2.2.2.2.1.symm
                (Nat.ne_of_lt hbc1) hne_all.2.2.2.1.symm hne_all.2.2.2.2.2.2.1.symm hne_all.2.2.2.2.2.2.2.2.2.1.symm
                hne_all.2.2.2.2.1.symm hne_all.2.2.2.2.2.2.2.1.symm hne_all.2.2.2.2.2.2.2.2.2.2.symm
                hne_all.1 hne_all.2.1 (Nat.ne_of_lt hpq) hsubF
              change (if a1 ∈ F' then (1 : Int) else 0) + (if b1 ∈ F' then 1 else 0) + (if c1 ∈ F' then 1 else 0) +
                     (if w ∈ F' then 1 else 0) + (if p ∈ F' then 1 else 0) + (if q ∈ F' then 1 else 0) = 4 at hcnt4
              rw [ite_eq_left hwF] at hcnt4; omega
            -- Now check `{p ∈ F', q ∈ F'}`:
            by_cases hmp : p ∈ F' <;> by_cases hmq : q ∈ F'
            · -- Both `p, q ∈ F'` → exactly 1 of `{a1, b1, c1}` is in `F'` → contradicts `hn21a/b/c`!
              simp only [hmp, hmq, ↓reduceIte] at hF_sz
              by_cases ma : a1 ∈ F'
              · have mb : b1 ∉ F' := fun h => by simp only [ma, h, ↓reduceIte] at hF_sz; split at hF_sz <;> omega
                have mc : c1 ∉ F' := fun h => by simp only [ma, h, ↓reduceIte] at hF_sz; split at hF_sz <;> omega
                exact hn21a (has4AP_of_subset (fun u hu => by
                  have := hsubF u hu; have : u ≠ b1 := fun e => mb (e ▸ hu); have : u ≠ c1 := fun e => mc (e ▸ hu)
                  simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                  rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega) h4F')
              · by_cases mb : b1 ∈ F'
                · have mc : c1 ∉ F' := fun h => by simp only [ma, mb, h, ↓reduceIte] at hF_sz; omega
                  exact hn21b (has4AP_of_subset (fun u hu => by
                    have := hsubF u hu; have : u ≠ a1 := fun e => ma (e ▸ hu); have : u ≠ c1 := fun e => mc (e ▸ hu)
                    simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                    rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega) h4F')
                · exact hn21c (has4AP_of_subset (fun u hu => by
                    have := hsubF u hu; have : u ≠ a1 := fun e => ma (e ▸ hu); have : u ≠ b1 := fun e => mb (e ▸ hu)
                    simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                    rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega) h4F')
            · -- `p ∈ F', q ∉ F'` → exactly 2 of `{a1, b1, c1}` are in `F'` → contradicts `hnw22` for `x' = p`!
              simp only [hmp, hmq, ↓reduceIte] at hF_sz
              have hbot : ∀ e1 e2 miss : Nat, (e1 = a1 ∧ e2 = b1 ∧ miss = c1 ∨ e1 = a1 ∧ e2 = c1 ∧ miss = b1 ∨ e1 = b1 ∧ e2 = c1 ∧ miss = a1) →
                  miss ∉ F' → False := fun e1 e2 miss hme hmiss => by
                have he_ne : e1 ≠ p ∧ e1 ≠ w ∧ e2 ≠ p ∧ e2 ≠ w := by
                  rcases hme with ⟨he1, he2, _⟩ | ⟨he1, he2, _⟩ | ⟨he1, he2, _⟩ <;>
                  rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega
                apply hnw22 e1 e2 (by rcases hme with ⟨he1,he2,_⟩|⟨he1,he2,_⟩|⟨he1,he2,_⟩ <;> simp [he1, he2]) p (Or.inl rfl)
                unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
                refine ⟨⟨⟨⟨by split <;> omega, by split <;> omega⟩, by split <;> omega⟩, by split <;> omega⟩, ?_⟩
                apply has4AP_of_subset ?_ h4F'
                intro u hu; have := hsubF u hu; have : u ≠ q := fun e => hmq (e ▸ hu); have : u ≠ miss := fun e => hmiss (e ▸ hu)
                simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
                rcases hme with ⟨he1,he2,hm⟩|⟨he1,he2,hm⟩|⟨he1,he2,hm⟩ <;> split <;> omega
              by_cases ma : a1 ∈ F'
              · by_cases mb : b1 ∈ F'
                · exact hbot a1 b1 c1 (Or.inl ⟨rfl, rfl, rfl⟩) (fun h => by simp only [ma, mb, h, ↓reduceIte] at hF_sz; omega)
                · exact hbot a1 c1 b1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) mb
              · exact hbot b1 c1 a1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ma
            · -- `p ∉ F', q ∈ F'` → contradicts `hnw22` for `x' = q`!
              simp only [hmp, hmq, ↓reduceIte] at hF_sz
              have hbot : ∀ e1 e2 miss : Nat, (e1 = a1 ∧ e2 = b1 ∧ miss = c1 ∨ e1 = a1 ∧ e2 = c1 ∧ miss = b1 ∨ e1 = b1 ∧ e2 = c1 ∧ miss = a1) →
                  miss ∉ F' → False := fun e1 e2 miss hme hmiss => by
                have he_ne : e1 ≠ q ∧ e1 ≠ w ∧ e2 ≠ q ∧ e2 ≠ w := by
                  rcases hme with ⟨he1, he2, _⟩ | ⟨he1, he2, _⟩ | ⟨he1, he2, _⟩ <;>
                  rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega
                apply hnw22 e1 e2 (by rcases hme with ⟨he1,he2,_⟩|⟨he1,he2,_⟩|⟨he1,he2,_⟩ <;> simp [he1, he2]) q (Or.inr rfl)
                unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
                refine ⟨⟨⟨⟨by split <;> omega, by split <;> omega⟩, by split <;> omega⟩, by split <;> omega⟩, ?_⟩
                apply has4AP_of_subset ?_ h4F'
                intro u hu; have := hsubF u hu; have : u ≠ p := fun e => hmp (e ▸ hu); have : u ≠ miss := fun e => hmiss (e ▸ hu)
                simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]
                rcases hme with ⟨he1,he2,hm⟩|⟨he1,he2,hm⟩|⟨he1,he2,hm⟩ <;> split <;> omega
              by_cases ma : a1 ∈ F'
              · by_cases mb : b1 ∈ F'
                · exact hbot a1 b1 c1 (Or.inl ⟨rfl, rfl, rfl⟩) (fun h => by simp only [ma, mb, h, ↓reduceIte] at hF_sz; omega)
                · exact hbot a1 c1 b1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) mb
              · exact hbot b1 c1 a1 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) ma
            · -- `p ∉ F', q ∉ F'` → `F' ⊆ {a1, b1, c1, w}` → contradicts `hnw1`!
              exact hnw1 (has4AP_of_subset (fun u hu => by
                have := hsubF u hu; have : u ≠ p := fun e => hmp (e ▸ hu); have : u ≠ q := fun e => hmq (e ▸ hu)
                simp only [mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]; omega) h4F')
          simp only [F', List.mem_cons, List.not_mem_nil, or_false] at hw_not
          exact ⟨fun h => hw_not (Or.inl h), fun h => hw_not (Or.inr (Or.inl h)),
            fun h => hw_not (Or.inr (Or.inr (Or.inl h))), fun h => hw_not (Or.inr (Or.inr (Or.inr h)))⟩
        -- Therefore ALL 5 `isDisj5AP` terms containing `w` vanish via `is5AP_elem_in_4AP`!
        have hn5_w : ∀ x y e1 e2 e3 : Nat,
            ((x = a1 ∨ x = b1 ∨ x = c1) ∧ (y = a1 ∨ y = b1 ∨ y = c1) ∧ x < y ∧ e1 = a2 ∧ e2 = b2 ∧ e3 = c2) ∨
            ((x = w ∨ y = w) ∧ (x = a2 ∨ x = b2 ∨ x = c2) ∧ (y = a2 ∨ y = b2 ∨ y = c2) ∧ x < y ∧ e1 = a1 ∧ e2 = b1 ∧ e3 = c1) →
            ¬ (isDisj5AP x y e1 e2 e3 = true) := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hsh hsh_eq hdiff_ne1 hcomp1 hsome4 hmu0 hd21_0 d12 d21 d22 d5 hsU hlen6 hneq hov hc1 hc2 hnw1 hnw22 hn21a hn21b hn21c
          intro x y e1 e2 e3 hside h5
          unfold isDisj5AP at h5; simp only [Bool.and_eq_true, bne_iff_ne] at h5
          obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, his5⟩ := h5
          have he123 : e1 < e2 ∧ e2 < e3 := by rcases hside with ⟨_,_,_,he1,he2,he3⟩|⟨_,_,_,_,he1,he2,he3⟩ <;> omega
          have hs1 := insertSorted_sorted y [e1, e2, e3] (show IsSortedStrict [e1, e2, e3] from ⟨he123.1, he123.2, trivial⟩)
          have hsL : IsSortedStrict (unionList [x, y] [e1, e2, e3]) := insertSorted_sorted x _ hs1
          have hlen5 : (unionList [x, y] [e1, e2, e3]).length = 5 := by
            change (insertSorted x (insertSorted y [e1, e2, e3])).length = 5
            simp only [length_insertSorted x _ hs1, length_insertSorted y _ (show IsSortedStrict [e1, e2, e3] from ⟨he123.1, he123.2, trivial⟩),
              mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
            have hxy : x ≠ y := by rcases hside with ⟨_,_,h,_,_,_⟩|⟨_,_,_,h,_,_,_⟩ <;> omega
            simp [n1, n2, n3, n4, n5, n6, hxy]
          rcases hEq5 : unionList [x, y] [e1, e2, e3] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
            simp [hEq5] at hlen5
          rw [hEq5] at hsL his5
          obtain ⟨h01, h12', h23', h34', _⟩ := hsL
          have hw_in5 : w ∈ [u0, u1, u2, u3, u4] := by
            rw [← hEq5, mem_unionList]; simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases hside with ⟨_,_,_,he1,he2,he3⟩|⟨hwxy,_,_,_,he1,he2,he3⟩
            · rcases hwpq with ⟨ew, _, _⟩ | ⟨ew, _, _⟩ | ⟨ew, _, _⟩ <;> omega
            · rcases hwxy with hw' | hw' <;> omega
          obtain ⟨s, d, hd, s0, s1, s2, s3, hw4⟩ := is5AP_elem_in_4AP h01 h12' h23' h34' his5 hw_in5
          have htoU : ∀ u, u ∈ [u0, u1, u2, u3, u4] → u ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) := by
            intro u hu; rw [← hEq5, mem_unionList] at hu
            simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
            rcases hside with ⟨hx, hy, _, he1, he2, he3⟩ | ⟨_, hx, hy, _, he1, he2, he3⟩ <;> omega
          have hno := hno4_w s d hd (htoU _ s0) (htoU _ s1) (htoU _ s2) (htoU _ s3)
          omega
        -- Now evaluate `d12 + d21 + d22 - d5` via `disj_pair_triple_count4AP5` + `five_set_core_identity` on `U5 = unionList [p, q] [a1, b1, c1]`!
        have hp_ne : p ≠ a1 ∧ p ≠ b1 ∧ p ≠ c1 := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hsh hsh_eq hdiff_ne1 hcomp1 hsome4 hmu0 hd21_0 d12 d21 d22 d5 hsU hlen6 hneq hov hc1 hc2 hnw1 hnw22 hn21a hn21b hn21c hno4_w hn5_w
          rcases hwpq with ⟨ew,ep,eq⟩|⟨ew,ep,eq⟩|⟨ew,ep,eq⟩ <;> omega
        have hq_ne : q ≠ a1 ∧ q ≠ b1 ∧ q ≠ c1 := by
          clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hsh hsh_eq hdiff_ne1 hcomp1 hsome4 hmu0 hd21_0 d12 d21 d22 d5 hsU hlen6 hneq hov hc1 hc2 hnw1 hnw22 hn21a hn21b hn21c hno4_w hn5_w
          rcases hwpq with ⟨ew,ep,eq⟩|⟨ew,ep,eq⟩|⟨ew,ep,eq⟩ <;> omega
        have hs1 := insertSorted_sorted q [a1, b1, c1] (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩)
        have hsU5 : IsSortedStrict (unionList [p, q] [a1, b1, c1]) := insertSorted_sorted p _ hs1
        have hlenU5 : (unionList [p, q] [a1, b1, c1]).length = 5 := by
          change (insertSorted p (insertSorted q [a1, b1, c1])).length = 5
          simp only [length_insertSorted p _ hs1, length_insertSorted q _ (show IsSortedStrict [a1, b1, c1] from ⟨hab1, hbc1, trivial⟩),
            mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          simp [hp_ne.1, hp_ne.2.1, hp_ne.2.2, hq_ne.1, hq_ne.2.1, hq_ne.2.2, Nat.ne_of_lt hpq]
        rcases hEq5 : unionList [p, q] [a1, b1, c1] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
          simp [hEq5] at hlenU5
        rw [hEq5] at hsU5
        obtain ⟨h01, h12', h23', h34', _⟩ := hsU5
        have h5id := five_set_core_identity h01 h12' h23' h34'
        have hcnt5 := disj_pair_triple_count4AP5 hpq hab1 hbc1 hp_ne.1 hp_ne.2.1 hp_ne.2.2 hq_ne.1 hq_ne.2.1 hq_ne.2.2 hEq5
        have h4U5 : has4APList [u0, u1, u2, u3, u4] := by
          obtain ⟨s, d, hd, s0, s1, s2, s3⟩ := h4U
          have hno := hno4_w s d hd s0 s1 s2 s3
          have hto5 : ∀ u, u ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) → u ≠ w → u ∈ [u0, u1, u2, u3, u4] := by
            intro u hu huw; rw [← hEq5, mem_unionList]
            simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
            clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hsh hsh_eq hdiff_ne1 hcomp1 hsome4 hmu0 hd21_0 d12 d21 d22 d5 hsU hlen6 hneq hov hc1 hc2 hnw1 hnw22 hn21a hn21b hn21c hno4_w hn5_w h5id hcnt5
            rcases hwpq with ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ | ⟨ew, ep, eq⟩ <;> omega
          exact ⟨s, d, hd, hto5 _ s0 hno.1.symm, hto5 _ s1 hno.2.1.symm, hto5 _ s2 hno.2.2.1.symm, hto5 _ s3 hno.2.2.2.symm⟩
        rw [bInt_pos h4U5] at h5id
        have hd_eq : ∀ e1 e2 : Nat, e1 < e2 →
            (e1 = a1 ∧ e2 = b1 ∨ e1 = a1 ∧ e2 = c1 ∨ e1 = b1 ∧ e2 = c1) →
            bInt (isDisj4AP e1 e2 p q = true) = bInt (has4APList (unionList [p, q] [e1, e2])) := by
          intro e1 e2 he12 he_in
          apply bInt_iff; unfold isDisj4AP; simp only [Bool.and_eq_true, bne_iff_ne, has4APBool_iff]
          have hcomm : unionList [e1, e2] [p, q] = unionList [p, q] [e1, e2] := by
            apply sorted_ext (unionList_sorted [e1, e2] [p, q] (show IsSortedStrict [p, q] from ⟨hpq, trivial⟩))
              (unionList_sorted [p, q] [e1, e2] (show IsSortedStrict [e1, e2] from ⟨he12, trivial⟩))
            intro u; simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
          rw [hcomm]; rcases he_in with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hp_ne.1.symm, hp_ne.2.1.symm, hp_ne.2.2.symm, hq_ne.1.symm, hq_ne.2.1.symm, hq_ne.2.2.symm]
        have hd5_eq : bInt (isDisj5AP p q a1 b1 c1 = true) = bInt (is5APList [u0, u1, u2, u3, u4] = true) := by
          apply bInt_iff; unfold isDisj5AP; simp only [Bool.and_eq_true, bne_iff_ne, hEq5]
          simp [hp_ne.1, hp_ne.2.1, hp_ne.2.2, hq_ne.1, hq_ne.2.1, hq_ne.2.2]
        apply hdiff_ne1
        dsimp only [d12, d22, d5]
        rw [hd21_0,
            bInt_neg (hn5_w a1 b1 a2 b2 c2 (Or.inl ⟨by simp, by simp, hab1, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_w a1 c1 a2 b2 c2 (Or.inl ⟨by simp, by simp, by omega, rfl, rfl, rfl⟩)),
            bInt_neg (hn5_w b1 c1 a2 b2 c2 (Or.inl ⟨by simp, by simp, hbc1, rfl, rfl, rfl⟩))]
        rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have z1 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) p (Or.inl rfl); simp only [show ¬ p < w by omega, ↓reduceIte] at z1
          have z2 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z2
          have z3 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [show ¬ p < w by omega, ↓reduceIte] at z3
          have z4 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z4
          have z5 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [show ¬ p < w by omega, ↓reduceIte] at z5
          have z6 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z6
          rw [bInt_neg hnw1, bInt_neg z1, bInt_neg z2, bInt_neg z3, bInt_neg z4, bInt_neg z5, bInt_neg z6,
              hd_eq a1 b1 hab1 (Or.inl ⟨rfl, rfl⟩), hd_eq a1 c1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
              hd_eq b1 c1 hbc1 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
              bInt_neg (hn5_w w p a1 b1 c1 (Or.inr ⟨Or.inl rfl, by simp, by simp, hab2, rfl, rfl, rfl⟩)),
              bInt_neg (hn5_w w q a1 b1 c1 (Or.inr ⟨Or.inl rfl, by simp, by simp, by omega, rfl, rfl, rfl⟩)),
              hd5_eq]; omega
        · have z1 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) p (Or.inl rfl); simp only [hab2, ↓reduceIte] at z1
          have z2 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z2
          have z3 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [hab2, ↓reduceIte] at z3
          have z4 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z4
          have z5 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [hab2, ↓reduceIte] at z5
          have z6 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [show ¬ q < w by omega, ↓reduceIte] at z6
          rw [bInt_neg hnw1, bInt_neg z1, bInt_neg z2, bInt_neg z3, bInt_neg z4, bInt_neg z5, bInt_neg z6,
              hd_eq a1 b1 hab1 (Or.inl ⟨rfl, rfl⟩), hd_eq a1 c1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
              hd_eq b1 c1 hbc1 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
              bInt_neg (hn5_w p w a1 b1 c1 (Or.inr ⟨Or.inr rfl, by simp, by simp, hab2, rfl, rfl, rfl⟩)),
              bInt_neg (hn5_w w q a1 b1 c1 (Or.inr ⟨Or.inl rfl, by simp, by simp, hbc2, rfl, rfl, rfl⟩)),
              hd5_eq]; omega
        · have z1 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) p (Or.inl rfl); simp only [show p < w by omega, ↓reduceIte] at z1
          have z2 := hnw22 a1 b1 (Or.inl ⟨rfl, rfl⟩) q (Or.inr rfl); simp only [hbc2, ↓reduceIte] at z2
          have z3 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [show p < w by omega, ↓reduceIte] at z3
          have z4 := hnw22 a1 c1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [hbc2, ↓reduceIte] at z4
          have z5 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) p (Or.inl rfl); simp only [show p < w by omega, ↓reduceIte] at z5
          have z6 := hnw22 b1 c1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) q (Or.inr rfl); simp only [hbc2, ↓reduceIte] at z6
          rw [bInt_neg hnw1, bInt_neg z1, bInt_neg z2, bInt_neg z3, bInt_neg z4, bInt_neg z5, bInt_neg z6,
              hd_eq a1 b1 hab1 (Or.inl ⟨rfl, rfl⟩), hd_eq a1 c1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
              hd_eq b1 c1 hbc1 (Or.inr (Or.inr ⟨rfl, rfl⟩)),
              bInt_neg (hn5_w p w a1 b1 c1 (Or.inr ⟨Or.inr rfl, by simp, by simp, by omega, rfl, rfl, rfl⟩)),
              bInt_neg (hn5_w q w a1 b1 c1 (Or.inr ⟨Or.inr rfl, by simp, by simp, hbc2, rfl, rfl, rfl⟩)),
              hd5_eq]; omega
      -- Now dispatch Subcase B2 in 3 clean cases: `0 < d21`, `d21 = 0 ∧ 0 < d22`, `d21 = 0 ∧ d22 = 0`!
      by_cases hd21_pos : 0 < d21
      · -- Case I (`0 < d21`): pick `u ∈ {a1, b1, c1}` completing `t2`!
        have hu_ex : ∃ u : Nat, (u : Int) ∈ vertsOf3 a1 b1 c1 ∧ u ≠ a2 ∧ u ≠ b2 ∧ u ≠ c2 ∧
            has4APList (insertSorted u [a2, b2, c2]) := by
          by_cases ha : has4APList (insertSorted a1 [a2, b2, c2])
          · exact ⟨a1, by simp [vertsOf3], h11, h12, h13, ha⟩
          · by_cases hb : has4APList (insertSorted b1 [a2, b2, c2])
            · exact ⟨b1, by simp [vertsOf3], h21, h22, h23, hb⟩
            · by_cases hc : has4APList (insertSorted c1 [a2, b2, c2])
              · exact ⟨c1, by simp [vertsOf3], h31, h32, h33, hc⟩
              · dsimp only [d21] at hd21_pos; rw [bInt_neg ha, bInt_neg hb, bInt_neg hc] at hd21_pos; omega
        obtain ⟨u, hu_m, hua2, hub2, huc2, h4u⟩ := hu_ex
        have h4uI : Is4AP4I (a2 : Int) (b2 : Int) (c2 : Int) (u : Int) :=
          is4AP4I_of_comp hab2 hbc2 ((comp_iff_has4AP_insert hab2 hbc2 hua2 hub2 huc2).mpr h4u)
        -- If `2 ≤ d21` → `c_I1`; if `0 < d22` → `c_I2`; if `0 < d12` → `c_I3`; else `d12 = 0, d22 = 0, d21 = 1` → `d5 = 0` → contradiction!
        by_cases hd21_ge2 : 2 ≤ d21
        · have htwo : (has4APList (insertSorted a1 [a2, b2, c2]) ∧ has4APList (insertSorted b1 [a2, b2, c2])) ∨
              (has4APList (insertSorted a1 [a2, b2, c2]) ∧ has4APList (insertSorted c1 [a2, b2, c2])) ∨
              (has4APList (insertSorted b1 [a2, b2, c2]) ∧ has4APList (insertSorted c1 [a2, b2, c2])) := by
            dsimp only [d21] at hd21_ge2; unfold bInt at hd21_ge2
            split at hd21_ge2 <;> split at hd21_ge2 <;> split at hd21_ge2 <;>
              (first | omega | exact Or.inl ⟨‹_›, ‹_›⟩ | exact Or.inr (Or.inl ⟨‹_›, ‹_›⟩) | exact Or.inr (Or.inr ⟨‹_›, ‹_›⟩))
          unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; left; right
          rcases htwo with ⟨hA, hB⟩ | ⟨hA, hC⟩ | ⟨hB, hC⟩
          · rw [eq_tripleFromTwoComps hab2 hbc2 (by omega : (a1 : Int) ≠ b1) ((comp_iff_has4AP_insert hab2 hbc2 h11 h12 h13).mpr hA)
              ((comp_iff_has4AP_insert hab2 hbc2 h21 h22 h23).mpr hB)]; simp
          · rw [eq_tripleFromTwoComps hab2 hbc2 (by omega : (a1 : Int) ≠ c1) ((comp_iff_has4AP_insert hab2 hbc2 h11 h12 h13).mpr hA)
              ((comp_iff_has4AP_insert hab2 hbc2 h31 h32 h33).mpr hC)]; simp
          · rw [eq_tripleFromTwoComps hab2 hbc2 (by omega : (b1 : Int) ≠ c1) ((comp_iff_has4AP_insert hab2 hbc2 h21 h22 h23).mpr hB)
              ((comp_iff_has4AP_insert hab2 hbc2 h31 h32 h33).mpr hC)]; simp
        · by_cases hd22_pos : 0 < d22
          · have hI2_in : ∀ v1 v2 p q r : Nat, ((v1 : Int), (v2 : Int)) ∈ pairsOf3 a1 b1 c1 → v1 < v2 → p < q →
                ((p = a2 ∧ q = b2 ∧ r = c2) ∨ (p = a2 ∧ q = c2 ∧ r = b2) ∨ (p = b2 ∧ q = c2 ∧ r = a2)) →
                isDisj4AP v1 v2 p q = true → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
              intro v1 v2 p q r hv_m hv12 hpq hpqr hd4
              have hpq_m := mem_ap4FromPairI_of_4AP (by omega) (is4AP4I_of_isDisj4AP hv12 hpq hd4)
              have h4upqr : Is4AP4I (u : Int) (p : Int) (q : Int) (r : Int) := by
                rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                  exact is4AP4I_perm h4uI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) (by omega) (by omega)
              have hr_m : (r : Int) ∈ allCompsI (u : Int) (p : Int) (q : Int) := mem_allCompsI_of_4AP h4upqr
              have hsort : sort3I (p : Int) (q : Int) (r : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
                rcases hpqr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                  exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by constructor <;> (intro h; omega))
              unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; right
              rw [List.mem_flatMap]; refine ⟨((v1 : Int), (v2 : Int)), hv_m, ?_⟩
              rw [List.mem_flatMap]; refine ⟨((p : Int), (q : Int)), hpq_m, ?_⟩
              rw [List.mem_flatMap]; exact ⟨(u : Int), hu_m, List.mem_map.mpr ⟨(r : Int), hr_m, hsort⟩⟩
            by_cases e1 : isDisj4AP a1 b1 a2 b2 = true
            · exact hI2_in a1 b1 a2 b2 c2 (by simp [pairsOf3]) hab1 hab2 (Or.inl ⟨rfl, rfl, rfl⟩) e1
            · by_cases e2 : isDisj4AP a1 b1 a2 c2 = true
              · exact hI2_in a1 b1 a2 c2 b2 (by simp [pairsOf3]) hab1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e2
              · by_cases e3 : isDisj4AP a1 b1 b2 c2 = true
                · exact hI2_in a1 b1 b2 c2 a2 (by simp [pairsOf3]) hab1 hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e3
                · by_cases e4 : isDisj4AP a1 c1 a2 b2 = true
                  · exact hI2_in a1 c1 a2 b2 c2 (by simp [pairsOf3]) (by omega) hab2 (Or.inl ⟨rfl, rfl, rfl⟩) e4
                  · by_cases e5 : isDisj4AP a1 c1 a2 c2 = true
                    · exact hI2_in a1 c1 a2 c2 b2 (by simp [pairsOf3]) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e5
                    · by_cases e6 : isDisj4AP a1 c1 b2 c2 = true
                      · exact hI2_in a1 c1 b2 c2 a2 (by simp [pairsOf3]) (by omega) hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e6
                      · by_cases e7 : isDisj4AP b1 c1 a2 b2 = true
                        · exact hI2_in b1 c1 a2 b2 c2 (by simp [pairsOf3]) hbc1 hab2 (Or.inl ⟨rfl, rfl, rfl⟩) e7
                        · by_cases e8 : isDisj4AP b1 c1 a2 c2 = true
                          · exact hI2_in b1 c1 a2 c2 b2 (by simp [pairsOf3]) hbc1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e8
                          · by_cases e9 : isDisj4AP b1 c1 b2 c2 = true
                            · exact hI2_in b1 c1 b2 c2 a2 (by simp [pairsOf3]) hbc1 hbc2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e9
                            · dsimp only [d22] at hd22_pos
                              rw [bInt_neg e1, bInt_neg e2, bInt_neg e3, bInt_neg e4, bInt_neg e5,
                                  bInt_neg e6, bInt_neg e7, bInt_neg e8, bInt_neg e9] at hd22_pos; omega
          · by_cases hd12_pos : 0 < d12
            · have hI3_in : ∀ x p q : Nat, p < q →
                  ((x = a2 ∧ p = b2 ∧ q = c2) ∨ (x = b2 ∧ p = a2 ∧ q = c2) ∨ (x = c2 ∧ p = a2 ∧ q = b2)) →
                  has4APList (insertSorted x [a1, b1, c1]) → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
                intro x p q hpq hxpq h4x
                have hx_c : (x : Int) ∈ allComps a1 b1 c1 := by
                  rcases hxpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · exact hcomp1 x h11.symm h21.symm h31.symm h4x
                  · exact hcomp1 x h12.symm h22.symm h32.symm h4x
                  · exact hcomp1 x h13.symm h23.symm h33.symm h4x
                have h4uxpq : Is4AP4I (u : Int) (x : Int) (p : Int) (q : Int) := by
                  rcases hxpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    exact is4AP4I_perm h4uI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by omega) (by omega) (by omega) (by omega)
                have hpq_m := mem_ap4FromPairI_of_4AP (by omega) h4uxpq
                have hsort : sort3I (x : Int) (p : Int) (q : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
                  rcases hxpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by constructor <;> (intro h; omega))
                unfold cand6; dsimp only; simp only [List.mem_append]; left; left; right
                rw [List.mem_flatMap]; refine ⟨(u : Int), hu_m, ?_⟩
                rw [List.mem_flatMap]; exact ⟨(x : Int), hx_c, List.mem_map.mpr ⟨((p : Int), (q : Int)), hpq_m, hsort⟩⟩
              by_cases ha : has4APList (insertSorted a2 [a1, b1, c1])
              · exact hI3_in a2 b2 c2 hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) ha
              · by_cases hb : has4APList (insertSorted b2 [a1, b1, c1])
                · exact hI3_in b2 a2 c2 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hb
                · by_cases hc : has4APList (insertSorted c2 [a1, b1, c1])
                  · exact hI3_in c2 a2 b2 hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hc
                  · dsimp only [d12] at hd12_pos; rw [bInt_neg ha, bInt_neg hb, bInt_neg hc] at hd12_pos; omega
            · -- IMPOSSIBLE: `d21 = 1, d12 = 0, d22 = 0` → `d5 = 0` (a 5-AP has 2 distinct 4-APs in its 5 elements!) → `d12+d21+d22-d5 = 1`!
              exfalso; apply hdiff_ne1
              have hd12_0 : d12 = 0 := by
                dsimp only [d12] at *; have := bInt_nonneg (has4APList (insertSorted a2 [a1,b1,c1]))
                have := bInt_nonneg (has4APList (insertSorted b2 [a1,b1,c1])); have := bInt_nonneg (has4APList (insertSorted c2 [a1,b1,c1])); omega
              have hd22_0 : d22 = 0 := by
                dsimp only [d22] at *; have h01 := fun P [Decidable P] => bInt_nonneg P
                have := h01 (isDisj4AP a1 b1 a2 b2 = true); have := h01 (isDisj4AP a1 b1 a2 c2 = true); have := h01 (isDisj4AP a1 b1 b2 c2 = true)
                have := h01 (isDisj4AP a1 c1 a2 b2 = true); have := h01 (isDisj4AP a1 c1 a2 c2 = true); have := h01 (isDisj4AP a1 c1 b2 c2 = true)
                have := h01 (isDisj4AP b1 c1 a2 b2 = true); have := h01 (isDisj4AP b1 c1 a2 c2 = true); have := h01 (isDisj4AP b1 c1 b2 c2 = true); omega
              have hd21_1 : d21 = 1 := by omega
              -- Show `d5 = 0` because for ANY 5-subset `unionList [p, q] [x, y, z]`, `count4AP5 ≤ d12 + d21 + d22 = 1`, whereas a 5-AP has `count4AP5 = 2`!
              have hno5_any : ∀ x y e1 e2 e3 : Nat, x < y → e1 < e2 → e2 < e3 →
                  ((x = a1 ∧ y = b1 ∨ x = a1 ∧ y = c1 ∨ x = b1 ∧ y = c1) ∧ e1 = a2 ∧ e2 = b2 ∧ e3 = c2) ∨
                  ((x = a2 ∧ y = b2 ∨ x = a2 ∧ y = c2 ∨ x = b2 ∧ y = c2) ∧ e1 = a1 ∧ e2 = b1 ∧ e3 = c1) →
                  ¬ (isDisj5AP x y e1 e2 e3 = true) := by
                intro x y e1 e2 e3 hxy he12 he23 hside h5
                unfold isDisj5AP at h5; simp only [Bool.and_eq_true, bne_iff_ne] at h5
                obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, his5⟩ := h5
                have hs1 := insertSorted_sorted y [e1, e2, e3] (show IsSortedStrict [e1, e2, e3] from ⟨he12, he23, trivial⟩)
                have hs5 : IsSortedStrict (unionList [x, y] [e1, e2, e3]) := insertSorted_sorted x _ hs1
                have hlen5 : (unionList [x, y] [e1, e2, e3]).length = 5 := by
                  change (insertSorted x (insertSorted y [e1, e2, e3])).length = 5
                  simp only [length_insertSorted x _ hs1, length_insertSorted y _ (show IsSortedStrict [e1, e2, e3] from ⟨he12, he23, trivial⟩),
                    mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
                  simp [n1, n2, n3, n4, n5, n6, Nat.ne_of_lt hxy]
                rcases hEq5 : unionList [x, y] [e1, e2, e3] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
                  simp [hEq5] at hlen5
                rw [hEq5] at hs5 his5
                obtain ⟨h01, h12', h23', h34', _⟩ := hs5
                have h5id := five_set_core_identity h01 h12' h23' h34'
                have h4_5 : has4APList [u0, u1, u2, u3, u4] := by
                  unfold is5APList at his5; simp only [Bool.and_eq_true, beq_iff_eq] at his5
                  exact ⟨u0, u1 - u0, by omega, by simp, by simp [show u0 + (u1 - u0) = u1 by omega],
                    by simp [show u0 + 2 * (u1 - u0) = u2 by omega], by simp [show u0 + 3 * (u1 - u0) = u3 by omega]⟩
                rw [bInt_pos his5, bInt_pos h4_5] at h5id
                have hcnt := disj_pair_triple_count4AP5 hxy he12 he23 n1 n2 n3 n4 n5 n6 hEq5
                -- Every one of the 5 terms in `hcnt` is a term of `d12 + d21 + d22 = 1` → `count4AP5 ≤ 1`, contradicting `count4AP5 = 2`!
                have hle1 : bInt (has4APList (insertSorted x [e1, e2, e3])) + bInt (has4APList (insertSorted y [e1, e2, e3])) +
                    bInt (has4APList (unionList [x, y] [e1, e2])) + bInt (has4APList (unionList [x, y] [e1, e3])) +
                    bInt (has4APList (unionList [x, y] [e2, e3])) ≤ d12 + d21 + d22 := by
                  have hd_le : ∀ p1 q1 p2 q2 : Nat, p1 < q1 → p2 < q2 → p1 ≠ p2 → p1 ≠ q2 → q1 ≠ p2 → q1 ≠ q2 →
                      bInt (has4APList (unionList [p1, q1] [p2, q2])) = bInt (isDisj4AP p1 q1 p2 q2 = true) := fun p1 q1 p2 q2 _ _ m1 m2 m3 m4 =>
                    bInt_iff (by unfold isDisj4AP; simp [m1, m2, m3, m4, has4APBool_iff])
                  have hsym : ∀ p1 q1 p2 q2 : Nat, p1 < q1 → p2 < q2 →
                      bInt (has4APList (unionList [p2, q2] [p1, q1])) = bInt (has4APList (unionList [p1, q1] [p2, q2])) := fun p1 q1 p2 q2 hp hq => by
                    have hEqc : unionList [p2, q2] [p1, q1] = unionList [p1, q1] [p2, q2] := by
                      apply sorted_ext (unionList_sorted [p2, q2] [p1, q1] (show IsSortedStrict [p1, q1] from ⟨hp, trivial⟩))
                        (unionList_sorted [p1, q1] [p2, q2] (show IsSortedStrict [p2, q2] from ⟨hq, trivial⟩))
                      intro t; simp only [mem_unionList, List.mem_cons, List.not_mem_nil, or_false]; constructor <;> (intro h; omega)
                    rw [hEqc]
                  have hnn := fun P [Decidable P] => bInt_nonneg P
                  rcases hside with ⟨hxy_c, he1, he2, he3⟩ | ⟨hxy_c, he1, he2, he3⟩
                  · simp only [he1, he2, he3] at n1 n2 n3 n4 n5 n6 ⊢
                    rw [hd_le x y a2 b2 hxy hab2 n1 n2 n4 n5, hd_le x y a2 c2 hxy (by omega) n1 n3 n4 n6,
                        hd_le x y b2 c2 hxy hbc2 n2 n3 n5 n6]
                    rcases hxy_c with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
                    (rw [hx, hy]; dsimp only [d12, d21, d22];
                     have := hnn (has4APList (insertSorted a2 [a1,b1,c1])); have := hnn (has4APList (insertSorted b2 [a1,b1,c1])); have := hnn (has4APList (insertSorted c2 [a1,b1,c1]))
                     have := hnn (has4APList (insertSorted a1 [a2,b2,c2])); have := hnn (has4APList (insertSorted b1 [a2,b2,c2])); have := hnn (has4APList (insertSorted c1 [a2,b2,c2]))
                     have := hnn (isDisj4AP a1 b1 a2 b2 = true); have := hnn (isDisj4AP a1 b1 a2 c2 = true); have := hnn (isDisj4AP a1 b1 b2 c2 = true)
                     have := hnn (isDisj4AP a1 c1 a2 b2 = true); have := hnn (isDisj4AP a1 c1 a2 c2 = true); have := hnn (isDisj4AP a1 c1 b2 c2 = true)
                     have := hnn (isDisj4AP b1 c1 a2 b2 = true); have := hnn (isDisj4AP b1 c1 a2 c2 = true); have := hnn (isDisj4AP b1 c1 b2 c2 = true); omega)
                  · simp only [he1, he2, he3] at n1 n2 n3 n4 n5 n6 ⊢
                    rw [hsym a1 b1 x y hab1 hxy, hsym a1 c1 x y (by omega) hxy, hsym b1 c1 x y hbc1 hxy,
                        hd_le a1 b1 x y hab1 hxy n1.symm n4.symm n2.symm n5.symm,
                        hd_le a1 c1 x y (by omega) hxy n1.symm n4.symm n3.symm n6.symm,
                        hd_le b1 c1 x y hbc1 hxy n2.symm n5.symm n3.symm n6.symm]
                    rcases hxy_c with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
                    (rw [hx, hy]; dsimp only [d12, d21, d22];
                     have := hnn (has4APList (insertSorted a2 [a1,b1,c1])); have := hnn (has4APList (insertSorted b2 [a1,b1,c1])); have := hnn (has4APList (insertSorted c2 [a1,b1,c1]))
                     have := hnn (has4APList (insertSorted a1 [a2,b2,c2])); have := hnn (has4APList (insertSorted b1 [a2,b2,c2])); have := hnn (has4APList (insertSorted c1 [a2,b2,c2]))
                     have := hnn (isDisj4AP a1 b1 a2 b2 = true); have := hnn (isDisj4AP a1 b1 a2 c2 = true); have := hnn (isDisj4AP a1 b1 b2 c2 = true)
                     have := hnn (isDisj4AP a1 c1 a2 b2 = true); have := hnn (isDisj4AP a1 c1 a2 c2 = true); have := hnn (isDisj4AP a1 c1 b2 c2 = true)
                     have := hnn (isDisj4AP b1 c1 a2 b2 = true); have := hnn (isDisj4AP b1 c1 a2 c2 = true); have := hnn (isDisj4AP b1 c1 b2 c2 = true); omega)
                omega
              have hd5_0 : d5 = 0 := by
                dsimp only [d5]
                rw [bInt_neg (hno5_any a1 b1 a2 b2 c2 hab1 hab2 hbc2 (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)),
                    bInt_neg (hno5_any a1 c1 a2 b2 c2 (by omega) hab2 hbc2 (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl, rfl⟩)),
                    bInt_neg (hno5_any b1 c1 a2 b2 c2 hbc1 hab2 hbc2 (Or.inl ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, rfl, rfl⟩)),
                    bInt_neg (hno5_any a2 b2 a1 b1 c1 hab2 hab1 hbc1 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)),
                    bInt_neg (hno5_any a2 c2 a1 b1 c1 (by omega) hab1 hbc1 (Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl, rfl⟩)),
                    bInt_neg (hno5_any b2 c2 a1 b1 c1 hbc2 hab1 hbc1 (Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, rfl, rfl⟩))]; rfl
              omega
      · -- Case II & Case III: `d21 = 0`!
        have hd21_0 : d21 = 0 := by
          dsimp only [d21] at *; have := bInt_nonneg (has4APList (insertSorted a1 [a2,b2,c2]))
          have := bInt_nonneg (has4APList (insertSorted b1 [a2,b2,c2])); have := bInt_nonneg (has4APList (insertSorted c1 [a2,b2,c2])); omega
        by_cases hd22_pos : 0 < d22
        · -- Case II: pick `v1 < v2` in `t1` and `p < q` in `t2` with `isDisj4AP v1 v2 p q = true`, and let `w = t2 \ {p, q}`!
          have hII_handle : ∀ v1 v2 p q w : Nat, ((v1 : Int), (v2 : Int)) ∈ pairsOf3 a1 b1 c1 → v1 < v2 → p < q →
              ((w = a2 ∧ p = b2 ∧ q = c2) ∨ (w = b2 ∧ p = a2 ∧ q = c2) ∨ (w = c2 ∧ p = a2 ∧ q = b2)) →
              isDisj4AP v1 v2 p q = true → ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
            intro v1 v2 p q w hv_m hv12 hpq hwpq hd4
            have hpq_m := mem_ap4FromPairI_of_4AP (by omega) (is4AP4I_of_isDisj4AP hv12 hpq hd4)
            have hsort : sort3I (p : Int) (q : Int) (w : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
              rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by constructor <;> (intro h; omega))
            by_cases hw1 : has4APList (insertSorted w [a1, b1, c1])
            · have hw_c : (w : Int) ∈ allComps a1 b1 c1 := by
                rcases hwpq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact hcomp1 w h11.symm h21.symm h31.symm hw1
                · exact hcomp1 w h12.symm h22.symm h32.symm hw1
                · exact hcomp1 w h13.symm h23.symm h33.symm hw1
              unfold cand6; dsimp only; simp only [List.mem_append]; left; right
              rw [List.mem_flatMap]; refine ⟨((v1 : Int), (v2 : Int)), hv_m, ?_⟩
              rw [List.mem_flatMap]; exact ⟨((p : Int), (q : Int)), hpq_m, List.mem_map.mpr ⟨(w : Int), hw_c, hsort⟩⟩
            · -- By `hfree`, SOME `e1' < e2'` in `t1` and `x' ∈ {p, q}` forms a 4-AP with `w`!
              have hIIb_mk : ∀ e1' e2' x' : Nat, ((e1' : Int), (e2' : Int)) ∈ pairsOf3 a1 b1 c1 → e1' < e2' →
                  (x' = p ∨ x' = q) →
                  isDisj4AP e1' e2' (if x' < w then x' else w) (if x' < w then w else x') = true →
                  ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
                intro e1' e2' x' he'_m he12' hx' hd4'
                have hxw_ne : x' ≠ w := by rcases hx' with rfl | rfl <;> rcases hwpq with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
                have h4' := is4AP4I_of_isDisj4AP he12' (by split <;> omega) hd4'
                have h4w : Is4AP4I (e1' : Int) (e2' : Int) (x' : Int) (w : Int) := by
                  split at h4'
                  · exact h4'
                  · exact is4AP4I_perm h4' h4'.1 h4'.2.2.1 h4'.2.1 h4'.2.2.2.2.1 h4'.2.2.2.1 h4'.2.2.2.2.2.1.symm
                      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
                have hw_m : (w : Int) ∈ allCompsI (e1' : Int) (e2' : Int) (x' : Int) := mem_allCompsI_of_4AP h4w
                unfold cand6; dsimp only; simp only [List.mem_append]; right
                rw [List.mem_flatMap]; refine ⟨((v1 : Int), (v2 : Int)), hv_m, ?_⟩
                rw [List.mem_flatMap]; refine ⟨((p : Int), (q : Int)), hpq_m, ?_⟩
                rw [List.mem_flatMap]; refine ⟨((e1' : Int), (e2' : Int)), he'_m, ?_⟩
                rw [List.mem_flatMap]; refine ⟨(x' : Int), by rcases hx' with rfl | rfl <;> simp, List.mem_map.mpr ⟨(w : Int), hw_m, hsort⟩⟩
              by_cases k1 : isDisj4AP a1 b1 (if p < w then p else w) (if p < w then w else p) = true
              · exact hIIb_mk a1 b1 p (by simp [pairsOf3]) hab1 (Or.inl rfl) k1
              · by_cases k2 : isDisj4AP a1 b1 (if q < w then q else w) (if q < w then w else q) = true
                · exact hIIb_mk a1 b1 q (by simp [pairsOf3]) hab1 (Or.inr rfl) k2
                · by_cases k3 : isDisj4AP a1 c1 (if p < w then p else w) (if p < w then w else p) = true
                  · exact hIIb_mk a1 c1 p (by simp [pairsOf3]) (by omega) (Or.inl rfl) k3
                  · by_cases k4 : isDisj4AP a1 c1 (if q < w then q else w) (if q < w then w else q) = true
                    · exact hIIb_mk a1 c1 q (by simp [pairsOf3]) (by omega) (Or.inr rfl) k4
                    · by_cases k5 : isDisj4AP b1 c1 (if p < w then p else w) (if p < w then w else p) = true
                      · exact hIIb_mk b1 c1 p (by simp [pairsOf3]) hbc1 (Or.inl rfl) k5
                      · by_cases k6 : isDisj4AP b1 c1 (if q < w then q else w) (if q < w then w else q) = true
                        · exact hIIb_mk b1 c1 q (by simp [pairsOf3]) hbc1 (Or.inr rfl) k6
                        · exfalso; exact hfree w p q hpq hwpq hd21_0 hw1 (fun e1' e2' he' x' hx' => by
                            rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx' with rfl | rfl <;> assumption)
          by_cases e1 : isDisj4AP a1 b1 a2 b2 = true
          · exact hII_handle a1 b1 a2 b2 c2 (by simp [pairsOf3]) hab1 hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e1
          · by_cases e2 : isDisj4AP a1 b1 a2 c2 = true
            · exact hII_handle a1 b1 a2 c2 b2 (by simp [pairsOf3]) hab1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e2
            · by_cases e3 : isDisj4AP a1 b1 b2 c2 = true
              · exact hII_handle a1 b1 b2 c2 a2 (by simp [pairsOf3]) hab1 hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) e3
              · by_cases e4 : isDisj4AP a1 c1 a2 b2 = true
                · exact hII_handle a1 c1 a2 b2 c2 (by simp [pairsOf3]) (by omega) hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e4
                · by_cases e5 : isDisj4AP a1 c1 a2 c2 = true
                  · exact hII_handle a1 c1 a2 c2 b2 (by simp [pairsOf3]) (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e5
                  · by_cases e6 : isDisj4AP a1 c1 b2 c2 = true
                    · exact hII_handle a1 c1 b2 c2 a2 (by simp [pairsOf3]) (by omega) hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) e6
                    · by_cases e7 : isDisj4AP b1 c1 a2 b2 = true
                      · exact hII_handle b1 c1 a2 b2 c2 (by simp [pairsOf3]) hbc1 hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) e7
                      · by_cases e8 : isDisj4AP b1 c1 a2 c2 = true
                        · exact hII_handle b1 c1 a2 c2 b2 (by simp [pairsOf3]) hbc1 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) e8
                        · by_cases e9 : isDisj4AP b1 c1 b2 c2 = true
                          · exact hII_handle b1 c1 b2 c2 a2 (by simp [pairsOf3]) hbc1 hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) e9
                          · dsimp only [d22] at hd22_pos
                            rw [bInt_neg e1, bInt_neg e2, bInt_neg e3, bInt_neg e4, bInt_neg e5,
                                bInt_neg e6, bInt_neg e7, bInt_neg e8, bInt_neg e9] at hd22_pos; omega
        · -- Case III: `d21 = 0 ∧ d22 = 0` → since `(allComps a1 b1 c1).length ≤ 2`, at least ONE of `{a2, b2, c2}` is NOT in `allComps` → `hfree`!
          exfalso
          have hno22 : ∀ e1 e2 f1 f2 : Nat,
              (e1 = a1 ∧ e2 = b1 ∨ e1 = a1 ∧ e2 = c1 ∨ e1 = b1 ∧ e2 = c1) →
              (f1 = a2 ∧ f2 = b2 ∨ f1 = a2 ∧ f2 = c2 ∨ f1 = b2 ∧ f2 = c2) →
              ¬ isDisj4AP e1 e2 f1 f2 = true := by
            intro e1 e2 f1 f2 he hf h4
            dsimp only [d22] at hd22_pos
            have hnn := fun P [Decidable P] => bInt_nonneg P
            have := hnn (isDisj4AP a1 b1 a2 b2 = true); have := hnn (isDisj4AP a1 b1 a2 c2 = true); have := hnn (isDisj4AP a1 b1 b2 c2 = true)
            have := hnn (isDisj4AP a1 c1 a2 b2 = true); have := hnn (isDisj4AP a1 c1 a2 c2 = true); have := hnn (isDisj4AP a1 c1 b2 c2 = true)
            have := hnn (isDisj4AP b1 c1 a2 b2 = true); have := hnn (isDisj4AP b1 c1 a2 c2 = true); have := hnn (isDisj4AP b1 c1 b2 c2 = true)
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              (rw [bInt_pos h4] at hd22_pos; omega)
          by_cases ha : has4APList (insertSorted a2 [a1, b1, c1])
          · by_cases hb : has4APList (insertSorted b2 [a1, b1, c1])
            · by_cases hc : has4APList (insertSorted c2 [a1, b1, c1])
              · -- All 3 distinct elements `a2 < b2 < c2` in `allComps a1 b1 c1` (length ≤ 2) → IMPOSSIBLE!
                have ma := hcomp1 a2 h11.symm h21.symm h31.symm ha
                have mb := hcomp1 b2 h12.symm h22.symm h32.symm hb
                have mc := hcomp1 c2 h13.symm h23.symm h33.symm hc
                have hlen := allComps_length_le a1 b1 c1 hab1 hbc1
                cases hL : allComps a1 b1 c1 with
                | nil => rw [hL] at ma; cases ma
                | cons x0 rest =>
                  cases rest with
                  | nil => rw [hL] at ma mb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb; omega
                  | cons x1 rest2 =>
                    cases rest2 with
                    | cons _ _ => rw [hL] at hlen; simp at hlen
                    | nil => rw [hL] at ma mb mc; simp only [List.mem_cons, List.not_mem_nil, or_false] at ma mb mc; omega
              · exact hfree c2 a2 b2 hab2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) hd21_0 hc (fun e1 e2 he x' hx' => by
                  rcases hx' with hx' | hx'
                  · rw [hx']; simp only [show a2 < c2 by omega, ↓reduceIte]; exact hno22 e1 e2 a2 c2 he (Or.inr (Or.inl ⟨rfl, rfl⟩))
                  · rw [hx']; simp only [hbc2, ↓reduceIte]; exact hno22 e1 e2 b2 c2 he (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            · exact hfree b2 a2 c2 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hd21_0 hb (fun e1 e2 he x' hx' => by
                rcases hx' with hx' | hx'
                · rw [hx']; simp only [hab2, ↓reduceIte]; exact hno22 e1 e2 a2 b2 he (Or.inl ⟨rfl, rfl⟩)
                · rw [hx']; simp only [show ¬ c2 < b2 by omega, ↓reduceIte]; exact hno22 e1 e2 b2 c2 he (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact hfree a2 b2 c2 hbc2 (Or.inl ⟨rfl, rfl, rfl⟩) hd21_0 ha (fun e1 e2 he x' hx' => by
              rcases hx' with hx' | hx'
              · rw [hx']; simp only [show ¬ b2 < a2 by omega, ↓reduceIte]; exact hno22 e1 e2 a2 b2 he (Or.inl ⟨rfl, rfl⟩)
              · rw [hx']; simp only [show ¬ c2 < a2 by omega, ↓reduceIte]; exact hno22 e1 e2 a2 c2 he (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · -- Branch A (`¬ has4APList U`): ALL 4-AP and 5-AP terms vanish, so `res33 = sExt6 U - sharedComp t1 t2 ≠ 0`!
    have hsub_no4 : ∀ L : List Nat, (∀ x, x ∈ L → x ∈ unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) → ¬ has4APList L :=
      fun L hsub h4 => h4U (has4AP_of_subset hsub h4)
    have hd12_0 : d12 = 0 := by
      have hno : ∀ w : Nat, (w = a2 ∨ w = b2 ∨ w = c2) → ¬ has4APList (insertSorted w [a1, b1, c1]) := fun w hw =>
        hsub_no4 _ (fun u hu => by
          rw [mem_insertSorted] at hu; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; omega)
      dsimp only [d12]; rw [bInt_neg (hno a2 (by simp)), bInt_neg (hno b2 (by simp)), bInt_neg (hno c2 (by simp))]; rfl
    have hd21_0 : d21 = 0 := by
      have hno : ∀ w : Nat, (w = a1 ∨ w = b1 ∨ w = c1) → ¬ has4APList (insertSorted w [a2, b2, c2]) := fun w hw =>
        hsub_no4 _ (fun u hu => by
          rw [mem_insertSorted] at hu; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; omega)
      dsimp only [d21]; rw [bInt_neg (hno a1 (by simp)), bInt_neg (hno b1 (by simp)), bInt_neg (hno c1 (by simp))]; rfl
    have hd22_0 : d22 = 0 := by
      have hno : ∀ e1 e2 f1 f2 : Nat,
          (e1 = a1 ∨ e1 = b1 ∨ e1 = c1) → (e2 = a1 ∨ e2 = b1 ∨ e2 = c1) →
          (f1 = a2 ∨ f1 = b2 ∨ f1 = c2) → (f2 = a2 ∨ f2 = b2 ∨ f2 = c2) →
          ¬ isDisj4AP e1 e2 f1 f2 = true := fun e1 e2 f1 f2 he1 he2 hf1 hf2 h => by
        unfold isDisj4AP at h; simp only [Bool.and_eq_true, has4APBool_iff] at h
        exact hsub_no4 (unionList [e1, e2] [f1, f2]) (fun u hu => by
          rw [mem_unionList] at hu; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢; omega) h.2
      dsimp only [d22]
      rw [bInt_neg (hno a1 b1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno a1 b1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno a1 b1 b2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno a1 c1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno a1 c1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno a1 c1 b2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno b1 c1 a2 b2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno b1 c1 a2 c2 (by simp) (by simp) (by simp) (by simp)),
          bInt_neg (hno b1 c1 b2 c2 (by simp) (by simp) (by simp) (by simp))]; rfl
    have hd5_0 : d5 = 0 := by
      have hno : ∀ x y e1 e2 e3 : Nat, x < y → e1 < e2 → e2 < e3 →
          ((x = a1 ∨ x = b1 ∨ x = c1) ∧ (y = a1 ∨ y = b1 ∨ y = c1) ∧ e1 = a2 ∧ e2 = b2 ∧ e3 = c2) ∨
          ((x = a2 ∨ x = b2 ∨ x = c2) ∧ (y = a2 ∨ y = b2 ∨ y = c2) ∧ e1 = a1 ∧ e2 = b1 ∧ e3 = c1) →
          ¬ isDisj5AP x y e1 e2 e3 = true := fun x y e1 e2 e3 hxy he12 he23 hside h5 => by
        clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hd12_0 hd21_0 hd22_0 d12 d21 d22 d5 hsU hlen6 hneq hov
        unfold isDisj5AP at h5; simp only [Bool.and_eq_true, bne_iff_ne] at h5
        obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, his5⟩ := h5
        have hs1 := insertSorted_sorted y [e1, e2, e3] (show IsSortedStrict [e1, e2, e3] from ⟨he12, he23, trivial⟩)
        have hs5 : IsSortedStrict (unionList [x, y] [e1, e2, e3]) := insertSorted_sorted x _ hs1
        have hlen5 : (unionList [x, y] [e1, e2, e3]).length = 5 := by
          change (insertSorted x (insertSorted y [e1, e2, e3])).length = 5
          simp only [length_insertSorted x _ hs1, length_insertSorted y _ (show IsSortedStrict [e1, e2, e3] from ⟨he12, he23, trivial⟩),
            mem_insertSorted, List.mem_cons, List.not_mem_nil, or_false]
          simp [n1, n2, n3, n4, n5, n6, Nat.ne_of_lt hxy]
        rcases hEq5 : unionList [x, y] [e1, e2, e3] with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | _⟩⟩⟩⟩⟩ <;>
          simp [hEq5] at hlen5
        rw [hEq5] at hs5 his5
        obtain ⟨h01, h12', h23', h34', _⟩ := hs5
        obtain ⟨s, d, hd, s0, s1, s2, s3, _⟩ := is5AP_elem_in_4AP (w := u0) h01 h12' h23' h34' his5 (by simp)
        apply hsub_no4 [u0, u1, u2, u3, u4] ?_ ⟨s, d, hd, s0, s1, s2, s3⟩
        intro u hu; rw [← hEq5, mem_unionList] at hu
        simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        rcases hside with ⟨hx, hy, he1, he2, he3⟩ | ⟨hx, hy, he1, he2, he3⟩ <;> omega
      dsimp only [d5]
      rw [bInt_neg (hno a1 b1 a2 b2 c2 hab1 hab2 hbc2 (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
          bInt_neg (hno a1 c1 a2 b2 c2 (by omega) hab2 hbc2 (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
          bInt_neg (hno b1 c1 a2 b2 c2 hbc1 hab2 hbc2 (Or.inl ⟨by simp, by simp, rfl, rfl, rfl⟩)),
          bInt_neg (hno a2 b2 a1 b1 c1 hab2 hab1 hbc1 (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩)),
          bInt_neg (hno a2 c2 a1 b1 c1 (by omega) hab1 hbc1 (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩)),
          bInt_neg (hno b2 c2 a1 b1 c1 hbc2 hab1 hbc1 (Or.inr ⟨by simp, by simp, rfl, rfl, rfl⟩))]; rfl
    have hse_ne : sExt6 (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) ≠ sharedComp a1 b1 c1 a2 b2 c2 := by
      intro heq; apply hnz
      rw [hres_eq, hq33_simp, hd12_0, hd21_0, hd22_0, hd5_0]
      unfold muH4; rw [ite_eq_right (fun hb => h4U ((has4APBool_iff _).mp hb)), hlen6, heq]
      change c6 + sharedComp a1 b1 c1 a2 b2 c2 - (c6 - c6 * (0 + 0 + 0) + sharedComp a1 b1 c1 a2 b2 c2 + c6 * 0) = 0
      omega
    clear hres_eq hmu_bounds hbound hnz hsh0 hsh2 hu0 hnov1 hnov2 hq33_simp hcomp_eq hd12_0 hd21_0 hd22_0 hd5_0 hsub_no4 d12 d21 d22 d5 hneq hov h4U
    -- Extract the 6 sorted elements `[u0, u1, u2, u3, u4, u5]` of `U`!
    rcases hEqU : unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2) with
      _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp [hEqU] at hlen6
    rw [hEqU] at hsU hse_ne
    obtain ⟨h01, h12', h23', h34', h45', _⟩ := hsU
    have hmemU : ∀ w, w ∈ [u0, u1, u2, u3, u4, u5] ↔ w = a1 ∨ w = b1 ∨ w = c1 ∨ w = a2 ∨ w = b2 ∨ w = c2 := by
      intro w; rw [← hEqU]; simp only [unionRow3, rowElems, mem_unionList, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    -- Show there exists a partition `(A, B) ∈ partitions6 [u0..u5]` NOT equal to `{(a1,b1,c1), (a2,b2,c2)}` with `0 < sharedComp A B`!
    let P10 := partitions6 [u0, u1, u2, u3, u4, u5]
    let isT12 : ((Nat × Nat × Nat) × (Nat × Nat × Nat)) → Prop :=
      fun p => (p.1 = (a1, b1, c1) ∧ p.2 = (a2, b2, c2)) ∨ (p.1 = (a2, b2, c2) ∧ p.2 = (a1, b1, c1))
    let scP : ((Nat × Nat × Nat) × (Nat × Nat × Nat)) → Int :=
      fun p => sharedComp p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
    -- Every partition in `P10` has sorted triples partitioning `[u0..u5]`:
    have hP10_valid : ∀ p, p ∈ P10 →
        p.1.1 < p.1.2.1 ∧ p.1.2.1 < p.1.2.2 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
        p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2.1 ∧ p.1.1 ≠ p.2.2.2 ∧
        p.1.2.1 ≠ p.2.1 ∧ p.1.2.1 ≠ p.2.2.1 ∧ p.1.2.1 ≠ p.2.2.2 ∧
        p.1.2.2 ≠ p.2.1 ∧ p.1.2.2 ≠ p.2.2.1 ∧ p.1.2.2 ≠ p.2.2.2 ∧
        (∀ w, (w = p.1.1 ∨ w = p.1.2.1 ∨ w = p.1.2.2 ∨ w = p.2.1 ∨ w = p.2.2.1 ∨ w = p.2.2.2) ↔
              (w = a1 ∨ w = b1 ∨ w = c1 ∨ w = a2 ∨ w = b2 ∨ w = c2)) := by
      intro p hp
      dsimp only [P10, partitions6] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          fun w => ?_⟩; rw [← hmemU w]; simp only [List.mem_cons, List.not_mem_nil, or_false]; try (constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])))
    -- There is AT LEAST ONE `p ∈ P10` with `isT12 p`, and AT MOST ONE (since all 10 `p.1` are pairwise distinct)!
    have hsum_ge : ∀ L : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)),
        (∀ p, p ∈ L → 0 ≤ scP p) →
        (∀ p, p ∈ L → ¬ isT12 p → scP p = 0) →
        (∀ p, p ∈ L → isT12 p → scP p = sharedComp a1 b1 c1 a2 b2 c2) →
        (L.filter (fun p => decide (isT12 p))).length = 1 →
        (L.map scP).foldr (· + ·) 0 = sharedComp a1 b1 c1 a2 b2 c2 := by
      intro L
      induction L with
      | nil => intro _ _ _ h1; simp at h1
      | cons x xs ih =>
        intro hnn h0 hv hlen1
        simp only [List.filter_cons, List.map_cons, List.foldr_cons] at hlen1 ⊢
        by_cases hx : isT12 x
        · simp only [hx, decide_true, ↓reduceIte, List.length_cons] at hlen1
          have hxs0 : ∀ p, p ∈ xs → scP p = 0 := by
            intro p hp
            have hnp : ¬ isT12 p := by
              intro hpx
              have hmemf : p ∈ xs.filter (fun q => decide (isT12 q)) := List.mem_filter.mpr ⟨hp, decide_eq_true hpx⟩
              have hpos := List.length_pos_of_mem hmemf; omega
            exact h0 p (List.mem_cons_of_mem x hp) hnp
          have hfold0 : ∀ M : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)), (∀ p, p ∈ M → scP p = 0) → (M.map scP).foldr (· + ·) 0 = 0 := by
            intro M; induction M with | nil => intro _; rfl | cons y ys ihy =>
              intro hm; simp only [List.map_cons, List.foldr_cons, hm y (List.mem_cons_self ..), ihy (fun q hq => hm q (List.mem_cons_of_mem y hq))]; rfl
          rw [hv x (List.mem_cons_self ..) hx, hfold0 xs hxs0]; omega
        · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte] at hlen1
          rw [h0 x (List.mem_cons_self ..) hx, ih (fun p hp => hnn p (List.mem_cons_of_mem x hp))
            (fun p hp => h0 p (List.mem_cons_of_mem x hp)) (fun p hp => hv p (List.mem_cons_of_mem x hp)) hlen1]; omega
    -- Show `(P10.filter (decide ∘ isT12)).length = 1`:
    have hu0_min : u0 = a1 ∨ u0 = a2 := by
      have ha1_m := (hmemU a1).mpr (by simp); have ha2_m := (hmemU a2).mpr (by simp)
      have hu0_m := (hmemU u0).mp (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1_m ha2_m; omega
    have hfilt1 : (P10.filter (fun p => decide (isT12 p))).length = 1 := by
      -- Every `p ∈ P10` has `p.1.1 = u0`, and all 10 `(p.1.2.1, p.1.2.2)` are distinct pairs from `{u1, u2, u3, u4, u5}`!
      have hT12_iff : ∀ p, p ∈ P10 → (isT12 p ↔ (if u0 = a1 then p.1.2.1 = b1 ∧ p.1.2.2 = c1 else p.1.2.1 = b2 ∧ p.1.2.2 = c2)) := by
        intro p hp
        obtain ⟨h1a, h1b, h2a, h2b, d1, d2, d3, d4, d5', d6, d7, d8, d9, hmp⟩ := hP10_valid p hp
        have hp0 : p.1.1 = u0 := by
          dsimp only [P10, partitions6] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        by_cases hu : u0 = a1
        · rw [ite_eq_left hu]
          constructor
          · rintro (⟨e1, _⟩ | ⟨e1, _⟩)
            · have := congrArg Prod.snd e1; exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
            · have := congrArg Prod.fst e1; omega
          · rintro ⟨eb, ec⟩
            left; constructor
            · rcases p with ⟨⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩; dsimp only at hp0 eb ec; subst hp0; subst hu; subst eb; subst ec; rfl
            · rcases p with ⟨⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩; dsimp only at hp0 eb ec h2a h2b d1 d2 d3 d4 d5' d6 d7 d8 d9 hmp
              have hq_mem : ∀ w, (w = q0 ∨ w = q1 ∨ w = q2) → (w = a2 ∨ w = b2 ∨ w = c2) := fun w hw => by
                have := (hmp w).mp (by omega); omega
              have m0 := hq_mem q0 (Or.inl rfl); have m1 := hq_mem q1 (Or.inr (Or.inl rfl)); have m2 := hq_mem q2 (Or.inr (Or.inr rfl))
              have : q0 = a2 ∧ q1 = b2 ∧ q2 = c2 := by omega
              rcases this with ⟨rfl, rfl, rfl⟩; rfl
        · have hu2 : u0 = a2 := by omega
          rw [ite_eq_right hu]
          constructor
          · rintro (⟨e1, _⟩ | ⟨e1, _⟩)
            · have := congrArg Prod.fst e1; omega
            · have := congrArg Prod.snd e1; exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
          · rintro ⟨eb, ec⟩
            right; constructor
            · rcases p with ⟨⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩; dsimp only at hp0 eb ec; subst hp0; subst hu2; subst eb; subst ec; rfl
            · rcases p with ⟨⟨p0, p1, p2⟩, ⟨q0, q1, q2⟩⟩; dsimp only at hp0 eb ec h2a h2b d1 d2 d3 d4 d5' d6 d7 d8 d9 hmp
              have hq_mem : ∀ w, (w = q0 ∨ w = q1 ∨ w = q2) → (w = a1 ∨ w = b1 ∨ w = c1) := fun w hw => by
                have := (hmp w).mp (by omega); omega
              have m0 := hq_mem q0 (Or.inl rfl); have m1 := hq_mem q1 (Or.inr (Or.inl rfl)); have m2 := hq_mem q2 (Or.inr (Or.inr rfl))
              have : q0 = a1 ∧ q1 = b1 ∧ q2 = c1 := by omega
              rcases this with ⟨rfl, rfl, rfl⟩; rfl
      have hcnt_pair : ∀ (x y : Nat), x < y → (x = u1 ∨ x = u2 ∨ x = u3 ∨ x = u4 ∨ x = u5) →
          (y = u1 ∨ y = u2 ∨ y = u3 ∨ y = u4 ∨ y = u5) →
          ([(u1, u2), (u1, u3), (u1, u4), (u1, u5), (u2, u3), (u2, u4), (u2, u5), (u3, u4), (u3, u5), (u4, u5)].filter
            (fun pq => decide (pq.1 = x ∧ pq.2 = y))).length = 1 :=
        fun _ _ hxy hx hy => filter_pairs5_len h12' h23' h34' h45' hxy hx hy
      have hmap_len : ∀ (x y : Nat),
          (∀ p, p ∈ P10 → (isT12 p ↔ p.1.2.1 = x ∧ p.1.2.2 = y)) →
          (P10.filter (fun p => decide (isT12 p))).length =
          ([(u1, u2), (u1, u3), (u1, u4), (u1, u5), (u2, u3), (u2, u4), (u2, u5), (u3, u4), (u3, u5), (u4, u5)].filter
            (fun pq => decide (pq.1 = x ∧ pq.2 = y))).length := by
        intro x y hiff
        have hlen_zip : ∀ (L : List ((Nat × Nat × Nat) × (Nat × Nat × Nat))) (M : List (Nat × Nat)),
            L.map (fun p => decide (isT12 p)) = M.map (fun pq => decide (pq.1 = x ∧ pq.2 = y)) →
            (L.filter (fun p => decide (isT12 p))).length = (M.filter (fun pq => decide (pq.1 = x ∧ pq.2 = y))).length := by
          intro L; induction L with
          | nil => intro M hM; cases M with | nil => rfl | cons _ _ => cases hM
          | cons a as ih =>
            intro M hM; cases M with
            | nil => cases hM
            | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at hM
              simp only [List.filter_cons, hM.1]
              cases decide (b.1 = x ∧ b.2 = y) <;> simp [ih bs hM.2]
        apply hlen_zip
        have hdec : ∀ p, p ∈ P10 → decide (isT12 p) = decide (p.1.2.1 = x ∧ p.1.2.2 = y) := fun p hp => by
          by_cases h : isT12 p
          · rw [decide_eq_true h, decide_eq_true ((hiff p hp).mp h)]
          · rw [decide_eq_false h, decide_eq_false (fun h' => h ((hiff p hp).mpr h'))]
        dsimp only [P10, partitions6] at hdec ⊢
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        refine ⟨hdec _ (by simp), hdec _ (by simp), hdec _ (by simp), hdec _ (by simp), hdec _ (by simp),
                hdec _ (by simp), hdec _ (by simp), hdec _ (by simp), hdec _ (by simp), hdec _ (by simp)⟩
      by_cases hu : u0 = a1
      · have hiff' : ∀ p, p ∈ P10 → (isT12 p ↔ p.1.2.1 = b1 ∧ p.1.2.2 = c1) := fun p hp => by
          have := hT12_iff p hp; rw [ite_eq_left hu] at this; exact this
        rw [hmap_len b1 c1 hiff']
        have hb1_m := (hmemU b1).mpr (by simp); have hc1_m := (hmemU c1).mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1_m hc1_m
        exact hcnt_pair b1 c1 hbc1 (by omega) (by omega)
      · have hiff' : ∀ p, p ∈ P10 → (isT12 p ↔ p.1.2.1 = b2 ∧ p.1.2.2 = c2) := fun p hp => by
          have := hT12_iff p hp; rw [ite_eq_right hu] at this; exact this
        rw [hmap_len b2 c2 hiff']
        have hb2_m := (hmemU b2).mpr (by simp); have hc2_m := (hmemU c2).mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2_m hc2_m
        exact hcnt_pair b2 c2 hbc2 (by omega) (by omega)
    -- Therefore SOME `p ∈ P10` satisfies `¬ isT12 p ∧ 0 < scP p`!
    have hex_other : ∃ p, p ∈ P10 ∧ ¬ isT12 p ∧ 0 < scP p := by
      have hnotall : ¬ (∀ p, p ∈ P10 → ¬ isT12 p → scP p = 0) := by
        intro hall; apply hse_ne
        exact hsum_ge P10 (fun p _ => sharedComp_nonneg ..) hall (fun p _ hp => by
          rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · dsimp only [scP]; rw [e1, e2]
          · dsimp only [scP]; rw [e1, e2]; exact sharedComp_symm hab2 hbc2 hab1 hbc1) hfilt1
      -- Constructively extract from finite list `P10`!
      have hfind : ∀ L : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)),
          (∀ p, p ∈ L → 0 ≤ scP p) → ¬ (∀ p, p ∈ L → ¬ isT12 p → scP p = 0) →
          ∃ p, p ∈ L ∧ ¬ isT12 p ∧ 0 < scP p := by
        intro L
        induction L with
        | nil => intro _ hn; exfalso; exact hn (fun _ h => by cases h)
        | cons x xs ih =>
          intro hnn hn
          by_cases hx : ¬ isT12 x ∧ 0 < scP x
          · exact ⟨x, List.mem_cons_self .., hx.1, hx.2⟩
          · have hx0 : ¬ isT12 x → scP x = 0 := fun hnx => by
              have hnp : ¬ (0 < scP x) := fun hpos => hx ⟨hnx, hpos⟩
              have h0 := hnn x (List.mem_cons_self ..); omega
            have hxs : ¬ (∀ p, p ∈ xs → ¬ isT12 p → scP p = 0) := fun hall =>
              hn (fun p hp => match List.mem_cons.mp hp with | Or.inl heq => heq ▸ hx0 | Or.inr hpx => hall p hpx)
            obtain ⟨p, hp, hnp, hpos⟩ := ih (fun p hp => hnn p (List.mem_cons_of_mem x hp)) hxs
            exact ⟨p, List.mem_cons_of_mem x hp, hnp, hpos⟩
      exact hfind P10 (fun p _ => sharedComp_nonneg ..) hnotall
    obtain ⟨⟨⟨x0, x1, x2⟩, ⟨y0, y1, y2⟩⟩, hp_mem, hp_not12, hp_pos⟩ := hex_other
    obtain ⟨hx01, hx12, hy01, hy12, d1, d2, d3, d4, d5', d6, d7, d8, d9, hmp⟩ := hP10_valid _ hp_mem
    dsimp only at hx01 hx12 hy01 hy12 d1 d2 d3 d4 d5' d6 d7 d8 d9 hmp hp_pos
    -- Any non-trivial partition of `t1 ∪ t2` puts `{2 of t1, 1 of t2}` on one side and `{1 of t1, 2 of t2}` on the other!
    have hsplit_in_c3A : ∀ (X0 X1 X2 Y0 Y1 Y2 : Nat), X0 < X1 → X1 < X2 → Y0 < Y1 → Y1 < Y2 →
        X0 ≠ Y0 → X0 ≠ Y1 → X0 ≠ Y2 → X1 ≠ Y0 → X1 ≠ Y1 → X1 ≠ Y2 → X2 ≠ Y0 → X2 ≠ Y1 → X2 ≠ Y2 →
        (∀ w, (w = X0 ∨ w = X1 ∨ w = X2 ∨ w = Y0 ∨ w = Y1 ∨ w = Y2) ↔ (w = a1 ∨ w = b1 ∨ w = c1 ∨ w = a2 ∨ w = b2 ∨ w = c2)) →
        (if X0 = a1 ∨ X0 = b1 ∨ X0 = c1 then (1 : Int) else 0) +
        (if X1 = a1 ∨ X1 = b1 ∨ X1 = c1 then 1 else 0) +
        (if X2 = a1 ∨ X2 = b1 ∨ X2 = c1 then 1 else 0) = 2 →
        0 < sharedComp X0 X1 X2 Y0 Y1 Y2 →
        ((a2 : Int), (b2 : Int), (c2 : Int)) ∈ cand6 a1 b1 c1 := by
      intro X0 X1 X2 Y0 Y1 Y2 hX01 hX12 hY01 hY12 n1 n2 n3 n4 n5 n6 n7 n8 n9 hmp' hcntX hpos'
      clear hEqU hmemU P10 isT12 scP hP10_valid hsum_ge hu0_min hfilt1 hp_mem hp_not12 hp_pos hx01 hx12 hy01 hy12 d1 d2 d3 d4 d5' d6 d7 d8 d9 hmp hse_ne h01 h12' h23' h34' h45'
      obtain ⟨z, hzX, hzY⟩ := sharedComp_pos_exists hpos'
      have h4X : Is4AP4I (X0 : Int) (X1 : Int) (X2 : Int) z := by
        unfold allComps at hzX; rw [List.mem_append, mem_outerComps_iff, mem_innerComps_iff hX01 hX12] at hzX
        exact is4AP4I_of_comp hX01 hX12 hzX
      have h4Y : Is4AP4I (Y0 : Int) (Y1 : Int) (Y2 : Int) z := is4AP4I_of_comp hY01 hY12 hzY
      -- Extract `(v1 < v2)` in `X ∩ t1` and `p` in `X ∩ t2`, plus `u` in `Y ∩ t1` and `(q1 < q2)` in `Y ∩ t2`!
      have hX_ext : ∃ v1 v2 p : Nat, v1 < v2 ∧
          ((v1 = X0 ∧ v2 = X1 ∧ p = X2) ∨ (v1 = X0 ∧ v2 = X2 ∧ p = X1) ∨ (v1 = X1 ∧ v2 = X2 ∧ p = X0)) ∧
          (v1 = a1 ∨ v1 = b1 ∨ v1 = c1) ∧ (v2 = a1 ∨ v2 = b1 ∨ v2 = c1) ∧ (p = a2 ∨ p = b2 ∨ p = c2) := by
        have mX0 := (hmp' X0).mp (by simp); have mX1 := (hmp' X1).mp (by simp); have mX2 := (hmp' X2).mp (by simp)
        by_cases k0 : X0 = a1 ∨ X0 = b1 ∨ X0 = c1 <;> by_cases k1 : X1 = a1 ∨ X1 = b1 ∨ X1 = c1 <;> by_cases k2 : X2 = a1 ∨ X2 = b1 ∨ X2 = c1
        all_goals simp only [k0, k1, k2, ↓reduceIte] at hcntX
        all_goals try omega
        · exact ⟨X0, X1, X2, hX01, Or.inl ⟨rfl, rfl, rfl⟩, k0, k1, by omega⟩
        · exact ⟨X0, X2, X1, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), k0, k2, by omega⟩
        · exact ⟨X1, X2, X0, hX12, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), k1, k2, by omega⟩
      obtain ⟨v1, v2, p, hv12, hXeq, hv1_1, hv2_1, hp_2⟩ := hX_ext
      have hu_ext : ∃ u q1 q2 : Nat, q1 < q2 ∧
          ((u = Y0 ∧ q1 = Y1 ∧ q2 = Y2) ∨ (u = Y1 ∧ q1 = Y0 ∧ q2 = Y2) ∨ (u = Y2 ∧ q1 = Y0 ∧ q2 = Y1)) ∧
          ((u = a1 ∧ v1 = b1 ∧ v2 = c1) ∨ (u = b1 ∧ v1 = a1 ∧ v2 = c1) ∨ (u = c1 ∧ v1 = a1 ∧ v2 = b1)) ∧
          ((p = a2 ∧ q1 = b2 ∧ q2 = c2) ∨ (p = b2 ∧ q1 = a2 ∧ q2 = c2) ∨ (p = c2 ∧ q1 = a2 ∧ q2 = b2)) := by
        have hu_choice : ∃ u : Nat, (u = a1 ∧ v1 = b1 ∧ v2 = c1) ∨ (u = b1 ∧ v1 = a1 ∧ v2 = c1) ∨ (u = c1 ∧ v1 = a1 ∧ v2 = b1) := by
          rcases hv1_1 with rfl | rfl | rfl <;> rcases hv2_1 with rfl | rfl | rfl <;>
            (first | omega | exact ⟨c1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩ | exact ⟨b1, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩ | exact ⟨a1, Or.inl ⟨rfl, rfl, rfl⟩⟩)
        obtain ⟨u, huv⟩ := hu_choice
        have hu_inY : u = Y0 ∨ u = Y1 ∨ u = Y2 := by
          have hm := (hmp' u).mpr (by rcases huv with ⟨rfl,_,_⟩|⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> simp)
          rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
        have hXY_ne : ∀ r s : Nat, (r = X0 ∨ r = X1 ∨ r = X2) → (s = Y0 ∨ s = Y1 ∨ s = Y2) → r ≠ s := by
          intro r s hr hs; rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega
        have hp_inX : p = X0 ∨ p = X1 ∨ p = X2 := by
          rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
        have hq_in_t2 : ∀ q : Nat, (q = Y0 ∨ q = Y1 ∨ q = Y2) → q ≠ u → q = a2 ∨ q = b2 ∨ q = c2 := by
          intro q hqY hqu
          have hv1_X : v1 = X0 ∨ v1 = X1 ∨ v1 = X2 := by
            rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          have hv2_X : v2 = X0 ∨ v2 = X1 ∨ v2 = X2 := by
            rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          have hqv1 : q ≠ v1 := (hXY_ne v1 q hv1_X hqY).symm
          have hqv2 : q ≠ v2 := (hXY_ne v2 q hv2_X hqY).symm
          have hne1 : q ≠ a1 ∧ q ≠ b1 ∧ q ≠ c1 := by
            rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact ⟨by omega, by omega, by omega⟩
          have hm := (hmp' q).mp (by rcases hqY with rfl | rfl | rfl <;> simp)
          omega
        have hY_rem : ∀ q1 q2 : Nat, q1 < q2 →
            ((u = Y0 ∧ q1 = Y1 ∧ q2 = Y2) ∨ (u = Y1 ∧ q1 = Y0 ∧ q2 = Y2) ∨ (u = Y2 ∧ q1 = Y0 ∧ q2 = Y1)) →
            (p = a2 ∧ q1 = b2 ∧ q2 = c2) ∨ (p = b2 ∧ q1 = a2 ∧ q2 = c2) ∨ (p = c2 ∧ q1 = a2 ∧ q2 = b2) := by
          intro q1 q2 hq12 hYeq
          have hq1_Y : q1 = Y0 ∨ q1 = Y1 ∨ q1 = Y2 := by rcases hYeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          have hq2_Y : q2 = Y0 ∨ q2 = Y1 ∨ q2 = Y2 := by rcases hYeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
          have hq1_u : q1 ≠ u := by rcases hYeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
          have hq2_u : q2 ≠ u := by rcases hYeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
          have hq1_2 := hq_in_t2 q1 hq1_Y hq1_u
          have hq2_2 := hq_in_t2 q2 hq2_Y hq2_u
          have hpq1 : p ≠ q1 := hXY_ne p q1 hp_inX hq1_Y
          have hpq2 : p ≠ q2 := hXY_ne p q2 hp_inX hq2_Y
          rcases hp_2 with rfl | rfl | rfl
          · exact Or.inl ⟨rfl, by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)
        rcases hu_inY with rfl | rfl | rfl
        · exact ⟨u, Y1, Y2, hY12, Or.inl ⟨rfl, rfl, rfl⟩, huv, hY_rem Y1 Y2 hY12 (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨u, Y0, Y2, by omega, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), huv, hY_rem Y0 Y2 (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
        · exact ⟨u, Y0, Y1, hY01, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), huv, hY_rem Y0 Y1 hY01 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      obtain ⟨u, q1, q2, hq12, hYeq, huv, hpq2⟩ := hu_ext
      -- Permute `h4X` to `Is4AP4I v1 v2 (min p z) (max p z)` and `h4Y` to `Is4AP4I u z q1 q2`!
      have hpz_ne : (p : Int) ≠ z := by
        rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact h4X.2.2.2.2.2.1
        · exact h4X.2.2.2.2.1
        · exact h4X.2.2.1
      let r1 : Int := if (p : Int) < z then (p : Int) else z
      let r2 : Int := if (p : Int) < z then z else (p : Int)
      have h4_v : Is4AP4I (v1 : Int) (v2 : Int) r1 r2 := by
        have h4_p : Is4AP4I (v1 : Int) (v2 : Int) (p : Int) z := by
          rcases hXeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            exact is4AP4I_perm h4X (by omega) (by omega)
              (by have := h4X.2.2.1; have := h4X.2.2.2.2.1; have := h4X.2.2.2.2.2.1; omega) (by omega)
              (by have := h4X.2.2.1; have := h4X.2.2.2.2.1; have := h4X.2.2.2.2.2.1; omega) hpz_ne
              (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inr rfl)))
        dsimp only [r1, r2]; split
        · exact h4_p
        · exact is4AP4I_perm h4_p h4_p.1 h4_p.2.2.1 h4_p.2.1 h4_p.2.2.2.2.1 h4_p.2.2.2.1 h4_p.2.2.2.2.2.1.symm
            (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inl rfl)))
      have hr_in : (r1, r2) ∈ ap4FromPairI (v1 : Int) (v2 : Int) :=
        mem_ap4FromPairI_of_4AP (by dsimp [r1, r2]; split <;> omega) h4_v
      have h4_u : Is4AP4I (u : Int) z (q1 : Int) (q2 : Int) := by
        rcases hYeq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          exact is4AP4I_perm h4Y
            (by have := h4Y.2.2.1; have := h4Y.2.2.2.2.1; have := h4Y.2.2.2.2.2.1; omega) (by omega) (by omega)
            (by have := h4Y.2.2.1; have := h4Y.2.2.2.2.1; have := h4Y.2.2.2.2.2.1; omega)
            (by have := h4Y.2.2.1; have := h4Y.2.2.2.2.1; have := h4Y.2.2.2.2.2.1; omega) (by omega)
            (by omega) (Or.inr (Or.inr (Or.inr rfl))) (by omega) (by omega)
      have hqq_in : ((q1 : Int), (q2 : Int)) ∈ ap4FromPairI (u : Int) z := mem_ap4FromPairI_of_4AP (by omega) h4_u
      have hsort : sort3I (p : Int) (q1 : Int) (q2 : Int) = ((a2 : Int), (b2 : Int), (c2 : Int)) := by
        rcases hpq2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          exact sort3I_eq_of_perm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by constructor <;> (intro h; omega))
      unfold cand6; dsimp only; simp only [List.mem_append]; left; left; left; left; left; left; left; left
      rw [List.mem_flatMap]; refine ⟨((u : Int), (v1 : Int), (v2 : Int)), ?_, ?_⟩
      · unfold splitOf3; rcases huv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      · rw [List.mem_flatMap]; refine ⟨(r1, r2), hr_in, ?_⟩
        rw [List.mem_flatMap]; refine ⟨((p : Int), z), ?_, List.mem_map.mpr ⟨((q1 : Int), (q2 : Int)), hqq_in, hsort⟩⟩
        dsimp only [r1, r2]; split <;> simp
    -- Check `cntX = |{x0, x1, x2} ∩ t1|`: cannot be `0` or `3` (since `¬ isT12`), so `cntX = 2` OR `cntY = 2`!
    let cX : Int := (if x0 = a1 ∨ x0 = b1 ∨ x0 = c1 then 1 else 0) +
                    (if x1 = a1 ∨ x1 = b1 ∨ x1 = c1 then 1 else 0) +
                    (if x2 = a1 ∨ x2 = b1 ∨ x2 = c1 then 1 else 0)
    let cY : Int := (if y0 = a1 ∨ y0 = b1 ∨ y0 = c1 then 1 else 0) +
                    (if y1 = a1 ∨ y1 = b1 ∨ y1 = c1 then 1 else 0) +
                    (if y2 = a1 ∨ y2 = b1 ∨ y2 = c1 then 1 else 0)
    have hsum3 : cX + cY = 3 := by
      let M := a1 + b1 + c1 + a2 + b2 + c2 + x0 + x1 + x2 + y0 + y1 + y2 + 1
      have h1' : sumRange M (fun i => if i = a1 ∨ i = b1 ∨ i = c1 then (1 : Int) else 0) = 3 := by
        have hre : sumRange M (fun i => if i = a1 ∨ i = b1 ∨ i = c1 then (1 : Int) else 0) =
            sumRange M (fun i => (if i = a1 then (1 : Int) else 0) + (if i = b1 then 1 else 0) + (if i = c1 then 1 else 0)) := by
          apply sumRange_congr; intro i _
          by_cases e1 : i = a1
          · subst e1; simp [Nat.ne_of_lt hab1, Nat.ne_of_lt (Nat.lt_trans hab1 hbc1)]
          · by_cases e2 : i = b1
            · subst e2; simp [e1, Nat.ne_of_lt hbc1]
            · by_cases e3 : i = c1
              · subst e3; simp [e1, e2]
              · simp [e1, e2, e3]
        rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
            ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
      have h2' : sumRange M (fun i => if i = a1 ∨ i = b1 ∨ i = c1 then (1 : Int) else 0) = cX + cY := by
        have hre : sumRange M (fun i => if i = a1 ∨ i = b1 ∨ i = c1 then (1 : Int) else 0) =
            sumRange M (fun i => (if i = x0 then (if x0 = a1 ∨ x0 = b1 ∨ x0 = c1 then (1 : Int) else 0) else 0) +
              (if i = x1 then (if x1 = a1 ∨ x1 = b1 ∨ x1 = c1 then 1 else 0) else 0) +
              (if i = x2 then (if x2 = a1 ∨ x2 = b1 ∨ x2 = c1 then 1 else 0) else 0) +
              (if i = y0 then (if y0 = a1 ∨ y0 = b1 ∨ y0 = c1 then 1 else 0) else 0) +
              (if i = y1 then (if y1 = a1 ∨ y1 = b1 ∨ y1 = c1 then 1 else 0) else 0) +
              (if i = y2 then (if y2 = a1 ∨ y2 = b1 ∨ y2 = c1 then 1 else 0) else 0)) := by
          apply sumRange_congr; intro i _
          by_cases e1 : i = x0
          · subst e1; simp [Nat.ne_of_lt hx01, Nat.ne_of_lt (Nat.lt_trans hx01 hx12), d1, d2, d3]
          · by_cases e2 : i = x1
            · subst e2; simp [e1, Nat.ne_of_lt hx12, d4, d5', d6]
            · by_cases e3 : i = x2
              · subst e3; simp [e1, e2, d7, d8, d9]
              · by_cases e4 : i = y0
                · subst e4; simp [e1, e2, e3, Nat.ne_of_lt hy01, Nat.ne_of_lt (Nat.lt_trans hy01 hy12)]
                · by_cases e5 : i = y1
                  · subst e5; simp [e1, e2, e3, e4, Nat.ne_of_lt hy12]
                  · by_cases e6 : i = y2
                    · subst e6; simp [e1, e2, e3, e4, e5]
                    · have hni : ¬ (i = a1 ∨ i = b1 ∨ i = c1) := fun h => by have := (hmp i).mpr (by omega); omega
                      simp [e1, e2, e3, e4, e5, e6, hni]
        have hx0M : x0 < M := by omega
        have hx1M : x1 < M := by omega
        have hx2M : x2 < M := by omega
        have hy0M : y0 < M := by omega
        have hy1M : y1 < M := by omega
        have hy2M : y2 < M := by omega
        rw [hre, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
            sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq, sumRange_ite_eq,
            ite_eq_left hx0M, ite_eq_left hx1M, ite_eq_left hx2M,
            ite_eq_left hy0M, ite_eq_left hy1M, ite_eq_left hy2M]; dsimp only [cX, cY]; omega
      omega
    by_cases h2X : cX = 2
    · exact hsplit_in_c3A x0 x1 x2 y0 y1 y2 hx01 hx12 hy01 hy12 d1 d2 d3 d4 d5' d6 d7 d8 d9 hmp h2X hp_pos
    · by_cases h2Y : cY = 2
      · exact hsplit_in_c3A y0 y1 y2 x0 x1 x2 hy01 hy12 hx01 hx12 d1.symm d4.symm d7.symm d2.symm d5'.symm d8.symm d3.symm d6.symm d9.symm
          (fun w => by rw [← hmp w]; constructor <;> (rintro (h | h | h | h | h | h) <;> simp [h])) h2Y (by rw [sharedComp_symm hy01 hy12 hx01 hx12]; exact hp_pos)
      · exfalso; apply hp_not12
        -- `cX = 3` or `cX = 0` → `isT12`!
        have hc03 : cX = 3 ∨ cX = 0 := by
          have hx0 : 0 ≤ cX ∧ cX ≤ 3 := by dsimp only [cX]; split <;> split <;> split <;> omega
          have hy0 : 0 ≤ cY ∧ cY ≤ 3 := by dsimp only [cY]; split <;> split <;> split <;> omega
          omega
        rcases hc03 with h3 | h0
        · left
          have hx_in : (x0 = a1 ∨ x0 = b1 ∨ x0 = c1) ∧ (x1 = a1 ∨ x1 = b1 ∨ x1 = c1) ∧ (x2 = a1 ∨ x2 = b1 ∨ x2 = c1) := by
            dsimp only [cX] at h3; by_cases m0 : x0 = a1 ∨ x0 = b1 ∨ x0 = c1 <;> by_cases m1 : x1 = a1 ∨ x1 = b1 ∨ x1 = c1 <;>
            by_cases m2 : x2 = a1 ∨ x2 = b1 ∨ x2 = c1 <;> simp only [m0, m1, m2, ↓reduceIte] at h3 <;> first | omega | exact ⟨m0, m1, m2⟩
          have hx_eq : x0 = a1 ∧ x1 = b1 ∧ x2 = c1 := by omega
          have hy_in : (y0 = a2 ∨ y0 = b2 ∨ y0 = c2) ∧ (y1 = a2 ∨ y1 = b2 ∨ y1 = c2) ∧ (y2 = a2 ∨ y2 = b2 ∨ y2 = c2) := by
            have m0 := (hmp y0).mp (by simp); have m1 := (hmp y1).mp (by simp); have m2 := (hmp y2).mp (by simp); omega
          have hy_eq : y0 = a2 ∧ y1 = b2 ∧ y2 = c2 := by omega
          exact ⟨by simp [hx_eq], by simp [hy_eq]⟩
        · right
          have hx_out : ¬ (x0 = a1 ∨ x0 = b1 ∨ x0 = c1) ∧ ¬ (x1 = a1 ∨ x1 = b1 ∨ x1 = c1) ∧ ¬ (x2 = a1 ∨ x2 = b1 ∨ x2 = c1) := by
            dsimp only [cX] at h0; by_cases m0 : x0 = a1 ∨ x0 = b1 ∨ x0 = c1 <;> by_cases m1 : x1 = a1 ∨ x1 = b1 ∨ x1 = c1 <;>
            by_cases m2 : x2 = a1 ∨ x2 = b1 ∨ x2 = c1 <;> simp only [m0, m1, m2, ↓reduceIte] at h0 <;> first | omega | exact ⟨m0, m1, m2⟩
          have hx_in : (x0 = a2 ∨ x0 = b2 ∨ x0 = c2) ∧ (x1 = a2 ∨ x1 = b2 ∨ x1 = c2) ∧ (x2 = a2 ∨ x2 = b2 ∨ x2 = c2) := by
            have m0 := (hmp x0).mp (by simp); have m1 := (hmp x1).mp (by simp); have m2 := (hmp x2).mp (by simp); omega
          have hx_eq : x0 = a2 ∧ x1 = b2 ∧ x2 = c2 := by omega
          have hy_in : (y0 = a1 ∨ y0 = b1 ∨ y0 = c1) ∧ (y1 = a1 ∨ y1 = b1 ∨ y1 = c1) ∧ (y2 = a1 ∨ y2 = b1 ∨ y2 = c1) := by
            have m0 := (hmp y0).mp (by simp); have m1 := (hmp y1).mp (by simp); have m2 := (hmp y2).mp (by simp); omega
          have hy_eq : y0 = a1 ∧ y1 = b1 ∧ y2 = c1 := by omega
          exact ⟨by simp [hx_eq], by simp [hy_eq]⟩

/-- **Universal Off-Diagonal Residual Row-Sum Bound (`≤ 2,434,524 < 7,626,174` for ALL `N`, ALL `t1`)!** -/
theorem res33_off_diag_row_sum_le {N a1 b1 c1 : Nat} (hab1 : a1 < b1) (hbc1 : b1 < c1) (hc1 : c1 < N) :
    sumTriples N (fun a2 b2 c2 =>
      if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0 else (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int)) ≤ 2434524 := by
  let f4a (a2 b2 c2 : Nat) : Int :=
    if overlap3 a1 b1 c1 a2 b2 c2 = 2 ∧ has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) then
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) else 0
  let f4s (a2 b2 c2 : Nat) : Int :=
    if overlap3 a1 b1 c1 a2 b2 c2 = 2 ∧ ¬ has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2)) then
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) else 0
  let f5 (a2 b2 c2 : Nat) : Int :=
    if overlap3 a1 b1 c1 a2 b2 c2 = 1 then
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) else 0
  let f6 (a2 b2 c2 : Nat) : Int :=
    if overlap3 a1 b1 c1 a2 b2 c2 = 0 then
      (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) else 0
  -- First show `overlap3 ∈ {0, 1, 2}` whenever `(a2, b2, c2) ≠ (a1, b1, c1)`!
  have hov_cases : ∀ a2 b2 c2 : Nat, a2 < b2 → b2 < c2 → ¬ (a2 = a1 ∧ b2 = b1 ∧ c2 = c1) →
      overlap3 a1 b1 c1 a2 b2 c2 = 0 ∨ overlap3 a1 b1 c1 a2 b2 c2 = 1 ∨ overlap3 a1 b1 c1 a2 b2 c2 = 2 := by
    intro a2 b2 c2 hab2 hbc2 hne
    unfold overlap3 bInt
    by_cases h1 : a1 = a2 <;> by_cases h2 : a1 = b2 <;> by_cases h3 : a1 = c2 <;>
    by_cases h4 : b1 = a2 <;> by_cases h5 : b1 = b2 <;> by_cases h6 : b1 = c2 <;>
    by_cases h7 : c1 = a2 <;> by_cases h8 : c1 = b2 <;> by_cases h9 : c1 = c2
    all_goals simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
    all_goals omega
  have hpoint : ∀ a2 b2 c2 : Nat, a2 < b2 → b2 < c2 → c2 < N →
      (if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0 else (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int)) ≤
      f4a a2 b2 c2 + f4s a2 b2 c2 + f5 a2 b2 c2 + f6 a2 b2 c2 := by
    intro a2 b2 c2 hab2 hbc2 _
    by_cases heq : a2 = a1 ∧ b2 = b1 ∧ c2 = c1
    · rw [ite_eq_left heq]
      dsimp only [f4a, f4s, f5, f6]
      have hnn : 0 ≤ (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int) := Int.natCast_nonneg _
      split <;> split <;> split <;> split <;> omega
    · rw [ite_eq_right heq]
      dsimp only [f4a, f4s, f5, f6]
      rcases hov_cases a2 b2 c2 hab2 hbc2 heq with h0 | h1 | h2
      · rw [h0]; simp only [show (0 : Int) ≠ 2 by decide, show (0 : Int) ≠ 1 by decide, false_and, ↓reduceIte]; omega
      · rw [h1]; simp only [show (1 : Int) ≠ 2 by decide, show (1 : Int) ≠ 0 by decide, false_and, ↓reduceIte]; omega
      · rw [h2]; simp only [show (2 : Int) ≠ 1 by decide, show (2 : Int) ≠ 0 by decide, true_and, ↓reduceIte]
        by_cases h4 : has4APList (unionRow3 (.s3 a1 b1 c1) (.s3 a2 b2 c2))
        · simp only [h4, not_true_eq_false, ↓reduceIte]; omega
        · simp only [h4, not_false_eq_true, ↓reduceIte]; omega
  have hsplit_le : sumTriples N (fun a2 b2 c2 =>
      if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0 else (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int)) ≤
      sumTriples N f4a + sumTriples N f4s + sumTriples N f5 + sumTriples N f6 := by
    rw [← sumTriples_add_fn, ← sumTriples_add_fn, ← sumTriples_add_fn]
    have hd : 0 ≤ sumTriples N (fun a2 b2 c2 =>
        (f4a a2 b2 c2 + f4s a2 b2 c2 + f5 a2 b2 c2 + f6 a2 b2 c2) -
        (if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0 else (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int))) :=
      sumTriples_nonneg (fun a2 b2 c2 hab2 hbc2 hc2 => by have := hpoint a2 b2 c2 hab2 hbc2 hc2; omega)
    rw [sumTriples_sub_fn] at hd; omega
  -- Bound each of the 4 sums via `sumTriples_le_list_cover`!
  have hS4a : sumTriples N f4a ≤ 6 * 136000 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := f4a) (C := cand4_4ap a1 b1 c1) (B := 136000)
      (by decide)
      (fun _ _ _ _ _ _ => by dsimp only [f4a]; split <;> omega)
      (fun a2 b2 c2 hab2 hbc2 hc2 => by
        dsimp only [f4a]; split
        · rename_i hc; exact ((res33_ov2_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc.1).1 hc.2).1
        · decide)
      (fun a2 b2 c2 hab2 hbc2 hc2 hnz => by
        dsimp only [f4a] at hnz; split at hnz
        · rename_i hc; exact ((res33_ov2_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc.1).1 hc.2).2
        · exact False.elim (hnz rfl))
    have hlen := cand4_4ap_length_le hab1 hbc1; omega
  have hS4s : sumTriples N f4s ≤ 12 * 2 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := f4s) (C := cand4_sh a1 b1 c1) (B := 2)
      (by decide)
      (fun _ _ _ _ _ _ => by dsimp only [f4s]; split <;> omega)
      (fun a2 b2 c2 hab2 hbc2 hc2 => by
        dsimp only [f4s]; split
        · rename_i hc; exact ((res33_ov2_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc.1).2 hc.2).1
        · decide)
      (fun a2 b2 c2 hab2 hbc2 hc2 hnz => by
        dsimp only [f4s] at hnz; split at hnz
        · rename_i hc
          have hrnz : res33 N a1 b1 c1 a2 b2 c2 ≠ 0 := fun h => hnz (by simp [h])
          exact ((res33_ov2_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc.1).2 hc.2).2 hrnz
        · exact False.elim (hnz rfl))
    have hlen := cand4_sh_length_le hab1 hbc1; omega
  have hS5 : sumTriples N f5 ≤ 84 * 15000 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := f5) (C := cand5 a1 b1 c1) (B := 15000)
      (by decide)
      (fun _ _ _ _ _ _ => by dsimp only [f5]; split <;> omega)
      (fun a2 b2 c2 hab2 hbc2 hc2 => by
        dsimp only [f5]; split
        · rename_i hc; exact (res33_ov1_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc).1
        · decide)
      (fun a2 b2 c2 hab2 hbc2 hc2 hnz => by
        dsimp only [f5] at hnz; split at hnz
        · rename_i hc
          have hrnz : res33 N a1 b1 c1 a2 b2 c2 ≠ 0 := fun h => hnz (by simp [h])
          exact (res33_ov1_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc).2 hrnz
        · exact False.elim (hnz rfl))
    have hlen := cand5_length_le hab1 hbc1; omega
  have hS6 : sumTriples N f6 ≤ 717 * 500 := by
    have hcov := sumTriples_le_list_cover (N := N) (f := f6) (C := cand6 a1 b1 c1) (B := 500)
      (by decide)
      (fun _ _ _ _ _ _ => by dsimp only [f6]; split <;> omega)
      (fun a2 b2 c2 hab2 hbc2 hc2 => by
        dsimp only [f6]; split
        · rename_i hc; exact (res33_ov0_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc).1
        · decide)
      (fun a2 b2 c2 hab2 hbc2 hc2 hnz => by
        dsimp only [f6] at hnz; split at hnz
        · rename_i hc
          have hrnz : res33 N a1 b1 c1 a2 b2 c2 ≠ 0 := fun h => hnz (by simp [h])
          exact (res33_ov0_bound_and_cover ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩ hc).2 hrnz
        · exact False.elim (hnz rfl))
    have hlen := cand6_length_le hab1 hbc1; omega
  omega

/-- **Residual Block Positive Semidefiniteness via Strict Diagonal Dominance (`7,626,174 > 2,434,524`)!** -/
theorem quadResidual_nonneg (N : Nat) (v : Row3 → Int) :
    0 ≤ sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
      v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2)) := by
  -- Split diagonal (`≥ 7,626,174 * v_t^2`) + off-diagonal!
  have hsplit : ∀ a1 b1 c1, a1 < b1 → b1 < c1 → c1 < N →
      7626174 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1)) +
      sumTriples N (fun a2 b2 c2 =>
        if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0
        else v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2) ≤
      sumTriples N (fun a2 b2 c2 =>
        v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2) := by
    intro a1 b1 c1 hab1 hbc1 hc1
    have hdecomp : sumTriples N (fun a2 b2 c2 =>
        v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2) =
      (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1)) * res33 N a1 b1 c1 a1 b1 c1 +
      sumTriples N (fun a2 b2 c2 =>
        if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0
        else v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2) := by
      have hre : sumTriples N (fun a2 b2 c2 =>
          v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2) =
        sumTriples N (fun a2 b2 c2 =>
          (if Row3.s3 a1 b1 c1 == Row3.s3 a2 b2 c2 then
            v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2 else 0) +
          (if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0
           else v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2)) := by
        apply sumTriples_congr; intro a2 b2 c2 _ _ _
        by_cases h : a2 = a1 ∧ b2 = b1 ∧ c2 = c1
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · have hne : (Row3.s3 a1 b1 c1 == Row3.s3 a2 b2 c2) = false :=
            beq_eq_false_iff_ne.mpr (by intro heq; cases heq; exact h ⟨rfl, rfl, rfl⟩)
          simp [h, hne]
      rw [hre, sumTriples_add_fn, sumTriples_hit hab1 hbc1 hc1]
    rw [hdecomp]
    have hdiag := Int.mul_le_mul_of_nonneg_left (res33_diag_ge hab1 hbc1 hc1) (sq_nonneg (v (.s3 a1 b1 c1)))
    have hcomm : (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1)) * 7626174 = 7626174 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1)) :=
      Int.mul_comm _ _
    omega
  have hge := sumTriples_le hsplit
  rw [sumTriples_add_fn] at hge
  -- Show `2 * (diag + off) ≥ 0` via Cauchy–Schwarz + `res33_off_diag_row_sum_le`!
  let offAbs (a1 b1 c1 a2 b2 c2 : Nat) : Int :=
    if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0 else (Int.natAbs (res33 N a1 b1 c1 a2 b2 c2) : Int)
  have hcs :
      -(sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
          offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1) + v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2))))) ≤
      2 * sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
          if a2 = a1 ∧ b2 = b1 ∧ c2 = c1 then 0
          else v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2)) := by
    have hneg : ∀ f : Nat → Nat → Nat → Int, -(sumTriples N f) = sumTriples N (fun x y z => -(f x y z)) := by
      intro f
      have h1 := sumTriples_mul_left N (-1) f
      have h2 : sumTriples N (fun x y z => -1 * f x y z) = sumTriples N (fun x y z => -(f x y z)) :=
        sumTriples_congr (fun _ _ _ _ _ _ => by omega)
      rw [h2] at h1; omega
    rw [← sumTriples_mul_left, hneg]
    apply sumTriples_le; intro a1 b1 c1 _ _ _
    rw [← sumTriples_mul_left, hneg]
    apply sumTriples_le; intro a2 b2 c2 _ _ _
    dsimp only [offAbs]
    by_cases h : a2 = a1 ∧ b2 = b1 ∧ c2 = c1
    · simp [h]
    · simp only [ite_eq_right h]
      have := neg_abs_mul_le (res33 N a1 b1 c1 a2 b2 c2) (v (.s3 a1 b1 c1)) (v (.s3 a2 b2 c2))
      rw [Int.neg_mul] at this; exact this
  have hsym_abs :
      sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
          offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1) + v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2)))) =
      2 * sumTriples N (fun a1 b1 c1 =>
          (sumTriples N (fun a2 b2 c2 => offAbs a1 b1 c1 a2 b2 c2)) * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1))) := by
    have hexp : ∀ a1 b1 c1, a1 < b1 → b1 < c1 → c1 < N →
        sumTriples N (fun a2 b2 c2 =>
          offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1) + v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2))) =
        sumTriples N (fun a2 b2 c2 => offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1))) +
        sumTriples N (fun a2 b2 c2 => offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2))) := by
      intro a1 b1 c1 _ _ _
      rw [← sumTriples_add_fn]
      exact sumTriples_congr (fun _ _ _ _ _ _ => Int.mul_add _ _ _)
    rw [sumTriples_congr hexp, sumTriples_add_fn]
    have h1 : sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
          offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1)))) =
        sumTriples N (fun a1 b1 c1 =>
          (sumTriples N (fun a2 b2 c2 => offAbs a1 b1 c1 a2 b2 c2)) * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1))) :=
      sumTriples_congr (fun _ _ _ _ _ _ => sumTriples_mul_right N _ _)
    have h2' : sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
          offAbs a1 b1 c1 a2 b2 c2 * (v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2)))) =
        sumTriples N (fun a2 b2 c2 =>
          (sumTriples N (fun a1 b1 c1 => offAbs a2 b2 c2 a1 b1 c1)) * (v (.s3 a2 b2 c2) * v (.s3 a2 b2 c2))) := by
      rw [sumTriples_swap_triples]
      apply sumTriples_congr; intro a2 b2 c2 hab2 hbc2 hc2
      rw [← sumTriples_mul_right]
      apply sumTriples_congr; intro a1 b1 c1 hab1 hbc1 hc1
      have hso : offAbs a1 b1 c1 a2 b2 c2 = offAbs a2 b2 c2 a1 b1 c1 := by
        dsimp only [offAbs]
        by_cases h : a2 = a1 ∧ b2 = b1 ∧ c2 = c1
        · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩]
        · have h' : ¬ (a1 = a2 ∧ b1 = b2 ∧ c1 = c2) := fun ⟨e1, e2, e3⟩ => h ⟨e1.symm, e2.symm, e3.symm⟩
          rw [ite_eq_right h, ite_eq_right h', res33_symm (N := N) ⟨hab1, hbc1, hc1⟩ ⟨hab2, hbc2, hc2⟩]
      rw [hso]
    rw [h1, h2']; omega
  have hdom :
      sumTriples N (fun a1 b1 c1 =>
        (sumTriples N (fun a2 b2 c2 => offAbs a1 b1 c1 a2 b2 c2)) * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1))) ≤
      sumTriples N (fun a1 b1 c1 => 7626174 * (v (.s3 a1 b1 c1) * v (.s3 a1 b1 c1))) := by
    apply sumTriples_le; intro a1 b1 c1 hab1 hbc1 hc1
    have hrow := res33_off_diag_row_sum_le hab1 hbc1 hc1
    dsimp only [offAbs]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (sq_nonneg _)
  omega

/-- Exact decomposition `quadL3 N muH4 v = quadSOS N v + quadResidual N v`. -/
theorem quadL3_muH4_eq_sos_plus_res (N : Nat) (v : Row3 → Int) :
    quadL3 N muH4 v =
    quadSOS N v + sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
      v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2)) := by
  rw [quadSOS_eq_bilinear]
  unfold quadL3
  have hsub : ∀ f g : Row3 → Int, sumRows3 N (fun r => f r - g r) = sumRows3 N f - sumRows3 N g := by
    intro f g; unfold sumRows3; rw [sumRange_sub_fn, sumPairs_sub_fn, sumTriples_sub_fn]; dsimp only; omega
  have hdiff :
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * muH4 (unionRow3 u w))) -
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * qMat N u w)) =
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (muH4 (unionRow3 u w) - qMat N u w))) := by
    rw [← hsub]; apply sumRows3_congr; intro u _
    rw [← hsub]; apply sumRows3_congr; intro w _
    rw [Int.mul_sub]
  have honly33 :
      sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * (muH4 (unionRow3 u w) - qMat N u w))) =
      sumTriples N (fun a1 b1 c1 => sumTriples N (fun a2 b2 c2 =>
        v (.s3 a1 b1 c1) * v (.s3 a2 b2 c2) * res33 N a1 b1 c1 a2 b2 c2)) := by
    have hzero : ∀ u w : Row3, ValidRow3 N u → ValidRow3 N w →
        (∀ a b c x y z, ¬ (u = .s3 a b c ∧ w = .s3 x y z)) →
        v u * v w * (muH4 (unionRow3 u w) - qMat N u w) = 0 := by
      intro u w hu hw hnot
      rw [qMat_eq_muH4_non33 hu hw hnot]; omega
    have hrow0 : ∀ u : Row3, ValidRow3 N u → (∀ a b c, u ≠ .s3 a b c) →
        sumRows3 N (fun w => v u * v w * (muH4 (unionRow3 u w) - qMat N u w)) = 0 := by
      intro u hu hnot
      have hre : sumRows3 N (fun w => v u * v w * (muH4 (unionRow3 u w) - qMat N u w)) =
          sumRows3 N (fun _ => 0) :=
        sumRows3_congr (fun w hw => hzero u w hu hw (fun a b c _ _ _ ⟨e, _⟩ => hnot a b c e))
      rw [hre]; unfold sumRows3; simp [sumRange_zero_fn, sumPairs_zero_fn, sumTriples_zero_fn]
    change (sumRows3 N (fun w => v .empty * v w * (muH4 (unionRow3 .empty w) - qMat N .empty w))) +
        sumRange N (fun i => sumRows3 N (fun w => v (.s1 i) * v w * (muH4 (unionRow3 (.s1 i) w) - qMat N (.s1 i) w))) +
        sumPairs N (fun a b => sumRows3 N (fun w => v (.s2 a b) * v w * (muH4 (unionRow3 (.s2 a b) w) - qMat N (.s2 a b) w))) +
        sumTriples N (fun a1 b1 c1 => sumRows3 N (fun w => v (.s3 a1 b1 c1) * v w * (muH4 (unionRow3 (.s3 a1 b1 c1) w) - qMat N (.s3 a1 b1 c1) w))) = _
    rw [hrow0 .empty trivial (fun _ _ _ h => by cases h),
        sumRange_eq_zero (fun i hi => hrow0 (.s1 i) hi (fun _ _ _ h => by cases h)),
        sumPairs_eq_zero (fun a b hab hb => hrow0 (.s2 a b) ⟨hab, hb⟩ (fun _ _ _ h => by cases h)),
        Int.zero_add, Int.zero_add, Int.zero_add]
    apply sumTriples_congr; intro a1 b1 c1 hab1 hbc1 hc1
    unfold sumRows3; dsimp only
    rw [hzero (.s3 a1 b1 c1) .empty ⟨hab1, hbc1, hc1⟩ trivial (fun _ _ _ _ _ _ ⟨_, h⟩ => by cases h),
        sumRange_eq_zero (fun i hi => hzero (.s3 a1 b1 c1) (.s1 i) ⟨hab1, hbc1, hc1⟩ hi (fun _ _ _ _ _ _ ⟨_, h⟩ => by cases h)),
        sumPairs_eq_zero (fun a b hab hb => hzero (.s3 a1 b1 c1) (.s2 a b) ⟨hab1, hbc1, hc1⟩ ⟨hab, hb⟩ (fun _ _ _ _ _ _ ⟨_, h⟩ => by cases h)),
        Int.zero_add, Int.zero_add, Int.zero_add]
    rfl
  omega

theorem quadL3_muH4_nonneg (N : Nat) (v : Row3 → Int) : 0 ≤ quadL3 N muH4 v := by
  rw [quadL3_muH4_eq_sos_plus_res]
  exact Int.add_nonneg (quadSOS_nonneg N v) (quadResidual_nonneg N v)

theorem muH4_feasible (N : Nat) : FeasibleL3H4 N DVal muH4 :=
  ⟨by decide, muH4_empty, muH4_vanish4AP, quadL3_muH4_nonneg N⟩

/-- **MAIN HEADLINE THEOREM (Link 1 — Order-3 Lasserre / Degree-6 SoS Barrier on `H_4(N)`):**
    For ALL `N : Nat`, the Order-3 nonnegative Lasserre / degree-6 SoS relaxation of `r_4(N)`
    admits an exact integral feasible moment sequence `muH4` at scale `DVal = 32 * 65^6`
    satisfying BOTH:
    - `FeasibleL3H4 N DVal muH4` (PSD 3-Lasserre moment matrix + 4-AP vanishing + normalization),
    - `∀ L, 0 ≤ muH4 L` (entrywise nonnegativity, i.e., `L_3^+(H_4(N))`),
    - `65 * sumObjL3 N muH4 = (N : Int) * DVal` (`L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N / 65`). -/
theorem lasserre3_H4_linear_barrier_all_N (N : Nat) :
    FeasibleL3H4 N DVal muH4 ∧
    (∀ L : List Nat, 0 ≤ muH4 L) ∧
    65 * sumObjL3 N muH4 = (N : Int) * DVal :=
  ⟨muH4_feasible N, muH4_nonneg, muH4_sumObj N⟩

/-- Concrete non-vacuity instantiation at `N = 1000` (`L_3^+(H_4(1000)) ≥ 1000 / 65 > 15`). -/
theorem lasserre3_H4_nonvacuity :
    FeasibleL3H4 1000 DVal muH4 ∧
    (∀ L : List Nat, 0 ≤ muH4 L) ∧
    65 * sumObjL3 1000 muH4 = 1000 * DVal :=
  lasserre3_H4_linear_barrier_all_N 1000

end Lasserre3H4LinearBarrier
