/-!
# Universal All-Order Lasserre / Sum-of-Squares Degree Barrier for Szemerédi's Theorem

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Standalone zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(strictly standard axioms `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization
proving an unconditional all-order, all-`k`, all-`N` linear blindness theorem for the Lasserre /
Sum-of-Squares hierarchy on `k`-AP hypergraphs `H_k(N)`:

## Main Theorem (`lasserre_szemeredi_degree_barrier`)
For **every** Lasserre level `r ≥ 2`, **every** progression length `k ≥ 2 * r`, and **every**
interval length `N : Nat`, there exists an explicit integer-scaled degree-`2r` Boolean moment
vector `muSzem r k : List Nat → Int` at denominator `D = 4 ^ (2 * r)` such that:
1. **Normalization & Nonnegativity (`L_r^+`):** `muSzem r k [] = 4 ^ (2 * r)` and
   `0 ≤ muSzem r k S` for every `S`.
2. **Exact `k`-AP Vanishing:** `muSzem r k S = 0` whenever `S` contains a nontrivial `k`-AP.
3. **Full Order-`r` Moment Matrix PSD (`M_r(μ) ⪰ 0`):** For every integer vector
   `v : List Nat → Int` indexed by subsets of `[0, N)` of size `≤ r`,
   `∑_{I, J ∈ B_{≤ r}(N)} v I * v J * muSzem r k (I ∪ J) ≥ 0`.
4. **Every Degree-1 `k`-AP Localizing Matrix PSD (`M_{r-1}((k - 1 - ∑_{p ∈ P} x_p) μ) ⪰ 0`):**
   For every nontrivial `k`-AP `P = {a + j*d : 0 ≤ j < k} ⊆ [0, N)` and every integer vector
   `v : List Nat → Int` indexed by subsets of `[0, N)` of size `≤ r - 1`,
   `∑_{I, J ∈ B_{≤ r-1}(N)} v I * v J * ((k - 1) * μ(I ∪ J) - ∑_{j < k} μ(I ∪ J ∪ {a + j*d})) ≥ 0`.
5. **Exact Constant-Density Objective (`N / 4`):**
   `4 * ∑_{i < N} muSzem r k [i] = N * 4 ^ (2 * r)`, i.e.
   `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / 4`.

Consequently, any Lasserre / Sum-of-Squares refutation of `r_k(N) ≥ N / 4` on `H_k(N)` requires
Sum-of-Squares degree strictly greater than `k` (Lasserre level `r > k / 2`) for every `k ≥ 4`
and every `N : Nat`.

## Proof Architecture (Purely Algebraic Integer Orthogonalization)
1. **Moment Matrix (`M_r(μ) ⪰ 0`):** Using `∑_{S ⊆ I ∩ J} 3^{|S|} = 4^{|I ∩ J|}` and
   `|I| + |J| = |I ∪ J| + |I ∩ J|`, the Bernoulli(`1/4`) moment quadratic form decomposes identically
   as `∑_{|S| < r} 3^{|S|} (∑_{I ⊇ S} 4^{r - |I|} v_I)^2 + 3^r ∑_{|I| = r} v_I^2`. For `k > 2r`,
   no union of two `≤ r`-sets contains a `k`-AP. For `k = 2r`, any `2r`-AP `I ∪ J` forces
   `|I| = |J| = r`, and the first two elements of `I` pin `(a, d)` up to at most `r*(2r - 1)` pairs
   `(p < q < 2r)`; since `r*(2r - 1) ≤ 3^r` for all `r ≥ 2`, integer Cauchy–Schwarz closes `M_r ⪰ 0`.
2. **Localizing Matrices (`M_{r-1}(P) ⪰ 0`):** Since `|I ∪ J ∪ {p}| ≤ 2r - 1 < k`, `muSzem`
   agrees identically with Bernoulli(`1/4`) on `M_{r-1}(P)`. Factoring out `[0, N) \ P` via the
   same orthogonal basis reduces to the `k`-variable identity
   `4(k - 1 - |x|) = (3k - 4) - ∑_{j < k} (4 x_j - 1)`, which in the `Y_S = ∏_{j ∈ S} (4 x_j - 1)`
   basis equals `∑_{|S| ≤ r-2, j ∉ S} 3^{|S|} (c_S - 3 c_{S ∪ {j}})^2` plus strictly nonnegative
   diagonal weights `(2k - 4 - 4|S|) * 3^{|S|} ≥ 0` (for `|S| ≤ r - 2`) and
   `(3k - 5r + 1) * 3^{r-1} ≥ 0` (for `|S| = r - 1`) whenever `k ≥ 2r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreSzemerediBarrier

/-! ## Section 1. Finite Integer Sums & Elementary Inequalities -/

def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl
theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (A B : List α) (f : α → Int) :
    sumList (A ++ B) f = sumList A f + sumList B f := by
  induction A with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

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

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_add, Int.add_mul]
    omega

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  rw [sumList_const, Int.mul_zero]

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

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_zero]

theorem sumList_single {α : Type} [DecidableEq α] {L : List α} {a : α}
    (hnd : L.Nodup) (ha : a ∈ L) (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons y ys ih =>
    have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
    simp only [sumList]
    by_cases hya : y = a
    · subst hya
      rw [ite_eq_left rfl]
      have h0 : sumList ys (fun x => if x = y then f x else 0) = 0 :=
        sumList_eq_zero (fun x hx => by
          have hne : x ≠ y := fun h => hy_not (h ▸ hx)
          rw [ite_eq_right hne])
      omega
    · rw [ite_eq_right hya]
      have ha' : a ∈ ys := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hmem
        · exact False.elim (hya rfl)
        · exact hmem
      rw [ih hys_nd ha']
      omega

theorem sumList_single_zero {α : Type} [DecidableEq α] {L : List α} {a : α}
    (ha : a ∉ L) (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = 0 :=
  sumList_eq_zero (fun x hx => by
    have hne : x ≠ a := fun h => ha (h ▸ hx)
    rw [ite_eq_right hne])

theorem sumList_sq {α : Type} (L : List α) (f : α → Int) :
    sumList L f * sumList L f = sumList L (fun x => sumList L (fun y => f x * f y)) := by
  have h1 : sumList L f * sumList L f = sumList L (fun x => f x * sumList L f) :=
    (sumList_mul_right (sumList L f) L f).symm
  rw [h1]
  apply sumList_congr; intro x _
  rw [← sumList_mul_left]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h
    exact h

theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  have he : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  omega

theorem neg_two_mul_le_sq_add_sq (x y : Int) : -(2 * (x * y)) ≤ x * x + y * y := by
  have h := sq_nonneg (x + y)
  have he : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  omega

theorem sumRange_const (N : Nat) (c : Int) : sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, ih, Int.natCast_add, Int.add_mul]; omega

theorem sumRange_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_sub_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i - g i) = sumRange N f - sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_nonneg {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumRange N f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    simp only [sumRange]; omega

theorem sumRange_swap (A B : Nat) (f : Nat → Nat → Int) :
    sumRange A (fun a => sumRange B (fun b => f a b)) =
    sumRange B (fun b => sumRange A (fun a => f a b)) := by
  induction A with
  | zero =>
    simp only [sumRange]
    symm
    have h0 : sumRange B (fun _ => (0 : Int)) = 0 := by rw [sumRange_const, Int.mul_zero]
    exact h0
  | succ a ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add_fn]

theorem sumRange_eq_sumList_range (N : Nat) (f : Nat → Int) :
    sumRange N f = sumList (List.range N) f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, sumList_append]
    simp only [sumRange, sumList, ih]; omega

/-- Core numeric inequality: `r * (2 * r - 1) ≤ 3 ^ r` for every `r ≥ 2`. -/
theorem pair_count_le_pow3 (r : Nat) (hr : 2 ≤ r) : r * (2 * r - 1) ≤ 3 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    if hm : m = 1 then
      subst hm; decide
    else
      have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have h3 : 3 * (m * (2 * m - 1)) ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 hih
      -- Show `(m + 1) * (2 * m + 1) ≤ 3 * (m * (2 * m - 1))` for `m ≥ 2`
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1]
      have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
      have hstep : (m + 1) * (2 * m + 1) ≤ 3 * (m * (2 * m - 1)) := by
        have e1 : (m + 1) * (2 * m + 1) = 2 * (m * m) + 3 * m + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have : m * (2 * m) = 2 * (m * m) := by ac_rfl
          omega
        have e2 : 3 * (m * (2 * m - 1)) + 3 * m = 6 * (m * m) := by
          have : m * (2 * m - 1) + m = m * (2 * m) := by
            have := Nat.mul_add m (2 * m - 1) 1
            rw [Nat.mul_one, h2m1] at this; exact this.symm
          have hmul : 3 * (m * (2 * m - 1) + m) = 3 * (m * (2 * m)) := congrArg (3 * ·) this
          rw [Nat.mul_add] at hmul
          have h6 : 3 * (m * (2 * m)) = 6 * (m * m) := by
            have : m * (2 * m) = 2 * (m * m) := by ac_rfl
            rw [this, ← Nat.mul_assoc]
          rw [h6] at hmul; exact hmul
        have hsq : 4 * (m * m) ≥ 6 * m + 1 := by
          have hm2' : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
          omega
        omega
      omega

theorem pow_pos_nat (b : Nat) (hb : 0 < b) (e : Nat) : 0 < b ^ e := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

/-! ## Section 2. Strictly Sorted Subsets of `[0, N)`, Union, Intersection, and Enumeration -/

/-- Strictly increasing list of natural numbers (canonical subset representation). -/
def StrictSorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictSorted xs

theorem strictSorted_nodup : ∀ {L : List Nat}, StrictSorted L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: _xs, ⟨hlt, hxs⟩ =>
    List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl x (hlt x hmem), strictSorted_nodup hxs⟩

theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨ha, has⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have hba := hinj b a hfb
    subst hba
    exact ha hb

theorem elem_eq_true_iff_mem {x : Nat} {L : List Nat} : L.elem x = true ↔ x ∈ L := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.elem_cons, List.mem_cons]
    cases h : (x == a) with
    | true =>
      have hxa : x = a := beq_iff_eq.mp h
      simp [hxa]
    | false =>
      have hne : x ≠ a := fun heq => by subst heq; simp at h
      simp [hne]

theorem nodup_length_le {A B : List Nat} (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as iha =>
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => by subst h; exact ha_not hx
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have h1 := iha has_nd hsub'
    have h2 := List.length_erase_of_mem haB
    have h3 : 0 < B.length := List.length_pos_of_mem haB
    simp only [List.length_cons]; omega

theorem strictSorted_ext {A B : List Nat} (hA : StrictSorted A) (hB : StrictSorted B)
    (heq : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List Nat) := (heq b).mpr (List.mem_cons_self ..)
      cases this
  | cons a as ih =>
    cases B with
    | nil =>
      have : a ∈ ([] : List Nat) := (heq a).mp (List.mem_cons_self ..)
      cases this
    | cons b bs =>
      have ha_in : a ∈ b :: bs := (heq a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: as := (heq b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        simp only [List.mem_cons] at ha_in hb_in
        rcases ha_in with rfl | ha_bs
        · rfl
        · rcases hb_in with rfl | hb_as
          · rfl
          · have h1 := hB.1 a ha_bs
            have h2 := hA.1 b hb_as
            omega
      subst hab
      congr 1
      apply ih hA.2 hB.2
      intro x
      constructor
      · intro hx
        have h1 : x ∈ a :: bs := (heq x).mp (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact False.elim (Nat.lt_irrefl x (hA.1 x hx))
        · exact h2
      · intro hx
        have h1 : x ∈ a :: as := (heq x).mpr (List.mem_cons_of_mem a hx)
        simp only [List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact False.elim (Nat.lt_irrefl x (hB.1 x hx))
        · exact h2

/-- Sorted union of two strictly sorted lists. -/
def unionSorted : List Nat → List Nat → List Nat
  | [], B => B
  | A, [] => A
  | a :: as, b :: bs =>
    if a < b then a :: unionSorted as (b :: bs)
    else if b < a then b :: unionSorted (a :: as) bs
    else a :: unionSorted as bs

/-- Sorted intersection of two strictly sorted lists. -/
def interSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs =>
    if a < b then interSorted as (b :: bs)
    else if b < a then interSorted (a :: as) bs
    else a :: interSorted as bs

/-- Insert a single element into a strictly sorted list. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as =>
    if x < a then x :: a :: as
    else if x = a then a :: as
    else a :: insertSorted x as

theorem mem_unionSorted {A B : List Nat} {x : Nat} :
    x ∈ unionSorted A B ↔ x ∈ A ∨ x ∈ B := by
  induction A generalizing B with
  | nil => simp [unionSorted]
  | cons a as iha =>
    induction B with
    | nil => simp [unionSorted]
    | cons b bs ihb =>
      simp only [unionSorted]
      split
      · simp only [List.mem_cons, iha]
        exact ⟨fun h => by rcases h with h1 | h2 | h3 | h4; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h4),
               fun h => by rcases h with (h1 | h2) | (h3 | h4); exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4))⟩
      · split
        · simp only [List.mem_cons, ihb]
          exact ⟨fun h => by rcases h with h1 | (h2 | h3) | h4; exact Or.inr (Or.inl h1); exact Or.inl (Or.inl h2); exact Or.inl (Or.inr h3); exact Or.inr (Or.inr h4),
                 fun h => by rcases h with (h2 | h3) | (h1 | h4); exact Or.inr (Or.inl (Or.inl h2)); exact Or.inr (Or.inl (Or.inr h3)); exact Or.inl h1; exact Or.inr (Or.inr h4)⟩
        · next h1 h2 =>
          have hab : a = b := by omega
          subst hab
          simp only [List.mem_cons, iha]
          exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr h2); exact Or.inr (Or.inr h3),
                 fun h => by rcases h with (h1 | h2) | (h3 | h4); exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inl h3; exact Or.inr (Or.inr h4)⟩

theorem strictSorted_unionSorted {A B : List Nat} (hA : StrictSorted A) (hB : StrictSorted B) :
    StrictSorted (unionSorted A B) := by
  induction A generalizing B with
  | nil => simp only [unionSorted]; exact hB
  | cons a as iha =>
    induction B with
    | nil => simp only [unionSorted]; exact hA
    | cons b bs ihb =>
      simp only [unionSorted]
      split
      · next hlt =>
        refine ⟨?_, iha hA.2 hB⟩
        intro y hy
        rw [mem_unionSorted] at hy
        rcases hy with hy1 | hy2
        · exact hA.1 y hy1
        · simp only [List.mem_cons] at hy2
          rcases hy2 with rfl | hy3
          · exact hlt
          · exact Nat.lt_trans hlt (hB.1 y hy3)
      · split
        · next _ hlt =>
          refine ⟨?_, ihb hB.2⟩
          intro y hy
          rw [mem_unionSorted] at hy
          rcases hy with hy1 | hy2
          · simp only [List.mem_cons] at hy1
            rcases hy1 with rfl | hy3
            · exact hlt
            · exact Nat.lt_trans hlt (hA.1 y hy3)
          · exact hB.1 y hy2
        · next h1 h2 =>
          have hab : a = b := by omega
          subst hab
          refine ⟨?_, iha hA.2 hB.2⟩
          intro y hy
          rw [mem_unionSorted] at hy
          rcases hy with hy1 | hy2
          · exact hA.1 y hy1
          · exact hB.1 y hy2

theorem mem_interSorted {A B : List Nat} (hA : StrictSorted A) (hB : StrictSorted B) {x : Nat} :
    x ∈ interSorted A B ↔ x ∈ A ∧ x ∈ B := by
  induction A generalizing B with
  | nil => simp [interSorted]
  | cons a as iha =>
    induction B with
    | nil => simp [interSorted]
    | cons b bs ihb =>
      simp only [interSorted]
      split
      · next hlt =>
        rw [iha hA.2 hB]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hx1, hx2⟩; exact ⟨Or.inr hx1, hx2⟩
        · rintro ⟨h1 | hx1, h2 | hx2⟩
          · omega
          · subst h1; have := hB.1 x hx2; omega
          · exact ⟨hx1, Or.inl h2⟩
          · exact ⟨hx1, Or.inr hx2⟩
      · split
        · next _ hlt =>
          rw [ihb hB.2]
          simp only [List.mem_cons]
          constructor
          · rintro ⟨hx1, hx2⟩; exact ⟨hx1, Or.inr hx2⟩
          · rintro ⟨h1 | hx1, h2 | hx2⟩
            · omega
            · exact ⟨Or.inl h1, hx2⟩
            · subst h2; have := hA.1 x hx1; omega
            · exact ⟨Or.inr hx1, hx2⟩
        · next h1 h2 =>
          have hab : a = b := by omega
          subst hab
          simp only [List.mem_cons, iha hA.2 hB.2]
          constructor
          · rintro (rfl | ⟨hx1, hx2⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr hx1, Or.inr hx2⟩
          · rintro ⟨h1 | hx1, h2 | hx2⟩
            · exact Or.inl h1
            · exact Or.inl h1
            · exact Or.inl h2
            · exact Or.inr ⟨hx1, hx2⟩

theorem strictSorted_interSorted {A B : List Nat} (hA : StrictSorted A) (hB : StrictSorted B) :
    StrictSorted (interSorted A B) := by
  induction A generalizing B with
  | nil => simp only [interSorted]; trivial
  | cons a as iha =>
    induction B with
    | nil => simp only [interSorted]; trivial
    | cons b bs ihb =>
      simp only [interSorted]
      split
      · exact iha hA.2 hB
      · split
        · exact ihb hB.2
        · next h1 h2 =>
          have hab : a = b := by omega
          subst hab
          refine ⟨?_, iha hA.2 hB.2⟩
          intro y hy
          rw [mem_interSorted hA.2 hB.2] at hy
          exact hA.1 y hy.1

theorem length_union_add_inter {A B : List Nat} :
    (unionSorted A B).length + (interSorted A B).length = A.length + B.length := by
  induction A generalizing B with
  | nil => simp [unionSorted, interSorted]
  | cons a as iha =>
    induction B with
    | nil => simp [unionSorted, interSorted]
    | cons b bs ihb =>
      simp only [unionSorted, interSorted]
      split
      · have h := iha (B := b :: bs)
        simp only [List.length_cons] at h ⊢; omega
      · split
        · simp only [List.length_cons] at ihb ⊢; omega
        · have h := iha (B := bs)
          simp only [List.length_cons] at h ⊢; omega

theorem unionSorted_symm {A B : List Nat} (hA : StrictSorted A) (hB : StrictSorted B) :
    unionSorted A B = unionSorted B A :=
  strictSorted_ext (strictSorted_unionSorted hA hB) (strictSorted_unionSorted hB hA)
    (fun x => by simp only [mem_unionSorted]; exact ⟨Or.symm, Or.symm⟩)

theorem mem_insertSorted {x y : Nat} {L : List Nat} :
    y ∈ insertSorted x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons a as ih =>
    simp only [insertSorted]
    split
    · simp
    · split
      · next _ hxa =>
        subst hxa
        simp only [List.mem_cons]
        exact ⟨fun h => by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2),
               fun h => by rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inl h2; exact Or.inr h3⟩
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
               fun h => by rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)⟩

theorem strictSorted_insertSorted (x : Nat) {L : List Nat} (hL : StrictSorted L) :
    StrictSorted (insertSorted x L) := by
  induction L with
  | nil => exact ⟨(fun _ h => by cases h), trivial⟩
  | cons a as ih =>
    simp only [insertSorted]
    split
    · next hlt =>
      refine ⟨?_, hL⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy2
      · exact hlt
      · exact Nat.lt_trans hlt (hL.1 y hy2)
    · split
      · exact hL
      · next h1 h2 =>
        refine ⟨?_, ih hL.2⟩
        intro y hy
        rw [mem_insertSorted] at hy
        rcases hy with rfl | hy2
        · omega
        · exact hL.1 y hy2

theorem length_insertSorted_le (x : Nat) (L : List Nat) :
    (insertSorted x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertSorted]
  | cons a as ih =>
    simp only [insertSorted]
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]; omega

theorem length_insertSorted_of_not_mem (x : Nat) {L : List Nat} (hn : x ∉ L) :
    (insertSorted x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have hne : x ≠ a := fun h => by subst h; exact hn (List.mem_cons_self ..)
    have hn' : x ∉ as := fun h => hn (List.mem_cons_of_mem a h)
    by_cases hlt : x < a
    · simp only [insertSorted, hlt, ↓reduceIte, List.length_cons]
    · simp only [insertSorted, hlt, hne, ↓reduceIte, List.length_cons, ih hn']

/-- All strictly sorted subsets of `[0, N)` of size `≤ r`. -/
def subsetsLe : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _n + 1, 0 => [[]]
  | n + 1, r + 1 =>
    subsetsLe n (r + 1) ++ (subsetsLe n r).map (fun S => S ++ [n])

theorem strictSorted_append_single {S : List Nat} {n : Nat}
    (hS : StrictSorted S) (hlt : ∀ x ∈ S, x < n) : StrictSorted (S ++ [n]) := by
  induction S with
  | nil => exact ⟨(fun _ h => by cases h), trivial⟩
  | cons a as ih =>
    simp only [List.cons_append]
    refine ⟨?_, ih hS.2 (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy1 | rfl
    · exact hS.1 y hy1
    · exact hlt a (List.mem_cons_self ..)

theorem mem_subsetsLe {N r : Nat} {S : List Nat} :
    S ∈ subsetsLe N r ↔ StrictSorted S ∧ (∀ x ∈ S, x < N) ∧ S.length ≤ r := by
  induction N generalizing r S with
  | zero =>
    simp only [subsetsLe, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
    · rintro ⟨_, hlt, _⟩
      cases S with
      | nil => rfl
      | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ n ihn =>
    cases r with
    | zero =>
      simp only [subsetsLe, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.le_refl 0⟩
      · rintro ⟨_, _, hlen⟩
        cases S with
        | nil => rfl
        | cons _ _ => simp at hlen
    | succ r' =>
      simp only [subsetsLe, List.mem_append, List.mem_map, ihn]
      constructor
      · rintro (⟨hS, hlt, hlen⟩ | ⟨T, ⟨hT, hltT, hlenT⟩, rfl⟩)
        · exact ⟨hS, fun x hx => Nat.lt_succ_of_lt (hlt x hx), hlen⟩
        · refine ⟨strictSorted_append_single hT hltT, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx1 | hxn
            · exact Nat.lt_succ_of_lt (hltT x hx1)
            · subst hxn; exact Nat.lt_succ_self x
          · simp only [List.length_append, List.length_singleton]; omega
      · rintro ⟨hS, hlt, hlen⟩
        if hn : n ∈ S then
          right
          -- Since `S` is strictly sorted and every element is `< n + 1`, `n` is the last element of `S`
          have hlast : ∃ T : List Nat, S = T ++ [n] ∧ StrictSorted T ∧ (∀ x ∈ T, x < n) := by
            clear ihn hlen
            induction S with
            | nil => cases hn
            | cons a as ihas =>
              simp only [List.mem_cons] at hn
              rcases hn with rfl | hnas
              · cases as with
                | nil => exact ⟨[], rfl, trivial, (fun _ h => by cases h)⟩
                | cons b _ =>
                  have h1 := hS.1 b (List.mem_cons_self ..)
                  have h2 := hlt b (List.mem_cons_of_mem n (List.mem_cons_self ..))
                  omega
              · obtain ⟨T, hTeq, hTss, hTlt⟩ := ihas hS.2
                  (fun x hx => hlt x (List.mem_cons_of_mem a hx)) hnas
                refine ⟨a :: T, by rw [hTeq]; rfl, ⟨?_, hTss⟩, ?_⟩
                · intro y hy
                  exact hS.1 y (by rw [hTeq]; exact List.mem_append_left [n] hy)
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hxT
                  · exact hS.1 n hnas
                  · exact hTlt x hxT
          obtain ⟨T, rfl, hTss, hTlt⟩ := hlast
          refine ⟨T, ⟨hTss, hTlt, ?_⟩, rfl⟩
          simp only [List.length_append, List.length_singleton] at hlen; omega
        else
          left
          refine ⟨hS, ?_, hlen⟩
          intro x hx
          have hxn := hlt x hx
          have hne : x ≠ n := fun h => hn (h ▸ hx)
          omega

theorem nodup_subsetsLe (N r : Nat) : (subsetsLe N r).Nodup := by
  induction N generalizing r with
  | zero => simp [subsetsLe]
  | succ n ihn =>
    cases r with
    | zero => simp [subsetsLe]
    | succ r' =>
      simp only [subsetsLe]
      rw [List.nodup_append]
      refine ⟨ihn (r' + 1), ?_, ?_⟩
      · exact nodup_map (fun _ _ h => List.append_cancel_right h) (ihn r')
      · intro S hS1 T hT2 hEq
        subst hEq
        simp only [List.mem_map] at hT2
        obtain ⟨U, _, rfl⟩ := hT2
        have hlt := (mem_subsetsLe.mp hS1).2.1 n (List.mem_append_right U (List.mem_singleton_self n))
        omega

/-- All strictly sorted subsets of `L` (for any strictly sorted `L`). -/
def allSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => allSubsets xs ++ (allSubsets xs).map (x :: ·)

theorem mem_allSubsets {L S : List Nat} (hL : StrictSorted L) :
    S ∈ allSubsets L ↔ StrictSorted S ∧ ∀ x ∈ S, x ∈ L := by
  induction L generalizing S with
  | nil =>
    simp only [allSubsets, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, fun _ h => by cases h⟩
    · rintro ⟨_, hsub⟩
      cases S with
      | nil => rfl
      | cons a _ => cases hsub a (List.mem_cons_self ..)
  | cons a as ih =>
    simp only [allSubsets, List.mem_append, List.mem_map, ih hL.2]
    constructor
    · rintro (⟨hS, hsub⟩ | ⟨T, ⟨hT, hsubT⟩, rfl⟩)
      · exact ⟨hS, fun y hy => List.mem_cons_of_mem a (hsub y hy)⟩
      · refine ⟨⟨fun y hy => hL.1 y (hsubT y hy), hT⟩, ?_⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy2
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (hsubT y hy2)
    · rintro ⟨hS, hsub⟩
      cases S with
      | nil => left; exact ⟨trivial, fun _ h => by cases h⟩
      | cons b bs =>
        have hb := hsub b (List.mem_cons_self ..)
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hbas
        · right
          refine ⟨bs, ⟨hS.2, ?_⟩, rfl⟩
          intro y hy
          have hyin := hsub y (List.mem_cons_of_mem b hy)
          simp only [List.mem_cons] at hyin
          rcases hyin with rfl | hyas
          · exact False.elim (Nat.lt_irrefl y (hS.1 y hy))
          · exact hyas
        · left
          refine ⟨hS, ?_⟩
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hybs
          · exact hbas
          · have hyin := hsub y (List.mem_cons_of_mem b hybs)
            simp only [List.mem_cons] at hyin
            rcases hyin with rfl | hyas
            · have h1 := hL.1 b hbas
              have h2 := hS.1 y hybs
              omega
            · exact hyas

theorem nodup_allSubsets (L : List Nat) (hL : StrictSorted L) : (allSubsets L).Nodup := by
  induction L with
  | nil => simp [allSubsets]
  | cons a as ih =>
    simp only [allSubsets]
    rw [List.nodup_append]
    refine ⟨ih hL.2, ?_, ?_⟩
    · exact nodup_map (fun _ _ h => (List.cons.inj h).2) (ih hL.2)
    · intro S hS1 T hT2 hEq
      subst hEq
      simp only [List.mem_map] at hT2
      obtain ⟨U, _, rfl⟩ := hT2
      have ha_as := (mem_allSubsets hL.2).mp hS1 |>.2 a (List.mem_cons_self ..)
      exact Nat.lt_irrefl a (hL.1 a ha_as)

/-- Crucial 5-line binomial identity: `∑_{S ⊆ L} 3^{|S|} = 4^{|L|}`. -/
theorem sum_pow3_allSubsets (L : List Nat) :
    sumList (allSubsets L) (fun S => (3 ^ S.length : Int)) = (4 ^ L.length : Int) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [allSubsets, sumList_append, sumList_map, List.length_cons]
    have hmul : sumList (allSubsets as) (fun x => (3 ^ (x.length + 1) : Int)) =
        3 * sumList (allSubsets as) (fun x => (3 ^ x.length : Int)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro S _
      rw [Int.pow_succ, Int.mul_comm]
    rw [hmul, ih, Int.pow_succ]
    omega

/-- Decidable subset predicate for lists. -/
def isSubsetBool (S I : List Nat) : Bool :=
  S.all (fun x => I.elem x)

theorem isSubsetBool_eq_true {S I : List Nat} :
    isSubsetBool S I = true ↔ ∀ x ∈ S, x ∈ I := by
  simp only [isSubsetBool, List.all_eq_true, elem_eq_true_iff_mem]

/-- Equivalence between summing `3^{|S|}` over `S ∈ subsetsLe N r` with `S ⊆ I ∩ J`
    and `4^{|I ∩ J|}` (for `I, J ∈ subsetsLe N r`). -/
theorem sum_pow3_subsetsLe_inter {N r : Nat} {I J : List Nat}
    (hI : I ∈ subsetsLe N r) (hJ : J ∈ subsetsLe N r) :
    sumList (subsetsLe N r) (fun S =>
      if isSubsetBool S I && isSubsetBool S J then (3 ^ S.length : Int) else 0) =
    (4 ^ (interSorted I J).length : Int) := by
  have ⟨hIss, hIlt, hIlen⟩ := mem_subsetsLe.mp hI
  have ⟨hJss, _, _⟩ := mem_subsetsLe.mp hJ
  let K := interSorted I J
  have hKss : StrictSorted K := strictSorted_interSorted hIss hJss
  -- Every `S ∈ allSubsets K` lies in `subsetsLe N r`
  have hsub_in : ∀ S ∈ allSubsets K, S ∈ subsetsLe N r := by
    intro S hS
    have ⟨hSss, hSK⟩ := (mem_allSubsets hKss).mp hS
    apply mem_subsetsLe.mpr
    refine ⟨hSss, ?_, ?_⟩
    · intro x hx
      have hxI := ((mem_interSorted hIss hJss).mp (hSK x hx)).1
      exact hIlt x hxI
    · have hS_sub_I : ∀ x ∈ S, x ∈ I := fun x hx => ((mem_interSorted hIss hJss).mp (hSK x hx)).1
      have hlen_le : S.length ≤ I.length := nodup_length_le (strictSorted_nodup hSss) hS_sub_I
      omega
  -- Prove equality of the two sums over `Nodup` lists with identical nonzero support
  have hiff : ∀ S ∈ subsetsLe N r,
      (isSubsetBool S I && isSubsetBool S J) = true ↔ S ∈ allSubsets K := by
    intro S hS
    have hSss := (mem_subsetsLe.mp hS).1
    simp only [Bool.and_eq_true, isSubsetBool_eq_true, mem_allSubsets hKss]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hSss, fun x hx => (mem_interSorted hIss hJss).mpr ⟨h1 x hx, h2 x hx⟩⟩
    · rintro ⟨_, hSK⟩
      exact ⟨fun x hx => ((mem_interSorted hIss hJss).mp (hSK x hx)).1,
             fun x hx => ((mem_interSorted hIss hJss).mp (hSK x hx)).2⟩
  -- General helper: if `L1, L2` are `Nodup`, `L2 ⊆ L1`, and `f` vanishes outside `L2`, then `sumList L1 f = sumList L2 f`.
  have hfilter : ∀ (L1 L2 : List (List Nat)) (f : List Nat → Int),
      L1.Nodup → L2.Nodup → (∀ x ∈ L2, x ∈ L1) → (∀ x ∈ L1, x ∉ L2 → f x = 0) →
      sumList L1 f = sumList L2 f := by
    intro L1 L2 f h1 h2 hsub hzero
    -- Expand `sumList L2 (fun y => sumList L1 (fun x => if x = y then f x else 0))`
    have hl : sumList L2 f = sumList L2 (fun y => sumList L1 (fun x => if x = y then f x else 0)) :=
      sumList_congr (fun y hy => (sumList_single h1 (hsub y hy) f).symm)
    rw [hl, sumList_swap]
    symm
    apply sumList_congr; intro x hx
    if hx2 : x ∈ L2 then
      have hcomm : sumList L2 (fun y => if x = y then f x else 0) =
                   sumList L2 (fun y => if y = x then f x else 0) :=
        sumList_congr (fun y _ => by by_cases h : x = y <;> simp [h, eq_comm])
      rw [hcomm, sumList_single h2 hx2 (fun _ => f x)]
    else
      have hcomm : sumList L2 (fun y => if x = y then f x else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : x ≠ y := fun h => hx2 (h ▸ hy)
          rw [ite_eq_right hne])
      rw [hcomm, hzero x hx hx2]
  rw [hfilter (subsetsLe N r) (allSubsets K) _ (nodup_subsetsLe N r) (nodup_allSubsets K hKss)
      hsub_in (fun S hS hnot => by
        have hfalse : (isSubsetBool S I && isSubsetBool S J) = false := by
          cases hb : (isSubsetBool S I && isSubsetBool S J) with
          | false => rfl
          | true => exact False.elim (hnot ((hiff S hS).mp hb))
        simp [hfalse])]
  have hcongrK : sumList (allSubsets K) (fun S =>
      if isSubsetBool S I && isSubsetBool S J then (3 ^ S.length : Int) else 0) =
      sumList (allSubsets K) (fun S => (3 ^ S.length : Int)) :=
    sumList_congr (fun S hS => by
      have ht : (isSubsetBool S I && isSubsetBool S J) = true := (hiff S (hsub_in S hS)).mpr hS
      simp [ht])
  rw [hcongrK]
  exact sum_pow3_allSubsets K

/-! ## Section 3. Exact Bernoulli(`1/4`) Moment Matrix Orthogonal Identity -/

/-- Integer-scaled Bernoulli(`1/4`) degree-`2r` moment vector at denominator `D = 4^(2r)`. -/
def muBern (r : Nat) (S : List Nat) : Int :=
  if S.length ≤ 2 * r then (4 ^ (2 * r - S.length) : Int) else 0

/-- Exact algebraic orthogonal decomposition of the Order-`r` Bernoulli(`1/4`) moment matrix:
    `∑_{I, J ∈ B_{≤ r}(N)} v_I v_J 4^{2r - |I ∪ J|} = ∑_{S ∈ B_{≤ r}(N)} 3^{|S|} (∑_{I ⊇ S} 4^{r - |I|} v_I)^2`. -/
theorem bernoulli_quad_eq_sos (N r : Nat) (v : List Nat → Int) :
    sumList (subsetsLe N r) (fun I =>
      sumList (subsetsLe N r) (fun J =>
        v I * v J * muBern r (unionSorted I J))) =
    sumList (subsetsLe N r) (fun S =>
      (3 ^ S.length : Int) *
        (sumList (subsetsLe N r) (fun I =>
          if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0) *
         sumList (subsetsLe N r) (fun I =>
          if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0))) := by
  -- Expand the square on the RHS and swap sums!
  have hrhs :
      sumList (subsetsLe N r) (fun S =>
        (3 ^ S.length : Int) *
          (sumList (subsetsLe N r) (fun I =>
            if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0) *
           sumList (subsetsLe N r) (fun I =>
            if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0))) =
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J =>
          v I * v J * ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) *
            sumList (subsetsLe N r) (fun S =>
              if isSubsetBool S I && isSubsetBool S J then (3 ^ S.length : Int) else 0)))) := by
    have h1 : ∀ S ∈ subsetsLe N r,
        (3 ^ S.length : Int) *
          (sumList (subsetsLe N r) (fun I =>
            if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0) *
           sumList (subsetsLe N r) (fun I =>
            if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0)) =
        sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J =>
            v I * v J * ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) *
              (if isSubsetBool S I && isSubsetBool S J then (3 ^ S.length : Int) else 0)))) := by
      intro S _
      rw [sumList_sq, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      cases hSI : isSubsetBool S I <;> cases hSJ : isSubsetBool S J <;> simp
      ac_rfl
    rw [sumList_congr h1, sumList_swap]
    apply sumList_congr; intro I _
    rw [sumList_swap]
    apply sumList_congr; intro J _
    rw [← sumList_mul_left, ← sumList_mul_left]
  rw [hrhs]
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  rw [sum_pow3_subsetsLe_inter hI hJ]
  have hIlen := (mem_subsetsLe.mp hI).2.2
  have hJlen := (mem_subsetsLe.mp hJ).2.2
  have hlen := length_union_add_inter (A := I) (B := J)
  have hule : (unionSorted I J).length ≤ 2 * r := by omega
  unfold muBern
  rw [ite_eq_left hule]
  congr 1
  -- Pure exponent arithmetic: `(r - |I|) + (r - |J|) + |I ∩ J| = 2*r - |I ∪ J|`
  rw [← Int.pow_add, ← Int.pow_add]
  congr 1
  omega

/-- Split the exact Bernoulli(`1/4`) SOS identity into `< r` squares plus the exact top-level
    diagonal `3^r * ∑_{|I| = r} v_I^2`. -/
theorem bernoulli_quad_ge_top_diag (N r : Nat) (v : List Nat → Int) :
    (3 ^ r : Int) * sumList (subsetsLe N r) (fun I =>
        if I.length = r then v I * v I else 0) ≤
    sumList (subsetsLe N r) (fun I =>
      sumList (subsetsLe N r) (fun J =>
        v I * v J * muBern r (unionSorted I J))) := by
  rw [bernoulli_quad_eq_sos, ← sumList_mul_left]
  apply sumList_le; intro S hS
  have hSlen := (mem_subsetsLe.mp hS).2.2
  if hSr : S.length = r then
    rw [ite_eq_left hSr, hSr]
    -- When `|S| = r`, the ONLY `I ∈ subsetsLe N r` with `S ⊆ I` is `I = S` itself!
    have huniq : sumList (subsetsLe N r) (fun I =>
          if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0) = v S := by
      have hcongr : ∀ I ∈ subsetsLe N r,
          (if isSubsetBool S I then (4 ^ (r - I.length) : Int) * v I else 0) =
          (if I = S then v I else 0) := by
        intro I hI
        have ⟨hIss, _, hIlen⟩ := mem_subsetsLe.mp hI
        have hSss := (mem_subsetsLe.mp hS).1
        if hSI : isSubsetBool S I = true then
          have hsub := isSubsetBool_eq_true.mp hSI
          -- `S ⊆ I`, `S.Nodup`, `I.Nodup`, `I.length ≤ r = S.length` => `I = S`!
          have hI_eq_S : I = S := by
            apply strictSorted_ext hIss hSss
            intro x
            constructor
            · intro hxI
              -- If `x ∉ S`, then `x :: S` has length `r + 1 ≤ I.length ≤ r`, contradiction!
              if hxS : x ∈ S then
                exact hxS
              else
                have hnd : (x :: S).Nodup := List.nodup_cons.mpr ⟨hxS, strictSorted_nodup hSss⟩
                have hsub2 : ∀ y ∈ (x :: S), y ∈ I := by
                  intro y hy
                  simp only [List.mem_cons] at hy
                  rcases hy with rfl | hyS
                  · exact hxI
                  · exact hsub y hyS
                have hcontra := nodup_length_le hnd hsub2
                simp only [List.length_cons] at hcontra; omega
            · exact hsub x
          subst hI_eq_S
          simp [hSI, hSr]
        else
          have hSI_f : isSubsetBool S I = false := Bool.eq_false_iff.mpr hSI
          have hne : I ≠ S := by
            intro heq; subst heq
            have : isSubsetBool I I = true := isSubsetBool_eq_true.mpr (fun _ hx => hx)
            rw [hSI_f] at this; cases this
          simp [hSI_f, hne]
      rw [sumList_congr hcongr, sumList_single (nodup_subsetsLe N r) hS v]
    rw [huniq]
    exact Int.le_refl _
  else
    rw [ite_eq_right hSr, Int.mul_zero]
    exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (sq_nonneg _)

/-! ## Section 4. `k`-AP Predicate, Exact Order-`r` Lasserre Model, and `M_r(μ) ⪰ 0` -/

/-- `S` contains a nontrivial `k`-term arithmetic progression (`d > 0`). -/
def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ j : Nat, j < k → a + j * d ∈ S

/-- Decidable Boolean check for `HasKAP k S` (for `k ≥ 2`). -/
def hasKAPBool (k : Nat) (S : List Nat) : Bool :=
  S.any (fun a =>
    S.any (fun b =>
      (a < b) && ((List.range k).all (fun j => S.elem (a + j * (b - a))))))

theorem hasKAPBool_eq_true {k : Nat} (hk : 2 ≤ k) {S : List Nat} :
    hasKAPBool k S = true ↔ HasKAP k S := by
  simp only [hasKAPBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, elem_eq_true_iff_mem]
  constructor
  · rintro ⟨a, _, b, _, hab, hall⟩
    exact ⟨a, b - a, by omega, hall⟩
  · rintro ⟨a, d, hd, hall⟩
    refine ⟨a, ?_, a + d, ?_, by omega, ?_⟩
    · have h0 := hall 0 (by omega); simpa using h0
    · have h1 := hall 1 (by omega); simpa using h1
    · intro j hj
      have hsub : a + d - a = d := by omega
      rw [hsub]; exact hall j hj

/-- Integer-scaled Order-`r` Lasserre moment vector for `H_k(N)`:
    `muSzem r k S = 0` if `HasKAP k S`, else `4^(2r - |S|)` (for `|S| ≤ 2r`). -/
def muSzem (r k : Nat) (S : List Nat) : Int :=
  if hasKAPBool k S then 0 else muBern r S

theorem muSzem_nonneg (r k : Nat) (S : List Nat) : 0 ≤ muSzem r k S := by
  unfold muSzem muBern
  split
  · exact Int.le_refl 0
  · split
    · exact Int.pow_nonneg (by decide)
    · exact Int.le_refl 0

theorem muSzem_empty (r k : Nat) (_hk : 2 ≤ k) : muSzem r k [] = (4 ^ (2 * r) : Int) := by
  unfold muSzem muBern
  have hno : hasKAPBool k [] = false := by simp [hasKAPBool]
  simp [hno]

theorem muSzem_kap_zero {r k : Nat} (hk : 2 ≤ k) {S : List Nat} (h : HasKAP k S) :
    muSzem r k S = 0 := by
  unfold muSzem
  rw [(hasKAPBool_eq_true hk).mpr h]; rfl

theorem muSzem_singleton (r k i : Nat) (hr : 1 ≤ r) (_hk : 2 ≤ k) :
    muSzem r k [i] = (4 ^ (2 * r - 1) : Int) := by
  unfold muSzem muBern
  have hno : hasKAPBool k [i] = false := by simp [hasKAPBool]
  have h1 : (1 : Nat) ≤ 2 * r := by omega
  rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, h1]

/-- Exact Order-`r` Lasserre feasibility on the `k`-AP hypergraph `H_k(N)`, enforcing:
    1. `D > 0` and `μ [] = D`,
    2. exact `k`-AP vanishing `HasKAP k S → μ S = 0`,
    3. full Order-`r` moment matrix PSD `M_r(μ) ⪰ 0`,
    4. every degree-1 `k`-AP localizing matrix PSD `M_{r-1}((k - 1 - ∑_{p ∈ P} x_p) μ) ⪰ 0`. -/
structure FeasibleLasserreR (k r N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  kap_zero : ∀ S : List Nat, StrictSorted S → (∀ x ∈ S, x < N) → HasKAP k S → μ S = 0
  psd : ∀ v : List Nat → Int,
    0 ≤ sumList (subsetsLe N r) (fun I =>
      sumList (subsetsLe N r) (fun J => v I * v J * μ (unionSorted I J)))
  loc_psd : ∀ a d : Nat, 0 < d → a + (k - 1) * d < N →
    ∀ v : List Nat → Int,
      0 ≤ sumList (subsetsLe N (r - 1)) (fun I =>
        sumList (subsetsLe N (r - 1)) (fun J =>
          v I * v J *
            (((k - 1 : Nat) : Int) * μ (unionSorted I J) -
             sumRange k (fun j => μ (insertSorted (a + j * d) (unionSorted I J))))))

/-- Sum objective `∑_{i < N} μ [i]`. -/
def sumObjR (N : Nat) (μ : List Nat → Int) : Int :=
  sumRange N (fun i => μ [i])

/-- **Degree Bound for `2r`-APs Containing an `r`-Subset (`r ≥ 2`):**
    For any strictly sorted `I` of size `r ≥ 2`, there are at most `r * (2 * r - 1)` subsets
    `J ∈ subsetsLe N r` of size `r` such that `I ∪ J` contains a nontrivial `2r`-AP. -/
theorem ap2r_neighbor_count_le {N r : Nat} (hr : 2 ≤ r) {I : List Nat}
    (hI : I ∈ subsetsLe N r) (hIlen : I.length = r) :
    sumList (subsetsLe N r) (fun J =>
      if J.length = r && hasKAPBool (2 * r) (unionSorted I J) then (1 : Int) else 0) ≤
    ((r * (2 * r - 1) : Nat) : Int) := by
  have ⟨hIss, _, _⟩ := mem_subsetsLe.mp hI
  -- Extract the first two elements `x0 < x1` of `I` (since `I.length = r ≥ 2`)
  match I, hI, hIlen, hIss with
  | [], _, hIlen, _ => simp at hIlen; omega
  | [_], _, hIlen, _ => simp at hIlen; omega
  | x0 :: x1 :: rest, hI, hIlen, hIss =>
    have hx01 : x0 < x1 := hIss.1 x1 (List.mem_cons_self ..)
    -- Every valid `J` determines a unique pair `(p, q)` with `p < q < 2*r` where `x0 = a + p*d, x1 = a + q*d`
    -- Conversely, each `(p, q)` with `p < q < 2*r` pins `J` uniquely!
    let pinPQ (p q : Nat) (J : List Nat) : Prop :=
      J.length = r ∧
      ∃ a d : Nat, 0 < d ∧
        (∀ j, j < 2 * r → a + j * d ∈ unionSorted (x0 :: x1 :: rest) J) ∧
        x0 = a + p * d ∧ x1 = a + q * d
    -- First show `pinPQ p q` pins `J` uniquely among `subsetsLe N r`!
    have hpin_uniq : ∀ p q, p < q → q < 2 * r →
        ∀ J1 J2, J1 ∈ subsetsLe N r → J2 ∈ subsetsLe N r →
          pinPQ p q J1 → pinPQ p q J2 → J1 = J2 := by
      intro p q hpq hq J1 J2 hJ1 hJ2 ⟨h1len, a1, d1, hd1, hall1, hx0_1, hx1_1⟩ ⟨h2len, a2, d2, hd2, hall2, hx0_2, hx1_2⟩
      -- `d1 = d2` and `a1 = a2`
      have hd_eq : d1 = d2 := by
        have h1 : (q - p) * d1 = x1 - x0 := by
          rw [Nat.sub_mul]; omega
        have h2 : (q - p) * d2 = x1 - x0 := by
          rw [Nat.sub_mul]; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - p) (h1.trans h2.symm)
      subst hd_eq
      have ha_eq : a1 = a2 := by omega
      subst ha_eq
      -- Both `unionSorted I J1` and `unionSorted I J2` have size `≤ 2*r`, are `Nodup`, and contain the
      -- `2*r` distinct elements `{a1 + j * d1 : j < 2*r}`! So BOTH equal that exact `2*r`-element set,
      -- AND `I` and `J1` (resp. `J2`) are disjoint (since `|I| = r`, `|J| = r`, `|I ∪ J| = 2*r`)!
      have hJ1ss := (mem_subsetsLe.mp hJ1).1
      have hJ2ss := (mem_subsetsLe.mp hJ2).1
      have hU1ss := strictSorted_unionSorted hIss hJ1ss
      have hU2ss := strictSorted_unionSorted hIss hJ2ss
      -- Build the list `AP = (List.range (2*r)).map (fun j => a1 + j * d1)`
      let AP := (List.range (2 * r)).map (fun j => a1 + j * d1)
      have hAP_nd : AP.Nodup :=
        nodup_map (fun j1 j2 heq => by
          have : j1 * d1 = j2 * d1 := by omega
          exact Nat.eq_of_mul_eq_mul_right hd1 this) List.nodup_range
      have hAP_len : AP.length = 2 * r := by simp [AP]
      -- Helper: if `A.Nodup`, `B.Nodup`, `A ⊆ B`, `B.length ≤ A.length`, then `∀ x, x ∈ B ↔ x ∈ A` and `B.length = A.length`
      have hcard_eq : ∀ (A B : List Nat), A.Nodup → B.Nodup → (∀ x ∈ A, x ∈ B) → B.length ≤ A.length →
          (∀ x, x ∈ B ↔ x ∈ A) ∧ B.length = A.length := by
        intro A B hAnd hBnd hsub hle
        have hge := nodup_length_le hAnd hsub
        have heqlen : B.length = A.length := by omega
        refine ⟨fun x => ⟨fun hxB => ?_, hsub x⟩, heqlen⟩
        if hxA : x ∈ A then exact hxA
        else
          have hnd2 : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxA, hAnd⟩
          have hsub2 : ∀ y ∈ (x :: A), y ∈ B := by
            intro y hy; simp only [List.mem_cons] at hy
            rcases hy with rfl | hyA
            · exact hxB
            · exact hsub y hyA
          have hcontra := nodup_length_le hnd2 hsub2
          simp only [List.length_cons] at hcontra; omega
      have hU1_le : (unionSorted (x0 :: x1 :: rest) J1).length ≤ AP.length := by
        have hlen := length_union_add_inter (A := x0 :: x1 :: rest) (B := J1)
        rw [hAP_len]; omega
      have hU2_le : (unionSorted (x0 :: x1 :: rest) J2).length ≤ AP.length := by
        have hlen := length_union_add_inter (A := x0 :: x1 :: rest) (B := J2)
        rw [hAP_len]; omega
      have hAP_sub1 : ∀ x ∈ AP, x ∈ unionSorted (x0 :: x1 :: rest) J1 := by
        intro x hx; simp only [AP, List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx; exact hall1 j hj
      have hAP_sub2 : ∀ x ∈ AP, x ∈ unionSorted (x0 :: x1 :: rest) J2 := by
        intro x hx; simp only [AP, List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx; exact hall2 j hj
      have ⟨hU1_iff, hU1_len⟩ := hcard_eq AP _ hAP_nd (strictSorted_nodup hU1ss) hAP_sub1 hU1_le
      have ⟨hU2_iff, hU2_len⟩ := hcard_eq AP _ hAP_nd (strictSorted_nodup hU2ss) hAP_sub2 hU2_le
      -- Intersections are empty!
      have hint1 : (interSorted (x0 :: x1 :: rest) J1).length = 0 := by
        have hlen := length_union_add_inter (A := x0 :: x1 :: rest) (B := J1)
        rw [hU1_len, hAP_len] at hlen; omega
      have hint2 : (interSorted (x0 :: x1 :: rest) J2).length = 0 := by
        have hlen := length_union_add_inter (A := x0 :: x1 :: rest) (B := J2)
        rw [hU2_len, hAP_len] at hlen; omega
      have hdisj1 : ∀ x, x ∈ (x0 :: x1 :: rest) → x ∉ J1 := by
        intro x hxI hxJ
        have hmem := (mem_interSorted hIss hJ1ss).mpr ⟨hxI, hxJ⟩
        have hpos := List.length_pos_of_mem hmem; omega
      have hdisj2 : ∀ x, x ∈ (x0 :: x1 :: rest) → x ∉ J2 := by
        intro x hxI hxJ
        have hmem := (mem_interSorted hIss hJ2ss).mpr ⟨hxI, hxJ⟩
        have hpos := List.length_pos_of_mem hmem; omega
      apply strictSorted_ext hJ1ss hJ2ss
      intro x
      constructor
      · intro hx1
        have hxAP : x ∈ AP := (hU1_iff x).mp (mem_unionSorted.mpr (Or.inr hx1))
        have hxU2 : x ∈ unionSorted (x0 :: x1 :: rest) J2 := (hU2_iff x).mpr hxAP
        rcases mem_unionSorted.mp hxU2 with hxI | hx2
        · exact False.elim (hdisj1 x hxI hx1)
        · exact hx2
      · intro hx2
        have hxAP : x ∈ AP := (hU2_iff x).mp (mem_unionSorted.mpr (Or.inr hx2))
        have hxU1 : x ∈ unionSorted (x0 :: x1 :: rest) J1 := (hU1_iff x).mpr hxAP
        rcases mem_unionSorted.mp hxU1 with hxI | hx1
        · exact False.elim (hdisj2 x hxI hx2)
        · exact hx1
    -- Construct a decidable boolean indicator `hitPQ p q J` for each `p < q < 2*r`!
    -- Given `p < q < 2*r`: `d = (x1 - x0) / (q - p)`, check `(q - p) * d = x1 - x0`, `p * d ≤ x0`,
    -- `a = x0 - p * d`, and all `a + j*d ∈ I ∪ J`!
    let hitPQ (p q : Nat) (J : List Nat) : Bool :=
      let diff := q - p
      if hdiff : diff = 0 then false
      else
        let d := (x1 - x0) / diff
        (0 < d) && (diff * d == x1 - x0) && (p * d <= x0) && (J.length == r) &&
        ((List.range (2 * r)).all (fun j => (unionSorted (x0 :: x1 :: rest) J).elem (x0 - p * d + j * d)))
    have hhit_sound : ∀ p q J, p < q → q < 2 * r → hitPQ p q J = true → pinPQ p q J := by
      intro p q J hpq hq hhit
      dsimp only [hitPQ] at hhit
      have hne : q - p ≠ 0 := by omega
      rw [dite_eq_right hne] at hhit
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        List.mem_range, elem_eq_true_iff_mem] at hhit
      obtain ⟨⟨⟨⟨hdpos, hmul⟩, hle⟩, hlen⟩, hall⟩ := hhit
      refine ⟨hlen, x0 - p * ((x1 - x0) / (q - p)), (x1 - x0) / (q - p), hdpos, hall, ?_, ?_⟩
      · omega
      · have hqmul : q * ((x1 - x0) / (q - p)) = p * ((x1 - x0) / (q - p)) + (q - p) * ((x1 - x0) / (q - p)) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
    -- Every `J` with `J.length = r ∧ hasKAPBool (2*r) (I ∪ J)` satisfies `hitPQ p q J = true` for some `p < q < 2*r`!
    have hhit_complete : ∀ J ∈ subsetsLe N r,
        (J.length = r && hasKAPBool (2 * r) (unionSorted (x0 :: x1 :: rest) J)) = true →
        ∃ q, q < 2 * r ∧ ∃ p, p < q ∧ hitPQ p q J = true := by
      intro J hJ hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hJlen, hkapb⟩ := hcond
      have ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true (by omega : 2 ≤ 2 * r)).mp hkapb
      -- Just as above, `unionSorted I J` has `≤ 2*r` elements and contains the `2*r` distinct elements `a + j*d`,
      -- so EVERY element of `I ∪ J` (in particular `x0` and `x1`) equals `a + j*d` for some `j < 2*r`!
      let AP := (List.range (2 * r)).map (fun j => a + j * d)
      have hAP_nd : AP.Nodup :=
        nodup_map (fun j1 j2 heq => Nat.eq_of_mul_eq_mul_right hd (by omega)) List.nodup_range
      have hU_le : (unionSorted (x0 :: x1 :: rest) J).length ≤ AP.length := by
        have hlen := length_union_add_inter (A := x0 :: x1 :: rest) (B := J)
        have hAP_len : AP.length = 2 * r := by simp [AP]
        omega
      have hAP_sub : ∀ x ∈ AP, x ∈ unionSorted (x0 :: x1 :: rest) J := by
        intro x hx; simp only [AP, List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx; exact hall j hj
      have hmem_AP : ∀ x ∈ unionSorted (x0 :: x1 :: rest) J, x ∈ AP := by
        intro x hxU
        if hxAP : x ∈ AP then exact hxAP
        else
          have hnd2 : (x :: AP).Nodup := List.nodup_cons.mpr ⟨hxAP, hAP_nd⟩
          have hsub2 : ∀ y ∈ (x :: AP), y ∈ unionSorted (x0 :: x1 :: rest) J := by
            intro y hy; simp only [List.mem_cons] at hy
            rcases hy with rfl | hyA
            · exact hxU
            · exact hAP_sub y hyA
          have hcontra := nodup_length_le hnd2 hsub2
          simp only [List.length_cons] at hcontra; omega
      have hx0_AP : x0 ∈ AP := hmem_AP x0 (mem_unionSorted.mpr (Or.inl (List.mem_cons_self ..)))
      have hx1_AP : x1 ∈ AP := hmem_AP x1 (mem_unionSorted.mpr (Or.inl (List.mem_cons_of_mem x0 (List.mem_cons_self ..))))
      simp only [AP, List.mem_map, List.mem_range] at hx0_AP hx1_AP
      obtain ⟨p, hp, hxp⟩ := hx0_AP
      obtain ⟨q, hq, hxq⟩ := hx1_AP
      have hpq : p < q := by
        have hlt : p * d < q * d := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      refine ⟨q, hq, p, hpq, ?_⟩
      dsimp only [hitPQ]
      have hne : q - p ≠ 0 := by omega
      rw [dite_eq_right hne]
      have hdiv : (x1 - x0) / (q - p) = d := by
        have hmul : x1 - x0 = (q - p) * d := by rw [Nat.sub_mul]; omega
        rw [hmul, Nat.mul_div_cancel_left d (by omega)]
      rw [hdiv]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
        List.mem_range, elem_eq_true_iff_mem]
      refine ⟨⟨⟨⟨hd, ?_⟩, ?_⟩, hJlen⟩, ?_⟩
      · rw [Nat.sub_mul]; omega
      · omega
      · intro j hj
        have ha_eq : x0 - p * d = a := by omega
        rw [ha_eq]; exact hall j hj
    -- Pointwise bound each `J` by `∑_{q < 2r} ∑_{p < q} (if hitPQ p q J then 1 else 0)`
    have hpt : ∀ J ∈ subsetsLe N r,
        (if J.length = r && hasKAPBool (2 * r) (unionSorted (x0 :: x1 :: rest) J) then (1 : Int) else 0) ≤
        sumRange (2 * r) (fun q => sumRange q (fun p => if hitPQ p q J then (1 : Int) else 0)) := by
      intro J hJ
      cases hc : (J.length = r && hasKAPBool (2 * r) (unionSorted (x0 :: x1 :: rest) J)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> omega))
      | true =>
        simp only [↓reduceIte]
        obtain ⟨q0, hq0, p0, hp0, hhit0⟩ := hhit_complete J hJ hc
        -- Lower bound double sum by its `(q0, p0)` term `1`
        have hge_single : ∀ (K k0 : Nat) (f : Nat → Int), k0 < K → (∀ i, i < K → 0 ≤ f i) →
            f k0 ≤ sumRange K f := by
          intro K
          induction K with
          | zero => intro _ _ hk0 _; omega
          | succ m ih =>
            intro k0 f hk0 hnn
            simp only [sumRange]
            if hkm : k0 = m then
              subst hkm
              have := sumRange_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
              omega
            else
              have h1 := ih k0 f (by omega) (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
              have h2 := hnn m (Nat.lt_succ_self m)
              omega
        have hinner : (1 : Int) ≤ sumRange q0 (fun p => if hitPQ p q0 J then (1 : Int) else 0) := by
          have h1 := hge_single q0 p0 (fun p => if hitPQ p q0 J then (1 : Int) else 0) hp0
            (fun _ _ => by split <;> omega)
          rw [ite_eq_left hhit0] at h1; exact h1
        have houter := hge_single (2 * r) q0
          (fun q => sumRange q (fun p => if hitPQ p q J then (1 : Int) else 0)) hq0
          (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> omega))
        omega
    -- Swap `sumList` with `sumRange` twice, and use `hpin_uniq` (each `(p, q)` hits `≤ 1` list `J`!)
    have hswapLR : ∀ (L : List (List Nat)) (K : Nat) (f : List Nat → Nat → Int),
        sumList L (fun J => sumRange K (fun k => f J k)) =
        sumRange K (fun k => sumList L (fun J => f J k)) := by
      intro L K f
      induction K with
      | zero => simp [sumRange, sumList_zero]
      | succ m ih => simp only [sumRange, sumList_add, ih]
    have hsum_le1 : ∀ p q, p < q → q < 2 * r →
        sumList (subsetsLe N r) (fun J => if hitPQ p q J then (1 : Int) else 0) ≤ 1 := by
      intro p q hpq hq
      have huniq_hit : ∀ J1 J2, J1 ∈ subsetsLe N r → J2 ∈ subsetsLe N r →
          hitPQ p q J1 = true → hitPQ p q J2 = true → J1 = J2 :=
        fun J1 J2 h1 h2 hh1 hh2 =>
          hpin_uniq p q hpq hq J1 J2 h1 h2 (hhit_sound p q J1 hpq hq hh1) (hhit_sound p q J2 hpq hq hh2)
      -- General helper: if `L.Nodup` and `P` holds on at most 1 element of `L`, sum of indicator is `≤ 1`
      have aux : ∀ (L : List (List Nat)) (P : List Nat → Bool),
          L.Nodup → (∀ a b, a ∈ L → b ∈ L → P a = true → P b = true → a = b) →
          sumList L (fun x => if P x then (1 : Int) else 0) ≤ 1 := by
        intro L P hnd hU
        induction L with
        | nil => simp [sumList]
        | cons x xs ih =>
          have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [sumList]
          cases hPx : P x with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
            exact ih hxs_nd (fun a b ha hb => hU a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))
          | true =>
            simp only [↓reduceIte]
            have h0 : sumList xs (fun y => if P y then (1 : Int) else 0) = 0 :=
              sumList_eq_zero (fun y hy => by
                cases hPy : P y with
                | false => rfl
                | true =>
                  have heq := hU x y (List.mem_cons_self ..) (List.mem_cons_of_mem x hy) hPx hPy
                  exact False.elim (hx_not (heq ▸ hy)))
            omega
      exact aux (subsetsLe N r) (hitPQ p q) (nodup_subsetsLe N r) huniq_hit
    have hstep1 := sumList_le hpt
    rw [hswapLR] at hstep1
    have hstep2 : sumRange (2 * r) (fun q => sumList (subsetsLe N r) (fun J =>
          sumRange q (fun p => if hitPQ p q J then (1 : Int) else 0))) ≤
        sumRange (2 * r) (fun q => (q : Int)) := by
      have hle_fn : ∀ (K : Nat) (f g : Nat → Int), (∀ i, i < K → f i ≤ g i) →
          sumRange K f ≤ sumRange K g := by
        intro K f g hfg
        induction K with
        | zero => exact Int.le_refl 0
        | succ m ih =>
          simp only [sumRange]
          have h1 := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
          have h2 := hfg m (Nat.lt_succ_self m)
          omega
      apply hle_fn; intro q hq
      rw [hswapLR]
      have hq' := hle_fn q (fun p => sumList (subsetsLe N r) (fun J => if hitPQ p q J then (1 : Int) else 0))
        (fun _ => 1) (fun p hp => hsum_le1 p q hp hq)
      rw [sumRange_const] at hq'; omega
    -- Closed-form triangular sum `∑_{q < 2r} q = r * (2r - 1)`
    have htri : ∀ m : Nat, 2 * sumRange m (fun q => (q : Int)) = (m : Int) * ((m : Int) - 1) := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ t ih =>
        simp only [sumRange, Int.mul_add, ih, Int.natCast_add, Int.natCast_one]
        have h1 : ((t : Int) + 1) * ((t : Int) + 1 - 1) = (t : Int) * (t : Int) + (t : Int) := by
          have : (t : Int) + 1 - 1 = (t : Int) := by omega
          rw [this, Int.add_mul, Int.one_mul]
        have h2 : (t : Int) * ((t : Int) - 1) = (t : Int) * (t : Int) - (t : Int) := by
          rw [Int.mul_sub, Int.mul_one]
        omega
    have htri2r := htri (2 * r)
    have h2r : ((2 * r : Nat) : Int) * (((2 * r : Nat) : Int) - 1) =
        2 * ((r * (2 * r - 1) : Nat) : Int) := by
      have h1 : (((2 * r : Nat) : Int) - 1) = ((2 * r - 1 : Nat) : Int) := by omega
      have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
      rw [h1, h2, ← Int.natCast_mul, ← Int.natCast_mul]
      congr 1; ac_rfl
    omega

/-- **Part 1 of Main Theorem: Full Order-`r` Moment Matrix PSD (`M_r(muSzem r k) ⪰ 0`)**
    for EVERY `r ≥ 2`, EVERY `k ≥ 2 * r`, and EVERY `N : Nat`! -/
theorem muSzem_moment_psd {k r : Nat} (hr : 2 ≤ r) (hk : 2 * r ≤ k) (N : Nat) (v : List Nat → Int) :
    0 ≤ sumList (subsetsLe N r) (fun I =>
      sumList (subsetsLe N r) (fun J => v I * v J * muSzem r k (unionSorted I J))) := by
  -- Split `muSzem = muBern - delta`, where `delta(I, J) = 1` iff `k = 2*r ∧ |I|=|J|=r ∧ HasKAP (2r) (I ∪ J)`!
  let delta (I J : List Nat) : Int := muBern r (unionSorted I J) - muSzem r k (unionSorted I J)
  have hsub : sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J => v I * v J * muSzem r k (unionSorted I J))) =
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J => v I * v J * muBern r (unionSorted I J))) -
      sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J => v I * v J * delta I J)) := by
    rw [← sumList_sub]
    apply sumList_congr; intro I _
    rw [← sumList_sub]
    apply sumList_congr; intro J _
    dsimp only [delta]; rw [Int.mul_sub]; omega
  rw [hsub]
  have hbern := bernoulli_quad_ge_top_diag N r v
  -- Case 1: `2 * r < k` => `delta I J = 0` identically (no union of two `≤ r`-sets has a `k`-AP)!
  if hgt : 2 * r < k then
    have hdelta0 : sumList (subsetsLe N r) (fun I =>
        sumList (subsetsLe N r) (fun J => v I * v J * delta I J)) = 0 := by
      apply sumList_eq_zero; intro I hI
      apply sumList_eq_zero; intro J hJ
      have hIlen := (mem_subsetsLe.mp hI).2.2
      have hJlen := (mem_subsetsLe.mp hJ).2.2
      have hlen := length_union_add_inter (A := I) (B := J)
      have hUlen : (unionSorted I J).length < k := by omega
      have hno : hasKAPBool k (unionSorted I J) = false := by
        cases hb : hasKAPBool k (unionSorted I J) with
        | false => rfl
        | true =>
          have ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true (by omega : 2 ≤ k)).mp hb
          let AP := (List.range k).map (fun j => a + j * d)
          have hAP_nd : AP.Nodup :=
            nodup_map (fun j1 j2 heq => Nat.eq_of_mul_eq_mul_right hd (by omega)) List.nodup_range
          have hge := nodup_length_le hAP_nd (fun x hx => by
            simp only [AP, List.mem_map, List.mem_range] at hx
            obtain ⟨j, hj, rfl⟩ := hx; exact hall j hj)
          have hAP_len : AP.length = k := by simp [AP]
          omega
      dsimp only [delta, muSzem]
      rw [hno]; simp
    have hnn : 0 ≤ (3 ^ r : Int) * sumList (subsetsLe N r) (fun I => if I.length = r then v I * v I else 0) := by
      apply Int.mul_nonneg (Int.pow_nonneg (by decide))
      apply sumList_nonneg; intro I _
      split
      · exact sq_nonneg _
      · exact Int.le_refl 0
    omega
  else
    -- Case 2: `k = 2 * r`!
    have hkeq : k = 2 * r := by omega
    subst hkeq
    -- Show `delta I J = if I.length = r && J.length = r && hasKAPBool (2*r) (unionSorted I J) then 1 else 0`
    let indAP (I J : List Nat) : Int :=
      if I.length = r && J.length = r && hasKAPBool (2 * r) (unionSorted I J) then 1 else 0
    have hdelta_eq : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r, delta I J = indAP I J := by
      intro I hI J hJ
      have hIlen := (mem_subsetsLe.mp hI).2.2
      have hJlen := (mem_subsetsLe.mp hJ).2.2
      have hlen := length_union_add_inter (A := I) (B := J)
      dsimp only [delta, muSzem, indAP]
      cases hkb : hasKAPBool (2 * r) (unionSorted I J) with
      | false => simp
      | true =>
        -- If `I ∪ J` contains a `2r`-AP, then `|I ∪ J| ≥ 2r`, forcing `|I| = r`, `|J| = r`, `|I ∪ J| = 2r`!
        have ⟨a, d, hd, hall⟩ := (hasKAPBool_eq_true (by omega : 2 ≤ 2 * r)).mp hkb
        let AP := (List.range (2 * r)).map (fun j => a + j * d)
        have hAP_nd : AP.Nodup :=
          nodup_map (fun j1 j2 heq => Nat.eq_of_mul_eq_mul_right hd (by omega)) List.nodup_range
        have hge := nodup_length_le hAP_nd (fun x hx => by
          simp only [AP, List.mem_map, List.mem_range] at hx
          obtain ⟨j, hj, rfl⟩ := hx; exact hall j hj)
        have hAP_len : AP.length = 2 * r := by simp [AP]
        have hIr : I.length = r := by omega
        have hJr : J.length = r := by omega
        have hUr : (unionSorted I J).length = 2 * r := by omega
        simp only [hIr, hJr, ↓reduceIte, Bool.and_self, decide_true, Int.sub_zero]
        unfold muBern; rw [hUr]; simp
    -- Bound `2 * ∑_{I, J} v_I v_J delta(I, J) ≤ 2 * 3^r * ∑_{|I|=r} v_I^2` via Cauchy–Schwarz + `ap2r_neighbor_count_le`!
    have hcs :
        2 * sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J => v I * v J * delta I J)) ≤
        sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J => indAP I J * (v I * v I + v J * v J))) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro I hI
      rw [← sumList_mul_left]
      apply sumList_le; intro J hJ
      rw [hdelta_eq I hI J hJ]
      dsimp only [indAP]
      split
      · rw [Int.mul_one, Int.one_mul]; exact two_mul_le_sq_add_sq (v I) (v J)
      · simp
    have hsym_ind : ∀ I ∈ subsetsLe N r, ∀ J ∈ subsetsLe N r, indAP I J = indAP J I := by
      intro I hI J hJ
      have hIss := (mem_subsetsLe.mp hI).1
      have hJss := (mem_subsetsLe.mp hJ).1
      dsimp only [indAP]
      rw [unionSorted_symm hIss hJss]
      by_cases h1 : I.length = r <;> by_cases h2 : J.length = r <;> simp [h1, h2]
    have hsplit_cs :
        sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J => indAP I J * (v I * v I + v J * v J))) =
        2 * sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J => indAP I J) * (v I * v I)) := by
      have hexp : ∀ I ∈ subsetsLe N r,
          sumList (subsetsLe N r) (fun J => indAP I J * (v I * v I + v J * v J)) =
          sumList (subsetsLe N r) (fun J => indAP I J * (v I * v I)) +
          sumList (subsetsLe N r) (fun J => indAP I J * (v J * v J)) := by
        intro I _; rw [← sumList_add]; apply sumList_congr; intro J _; rw [Int.mul_add]
      rw [sumList_congr hexp, sumList_add]
      have h1 : sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J => indAP I J * (v I * v I))) =
                sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J => indAP I J) * (v I * v I)) :=
        sumList_congr (fun I _ => sumList_mul_right (v I * v I) (subsetsLe N r) (fun J => indAP I J))
      have h2 : sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J => indAP I J * (v J * v J))) =
                sumList (subsetsLe N r) (fun J => sumList (subsetsLe N r) (fun I => indAP J I) * (v J * v J)) := by
        rw [sumList_swap]
        apply sumList_congr; intro J hJ
        rw [← sumList_mul_right]
        exact sumList_congr (fun I hI => by rw [hsym_ind I hI J hJ])
      rw [h1, h2]; omega
    have hdom :
        sumList (subsetsLe N r) (fun I =>
          sumList (subsetsLe N r) (fun J => indAP I J) * (v I * v I)) ≤
        (3 ^ r : Int) * sumList (subsetsLe N r) (fun I => if I.length = r then v I * v I else 0) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro I hI
      if hIr : I.length = r then
        rw [ite_eq_left hIr]
        have hcnt := ap2r_neighbor_count_le hr hI hIr
        have hcongr : sumList (subsetsLe N r) (fun J => indAP I J) =
            sumList (subsetsLe N r) (fun J =>
              if J.length = r && hasKAPBool (2 * r) (unionSorted I J) then (1 : Int) else 0) :=
          sumList_congr (fun J _ => by dsimp only [indAP]; simp [hIr])
        rw [hcongr]
        have hpow := pair_count_le_pow3 r hr
        have hpowI : ((r * (2 * r - 1) : Nat) : Int) ≤ (3 ^ r : Int) := by
          have : (3 ^ r : Int) = ((3 ^ r : Nat) : Int) := by simp
          rw [this]; exact Int.ofNat_le.mpr hpow
        exact Int.mul_le_mul_of_nonneg_right (Int.le_trans hcnt hpowI) (sq_nonneg _)
      else
        rw [ite_eq_right hIr, Int.mul_zero]
        have h0 : sumList (subsetsLe N r) (fun J => indAP I J) = 0 :=
          sumList_eq_zero (fun J _ => by dsimp only [indAP]; simp [hIr])
        rw [h0, Int.zero_mul]; exact Int.le_refl 0
    omega

/-! ## Section 5. Exact Degree-1 `k`-AP Localizing Matrix PSD (`M_{r-1}(P) ⪰ 0`, ALL `k ≥ 2r`) -/

/-- Exact `k`-variable localizing quadratic form in the Boolean orthogonal basis `Y_S = ∏_{j ∈ S} (4 x_j - 1)`:
    For any `k ≥ 2 * r` (`r ≥ 2`) and any coefficients `c : List Nat → Int` on `subsetsLe k (r - 1)`:
    `∑_{S, T ∈ B_{≤ r-1}(k)} c_S c_T * [4(k - 1) * δ_{S=T} * 3^{|S|} - ∑_{j < k} E[(4x_j - 1) Y_S Y_T]] ≥ 0`. -/
def locOrthEntry (k : Nat) (S T : List Nat) : Int :=
  -- `4 * E[(k - 1 - ∑_{j < k} x_j) Y_S Y_T]`
  -- `= (3k - 4 - 2|S|) * 3^{|S|}` if `S = T`
  -- `= -3^{|S| + 1}` if `T = insertSorted j S` for some `j < k, j ∉ S`
  -- `= -3^{|T| + 1}` if `S = insertSorted j T` for some `j < k, j ∉ T`
  -- `= 0` otherwise.
  if S = T then
    ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int)
  else if T.length = S.length + 1 && isSubsetBool S T then
    -(3 ^ T.length : Int)
  else if S.length = T.length + 1 && isSubsetBool T S then
    -(3 ^ S.length : Int)
  else 0

/-- Purely elementary SOS proof that `locOrthEntry k` is PSD on `subsetsLe k (r - 1)` for ALL `r ≥ 2, k ≥ 2r`! -/
theorem locOrth_psd {k r : Nat} (hr : 2 ≤ r) (hk : 2 * r ≤ k) (c : List Nat → Int) :
    0 ≤ sumList (subsetsLe k (r - 1)) (fun S =>
      sumList (subsetsLe k (r - 1)) (fun T => c S * c T * locOrthEntry k S T)) := by
  let B := subsetsLe k (r - 1)
  have hBnd := nodup_subsetsLe k (r - 1)
  -- Express as `∑_{S ∈ B, |S| ≤ r - 2} ∑_{T ∈ B, |T| = |S|+1, S ⊆ T} 3^{|S|} (c S - 3 c T)^2`
  -- plus diagonal remainder `≥ 0`!
  let edgeBool (S T : List Nat) : Bool := (T.length == S.length + 1) && isSubsetBool S T
  let edgeSOS : Int :=
    sumList B (fun S =>
      sumList B (fun T =>
        if edgeBool S T then (3 ^ S.length : Int) * ((c S - 3 * c T) * (c S - 3 * c T)) else 0))
  have hedge_nn : 0 ≤ edgeSOS :=
    sumList_nonneg (fun S _ => sumList_nonneg (fun T _ => by
      split
      · exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (sq_nonneg _)
      · exact Int.le_refl 0))
  -- Count outgoing edges `outDeg(S) ≤ k - |S|` and incoming edges `inDeg(T) ≤ |T|`
  have hout_le : ∀ S ∈ B,
      sumList B (fun T => if edgeBool S T then (1 : Int) else 0) ≤ (k : Int) - (S.length : Int) := by
    intro S hS
    have ⟨hSss, hSlt, _⟩ := mem_subsetsLe.mp hS
    -- Each `T` with `edgeBool S T` has `T = insertSorted j S` for a unique `j ∈ [0, k) \ S`!
    have hpt : ∀ T ∈ B,
        (if edgeBool S T then (1 : Int) else 0) ≤
        sumRange k (fun j => if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0) := by
      intro T hT
      cases he : edgeBool S T with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sumRange_nonneg (fun _ _ => by split <;> omega)
      | true =>
        simp only [↓reduceIte]
        simp only [edgeBool, Bool.and_eq_true, beq_iff_eq, isSubsetBool_eq_true] at he
        obtain ⟨hTlen, hsubST⟩ := he
        have ⟨hTss, hTlt, _⟩ := mem_subsetsLe.mp hT
        -- There exists `j ∈ T` with `j ∉ S` (otherwise `T ⊆ S` gives `|T| ≤ |S|`, contradiction!)
        have hex : ∃ j ∈ T, j ∉ S := by
          cases hfind : T.any (fun j => !(S.elem j)) with
          | true =>
            simp only [List.any_eq_true, Bool.not_eq_true'] at hfind
            obtain ⟨j, hjT, hjS⟩ := hfind
            exact ⟨j, hjT, fun hmem => by rw [elem_eq_true_iff_mem.mpr hmem] at hjS; cases hjS⟩
          | false =>
            have hall : ∀ x ∈ T, x ∈ S := by
              intro x hx
              cases hxe : S.elem x with
              | true => exact elem_eq_true_iff_mem.mp hxe
              | false =>
                have : T.any (fun j => !(S.elem j)) = true :=
                  List.any_eq_true.mpr ⟨x, hx, by rw [hxe]; rfl⟩
                rw [hfind] at this; cases this
            have hcontra := nodup_length_le (strictSorted_nodup hTss) hall
            omega
        obtain ⟨j0, hj0T, hj0S⟩ := hex
        -- Since `insertSorted j0 S ⊆ T`, both are `StrictSorted`, and `|insertSorted j0 S| = |S| + 1 = |T|`, `T = insertSorted j0 S`!
        have hT_eq : T = insertSorted j0 S := by
          have hins_ss := strictSorted_insertSorted j0 hSss
          have hins_sub : ∀ x ∈ insertSorted j0 S, x ∈ T := by
            intro x hx; rw [mem_insertSorted] at hx
            rcases hx with rfl | hxS
            · exact hj0T
            · exact hsubST x hxS
          have hins_len := length_insertSorted_of_not_mem j0 hj0S
          apply strictSorted_ext hTss hins_ss
          intro x
          constructor
          · intro hxT
            if hxI : x ∈ insertSorted j0 S then exact hxI
            else
              have hnd2 : (x :: insertSorted j0 S).Nodup := List.nodup_cons.mpr ⟨hxI, strictSorted_nodup hins_ss⟩
              have hsub2 : ∀ y ∈ (x :: insertSorted j0 S), y ∈ T := by
                intro y hy; simp only [List.mem_cons] at hy
                rcases hy with rfl | hyI
                · exact hxT
                · exact hins_sub y hyI
              have hcontra := nodup_length_le hnd2 hsub2
              simp only [List.length_cons] at hcontra; omega
          · exact hins_sub x
        -- Lower bound `sumRange k` by term `j0 < k`
        have hj0k : j0 < k := hTlt j0 hj0T
        have hge : ∀ (K k0 : Nat) (f : Nat → Int), k0 < K → (∀ i, i < K → 0 ≤ f i) → f k0 ≤ sumRange K f := by
          intro K; induction K with
          | zero => intro _ _ hk0 _; omega
          | succ m ih =>
            intro k0 f hk0 hnn; simp only [sumRange]
            if hkm : k0 = m then subst hkm; have := sumRange_nonneg (fun i hi => hnn i (Nat.lt_succ_of_lt hi)); omega
            else have h1 := ih k0 f (by omega) (fun i hi => hnn i (Nat.lt_succ_of_lt hi)); have h2 := hnn m (Nat.lt_succ_self m); omega
        have hval : (if !(S.elem j0) && (T == insertSorted j0 S) then (1 : Int) else 0) = 1 := by
          have hnot_elem : S.elem j0 = false := by
            cases h : S.elem j0 with
            | false => rfl
            | true => exact False.elim (hj0S (elem_eq_true_iff_mem.mp h))
          rw [hnot_elem, hT_eq]; simp
        have h1 := hge k j0 (fun j => if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0)
          hj0k (fun _ _ => by split <;> omega)
        rw [hval] at h1; exact h1
    have hswapLR : ∀ (L : List (List Nat)) (K : Nat) (f : List Nat → Nat → Int),
        sumList L (fun x => sumRange K (fun j => f x j)) =
        sumRange K (fun j => sumList L (fun x => f x j)) := by
      intro L K f; induction K with
      | zero => simp [sumRange, sumList_zero]
      | succ m ih => simp only [sumRange, sumList_add, ih]
    have h1 := sumList_le hpt
    rw [hswapLR] at h1
    have h2 : sumRange k (fun j => sumList B (fun T =>
          if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0)) ≤
        sumRange k (fun j => if S.elem j then (0 : Int) else 1) := by
      have hle_fn : ∀ (K : Nat) (f g : Nat → Int), (∀ i, i < K → f i ≤ g i) → sumRange K f ≤ sumRange K g := by
        intro K f g hfg; induction K with
        | zero => exact Int.le_refl 0
        | succ m ih =>
          simp only [sumRange]
          have a := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)); have b := hfg m (Nat.lt_succ_self m); omega
      apply hle_fn; intro j _
      cases he : S.elem j with
      | true =>
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumList_zero]
        exact Int.le_refl 0
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hcongr : sumList B (fun T => if (T == insertSorted j S) = true then (1 : Int) else 0) =
            sumList B (fun T => if T = insertSorted j S then (1 : Int) else 0) :=
          sumList_congr (fun T _ => by by_cases h : T = insertSorted j S <;> simp [h])
        rw [hcongr]
        if hin : insertSorted j S ∈ B then
          rw [sumList_single hBnd hin (fun _ => 1)]; exact Int.le_refl 1
        else
          rw [sumList_single_zero hin (fun _ => 1)]; exact by decide
    -- And `∑_{j < k} (if S.elem j then 0 else 1) = k - |S|`!
    have hcntS : sumRange k (fun j => if S.elem j then (0 : Int) else 1) = (k : Int) - (S.length : Int) := by
      have hadd : sumRange k (fun j => if S.elem j then (1 : Int) else 0) +
                  sumRange k (fun j => if S.elem j then (0 : Int) else 1) = (k : Int) := by
        rw [← sumRange_add_fn]
        have hc : sumRange k (fun j => (if S.elem j then (1 : Int) else 0) +
            (if S.elem j then (0 : Int) else 1)) = sumRange k (fun _ => 1) :=
          sumRange_congr (fun j _ => by cases S.elem j <;> simp)
        rw [hc, sumRange_const]; omega
      have hS_cnt : sumRange k (fun j => if S.elem j then (1 : Int) else 0) = (S.length : Int) := by
        rw [sumRange_eq_sumList_range]
        have hcongr : sumList (List.range k) (fun j => if S.elem j then (1 : Int) else 0) =
            sumList (List.range k) (fun j => sumList S (fun x => if x = j then (1 : Int) else 0)) := by
          apply sumList_congr; intro j _
          cases he : S.elem j with
          | true =>
            rw [ite_eq_left rfl, sumList_single (strictSorted_nodup hSss) (elem_eq_true_iff_mem.mp he)]
          | false =>
            have hnot : j ∉ S := fun h => by rw [elem_eq_true_iff_mem.mpr h] at he; cases he
            rw [ite_eq_right (by decide : ¬ (false = true)), sumList_single_zero hnot]
        rw [hcongr, sumList_swap]
        have hinner : sumList S (fun x => sumList (List.range k) (fun j => if x = j then (1 : Int) else 0)) =
            sumList S (fun _ => 1) := by
          apply sumList_congr; intro x hx
          have hcomm : sumList (List.range k) (fun j => if x = j then (1 : Int) else 0) =
              sumList (List.range k) (fun j => if j = x then (1 : Int) else 0) :=
            sumList_congr (fun j _ => by by_cases h : x = j <;> simp [h, eq_comm])
          rw [hcomm, sumList_single List.nodup_range (List.mem_range.mpr (hSlt x hx))]
        rw [hinner, sumList_const]; omega
      omega
    omega
  -- Count incoming edges `inDeg(T) ≤ |T|`
  have hin_le : ∀ T ∈ B,
      sumList B (fun S => if edgeBool S T then (1 : Int) else 0) ≤ (T.length : Int) := by
    intro T hT
    have ⟨hTss, _, _⟩ := mem_subsetsLe.mp hT
    -- Each `S` with `edgeBool S T` equals `T.erase x` for a unique `x ∈ T`!
    have hpt : ∀ S ∈ B,
        (if edgeBool S T then (1 : Int) else 0) ≤
        sumList T (fun x => if S = T.erase x then (1 : Int) else 0) := by
      intro S hS
      cases he : edgeBool S T with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact sumList_nonneg (fun _ _ => by split <;> omega)
      | true =>
        simp only [↓reduceIte]
        simp only [edgeBool, Bool.and_eq_true, beq_iff_eq, isSubsetBool_eq_true] at he
        obtain ⟨hTlen, hsubST⟩ := he
        have hSss := (mem_subsetsLe.mp hS).1
        -- Find `x0 ∈ T` with `x0 ∉ S`
        have hex : ∃ x ∈ T, x ∉ S := by
          cases hfind : T.any (fun j => !(S.elem j)) with
          | true =>
            simp only [List.any_eq_true, Bool.not_eq_true'] at hfind
            obtain ⟨j, hjT, hjS⟩ := hfind
            exact ⟨j, hjT, fun h => by rw [elem_eq_true_iff_mem.mpr h] at hjS; cases hjS⟩
          | false =>
            have hall : ∀ y ∈ T, y ∈ S := by
              intro y hy
              cases hye : S.elem y with
              | true => exact elem_eq_true_iff_mem.mp hye
              | false =>
                have : T.any (fun j => !(S.elem j)) = true := List.any_eq_true.mpr ⟨y, hy, by rw [hye]; rfl⟩
                rw [hfind] at this; cases this
            have := nodup_length_le (strictSorted_nodup hTss) hall; omega
        obtain ⟨x0, hx0T, hx0S⟩ := hex
        -- Prove `S = T.erase x0` (both `StrictSorted`, `S ⊆ T.erase x0`, equal lengths!)
        have herase_ss : StrictSorted (T.erase x0) := by
          have aux : ∀ (L : List Nat), StrictSorted L → StrictSorted (L.erase x0) := by
            intro L; induction L with
            | nil => intro _; trivial
            | cons a as iha =>
              intro hL; simp only [List.erase_cons]
              split
              · exact hL.2
              · refine ⟨?_, iha hL.2⟩
                intro y hy; exact hL.1 y (List.mem_of_mem_erase hy)
          exact aux T hTss
        have hS_sub_er : ∀ y ∈ S, y ∈ T.erase x0 := by
          intro y hy
          have hne : y ≠ x0 := fun h => by subst h; exact hx0S hy
          exact (List.mem_erase_of_ne hne).mpr (hsubST y hy)
        have her_len : (T.erase x0).length = S.length := by
          rw [List.length_erase_of_mem hx0T]; omega
        have hS_eq : S = T.erase x0 := by
          apply strictSorted_ext hSss herase_ss
          intro y
          constructor
          · exact hS_sub_er y
          · intro hyE
            if hyS : y ∈ S then exact hyS
            else
              have hnd2 : (y :: S).Nodup := List.nodup_cons.mpr ⟨hyS, strictSorted_nodup hSss⟩
              have hsub2 : ∀ z ∈ (y :: S), z ∈ T.erase x0 := by
                intro z hz; simp only [List.mem_cons] at hz
                rcases hz with rfl | hzS
                · exact hyE
                · exact hS_sub_er z hzS
              have := nodup_length_le hnd2 hsub2
              simp only [List.length_cons] at this; omega
        -- Lower bound `sumList T` by its `x0` term `1`
        have hgeL : ∀ (L : List Nat) (x : Nat) (f : Nat → Int), x ∈ L → (∀ y ∈ L, 0 ≤ f y) → f x ≤ sumList L f := by
          intro L; induction L with
          | nil => intro _ _ hx _; cases hx
          | cons a as iha =>
            intro x f hx hnn; simp only [sumList]
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hxas
            · have := sumList_nonneg (fun y hy => hnn y (List.mem_cons_of_mem x hy)); omega
            · have h1 := iha x f hxas (fun y hy => hnn y (List.mem_cons_of_mem a hy))
              have h2 := hnn a (List.mem_cons_self ..); omega
        have h1 := hgeL T x0 (fun x => if S = T.erase x then (1 : Int) else 0) hx0T (fun _ _ => by split <;> omega)
        rw [ite_eq_left hS_eq] at h1; exact h1
    have h1 := sumList_le hpt
    rw [sumList_swap] at h1
    have h2 : sumList T (fun x => sumList B (fun S => if S = T.erase x then (1 : Int) else 0)) ≤
        sumList T (fun _ => 1) := by
      apply sumList_le; intro x _
      if hin : T.erase x ∈ B then
        rw [sumList_single hBnd hin (fun _ => 1)]; exact Int.le_refl 1
      else
        rw [sumList_single_zero hin (fun _ => 1)]; exact by decide
    rw [sumList_const] at h2; omega
  -- Expand `edgeSOS` and show `mainQuad - edgeSOS ≥ 0`!
  have hedge_exp :
      edgeSOS =
      sumList B (fun S =>
        (3 ^ S.length : Int) * (c S * c S) * sumList B (fun T => if edgeBool S T then (1 : Int) else 0)) +
      sumList B (fun T =>
        3 * (3 ^ T.length : Int) * (c T * c T) * sumList B (fun S => if edgeBool S T then (1 : Int) else 0)) -
      sumList B (fun S =>
        sumList B (fun T =>
          if edgeBool S T then 2 * (3 ^ T.length : Int) * (c S * c T) else 0)) := by
    dsimp only [edgeSOS]
    have hsplit : ∀ S ∈ B,
        sumList B (fun T =>
          if edgeBool S T then (3 ^ S.length : Int) * ((c S - 3 * c T) * (c S - 3 * c T)) else 0) =
        sumList B (fun T => if edgeBool S T then (3 ^ S.length : Int) * (c S * c S) else 0) +
        sumList B (fun T => if edgeBool S T then 3 * (3 ^ T.length : Int) * (c T * c T) else 0) -
        sumList B (fun T => if edgeBool S T then 2 * (3 ^ T.length : Int) * (c S * c T) else 0) := by
      intro S _
      rw [← sumList_add, ← sumList_sub]
      apply sumList_congr; intro T _
      cases he : edgeBool S T with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        have hTlen : T.length = S.length + 1 := by
          simp only [edgeBool, Bool.and_eq_true, beq_iff_eq] at he; exact he.1
        have hpow : (3 ^ T.length : Int) = 3 * (3 ^ S.length : Int) := by
          rw [hTlen, Int.pow_succ, Int.mul_comm]
        rw [hpow]
        have hex : (c S - 3 * c T) * (c S - 3 * c T) =
            c S * c S + 9 * (c T * c T) - 6 * (c S * c T) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have a1 : 3 * c T * c S = 3 * (c S * c T) := by ac_rfl
          have a2 : c S * (3 * c T) = 3 * (c S * c T) := by ac_rfl
          have a3 : 3 * c T * (3 * c T) = 9 * (c T * c T) := by
            have : 3 * c T * (3 * c T) = (3 * 3) * (c T * c T) := by ac_rfl
            rw [this]; rfl
          omega
        rw [hex, Int.mul_sub, Int.mul_add]
        have b1 : (3 ^ S.length : Int) * (9 * (c T * c T)) = 3 * (3 * (3 ^ S.length : Int)) * (c T * c T) := by
          have : (9 : Int) = 3 * 3 := rfl; rw [this]; ac_rfl
        have b2 : (3 ^ S.length : Int) * (6 * (c S * c T)) = 2 * (3 * (3 ^ S.length : Int)) * (c S * c T) := by
          have : (6 : Int) = 2 * 3 := rfl; rw [this]; ac_rfl
        omega
    rw [sumList_congr hsplit, sumList_sub, sumList_add]
    congr 1; congr 1
    · apply sumList_congr; intro S _
      rw [← sumList_mul_left]
      apply sumList_congr; intro T _; split <;> simp
    · rw [sumList_swap]
      apply sumList_congr; intro T _
      rw [← sumList_mul_left]
      apply sumList_congr; intro S _; split <;> simp
  -- Also split `mainQuad` into diagonal + off-diagonal edges!
  have hmain_exp :
      sumList B (fun S => sumList B (fun T => c S * c T * locOrthEntry k S T)) =
      sumList B (fun S => ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S)) -
      sumList B (fun S => sumList B (fun T => if edgeBool S T then 2 * (3 ^ T.length : Int) * (c S * c T) else 0)) := by
    have hsplit : ∀ S ∈ B,
        sumList B (fun T => c S * c T * locOrthEntry k S T) =
        ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S) -
        sumList B (fun T => if edgeBool S T then (3 ^ T.length : Int) * (c S * c T) else 0) -
        sumList B (fun T => if edgeBool T S then (3 ^ S.length : Int) * (c S * c T) else 0) := by
      intro S hS
      have hdiag :
          ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S) =
          sumList B (fun T => if T = S then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S) else 0) :=
        (sumList_single hBnd hS (fun _ => ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S))).symm
      rw [hdiag, ← sumList_sub, ← sumList_sub]
      apply sumList_congr; intro T _
      unfold locOrthEntry
      by_cases hST : S = T
      · subst hST
        have hne1 : edgeBool S S = false := by simp [edgeBool]
        simp [hne1]; ac_rfl
      · have hTS : T ≠ S := fun h => hST h.symm
        rw [ite_eq_right hST, ite_eq_right hTS]
        by_cases he1 : edgeBool S T = true
        · have he1' : (T.length = S.length + 1 && isSubsetBool S T) = true := by
            simp only [edgeBool, Bool.and_eq_true, beq_iff_eq] at he1
            simp [he1.1, he1.2]
          have he2 : edgeBool T S = false := by
            simp only [edgeBool, Bool.and_eq_true, beq_iff_eq] at he1 ⊢
            have : (S.length == T.length + 1) = false := beq_false_of_ne (by omega)
            simp [this]
          simp [he1, he1', he2]; rw [Int.mul_neg]; ac_rfl
        · have he1_f : edgeBool S T = false := Bool.eq_false_iff.mpr he1
          have he1' : (T.length = S.length + 1 && isSubsetBool S T) = false := by
            cases hb : (T.length = S.length + 1 && isSubsetBool S T) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
              have : edgeBool S T = true := by simp [edgeBool, hb.1, hb.2]
              rw [he1_f] at this; cases this
          rw [he1', he1_f]; simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
          by_cases he2 : edgeBool T S = true
          · have he2' : (S.length = T.length + 1 && isSubsetBool T S) = true := by
              simp only [edgeBool, Bool.and_eq_true, beq_iff_eq] at he2
              simp [he2.1, he2.2]
            rw [he2, he2']; simp only [↓reduceIte, Int.zero_sub, Int.mul_neg]; ac_rfl
          · have he2_f : edgeBool T S = false := Bool.eq_false_iff.mpr he2
            have he2' : (S.length = T.length + 1 && isSubsetBool T S) = false := by
              cases hb : (S.length = T.length + 1 && isSubsetBool T S) with
              | false => rfl
              | true =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                have : edgeBool T S = true := by simp [edgeBool, hb.1, hb.2]
                rw [he2_f] at this; cases this
            rw [he2_f, he2']; simp
    rw [sumList_congr hsplit, sumList_sub, sumList_sub]
    have hsym :
        sumList B (fun S => sumList B (fun T => if edgeBool T S then (3 ^ S.length : Int) * (c S * c T) else 0)) =
        sumList B (fun S => sumList B (fun T => if edgeBool S T then (3 ^ T.length : Int) * (c S * c T) else 0)) := by
      rw [sumList_swap]
      apply sumList_congr; intro S _
      apply sumList_congr; intro T _
      split
      · rw [Int.mul_comm (c T) (c S)]
      · rfl
    rw [hsym]
    have h2 : sumList B (fun S => sumList B (fun T => if edgeBool S T then 2 * (3 ^ T.length : Int) * (c S * c T) else 0)) =
        sumList B (fun S => sumList B (fun T => if edgeBool S T then (3 ^ T.length : Int) * (c S * c T) else 0)) +
        sumList B (fun S => sumList B (fun T => if edgeBool S T then (3 ^ T.length : Int) * (c S * c T) else 0)) := by
      rw [← sumList_add]
      apply sumList_congr; intro S _
      rw [← sumList_add]
      apply sumList_congr; intro T _
      split
      · rw [Int.mul_assoc]; omega
      · rfl
    omega
  -- Compare `mainQuad` against `edgeSOS`: every diagonal term has coefficient `2k - 4 - 4|S| ≥ 0`!
  have hdiff : edgeSOS ≤ sumList B (fun S => sumList B (fun T => c S * c T * locOrthEntry k S T)) := by
    rw [hedge_exp, hmain_exp]
    have hdiag_le :
        sumList B (fun S =>
          (3 ^ S.length : Int) * (c S * c S) * sumList B (fun T => if edgeBool S T then (1 : Int) else 0)) +
        sumList B (fun S =>
          3 * (3 ^ S.length : Int) * (c S * c S) * sumList B (fun T => if edgeBool T S then (1 : Int) else 0)) ≤
        sumList B (fun S =>
          ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S)) := by
      rw [← sumList_add]
      apply sumList_le; intro S hS
      have hSlen := (mem_subsetsLe.mp hS).2.2
      have ho := hout_le S hS
      have hi := hin_le S hS
      have hnn : 0 ≤ (3 ^ S.length : Int) * (c S * c S) :=
        Int.mul_nonneg (Int.pow_nonneg (by decide)) (sq_nonneg _)
      have h1 := Int.mul_le_mul_of_nonneg_left ho hnn
      have h2 := Int.mul_le_mul_of_nonneg_left hi (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) hnn)
      have heq1 : 3 * (3 ^ S.length : Int) * (c S * c S) = 3 * ((3 ^ S.length : Int) * (c S * c S)) := by ac_rfl
      rw [heq1]
      have hcoef : ((k : Int) - (S.length : Int)) + 3 * (S.length : Int) ≤
          (3 * k : Int) - 4 - 2 * (S.length : Int) := by omega
      have hcomb := Int.mul_le_mul_of_nonneg_right hcoef hnn
      have hL : (((k : Int) - (S.length : Int)) + 3 * (S.length : Int)) * ((3 ^ S.length : Int) * (c S * c S)) =
          ((3 ^ S.length : Int) * (c S * c S)) * ((k : Int) - (S.length : Int)) +
          3 * ((3 ^ S.length : Int) * (c S * c S)) * (S.length : Int) := by
        rw [Int.add_mul]
        have a1 : ((k : Int) - (S.length : Int)) * ((3 ^ S.length : Int) * (c S * c S)) =
            ((3 ^ S.length : Int) * (c S * c S)) * ((k : Int) - (S.length : Int)) := Int.mul_comm _ _
        have a2 : 3 * (S.length : Int) * ((3 ^ S.length : Int) * (c S * c S)) =
            3 * ((3 ^ S.length : Int) * (c S * c S)) * (S.length : Int) := by ac_rfl
        omega
      have hR : ((3 * k : Int) - 4 - 2 * (S.length : Int)) * ((3 ^ S.length : Int) * (c S * c S)) =
          ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) * (c S * c S) := by ac_rfl
      omega
    omega
  dsimp only [edgeSOS, B] at hedge_nn hdiff
  omega

theorem sum_len_pow3_allSubsets (L : List Nat) :
    4 * sumList (allSubsets L) (fun S => (S.length : Int) * (3 ^ S.length : Int)) =
    3 * (L.length : Int) * (4 ^ L.length : Int) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [allSubsets, sumList_append, sumList_map, List.length_cons]
    have hsplit : sumList (allSubsets as) (fun x => ((x.length + 1 : Nat) : Int) * (3 ^ (x.length + 1) : Int)) =
        3 * sumList (allSubsets as) (fun x => (x.length : Int) * (3 ^ x.length : Int)) +
        3 * sumList (allSubsets as) (fun x => (3 ^ x.length : Int)) := by
      rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
      apply sumList_congr; intro S _
      rw [Int.natCast_add, Int.pow_succ, Int.add_mul]
      have a1 : (S.length : Int) * ((3 ^ S.length : Int) * 3) = 3 * ((S.length : Int) * (3 ^ S.length : Int)) := by ac_rfl
      have a2 : ((1 : Nat) : Int) * ((3 ^ S.length : Int) * 3) = 3 * (3 ^ S.length : Int) := by
        have : ((1 : Nat) : Int) = 1 := rfl; rw [this, Int.one_mul, Int.mul_comm]
      omega
    rw [hsplit, sum_pow3_allSubsets]
    have h4mul : 4 * (sumList (allSubsets as) (fun S => (S.length : Int) * (3 ^ S.length : Int)) +
          (3 * sumList (allSubsets as) (fun x => (x.length : Int) * (3 ^ x.length : Int)) +
           3 * (4 ^ as.length : Int))) =
        4 * (4 * sumList (allSubsets as) (fun S => (S.length : Int) * (3 ^ S.length : Int))) +
        12 * (4 ^ as.length : Int) := by omega
    rw [h4mul, ih, Int.natCast_add, Int.pow_succ]
    have hR : 3 * ((as.length : Int) + ((1 : Nat) : Int)) * ((4 ^ as.length : Int) * 4) =
        4 * (3 * (as.length : Int) * (4 ^ as.length : Int)) + 12 * (4 ^ as.length : Int) := by
      have : ((1 : Nat) : Int) = 1 := rfl; rw [this, Int.mul_add, Int.add_mul, Int.mul_one]
      have a1 : 3 * (as.length : Int) * ((4 ^ as.length : Int) * 4) =
          4 * (3 * (as.length : Int) * (4 ^ as.length : Int)) := by ac_rfl
      have a2 : 3 * ((4 ^ as.length : Int) * 4) = 12 * (4 ^ as.length : Int) := by
        have : (12 : Int) = 3 * 4 := rfl; rw [this]; ac_rfl
      omega
    omega

/-- Exact identity relating the `k`-variable monomial localizing matrix to `locOrthEntry`:
    For any `1 ≤ k`, `2 ≤ r`, and `A, B ∈ subsetsLe k (r - 1)`:
    `4 * ((k - 1) * 4^{2r - |A ∪ B|} - ∑_{j < k} 4^{2r - |A ∪ B ∪ {j}|})`
    `= 4^{r - |A|} * 4^{r - |B|} * ∑_{S ⊆ A} ∑_{T ⊆ B} locOrthEntry k S T`! -/
theorem loc_monomial_eq_orth {k r : Nat} (hk1 : 1 ≤ k) (hr : 2 ≤ r) {A B : List Nat}
    (hA : A ∈ subsetsLe k (r - 1)) (hB : B ∈ subsetsLe k (r - 1)) :
    4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted A B).length) : Int) -
         sumRange k (fun j => (4 ^ (2 * r - (insertSorted j (unionSorted A B)).length) : Int))) =
    (4 ^ (r - A.length) : Int) * (4 ^ (r - B.length) : Int) *
      sumList (subsetsLe k (r - 1)) (fun S =>
        sumList (subsetsLe k (r - 1)) (fun T =>
          if isSubsetBool S A && isSubsetBool T B then locOrthEntry k S T else 0)) := by
  have ⟨hAss, hAlt, hAlen⟩ := mem_subsetsLe.mp hA
  have ⟨hBss, hBlt, hBlen⟩ := mem_subsetsLe.mp hB
  let U := unionSorted A B
  let K := interSorted A B
  let Bk := subsetsLe k (r - 1)
  have hBk_nd := nodup_subsetsLe k (r - 1)
  have hUss := strictSorted_unionSorted hAss hBss
  have hKss := strictSorted_interSorted hAss hBss
  have hUK := length_union_add_inter (A := A) (B := B)
  -- Step 1: Simplify the LHS to `(3k - 4 - 3|U|) * 4^{2r - |U|}`
  have hlhs :
      4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - U.length) : Int) -
           sumRange k (fun j => (4 ^ (2 * r - (insertSorted j U).length) : Int))) =
      ((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ (2 * r - U.length) : Int) := by
    have hUle : U.length + 1 ≤ 2 * r := by dsimp only [U]; omega
    have hUlt : ∀ x ∈ U, x < k := fun x hx => by
      rcases mem_unionSorted.mp hx with hxA | hxB
      · exact hAlt x hxA
      · exact hBlt x hxB
    have hsumj : sumRange k (fun j => (4 ^ (2 * r - (insertSorted j U).length) : Int)) =
        (U.length : Int) * (4 ^ (2 * r - U.length) : Int) +
        ((k : Int) - (U.length : Int)) * (4 ^ (2 * r - U.length - 1) : Int) := by
      have hterm : ∀ j, j < k →
          (4 ^ (2 * r - (insertSorted j U).length) : Int) =
          (if U.elem j then (1 : Int) else 0) * (4 ^ (2 * r - U.length) : Int) +
          (if U.elem j then (0 : Int) else 1) * (4 ^ (2 * r - U.length - 1) : Int) := by
        intro j _
        cases he : U.elem j with
        | true =>
          have hmem := elem_eq_true_iff_mem.mp he
          have heq_ins : insertSorted j U = U := by
            apply strictSorted_ext (strictSorted_insertSorted j hUss) hUss
            intro x; simp only [mem_insertSorted]
            exact ⟨fun h => by rcases h with rfl | hx; exact hmem; exact hx, Or.inr⟩
          rw [heq_ins]; simp
        | false =>
          have hnot : j ∉ U := fun h => by rw [elem_eq_true_iff_mem.mpr h] at he; cases he
          have hlen_ins := length_insertSorted_of_not_mem j hnot
          rw [hlen_ins]
          have hsub_eq : 2 * r - (U.length + 1) = 2 * r - U.length - 1 := by omega
          rw [hsub_eq]; simp
      rw [sumRange_congr hterm, sumRange_add_fn]
      have hU_cnt : sumRange k (fun j => if U.elem j then (1 : Int) else 0) = (U.length : Int) := by
        rw [sumRange_eq_sumList_range]
        have hcongr : sumList (List.range k) (fun j => if U.elem j then (1 : Int) else 0) =
            sumList (List.range k) (fun j => sumList U (fun x => if x = j then (1 : Int) else 0)) := by
          apply sumList_congr; intro j _
          cases he : U.elem j with
          | true => rw [ite_eq_left rfl, sumList_single (strictSorted_nodup hUss) (elem_eq_true_iff_mem.mp he)]
          | false =>
            have hn : j ∉ U := fun h => by rw [elem_eq_true_iff_mem.mpr h] at he; cases he
            rw [ite_eq_right (by decide : ¬ (false = true)), sumList_single_zero hn]
        rw [hcongr, sumList_swap]
        have hin : sumList U (fun x => sumList (List.range k) (fun j => if x = j then (1 : Int) else 0)) =
            sumList U (fun _ => 1) := by
          apply sumList_congr; intro x hx
          have hc : sumList (List.range k) (fun j => if x = j then (1 : Int) else 0) =
              sumList (List.range k) (fun j => if j = x then (1 : Int) else 0) :=
            sumList_congr (fun j _ => by by_cases h : x = j <;> simp [h, eq_comm])
          rw [hc, sumList_single List.nodup_range (List.mem_range.mpr (hUlt x hx))]
        rw [hin, sumList_const]; omega
      have hU_comp : sumRange k (fun j => if U.elem j then (0 : Int) else 1) = (k : Int) - (U.length : Int) := by
        have hadd : sumRange k (fun j => if U.elem j then (1 : Int) else 0) +
                    sumRange k (fun j => if U.elem j then (0 : Int) else 1) = (k : Int) := by
          rw [← sumRange_add_fn]
          have hc : sumRange k (fun j => (if U.elem j then (1 : Int) else 0) +
              (if U.elem j then (0 : Int) else 1)) = sumRange k (fun _ => 1) :=
            sumRange_congr (fun j _ => by cases U.elem j <;> simp)
          rw [hc, sumRange_const]; omega
        omega
      have hr1 : sumRange k (fun j => (if U.elem j then (1 : Int) else 0) * (4 ^ (2 * r - U.length) : Int)) =
          sumRange k (fun j => if U.elem j then (1 : Int) else 0) * (4 ^ (2 * r - U.length) : Int) := by
        rw [Int.mul_comm, ← sumRange_mul_left]
        exact sumRange_congr (fun j _ => Int.mul_comm _ _)
      have hr2 : sumRange k (fun j => (if U.elem j then (0 : Int) else 1) * (4 ^ (2 * r - U.length - 1) : Int)) =
          sumRange k (fun j => if U.elem j then (0 : Int) else 1) * (4 ^ (2 * r - U.length - 1) : Int) := by
        rw [Int.mul_comm, ← sumRange_mul_left]
        exact sumRange_congr (fun j _ => Int.mul_comm _ _)
      rw [hr1, hr2, hU_cnt, hU_comp]
    rw [hsumj]
    have hpow4 : (4 : Int) * (4 ^ (2 * r - U.length - 1) : Int) = (4 ^ (2 * r - U.length) : Int) := by
      have he : 2 * r - U.length = (2 * r - U.length - 1) + 1 := by omega
      conv => rhs; rw [he, Int.pow_succ, Int.mul_comm]
    have hk1' : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    rw [hk1', Int.mul_sub, Int.mul_add]
    have t1 : (4 : Int) * (((k : Int) - 1) * (4 ^ (2 * r - U.length) : Int)) =
        (4 * (k : Int) - 4) * (4 ^ (2 * r - U.length) : Int) := by
      rw [← Int.mul_assoc]; congr 1; omega
    have t2 : (4 : Int) * ((U.length : Int) * (4 ^ (2 * r - U.length) : Int)) =
        (4 * (U.length : Int)) * (4 ^ (2 * r - U.length) : Int) := by rw [← Int.mul_assoc]
    have t3 : (4 : Int) * (((k : Int) - (U.length : Int)) * (4 ^ (2 * r - U.length - 1) : Int)) =
        ((k : Int) - (U.length : Int)) * (4 ^ (2 * r - U.length) : Int) := by
      have : (4 : Int) * (((k : Int) - (U.length : Int)) * (4 ^ (2 * r - U.length - 1) : Int)) =
          ((k : Int) - (U.length : Int)) * ((4 : Int) * (4 ^ (2 * r - U.length - 1) : Int)) := by ac_rfl
      rw [this, hpow4]
    rw [t1, t2, t3]
    have hfac : ((4 * (k : Int) - 4) - (4 * (U.length : Int) + ((k : Int) - (U.length : Int)))) *
        (4 ^ (2 * r - U.length) : Int) =
        ((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ (2 * r - U.length) : Int) := by
      congr 1; omega
    rw [← Int.add_mul, ← Int.sub_mul, hfac]
  -- Step 2: Evaluate the RHS double sum over `S ∈ Bk, T ∈ Bk` by showing:
  -- `4 * ∑_{S ⊆ A, T ⊆ B} locOrthEntry k S T = 4 * ((3k - 4 - 3|U|) * 4^{|K|})`!
  -- General Nodup filter-to-subset helper
  have hfilter : ∀ (L1 L2 : List (List Nat)) (f : List Nat → Int),
      L1.Nodup → L2.Nodup → (∀ x ∈ L2, x ∈ L1) → (∀ x ∈ L1, x ∉ L2 → f x = 0) →
      sumList L1 f = sumList L2 f := by
    intro L1 L2 f h1 h2 hsub hzero
    have hl : sumList L2 f = sumList L2 (fun y => sumList L1 (fun x => if x = y then f x else 0)) :=
      sumList_congr (fun y hy => (sumList_single h1 (hsub y hy) f).symm)
    rw [hl, sumList_swap]
    symm
    apply sumList_congr; intro x hx
    if hx2 : x ∈ L2 then
      have hcomm : sumList L2 (fun y => if x = y then f x else 0) =
                   sumList L2 (fun y => if y = x then f x else 0) :=
        sumList_congr (fun y _ => by by_cases h : x = y <;> simp [h, eq_comm])
      rw [hcomm, sumList_single h2 hx2 (fun _ => f x)]
    else
      have hcomm : sumList L2 (fun y => if x = y then f x else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : x ≠ y := fun h => hx2 (h ▸ hy)
          rw [ite_eq_right hne])
      rw [hcomm, hzero x hx hx2]
  have hallA_in : ∀ S ∈ allSubsets A, S ∈ Bk := fun S hS => by
    have ⟨hSss, hSA⟩ := (mem_allSubsets hAss).mp hS
    exact mem_subsetsLe.mpr ⟨hSss, fun x hx => hAlt x (hSA x hx),
      Nat.le_trans (nodup_length_le (strictSorted_nodup hSss) hSA) hAlen⟩
  have hallB_in : ∀ T ∈ allSubsets B, T ∈ Bk := fun T hT => by
    have ⟨hTss, hTB⟩ := (mem_allSubsets hBss).mp hT
    exact mem_subsetsLe.mpr ⟨hTss, fun x hx => hBlt x (hTB x hx),
      Nat.le_trans (nodup_length_le (strictSorted_nodup hTss) hTB) hBlen⟩
  have hallK_in : ∀ S ∈ allSubsets K, S ∈ Bk := fun S hS => by
    have ⟨hSss, hSK⟩ := (mem_allSubsets hKss).mp hS
    exact hallA_in S ((mem_allSubsets hAss).mpr ⟨hSss, fun x hx => ((mem_interSorted hAss hBss).mp (hSK x hx)).1⟩)
  -- Split `locOrthEntry` into 3 pieces: diag (`S = T`), up (`|T|=|S|+1, S ⊆ T`), down (`|S|=|T|+1, T ⊆ S`)
  let eUp (S T : List Nat) : Bool := (T.length == S.length + 1) && isSubsetBool S T
  have hsplit3 :
      sumList Bk (fun S => sumList Bk (fun T =>
        if isSubsetBool S A && isSubsetBool T B then locOrthEntry k S T else 0)) =
      sumList (allSubsets K) (fun S =>
        ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int)) -
      sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T =>
        if eUp S T then (3 ^ T.length : Int) else 0)) -
      sumList (allSubsets B) (fun T => sumList (allSubsets A) (fun S =>
        if eUp T S then (3 ^ S.length : Int) else 0)) := by
    -- First restrict outer sums from `Bk` to `allSubsets A` and `allSubsets B`
    have hres :
        sumList Bk (fun S => sumList Bk (fun T =>
          if isSubsetBool S A && isSubsetBool T B then locOrthEntry k S T else 0)) =
        sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T => locOrthEntry k S T)) := by
      rw [hfilter Bk (allSubsets A) _ hBk_nd (nodup_allSubsets A hAss) hallA_in (fun S hS hnot => by
        have hf : isSubsetBool S A = false := by
          cases hb : isSubsetBool S A with
          | false => rfl
          | true =>
            exact False.elim (hnot ((mem_allSubsets hAss).mpr ⟨(mem_subsetsLe.mp hS).1, isSubsetBool_eq_true.mp hb⟩))
        exact sumList_eq_zero (fun _ _ => by simp [hf]))]
      apply sumList_congr; intro S hS
      have hSA : isSubsetBool S A = true := isSubsetBool_eq_true.mpr ((mem_allSubsets hAss).mp hS).2
      rw [hfilter Bk (allSubsets B) _ hBk_nd (nodup_allSubsets B hBss) hallB_in (fun T hT hnot => by
        have hf : isSubsetBool T B = false := by
          cases hb : isSubsetBool T B with
          | false => rfl
          | true =>
            exact False.elim (hnot ((mem_allSubsets hBss).mpr ⟨(mem_subsetsLe.mp hT).1, isSubsetBool_eq_true.mp hb⟩))
        simp [hSA, hf])]
      apply sumList_congr; intro T hT
      have hTB : isSubsetBool T B = true := isSubsetBool_eq_true.mpr ((mem_allSubsets hBss).mp hT).2
      simp [hSA, hTB]
    rw [hres]
    have hpt3 : ∀ S ∈ allSubsets A, ∀ T ∈ allSubsets B,
        locOrthEntry k S T =
        (if S = T then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) else 0) -
        (if eUp S T then (3 ^ T.length : Int) else 0) -
        (if eUp T S then (3 ^ S.length : Int) else 0) := by
      intro S _ T _
      unfold locOrthEntry
      by_cases hST : S = T
      · subst hST
        have hne : eUp S S = false := by simp [eUp]
        simp [hne]
      · rw [ite_eq_right hST, ite_eq_right hST]
        by_cases hu1 : eUp S T = true
        · have hu1' : (T.length = S.length + 1 && isSubsetBool S T) = true := by
            simp only [eUp, Bool.and_eq_true, beq_iff_eq] at hu1; simp [hu1.1, hu1.2]
          have hu2 : eUp T S = false := by
            simp only [eUp, Bool.and_eq_true, beq_iff_eq] at hu1 ⊢
            have : (S.length == T.length + 1) = false := beq_false_of_ne (by omega); simp [this]
          simp [hu1, hu1', hu2]
        · have hu1_f : eUp S T = false := Bool.eq_false_iff.mpr hu1
          have hu1' : (T.length = S.length + 1 && isSubsetBool S T) = false := by
            cases hb : (T.length = S.length + 1 && isSubsetBool S T) with
            | false => rfl
            | true =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
              have : eUp S T = true := by simp [eUp, hb.1, hb.2]
              rw [hu1_f] at this; cases this
          rw [hu1', hu1_f]; simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
          by_cases hu2 : eUp T S = true
          · have hu2' : (S.length = T.length + 1 && isSubsetBool T S) = true := by
              simp only [eUp, Bool.and_eq_true, beq_iff_eq] at hu2; simp [hu2.1, hu2.2]
            rw [hu2, hu2']; simp only [↓reduceIte, Int.zero_sub]
          · have hu2_f : eUp T S = false := Bool.eq_false_iff.mpr hu2
            have hu2' : (S.length = T.length + 1 && isSubsetBool T S) = false := by
              cases hb : (S.length = T.length + 1 && isSubsetBool T S) with
              | false => rfl
              | true =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
                have : eUp T S = true := by simp [eUp, hb.1, hb.2]
                rw [hu2_f] at this; cases this
            rw [hu2_f, hu2']; simp
    have hlin : sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T => locOrthEntry k S T)) =
        sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T =>
          if S = T then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) else 0)) -
        sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T => if eUp S T then (3 ^ T.length : Int) else 0)) -
        sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T => if eUp T S then (3 ^ S.length : Int) else 0)) := by
      rw [← sumList_sub, ← sumList_sub]
      apply sumList_congr; intro S hS
      rw [← sumList_sub, ← sumList_sub]
      exact sumList_congr (fun T hT => hpt3 S hS T hT)
    rw [hlin]
    -- Simplify diagonal term to `allSubsets K`, and swap third term
    have hdiagK :
        sumList (allSubsets A) (fun S => sumList (allSubsets B) (fun T =>
          if S = T then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) else 0)) =
        sumList (allSubsets K) (fun S =>
          ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int)) := by
      rw [hfilter (allSubsets A) (allSubsets K) _ (nodup_allSubsets A hAss) (nodup_allSubsets K hKss)
        (fun S hS => by
          have ⟨hSss, hSK⟩ := (mem_allSubsets hKss).mp hS
          exact (mem_allSubsets hAss).mpr ⟨hSss, fun x hx => ((mem_interSorted hAss hBss).mp (hSK x hx)).1⟩)
        (fun S hS hnotK => by
          have hnotB : S ∉ allSubsets B := by
            intro hSB
            have ⟨hSss, hSA⟩ := (mem_allSubsets hAss).mp hS
            have ⟨_, hSB'⟩ := (mem_allSubsets hBss).mp hSB
            exact hnotK ((mem_allSubsets hKss).mpr ⟨hSss, fun x hx => (mem_interSorted hAss hBss).mpr ⟨hSA x hx, hSB' x hx⟩⟩)
          exact sumList_eq_zero (fun T hT => by
            have hne : S ≠ T := fun h => hnotB (h ▸ hT)
            rw [ite_eq_right hne]))]
      apply sumList_congr; intro S hS
      have ⟨hSss, hSK⟩ := (mem_allSubsets hKss).mp hS
      have hSB : S ∈ allSubsets B :=
        (mem_allSubsets hBss).mpr ⟨hSss, fun x hx => ((mem_interSorted hAss hBss).mp (hSK x hx)).2⟩
      have hcomm : sumList (allSubsets B) (fun T =>
            if S = T then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) else 0) =
          sumList (allSubsets B) (fun T =>
            if T = S then ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int) else 0) :=
        sumList_congr (fun T _ => by by_cases h : S = T <;> simp [h, eq_comm])
      rw [hcomm, sumList_single (nodup_allSubsets B hBss) hSB]
    rw [hdiagK]
    congr 1
    exact sumList_swap (allSubsets A) (allSubsets B) (fun S T => if eUp T S then (3 ^ S.length : Int) else 0)
  -- Helper: evaluate `∑_{S ∈ allSubsets X} ∑_{T ∈ allSubsets Y} (if eUp S T then 3^{|T|} else 0)`
  -- Since `S ⊆ X` and `S ⊆ T ⊆ Y`, `S` must lie in `X ∩ Y` (`allSubsets (interSorted X Y)`), and for each
  -- `S ⊆ X ∩ Y`, the valid `T = insertSorted j S` correspond 1-to-1 with `j ∈ Y \ S` (`|Y| - |S|` choices)!
  have heUp_eval : ∀ (X Y : List Nat), StrictSorted X → StrictSorted Y →
      sumList (allSubsets X) (fun S => sumList (allSubsets Y) (fun T => if eUp S T then (3 ^ T.length : Int) else 0)) =
      3 * sumList (allSubsets (interSorted X Y)) (fun S => ((Y.length : Int) - (S.length : Int)) * (3 ^ S.length : Int)) := by
    intro X Y hXss hYss
    let XY := interSorted X Y
    have hXYss := strictSorted_interSorted hXss hYss
    -- Restrict outer sum from `allSubsets X` to `allSubsets XY`
    rw [hfilter (allSubsets X) (allSubsets XY) _ (nodup_allSubsets X hXss) (nodup_allSubsets XY hXYss)
      (fun S hS => by
        have ⟨hSss, hSXY⟩ := (mem_allSubsets hXYss).mp hS
        exact (mem_allSubsets hXss).mpr ⟨hSss, fun x hx => ((mem_interSorted hXss hYss).mp (hSXY x hx)).1⟩)
      (fun S hS hnotXY => by
        apply sumList_eq_zero; intro T hT
        cases he : eUp S T with
        | false => rfl
        | true =>
          simp only [eUp, Bool.and_eq_true, beq_iff_eq, isSubsetBool_eq_true] at he
          have ⟨hSss, hSX⟩ := (mem_allSubsets hXss).mp hS
          have ⟨_, hTY⟩ := (mem_allSubsets hYss).mp hT
          exact False.elim (hnotXY ((mem_allSubsets hXYss).mpr
            ⟨hSss, fun x hx => (mem_interSorted hXss hYss).mpr ⟨hSX x hx, hTY x (he.2 x hx)⟩⟩)))]
    rw [← sumList_mul_left]
    apply sumList_congr; intro S hS
    have ⟨hSss, hSXY⟩ := (mem_allSubsets hXYss).mp hS
    have hSY : ∀ x ∈ S, x ∈ Y := fun x hx => ((mem_interSorted hXss hYss).mp (hSXY x hx)).2
    -- Map `T ∈ allSubsets Y` with `eUp S T` bijectively to `j ∈ Y` with `j ∉ S`!
    have hbij : sumList (allSubsets Y) (fun T => if eUp S T then (1 : Int) else 0) =
        (Y.length : Int) - (S.length : Int) := by
      have hrow : ∀ T ∈ allSubsets Y,
          (if eUp S T then (1 : Int) else 0) =
          sumList Y (fun j => if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0) := by
        intro T hT
        have ⟨hTss, hTY⟩ := (mem_allSubsets hYss).mp hT
        cases he : eUp S T with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          symm; apply sumList_eq_zero; intro j hjY
          cases hSj : S.elem j with
          | true => simp
          | false =>
            have hnotS : j ∉ S := fun h => by rw [elem_eq_true_iff_mem.mpr h] at hSj; cases hSj
            by_cases hTeq : T = insertSorted j S
            · subst hTeq
              -- Contradicts `eUp S (insertSorted j S) = false`!
              have hlen_ins := length_insertSorted_of_not_mem j hnotS
              have hsub_ins : isSubsetBool S (insertSorted j S) = true :=
                isSubsetBool_eq_true.mpr (fun x hx => mem_insertSorted.mpr (Or.inr hx))
              have htrue : eUp S (insertSorted j S) = true := by simp [eUp, hlen_ins, hsub_ins]
              rw [htrue] at he; cases he
            · simp [hTeq]
        | true =>
          simp only [↓reduceIte]
          simp only [eUp, Bool.and_eq_true, beq_iff_eq, isSubsetBool_eq_true] at he
          obtain ⟨hTlen, hsubST⟩ := he
          -- Find unique `j0 ∈ T \ S`
          have hex : ∃ j ∈ T, j ∉ S := by
            cases hfind : T.any (fun j => !(S.elem j)) with
            | true =>
              simp only [List.any_eq_true, Bool.not_eq_true'] at hfind
              obtain ⟨j, hjT, hjS⟩ := hfind
              exact ⟨j, hjT, fun h => by rw [elem_eq_true_iff_mem.mpr h] at hjS; cases hjS⟩
            | false =>
              have hall : ∀ y ∈ T, y ∈ S := fun y hy => by
                cases hye : S.elem y with
                | true => exact elem_eq_true_iff_mem.mp hye
                | false =>
                  have : T.any (fun j => !(S.elem j)) = true := List.any_eq_true.mpr ⟨y, hy, by rw [hye]; rfl⟩
                  rw [hfind] at this; cases this
              have := nodup_length_le (strictSorted_nodup hTss) hall; omega
          obtain ⟨j0, hj0T, hj0S⟩ := hex
          have hT_eq : T = insertSorted j0 S := by
            have hins_ss := strictSorted_insertSorted j0 hSss
            have hins_sub : ∀ x ∈ insertSorted j0 S, x ∈ T := fun x hx => by
              rw [mem_insertSorted] at hx; rcases hx with rfl | hxS; exact hj0T; exact hsubST x hxS
            have hins_len := length_insertSorted_of_not_mem j0 hj0S
            apply strictSorted_ext hTss hins_ss
            intro x; constructor
            · intro hxT
              if hxI : x ∈ insertSorted j0 S then exact hxI
              else
                have hnd2 : (x :: insertSorted j0 S).Nodup := List.nodup_cons.mpr ⟨hxI, strictSorted_nodup hins_ss⟩
                have hsub2 : ∀ y ∈ (x :: insertSorted j0 S), y ∈ T := fun y hy => by
                  simp only [List.mem_cons] at hy; rcases hy with rfl | hyI; exact hxT; exact hins_sub y hyI
                have := nodup_length_le hnd2 hsub2
                simp only [List.length_cons] at this; omega
            · exact hins_sub x
          have hcongrY : sumList Y (fun j => if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0) =
              sumList Y (fun j => if j = j0 then (1 : Int) else 0) := by
            apply sumList_congr; intro j _
            by_cases hjj : j = j0
            · subst hjj
              have hf : S.elem j = false := by
                cases h : S.elem j with
                | false => rfl
                | true => exact False.elim (hj0S (elem_eq_true_iff_mem.mp h))
              rw [hf, hT_eq]; simp
            · rw [ite_eq_right hjj]
              cases hSj : S.elem j with
              | true => simp
              | false =>
                have hnotS : j ∉ S := fun h => by rw [elem_eq_true_iff_mem.mpr h] at hSj; cases hSj
                have hneT : T ≠ insertSorted j S := by
                  intro heq
                  have hj_in : j ∈ T := heq ▸ (mem_insertSorted.mpr (Or.inl rfl))
                  rw [hT_eq, mem_insertSorted] at hj_in
                  rcases hj_in with rfl | hjS
                  · exact hjj rfl
                  · exact hnotS hjS
                simp [hneT]
          rw [hcongrY, sumList_single (strictSorted_nodup hYss) (hTY j0 hj0T)]
      rw [sumList_congr hrow, sumList_swap]
      have hinner : sumList Y (fun j => sumList (allSubsets Y) (fun T =>
            if !(S.elem j) && (T == insertSorted j S) then (1 : Int) else 0)) =
          sumList Y (fun j => if S.elem j then (0 : Int) else 1) := by
        apply sumList_congr; intro j hjY
        cases hSj : S.elem j with
        | true => simp [sumList_zero]
        | false =>
          simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hinY : insertSorted j S ∈ allSubsets Y :=
            (mem_allSubsets hYss).mpr ⟨strictSorted_insertSorted j hSss, fun x hx => by
              rw [mem_insertSorted] at hx; rcases hx with rfl | hxS; exact hjY; exact hSY x hxS⟩
          have hc : sumList (allSubsets Y) (fun T => if (T == insertSorted j S) = true then (1 : Int) else 0) =
              sumList (allSubsets Y) (fun T => if T = insertSorted j S then (1 : Int) else 0) :=
            sumList_congr (fun T _ => by by_cases h : T = insertSorted j S <;> simp [h])
          rw [hc, sumList_single (nodup_allSubsets Y hYss) hinY]
      rw [hinner]
      have hadd : sumList Y (fun j => if S.elem j then (1 : Int) else 0) +
                  sumList Y (fun j => if S.elem j then (0 : Int) else 1) = (Y.length : Int) := by
        rw [← sumList_add]
        have hc : sumList Y (fun j => (if S.elem j then (1 : Int) else 0) +
            (if S.elem j then (0 : Int) else 1)) = sumList Y (fun _ => 1) :=
          sumList_congr (fun j _ => by cases S.elem j <;> simp)
        rw [hc, sumList_const]; omega
      have hScnt : sumList Y (fun j => if S.elem j then (1 : Int) else 0) = (S.length : Int) := by
        have hc : sumList Y (fun j => if S.elem j then (1 : Int) else 0) =
            sumList Y (fun j => sumList S (fun x => if x = j then (1 : Int) else 0)) := by
          apply sumList_congr; intro j _
          cases hSj : S.elem j with
          | true => rw [ite_eq_left rfl, sumList_single (strictSorted_nodup hSss) (elem_eq_true_iff_mem.mp hSj)]
          | false =>
            have hn : j ∉ S := fun h => by rw [elem_eq_true_iff_mem.mpr h] at hSj; cases hSj
            rw [ite_eq_right (by decide : ¬ (false = true)), sumList_single_zero hn]
        rw [hc, sumList_swap]
        have hc2 : sumList S (fun x => sumList Y (fun j => if x = j then (1 : Int) else 0)) =
            sumList S (fun _ => 1) := by
          apply sumList_congr; intro x hx
          have hc3 : sumList Y (fun j => if x = j then (1 : Int) else 0) =
              sumList Y (fun j => if j = x then (1 : Int) else 0) :=
            sumList_congr (fun j _ => by by_cases h : x = j <;> simp [h, eq_comm])
          rw [hc3, sumList_single (strictSorted_nodup hYss) (hSY x hx)]
        rw [hc2, sumList_const]; omega
      omega
    have hpowT : sumList (allSubsets Y) (fun T => if eUp S T then (3 ^ T.length : Int) else 0) =
        3 * (3 ^ S.length : Int) * sumList (allSubsets Y) (fun T => if eUp S T then (1 : Int) else 0) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro T _
      cases he : eUp S T with
      | false => simp
      | true =>
        simp only [↓reduceIte, Int.mul_one]
        have hTlen : T.length = S.length + 1 := by
          simp only [eUp, Bool.and_eq_true, beq_iff_eq] at he; exact he.1
        rw [hTlen, Int.pow_succ, Int.mul_comm]
    rw [hpowT, hbij]; ac_rfl
  -- Combine all 3 pieces using `sum_pow3_allSubsets` and `sum_len_pow3_allSubsets`!
  have hinter_comm : interSorted B A = K :=
    strictSorted_ext (strictSorted_interSorted hBss hAss) hKss
      (fun x => by simp only [K, mem_interSorted hBss hAss, mem_interSorted hAss hBss]; exact ⟨And.symm, And.symm⟩)
  have hsum_val :
      sumList Bk (fun S => sumList Bk (fun T =>
        if isSubsetBool S A && isSubsetBool T B then locOrthEntry k S T else 0)) =
      ((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ K.length : Int) := by
    rw [hsplit3, heUp_eval A B hAss hBss, heUp_eval B A hBss hAss, hinter_comm]
    -- Multiply by 4 to eliminate fractions cleanly!
    have hmul4 :
        4 * (sumList (allSubsets K) (fun S => ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int)) -
             3 * sumList (allSubsets K) (fun S => ((B.length : Int) - (S.length : Int)) * (3 ^ S.length : Int)) -
             3 * sumList (allSubsets K) (fun S => ((A.length : Int) - (S.length : Int)) * (3 ^ S.length : Int))) =
        4 * (((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ K.length : Int)) := by
      let S0 := sumList (allSubsets K) (fun S => (3 ^ S.length : Int))
      let S1 := sumList (allSubsets K) (fun S => (S.length : Int) * (3 ^ S.length : Int))
      have hS0 : S0 = (4 ^ K.length : Int) := sum_pow3_allSubsets K
      have hS1 : 4 * S1 = 3 * (K.length : Int) * (4 ^ K.length : Int) := sum_len_pow3_allSubsets K
      have e1 : sumList (allSubsets K) (fun S => ((3 * k : Int) - 4 - 2 * (S.length : Int)) * (3 ^ S.length : Int)) =
          ((3 * k : Int) - 4) * S0 - 2 * S1 := by
        dsimp only [S0, S1]
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_sub]
        apply sumList_congr; intro S _
        rw [Int.sub_mul]; congr 1; ac_rfl
      have e2 : sumList (allSubsets K) (fun S => ((B.length : Int) - (S.length : Int)) * (3 ^ S.length : Int)) =
          (B.length : Int) * S0 - S1 := by
        dsimp only [S0, S1]
        rw [← sumList_mul_left, ← sumList_sub]
        apply sumList_congr; intro S _
        rw [Int.sub_mul]
      have e3 : sumList (allSubsets K) (fun S => ((A.length : Int) - (S.length : Int)) * (3 ^ S.length : Int)) =
          (A.length : Int) * S0 - S1 := by
        dsimp only [S0, S1]
        rw [← sumList_mul_left, ← sumList_sub]
        apply sumList_congr; intro S _
        rw [Int.sub_mul]
      rw [e1, e2, e3]
      -- Simplify `4 * (((3k-4)*S0 - 2*S1) - 3*(|B|*S0 - S1) - 3*(|A|*S0 - S1))`
      -- `= 4 * ((3k - 4 - 3|A| - 3|B|) * S0) + 4 * (4 * S1)`!
      have hcomb :
          4 * (((3 * k : Int) - 4) * S0 - 2 * S1 - 3 * ((B.length : Int) * S0 - S1) -
               3 * ((A.length : Int) * S0 - S1)) =
          4 * ((3 * k : Int) - 4 - 3 * (B.length : Int) - 3 * (A.length : Int)) * S0 + 4 * (4 * S1) := by
        have hR : 4 * ((3 * k : Int) - 4 - 3 * (B.length : Int) - 3 * (A.length : Int)) * S0 =
            4 * (((3 * k : Int) - 4) * S0) - 4 * (3 * ((B.length : Int) * S0)) - 4 * (3 * ((A.length : Int) * S0)) := by
          rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
          have a1 : 4 * (3 * (B.length : Int)) * S0 = 4 * (3 * ((B.length : Int) * S0)) := by ac_rfl
          have a2 : 4 * (3 * (A.length : Int)) * S0 = 4 * (3 * ((A.length : Int) * S0)) := by ac_rfl
          have a3 : 4 * ((3 * k : Int) - 4) * S0 = 4 * (((3 * k : Int) - 4) * S0) := by ac_rfl
          omega
        rw [hR]
        omega
      rw [hcomb, hS0, hS1]
      have hU_int : (U.length : Int) + (K.length : Int) = (A.length : Int) + (B.length : Int) := by
        dsimp only [U, K]; omega
      have hfac :
          4 * ((3 * k : Int) - 4 - 3 * (B.length : Int) - 3 * (A.length : Int)) * (4 ^ K.length : Int) +
          4 * (3 * (K.length : Int) * (4 ^ K.length : Int)) =
          4 * (((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ K.length : Int)) := by
        have h1 : 4 * (3 * (K.length : Int) * (4 ^ K.length : Int)) =
            4 * (3 * (K.length : Int)) * (4 ^ K.length : Int) := by ac_rfl
        rw [h1, ← Int.add_mul, ← Int.mul_add, ← Int.mul_assoc]
        congr 1; congr 1; omega
      exact hfac
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : Int) ≠ 0) hmul4
  rw [hlhs, hsum_val]
  -- Pure power arithmetic: `4^{2r - |U|} = 4^{r - |A|} * 4^{r - |B|} * 4^{|K|}`!
  have hpow : (4 ^ (r - A.length) : Int) * (4 ^ (r - B.length) : Int) *
      (((3 * k : Int) - 4 - 3 * (U.length : Int)) * (4 ^ K.length : Int)) =
      ((3 * k : Int) - 4 - 3 * (U.length : Int)) *
        ((4 ^ (r - A.length) : Int) * (4 ^ (r - B.length) : Int) * (4 ^ K.length : Int)) := by ac_rfl
  rw [hpow]
  congr 1
  rw [← Int.pow_add, ← Int.pow_add]
  congr 1
  dsimp only [U, K]; omega

/-- **Part 2 of Main Theorem: Every Degree-1 `k`-AP Localizing Matrix is PSD (`M_{r-1}(P) ⪰ 0`)**
    for EVERY `r ≥ 2`, EVERY `k ≥ 2 * r`, EVERY `N : Nat`, and EVERY `k`-AP `P ⊆ [0, N)`! -/
theorem muSzem_loc_psd {k r : Nat} (hr : 2 ≤ r) (hk : 2 * r ≤ k) (N a d : Nat)
    (hd : 0 < d) (_hbound : a + (k - 1) * d < N) (v : List Nat → Int) :
    0 ≤ sumList (subsetsLe N (r - 1)) (fun I =>
      sumList (subsetsLe N (r - 1)) (fun J =>
        v I * v J *
          (((k - 1 : Nat) : Int) * muSzem r k (unionSorted I J) -
           sumRange k (fun j => muSzem r k (insertSorted (a + j * d) (unionSorted I J)))))) := by
  let BN := subsetsLe N (r - 1)
  let Bk := subsetsLe k (r - 1)
  -- First show `muSzem r k` equals `muBern r` on every union `I ∪ J` and `I ∪ J ∪ {a + j*d}`
  -- because `|I ∪ J ∪ {x}| ≤ 2*(r - 1) + 1 = 2r - 1 < 2r ≤ k`!
  have hno_kap_small : ∀ S : List Nat, S.length < k → muSzem r k S = muBern r S := by
    intro S hSlen
    unfold muSzem
    cases hb : hasKAPBool k S with
    | false => rfl
    | true =>
      have ⟨a0, d0, hd0, hall⟩ := (hasKAPBool_eq_true (by omega : 2 ≤ k)).mp hb
      let AP := (List.range k).map (fun j => a0 + j * d0)
      have hAP_nd : AP.Nodup :=
        nodup_map (fun j1 j2 heq => Nat.eq_of_mul_eq_mul_right hd0 (by omega)) List.nodup_range
      have hge := nodup_length_le hAP_nd (fun x hx => by
        simp only [AP, List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx; exact hall j hj)
      have hAP_len : AP.length = k := by simp [AP]
      omega
  -- Partition any `I ∈ BN` into `projIn I ⊆ [0, k)` (AP indices) and `projOut I ⊆ [0, N) \ P`!
  let inP (x : Nat) : Bool := (a <= x) && ((x - a) % d == 0) && ((x - a) / d < k)
  let projIn (I : List Nat) : List Nat := (I.filter inP).map (fun x => (x - a) / d)
  let projOut (I : List Nat) : List Nat := I.filter (fun x => !(inP x))
  have hinP_iff : ∀ x : Nat, inP x = true ↔ ∃ j, j < k ∧ x = a + j * d := by
    intro x
    simp only [inP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨⟨hle, hmod⟩, hlt⟩
      refine ⟨(x - a) / d, hlt, ?_⟩
      have hdiv := Nat.div_add_mod (x - a) d
      rw [hmod, Nat.add_zero, Nat.mul_comm] at hdiv; omega
    · rintro ⟨j, hj, rfl⟩
      have hsub : a + j * d - a = j * d := by omega
      rw [hsub, Nat.mul_mod_left, Nat.mul_div_cancel j hd]
      exact ⟨⟨by omega, rfl⟩, hj⟩
  have hdiv_ap : ∀ (x j : Nat), x = a + j * d → (x - a) / d = j := by
    intro x j hx
    rw [hx]
    have hsub : a + j * d - a = j * d := by omega
    rw [hsub, Nat.mul_div_cancel j hd]
  have hfilter_ss : ∀ (p : Nat → Bool) (L : List Nat), StrictSorted L → StrictSorted (L.filter p) := by
    intro p L; induction L with
    | nil => intro _; trivial
    | cons x xs ih =>
      intro hL; simp only [List.filter_cons]
      split
      · refine ⟨fun y hy => hL.1 y (List.mem_filter.mp hy).1, ih hL.2⟩
      · exact ih hL.2
  have hmono_projIn : ∀ L : List Nat, StrictSorted L → StrictSorted (projIn L) := by
    have hmono : ∀ M : List Nat, StrictSorted M → (∀ x ∈ M, inP x = true) →
        StrictSorted (M.map (fun x => (x - a) / d)) := by
      intro M; induction M with
      | nil => intro _ _; trivial
      | cons x xs ih =>
        intro hM hP
        refine ⟨?_, ih hM.2 (fun y hy => hP y (List.mem_cons_of_mem x hy))⟩
        intro z hz; simp only [List.mem_map] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hxy := hM.1 y hy
        obtain ⟨jx, _, hx⟩ := (hinP_iff x).mp (hP x (List.mem_cons_self ..))
        obtain ⟨jy, _, hy'⟩ := (hinP_iff y).mp (hP y (List.mem_cons_of_mem x hy))
        dsimp only
        rw [hdiv_ap x jx hx, hdiv_ap y jy hy']
        exact Nat.lt_of_mul_lt_mul_right (by omega : jx * d < jy * d)
    intro L hL
    exact hmono (L.filter inP) (hfilter_ss inP L hL) (fun x hx => (List.mem_filter.mp hx).2)
  have hprojIn_mem : ∀ I ∈ BN, projIn I ∈ Bk := by
    intro I hI
    have ⟨hIss, _, hIlen⟩ := mem_subsetsLe.mp hI
    apply mem_subsetsLe.mpr
    refine ⟨hmono_projIn I hIss, ?_, ?_⟩
    · intro j hj
      simp only [projIn, List.mem_map, List.mem_filter] at hj
      obtain ⟨x, ⟨_, hPx⟩, rfl⟩ := hj
      obtain ⟨j0, hj0, hx⟩ := (hinP_iff x).mp hPx
      rw [hdiv_ap x j0 hx]; exact hj0
    · simp only [projIn, List.length_map]
      exact Nat.le_trans (List.length_filter_le inP I) hIlen
  have hprojOut_mem : ∀ I ∈ BN, projOut I ∈ BN := by
    intro I hI
    have ⟨hIss, hIlt, hIlen⟩ := mem_subsetsLe.mp hI
    exact mem_subsetsLe.mpr ⟨hfilter_ss _ I hIss,
      fun x hx => hIlt x (List.mem_filter.mp hx).1,
      Nat.le_trans (List.length_filter_le _ I) hIlen⟩
  have hlen_part : ∀ L : List Nat, (projIn L).length + (projOut L).length = L.length := by
    intro L
    simp only [projIn, projOut, List.length_map]
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases inP x <;> simp <;> omega
  have hproj_mem_in : ∀ (L : List Nat) (j : Nat), j < k → (j ∈ projIn L ↔ a + j * d ∈ L) := by
    intro L j hj
    simp only [projIn, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxL, hPx⟩, heq⟩
      obtain ⟨j0, _, hx⟩ := (hinP_iff x).mp hPx
      rw [hdiv_ap x j0 hx] at heq; subst heq; rw [← hx]; exact hxL
    · intro hmem
      exact ⟨a + j * d, ⟨hmem, (hinP_iff _).mpr ⟨j, hj, rfl⟩⟩, hdiv_ap _ j rfl⟩
  have hproj_union : ∀ I ∈ BN, ∀ J ∈ BN,
      projIn (unionSorted I J) = unionSorted (projIn I) (projIn J) ∧
      projOut (unionSorted I J) = unionSorted (projOut I) (projOut J) := by
    intro I hI J hJ
    have hIss := (mem_subsetsLe.mp hI).1
    have hJss := (mem_subsetsLe.mp hJ).1
    have hUss := strictSorted_unionSorted hIss hJss
    have hpiI := (mem_subsetsLe.mp (hprojIn_mem I hI)).1
    have hpiJ := (mem_subsetsLe.mp (hprojIn_mem J hJ)).1
    have hpoI := (mem_subsetsLe.mp (hprojOut_mem I hI)).1
    have hpoJ := (mem_subsetsLe.mp (hprojOut_mem J hJ)).1
    constructor
    · apply strictSorted_ext (hmono_projIn _ hUss) (strictSorted_unionSorted hpiI hpiJ)
      intro j
      if hjk : j < k then
        rw [hproj_mem_in _ j hjk, mem_unionSorted, mem_unionSorted,
            hproj_mem_in _ j hjk, hproj_mem_in _ j hjk]
      else
        constructor
        · intro hj
          simp only [projIn, List.mem_map, List.mem_filter] at hj
          obtain ⟨x, ⟨_, hPx⟩, rfl⟩ := hj
          obtain ⟨j0, hj0, hx⟩ := (hinP_iff x).mp hPx
          rw [hdiv_ap x j0 hx] at hjk; exact False.elim (hjk hj0)
        · intro hj
          rw [mem_unionSorted] at hj
          rcases hj with h1 | h2
          · have := (mem_subsetsLe.mp (hprojIn_mem I hI)).2.1 j h1; omega
          · have := (mem_subsetsLe.mp (hprojIn_mem J hJ)).2.1 j h2; omega
    · apply strictSorted_ext (hfilter_ss _ _ hUss) (strictSorted_unionSorted hpoI hpoJ)
      intro x
      dsimp only [projOut]
      simp only [List.mem_filter, mem_unionSorted]
      exact ⟨fun ⟨h1, h2⟩ => by rcases h1 with hi | hj; exact Or.inl ⟨hi, h2⟩; exact Or.inr ⟨hj, h2⟩,
             fun h => by rcases h with ⟨hi, h2⟩ | ⟨hj, h2⟩; exact ⟨Or.inl hi, h2⟩; exact ⟨Or.inr hj, h2⟩⟩
  have hproj_insert : ∀ (L : List Nat) (j : Nat), StrictSorted L → j < k →
      (insertSorted (a + j * d) L).length =
      (insertSorted j (projIn L)).length + (projOut L).length := by
    intro L j hLss hj
    have hLins_ss := strictSorted_insertSorted (a + j * d) hLss
    rw [← hlen_part (insertSorted (a + j * d) L)]
    have hpi_eq : projIn (insertSorted (a + j * d) L) = insertSorted j (projIn L) := by
      apply strictSorted_ext (hmono_projIn _ hLins_ss) (strictSorted_insertSorted j (hmono_projIn L hLss))
      intro m
      if hmk : m < k then
        rw [hproj_mem_in _ m hmk, mem_insertSorted, mem_insertSorted, hproj_mem_in _ m hmk]
        constructor
        · rintro (heq | hmL)
          · left; exact Nat.eq_of_mul_eq_mul_right hd (by omega)
          · right; exact hmL
        · rintro (rfl | hmL)
          · left; rfl
          · right; exact hmL
      else
        constructor
        · intro hm
          simp only [projIn, List.mem_map, List.mem_filter] at hm
          obtain ⟨x, ⟨_, hPx⟩, rfl⟩ := hm
          obtain ⟨j0, hj0, hx⟩ := (hinP_iff x).mp hPx
          rw [hdiv_ap x j0 hx] at hmk; exact False.elim (hmk hj0)
        · intro hm
          rw [mem_insertSorted] at hm
          rcases hm with rfl | hm2
          · omega
          · simp only [projIn, List.mem_map, List.mem_filter] at hm2
            obtain ⟨x, ⟨_, hPx⟩, rfl⟩ := hm2
            obtain ⟨j0, hj0, hx⟩ := (hinP_iff x).mp hPx
            rw [hdiv_ap x j0 hx] at hmk; exact False.elim (hmk hj0)
    have hpo_eq : projOut (insertSorted (a + j * d) L) = projOut L := by
      apply strictSorted_ext (hfilter_ss _ _ hLins_ss) (hfilter_ss _ _ hLss)
      intro x
      simp only [List.mem_filter, mem_insertSorted, Bool.not_eq_true']
      constructor
      · rintro ⟨rfl | hxL, hnotP⟩
        · have ht := (hinP_iff (a + j * d)).mpr ⟨j, hj, rfl⟩
          rw [ht] at hnotP; cases hnotP
        · exact ⟨hxL, hnotP⟩
      · rintro ⟨hxL, hnotP⟩
        exact ⟨Or.inr hxL, hnotP⟩
    rw [hpi_eq, hpo_eq]
  -- Now prove `4 * (localizing quadratic form) = ∑_{U ∈ BN} 3^{|U|} * (locOrth_quad c_U) ≥ 0`!
  let cU (U S : List Nat) : Int :=
    sumList BN (fun I =>
      if isSubsetBool U (projOut I) && isSubsetBool S (projIn I) then
        (4 ^ (r - I.length) : Int) * v I
      else 0)
  have hmain_eq :
      (4 ^ (2 * r) : Int) * (4 * sumList BN (fun I => sumList BN (fun J =>
        v I * v J *
          (((k - 1 : Nat) : Int) * muSzem r k (unionSorted I J) -
           sumRange k (fun j => muSzem r k (insertSorted (a + j * d) (unionSorted I J))))))) =
      (4 ^ (2 * r) : Int) * sumList BN (fun U => (3 ^ U.length : Int) *
        sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T))) := by
    -- Wait: check exact power of 4! We don't even need an extra `4^{2r}` factor — let's check directly!
    -- On `(I, J)`:
    --   `4 * ((k-1) * 4^{2r - |U_in| - |U_out|} - ∑_{j < k} 4^{2r - |U_in ∪ {j}| - |U_out|})`
    --   With `4^{|U_out|} * 4^{2r - |U_in| - |U_out|} = 4^{2r - |U_in|}`!
    --   WAIT: `2r - |U_in| - |U_out| = (r - |I_in| - |I_out|) + (r - |J_in| - |J_out|) + |K_in| + |K_out|`
    --   `= (r - |I|) + (r - |J|) + |K_in| + |K_out|`!
    --   And `loc_monomial_eq_orth` already gives `4^{r - |I_in|} * 4^{r - |J_in|} * ∑ locOrth = 4^{2r - |U_in|} * (3k-4-3|U_in|)`!
    --   So multiplying by `4^{r - |I_out|} * 4^{r - |J_out|} * 4^{|K_out|} = 4^{2r - |U_out|}` gives an EXTRA `4^{2r}` on the RHS!
    --   Let's check:
    --   `(4^{r - |I|} * 4^{r - |J|}) * 4^{|K_out|} * (∑ locOrth = 4^{|K_in|} * (3k-4-3|U_in|))`
    --   `= 4^{2r - |I| - |J| + |K_out| + |K_in|} * (3k - 4 - 3|U_in|)`
    --   `= 4^{2r - |I ∪ J|} * (3k - 4 - 3|U_in|)`!
    --   THAT'S **EXACTLY** EQUAL TO THE LHS WITH **NO** EXTRA `4^{2r}` AT ALL!!
    congr 1
    -- Expand RHS `∑_{U ∈ BN} 3^{|U|} ∑_{S, T ∈ Bk} cU U S * cU U T * locOrthEntry k S T`
    have hrhs_exp :
        sumList BN (fun U => (3 ^ U.length : Int) *
          sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T))) =
        sumList BN (fun I => sumList BN (fun J =>
          v I * v J * ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) *
            sumList BN (fun U =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then (3 ^ U.length : Int) else 0) *
            sumList Bk (fun S => sumList Bk (fun T =>
              if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then locOrthEntry k S T else 0))))) := by
      have h1 : ∀ U ∈ BN,
          (3 ^ U.length : Int) *
            sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T)) =
          sumList BN (fun I => sumList BN (fun J =>
            v I * v J * ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) *
              (if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then (3 ^ U.length : Int) else 0) *
              sumList Bk (fun S => sumList Bk (fun T =>
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then locOrthEntry k S T else 0))))) := by
        intro U _
        -- Expand `cU U S * cU U T` inside `S, T`
        have hexpST : ∀ S ∈ Bk, ∀ T ∈ Bk,
            cU U S * cU U T * locOrthEntry k S T =
            sumList BN (fun I => sumList BN (fun J =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0
              else 0)) := by
          intro S _ T _
          dsimp only [cU]
          rw [← sumList_mul_right, ← sumList_mul_right]
          apply sumList_congr; intro I _
          rw [← sumList_mul_left, ← sumList_mul_right]
          apply sumList_congr; intro J _
          cases hUI : isSubsetBool U (projOut I) <;>
          cases hUJ : isSubsetBool U (projOut J) <;>
          cases hSI : isSubsetBool S (projIn I) <;>
          cases hTJ : isSubsetBool T (projIn J) <;> simp
        have hcongr1 :
            sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T)) =
            sumList Bk (fun S => sumList Bk (fun T =>
              sumList BN (fun I => sumList BN (fun J =>
                if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                  if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                    ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                  else 0
                else 0)))) :=
          sumList_congr (fun S hS => sumList_congr (fun T hT => hexpST S hS T hT))
        rw [hcongr1]
        -- Swap `T` with `I`, then `T` with `J`, then `S` with `I`, then `S` with `J`!
        have hsw1 : ∀ S ∈ Bk,
            sumList Bk (fun T => sumList BN (fun I => sumList BN (fun J =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0
              else 0))) =
            sumList BN (fun I => sumList BN (fun J => sumList Bk (fun T =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0
              else 0))) := by
          intro S _; rw [sumList_swap]
          exact sumList_congr (fun I _ => sumList_swap Bk BN _)
        rw [sumList_congr hsw1, sumList_swap]
        have hsw2 : ∀ I ∈ BN,
            sumList Bk (fun S => sumList BN (fun J => sumList Bk (fun T =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0
              else 0))) =
            sumList BN (fun J => sumList Bk (fun S => sumList Bk (fun T =>
              if isSubsetBool U (projOut I) && isSubsetBool U (projOut J) then
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0
              else 0))) :=
          fun I _ => sumList_swap Bk BN _
        rw [sumList_congr hsw2, ← sumList_mul_left]
        apply sumList_congr; intro I _
        rw [← sumList_mul_left]
        apply sumList_congr; intro J _
        cases hUIJ : (isSubsetBool U (projOut I) && isSubsetBool U (projOut J)) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul, sumList_zero]
        | true =>
          simp only [↓reduceIte]
          rw [← sumList_mul_left]
          have hpull : ∀ S ∈ Bk,
              (3 ^ U.length : Int) * sumList Bk (fun T =>
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then
                  ((4 ^ (r - I.length) : Int) * v I) * ((4 ^ (r - J.length) : Int) * v J) * locOrthEntry k S T
                else 0) =
              (v I * v J * ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) * (3 ^ U.length : Int))) *
              sumList Bk (fun T =>
                if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then locOrthEntry k S T else 0) := by
            intro S _
            rw [← sumList_mul_left, ← sumList_mul_left]
            apply sumList_congr; intro T _
            cases (isSubsetBool S (projIn I) && isSubsetBool T (projIn J)) <;> simp
            ac_rfl
          rw [sumList_congr hpull, sumList_mul_left]
          ac_rfl
      rw [sumList_congr h1, sumList_swap]
      apply sumList_congr; intro I _
      rw [sumList_swap]
      apply sumList_congr; intro J _
      rw [sumList_mul_left (v I * v J) BN, sumList_mul_right _ BN, sumList_mul_left _ BN]
    rw [hrhs_exp, ← sumList_mul_left]
    apply sumList_congr; intro I hI
    rw [← sumList_mul_left]
    apply sumList_congr; intro J hJ
    have hIlen := (mem_subsetsLe.mp hI).2.2
    have hJlen := (mem_subsetsLe.mp hJ).2.2
    have hIss := (mem_subsetsLe.mp hI).1
    have hJss := (mem_subsetsLe.mp hJ).1
    have hUss := strictSorted_unionSorted hIss hJss
    have hUlen : (unionSorted I J).length ≤ 2 * (r - 1) := by
      have := length_union_add_inter (A := I) (B := J); omega
    -- Replace `muSzem` by `muBern` since every set has size `≤ 2r - 1 < k`
    rw [hno_kap_small (unionSorted I J) (by omega)]
    have hsumR_bern :
        sumRange k (fun j => muSzem r k (insertSorted (a + j * d) (unionSorted I J))) =
        sumRange k (fun j => muBern r (insertSorted (a + j * d) (unionSorted I J))) :=
      sumRange_congr (fun j _ => hno_kap_small _ (by
        have := length_insertSorted_le (a + j * d) (unionSorted I J); omega))
    rw [hsumR_bern]
    -- Apply `sum_pow3_subsetsLe_inter` to `projOut I, projOut J`
    rw [sum_pow3_subsetsLe_inter (hprojOut_mem I hI) (hprojOut_mem J hJ)]
    -- Apply `loc_monomial_eq_orth` to `projIn I, projIn J`!
    have hloc := loc_monomial_eq_orth (by omega : 1 ≤ k) hr (hprojIn_mem I hI) (hprojIn_mem J hJ)
    have ⟨hpuIn, hpuOut⟩ := hproj_union I hI J hJ
    have hlenU := hlen_part (unionSorted I J)
    rw [hpuIn, hpuOut] at hlenU
    have hlenI := hlen_part I
    have hlenJ := hlen_part J
    have hlenOut := length_union_add_inter (A := projOut I) (B := projOut J)
    -- Rewrite `muBern` in terms of `projIn` and `projOut` lengths!
    have hmbU : muBern r (unionSorted I J) = (4 ^ (2 * r - (unionSorted I J).length) : Int) := by
      unfold muBern; rw [ite_eq_left (by omega)]
    have hmbJ :
        sumRange k (fun j => muBern r (insertSorted (a + j * d) (unionSorted I J))) =
        sumRange k (fun j => (4 ^ (2 * r - ((insertSorted j (unionSorted (projIn I) (projIn J))).length +
          (unionSorted (projOut I) (projOut J)).length)) : Int)) := by
      apply sumRange_congr; intro j hj
      have hlen_j := length_insertSorted_le (a + j * d) (unionSorted I J)
      unfold muBern; rw [ite_eq_left (by omega), hproj_insert (unionSorted I J) j hUss hj, hpuIn, hpuOut]
    rw [hmbU, hmbJ]
    -- Factor out `4^{(unionSorted (projOut I) (projOut J)).length}` cleanly via power arithmetic!
    -- Multiply both sides by `4^{|U_out|}`? Even better: just compare `(4^{2r - |U_in| - |U_out|}) * 4^{|U_out|} = 4^{2r - |U_in|}`!
    let Uin := unionSorted (projIn I) (projIn J)
    let Uout := unionSorted (projOut I) (projOut J)
    let Kout := interSorted (projOut I) (projOut J)
    have h4pos : (0 : Int) < (4 ^ Uout.length : Int) := Int.pow_pos (by decide)
    -- Factor out `v I * v J`
    have hfact_v :
        4 * (v I * v J * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int) -
          sumRange k (fun j => (4 ^ (2 * r - ((insertSorted j Uin).length + Uout.length)) : Int)))) =
        v I * v J * (4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int) -
          sumRange k (fun j => (4 ^ (2 * r - ((insertSorted j Uin).length + Uout.length)) : Int)))) := by ac_rfl
    rw [hfact_v]
    congr 1
    -- Cancel `4^{|U_out|}` by proving equality after multiplying both sides by `(4 ^ Uout.length : Int) > 0`!
    have hmul_eq :
        (4 ^ Uout.length : Int) *
          (4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int) -
            sumRange k (fun j => (4 ^ (2 * r - ((insertSorted j Uin).length + Uout.length)) : Int)))) =
        (4 ^ Uout.length : Int) *
          ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) * (4 ^ Kout.length : Int) *
            sumList Bk (fun S => sumList Bk (fun T =>
              if isSubsetBool S (projIn I) && isSubsetBool T (projIn J) then locOrthEntry k S T else 0))) := by
      have hL1 :
          (4 ^ Uout.length : Int) *
            (4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int) -
              sumRange k (fun j => (4 ^ (2 * r - ((insertSorted j Uin).length + Uout.length)) : Int)))) =
          4 * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - Uin.length) : Int) -
            sumRange k (fun j => (4 ^ (2 * r - (insertSorted j Uin).length) : Int))) := by
        rw [Int.mul_left_comm (4 ^ Uout.length : Int) 4 _, Int.mul_sub]
        congr 1; congr 1
        · have : (4 ^ Uout.length : Int) * (((k - 1 : Nat) : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int)) =
              ((k - 1 : Nat) : Int) * ((4 ^ Uout.length : Int) * (4 ^ (2 * r - (unionSorted I J).length) : Int)) := by ac_rfl
          rw [this, ← Int.pow_add]; congr 1; congr 1; dsimp only [Uin, Uout]; omega
        · rw [← sumRange_mul_left]
          apply sumRange_congr; intro j _
          have h1 := length_insertSorted_le j Uin
          have h2 := (mem_subsetsLe.mp (hprojIn_mem I hI)).2.2
          have h3 := (mem_subsetsLe.mp (hprojIn_mem J hJ)).2.2
          have h4 := length_union_add_inter (A := projIn I) (B := projIn J)
          rw [← Int.pow_add]; congr 1; dsimp only [Uin, Uout] at h1 ⊢; omega
      have hR1 :
          (4 ^ Uout.length : Int) *
            ((4 ^ (r - I.length) : Int) * (4 ^ (r - J.length) : Int) * (4 ^ Kout.length : Int)) =
          (4 ^ (r - (projIn I).length) : Int) * (4 ^ (r - (projIn J).length) : Int) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
        congr 1; dsimp only [Uout, Kout]; omega
      rw [hL1, ← Int.mul_assoc (4 ^ Uout.length : Int) _ _, hR1]
      exact hloc
    exact Int.eq_of_mul_eq_mul_left (by omega : (4 ^ Uout.length : Int) ≠ 0) hmul_eq
  -- Conclude `0 ≤ LHS` from `0 ≤ RHS` (by `locOrth_psd`) and `4^{2r} > 0`!
  have hrhs_nn : 0 ≤ sumList BN (fun U => (3 ^ U.length : Int) *
      sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T))) :=
    sumList_nonneg (fun U _ => Int.mul_nonneg (Int.pow_nonneg (by decide)) (locOrth_psd hr hk (cU U)))
  have h42r_pos : (0 : Int) < (4 ^ (2 * r) : Int) := Int.pow_pos (by decide)
  have h4lhs_nn : 0 ≤ 4 * sumList BN (fun I => sumList BN (fun J =>
        v I * v J *
          (((k - 1 : Nat) : Int) * muSzem r k (unionSorted I J) -
           sumRange k (fun j => muSzem r k (insertSorted (a + j * d) (unionSorted I J)))))) := by
    have hmul_nn : 0 ≤ (4 ^ (2 * r) : Int) * sumList BN (fun U => (3 ^ U.length : Int) *
        sumList Bk (fun S => sumList Bk (fun T => cU U S * cU U T * locOrthEntry k S T))) :=
      Int.mul_nonneg (by omega) hrhs_nn
    rw [← hmain_eq] at hmul_nn
    exact Int.nonneg_of_mul_nonneg_right hmul_nn h42r_pos
  dsimp only [BN] at h4lhs_nn
  omega

/-! ## Section 6. Master All-Order, All-`k`, All-`N` Lasserre Barrier Theorem & Non-Vacuity -/

/-- Unconditional full feasibility of `muSzem r k` at denominator `D = 4^(2r)` for EVERY
    `r ≥ 2`, `k ≥ 2 * r`, and `N : Nat`! -/
theorem muSzem_feasible {k r : Nat} (hr : 2 ≤ r) (hk : 2 * r ≤ k) (N : Nat) :
    FeasibleLasserreR k r N (4 ^ (2 * r)) (muSzem r k) where
  D_pos := pow_pos_nat 4 (by decide) (2 * r)
  norm := by
    have h := muSzem_empty r k (by omega)
    simpa using h
  kap_zero := fun _ _ _ hkap => muSzem_kap_zero (by omega) hkap
  psd := fun v => muSzem_moment_psd hr hk N v
  loc_psd := fun a d hd hbound v => muSzem_loc_psd hr hk N a d hd hbound v

/-- Exact linear objective: `4 * sumObjR N (muSzem r k) = N * 4^(2r)`. -/
theorem muSzem_sumObj {k r : Nat} (hr : 1 ≤ r) (hk : 2 ≤ k) (N : Nat) :
    4 * sumObjR N (muSzem r k) = (N : Int) * ((4 ^ (2 * r) : Nat) : Int) := by
  unfold sumObjR
  have hc : sumRange N (fun i => muSzem r k [i]) = sumRange N (fun _ => (4 ^ (2 * r - 1) : Int)) :=
    sumRange_congr (fun i _ => muSzem_singleton r k i hr hk)
  rw [hc, sumRange_const]
  have hpow : (4 : Int) * (4 ^ (2 * r - 1) : Int) = ((4 ^ (2 * r) : Nat) : Int) := by
    have he : 2 * r = (2 * r - 1) + 1 := by omega
    have hnat : ((4 ^ (2 * r) : Nat) : Int) = (4 ^ (2 * r) : Int) := by simp
    rw [hnat]
    conv => rhs; rw [he, Int.pow_succ, Int.mul_comm]
  have hre : 4 * ((N : Int) * (4 ^ (2 * r - 1) : Int)) = (N : Int) * (4 * (4 ^ (2 * r - 1) : Int)) := by ac_rfl
  rw [hre, hpow]

/-- **MASTER HEADLINE THEOREM (Universal All-Order Lasserre / SoS Szemerédi Degree Barrier):**
    For EVERY Lasserre level `r ≥ 2`, EVERY progression length `k ≥ 2 * r`, and EVERY `N : Nat`,
    there exists a non-negative Order-`r` Lasserre feasible moment vector `μ` (satisfying BOTH
    the full moment matrix PSD `M_r(μ) ⪰ 0` AND every degree-1 `k`-AP localizing matrix PSD
    `M_{r-1}(P) ⪰ 0`) at denominator `D = 4^(2r)` achieving exact objective `N / 4`:
      `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / 4`.
    In particular, any Sum-of-Squares / Lasserre proof of `r_k(N) < N / 4` requires SoS degree `> k`! -/
theorem lasserre_szemeredi_degree_barrier (r k N : Nat) (hr : 2 ≤ r) (hk : 2 * r ≤ k) :
    ∃ μ : List Nat → Int,
      FeasibleLasserreR k r N (4 ^ (2 * r)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      4 * sumObjR N μ = (N : Int) * ((4 ^ (2 * r) : Nat) : Int) :=
  ⟨muSzem r k, muSzem_feasible hr hk N, muSzem_nonneg r k, muSzem_sumObj (by omega) (by omega) N⟩

/-- **Integral Soundness / Non-Vacuity (`r_k(N) ≤ L_r^+(H_k(N))`):**
    Every genuine `k`-AP-free subset `A : Nat → Bool` of `[0, N)` yields a rank-1 feasible
    `FeasibleLasserreR k r N 1` moment vector whose objective equals `|{i < N : A i = true}|`. -/
theorem indicator_feasible (k r N : Nat) (hk : 1 ≤ k) (A : Nat → Bool)
    (hfree : ∀ a d : Nat, 0 < d → a + (k - 1) * d < N → ∃ j, j < k ∧ A (a + j * d) = false) :
    let μ : List Nat → Int := fun S => if S.all A then 1 else 0
    FeasibleLasserreR k r N 1 μ ∧
    (∀ S : List Nat, 0 ≤ μ S) ∧
    sumObjR N μ = sumRange N (fun i => if A i then 1 else 0) := by
  intro μ
  have hmul_union : ∀ I J : List Nat, μ (unionSorted I J) = μ I * μ J := by
    intro I J
    dsimp only [μ]
    have hall : (unionSorted I J).all A = (I.all A && J.all A) := by
      cases h1 : I.all A <;> cases h2 : J.all A
      · simp only [Bool.false_and]
        cases hu : (unionSorted I J).all A with
        | false => rfl
        | true =>
          have hI : I.all A = true := List.all_eq_true.mpr (fun x hx =>
            List.all_eq_true.mp hu x (mem_unionSorted.mpr (Or.inl hx)))
          rw [hI] at h1; cases h1
      · simp only [Bool.false_and]
        cases hu : (unionSorted I J).all A with
        | false => rfl
        | true =>
          have hI : I.all A = true := List.all_eq_true.mpr (fun x hx =>
            List.all_eq_true.mp hu x (mem_unionSorted.mpr (Or.inl hx)))
          rw [hI] at h1; cases h1
      · simp only [Bool.and_false]
        cases hu : (unionSorted I J).all A with
        | false => rfl
        | true =>
          have hJ : J.all A = true := List.all_eq_true.mpr (fun x hx =>
            List.all_eq_true.mp hu x (mem_unionSorted.mpr (Or.inr hx)))
          rw [hJ] at h2; cases h2
      · simp only [Bool.and_self]
        exact List.all_eq_true.mpr (fun x hx => by
          rcases mem_unionSorted.mp hx with hxI | hxJ
          · exact List.all_eq_true.mp h1 x hxI
          · exact List.all_eq_true.mp h2 x hxJ)
    rw [hall]
    cases I.all A <;> cases J.all A <;> rfl
  have hmul_ins : ∀ x : Nat, ∀ S : List Nat, μ (insertSorted x S) = (if A x then 1 else 0) * μ S := by
    intro x S
    dsimp only [μ]
    have hall : (insertSorted x S).all A = (A x && S.all A) := by
      cases hAx : A x <;> cases hS : S.all A
      · simp only [Bool.false_and]
        cases hi : (insertSorted x S).all A with
        | false => rfl
        | true =>
          have := List.all_eq_true.mp hi x (mem_insertSorted.mpr (Or.inl rfl))
          rw [this] at hAx; cases hAx
      · simp only [Bool.false_and]
        cases hi : (insertSorted x S).all A with
        | false => rfl
        | true =>
          have := List.all_eq_true.mp hi x (mem_insertSorted.mpr (Or.inl rfl))
          rw [this] at hAx; cases hAx
      · simp only [Bool.and_false]
        cases hi : (insertSorted x S).all A with
        | false => rfl
        | true =>
          have := List.all_eq_true.mpr (fun y hy => List.all_eq_true.mp hi y (mem_insertSorted.mpr (Or.inr hy)))
          rw [this] at hS; cases hS
      · simp only [Bool.and_self]
        exact List.all_eq_true.mpr (fun y hy => by
          rw [mem_insertSorted] at hy
          rcases hy with rfl | hyS
          · exact hAx
          · exact List.all_eq_true.mp hS y hyS)
    rw [hall]; cases A x <;> cases S.all A <;> rfl
  refine ⟨?_, fun S => by dsimp only [μ]; split <;> omega, ?_⟩
  · refine ⟨by decide, rfl, ?_, ?_, ?_⟩
    · intro S _ hSlt ⟨a, d, hd, hall⟩
      have hbound : a + (k - 1) * d < N := by
        cases k with
        | zero => omega
        | succ k' =>
          have hmem : a + k' * d ∈ S := hall k' (Nat.lt_succ_self k')
          simpa using hSlt (a + k' * d) hmem
      obtain ⟨j0, hj0, hAj0⟩ := hfree a d hd hbound
      dsimp only [μ]
      have hfalse : S.all A = false := by
        cases h : S.all A with
        | false => rfl
        | true =>
          have ht := List.all_eq_true.mp h (a + j0 * d) (hall j0 hj0)
          rw [hAj0] at ht; cases ht
      simp [hfalse]
    · intro v
      have heq : sumList (subsetsLe N r) (fun I => sumList (subsetsLe N r) (fun J => v I * v J * μ (unionSorted I J))) =
          sumList (subsetsLe N r) (fun I => v I * μ I) * sumList (subsetsLe N r) (fun I => v I * μ I) := by
        rw [sumList_sq]
        apply sumList_congr; intro I _
        apply sumList_congr; intro J _
        rw [hmul_union]; ac_rfl
      rw [heq]; exact sq_nonneg _
    · intro a d hd hbound v
      obtain ⟨j0, hj0, hAj0⟩ := hfree a d hd hbound
      have hcnt_le : sumRange k (fun j => if A (a + j * d) then (1 : Int) else 0) ≤ ((k - 1 : Nat) : Int) := by
        have h1 : sumRange k (fun j => if A (a + j * d) then (1 : Int) else 0) ≤
            sumRange k (fun j => if j = j0 then (0 : Int) else 1) := by
          have hle_fn : ∀ (K : Nat) (f g : Nat → Int), (∀ i, i < K → f i ≤ g i) → sumRange K f ≤ sumRange K g := by
            intro K f g hfg; induction K with
            | zero => exact Int.le_refl 0
            | succ m ih =>
              simp only [sumRange]; have x := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)); have y := hfg m (Nat.lt_succ_self m); omega
          apply hle_fn; intro j _
          by_cases hjj : j = j0
          · subst hjj; simp [hAj0]
          · rw [ite_eq_right hjj]; split <;> omega
        have h2 : sumRange k (fun j => if j = j0 then (0 : Int) else 1) = ((k - 1 : Nat) : Int) := by
          have hadd : sumRange k (fun j => if j = j0 then (1 : Int) else 0) +
                      sumRange k (fun j => if j = j0 then (0 : Int) else 1) = (k : Int) := by
            rw [← sumRange_add_fn]
            have hc : sumRange k (fun j => (if j = j0 then (1 : Int) else 0) +
                (if j = j0 then (0 : Int) else 1)) = sumRange k (fun _ => 1) :=
              sumRange_congr (fun j _ => by by_cases h : j = j0 <;> simp [h])
            rw [hc, sumRange_const]; omega
          have hsing : sumRange k (fun j => if j = j0 then (1 : Int) else 0) = 1 := by
            rw [sumRange_eq_sumList_range, sumList_single List.nodup_range (List.mem_range.mpr hj0)]
          omega
        omega
      have heq :
          sumList (subsetsLe N (r - 1)) (fun I => sumList (subsetsLe N (r - 1)) (fun J =>
            v I * v J *
              (((k - 1 : Nat) : Int) * μ (unionSorted I J) -
               sumRange k (fun j => μ (insertSorted (a + j * d) (unionSorted I J)))))) =
          (((k - 1 : Nat) : Int) - sumRange k (fun j => if A (a + j * d) then (1 : Int) else 0)) *
            (sumList (subsetsLe N (r - 1)) (fun I => v I * μ I) *
             sumList (subsetsLe N (r - 1)) (fun I => v I * μ I)) := by
        rw [sumList_sq, ← sumList_mul_left]
        apply sumList_congr; intro I _
        rw [← sumList_mul_left]
        apply sumList_congr; intro J _
        have hsr : sumRange k (fun j => μ (insertSorted (a + j * d) (unionSorted I J))) =
            sumRange k (fun j => if A (a + j * d) then (1 : Int) else 0) * μ (unionSorted I J) := by
          have hc : sumRange k (fun j => μ (insertSorted (a + j * d) (unionSorted I J))) =
              sumRange k (fun j => (if A (a + j * d) then (1 : Int) else 0) * μ (unionSorted I J)) :=
            sumRange_congr (fun j _ => hmul_ins _ _)
          rw [hc, Int.mul_comm, ← sumRange_mul_left]
          exact sumRange_congr (fun j _ => Int.mul_comm _ _)
        rw [hsr, ← Int.sub_mul, hmul_union]; ac_rfl
      rw [heq]
      exact Int.mul_nonneg (by omega) (sq_nonneg _)
  · unfold sumObjR
    apply sumRange_congr; intro i _
    dsimp only [μ]; simp

/-! ## Section 7. Concrete Flagship Corollaries & Negative Tamper Control -/

/-- Order-2 Lasserre linear barrier on `4`-AP hypergraphs: `L_2^+(H_4(N)) ≥ N / 4` for all `N`. -/
theorem lasserre2_H4_ge_quarter (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserreR 4 2 N 256 μ ∧ (∀ S, 0 ≤ μ S) ∧ 4 * sumObjR N μ = (N : Int) * 256 :=
  lasserre_szemeredi_degree_barrier 2 4 N (by decide) (by decide)

/-- Order-3 Lasserre (Degree-6 SoS!) linear barrier on `6`-AP hypergraphs: `L_3^+(H_6(N)) ≥ N / 4` for all `N`. -/
theorem lasserre3_H6_ge_quarter (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserreR 6 3 N 4096 μ ∧ (∀ S, 0 ≤ μ S) ∧ 4 * sumObjR N μ = (N : Int) * 4096 :=
  lasserre_szemeredi_degree_barrier 3 6 N (by decide) (by decide)

/-- Order-4 Lasserre (Degree-8 SoS!) linear barrier on `8`-AP hypergraphs: `L_4^+(H_8(N)) ≥ N / 4` for all `N`. -/
theorem lasserre4_H8_ge_quarter (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserreR 8 4 N 65536 μ ∧ (∀ S, 0 ≤ μ S) ∧ 4 * sumObjR N μ = (N : Int) * 65536 :=
  lasserre_szemeredi_degree_barrier 4 8 N (by decide) (by decide)

/-- **Negative Control (Sharpness of `k ≥ 2r` for Naive Bernoulli):**
    At `k = 2, r = 2` (`2 < 2 * 2`), naive Bernoulli(`1/4`) `muSzem 2 2` is NOT feasible on `H_2(5)`:
    the test vector `v([]) = -1, v([i]) = 1, v([i, j]) = 0` yields `-64 < 0` on `M_2(muSzem 2 2)`. -/
def negWitness5 (S : List Nat) : Int :=
  match S.length with
  | 0 => -1
  | 1 => 1
  | _ => 0

theorem naive_bernoulli_fails_k2_r2_N5 :
    ¬ FeasibleLasserreR 2 2 5 256 (muSzem 2 2) := by
  intro hfeas
  have hpsd := hfeas.psd negWitness5
  have hval : sumList (subsetsLe 5 2) (fun I =>
      sumList (subsetsLe 5 2) (fun J => negWitness5 I * negWitness5 J * muSzem 2 2 (unionSorted I J))) = -64 := by
    simp [subsetsLe, sumList, negWitness5, unionSorted, muSzem, muBern, hasKAPBool]; decide
  omega

end LasserreSzemerediBarrier
