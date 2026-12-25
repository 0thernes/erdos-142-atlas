/-!
# Wave8Apex.Core — Exact Combinatorial Sums, Finite Abelian Groups, `Z[ζ₅]`, and Ordered `Z[√5]`

Zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`).
Provides:
1. Exact finite sums/products (`sumNat`, `sumInt`, `prodNat`, `sumFin`, `sumFinInt`) with
   congruence, linearity, swapping, splitting, indicator filtering, bijection reindexing,
   Cauchy–Schwarz, and weighted Hölder inequalities.
2. Primality (`IsPrime`), Euclid's lemma, modular inverses, and finite abelian groups (`FinAbGroup N`).
3. Exact cyclotomic ring `Z5` (`ℤ[ζ₅]`, `ζ₅⁴ = -1 - ζ₅ - ζ₅² - ζ₅³`) with exact conjugation,
   Galois automorphism `σ₂`, exact Gauss-sum-compatible norm-squared `normSq2 : Z5 → ZSqrt5`
   into the exact totally ordered quadratic ring `ZSqrt5` (`ℤ[√5]`), and exact character
   orthogonality on `Fin 5` and `Fin (5 ^ n)`.
-/

namespace Wave8Apex

/-! ## Section 1: Exact Finite Sums and Products -/

def sumNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + sumNat l f

def sumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + sumInt l f

def prodNat {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 1
  | a :: l, f => f a * prodNat l f

theorem sumNat_congr {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumInt_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumInt l f = sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumInt]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_le {α : Type} (l : List α) {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [sumNat]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumInt_le {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumInt l f ≤ sumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumInt]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_nonneg {α : Type} (l : List α) {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumInt l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumInt]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumNat_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumNat, ih]; omega

theorem sumInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x + g x) = sumInt l f + sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumInt, ih]; omega

theorem sumInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt l (fun x => f x - g x) = sumInt l f - sumInt l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumInt, ih]; omega

theorem sumInt_neg {α : Type} (l : List α) (f : α → Int) :
    sumInt l (fun x => -f x) = -sumInt l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumInt, ih]; omega

theorem sumNat_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumNat l (fun x => c * f x) = c * sumNat l f := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt l (fun x => c * f x) = c * sumInt l f := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt l (fun x => f x * c) = sumInt l f * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp only [sumInt, ih, Int.add_mul]

theorem sumNat_const {α : Type} (l : List α) (c : Nat) :
    sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih =>
    simp only [sumNat, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem sumInt_const {α : Type} (l : List α) (c : Int) :
    sumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [sumInt, ih, List.length_cons]
    have h1 : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]
    omega

theorem sumNat_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumNat (l₁ ++ l₂) f = sumNat l₁ f + sumNat l₂ f := by
  induction l₁ with
  | nil => simp [sumNat]
  | cons a t ih => simp only [List.cons_append, sumNat, ih, Nat.add_assoc]

theorem sumInt_append {α : Type} (l₁ l₂ : List α) (f : α → Int) :
    sumInt (l₁ ++ l₂) f = sumInt l₁ f + sumInt l₂ f := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons a t ih => simp only [List.cons_append, sumInt, ih, Int.add_assoc]

theorem sumNat_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumNat l₁ (fun a => sumNat l₂ (fun b => f a b)) =
    sumNat l₂ (fun b => sumNat l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumNat]
    have h0 : sumNat l₂ (fun _ => 0) = 0 := by rw [sumNat_const]; simp
    exact h0.symm
  | cons a t ih =>
    simp only [sumNat, ih, sumNat_add]

theorem sumInt_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    sumInt l₁ (fun a => sumInt l₂ (fun b => f a b)) =
    sumInt l₂ (fun b => sumInt l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumInt]
    have h0 : sumInt l₂ (fun _ => 0) = 0 := by rw [sumInt_const]; simp
    exact h0.symm
  | cons a t ih =>
    simp only [sumInt, ih, sumInt_add]

theorem sumInt_ofNat {α : Type} (l : List α) (f : α → Nat) :
    (sumNat l f : Int) = sumInt l (fun x => (f x : Int)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumNat, sumInt]
    omega

theorem sumNat_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumNat (l.map g) f = sumNat l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumNat, ih]

theorem sumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumInt (l.map g) f = sumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumInt, ih]

theorem sumNat_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    sumNat (l.flatMap g) f = sumNat l (fun a => sumNat (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, sumNat_append, sumNat, ih]

theorem sumInt_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumInt (l.flatMap g) f = sumInt l (fun a => sumInt (g a) f) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons, sumInt_append, sumInt, ih]

theorem sumNat_le_sumNat_of_mem {α : Type} {l : List α} {a : α} (ha : a ∈ l) (f : α → Nat) :
    f a ≤ sumNat l f := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [sumNat]
    cases ha with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem sumInt_mem_le {α : Type} {l : List α} {a : α} (ha : a ∈ l) {f : α → Int}
    (hnn : ∀ x ∈ l, 0 ≤ f x) : f a ≤ sumInt l f := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    simp only [sumInt]
    have hx : 0 ≤ f x := hnn x (List.mem_cons_self ..)
    have ht : 0 ≤ sumInt t f := sumInt_nonneg t (fun y hy => hnn y (List.mem_cons_of_mem x hy))
    cases ha with
    | head => omega
    | tail _ h =>
      have := ih h (fun y hy => hnn y (List.mem_cons_of_mem x hy))
      omega

theorem exists_ge_avg_nat {α : Type} (l : List α) (hne : l ≠ []) (f : α → Nat) :
    ∃ a ∈ l, sumNat l f ≤ l.length * f a := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil => exact ⟨x, List.mem_cons_self .., by simp [sumNat]⟩
    | cons y rest =>
      obtain ⟨b, hb, hble⟩ := ih (by simp)
      by_cases hcmp : f x ≤ f b
      · refine ⟨b, List.mem_cons_of_mem x hb, ?_⟩
        change f x + sumNat (y :: rest) f ≤ ((y :: rest).length + 1) * f b
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · refine ⟨x, List.mem_cons_self .., ?_⟩
        have hfx : f b ≤ f x := by omega
        have hmul : (y :: rest).length * f b ≤ (y :: rest).length * f x :=
          Nat.mul_le_mul_left _ hfx
        change f x + sumNat (y :: rest) f ≤ ((y :: rest).length + 1) * f x
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-! ## Section 2: Cauchy–Schwarz and Weighted Hölder Inequalities -/

theorem int_mul_self_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases hz : 0 ≤ z
  · exact Int.mul_nonneg hz hz
  · have hnz : 0 ≤ -z := by omega
    have h := Int.mul_nonneg hnz hnz
    have heq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega

theorem int_sq_nonneg (z : Int) : 0 ≤ z ^ 2 := by
  have h : z ^ 2 = z * z := by grind
  rw [h]; exact int_mul_self_nonneg z

theorem cauchy_schwarz_int {α : Type} (l : List α) (f g : α → Int) :
    (sumInt l (fun x => f x * g x)) ^ 2 ≤
    sumInt l (fun x => f x ^ 2) * sumInt l (fun x => g x ^ 2) := by
  have hsq : 0 ≤ sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) :=
    sumInt_nonneg l (fun _ _ => sumInt_nonneg l (fun _ _ => int_sq_nonneg _))
  have hexp :
      sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2)) =
      2 * (sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2) -
           (sumInt l (fun x => f x * g x)) ^ 2) := by
    have hterm : ∀ x y : α,
        (f x * g y - f y * g x) ^ 2 =
        f x ^ 2 * g y ^ 2 + f y ^ 2 * g x ^ 2 - 2 * ((f x * g x) * (f y * g y)) := by
      intro x y; grind
    calc sumInt l (fun x => sumInt l (fun y => (f x * g y - f y * g x) ^ 2))
        = sumInt l (fun x => sumInt l (fun y =>
            f x ^ 2 * g y ^ 2 + f y ^ 2 * g x ^ 2 - 2 * ((f x * g x) * (f y * g y)))) := by
          refine sumInt_congr l (fun x _ => sumInt_congr l (fun y _ => hterm x y))
      _ = sumInt l (fun x =>
            f x ^ 2 * sumInt l (fun y => g y ^ 2) +
            sumInt l (fun y => f y ^ 2) * g x ^ 2 -
            2 * ((f x * g x) * sumInt l (fun y => f y * g y))) := by
          refine sumInt_congr l (fun x _ => ?_)
          rw [sumInt_sub, sumInt_add, sumInt_mul_left, sumInt_mul_right,
              sumInt_mul_left, sumInt_mul_left]
      _ = sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2) +
          sumInt l (fun y => f y ^ 2) * sumInt l (fun x => g x ^ 2) -
          2 * (sumInt l (fun x => f x * g x) * sumInt l (fun y => f y * g y)) := by
          rw [sumInt_sub, sumInt_add, sumInt_mul_right, sumInt_mul_left,
              sumInt_mul_left, sumInt_mul_right]
      _ = 2 * (sumInt l (fun x => f x ^ 2) * sumInt l (fun y => g y ^ 2) -
               (sumInt l (fun x => f x * g x)) ^ 2) := by
          grind
  omega

theorem cauchy_schwarz_const_int {α : Type} (l : List α) (f : α → Int) :
    (sumInt l f) ^ 2 ≤ (l.length : Int) * sumInt l (fun x => f x ^ 2) := by
  have h := cauchy_schwarz_int l (fun _ => 1) f
  have h1 : sumInt l (fun x => (1 : Int) * f x) = sumInt l f :=
    sumInt_congr l (fun _ _ => Int.one_mul _)
  have h2 : sumInt l (fun _ => (1 : Int) ^ 2) = (l.length : Int) := by
    have : sumInt l (fun _ => (1 : Int) ^ 2) = sumInt l (fun _ => 1) :=
      sumInt_congr l (fun _ _ => by decide)
    rw [this, sumInt_const, Int.mul_one]
  rw [h1, h2] at h
  exact h

/-- Weighted integer Hölder inequality on `Nat`:
    `(∑ w_x * f_x)^k ≤ (∑ w_x)^{k-1} * (∑ w_x * f_x^k)` for all `k ≥ 1`. -/
theorem nat_weighted_holder {α : Type} (l : List α) (w f : α → Nat) :
    ∀ k : Nat, 1 ≤ k →
      (sumNat l (fun x => w x * f x)) ^ k ≤
      (sumNat l w) ^ (k - 1) * sumNat l (fun x => w x * f x ^ k) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    exact Nat.le_refl _
  | succ m ih =>
    have ih' := ih (by omega)
    have hcheb :
        sumNat l (fun x => w x * f x) * sumNat l (fun y => w y * f y ^ (m + 1)) ≤
        sumNat l w * sumNat l (fun x => w x * f x ^ (m + 2)) := by
      have hpair : ∀ x y : α,
          w x * f x * (w y * f y ^ (m + 1)) + w y * f y * (w x * f x ^ (m + 1)) ≤
          w x * (w y * f y ^ (m + 2)) + w y * (w x * f x ^ (m + 2)) := by
        intro x y
        have hmono : f x * f y ^ (m + 1) + f y * f x ^ (m + 1) ≤
            f y ^ (m + 2) + f x ^ (m + 2) := by
          have ha : f y ^ (m + 2) = f y * f y ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have hb : f x ^ (m + 2) = f x * f x ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [ha, hb]
          cases Nat.le_total (f x) (f y) with
          | inl hxy =>
            have hp : f x ^ (m + 1) ≤ f y ^ (m + 1) := Nat.pow_le_pow_left hxy (m + 1)
            obtain ⟨dx, hdx⟩ : ∃ dx, f y = f x + dx := ⟨f y - f x, by omega⟩
            obtain ⟨dp, hdp⟩ : ∃ dp, f y ^ (m + 1) = f x ^ (m + 1) + dp :=
              ⟨f y ^ (m + 1) - f x ^ (m + 1), by omega⟩
            rw [hdp, hdx]
            have hexp : f x * (f x ^ (m + 1) + dp) + (f x + dx) * f x ^ (m + 1) + dx * dp =
                (f x + dx) * (f x ^ (m + 1) + dp) + f x * f x ^ (m + 1) := by grind
            omega
          | inr hyx =>
            have hp : f y ^ (m + 1) ≤ f x ^ (m + 1) := Nat.pow_le_pow_left hyx (m + 1)
            obtain ⟨dx, hdx⟩ : ∃ dx, f x = f y + dx := ⟨f x - f y, by omega⟩
            obtain ⟨dp, hdp⟩ : ∃ dp, f x ^ (m + 1) = f y ^ (m + 1) + dp :=
              ⟨f x ^ (m + 1) - f y ^ (m + 1), by omega⟩
            rw [hdp, hdx]
            have hexp : (f y + dx) * f y ^ (m + 1) + f y * (f y ^ (m + 1) + dp) + dx * dp =
                f y * f y ^ (m + 1) + (f y + dx) * (f y ^ (m + 1) + dp) := by grind
            omega
        have hmul := Nat.mul_le_mul_left (w x * w y) hmono
        have hL : w x * w y * (f x * f y ^ (m + 1) + f y * f x ^ (m + 1)) =
            w x * f x * (w y * f y ^ (m + 1)) + w y * f y * (w x * f x ^ (m + 1)) := by grind
        have hR : w x * w y * (f y ^ (m + 2) + f x ^ (m + 2)) =
            w x * (w y * f y ^ (m + 2)) + w y * (w x * f x ^ (m + 2)) := by grind
        omega
      have hdouble :
          sumNat l (fun x => sumNat l (fun y =>
            w x * f x * (w y * f y ^ (m + 1)) + w y * f y * (w x * f x ^ (m + 1)))) ≤
          sumNat l (fun x => sumNat l (fun y =>
            w x * (w y * f y ^ (m + 2)) + w y * (w x * f x ^ (m + 2)))) :=
        sumNat_le l (fun x _ => sumNat_le l (fun y _ => hpair x y))
      have hL :
          sumNat l (fun x => sumNat l (fun y =>
            w x * f x * (w y * f y ^ (m + 1)) + w y * f y * (w x * f x ^ (m + 1)))) =
          2 * (sumNat l (fun x => w x * f x) * sumNat l (fun y => w y * f y ^ (m + 1))) := by
        have h1 : sumNat l (fun x => sumNat l (fun y => w x * f x * (w y * f y ^ (m + 1)))) =
            sumNat l (fun x => w x * f x) * sumNat l (fun y => w y * f y ^ (m + 1)) := by
          have : sumNat l (fun x => sumNat l (fun y => w x * f x * (w y * f y ^ (m + 1)))) =
              sumNat l (fun x => (w x * f x) * sumNat l (fun y => w y * f y ^ (m + 1))) :=
            sumNat_congr l (fun x _ => sumNat_mul_left l (w x * f x) _)
          rw [this]
          have hright : ∀ (l' : List α) (a : α → Nat) (c : Nat),
              sumNat l' (fun x => a x * c) = sumNat l' a * c := by
            intro l' a c
            induction l' with
            | nil => simp [sumNat]
            | cons h t ih'' => simp only [sumNat, ih'', Nat.add_mul]
          exact hright l _ _
        have h2 : sumNat l (fun x => sumNat l (fun y => w y * f y * (w x * f x ^ (m + 1)))) =
            sumNat l (fun x => w x * f x) * sumNat l (fun y => w y * f y ^ (m + 1)) := by
          rw [sumNat_swap]
          exact h1
        have hsplit :
            sumNat l (fun x => sumNat l (fun y =>
              w x * f x * (w y * f y ^ (m + 1)) + w y * f y * (w x * f x ^ (m + 1)))) =
            sumNat l (fun x => sumNat l (fun y => w x * f x * (w y * f y ^ (m + 1)))) +
            sumNat l (fun x => sumNat l (fun y => w y * f y * (w x * f x ^ (m + 1)))) := by
          rw [← sumNat_add]
          exact sumNat_congr l (fun x _ => sumNat_add l _ _)
        rw [hsplit, h1, h2]; omega
      have hR :
          sumNat l (fun x => sumNat l (fun y =>
            w x * (w y * f y ^ (m + 2)) + w y * (w x * f x ^ (m + 2)))) =
          2 * (sumNat l w * sumNat l (fun x => w x * f x ^ (m + 2))) := by
        have h1 : sumNat l (fun x => sumNat l (fun y => w x * (w y * f y ^ (m + 2)))) =
            sumNat l w * sumNat l (fun y => w y * f y ^ (m + 2)) := by
          have : sumNat l (fun x => sumNat l (fun y => w x * (w y * f y ^ (m + 2)))) =
              sumNat l (fun x => w x * sumNat l (fun y => w y * f y ^ (m + 2))) :=
            sumNat_congr l (fun x _ => sumNat_mul_left l (w x) _)
          rw [this]
          have hright : ∀ (l' : List α) (a : α → Nat) (c : Nat),
              sumNat l' (fun x => a x * c) = sumNat l' a * c := by
            intro l' a c
            induction l' with
            | nil => simp [sumNat]
            | cons h t ih'' => simp only [sumNat, ih'', Nat.add_mul]
          exact hright l _ _
        have h2 : sumNat l (fun x => sumNat l (fun y => w y * (w x * f x ^ (m + 2)))) =
            sumNat l w * sumNat l (fun y => w y * f y ^ (m + 2)) := by
          rw [sumNat_swap]
          exact h1
        have hsplit :
            sumNat l (fun x => sumNat l (fun y =>
              w x * (w y * f y ^ (m + 2)) + w y * (w x * f x ^ (m + 2)))) =
            sumNat l (fun x => sumNat l (fun y => w x * (w y * f y ^ (m + 2)))) +
            sumNat l (fun x => sumNat l (fun y => w y * (w x * f x ^ (m + 2)))) := by
          rw [← sumNat_add]
          exact sumNat_congr l (fun x _ => sumNat_add l _ _)
        rw [hsplit, h1, h2]; omega
      rw [hL, hR] at hdouble
      omega
    calc (sumNat l (fun x => w x * f x)) ^ (m + 2)
        = (sumNat l (fun x => w x * f x)) ^ (m + 1) * sumNat l (fun x => w x * f x) := Nat.pow_succ _ _
      _ ≤ (sumNat l w ^ m * sumNat l (fun x => w x * f x ^ (m + 1))) *
            sumNat l (fun x => w x * f x) := Nat.mul_le_mul_right _ ih'
      _ = sumNat l w ^ m * (sumNat l (fun x => w x * f x) *
            sumNat l (fun x => w x * f x ^ (m + 1))) := by
          rw [Nat.mul_assoc, Nat.mul_comm (sumNat l (fun x => w x * f x ^ (m + 1))) _]
      _ ≤ sumNat l w ^ m * (sumNat l w * sumNat l (fun x => w x * f x ^ (m + 2))) :=
          Nat.mul_le_mul_left _ hcheb
      _ = sumNat l w ^ (m + 1) * sumNat l (fun x => w x * f x ^ (m + 2)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_succ]

/-! ## Section 3: `Fin N` Sums, Bijections, Primality, and `FinAbGroup` -/

def sumFin (N : Nat) (f : Fin N → Nat) : Nat := sumNat (List.finRange N) f
def sumFinInt (N : Nat) (f : Fin N → Int) : Int := sumInt (List.finRange N) f

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have : b = a := hinj b a hfb
    subst this
    exact hnd.1 hb

theorem sumFinInt_eq_of_bijection {N : Nat} (φ ψ : Fin N → Fin N)
    (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (f : Fin N → Int) :
    sumFinInt N (fun x => f (φ x)) = sumFinInt N f := by
  unfold sumFinInt
  have hnodup_map : ((List.finRange N).map φ).Nodup := by
    refine nodup_map_of_inj (fun a b hab => ?_) (List.nodup_finRange N)
    have := congrArg ψ hab; rw [h1 a, h1 b] at this; exact this
  have hperm : ((List.finRange N).map φ).Perm (List.finRange N) := by
    refine (List.perm_ext_iff_of_nodup hnodup_map (List.nodup_finRange N)).mpr (fun y => ?_)
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨ψ y, List.mem_finRange _, h2 y⟩
  have hsum_perm : ∀ {l₁ l₂ : List (Fin N)}, l₁.Perm l₂ → sumInt l₁ f = sumInt l₂ f := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [sumInt, ih]
    | swap x y l => simp only [sumInt]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  rw [← sumInt_map]
  exact hsum_perm hperm

theorem sumFin_eq_of_bijection {N : Nat} (φ ψ : Fin N → Fin N)
    (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (f : Fin N → Nat) :
    sumFin N (fun x => f (φ x)) = sumFin N f := by
  have h := sumFinInt_eq_of_bijection φ ψ h1 h2 (fun x => (f x : Int))
  unfold sumFinInt at h
  rw [← sumInt_ofNat, ← sumInt_ofNat] at h
  exact Int.ofNat.inj h

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  cases Nat.eq_zero_or_pos (Nat.gcd p a) with
  | inl h0 =>
    have := Nat.gcd_eq_zero_iff.mp h0
    have := hp.1; omega
  | inr _ =>
    have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 _ hgd with h1 | hp'
    · right
      exact (Nat.Coprime.dvd_of_dvd_mul_left h1 hd)
    · left
      rw [← hp']; exact Nat.gcd_dvd_right p a

/-- Standalone finite abelian group on `Fin N`. -/
structure FinAbGroup (N : Nat) where
  add : Fin N → Fin N → Fin N
  zero : Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

variable {N : Nat} (G : FinAbGroup N)

def sub (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem add_zero (a : Fin N) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add (a : Fin N) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_neg_cancel_right (a b : Fin N) : G.add (G.add a b) (G.neg b) = a := by
  rw [G.add_assoc, G.add_neg, G.add_zero]

theorem neg_add_cancel_right (a b : Fin N) : G.add (G.add a (G.neg b)) b = a := by
  rw [G.add_assoc, G.neg_add, G.add_zero]

theorem neg_neg (a : Fin N) : G.neg (G.neg a) = a := by
  have h : G.add (G.neg (G.neg a)) (G.neg a) = G.add a (G.neg a) := by
    rw [G.neg_add, G.add_neg]
  have h2 := congrArg (fun x => G.add x a) h
  rw [G.add_assoc, G.neg_add, G.add_zero, G.add_assoc, G.neg_add, G.add_zero] at h2
  exact h2

theorem neg_add_distrib (a b : Fin N) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  have h : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
    calc G.add (G.add a b) (G.add (G.neg a) (G.neg b))
        = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := by
          rw [G.add_assoc, ← G.add_assoc b, G.add_comm b (G.neg a),
              G.add_assoc (G.neg a) b, ← G.add_assoc]
      _ = G.zero := by rw [G.add_neg, G.add_neg, G.zero_add]
  have h2 := congrArg (fun x => G.add (G.neg (G.add a b)) x) h
  rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h2
  exact h2.symm

theorem sumFinInt_translate (t : Fin N) (f : Fin N → Int) :
    sumFinInt N (fun x => f (G.add x t)) = sumFinInt N f :=
  sumFinInt_eq_of_bijection (fun x => G.add x t) (fun y => G.add y (G.neg t))
    (fun x => G.add_neg_cancel_right x t) (fun y => G.neg_add_cancel_right y t) f

theorem sumFinInt_neg_reindex (f : Fin N → Int) :
    sumFinInt N (fun x => f (G.neg x)) = sumFinInt N f :=
  sumFinInt_eq_of_bijection G.neg G.neg G.neg_neg G.neg_neg f

theorem sumFinInt_sub_left (t : Fin N) (f : Fin N → Int) :
    sumFinInt N (fun x => f (G.sub t x)) = sumFinInt N f :=
  sumFinInt_eq_of_bijection (fun x => G.sub t x) (fun y => G.sub t y)
    (fun x => by
      unfold sub
      rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg t) x, ← G.add_assoc,
          G.add_comm t x, G.add_assoc, G.add_neg, G.add_zero])
    (fun y => by
      unfold sub
      rw [G.neg_add_distrib, G.neg_neg, G.add_comm (G.neg t) y, ← G.add_assoc,
          G.add_comm t y, G.add_assoc, G.add_neg, G.add_zero])
    f

def nsmul (G : FinAbGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.zero
  | k + 1, a => G.add a (G.nsmul k a)

theorem nsmul_add (G : FinAbGroup N) (k : Nat) (a b : Fin N) :
    G.nsmul k (G.add a b) = G.add (G.nsmul k a) (G.nsmul k b) := by
  induction k with
  | zero => simp only [nsmul, G.zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    rw [G.add_assoc, G.add_assoc, ← G.add_assoc b (G.nsmul k a), G.add_comm b (G.nsmul k a),
        G.add_assoc (G.nsmul k a) b]

theorem nsmul_add_nat (G : FinAbGroup N) (j k : Nat) (a : Fin N) :
    G.nsmul (j + k) a = G.add (G.nsmul j a) (G.nsmul k a) := by
  induction j with
  | zero => simp only [Nat.zero_add, nsmul, G.zero_add]
  | succ j ih =>
    rw [Nat.succ_add, nsmul, nsmul, ih, G.add_assoc]

end FinAbGroup

/-- Cyclic group `ℤ/Nℤ` as a `FinAbGroup N` for any `N ≥ 1`. -/
def cyclicGroup (N : Nat) (hN : 0 < N) : FinAbGroup N where
  add a b := ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  zero := ⟨0, hN⟩
  neg a := ⟨(N - a.val) % N, Nat.mod_lt _ hN⟩
  add_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by dsimp only; rw [Nat.add_comm])
  zero_add a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    dsimp only
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self])

/-! ## Section 4: Exact Ordered Quadratic Ring `ZSqrt5` (`ℤ[√5]`) -/

/-- Exact element `a + b√5 ∈ ℤ[√5]`. -/
structure ZSqrt5 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt5

def zero : ZSqrt5 := ⟨0, 0⟩
def one : ZSqrt5 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt5 := ⟨n, 0⟩
def add (x y : ZSqrt5) : ZSqrt5 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt5) : ZSqrt5 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt5) : ZSqrt5 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt5) : ZSqrt5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Zero ZSqrt5 := ⟨zero⟩
instance : One ZSqrt5 := ⟨one⟩
instance : Add ZSqrt5 := ⟨add⟩
instance : Neg ZSqrt5 := ⟨neg⟩
instance : Sub ZSqrt5 := ⟨sub⟩
instance : Mul ZSqrt5 := ⟨mul⟩

/-- Exact real nonnegativity `a + b√5 ≥ 0` via pure integer squares. -/
def nonneg (x : ZSqrt5) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b) ∨
  (0 ≤ x.a ∧ x.b < 0 ∧ 5 * x.b * x.b ≤ x.a * x.a) ∨
  (x.a < 0 ∧ 0 ≤ x.b ∧ x.a * x.a ≤ 5 * x.b * x.b)

def le (x y : ZSqrt5) : Prop := nonneg (sub y x)

instance : LE ZSqrt5 := ⟨le⟩

theorem nonneg_ofInt {n : Int} (hn : 0 ≤ n) : nonneg (ofInt n) :=
  Or.inl ⟨hn, Int.le_refl 0⟩

theorem nonneg_of_norm_bound {a b : Int} (ha : 0 ≤ a) (hsq : 5 * b * b ≤ a * a) :
    nonneg ⟨a, b⟩ := by
  unfold nonneg; dsimp only
  by_cases hb : 0 ≤ b
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr (Or.inl ⟨ha, by omega, hsq⟩)

private theorem int_le_of_sq_le {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hpos : 0 < (x - y) * (x + y) := Int.mul_pos (by omega) (by omega)
    grind

private theorem int_le_of_mul_pos_le {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  by_cases hle : x ≤ y
  · exact hle
  · exfalso
    have hpos : 0 < c * (x - y) := Int.mul_pos hc (by omega)
    grind

private theorem int_mul_nonneg_sq {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : u * u ≤ 5 * v * v) : ∀ w z : Int, 0 ≤ w → 0 ≤ z → w * w ≤ 5 * z * z →
    (u + w) * (u + w) ≤ 5 * (v + z) * (v + z) := by
  intro w z hw hz h2
  have hprod : (u * w) * (u * w) ≤ (5 * v * z) * (5 * v * z) := by
    have hL : (u * w) * (u * w) = (u * u) * (w * w) := by grind
    have hR : (5 * v * z) * (5 * v * z) = (5 * v * v) * (5 * z * z) := by grind
    rw [hL, hR]
    exact Int.mul_le_mul h1 h2 (int_mul_self_nonneg w) (by have := int_mul_self_nonneg v; grind)
  have huw : 0 ≤ u * w := Int.mul_nonneg hu hw
  have hvz : 0 ≤ 5 * v * z := by
    have := Int.mul_nonneg hv hz
    have : 5 * v * z = 5 * (v * z) := by grind
    omega
  have hlin : u * w ≤ 5 * v * z := int_le_of_sq_le huw hvz hprod
  grind

private theorem int_mul_nonneg_sq_rev {u v w z : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h1 : 5 * v * v ≤ u * u) (h2 : 5 * z * z ≤ w * w) :
    5 * (v + z) * (v + z) ≤ (u + w) * (u + w) := by
  have hprod : (5 * v * z) * (5 * v * z) ≤ (u * w) * (u * w) := by
    have hL : (5 * v * z) * (5 * v * z) = (5 * v * v) * (5 * z * z) := by grind
    have hR : (u * w) * (u * w) = (u * u) * (w * w) := by grind
    rw [hL, hR]
    exact Int.mul_le_mul h1 h2 (by have := int_mul_self_nonneg z; grind) (int_mul_self_nonneg u)
  have huw : 0 ≤ u * w := Int.mul_nonneg hu hw
  have hvz : 0 ≤ 5 * v * z := by
    have := Int.mul_nonneg hv hz
    have : 5 * v * z = 5 * (v * z) := by grind
    omega
  have hlin : 5 * v * z ≤ u * w := int_le_of_sq_le hvz huw hprod
  grind

private theorem int_sq_cross {u v w z : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h1 : 5 * v * v ≤ u * u) (h2 : w * w ≤ 5 * z * z) :
    v * w ≤ u * z := by
  have hprod : 5 * ((v * w) * (v * w)) ≤ 5 * ((u * z) * (u * z)) := by
    have hL : 5 * ((v * w) * (v * w)) = (5 * v * v) * (w * w) := by grind
    have hR : 5 * ((u * z) * (u * z)) = (u * u) * (5 * z * z) := by grind
    rw [hL, hR]
    exact Int.mul_le_mul h1 h2 (int_mul_self_nonneg w) (int_mul_self_nonneg u)
  exact int_le_of_sq_le (Int.mul_nonneg hv hw) (Int.mul_nonneg hu hz) (by omega)

theorem nonneg_add {x y : ZSqrt5} (hx : nonneg x) (hy : nonneg y) : nonneg (add x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold nonneg add at *; dsimp only at *
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;>
  rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, hcd⟩ | ⟨hc, hd, hcd⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨by omega, hbd⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h1 : 5 * (b + d) * (b + d) ≤ 5 * (-d) * (-d) := by
        have : 0 ≤ ((-d) - (-(b + d))) * ((-d) + (-(b + d))) := Int.mul_nonneg (by omega) (by omega)
        grind
      have h2 : c * c ≤ (a + c) * (a + c) := by
        have : 0 ≤ a * (a + 2 * c) := Int.mul_nonneg ha (by omega)
        grind
      grind
  · by_cases hac : 0 ≤ a + c
    · exact Or.inl ⟨hac, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have h1 : (a + c) * (a + c) ≤ (-c) * (-c) := by
        have : 0 ≤ ((-c) - (-(a + c))) * ((-c) + (-(a + c))) := Int.mul_nonneg (by omega) (by omega)
        grind
      have h2 : 5 * d * d ≤ 5 * (b + d) * (b + d) := by
        have : 0 ≤ b * (b + 2 * d) := Int.mul_nonneg hb (by omega)
        grind
      grind
  · by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨by omega, hbd⟩
    · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      have h1 : 5 * (b + d) * (b + d) ≤ 5 * (-b) * (-b) := by
        have : 0 ≤ ((-b) - (-(b + d))) * ((-b) + (-(b + d))) := Int.mul_nonneg (by omega) (by omega)
        grind
      have h2 : a * a ≤ (a + c) * (a + c) := by
        have : 0 ≤ c * (c + 2 * a) := Int.mul_nonneg hc (by omega)
        grind
      grind
  · refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
    have h := int_mul_nonneg_sq_rev ha (by omega : 0 ≤ -b) hc (by omega : 0 ≤ -d)
      (by grind) (by grind)
    grind
  · have hcr := int_sq_cross ha (by omega : 0 ≤ -b) (by omega : 0 ≤ -c) hd (by grind) (by grind)
    by_cases hac : 0 ≤ a + c <;> by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨hac, hbd⟩
    · refine Or.inr (Or.inl ⟨hac, by omega, ?_⟩)
      have hmul : a * ((-b) - d) ≤ (a + c) * (-b) := by grind
      have hnn1 : 0 ≤ a * ((-b) - d) := Int.mul_nonneg ha (by omega)
      have hsq1 : (a * ((-b) - d)) * (a * ((-b) - d)) ≤ ((a + c) * (-b)) * ((a + c) * (-b)) :=
        Int.mul_le_mul hmul hmul hnn1 (Int.mul_nonneg hac (by omega))
      have hsq2 : (5 * (-b) * (-b)) * (((-b) - d) * ((-b) - d)) ≤ (a * a) * (((-b) - d) * ((-b) - d)) :=
        Int.mul_le_mul_of_nonneg_right (by grind) (int_mul_self_nonneg _)
      have hcomb : ((-b) * (-b)) * (5 * (b + d) * (b + d)) ≤ ((-b) * (-b)) * ((a + c) * (a + c)) := by
        grind
      exact int_le_of_mul_pos_le (Int.mul_pos (by omega) (by omega)) hcomb
    · refine Or.inr (Or.inr ⟨by omega, hbd, ?_⟩)
      have hd_pos : 0 < d := by
        by_cases hd0 : d = 0
        · exfalso; subst hd0; have : 0 < (-c) * (-c) := Int.mul_pos (by omega) (by omega); grind
        · omega
      have hmul : ((-c) - a) * d ≤ (-c) * (d - (-b)) := by grind
      have hnn1 : 0 ≤ ((-c) - a) * d := Int.mul_nonneg (by omega) hd
      have hsq1 : (((-c) - a) * d) * (((-c) - a) * d) ≤ ((-c) * (d - (-b))) * ((-c) * (d - (-b))) :=
        Int.mul_le_mul hmul hmul hnn1 (Int.mul_nonneg (by omega) (by omega))
      have hsq2 : ((-c) * (-c)) * ((d - (-b)) * (d - (-b))) ≤ (5 * d * d) * ((d - (-b)) * (d - (-b))) :=
        Int.mul_le_mul_of_nonneg_right (by grind) (int_mul_self_nonneg _)
      have hcomb : (d * d) * ((a + c) * (a + c)) ≤ (d * d) * (5 * (b + d) * (b + d)) := by grind
      exact int_le_of_mul_pos_le (Int.mul_pos hd_pos hd_pos) hcomb
    · exfalso
      have h1 : a * d < (-c) * (-b) := by
        have : 0 < ((-c) - a) * (-b) + a * ((-b) - d) := by
          have p1 : 0 < ((-c) - a) * (-b) := Int.mul_pos (by omega) (by omega)
          have p2 : 0 ≤ a * ((-b) - d) := Int.mul_nonneg ha (by omega)
          omega
        grind
      grind
  · by_cases hac : 0 ≤ a + c
    · exact Or.inl ⟨hac, by omega⟩
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have h1 : (a + c) * (a + c) ≤ (-a) * (-a) := by
        have : 0 ≤ ((-a) - (-(a + c))) * ((-a) + (-(a + c))) := Int.mul_nonneg (by omega) (by omega)
        grind
      have h2 : 5 * b * b ≤ 5 * (b + d) * (b + d) := by
        have : 0 ≤ d * (d + 2 * b) := Int.mul_nonneg hd (by omega)
        grind
      grind
  · have hcr := int_sq_cross hc (by omega : 0 ≤ -d) (by omega : 0 ≤ -a) hb (by grind) (by grind)
    by_cases hac : 0 ≤ a + c <;> by_cases hbd : 0 ≤ b + d
    · exact Or.inl ⟨hac, hbd⟩
    · refine Or.inr (Or.inl ⟨hac, by omega, ?_⟩)
      have hmul : c * ((-d) - b) ≤ (a + c) * (-d) := by grind
      have hnn1 : 0 ≤ c * ((-d) - b) := Int.mul_nonneg hc (by omega)
      have hsq1 : (c * ((-d) - b)) * (c * ((-d) - b)) ≤ ((a + c) * (-d)) * ((a + c) * (-d)) :=
        Int.mul_le_mul hmul hmul hnn1 (Int.mul_nonneg hac (by omega))
      have hsq2 : (5 * (-d) * (-d)) * (((-d) - b) * ((-d) - b)) ≤ (c * c) * (((-d) - b) * ((-d) - b)) :=
        Int.mul_le_mul_of_nonneg_right (by grind) (int_mul_self_nonneg _)
      have hcomb : ((-d) * (-d)) * (5 * (b + d) * (b + d)) ≤ ((-d) * (-d)) * ((a + c) * (a + c)) := by
        grind
      exact int_le_of_mul_pos_le (Int.mul_pos (by omega) (by omega)) hcomb
    · refine Or.inr (Or.inr ⟨by omega, hbd, ?_⟩)
      have hb_pos : 0 < b := by
        by_cases hb0 : b = 0
        · exfalso; subst hb0; have : 0 < (-a) * (-a) := Int.mul_pos (by omega) (by omega); grind
        · omega
      have hmul : ((-a) - c) * b ≤ (-a) * (b - (-d)) := by grind
      have hnn1 : 0 ≤ ((-a) - c) * b := Int.mul_nonneg (by omega) hb
      have hsq1 : (((-a) - c) * b) * (((-a) - c) * b) ≤ ((-a) * (b - (-d))) * ((-a) * (b - (-d))) :=
        Int.mul_le_mul hmul hmul hnn1 (Int.mul_nonneg (by omega) (by omega))
      have hsq2 : ((-a) * (-a)) * ((b - (-d)) * (b - (-d))) ≤ (5 * b * b) * ((b - (-d)) * (b - (-d))) :=
        Int.mul_le_mul_of_nonneg_right (by grind) (int_mul_self_nonneg _)
      have hcomb : (b * b) * ((a + c) * (a + c)) ≤ (b * b) * (5 * (b + d) * (b + d)) := by grind
      exact int_le_of_mul_pos_le (Int.mul_pos hb_pos hb_pos) hcomb
    · exfalso
      have h1 : c * b < (-a) * (-d) := by
        have : 0 < ((-a) - c) * (-d) + c * ((-d) - b) := by
          have p1 : 0 < ((-a) - c) * (-d) := Int.mul_pos (by omega) (by omega)
          have p2 : 0 ≤ c * ((-d) - b) := Int.mul_nonneg hc (by omega)
          omega
        grind
      grind
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have h := int_mul_nonneg_sq (by omega : 0 ≤ -a) hb (by grind) (-c) d (by omega : 0 ≤ -c) hd (by grind)
    grind

theorem nonneg_mul {x y : ZSqrt5} (hx : nonneg x) (hy : nonneg y) : nonneg (mul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold nonneg mul at *; dsimp only at *
  have hnorm : (a * c + 5 * b * d) ^ 2 - 5 * (a * d + b * c) ^ 2 =
      (a * a - 5 * b * b) * (c * c - 5 * d * d) := by grind
  rcases hx with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ <;>
  rcases hy with ⟨hc, hd⟩ | ⟨hc, hd, hcd⟩ | ⟨hc, hd, hcd⟩
  · exact Or.inl ⟨by have := Int.mul_nonneg ha hc; have := Int.mul_nonneg hb hd; grind,
                  by have := Int.mul_nonneg ha hd; have := Int.mul_nonneg hb hc; grind⟩
  · have h2 : 0 ≤ a * c + 5 * b * d ∨ 0 ≤ a * d + b * c := by
      by_cases hA : 0 ≤ a * c + 5 * b * d
      · exact Or.inl hA
      · right
        have hc_pos : 0 < c := by
          by_cases hc0 : c = 0
          · exfalso; subst hc0; have : 0 < (-d) * (-d) := Int.mul_pos (by omega) (by omega); grind
          · omega
        have hstep : a * c * (-d) < b * c * c := by
          have p1 : a * c * (-d) < 5 * b * (-d) * (-d) := by
            have := Int.mul_pos (by grind : 0 < 5 * b * (-d) - a * c) (by omega : 0 < -d)
            grind
          have p2 : b * (5 * (-d) * (-d)) ≤ b * (c * c) :=
            Int.mul_le_mul_of_nonneg_left (by grind) hb
          grind
        have hle : c * (a * (-d)) ≤ c * (b * c) := by grind
        have := int_le_of_mul_pos_le hc_pos hle
        grind
    by_cases hA : 0 ≤ a * c + 5 * b * d <;> by_cases hB : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hge : 0 ≤ a * a - 5 * b * b := by
        by_cases h0 : 0 ≤ a * a - 5 * b * b
        · exact h0
        · exfalso
          have hcr := int_sq_cross hc (by omega : 0 ≤ -d) ha hb (by grind) (by omega)
          grind
      have hp := Int.mul_nonneg hge (by omega : 0 ≤ c * c - 5 * d * d)
      grind
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hle : a * a - 5 * b * b ≤ 0 := by
        by_cases h0 : a * a - 5 * b * b ≤ 0
        · exact h0
        · exfalso
          have h5 : (5 * b * (-d)) * (5 * b * (-d)) ≤ (a * c) * (a * c) := by
            have hL : (5 * b * (-d)) * (5 * b * (-d)) = (5 * b * b) * (5 * (-d) * (-d)) := by grind
            have hR : (a * c) * (a * c) = (a * a) * (c * c) := by grind
            rw [hL, hR]
            exact Int.mul_le_mul (by omega) (by grind) (by have := int_mul_self_nonneg d; grind) (int_mul_self_nonneg a)
          have hnn1 : 0 ≤ 5 * b * (-d) := by have := Int.mul_nonneg hb (by omega : 0 ≤ -d); grind
          have hnn2 : 0 ≤ a * c := Int.mul_nonneg ha hc
          have := int_le_of_sq_le hnn1 hnn2 h5
          grind
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) (by omega : 0 ≤ c * c - 5 * d * d)
        grind
      grind
    · exfalso; rcases h2 with h2 | h2 <;> omega
  · have h2 : 0 ≤ a * c + 5 * b * d ∨ 0 ≤ a * d + b * c := by
      by_cases hB : 0 ≤ a * d + b * c
      · exact Or.inr hB
      · left
        have hd_pos : 0 < d := by
          by_cases hd0 : d = 0
          · exfalso; subst hd0; have : 0 < (-c) * (-c) := Int.mul_pos (by omega) (by omega); grind
          · omega
        have hstep : a * d * (-c) < 5 * b * d * d := by
          have p1 : a * d * (-c) < b * (-c) * (-c) := by
            have := Int.mul_pos (by grind : 0 < b * (-c) - a * d) (by omega : 0 < -c)
            grind
          have p2 : b * ((-c) * (-c)) ≤ b * (5 * d * d) :=
            Int.mul_le_mul_of_nonneg_left (by grind) hb
          grind
        have hle : d * (a * (-c)) ≤ d * (5 * b * d) := by grind
        have := int_le_of_mul_pos_le hd_pos hle
        grind
    by_cases hA : 0 ≤ a * c + 5 * b * d <;> by_cases hB : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hle : a * a - 5 * b * b ≤ 0 := by
        by_cases h0 : a * a - 5 * b * b ≤ 0
        · exact h0
        · exfalso
          have hcr := int_sq_cross ha hb (by omega : 0 ≤ -c) hd (by omega) (by grind)
          grind
      have hp : 0 ≤ (a * a - 5 * b * b) * (c * c - 5 * d * d) := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hge : 0 ≤ a * a - 5 * b * b := by
        by_cases h0 : 0 ≤ a * a - 5 * b * b
        · exact h0
        · exfalso
          have h5 : (a * (-c)) * (a * (-c)) ≤ (5 * b * d) * (5 * b * d) := by
            have hL : (a * (-c)) * (a * (-c)) = (a * a) * ((-c) * (-c)) := by grind
            have hR : (5 * b * d) * (5 * b * d) = (5 * b * b) * (5 * d * d) := by grind
            rw [hL, hR]
            exact Int.mul_le_mul (by omega) (by grind) (int_mul_self_nonneg _) (by have := int_mul_self_nonneg b; grind)
          have hnn1 : 0 ≤ a * (-c) := Int.mul_nonneg ha (by omega)
          have hnn2 : 0 ≤ 5 * b * d := by have := Int.mul_nonneg hb hd; grind
          have := int_le_of_sq_le hnn1 hnn2 h5
          grind
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg hge (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind
    · exfalso; rcases h2 with h2 | h2 <;> omega
  · have h2 : 0 ≤ a * c + 5 * b * d ∨ 0 ≤ a * d + b * c := by
      by_cases hA : 0 ≤ a * c + 5 * b * d
      · exact Or.inl hA
      · right
        have ha_pos : 0 < a := by
          by_cases ha0 : a = 0
          · exfalso; subst ha0; have : 0 < (-b) * (-b) := Int.mul_pos (by omega) (by omega); grind
          · omega
        have hstep : c * a * (-b) < d * a * a := by
          have p1 : c * a * (-b) < 5 * d * (-b) * (-b) := by
            have := Int.mul_pos (by grind : 0 < 5 * d * (-b) - a * c) (by omega : 0 < -b)
            grind
          have p2 : d * (5 * (-b) * (-b)) ≤ d * (a * a) :=
            Int.mul_le_mul_of_nonneg_left (by grind) hd
          grind
        have hle : a * (c * (-b)) ≤ a * (a * d) := by grind
        have := int_le_of_mul_pos_le ha_pos hle
        grind
    by_cases hA : 0 ≤ a * c + 5 * b * d <;> by_cases hB : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hge : 0 ≤ c * c - 5 * d * d := by
        by_cases h0 : 0 ≤ c * c - 5 * d * d
        · exact h0
        · exfalso
          have hcr := int_sq_cross ha (by omega : 0 ≤ -b) hc hd (by grind) (by omega)
          grind
      have hp := Int.mul_nonneg (by omega : 0 ≤ a * a - 5 * b * b) hge
      grind
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hle : c * c - 5 * d * d ≤ 0 := by
        by_cases h0 : c * c - 5 * d * d ≤ 0
        · exact h0
        · exfalso
          have h5 : (5 * d * (-b)) * (5 * d * (-b)) ≤ (a * c) * (a * c) := by
            have hL : (5 * d * (-b)) * (5 * d * (-b)) = (5 * d * d) * (5 * (-b) * (-b)) := by grind
            have hR : (a * c) * (a * c) = (c * c) * (a * a) := by grind
            rw [hL, hR]
            exact Int.mul_le_mul (by omega) (by grind) (by have := int_mul_self_nonneg b; grind) (int_mul_self_nonneg c)
          have hnn1 : 0 ≤ 5 * d * (-b) := by have := Int.mul_nonneg hd (by omega : 0 ≤ -b); grind
          have hnn2 : 0 ≤ a * c := Int.mul_nonneg ha hc
          have := int_le_of_sq_le hnn1 hnn2 h5
          grind
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ a * a - 5 * b * b) (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind
    · exfalso; rcases h2 with h2 | h2 <;> omega
  · have hA : 0 ≤ a * c + 5 * b * d := by
      have p1 := Int.mul_nonneg ha hc
      have p2 := Int.mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ -d)
      grind
    by_cases hB0 : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB0⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hp := Int.mul_nonneg (by omega : 0 ≤ a * a - 5 * b * b) (by omega : 0 ≤ c * c - 5 * d * d)
      grind
  · have hB : 0 ≤ a * d + b * c := by
      have p1 := Int.mul_nonneg ha hd
      have p2 := Int.mul_nonneg (by omega : 0 ≤ -b) (by omega : 0 ≤ -c)
      grind
    by_cases hA0 : 0 ≤ a * c + 5 * b * d
    · exact Or.inl ⟨hA0, hB⟩
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ a * a - 5 * b * b) (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind
  · have h2 : 0 ≤ a * c + 5 * b * d ∨ 0 ≤ a * d + b * c := by
      by_cases hB : 0 ≤ a * d + b * c
      · exact Or.inr hB
      · left
        have hb_pos : 0 < b := by
          by_cases hb0 : b = 0
          · exfalso; subst hb0; have : 0 < (-a) * (-a) := Int.mul_pos (by omega) (by omega); grind
          · omega
        have hstep : c * b * (-a) < 5 * d * b * b := by
          have p1 : c * b * (-a) < d * (-a) * (-a) := by
            have := Int.mul_pos (by grind : 0 < d * (-a) - b * c) (by omega : 0 < -a)
            grind
          have p2 : d * ((-a) * (-a)) ≤ d * (5 * b * b) :=
            Int.mul_le_mul_of_nonneg_left (by grind) hd
          grind
        have hle : b * (c * (-a)) ≤ b * (5 * b * d) := by grind
        have := int_le_of_mul_pos_le hb_pos hle
        grind
    by_cases hA : 0 ≤ a * c + 5 * b * d <;> by_cases hB : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hle : c * c - 5 * d * d ≤ 0 := by
        by_cases h0 : c * c - 5 * d * d ≤ 0
        · exact h0
        · exfalso
          have hcr := int_sq_cross hc hd (by omega : 0 ≤ -a) hb (by omega) (by grind)
          grind
      have hp : 0 ≤ (a * a - 5 * b * b) * (c * c - 5 * d * d) := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hge : 0 ≤ c * c - 5 * d * d := by
        by_cases h0 : 0 ≤ c * c - 5 * d * d
        · exact h0
        · exfalso
          have h5 : (c * (-a)) * (c * (-a)) ≤ (5 * b * d) * (5 * b * d) := by
            have hL : (c * (-a)) * (c * (-a)) = (c * c) * ((-a) * (-a)) := by grind
            have hR : (5 * b * d) * (5 * b * d) = (5 * d * d) * (5 * b * b) := by grind
            rw [hL, hR]
            exact Int.mul_le_mul (by omega) (by grind) (int_mul_self_nonneg _) (by have := int_mul_self_nonneg d; grind)
          have hnn1 : 0 ≤ c * (-a) := Int.mul_nonneg hc (by omega)
          have hnn2 : 0 ≤ 5 * b * d := by have := Int.mul_nonneg hb hd; grind
          have := int_le_of_sq_le hnn1 hnn2 h5
          grind
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) hge
        grind
      grind
    · exfalso; rcases h2 with h2 | h2 <;> omega
  · have hB : 0 ≤ a * d + b * c := by
      have p1 := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -d)
      have p2 := Int.mul_nonneg hb hc
      grind
    by_cases hA0 : 0 ≤ a * c + 5 * b * d
    · exact Or.inl ⟨hA0, hB⟩
    · refine Or.inr (Or.inr ⟨by omega, hB, ?_⟩)
      have hp : (a * a - 5 * b * b) * (c * c - 5 * d * d) ≤ 0 := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) (by omega : 0 ≤ c * c - 5 * d * d)
        grind
      grind
  · have hA : 0 ≤ a * c + 5 * b * d := by
      have p1 := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -c)
      have p2 := Int.mul_nonneg hb hd
      grind
    by_cases hB0 : 0 ≤ a * d + b * c
    · exact Or.inl ⟨hA, hB0⟩
    · refine Or.inr (Or.inl ⟨hA, by omega, ?_⟩)
      have hp : 0 ≤ (a * a - 5 * b * b) * (c * c - 5 * d * d) := by
        have := Int.mul_nonneg (by omega : 0 ≤ -(a * a - 5 * b * b)) (by omega : 0 ≤ -(c * c - 5 * d * d))
        grind
      grind

theorem le_refl (x : ZSqrt5) : le x x := by
  unfold le sub nonneg; dsimp only; exact Or.inl ⟨by omega, by omega⟩

theorem le_trans {x y z : ZSqrt5} (hxy : le x y) (hyz : le y z) : le x z := by
  unfold le at *
  have hsum : sub z x = add (sub y x) (sub z y) := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
    unfold sub add; dsimp only; congr 1 <;> omega
  rw [hsum]
  exact nonneg_add hxy hyz

theorem le_total (x y : ZSqrt5) : le x y ∨ le y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  unfold le sub nonneg; dsimp only
  by_cases hac : 0 ≤ c - a <;> by_cases hbd : 0 ≤ d - b
  · exact Or.inl (Or.inl ⟨hac, hbd⟩)
  · by_cases hsq : 5 * (d - b) * (d - b) ≤ (c - a) * (c - a)
    · exact Or.inl (Or.inr (Or.inl ⟨hac, by omega, hsq⟩))
    · by_cases hca : c = a
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by grind⟩))
  · by_cases hsq : (c - a) * (c - a) ≤ 5 * (d - b) * (d - b)
    · exact Or.inl (Or.inr (Or.inr ⟨by omega, hbd, hsq⟩))
    · by_cases hdb : d = b
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by grind⟩))
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

theorem add_le_add {x₁ y₁ x₂ y₂ : ZSqrt5} (h1 : le x₁ y₁) (h2 : le x₂ y₂) :
    le (add x₁ x₂) (add y₁ y₂) := by
  unfold le at *
  have heq : sub (add y₁ y₂) (add x₁ x₂) = add (sub y₁ x₁) (sub y₂ x₂) := by
    rcases x₁ with ⟨_, _⟩; rcases y₁ with ⟨_, _⟩; rcases x₂ with ⟨_, _⟩; rcases y₂ with ⟨_, _⟩
    unfold sub add; dsimp only; congr 1 <;> omega
  rw [heq]; exact nonneg_add h1 h2

theorem mul_le_mul_of_nonneg_left {c x y : ZSqrt5} (hc : nonneg c) (hxy : le x y) :
    le (mul c x) (mul c y) := by
  unfold le at *
  have heq : sub (mul c y) (mul c x) = mul c (sub y x) := by
    rcases c with ⟨_, _⟩; rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩
    unfold sub mul; dsimp only; congr 1 <;> grind
  rw [heq]; exact nonneg_mul hc hxy

def sumList {α : Type} : List α → (α → ZSqrt5) → ZSqrt5
  | [], _ => zero
  | x :: l, f => add (f x) (sumList l f)

theorem sumList_le {α : Type} (l : List α) {f g : α → ZSqrt5}
    (h : ∀ x ∈ l, le (f x) (g x)) : le (sumList l f) (sumList l g) := by
  induction l with
  | nil => exact le_refl zero
  | cons a t ih =>
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumList_nonneg {α : Type} (l : List α) {f : α → ZSqrt5}
    (h : ∀ x ∈ l, nonneg (f x)) : nonneg (sumList l f) := by
  induction l with
  | nil => exact nonneg_ofInt (Int.le_refl 0)
  | cons a t ih =>
    exact nonneg_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

end ZSqrt5

/-! ## Section 5: Exact Cyclotomic Ring `Z5` (`ℤ[ζ₅]`) -/

/-- Exact element `a0 + a1 ζ₅ + a2 ζ₅² + a3 ζ₅³ ∈ ℤ[ζ₅]`. -/
structure Z5 where
  a0 : Int
  a1 : Int
  a2 : Int
  a3 : Int
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0, 0, 0⟩
def one : Z5 := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Z5 := ⟨n, 0, 0, 0⟩

def add (x y : Z5) : Z5 := ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩
def neg (x : Z5) : Z5 := ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩
def sub (x y : Z5) : Z5 := ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

def mul (x y : Z5) : Z5 :=
  let c0 := x.a0 * y.a0
  let c1 := x.a0 * y.a1 + x.a1 * y.a0
  let c2 := x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0
  let c3 := x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0
  let c4 := x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1
  let c5 := x.a2 * y.a3 + x.a3 * y.a2
  let c6 := x.a3 * y.a3
  ⟨c0 - c4 + c5, c1 - c4 + c6, c2 - c4, c3 - c4⟩

def conj (x : Z5) : Z5 := ⟨x.a0 - x.a1, -x.a1, x.a3 - x.a1, x.a2 - x.a1⟩

/-- Galois automorphism `σ₂ : ζ₅ ↦ ζ₅²`. -/
def sigma2 (x : Z5) : Z5 := ⟨x.a0 - x.a2, x.a3 - x.a2, x.a1 - x.a2, -x.a2⟩

/-- Primitive 5th root power `ζ₅^k`. -/
def zeta (k : Nat) : Z5 :=
  match k % 5 with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | _ => ⟨-1, -1, -1, -1⟩

instance : Zero Z5 := ⟨zero⟩
instance : One Z5 := ⟨one⟩
instance : Add Z5 := ⟨add⟩
instance : Neg Z5 := ⟨neg⟩
instance : Sub Z5 := ⟨sub⟩
instance : Mul Z5 := ⟨mul⟩

theorem add_assoc (x y z : Z5) : (x + y) + z = x + (y + z) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩; rcases z with ⟨_,_,_,_⟩
  show add (add _ _) _ = add _ (add _ _); unfold add; dsimp only; congr 1 <;> omega

theorem add_comm (x y : Z5) : x + y = y + x := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show add _ _ = add _ _; unfold add; dsimp only; congr 1 <;> omega

theorem zero_add (x : Z5) : 0 + x = x := by
  rcases x with ⟨_,_,_,_⟩; show add zero _ = _; unfold add zero; dsimp only; congr 1 <;> omega

theorem add_zero (x : Z5) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_self (x : Z5) : x + (-x) = 0 := by
  rcases x with ⟨_,_,_,_⟩; show add _ (neg _) = zero; unfold add neg zero; dsimp only; congr 1 <;> omega

theorem sub_eq_add_neg (x y : Z5) : x - y = x + (-y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show sub _ _ = add _ (neg _); unfold sub add neg; dsimp only; congr 1 <;> omega

theorem mul_comm (x y : Z5) : x * y = y * x := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show mul _ _ = mul _ _; unfold mul; dsimp only; congr 1 <;> grind

theorem mul_assoc (x y z : Z5) : (x * y) * z = x * (y * z) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩; rcases z with ⟨_,_,_,_⟩
  show mul (mul _ _) _ = mul _ (mul _ _); unfold mul; dsimp only; congr 1 <;> grind

theorem mul_add (x y z : Z5) : x * (y + z) = x * y + x * z := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩; rcases z with ⟨_,_,_,_⟩
  show mul _ (add _ _) = add (mul _ _) (mul _ _); unfold mul add; dsimp only; congr 1 <;> grind

theorem add_mul (x y z : Z5) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem mul_neg (x y : Z5) : x * (-y) = -(x * y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show mul _ (neg _) = neg (mul _ _); unfold mul neg; dsimp only; congr 1 <;> grind

theorem neg_mul (x y : Z5) : (-x) * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (x y z : Z5) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem one_mul (x : Z5) : 1 * x = x := by
  rcases x with ⟨_,_,_,_⟩; show mul one _ = _; unfold mul one; dsimp only; congr 1 <;> grind

theorem mul_one (x : Z5) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : Z5) : 0 * x = 0 := by
  rcases x with ⟨_,_,_,_⟩; show mul zero _ = zero; unfold mul zero; dsimp only; congr 1 <;> grind

theorem mul_zero (x : Z5) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem conj_add (x y : Z5) : conj (x + y) = conj x + conj y := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show conj (add _ _) = add (conj _) (conj _); unfold conj add; dsimp only; congr 1 <;> omega

theorem conj_mul (x y : Z5) : conj (x * y) = conj x * conj y := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show conj (mul _ _) = mul (conj _) (conj _); unfold conj mul; dsimp only; congr 1 <;> grind

theorem conj_conj (x : Z5) : conj (conj x) = x := by
  rcases x with ⟨_,_,_,_⟩; unfold conj; dsimp only; congr 1 <;> omega

theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  unfold conj ofInt; dsimp only; congr 1 <;> omega

theorem ofInt_mul (m n : Int) : ofInt m * ofInt n = ofInt (m * n) := by
  show mul (ofInt m) (ofInt n) = ofInt (m * n); unfold mul ofInt; dsimp only; congr 1 <;> grind

theorem ofInt_add (m n : Int) : ofInt m + ofInt n = ofInt (m + n) := by
  show add (ofInt m) (ofInt n) = ofInt (m + n); unfold add ofInt; dsimp only; congr 1 <;> omega

theorem zeta_mod (k : Nat) : zeta (k % 5) = zeta k := by
  unfold zeta; rw [Nat.mod_mod]

theorem zeta_add (a b : Nat) : zeta (a + b) = zeta a * zeta b := by
  have h : (a + b) % 5 = (a % 5 + b % 5) % 5 := Nat.add_mod a b 5
  have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb : b % 5 < 5 := Nat.mod_lt b (by decide)
  rw [← zeta_mod (a + b), h, ← zeta_mod a, ← zeta_mod b]
  generalize a % 5 = r at ha
  generalize b % 5 = s at hb
  have hfin : ∀ r s : Fin 5, zeta ((r.val + s.val) % 5) = zeta r.val * zeta s.val := by decide
  exact hfin ⟨r, ha⟩ ⟨s, hb⟩

theorem conj_zeta (k : Nat) : conj (zeta k) = zeta (5 - k % 5) := by
  have hk : k % 5 < 5 := Nat.mod_lt k (by decide)
  rw [← zeta_mod k]
  generalize k % 5 = r at hk
  have hfin : ∀ r : Fin 5, conj (zeta r.val) = zeta (5 - r.val) := by decide
  exact hfin ⟨r, hk⟩

theorem zeta_mul_conj (k : Nat) : zeta k * conj (zeta k) = 1 := by
  rw [conj_zeta, ← zeta_add]
  have hk : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hsum : (k + (5 - k % 5)) % 5 = 0 := by omega
  rw [← zeta_mod, hsum]; rfl

/-- Exact doubled real norm-squared `2 |z|² ∈ ℤ[√5]`. -/
def normSq2 (z : Z5) : ZSqrt5 :=
  let w := mul z (conj z)
  ⟨2 * w.a0 - w.a2, -w.a2⟩

theorem mul_conj_real_shape (z : Z5) :
    (mul z (conj z)).a1 = 0 ∧ (mul z (conj z)).a2 = (mul z (conj z)).a3 := by
  rcases z with ⟨a0, a1, a2, a3⟩
  unfold mul conj; constructor <;> grind

/-- Exact integer formula for `A = 2 w₀ - w₂` as a sum of squares! -/
theorem normSq2_a_sum_sq (z : Z5) :
    2 * (normSq2 z).a =
    z.a0 ^ 2 + z.a1 ^ 2 + z.a2 ^ 2 + z.a3 ^ 2 +
    (z.a0 - z.a1) ^ 2 + (z.a0 - z.a2) ^ 2 + (z.a0 - z.a3) ^ 2 +
    (z.a1 - z.a2) ^ 2 + (z.a1 - z.a3) ^ 2 + (z.a2 - z.a3) ^ 2 := by
  rcases z with ⟨a0, a1, a2, a3⟩
  unfold normSq2 mul conj; dsimp only; grind

theorem normSq2_a_nonneg (z : Z5) : 0 ≤ (normSq2 z).a := by
  have h := normSq2_a_sum_sq z
  have h0 := int_sq_nonneg z.a0; have h1 := int_sq_nonneg z.a1
  have h2 := int_sq_nonneg z.a2; have h3 := int_sq_nonneg z.a3
  have h01 := int_sq_nonneg (z.a0 - z.a1); have h02 := int_sq_nonneg (z.a0 - z.a2)
  have h03 := int_sq_nonneg (z.a0 - z.a3); have h12 := int_sq_nonneg (z.a1 - z.a2)
  have h13 := int_sq_nonneg (z.a1 - z.a3); have h23 := int_sq_nonneg (z.a2 - z.a3)
  omega

/-- Exact Galois-norm identity: `A² - 5 B² = 2 A(z · σ₂(z)) ≥ 0`! -/
theorem normSq2_galois_bound (z : Z5) :
    5 * (normSq2 z).b * (normSq2 z).b ≤ (normSq2 z).a * (normSq2 z).a := by
  let y := mul z (sigma2 z)
  have hid : (normSq2 z).a * (normSq2 z).a - 5 * (normSq2 z).b * (normSq2 z).b =
      2 * (normSq2 y).a := by
    rcases z with ⟨a0, a1, a2, a3⟩
    dsimp only [y]; unfold normSq2 mul conj sigma2; dsimp only; grind
  have hnn := normSq2_a_nonneg y
  omega

theorem normSq2_nonneg (z : Z5) : ZSqrt5.nonneg (normSq2 z) :=
  ZSqrt5.nonneg_of_norm_bound (normSq2_a_nonneg z) (normSq2_galois_bound z)

/-- Multiplicativity of exact `normSq2`: `2 * normSq2 (x * y) = normSq2 x * normSq2 y`. -/
theorem normSq2_mul (x y : Z5) :
    ZSqrt5.mul (ZSqrt5.ofInt 2) (normSq2 (x * y)) = ZSqrt5.mul (normSq2 x) (normSq2 y) := by
  rcases x with ⟨_,_,_,_⟩; rcases y with ⟨_,_,_,_⟩
  show ZSqrt5.mul (ZSqrt5.ofInt 2) (normSq2 (mul _ _)) = _
  unfold ZSqrt5.mul ZSqrt5.ofInt normSq2 mul conj; dsimp only; congr 1 <;> grind

theorem normSq2_ofInt (n : Int) : normSq2 (ofInt n) = ZSqrt5.ofInt (2 * n * n) := by
  unfold normSq2 mul conj ofInt ZSqrt5.ofInt; dsimp only; congr 1 <;> grind

theorem normSq2_zeta (k : Nat) : normSq2 (zeta k) = ZSqrt5.ofInt 2 := by
  have hk : k % 5 < 5 := Nat.mod_lt k (by decide)
  rw [← zeta_mod k]
  generalize k % 5 = r at hk
  have hfin : ∀ r : Fin 5, normSq2 (zeta r.val) = ZSqrt5.ofInt 2 := by decide
  exact hfin ⟨r, hk⟩

/-- Sum over a list in `Z5`. -/
def sumList {α : Type} : List α → (α → Z5) → Z5
  | [], _ => zero
  | a :: l, f => add (f a) (sumList l f)

theorem sumList_congr {α : Type} (l : List α) {f g : α → Z5}
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumList]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_add {α : Type} (l : List α) (f g : α → Z5) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show add (f a + g a) (sumList t (fun x => f x + g x)) = add (add (f a) (sumList t f)) (add (g a) (sumList t g))
    rw [ih]; show (f a + g a) + (sumList t f + sumList t g) = (f a + sumList t f) + (g a + sumList t g)
    rw [add_assoc, add_assoc, ← add_assoc (g a), add_comm (g a) (sumList t f), add_assoc (sumList t f)]

theorem sumList_mul_left {α : Type} (l : List α) (c : Z5) (f : α → Z5) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons a t ih =>
    show c * f a + sumList t (fun x => c * f x) = c * (f a + sumList t f)
    rw [ih, mul_add]

theorem sumList_conj {α : Type} (l : List α) (f : α → Z5) :
    conj (sumList l f) = sumList l (fun x => conj (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show conj (f a + sumList t f) = conj (f a) + sumList t (fun x => conj (f x))
    rw [conj_add, ih]

theorem sumList_mul_right {α : Type} (l : List α) (f : α → Z5) (c : Z5) :
    sumList l (fun x => f x * c) = sumList l f * c := by
  rw [mul_comm, ← sumList_mul_left]
  exact sumList_congr l (fun x _ => mul_comm _ _)

theorem sumList_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Z5) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
    sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    have h0 : sumList l₂ (fun _ => zero) = zero := by
      induction l₂ with
      | nil => rfl
      | cons _ _ ih2 => show add zero _ = zero; rw [ih2]; rfl
    exact h0.symm
  | cons a t ih =>
    show sumList l₂ (f a) + sumList t (fun x => sumList l₂ (f x)) = _
    rw [ih, ← sumList_add]
    rfl

theorem sumList_eq_of_bijection {N : Nat} (φ ψ : Fin N → Fin N)
    (h1 : ∀ x, ψ (φ x) = x) (h2 : ∀ y, φ (ψ y) = y) (f : Fin N → Z5) :
    sumList (List.finRange N) (fun x => f (φ x)) = sumList (List.finRange N) f := by
  have hnodup_map : ((List.finRange N).map φ).Nodup := by
    refine nodup_map_of_inj (fun a b hab => ?_) (List.nodup_finRange N)
    have := congrArg ψ hab; rw [h1 a, h1 b] at this; exact this
  have hperm : ((List.finRange N).map φ).Perm (List.finRange N) := by
    refine (List.perm_ext_iff_of_nodup hnodup_map (List.nodup_finRange N)).mpr (fun y => ?_)
    constructor
    · intro _; exact List.mem_finRange y
    · intro _; exact List.mem_map.mpr ⟨ψ y, List.mem_finRange _, h2 y⟩
  have hsum_map : ∀ (l : List (Fin N)), sumList (l.map φ) f = sumList l (fun x => f (φ x)) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, sumList, ih]
  have hsum_perm : ∀ {l₁ l₂ : List (Fin N)}, l₁.Perm l₂ → sumList l₁ f = sumList l₂ f := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [sumList, ih]
    | swap x y l =>
      show f y + (f x + sumList l f) = f x + (f y + sumList l f)
      rw [← add_assoc, add_comm (f y) (f x), add_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  rw [← hsum_map]
  exact hsum_perm hperm

theorem sumList_zero {α : Type} (l : List α) : sumList l (fun _ => zero) = zero := by
  induction l with
  | nil => rfl
  | cons _ _ ih => show add zero _ = zero; rw [ih]; rfl

theorem sumList_ofInt {α : Type} (l : List α) (f : α → Int) :
    sumList l (fun x => ofInt (f x)) = ofInt (sumInt l f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    show ofInt (f a) + sumList t (fun x => ofInt (f x)) = ofInt (f a + sumInt t f)
    rw [ih, ofInt_add]

theorem normSq2_sumList_eq_sum_pairs {α : Type} (l : List α) (f : α → Z5) :
    normSq2 (sumList l f) =
    let s := sumList l f
    let w := s * conj s
    ⟨2 * w.a0 - w.a2, -w.a2⟩ := rfl

theorem mul_conj_of_normSq2_ofInt {z : Z5} {c : Int} (h : z * conj z = ofInt c) :
    normSq2 z = ZSqrt5.ofInt (2 * c) := by
  unfold normSq2 ZSqrt5.ofInt
  change (mul z (conj z)) = ofInt c at h
  rw [h]; dsimp only [ofInt]; congr 1 <;> omega

/-- Exact 5-point character orthogonality in `Z5`: `∑_{x < 5} ζ₅^{a x} = 5` if `5 ∣ a`, else `0`. -/
theorem char_orthog_5 (a : Nat) :
    sumList (List.finRange 5) (fun x => zeta (a * x.val)) =
    if a % 5 = 0 then ofInt 5 else zero := by
  have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hcongr : sumList (List.finRange 5) (fun x => zeta (a * x.val)) =
      sumList (List.finRange 5) (fun x => zeta ((a % 5) * x.val)) := by
    refine sumList_congr _ (fun x _ => ?_)
    rw [← zeta_mod (a * x.val), ← zeta_mod ((a % 5) * x.val),
        Nat.mul_mod a x.val 5, Nat.mul_mod (a % 5) x.val 5, Nat.mod_mod]
  rw [hcongr]
  generalize a % 5 = r at ha
  have hfin : ∀ r : Fin 5,
      sumList (List.finRange 5) (fun x => zeta (r.val * x.val)) =
      if r.val = 0 then ofInt 5 else zero := by decide
  exact hfin ⟨r, ha⟩

/-- Exact Gauss sum squared identity over `𝔽₅`:
    `∀ a ∈ {1,2,3,4}, ∀ b ∈ {0..4}, |∑_{x<5} ζ₅^{a x² + b x}|² = 5` (EXACT integer `5`, `normSq2 = 10`). -/
theorem z5_gauss_sum_mul_conj (a b : Fin 5) (ha : a.val ≠ 0) :
    let g := sumList (List.finRange 5) (fun x => zeta (a.val * x.val * x.val + b.val * x.val))
    g * conj g = ofInt 5 := by
  have hfin : ∀ a b : Fin 5, a.val ≠ 0 →
      let g := sumList (List.finRange 5) (fun x => zeta (a.val * x.val * x.val + b.val * x.val))
      g * conj g = ofInt 5 := by decide
  exact hfin a b ha

theorem z5_gauss_sum_normSq2 (a b : Fin 5) (ha : a.val ≠ 0) :
    normSq2 (sumList (List.finRange 5) (fun x => zeta (a.val * x.val * x.val + b.val * x.val))) =
    ZSqrt5.ofInt 10 := by
  unfold normSq2
  have h := z5_gauss_sum_mul_conj a b ha
  change (mul _ (conj _)) = ofInt 5 at h
  rw [h]; rfl

end Z5

end Wave8Apex
