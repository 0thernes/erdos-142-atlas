/-!
# Universal All-Level Lasserre / Degree-`2t` Sum-of-Squares Linear Blindness on `k`-AP Hypergraphs

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Quot.sound]` — ZERO `Classical.choice`!) proof resolving the higher-`k`,
all-level Lasserre/SoS half of **Atlas Tier-A Open Problem `Q7`**:

## Main Theorems

1. **Universal All-Level Lasserre Linear Blindness (`lasserre_all_level_linear_barrier`):**
   For **EVERY** Lasserre level `t ≥ 2`, **EVERY** progression length `k ≥ 2 * t`, and **EVERY**
   interval length `N : Nat`, there exists a non-negative order-`t` (degree-`2t`) Boolean
   moment vector `μ` feasible for `FeasibleLt k t N (5 ^ (2 * t)) μ` such that:
   - `∀ S, 0 ≤ μ S` (non-negative moments, feasible for `L_t^+(H_k(N))` and `L_t(H_k(N))`),
   - `5 * sumObj N μ = (N : Int) * (5 ^ (2 * t) : Int)`, i.e.,
     `L_t(H_k(N)) ≥ L_t^+(H_k(N)) ≥ N / 5` (`∀ t ≥ 2, k ≥ 2t, N : Nat`).

2. **General Sharp Binomial Criterion (`lasserre_binomial_barrier`):**
   For any `t ≥ 2`, `k ≥ 2 * t`, and `0 < a < b` satisfying `choose (2 * t) t * a ^ t ≤ (b - a) ^ t`,
   `L_t(H_k(N)) ≥ L_t^+(H_k(N)) ≥ (a / b) * N` for EVERY `N : Nat`:
   - `lasserre2_H4_two_sevenths`: `L_2^+(H_4(N)) ≥ (2 / 7) * N` (`∀ N : Nat`, `25 ≥ 6 * 4`)
   - `lasserre3_H6_four_fifteenths`: `L_3^+(H_6(N)) ≥ (4 / 15) * N` (`∀ N : Nat`, `1331 ≥ 1280`)
   - `lasserre4_H8_quarter`: `L_4^+(H_8(N)) ≥ (1 / 4) * N` (`∀ N : Nat`, `81 ≥ 70`)

3. **Full Inequality-Localized Matrix PSD on `H_4(N)` (`lasserre2_H4_localized_psd`):**
   For EVERY `N : Nat` and EVERY 4-AP `e = {p, p+d, p+2d, p+3d} ⊂ [0, N)`, the degree-1
   localizing matrix `M_1((3 - x_p - x_{p+d} - x_{p+2d} - x_{p+3d}) μ)` of our `2/7` order-2
   moment vector is unconditionally positive semidefinite via an exact 8-square identity
   `13 * Q = 7 * ((91c + 16S)^2 + (15S)^2 + 325 * ∑_{i<j} (u_i - u_j)^2)`.

4. **Statement Fidelity & Negative Control (`integral_Lt_feasible`, `tamper_k_ap_rejected`):**
   Every `k`-AP-free subset `A ⊆ [0, N)` induces a rank-1 `FeasibleLt k t N 1` moment vector
   (proving `r_k(N) ≤ L_t^+(H_k(N))`), while a subset containing a `k`-AP is rejected.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreAllLevelBarrier

/-! ## Section 1. Core List, Nodup, Sum & Sorted-Subset Helpers -/

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x, x ∈ A → x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | u :: us, B, hA, hAB => by
    have ⟨hu, hus⟩ := List.nodup_cons.mp hA
    have huB : u ∈ B := hAB u (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ us → x ∈ B.erase u := by
      intro x hx
      have hne : x ≠ u := fun h => hu (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hAB x (List.mem_cons_of_mem u hx))
    have hrec := nodup_length_le_of_subset us (B.erase u) hus hsub'
    have her := List.length_erase_of_mem huB
    have hpos := List.length_pos_of_mem huB
    simp only [List.length_cons]; omega

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hxs⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact ha (hinj y a hfy ▸ hy)

theorem nodup_filter_list {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases p a
    · exact nodup_filter_list p hxs
    · refine List.nodup_cons.mpr ⟨?_, nodup_filter_list p hxs⟩
      intro hm; exact ha (List.mem_filter.mp hm).1

theorem nodup_erase_list {α : Type} [DecidableEq α] (u : α) :
    ∀ {L : List α}, L.Nodup → (L.erase u).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    by_cases heq : a = u
    · subst heq; simp [List.erase_cons_head, hxs]
    · have hbeq : (a == u) = false := beq_false_of_ne heq
      rw [List.erase_cons_tail (by simp [hbeq])]
      refine List.nodup_cons.mpr ⟨?_, nodup_erase_list u hxs⟩
      intro hm; exact ha (List.mem_of_mem_erase hm)

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {u : α} :
    ∀ {L : List α}, L.Nodup → u ∉ L.erase u
  | [], _ => by simp
  | a :: xs, h => by
    have ⟨ha, hxs⟩ := List.nodup_cons.mp h
    by_cases heq : a = u
    · subst heq; simp [List.erase_cons_head, ha]
    · have hbeq : (a == u) = false := beq_false_of_ne heq
      rw [List.erase_cons_tail (by simp [hbeq])]
      intro hm
      cases hm with
      | head => exact heq rfl
      | tail _ hm' => exact not_mem_erase_of_nodup hxs hm'

theorem range_succ_eq_cons (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (fun k => k + 1) := by
  induction n with
  | zero => rfl
  | succ r ih =>
    conv => lhs; rw [List.range_succ, ih]
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    simp

theorem range_add2_eq_cons (n : Nat) :
    List.range (n + 2) = 0 :: 1 :: (List.range n).map (fun k => k + 2) := by
  rw [range_succ_eq_cons (n + 1), range_succ_eq_cons n, List.map_cons, List.map_map]
  rfl

theorem int_pow_pos {b : Int} (hb : 0 < b) (n : Nat) : 0 < b ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ m ih => rw [Int.pow_succ]; exact Int.mul_pos ih hb

def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  L.foldl (fun acc x => acc + f x) 0

private theorem sumList_foldl_shift {α : Type} (L : List α) (f : α → Int) (init : Int) :
    L.foldl (fun acc x => acc + f x) init = init + sumList L f := by
  induction L generalizing init with
  | nil => simp [sumList]
  | cons a xs ih =>
    simp only [List.foldl_cons, sumList]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (a : α) (xs : List α) (f : α → Int) :
    sumList (a :: xs) f = f a + sumList xs f := by
  simp only [sumList, List.foldl_cons, Int.zero_add]
  exact sumList_foldl_shift xs f (f a)

theorem sumList_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    sumList (L₁ ++ L₂) f = sumList L₁ f + sumList L₂ f := by
  induction L₁ with
  | nil => simp [sumList_nil]
  | cons a xs ih => rw [List.cons_append, sumList_cons, sumList_cons, ih]; omega

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x, x ∈ L → f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList_nil]
  | cons a xs ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

theorem sumList_sub {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x - g x) = sumList L f - sumList L g := by
  induction L with
  | nil => simp [sumList_nil]
  | cons a xs ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

theorem sumList_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList_nil]
  | cons a xs ih => rw [sumList_cons, sumList_cons, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (L : List α) (f : α → Int) (c : Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList_nil]
  | cons a xs ih => rw [sumList_cons, sumList_cons, ih, Int.add_mul]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x, x ∈ L → 0 ≤ f x) : 0 ≤ sumList L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    rw [sumList_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x, x ∈ L → f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    rw [sumList_cons, sumList_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList_nil]
  | cons a xs ih =>
    rw [sumList_cons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x, x ∈ L → f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_const, Int.mul_zero]

theorem sumList_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Int) :
    sumList L₁ (fun x => sumList L₂ (fun y => f x y)) =
    sumList L₂ (fun y => sumList L₁ (fun x => f x y)) := by
  induction L₁ with
  | nil =>
    rw [sumList_nil]; symm; exact sumList_eq_zero (fun _ _ => sumList_nil _)
  | cons a xs ih =>
    rw [sumList_cons, ih]; symm
    rw [sumList_congr (fun y _ => sumList_cons a xs (fun x => f x y)), sumList_add]

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, sumList_cons, sumList_cons, ih]

theorem sumList_single {α : Type} [DecidableEq α] {L : List α} (hnod : L.Nodup)
    {x : α} (hx : x ∈ L) (f : α → Int) :
    sumList L (fun y => if y = x then f y else 0) = f x := by
  induction L with
  | nil => cases hx
  | cons a xs ih =>
    have ⟨hanot, hxs⟩ := List.nodup_cons.mp hnod
    rw [sumList_cons]
    cases hx with
    | head =>
      simp only [↓reduceIte]
      have hz : sumList xs (fun y => if y = x then f y else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : y ≠ x := fun heq => hanot (heq ▸ hy)
          simp [hne])
      omega
    | tail _ hmem =>
      have hne : a ≠ x := fun heq => hanot (heq ▸ hmem)
      simp only [hne, ↓reduceIte, Int.zero_add]
      exact ih hxs hmem

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h1 := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h1; exact h1

theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  omega

/-- Strictly increasing (sorted & deduplicated) predicate on `List Nat`. -/
def IsStrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsStrictlySorted (b :: rest)

theorem IsStrictlySorted.tail {a : Nat} {xs : List Nat} (h : IsStrictlySorted (a :: xs)) :
    IsStrictlySorted xs := by
  cases xs with
  | nil => trivial
  | cons b rest => exact h.2

theorem IsStrictlySorted.lt_all {a : Nat} {xs : List Nat} (h : IsStrictlySorted (a :: xs)) :
    ∀ x, x ∈ xs → a < x := by
  induction xs generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hm => exact Nat.lt_trans h.1 (ih h.2 x hm)

theorem IsStrictlySorted.nodup {xs : List Nat} (h : IsStrictlySorted xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih h.tail⟩
    intro hm
    have := h.lt_all a hm; omega

theorem IsStrictlySorted.eq_of_mem_iff : ∀ {L₁ L₂ : List Nat},
    IsStrictlySorted L₁ → IsStrictlySorted L₂ → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by have := (h b).mpr (List.mem_cons_self ..); cases this
  | a :: _, [], _, _, h => by have := (h a).mp (List.mem_cons_self ..); cases this
  | a :: xs, b :: ys, h1, h2, h => by
    have hab : a = b := by
      have ha2 : a ∈ b :: ys := (h a).mp (List.mem_cons_self ..)
      have hb1 : b ∈ a :: xs := (h b).mpr (List.mem_cons_self ..)
      cases ha2 with
      | head => rfl
      | tail _ ha_ys =>
        have hba : b < a := h2.lt_all a ha_ys
        cases hb1 with
        | head => omega
        | tail _ hb_xs => have := h1.lt_all b hb_xs; omega
    subst hab
    congr 1
    apply IsStrictlySorted.eq_of_mem_iff h1.tail h2.tail
    intro x
    constructor
    · intro hx
      have hx2 : x ∈ a :: ys := (h x).mp (List.mem_cons_of_mem a hx)
      cases hx2 with
      | head => have := h1.lt_all a hx; omega
      | tail _ hy => exact hy
    · intro hy
      have hy1 : x ∈ a :: xs := (h x).mpr (List.mem_cons_of_mem a hy)
      cases hy1 with
      | head => have := h2.lt_all a hy; omega
      | tail _ hx => exact hx

/-- Sorted deduplicated union of two strictly sorted `List Nat`s. -/
def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeSorted xs (y :: ys)
    else if y < x then y :: mergeSorted (x :: xs) ys
    else x :: mergeSorted xs ys

theorem mem_mergeSorted (L₁ L₂ : List Nat) (z : Nat) :
    z ∈ mergeSorted L₁ L₂ ↔ z ∈ L₁ ∨ z ∈ L₂ := by
  induction L₁ generalizing L₂ with
  | nil => simp [mergeSorted]
  | cons x xs ihx =>
    induction L₂ with
    | nil => simp [mergeSorted]
    | cons y ys ihy =>
      unfold mergeSorted
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte, List.mem_cons, ihx (y :: ys)]
        constructor
        · rintro (rfl | h | rfl | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)
        · rintro ((rfl | h) | (rfl | h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr h))
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte, List.mem_cons, ihy]
          constructor
          · rintro (rfl | (rfl | h) | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h))
            · exact Or.inr (Or.inl (Or.inl rfl))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ↓reduceIte, List.mem_cons, ihx ys]
          constructor
          · rintro (rfl | h | h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl h)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr h)

theorem mergeSorted_sorted {L₁ L₂ : List Nat}
    (h1 : IsStrictlySorted L₁) (h2 : IsStrictlySorted L₂) :
    IsStrictlySorted (mergeSorted L₁ L₂) := by
  induction L₁ generalizing L₂ with
  | nil => simp only [mergeSorted]; exact h2
  | cons x xs ihx =>
    induction L₂ with
    | nil => simp only [mergeSorted]; exact h1
    | cons y ys ihy =>
      unfold mergeSorted
      have hcons : ∀ (a : Nat) (R : List Nat),
          IsStrictlySorted R → (∀ z, z ∈ R → a < z) → IsStrictlySorted (a :: R) := by
        intro a R hR hlt
        cases R with
        | nil => trivial
        | cons b bs => exact ⟨hlt b (List.mem_cons_self ..), hR⟩
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte]
        apply hcons x _ (ihx h1.tail h2)
        intro z hz
        rcases (mem_mergeSorted xs (y :: ys) z).mp hz with hzx | hzy
        · exact h1.lt_all z hzx
        · cases hzy with
          | head => exact hxy
          | tail _ hz' => exact Nat.lt_trans hxy (h2.lt_all z hz')
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte]
          apply hcons y _ (ihy h2.tail)
          intro z hz
          rcases (mem_mergeSorted (x :: xs) ys z).mp hz with hzx | hzy
          · cases hzx with
            | head => exact hyx
            | tail _ hz' => exact Nat.lt_trans hyx (h1.lt_all z hz')
          · exact h2.lt_all z hzy
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ↓reduceIte]
          apply hcons x _ (ihx h1.tail h2.tail)
          intro z hz
          rcases (mem_mergeSorted xs ys z).mp hz with hzx | hzy
          · exact h1.lt_all z hzx
          · exact h2.lt_all z hzy

theorem mergeSorted_length_le (L₁ L₂ : List Nat) :
    (mergeSorted L₁ L₂).length ≤ L₁.length + L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => simp [mergeSorted]
  | cons x xs ihx =>
    induction L₂ with
    | nil => simp [mergeSorted]
    | cons y ys ihy =>
      unfold mergeSorted
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte, List.length_cons]
        have := ihx (y :: ys); simp only [List.length_cons] at this; omega
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
          have := ihy; simp only [List.length_cons] at this; omega
        · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
          have := ihx ys; omega

theorem mergeSorted_length_eq_add_iff {L₁ L₂ : List Nat}
    (h1 : IsStrictlySorted L₁) (h2 : IsStrictlySorted L₂) :
    (mergeSorted L₁ L₂).length = L₁.length + L₂.length ↔ ∀ z, z ∈ L₁ → z ∉ L₂ := by
  induction L₁ generalizing L₂ with
  | nil => simp [mergeSorted]
  | cons x xs ihx =>
    induction L₂ with
    | nil => simp [mergeSorted]
    | cons y ys ihy =>
      unfold mergeSorted
      by_cases hxy : x < y
      · simp only [hxy, ↓reduceIte, List.length_cons]
        have hrec := ihx h1.tail h2
        simp only [List.length_cons] at hrec
        constructor
        · intro hlen z hz
          have hdisj := hrec.mp (by omega)
          cases hz with
          | head =>
            intro hmem
            cases hmem with
            | head => omega
            | tail _ hm => have := h2.lt_all x hm; omega
          | tail _ hzs => exact hdisj z hzs
        · intro hdisj
          have hsub : ∀ z, z ∈ xs → z ∉ y :: ys := fun z hz => hdisj z (List.mem_cons_of_mem x hz)
          have := hrec.mpr hsub; omega
      · by_cases hyx : y < x
        · simp only [hxy, hyx, ↓reduceIte, List.length_cons]
          have hrec := ihy h2.tail
          simp only [List.length_cons] at hrec
          constructor
          · intro hlen z hz
            have hdisj := hrec.mp (by omega)
            intro hmem
            cases hmem with
            | head =>
              cases hz with
              | head => omega
              | tail _ hm => have := h1.lt_all y hm; omega
            | tail _ hys => exact hdisj z hz hys
          · intro hdisj
            have hsub : ∀ z, z ∈ x :: xs → z ∉ ys := fun z hz hys =>
              hdisj z hz (List.mem_cons_of_mem y hys)
            have := hrec.mpr hsub; omega
        · have heq : x = y := by omega
          subst heq
          simp only [hxy, ↓reduceIte, List.length_cons]
          have hle := mergeSorted_length_le xs ys
          constructor
          · intro hlen; omega
          · intro hdisj
            exact absurd (List.mem_cons_self ..) (hdisj x (List.mem_cons_self ..))

/-! ## Section 2. Exact Enumeration of Canonical `≤ t` Subsets & Binomial Bound -/

def subsetsOfSize : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, s + 1 =>
    subsetsOfSize n (s + 1) ++ (subsetsOfSize n s).map (fun I => I ++ [n])

def subsetsUpTo (N t : Nat) : List (List Nat) :=
  (List.range (t + 1)).flatMap (fun s => subsetsOfSize N s)

theorem subsetsOfSize_sorted (N s : Nat) :
    ∀ I, I ∈ subsetsOfSize N s → IsStrictlySorted I ∧ I.length = s ∧ ∀ x ∈ I, x < N := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero =>
      intro I hI
      simp only [subsetsOfSize, List.mem_cons, List.not_mem_nil, or_false] at hI
      subst hI; exact ⟨trivial, rfl, fun _ h => nomatch h⟩
    | succ _ => intro I hI; simp [subsetsOfSize] at hI
  | succ n ih =>
    cases s with
    | zero =>
      intro I hI
      simp only [subsetsOfSize, List.mem_cons, List.not_mem_nil, or_false] at hI
      subst hI; exact ⟨trivial, rfl, fun _ h => nomatch h⟩
    | succ s' =>
      intro I hI
      simp only [subsetsOfSize, List.mem_append, List.mem_map] at hI
      rcases hI with h1 | ⟨J, hJ, rfl⟩
      · obtain ⟨hs, hl, hb⟩ := ih (s' + 1) I h1
        exact ⟨hs, hl, fun x hx => Nat.lt_succ_of_lt (hb x hx)⟩
      · obtain ⟨hs, hl, hb⟩ := ih s' J hJ
        have hsnoc : ∀ (L : List Nat), IsStrictlySorted L → (∀ x ∈ L, x < n) →
            IsStrictlySorted (L ++ [n]) := by
          intro L hL hbn
          induction L with
          | nil => trivial
          | cons a rest ihr =>
            cases rest with
            | nil => exact ⟨hbn a (List.mem_cons_self ..), trivial⟩
            | cons b bs =>
              exact ⟨hL.1, ihr hL.2 (fun x hx => hbn x (List.mem_cons_of_mem a hx))⟩
        refine ⟨hsnoc J hs hb, by simp [hl], ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hxj | hxn
        · exact Nat.lt_succ_of_lt (hb x hxj)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxn; omega

theorem mem_subsetsOfSize_iff (N s : Nat) (I : List Nat) :
    I ∈ subsetsOfSize N s ↔ IsStrictlySorted I ∧ I.length = s ∧ ∀ x ∈ I, x < N := by
  constructor
  · exact subsetsOfSize_sorted N s I
  · rintro ⟨hsort, hlen, hlt⟩
    induction N generalizing s I with
    | zero =>
      cases I with
      | nil => subst hlen; simp [subsetsOfSize]
      | cons u _ => have := hlt u (List.mem_cons_self ..); omega
    | succ n ih =>
      cases s with
      | zero =>
        cases I with
        | nil => simp [subsetsOfSize]
        | cons _ _ => simp at hlen
      | succ s' =>
        simp only [subsetsOfSize, List.mem_append, List.mem_map]
        by_cases hn : n ∈ I
        · right
          have hlast : ∀ (L : List Nat), IsStrictlySorted L → (∀ x ∈ L, x < n + 1) → n ∈ L →
              ∃ J, L = J ++ [n] ∧ IsStrictlySorted J ∧ ∀ x ∈ J, x < n := by
            intro L
            induction L with
            | nil => intro _ _ h; cases h
            | cons u rest ihr =>
              intro hL hb hm
              cases hm with
              | head =>
                cases rest with
                | nil => exact ⟨[], rfl, trivial, fun _ h => nomatch h⟩
                | cons b _ =>
                  have := hL.1; have := hb b (List.mem_cons_of_mem n (List.mem_cons_self ..)); omega
              | tail _ hmr =>
                obtain ⟨J', hJ', hsJ', hbJ'⟩ := ihr hL.tail (fun x hx => hb x (List.mem_cons_of_mem u hx)) hmr
                have hun : u < n := hL.lt_all n hmr
                refine ⟨u :: J', by rw [hJ']; rfl, ?_, ?_⟩
                · cases J' with
                  | nil => trivial
                  | cons c cs =>
                    have hrest : rest = c :: (cs ++ [n]) := by rw [hJ']; rfl
                    rw [hrest] at hL; exact ⟨hL.1, hsJ'⟩
                · intro x hx
                  cases hx with
                  | head => exact hun
                  | tail _ hx' => exact hbJ' x hx'
          obtain ⟨J, hJeq, hJsort, hJlt⟩ := hlast I hsort hlt hn
          refine ⟨J, ih s' J hJsort ?_ hJlt, hJeq.symm⟩
          rw [hJeq, List.length_append] at hlen; simp at hlen; omega
        · left
          exact ih (s' + 1) I hsort hlen (fun x hx => by
            have h1 := hlt x hx
            have hne : x ≠ n := fun heq => hn (heq ▸ hx)
            omega)

theorem subsetsOfSize_nodup (N s : Nat) : (subsetsOfSize N s).Nodup := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => simp [subsetsOfSize]
    | succ _ => simp [subsetsOfSize]
  | succ n ih =>
    cases s with
    | zero => simp [subsetsOfSize]
    | succ s' =>
      simp only [subsetsOfSize]
      rw [List.nodup_append]
      refine ⟨ih (s' + 1), nodup_map_inj (fun a b h => List.append_inj_left' h rfl) (ih s'), ?_⟩
      intro I hI J hJ heq
      subst heq
      have hlt := (subsetsOfSize_sorted n (s' + 1) I hI).2.2
      obtain ⟨K, _, hKeq⟩ := List.mem_map.mp hJ
      have hmem : n ∈ I := by rw [← hKeq]; simp
      have := hlt n hmem; omega

theorem mem_subsetsUpTo_iff (N t : Nat) (I : List Nat) :
    I ∈ subsetsUpTo N t ↔ IsStrictlySorted I ∧ I.length ≤ t ∧ ∀ x ∈ I, x < N := by
  unfold subsetsUpTo
  simp only [List.mem_flatMap, List.mem_range, mem_subsetsOfSize_iff]
  constructor
  · rintro ⟨s, hs, hsort, hlen, hlt⟩; exact ⟨hsort, by omega, hlt⟩
  · rintro ⟨hsort, hlen, hlt⟩; exact ⟨I.length, by omega, hsort, rfl, hlt⟩

theorem subsetsUpTo_nodup (N t : Nat) : (subsetsUpTo N t).Nodup := by
  unfold subsetsUpTo
  have hgo : ∀ m : Nat, ((List.range m).flatMap (fun s => subsetsOfSize N s)).Nodup := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_append]
      refine ⟨ih, subsetsOfSize_nodup N k, ?_⟩
      intro I hI J hJ heq
      subst heq
      simp only [List.mem_flatMap, List.mem_range, mem_subsetsOfSize_iff] at hI
      obtain ⟨s, hs, _, hslen, _⟩ := hI
      have hlen := (subsetsOfSize_sorted N k I hJ).2.1
      omega
  exact hgo (t + 1)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k + 1) + choose n k

theorem choose_eq_zero_of_lt : ∀ a b : Nat, a < b → choose a b = 0
  | 0, _ + 1, _ => rfl
  | 0, 0, h => by omega
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    simp only [choose]
    rw [choose_eq_zero_of_lt a (b + 1) (by omega), choose_eq_zero_of_lt a b (by omega)]

theorem subsetsOfSize_length (N s : Nat) : (subsetsOfSize N s).length = choose N s := by
  induction N generalizing s with
  | zero => cases s with | zero => rfl | succ _ => rfl
  | succ n ih =>
    cases s with
    | zero => rfl
    | succ s' => simp only [subsetsOfSize, List.length_append, List.length_map, choose, ih]

theorem choose_sum_eq_pow (n : Nat) :
    sumList (List.range (n + 1)) (fun k => (choose n k : Int)) = ((2 ^ n : Nat) : Int) := by
  induction n with
  | zero => simp [List.range_succ, sumList_cons, sumList_nil, choose]
  | succ m ih =>
    rw [range_succ_eq_cons (m + 1), sumList_cons, sumList_map]
    simp only [choose]
    have hadd : sumList (List.range (m + 1)) (fun x => ((choose m (x + 1) + choose m x : Nat) : Int)) =
        sumList (List.range (m + 1)) (fun x => (choose m (x + 1) : Int)) +
        sumList (List.range (m + 1)) (fun x => (choose m x : Int)) := by
      rw [← sumList_add]
      exact sumList_congr (fun x _ => Int.natCast_add _ _)
    rw [hadd, ih]
    have hL : sumList (List.range (m + 1)) (fun x => (choose m (x + 1) : Int)) =
        sumList (List.range m) (fun x => (choose m (x + 1) : Int)) := by
      rw [List.range_succ, sumList_append, sumList_cons, sumList_nil,
        choose_eq_zero_of_lt m (m + 1) (by omega)]
      omega
    have hshift : (1 : Int) + sumList (List.range m) (fun x => (choose m (x + 1) : Int)) =
        sumList (List.range (m + 1)) (fun x => (choose m x : Int)) := by
      conv => rhs; rw [range_succ_eq_cons m, sumList_cons, sumList_map]
      simp [choose]
    have hpow : ((2 ^ (m + 1) : Nat) : Int) = ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) := by
      rw [Nat.pow_succ, Int.natCast_mul]; omega
    omega

theorem choose_le_pow (n k : Nat) : choose n k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · have hmem : k ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
    have hgo : ∀ (L : List Nat), k ∈ L → (choose n k : Int) ≤ sumList L (fun j => (choose n j : Int)) := by
      intro L hm
      induction L with
      | nil => cases hm
      | cons a xs ih =>
        rw [sumList_cons]
        have hnn : 0 ≤ sumList xs (fun j => (choose n j : Int)) :=
          sumList_nonneg (fun j _ => Int.natCast_nonneg _)
        have hann : (0 : Int) ≤ (choose n a : Int) := Int.natCast_nonneg _
        cases hm with
        | head => omega
        | tail _ hmx => have := ih hmx; omega
    have hle := hgo (List.range (n + 1)) hmem
    rw [choose_sum_eq_pow n] at hle
    exact Int.ofNat_le.mp hle
  · rw [choose_eq_zero_of_lt n k (by omega)]; exact Nat.zero_le _

theorem two_pow_double (t : Nat) : 2 ^ (2 * t) = 4 ^ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have he : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [he, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]; omega

theorem choose_central_le_four_pow (t : Nat) : choose (2 * t) t ≤ 4 ^ t := by
  rw [← two_pow_double t]
  exact choose_le_pow (2 * t) t

/-! ## Section 3. Exact Level-`t` Lasserre Model `FeasibleLt` & Non-Vacuity -/

def ContainsKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ S

def quadLt (N t : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (subsetsUpTo N t) (fun I =>
    sumList (subsetsUpTo N t) (fun J => v I * v J * μ (mergeSorted I J)))

def sumObj (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (List.range N) (fun i => μ [i])

structure FeasibleLt (k t N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  ap_zero : ∀ S : List Nat, IsStrictlySorted S → S.length ≤ 2 * t → (∀ x ∈ S, x < N) →
      ContainsKAP k S → μ S = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLt N t μ v

def indMoment (A : List Nat) (S : List Nat) : Int :=
  if S.all (fun x => decide (x ∈ A)) then 1 else 0

private theorem indMoment_merge (A I J : List Nat) :
    indMoment A (mergeSorted I J) = indMoment A I * indMoment A J := by
  unfold indMoment
  by_cases hI : I.all (fun x => decide (x ∈ A)) = true
  · by_cases hJ : J.all (fun x => decide (x ∈ A)) = true
    · have hIJ : (mergeSorted I J).all (fun x => decide (x ∈ A)) = true := by
        rw [List.all_eq_true]; intro x hx
        rcases (mem_mergeSorted I J x).mp hx with h1 | h2
        · exact List.all_eq_true.mp hI x h1
        · exact List.all_eq_true.mp hJ x h2
      simp [hI, hJ, hIJ]
    · have hIJ : ¬ ((mergeSorted I J).all (fun x => decide (x ∈ A)) = true) := by
        intro hall; apply hJ; rw [List.all_eq_true]; intro x hx
        exact List.all_eq_true.mp hall x ((mem_mergeSorted I J x).mpr (Or.inr hx))
      simp [hI, hJ, hIJ]
  · have hIJ : ¬ ((mergeSorted I J).all (fun x => decide (x ∈ A)) = true) := by
      intro hall; apply hI; rw [List.all_eq_true]; intro x hx
      exact List.all_eq_true.mp hall x ((mem_mergeSorted I J x).mpr (Or.inl hx))
    simp [hI, hIJ]

theorem integral_Lt_feasible (k t N : Nat) (A : List Nat)
    (hfree : ¬ ContainsKAP k A) :
    FeasibleLt k t N 1 (indMoment A) ∧ (∀ S, 0 ≤ indMoment A S) := by
  refine ⟨⟨Nat.zero_lt_one, rfl, ?_, ?_⟩, fun S => by unfold indMoment; split <;> omega⟩
  · intro S _ _ _ hkap
    unfold indMoment
    by_cases hall : S.all (fun x => decide (x ∈ A)) = true
    · exfalso; apply hfree
      obtain ⟨a, d, hd, hmem⟩ := hkap
      exact ⟨a, d, hd, fun i hi => of_decide_eq_true (List.all_eq_true.mp hall (a + i * d) (hmem i hi))⟩
    · simp [hall]
  · intro v; unfold quadLt
    have hfactor :
        sumList (subsetsUpTo N t) (fun I =>
          sumList (subsetsUpTo N t) (fun J => v I * v J * indMoment A (mergeSorted I J))) =
        (sumList (subsetsUpTo N t) (fun I => v I * indMoment A I)) *
        (sumList (subsetsUpTo N t) (fun I => v I * indMoment A I)) := by
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      rw [indMoment_merge]; ac_rfl
    rw [hfactor]; exact sq_nonneg _

theorem tamper_k_ap_rejected {k t N : Nat} (A : List Nat)
    (hsort : IsStrictlySorted A) (hlen : A.length ≤ 2 * t) (hlt : ∀ x ∈ A, x < N)
    (hkap : ContainsKAP k A) :
    ¬ FeasibleLt k t N 1 (indMoment A) := by
  intro hf
  have hz := hf.ap_zero A hsort hlen hlt hkap
  unfold indMoment at hz
  have hall : A.all (fun x => decide (x ∈ A)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true hx)
  simp [hall] at hz

/-! ## Section 4. Exact Integer Bernoulli Expectation & Orthogonal Lower Bound -/

def bernExpect (a b : Int) : Nat → ((Nat → Bool) → Int) → Int
  | 0, F => F (fun _ => false)
  | n + 1, F =>
    (b - a) * bernExpect a b n (fun x => F (fun i => if i = n then false else x i)) +
    a * bernExpect a b n (fun x => F (fun i => if i = n then true else x i))

theorem bernExpect_zero_fn (a b : Int) (N : Nat) : bernExpect a b N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ m ih => simp [bernExpect, ih]

theorem bernExpect_congr (a b : Int) (N : Nat) {F G : (Nat → Bool) → Int}
    (h : ∀ x, F x = G x) : bernExpect a b N F = bernExpect a b N G := by
  induction N generalizing F G with
  | zero => exact h _
  | succ n ih => simp only [bernExpect]; rw [ih (fun x => h _), ih (fun x => h _)]

theorem bernExpect_add (a b : Int) (N : Nat) (F G : (Nat → Bool) → Int) :
    bernExpect a b N (fun x => F x + G x) = bernExpect a b N F + bernExpect a b N G := by
  induction N generalizing F G with
  | zero => rfl
  | succ n ih => simp only [bernExpect]; rw [ih, ih, Int.mul_add, Int.mul_add]; omega

theorem bernExpect_sub (a b : Int) (N : Nat) (F G : (Nat → Bool) → Int) :
    bernExpect a b N (fun x => F x - G x) = bernExpect a b N F - bernExpect a b N G := by
  induction N generalizing F G with
  | zero => rfl
  | succ n ih => simp only [bernExpect]; rw [ih, ih, Int.mul_sub, Int.mul_sub]; omega

theorem bernExpect_mul_const (a b c : Int) (N : Nat) (F : (Nat → Bool) → Int) :
    bernExpect a b N (fun x => c * F x) = c * bernExpect a b N F := by
  induction N generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [bernExpect]; rw [ih, ih, Int.mul_add]
    have h1 : (b - a) * (c * bernExpect a b n (fun x => F (fun i => if i = n then false else x i))) =
        c * ((b - a) * bernExpect a b n (fun x => F (fun i => if i = n then false else x i))) := by ac_rfl
    have h2 : a * (c * bernExpect a b n (fun x => F (fun i => if i = n then true else x i))) =
        c * (a * bernExpect a b n (fun x => F (fun i => if i = n then true else x i))) := by ac_rfl
    rw [h1, h2]

theorem bernExpect_sumList {α : Type} (a b : Int) (N : Nat) (L : List α)
    (F : α → (Nat → Bool) → Int) :
    bernExpect a b N (fun x => sumList L (fun u => F u x)) =
    sumList L (fun u => bernExpect a b N (F u)) := by
  induction L with
  | nil => exact bernExpect_zero_fn a b N
  | cons u us ih =>
    rw [bernExpect_congr a b N (fun x => sumList_cons u us (fun y => F y x)),
      bernExpect_add, ih, sumList_cons]

theorem bernExpect_nonneg {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (N : Nat)
    {F : (Nat → Bool) → Int} (hF : ∀ x, 0 ≤ F x) : 0 ≤ bernExpect a b N F := by
  induction N generalizing F with
  | zero => exact hF _
  | succ n ih =>
    simp only [bernExpect]
    have h1 : 0 ≤ bernExpect a b n (fun x => F (fun i => if i = n then false else x i)) :=
      ih (fun x => hF (fun i => if i = n then false else x i))
    have h2 : 0 ≤ bernExpect a b n (fun x => F (fun i => if i = n then true else x i)) :=
      ih (fun x => hF (fun i => if i = n then true else x i))
    have hm1 := Int.mul_nonneg (by omega : 0 ≤ b - a) h1
    have hm2 := Int.mul_nonneg ha h2
    omega

def monom (S : List Nat) (x : Nat → Bool) : Int :=
  S.foldl (fun acc i => if x i then acc else 0) 1

private theorem monom_foldl_mul (S : List Nat) (x : Nat → Bool) (init : Int) :
    S.foldl (fun acc i => if x i then acc else 0) init = init * monom S x := by
  induction S generalizing init with
  | nil => simp [monom]
  | cons i xs ih =>
    simp only [List.foldl_cons, monom]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih 0]; simp
    · simp only [↓reduceIte]; rw [ih init, ih 1]; simp

theorem monom_nil (x : Nat → Bool) : monom [] x = 1 := rfl

theorem monom_cons (i : Nat) (xs : List Nat) (x : Nat → Bool) :
    monom (i :: xs) x = (if x i then 1 else 0) * monom xs x := by
  simp only [monom, List.foldl_cons]
  cases hxi : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul]; rw [monom_foldl_mul]; simp
  · simp only [↓reduceIte, Int.one_mul]

theorem monom_eq_ite (S : List Nat) (x : Nat → Bool) :
    monom S x = if S.all (fun i => x i) then 1 else 0 := by
  induction S with
  | nil => rfl
  | cons i xs ih => rw [monom_cons, ih, List.all_cons]; cases x i <;> simp

theorem monom_merge (I J : List Nat) (x : Nat → Bool) :
    monom (mergeSorted I J) x = monom I x * monom J x := by
  rw [monom_eq_ite, monom_eq_ite, monom_eq_ite]
  by_cases hI : I.all (fun i => x i) = true
  · by_cases hJ : J.all (fun i => x i) = true
    · have hIJ : (mergeSorted I J).all (fun i => x i) = true := by
        rw [List.all_eq_true]; intro z hz
        rcases (mem_mergeSorted I J z).mp hz with h1 | h2
        · exact List.all_eq_true.mp hI z h1
        · exact List.all_eq_true.mp hJ z h2
      simp [hI, hJ, hIJ]
    · have hIJ : ¬ ((mergeSorted I J).all (fun i => x i) = true) := by
        intro hall; apply hJ; rw [List.all_eq_true]; intro z hz
        exact List.all_eq_true.mp hall z ((mem_mergeSorted I J z).mpr (Or.inr hz))
      simp [hI, hJ, hIJ]
  · have hIJ : ¬ ((mergeSorted I J).all (fun i => x i) = true) := by
      intro hall; apply hI; rw [List.all_eq_true]; intro z hz
      exact List.all_eq_true.mp hall z ((mem_mergeSorted I J z).mpr (Or.inl hz))
    simp [hI, hIJ]

def orthPoly (a b : Int) (S : List Nat) (x : Nat → Bool) : Int :=
  S.foldl (fun acc i => acc * (if x i then b - a else -a)) 1

private theorem orthPoly_foldl_mul (a b : Int) (S : List Nat) (x : Nat → Bool) (init : Int) :
    S.foldl (fun acc i => acc * (if x i then b - a else -a)) init = init * orthPoly a b S x := by
  induction S generalizing init with
  | nil => simp [orthPoly]
  | cons i xs ih =>
    simp only [List.foldl_cons, orthPoly]
    rw [ih, ih, Int.one_mul, Int.mul_assoc]

theorem orthPoly_nil (a b : Int) (x : Nat → Bool) : orthPoly a b [] x = 1 := rfl

theorem orthPoly_cons (a b : Int) (i : Nat) (xs : List Nat) (x : Nat → Bool) :
    orthPoly a b (i :: xs) x = (if x i then b - a else -a) * orthPoly a b xs x := by
  simp only [orthPoly, List.foldl_cons, Int.one_mul]
  exact orthPoly_foldl_mul a b xs x _

theorem orthPoly_append (a b : Int) (L₁ L₂ : List Nat) (x : Nat → Bool) :
    orthPoly a b (L₁ ++ L₂) x = orthPoly a b L₁ x * orthPoly a b L₂ x := by
  induction L₁ with
  | nil => simp [orthPoly_nil]
  | cons i xs ih => rw [List.cons_append, orthPoly_cons, orthPoly_cons, ih, Int.mul_assoc]

theorem monom_append (L₁ L₂ : List Nat) (x : Nat → Bool) :
    monom (L₁ ++ L₂) x = monom L₁ x * monom L₂ x := by
  induction L₁ with
  | nil => simp [monom_nil]
  | cons i xs ih => rw [List.cons_append, monom_cons, monom_cons, ih, Int.mul_assoc]

private theorem monom_update_not_mem {S : List Nat} {n : Nat} (hn : n ∉ S) (x : Nat → Bool) (v : Bool) :
    monom S (fun i => if i = n then v else x i) = monom S x := by
  induction S with
  | nil => rfl
  | cons u xs ih =>
    have hne : u ≠ n := fun h => hn (h ▸ List.mem_cons_self ..)
    have hxs : n ∉ xs := fun h => hn (List.mem_cons_of_mem u h)
    rw [monom_cons, monom_cons, ih hxs]; simp [hne]

private theorem orthPoly_update_not_mem (a b : Int) {S : List Nat} {n : Nat}
    (hn : n ∉ S) (x : Nat → Bool) (v : Bool) :
    orthPoly a b S (fun i => if i = n then v else x i) = orthPoly a b S x := by
  induction S with
  | nil => rfl
  | cons u xs ih =>
    have hne : u ≠ n := fun h => hn (h ▸ List.mem_cons_self ..)
    have hxs : n ∉ xs := fun h => hn (List.mem_cons_of_mem u h)
    rw [orthPoly_cons, orthPoly_cons, ih hxs]; simp [hne]

private theorem split_nodup_mem {L : List Nat} (hnod : L.Nodup) {n : Nat} (hm : n ∈ L) :
    ∃ L₁ L₂ : List Nat, L = L₁ ++ n :: L₂ ∧ n ∉ L₁ ∧ n ∉ L₂ ∧ (L₁ ++ L₂).Nodup := by
  induction L with
  | nil => cases hm
  | cons u xs ih =>
    have ⟨hunot, hxs⟩ := List.nodup_cons.mp hnod
    cases hm with
    | head => exact ⟨[], xs, rfl, by simp, hunot, hxs⟩
    | tail _ hmx =>
      obtain ⟨L₁, L₂, hL, h1, h2, hnd⟩ := ih hxs hmx
      have hne : u ≠ n := fun h => hunot (h ▸ hmx)
      refine ⟨u :: L₁, L₂, by rw [hL]; rfl, ?_, h2, ?_⟩
      · intro h; cases h with | head => exact hne rfl | tail _ hm1 => exact h1 hm1
      · refine List.nodup_cons.mpr ⟨?_, hnd⟩
        intro hm12; apply hunot; rw [hL]
        rcases List.mem_append.mp hm12 with h1' | h2'
        · exact List.mem_append_left _ h1'
        · exact List.mem_append_right _ (List.mem_cons_of_mem n h2')

theorem bernExpect_monom (a b : Int) (N : Nat) :
    ∀ S : List Nat, S.Nodup → (∀ x ∈ S, x < N) →
      bernExpect a b N (monom S) = a ^ S.length * b ^ (N - S.length) := by
  induction N with
  | zero =>
    intro S _ hlt
    cases S with
    | nil => simp [bernExpect, monom_nil]
    | cons u _ => have := hlt u (List.mem_cons_self ..); omega
  | succ n ih =>
    intro S hnod hlt
    simp only [bernExpect]
    by_cases hn : n ∈ S
    · obtain ⟨L₁, L₂, hS, hn1, hn2, hnd⟩ := split_nodup_mem hnod hn
      have hsub_lt : ∀ x ∈ L₁ ++ L₂, x < n := by
        intro x hx
        have hxS : x ∈ S := by
          rw [hS]; rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
        have hne : x ≠ n := by
          intro heq; subst heq; rcases List.mem_append.mp hx with h1 | h2
          · exact hn1 h1
          · exact hn2 h2
        have := hlt x hxS; omega
      have hF : ∀ x : Nat → Bool, monom S (fun i => if i = n then false else x i) = 0 := by
        intro x; rw [hS, monom_append, monom_cons]; simp
      have hT : ∀ x : Nat → Bool, monom S (fun i => if i = n then true else x i) = monom (L₁ ++ L₂) x := by
        intro x
        rw [hS, monom_append, monom_cons, monom_append]
        simp only [↓reduceIte, Int.one_mul]
        rw [monom_update_not_mem hn1, monom_update_not_mem hn2]
      rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, bernExpect_zero_fn,
        Int.mul_zero, Int.zero_add, ih (L₁ ++ L₂) hnd hsub_lt]
      have hlen : S.length = (L₁ ++ L₂).length + 1 := by
        rw [hS, List.length_append, List.length_cons, List.length_append]; omega
      have hsub_eq : n + 1 - S.length = n - (L₁ ++ L₂).length := by omega
      rw [hsub_eq, hlen, Int.pow_succ]; ac_rfl
    · have hsub_lt : ∀ x ∈ S, x < n := by
        intro x hx; have hne : x ≠ n := fun h => hn (h ▸ hx); have := hlt x hx; omega
      have hF : ∀ x : Nat → Bool, monom S (fun i => if i = n then false else x i) = monom S x :=
        fun x => monom_update_not_mem hn x false
      have hT : ∀ x : Nat → Bool, monom S (fun i => if i = n then true else x i) = monom S x :=
        fun x => monom_update_not_mem hn x true
      rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, ih S hnod hsub_lt]
      have hlen_le : S.length ≤ n := by
        have := nodup_length_le_of_subset S (List.range n) hnod
          (fun x hx => List.mem_range.mpr (hsub_lt x hx))
        rwa [List.length_range] at this
      have hsub_eq : n + 1 - S.length = (n - S.length) + 1 := by omega
      rw [hsub_eq, Int.pow_succ]
      have hba : (b - a) + a = b := by omega
      calc (b - a) * (a ^ S.length * b ^ (n - S.length)) + a * (a ^ S.length * b ^ (n - S.length))
          = ((b - a) + a) * (a ^ S.length * b ^ (n - S.length)) := (Int.add_mul ..).symm
        _ = b * (a ^ S.length * b ^ (n - S.length)) := by rw [hba]
        _ = a ^ S.length * (b ^ (n - S.length) * b) := by ac_rfl

theorem bernExpect_orthPoly_mul_monom_zero (a b : Int) (N : Nat) :
    ∀ I S : List Nat, I.Nodup → S.Nodup →
      (∀ x ∈ I, x < N) → (∀ x ∈ S, x < N) → (∃ u, u ∈ I ∧ u ∉ S) →
      bernExpect a b N (fun x => orthPoly a b I x * monom S x) = 0 := by
  induction N with
  | zero => intro I _ _ _ hI _ ⟨u, hu, _⟩; have := hI u hu; omega
  | succ n ih =>
    intro I S hInod hSnod hIlt hSlt ⟨u, huI, huS⟩
    simp only [bernExpect]
    by_cases hnI : n ∈ I
    · obtain ⟨I₁, I₂, hIeq, hnI1, hnI2, hInd⟩ := split_nodup_mem hInod hnI
      have hIsub_lt : ∀ x ∈ I₁ ++ I₂, x < n := by
        intro x hx
        have hxI : x ∈ I := by
          rw [hIeq]; rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
        have hne : x ≠ n := by
          intro heq; subst heq; rcases List.mem_append.mp hx with h1 | h2
          · exact hnI1 h1
          · exact hnI2 h2
        have := hIlt x hxI; omega
      by_cases hnS : n ∈ S
      · obtain ⟨S₁, S₂, hSeq, hnS1, hnS2, hSnd⟩ := split_nodup_mem hSnod hnS
        have hSsub_lt : ∀ x ∈ S₁ ++ S₂, x < n := by
          intro x hx
          have hxS : x ∈ S := by
            rw [hSeq]; rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
          have hne : x ≠ n := by
            intro heq; subst heq; rcases List.mem_append.mp hx with h1 | h2
            · exact hnS1 h1
            · exact hnS2 h2
          have := hSlt x hxS; omega
        have hun : u ≠ n := fun h => huS (h ▸ hnS)
        have huI' : u ∈ I₁ ++ I₂ := by
          rw [hIeq] at huI
          rcases List.mem_append.mp huI with h1 | h2
          · exact List.mem_append_left _ h1
          · cases h2 with
            | head => exact absurd rfl hun
            | tail _ h2' => exact List.mem_append_right _ h2'
        have huS' : u ∉ S₁ ++ S₂ := by
          intro hm; apply huS; rw [hSeq]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            monom S (fun i => if i = n then false else x i) = 0 := by
          intro x; rw [hSeq, monom_append, monom_cons]; simp
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            monom S (fun i => if i = n then true else x i) =
            (b - a) * (orthPoly a b (I₁ ++ I₂) x * monom (S₁ ++ S₂) x) := by
          intro x
          rw [hIeq, hSeq, orthPoly_append, orthPoly_cons, monom_append, monom_cons,
            orthPoly_append, monom_append]
          simp only [↓reduceIte, Int.one_mul]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnI2,
            monom_update_not_mem hnS1, monom_update_not_mem hnS2]
          ac_rfl
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, bernExpect_zero_fn,
          bernExpect_mul_const, ih (I₁ ++ I₂) (S₁ ++ S₂) hInd hSnd hIsub_lt hSsub_lt ⟨u, huI', huS'⟩]
        simp
      · have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            monom S (fun i => if i = n then false else x i) =
            (-a) * (orthPoly a b (I₁ ++ I₂) x * monom S x) := by
          intro x
          rw [hIeq, orthPoly_append, orthPoly_cons, orthPoly_append]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnI2,
            monom_update_not_mem hnS]; ac_rfl
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            monom S (fun i => if i = n then true else x i) =
            (b - a) * (orthPoly a b (I₁ ++ I₂) x * monom S x) := by
          intro x
          rw [hIeq, orthPoly_append, orthPoly_cons, orthPoly_append]
          simp only [↓reduceIte]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnI2,
            monom_update_not_mem hnS]; ac_rfl
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT,
          bernExpect_mul_const, bernExpect_mul_const]
        let E := bernExpect a b n (fun x => orthPoly a b (I₁ ++ I₂) x * monom S x)
        change (b - a) * ((-a) * E) + a * ((b - a) * E) = 0
        have h1 : (b - a) * ((-a) * E) = -((b - a) * (a * E)) := by rw [Int.neg_mul, Int.mul_neg]
        have h2 : a * ((b - a) * E) = (b - a) * (a * E) := by ac_rfl
        rw [h1, h2]; omega
    · have hIsub_lt : ∀ x ∈ I, x < n := by
        intro x hx; have hne : x ≠ n := fun h => hnI (h ▸ hx); have := hIlt x hx; omega
      by_cases hnS : n ∈ S
      · obtain ⟨S₁, S₂, hSeq, hnS1, hnS2, hSnd⟩ := split_nodup_mem hSnod hnS
        have hSsub_lt : ∀ x ∈ S₁ ++ S₂, x < n := by
          intro x hx
          have hxS : x ∈ S := by
            rw [hSeq]; rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
          have hne : x ≠ n := by
            intro heq; subst heq; rcases List.mem_append.mp hx with h1 | h2
            · exact hnS1 h1
            · exact hnS2 h2
          have := hSlt x hxS; omega
        have huS' : u ∉ S₁ ++ S₂ := by
          intro hm; apply huS; rw [hSeq]
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            monom S (fun i => if i = n then false else x i) = 0 := by
          intro x; rw [hSeq, monom_append, monom_cons]; simp
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            monom S (fun i => if i = n then true else x i) =
            orthPoly a b I x * monom (S₁ ++ S₂) x := by
          intro x
          rw [hSeq, monom_append, monom_cons, monom_append]
          simp only [↓reduceIte, Int.one_mul]
          rw [orthPoly_update_not_mem a b hnI, monom_update_not_mem hnS1, monom_update_not_mem hnS2]
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, bernExpect_zero_fn,
          ih I (S₁ ++ S₂) hInod hSnd hIsub_lt hSsub_lt ⟨u, huI, huS'⟩]
        simp
      · have hSsub_lt : ∀ x ∈ S, x < n := by
          intro x hx; have hne : x ≠ n := fun h => hnS (h ▸ hx); have := hSlt x hx; omega
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            monom S (fun i => if i = n then false else x i) = orthPoly a b I x * monom S x := by
          intro x; rw [orthPoly_update_not_mem a b hnI, monom_update_not_mem hnS]
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            monom S (fun i => if i = n then true else x i) = orthPoly a b I x * monom S x := by
          intro x; rw [orthPoly_update_not_mem a b hnI, monom_update_not_mem hnS]
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT,
          ih I S hInod hSnod hIsub_lt hSsub_lt ⟨u, huI, huS⟩]
        simp

private theorem sorted_split_last {L : List Nat} {n : Nat}
    (hLs : IsStrictlySorted L) (hLlt : ∀ x ∈ L, x < n + 1) (hn : n ∈ L) :
    ∃ L₁ : List Nat, L = L₁ ++ [n] ∧ n ∉ L₁ ∧ IsStrictlySorted L₁ ∧ ∀ x ∈ L₁, x < n := by
  obtain ⟨L₁, L₂, hLeq, hn1, _, _⟩ := split_nodup_mem hLs.nodup hn
  have hL2nil : L₂ = [] := by
    cases h2 : L₂ with
    | nil => rfl
    | cons w ws =>
      have hmem : w ∈ L := by rw [hLeq, h2]; simp
      have hltw := hLlt w hmem
      have hbef : ∀ (A B : List Nat), IsStrictlySorted (A ++ n :: w :: B) → n < w := by
        intro A B hAB
        induction A with | nil => exact hAB.1 | cons u us ihA => exact ihA hAB.tail
      have := hbef L₁ ws (by rw [← h2, ← hLeq]; exact hLs)
      omega
  subst hL2nil
  have hL1s : IsStrictlySorted L₁ := by
    have hgo : ∀ (A : List Nat), IsStrictlySorted (A ++ [n]) → IsStrictlySorted A := by
      intro A; induction A with
      | nil => intro _; trivial
      | cons u us ihA =>
        intro h; cases us with | nil => trivial | cons v vs => exact ⟨h.1, ihA h.2⟩
    exact hgo L₁ (hLeq ▸ hLs)
  have hL1lt : ∀ x ∈ L₁, x < n := by
    intro x hx
    have hxL : x ∈ L := by rw [hLeq]; exact List.mem_append_left _ hx
    have hne : x ≠ n := fun h => hn1 (h ▸ hx)
    have := hLlt x hxL; omega
  exact ⟨L₁, hLeq, hn1, hL1s, hL1lt⟩

theorem bernExpect_orthPoly_pair (a b : Int) (N : Nat) :
    ∀ I J : List Nat, IsStrictlySorted I → IsStrictlySorted J →
      (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) →
      bernExpect a b N (fun x => orthPoly a b I x * orthPoly a b J x) =
        if I = J then (a * (b - a)) ^ I.length * b ^ N else 0 := by
  induction N with
  | zero =>
    intro I J _ _ hI hJ
    cases I with
    | nil =>
      cases J with
      | nil => simp [bernExpect, orthPoly_nil]
      | cons u _ => have := hJ u (List.mem_cons_self ..); omega
    | cons u _ => have := hI u (List.mem_cons_self ..); omega
  | succ n ih =>
    intro I J hIs hJs hIlt hJlt
    simp only [bernExpect]
    by_cases hnI : n ∈ I
    · obtain ⟨I₁, hIeq, hnI1, hI1s, hIsub_lt⟩ := sorted_split_last hIs hIlt hnI
      by_cases hnJ : n ∈ J
      · obtain ⟨J₁, hJeq, hnJ1, hJ1s, hJsub_lt⟩ := sorted_split_last hJs hJlt hnJ
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            orthPoly a b J (fun i => if i = n then false else x i) =
            ((-a) * (-a)) * (orthPoly a b I₁ x * orthPoly a b J₁ x) := by
          intro x
          rw [hIeq, hJeq, orthPoly_append, orthPoly_cons, orthPoly_nil,
            orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnJ1]; ac_rfl
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            orthPoly a b J (fun i => if i = n then true else x i) =
            ((b - a) * (b - a)) * (orthPoly a b I₁ x * orthPoly a b J₁ x) := by
          intro x
          rw [hIeq, hJeq, orthPoly_append, orthPoly_cons, orthPoly_nil,
            orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnJ1]; ac_rfl
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT,
          bernExpect_mul_const, bernExpect_mul_const, ih I₁ J₁ hI1s hJ1s hIsub_lt hJsub_lt]
        by_cases heq1 : I₁ = J₁
        · subst heq1
          have heqIJ : I = J := by rw [hIeq, hJeq]
          simp only [↓reduceIte, heqIJ]
          have hlen : I.length = I₁.length + 1 := by rw [hIeq, List.length_append]; rfl
          rw [← heqIJ, hlen, Int.pow_succ, Int.pow_succ]
          have halg : ∀ X : Int,
              (b - a) * ((-a) * (-a) * X) + a * ((b - a) * (b - a) * X) =
              a * (b - a) * b * X := by
            intro X; rw [Int.neg_mul_neg]
            have h1 : (b - a) * (a * a * X) = ((b - a) * a * a) * X := by ac_rfl
            have h2 : a * ((b - a) * (b - a) * X) = ((b - a) * a * (b - a)) * X := by ac_rfl
            have h3 : (b - a) * a * a + (b - a) * a * (b - a) = (b - a) * a * b := by
              rw [← Int.mul_add]; congr 1; omega
            rw [h1, h2, ← Int.add_mul, h3]; ac_rfl
          rw [halg]; ac_rfl
        · have hneIJ : I ≠ J := fun h => heq1 (List.append_inj_left' (hIeq.symm.trans (h.trans hJeq)) rfl)
          simp [heq1, hneIJ]
      · have hneIJ : I ≠ J := fun h => hnJ (h ▸ hnI)
        simp only [hneIJ, ↓reduceIte]
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            orthPoly a b J (fun i => if i = n then false else x i) =
            (-a) * (orthPoly a b I₁ x * orthPoly a b J x) := by
          intro x
          rw [hIeq, orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnJ]; ac_rfl
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            orthPoly a b J (fun i => if i = n then true else x i) =
            (b - a) * (orthPoly a b I₁ x * orthPoly a b J x) := by
          intro x
          rw [hIeq, orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI1, orthPoly_update_not_mem a b hnJ]; ac_rfl
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT,
          bernExpect_mul_const, bernExpect_mul_const]
        let E := bernExpect a b n (fun x => orthPoly a b I₁ x * orthPoly a b J x)
        change (b - a) * ((-a) * E) + a * ((b - a) * E) = 0
        have h1 : (b - a) * ((-a) * E) = -((b - a) * (a * E)) := by rw [Int.neg_mul, Int.mul_neg]
        have h2 : a * ((b - a) * E) = (b - a) * (a * E) := by ac_rfl
        rw [h1, h2]; omega
    · have hIsub_lt : ∀ x ∈ I, x < n := by
        intro x hx; have hne : x ≠ n := fun h => hnI (h ▸ hx); have := hIlt x hx; omega
      by_cases hnJ : n ∈ J
      · have hneIJ : I ≠ J := fun h => hnI (h.symm ▸ hnJ)
        simp only [hneIJ, ↓reduceIte]
        obtain ⟨J₁, hJeq, hnJ1, _, _⟩ := sorted_split_last hJs hJlt hnJ
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            orthPoly a b J (fun i => if i = n then false else x i) =
            (-a) * (orthPoly a b I x * orthPoly a b J₁ x) := by
          intro x
          rw [hJeq, orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI, orthPoly_update_not_mem a b hnJ1]; ac_rfl
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            orthPoly a b J (fun i => if i = n then true else x i) =
            (b - a) * (orthPoly a b I x * orthPoly a b J₁ x) := by
          intro x
          rw [hJeq, orthPoly_append, orthPoly_cons, orthPoly_nil]
          simp only [↓reduceIte, Int.mul_one]
          rw [orthPoly_update_not_mem a b hnI, orthPoly_update_not_mem a b hnJ1]; ac_rfl
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT,
          bernExpect_mul_const, bernExpect_mul_const]
        let E := bernExpect a b n (fun x => orthPoly a b I x * orthPoly a b J₁ x)
        change (b - a) * ((-a) * E) + a * ((b - a) * E) = 0
        have h1 : (b - a) * ((-a) * E) = -((b - a) * (a * E)) := by rw [Int.neg_mul, Int.mul_neg]
        have h2 : a * ((b - a) * E) = (b - a) * (a * E) := by ac_rfl
        rw [h1, h2]; omega
      · have hJsub_lt : ∀ x ∈ J, x < n := by
          intro x hx; have hne : x ≠ n := fun h => hnJ (h ▸ hx); have := hJlt x hx; omega
        have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
            orthPoly a b J (fun i => if i = n then false else x i) = orthPoly a b I x * orthPoly a b J x := by
          intro x; rw [orthPoly_update_not_mem a b hnI, orthPoly_update_not_mem a b hnJ]
        have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
            orthPoly a b J (fun i => if i = n then true else x i) = orthPoly a b I x * orthPoly a b J x := by
          intro x; rw [orthPoly_update_not_mem a b hnI, orthPoly_update_not_mem a b hnJ]
        rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, ih I J hIs hJs hIsub_lt hJsub_lt]
        by_cases heq : I = J
        · simp only [heq, ↓reduceIte]; rw [Int.pow_succ]
          have hba : (b - a) + a = b := by omega
          calc (b - a) * ((a * (b - a)) ^ J.length * b ^ n) + a * ((a * (b - a)) ^ J.length * b ^ n)
              = ((b - a) + a) * ((a * (b - a)) ^ J.length * b ^ n) := (Int.add_mul ..).symm
            _ = b * ((a * (b - a)) ^ J.length * b ^ n) := by rw [hba]
            _ = (a * (b - a)) ^ J.length * (b ^ n * b) := by ac_rfl
        · simp [heq]

theorem bernExpect_orthPoly_mul_monom_self (a b : Int) (N : Nat) :
    ∀ I : List Nat, I.Nodup → (∀ x ∈ I, x < N) →
      bernExpect a b N (fun x => orthPoly a b I x * monom I x) =
        (a * (b - a)) ^ I.length * b ^ (N - I.length) := by
  induction N with
  | zero =>
    intro I _ hI
    cases I with
    | nil => simp [bernExpect, orthPoly_nil, monom_nil]
    | cons u _ => have := hI u (List.mem_cons_self ..); omega
  | succ n ih =>
    intro I hnod hlt
    simp only [bernExpect]
    by_cases hn : n ∈ I
    · obtain ⟨I₁, I₂, hIeq, hn1, hn2, hnd⟩ := split_nodup_mem hnod hn
      have hsub_lt : ∀ x ∈ I₁ ++ I₂, x < n := by
        intro x hx
        have hxI : x ∈ I := by
          rw [hIeq]; rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem n h2)
        have hne : x ≠ n := by
          intro heq; subst heq; rcases List.mem_append.mp hx with h1 | h2
          · exact hn1 h1
          · exact hn2 h2
        have := hlt x hxI; omega
      have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
          monom I (fun i => if i = n then false else x i) = 0 := by
        intro x; rw [hIeq, monom_append, monom_cons]; simp
      have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
          monom I (fun i => if i = n then true else x i) =
          (b - a) * (orthPoly a b (I₁ ++ I₂) x * monom (I₁ ++ I₂) x) := by
        intro x
        rw [hIeq, orthPoly_append, orthPoly_cons, monom_append, monom_cons,
          orthPoly_append, monom_append]
        simp only [↓reduceIte, Int.one_mul]
        rw [orthPoly_update_not_mem a b hn1, orthPoly_update_not_mem a b hn2,
          monom_update_not_mem hn1, monom_update_not_mem hn2]; ac_rfl
      rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, bernExpect_zero_fn,
        bernExpect_mul_const, Int.mul_zero, Int.zero_add, ih (I₁ ++ I₂) hnd hsub_lt]
      have hlen : I.length = (I₁ ++ I₂).length + 1 := by
        rw [hIeq, List.length_append, List.length_cons, List.length_append]; omega
      have hsub : n + 1 - I.length = n - (I₁ ++ I₂).length := by omega
      rw [hsub, hlen, Int.pow_succ]; ac_rfl
    · have hsub_lt : ∀ x ∈ I, x < n := by
        intro x hx; have hne : x ≠ n := fun h => hn (h ▸ hx); have := hlt x hx; omega
      have hF : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then false else x i) *
          monom I (fun i => if i = n then false else x i) = orthPoly a b I x * monom I x := by
        intro x; rw [orthPoly_update_not_mem a b hn, monom_update_not_mem hn]
      have hT : ∀ x : Nat → Bool, orthPoly a b I (fun i => if i = n then true else x i) *
          monom I (fun i => if i = n then true else x i) = orthPoly a b I x * monom I x := by
        intro x; rw [orthPoly_update_not_mem a b hn, monom_update_not_mem hn]
      rw [bernExpect_congr a b n hF, bernExpect_congr a b n hT, ih I hnod hsub_lt]
      have hlen_le : I.length ≤ n := by
        have := nodup_length_le_of_subset I (List.range n) hnod
          (fun x hx => List.mem_range.mpr (hsub_lt x hx))
        rwa [List.length_range] at this
      have hsub : n + 1 - I.length = (n - I.length) + 1 := by omega
      rw [hsub, Int.pow_succ]
      have hba : (b - a) + a = b := by omega
      calc (b - a) * ((a * (b - a)) ^ I.length * b ^ (n - I.length)) +
            a * ((a * (b - a)) ^ I.length * b ^ (n - I.length))
          = ((b - a) + a) * ((a * (b - a)) ^ I.length * b ^ (n - I.length)) := (Int.add_mul ..).symm
        _ = b * ((a * (b - a)) ^ I.length * b ^ (n - I.length)) := by rw [hba]
        _ = (a * (b - a)) ^ I.length * (b ^ (n - I.length) * b) := by ac_rfl

def muBern (a b : Int) (t : Nat) (S : List Nat) : Int :=
  a ^ S.length * b ^ (2 * t - S.length)

private theorem exists_not_mem_of_lt_or_ne {I J : List Nat}
    (hIs : IsStrictlySorted I) (hJs : IsStrictlySorted J)
    (hcase : J.length < I.length ∨ (J.length = I.length ∧ I ≠ J)) :
    ∃ u, u ∈ I ∧ u ∉ J := by
  by_cases hall : ∀ x, x ∈ I → x ∈ J
  · exfalso
    rcases hcase with hlt | ⟨heq, hne⟩
    · have := nodup_length_le_of_subset I J hIs.nodup hall; omega
    · have hiff : ∀ x, x ∈ I ↔ x ∈ J := by
        intro x; constructor
        · exact hall x
        · intro hxJ
          by_cases hxI : x ∈ I
          · exact hxI
          · exfalso
            have hsub' : ∀ y, y ∈ I → y ∈ J.erase x := by
              intro y hy
              have hyne : y ≠ x := fun h => hxI (h ▸ hy)
              exact (List.mem_erase_of_ne hyne).mpr (hall y hy)
            have h1 := nodup_length_le_of_subset I (J.erase x) hIs.nodup hsub'
            have h2 := List.length_erase_of_mem hxJ
            have h3 := List.length_pos_of_mem hxJ; omega
      exact hne (IsStrictlySorted.eq_of_mem_iff hIs hJs hiff)
  · have hfind : ∀ L : List Nat, (¬ ∀ x, x ∈ L → x ∈ J) → ∃ u, u ∈ L ∧ u ∉ J := by
      intro L hnot
      induction L with
      | nil => exact absurd (fun _ h => nomatch h) hnot
      | cons a xs ih =>
        by_cases ha : a ∈ J
        · have hnot' : ¬ ∀ x, x ∈ xs → x ∈ J := by
            intro hxs; apply hnot; intro x hx
            cases hx with | head => exact ha | tail _ hm => exact hxs x hm
          obtain ⟨u, hu1, hu2⟩ := ih hnot'
          exact ⟨u, List.mem_cons_of_mem a hu1, hu2⟩
        · exact ⟨a, List.mem_cons_self .., ha⟩
    exact hfind I hall

theorem bern_quad_lower {a b : Int} (ha : 0 ≤ a) (hab : a < b) (N t : Nat)
    (v : List Nat → Int) :
    sumList (subsetsOfSize N t) (fun I => (a * (b - a)) ^ t * (v I * v I)) ≤
    quadLt N t (muBern a b t) v := by
  have hbN_pos : 0 < b ^ N := int_pow_pos (by omega) N
  apply Int.le_of_mul_le_mul_left _ hbN_pos
  let F : (Nat → Bool) → Int := fun x =>
    b ^ t * sumList (subsetsUpTo N t) (fun I => v I * monom I x)
  let Z : (Nat → Bool) → Int := fun x =>
    sumList (subsetsOfSize N t) (fun I => v I * orthPoly a b I x)
  have hdiff_nn : 0 ≤ bernExpect a b N (fun x => (F x - Z x) * (F x - Z x)) :=
    bernExpect_nonneg ha (by omega) N (fun x => sq_nonneg _)
  have hexp : bernExpect a b N (fun x => (F x - Z x) * (F x - Z x)) =
      bernExpect a b N (fun x => F x * F x)
      - 2 * bernExpect a b N (fun x => Z x * F x)
      + bernExpect a b N (fun x => Z x * Z x) := by
    have hpt : ∀ x, (F x - Z x) * (F x - Z x) =
        F x * F x - 2 * (Z x * F x) + Z x * Z x := by
      intro x; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (F x) (Z x)]; omega
    rw [bernExpect_congr a b N hpt, bernExpect_add, bernExpect_sub, bernExpect_mul_const]
  have hEZ2 : bernExpect a b N (fun x => Z x * Z x) =
      b ^ N * sumList (subsetsOfSize N t) (fun I => (a * (b - a)) ^ t * (v I * v I)) := by
    have hpt : ∀ x, Z x * Z x = sumList (subsetsOfSize N t) (fun I =>
        sumList (subsetsOfSize N t) (fun J => (v I * v J) * (orthPoly a b I x * orthPoly a b J x))) := by
      intro x; dsimp only [Z]
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _; ac_rfl
    rw [bernExpect_congr a b N hpt, bernExpect_sumList, ← sumList_mul_left]
    apply sumList_congr; intro I hI
    obtain ⟨hIs, hIlen, hIlt⟩ := subsetsOfSize_sorted N t I hI
    rw [bernExpect_sumList]
    have hinner : sumList (subsetsOfSize N t)
        (fun J => bernExpect a b N (fun x => (v I * v J) * (orthPoly a b I x * orthPoly a b J x))) =
        sumList (subsetsOfSize N t)
        (fun J => if J = I then (v I * v J) * ((a * (b - a)) ^ t * b ^ N) else 0) := by
      apply sumList_congr; intro J hJ
      obtain ⟨hJs, _, hJlt⟩ := subsetsOfSize_sorted N t J hJ
      rw [bernExpect_mul_const, bernExpect_orthPoly_pair a b N I J hIs hJs hIlt hJlt]
      by_cases heq : J = I
      · subst heq; simp [hIlen]
      · have hne : I ≠ J := fun h => heq h.symm; simp [heq, hne]
    rw [hinner, sumList_single (subsetsOfSize_nodup N t) hI]; ac_rfl
  have hEZF : bernExpect a b N (fun x => Z x * F x) =
      b ^ N * sumList (subsetsOfSize N t) (fun I => (a * (b - a)) ^ t * (v I * v I)) := by
    have hpt : ∀ x, Z x * F x = sumList (subsetsOfSize N t) (fun I =>
        sumList (subsetsUpTo N t) (fun J => (b ^ t * (v I * v J)) * (orthPoly a b I x * monom J x))) := by
      intro x; dsimp only [Z, F]
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      have hpull : (v I * orthPoly a b I x) * (b ^ t * sumList (subsetsUpTo N t) (fun J => v J * monom J x)) =
          (b ^ t * (v I * orthPoly a b I x)) * sumList (subsetsUpTo N t) (fun J => v J * monom J x) := by ac_rfl
      rw [hpull, ← sumList_mul_left]
      apply sumList_congr; intro J _; ac_rfl
    rw [bernExpect_congr a b N hpt, bernExpect_sumList, ← sumList_mul_left]
    apply sumList_congr; intro I hI
    obtain ⟨hIs, hIlen, hIlt⟩ := subsetsOfSize_sorted N t I hI
    rw [bernExpect_sumList]
    have hI_mem : I ∈ subsetsUpTo N t := (mem_subsetsUpTo_iff N t I).mpr ⟨hIs, by omega, hIlt⟩
    have hinner : sumList (subsetsUpTo N t)
        (fun J => bernExpect a b N (fun x => (b ^ t * (v I * v J)) * (orthPoly a b I x * monom J x))) =
        sumList (subsetsUpTo N t)
        (fun J => if J = I then (b ^ t * (v I * v J)) * ((a * (b - a)) ^ t * b ^ (N - t)) else 0) := by
      apply sumList_congr; intro J hJ
      obtain ⟨hJs, hJlen, hJlt⟩ := (mem_subsetsUpTo_iff N t J).mp hJ
      rw [bernExpect_mul_const]
      by_cases heq : J = I
      · subst heq; simp only [↓reduceIte]
        rw [bernExpect_orthPoly_mul_monom_self a b N J hIs.nodup hIlt, hIlen]
      · simp only [heq, ↓reduceIte]
        have hcase : J.length < I.length ∨ (J.length = I.length ∧ I ≠ J) := by
          by_cases hl : J.length = t
          · right; exact ⟨by omega, fun h => heq h.symm⟩
          · left; omega
        have hex := exists_not_mem_of_lt_or_ne hIs hJs hcase
        rw [bernExpect_orthPoly_mul_monom_zero a b N I J hIs.nodup hJs.nodup hIlt hJlt hex, Int.mul_zero]
    rw [hinner, sumList_single (subsetsUpTo_nodup N t) hI_mem]
    have htN : t ≤ N := by
      have := nodup_length_le_of_subset I (List.range N) hIs.nodup
        (fun x hx => List.mem_range.mpr (hIlt x hx))
      rw [List.length_range, hIlen] at this; exact this
    have hbp : b ^ t * b ^ (N - t) = b ^ N := by rw [← Int.pow_add]; congr 1; omega
    calc (b ^ t * (v I * v I)) * ((a * (b - a)) ^ t * b ^ (N - t))
        = (b ^ t * b ^ (N - t)) * ((a * (b - a)) ^ t * (v I * v I)) := by ac_rfl
      _ = b ^ N * ((a * (b - a)) ^ t * (v I * v I)) := by rw [hbp]
  have hEF2 : bernExpect a b N (fun x => F x * F x) =
      b ^ N * quadLt N t (muBern a b t) v := by
    have hpt : ∀ x, F x * F x = sumList (subsetsUpTo N t) (fun I =>
        sumList (subsetsUpTo N t) (fun J => (b ^ (2 * t) * (v I * v J)) * monom (mergeSorted I J) x)) := by
      intro x; dsimp only [F]
      have h2t : b ^ t * b ^ t = b ^ (2 * t) := by rw [← Int.pow_add]; congr 1; omega
      have h1 : (b ^ t * sumList (subsetsUpTo N t) (fun I => v I * monom I x)) *
          (b ^ t * sumList (subsetsUpTo N t) (fun I => v I * monom I x)) =
          b ^ (2 * t) * (sumList (subsetsUpTo N t) (fun I => v I * monom I x) *
            sumList (subsetsUpTo N t) (fun I => v I * monom I x)) := by rw [← h2t]; ac_rfl
      rw [h1, ← sumList_mul_right, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro J _
      rw [monom_merge]; ac_rfl
    rw [bernExpect_congr a b N hpt, bernExpect_sumList]
    unfold quadLt; rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    obtain ⟨hIs, hIlen, hIlt⟩ := (mem_subsetsUpTo_iff N t I).mp hI
    rw [bernExpect_sumList, ← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨hJs, hJlen, hJlt⟩ := (mem_subsetsUpTo_iff N t J).mp hJ
    rw [bernExpect_mul_const]
    have hMs := mergeSorted_sorted hIs hJs
    have hMlt : ∀ x ∈ mergeSorted I J, x < N := fun x hx => by
      rcases (mem_mergeSorted I J x).mp hx with h1 | h2
      · exact hIlt x h1
      · exact hJlt x h2
    have hMlen2t : (mergeSorted I J).length ≤ 2 * t := by have := mergeSorted_length_le I J; omega
    have hMlenN : (mergeSorted I J).length ≤ N := by
      have := nodup_length_le_of_subset (mergeSorted I J) (List.range N) hMs.nodup
        (fun x hx => List.mem_range.mpr (hMlt x hx))
      rwa [List.length_range] at this
    rw [bernExpect_monom a b N (mergeSorted I J) hMs.nodup hMlt]
    unfold muBern
    let m := (mergeSorted I J).length
    have hbp : b ^ (2 * t) * b ^ (N - m) = b ^ N * b ^ (2 * t - m) := by
      rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
    calc b ^ (2 * t) * (v I * v J) * (a ^ m * b ^ (N - m))
        = (b ^ (2 * t) * b ^ (N - m)) * (v I * v J * a ^ m) := by ac_rfl
      _ = (b ^ N * b ^ (2 * t - m)) * (v I * v J * a ^ m) := by rw [hbp]
      _ = b ^ N * (v I * v J * (a ^ m * b ^ (2 * t - m))) := by ac_rfl
  omega

/-! ## Section 5. Exact Combinatorial Degree Bound (`≤ choose (2*t) t`) for `2t`-APs -/

def isExactAP : List Nat → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    if a < b then
      let d := b - a
      let rec go (prev : Nat) : List Nat → Bool
        | [] => true
        | c :: cs => decide (c = prev + d) && go c cs
      go b rest
    else false

private theorem isExactAP_go_iff (d prev : Nat) (L : List Nat) :
    isExactAP.go d prev L = true ↔ ∀ i : Nat, (hi : i < L.length) → L[i] = prev + (i + 1) * d := by
  induction L generalizing prev with
  | nil => simp [isExactAP.go]
  | cons c cs ih =>
    simp only [isExactAP.go, Bool.and_eq_true, decide_eq_true_eq, ih c]
    constructor
    · rintro ⟨hc, hrest⟩ i hi
      cases i with
      | zero => simp only [List.getElem_cons_zero]; omega
      | succ j =>
        simp only [List.getElem_cons_succ]
        have h1 := hrest j (by simp only [List.length_cons] at hi; omega)
        rw [h1, hc]
        have h2 : (j + 1 + 1) * d = d + (j + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        omega
    · intro hall
      have h0 : c = prev + d := by
        have := hall 0 (by simp); simp only [List.getElem_cons_zero] at this; omega
      refine ⟨h0, fun j hj => ?_⟩
      have := hall (j + 1) (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this, h0]
      have h2 : (j + 1 + 1) * d = d + (j + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega

theorem isExactAP_iff {k : Nat} (hk : 2 ≤ k) {S : List Nat}
    (hsort : IsStrictlySorted S) (hlen : S.length = k) :
    isExactAP S = true ↔ ContainsKAP k S := by
  constructor
  · intro hap
    cases S with
    | nil => simp at hlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp at hlen; omega
      | cons b cs =>
        simp only [isExactAP] at hap
        have hab : a < b := by by_cases h : a < b; exact h; simp [h] at hap
        simp only [hab, ↓reduceIte] at hap
        have hgo := (isExactAP_go_iff (b - a) b cs).mp hap
        refine ⟨a, b - a, by omega, fun i hi => ?_⟩
        cases i with
        | zero => simp
        | succ i' =>
          cases i' with
          | zero =>
            have : a + 1 * (b - a) = b := by omega
            rw [this]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
          | succ j =>
            have hj : j < cs.length := by simp only [List.length_cons] at hlen; omega
            have hget := hgo j hj
            have heq : a + (j + 2) * (b - a) = b + (j + 1) * (b - a) := by
              have : (j + 2) * (b - a) = (b - a) + (j + 1) * (b - a) := by
                have h1 : j + 2 = 1 + (j + 1) := by omega
                rw [h1, Nat.add_mul, Nat.one_mul]
              omega
            rw [heq, ← hget]
            exact List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.getElem_mem hj))
  · rintro ⟨a, d, hd, hmem⟩
    let AP : List Nat := (List.range k).map (fun i => a + i * d)
    have hAP_len : AP.length = k := by simp [AP]
    have hAP_sort : IsStrictlySorted AP := by
      have hgo : ∀ m a0 : Nat, IsStrictlySorted ((List.range m).map (fun i => a0 + i * d)) := by
        intro m
        induction m with
        | zero => intro _; trivial
        | succ r ihr =>
          intro a0
          cases r with
          | zero => simp [List.range_succ]; trivial
          | succ r' =>
            rw [range_succ_eq_cons (r' + 1), List.map_cons, List.map_map]
            have hshift : (List.range (r' + 1)).map ((fun i => a0 + i * d) ∘ fun i => i + 1) =
                (List.range (r' + 1)).map (fun i => (a0 + d) + i * d) := by
              apply List.map_congr_left; intro i _
              simp only [Function.comp_apply, Nat.add_mul, Nat.one_mul]; omega
            rw [hshift]
            have htail := ihr (a0 + d)
            have hhead_lt : ∀ L : List Nat, IsStrictlySorted L → (∀ x ∈ L, a0 < x) → IsStrictlySorted (a0 :: L) := by
              intro L hL hlt; cases L with | nil => trivial | cons y ys => exact ⟨hlt y (List.mem_cons_self ..), hL⟩
            have h0 : a0 + 0 * d = a0 := by omega
            rw [h0]
            apply hhead_lt _ htail
            intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; omega
      exact hgo k a
    have hAP_sub : ∀ x, x ∈ AP → x ∈ S := by
      intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hmem i (List.mem_range.mp hi)
    have hS_eq : S = AP := by
      apply IsStrictlySorted.eq_of_mem_iff hsort hAP_sort
      intro x; constructor
      · intro hxS
        by_cases hxAP : x ∈ AP
        · exact hxAP
        · exfalso
          have hsub' : ∀ y, y ∈ AP → y ∈ S.erase x := by
            intro y hy
            have hyne : y ≠ x := fun h => hxAP (h ▸ hy)
            exact (List.mem_erase_of_ne hyne).mpr (hAP_sub y hy)
          have h1 := nodup_length_le_of_subset AP (S.erase x) hAP_sort.nodup hsub'
          have h2 := List.length_erase_of_mem hxS
          have h3 := List.length_pos_of_mem hxS; omega
      · exact hAP_sub x
    rw [hS_eq]
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        dsimp only [AP]
        rw [range_add2_eq_cons k2, List.map_cons, List.map_cons, List.map_map]
        simp only [isExactAP]
        have hlt01 : a + 0 * d < a + 1 * d := by omega
        simp only [hlt01, ↓reduceIte]
        rw [isExactAP_go_iff]
        intro i hi
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        have hd_eq : a + 1 * d - (a + 0 * d) = d := by omega
        rw [hd_eq]
        have hmul : (i + 2) * d = d + (i + 1) * d := by
          have : i + 2 = 1 + (i + 1) := by omega
          rw [this, Nat.add_mul, Nat.one_mul]
        omega

def posInSorted (I S : List Nat) : List Nat :=
  (List.range S.length).filter (fun idx =>
    match S[idx]? with
    | some x => decide (x ∈ I)
    | none => false)

private theorem filter_strictlySorted {L : List Nat} (p : Nat → Bool) (h : IsStrictlySorted L) :
    IsStrictlySorted (L.filter p) := by
  induction L with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · exact ih h.tail
    · have htail := ih h.tail
      cases hf : xs.filter p with
      | nil => trivial
      | cons b bs =>
        have hb : b ∈ xs := (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).1
        exact ⟨h.lt_all b hb, hf ▸ htail⟩

private theorem range_strictlySorted (m : Nat) : IsStrictlySorted (List.range m) := by
  induction m with
  | zero => trivial
  | succ r ih =>
    rw [List.range_succ]
    have hsnoc : ∀ L : List Nat, IsStrictlySorted L → (∀ x ∈ L, x < r) → IsStrictlySorted (L ++ [r]) := by
      intro L hL hlt
      induction L with
      | nil => trivial
      | cons a xs ihL =>
        cases xs with
        | nil => exact ⟨hlt a (List.mem_cons_self ..), trivial⟩
        | cons b bs => exact ⟨hL.1, ihL hL.2 (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
    exact hsnoc (List.range r) ih (fun x hx => List.mem_range.mp hx)

private theorem sorted_getElem_mono {S : List Nat} (hSs : IsStrictlySorted S) :
    ∀ (i j : Nat) (hi : i < S.length) (hj : j < S.length), i < j → S[i] < S[j] := by
  induction S with
  | nil => intro i _ hi; simp at hi
  | cons a xs ih =>
    intro i j hi hj hij
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < xs.length := by simp only [List.length_cons] at hj; omega
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hSs.lt_all xs[j'] (List.getElem_mem hj')
      | succ i' =>
        have hi' : i' < xs.length := by simp only [List.length_cons] at hi; omega
        simp only [List.getElem_cons_succ]
        exact ih hSs.tail i' j' hi' hj' (by omega)

private theorem posInSorted_spec {I S : List Nat}
    (hIs : IsStrictlySorted I) (hSs : IsStrictlySorted S)
    (hsub : ∀ x, x ∈ I → x ∈ S) :
    IsStrictlySorted (posInSorted I S) ∧
    (posInSorted I S).length = I.length ∧
    (∀ idx ∈ posInSorted I S, idx < S.length) ∧
    (posInSorted I S).map (fun idx => S.getD idx 0) = I := by
  have hpsort : IsStrictlySorted (posInSorted I S) :=
    filter_strictlySorted _ (range_strictlySorted S.length)
  have hplt : ∀ idx ∈ posInSorted I S, idx < S.length := fun idx hidx =>
    List.mem_range.mp (List.mem_filter.mp hidx).1
  have hmap_sort : IsStrictlySorted ((posInSorted I S).map (fun idx => S.getD idx 0)) := by
    have hgo : ∀ L : List Nat, IsStrictlySorted L → (∀ idx ∈ L, idx < S.length) →
        IsStrictlySorted (L.map (fun idx => S.getD idx 0)) := by
      intro L hL hLlt
      induction L with
      | nil => trivial
      | cons i rest ihL =>
        cases rest with
        | nil => trivial
        | cons j rs =>
          have hi : i < S.length := hLlt i (List.mem_cons_self ..)
          have hj : j < S.length := hLlt j (List.mem_cons_of_mem i (List.mem_cons_self ..))
          have hgetI : S.getD i 0 = S[i] := by simp [List.getD, hi]
          have hgetJ : S.getD j 0 = S[j] := by simp [List.getD, hj]
          refine ⟨?_, ihL hL.2 (fun z hz => hLlt z (List.mem_cons_of_mem i hz))⟩
          dsimp only; rw [hgetI, hgetJ]; exact sorted_getElem_mono hSs i j hi hj hL.1
    exact hgo (posInSorted I S) hpsort hplt
  have hmap_eq : (posInSorted I S).map (fun idx => S.getD idx 0) = I := by
    apply IsStrictlySorted.eq_of_mem_iff hmap_sort hIs
    intro x; constructor
    · intro hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hx
      have h1 := List.mem_filter.mp hidx
      have hlt : idx < S.length := List.mem_range.mp h1.1
      have h2 := h1.2
      simp only [List.getElem?_eq_getElem hlt] at h2
      have hget : S.getD idx 0 = S[idx] := by simp [List.getD, hlt]
      rw [hget]; exact of_decide_eq_true h2
    · intro hxI
      have hxS : x ∈ S := hsub x hxI
      obtain ⟨idx, hlt, hget⟩ := List.getElem_of_mem hxS
      rw [List.mem_map]
      refine ⟨idx, ?_, by simp [List.getD, hlt, hget]⟩
      unfold posInSorted; rw [List.mem_filter]
      refine ⟨List.mem_range.mpr hlt, ?_⟩
      simp [List.getElem?_eq_getElem hlt, hget, hxI]
  refine ⟨hpsort, ?_, hplt, hmap_eq⟩
  have := congrArg List.length hmap_eq; simpa using this

theorem ap2t_partner_injective {t : Nat} (ht : 2 ≤ t) {I J₁ J₂ : List Nat}
    (hIs : IsStrictlySorted I) (hIlen : I.length = t)
    (hJ1s : IsStrictlySorted J₁) (hJ1len : J₁.length = t) (hdisj1 : ∀ z, z ∈ I → z ∉ J₁)
    (hJ2s : IsStrictlySorted J₂) (hJ2len : J₂.length = t) (hdisj2 : ∀ z, z ∈ I → z ∉ J₂)
    (hap1 : isExactAP (mergeSorted I J₁) = true)
    (hap2 : isExactAP (mergeSorted I J₂) = true)
    (hpos : posInSorted I (mergeSorted I J₁) = posInSorted I (mergeSorted I J₂)) :
    J₁ = J₂ := by
  let S₁ := mergeSorted I J₁
  let S₂ := mergeSorted I J₂
  have hS1s : IsStrictlySorted S₁ := mergeSorted_sorted hIs hJ1s
  have hS2s : IsStrictlySorted S₂ := mergeSorted_sorted hIs hJ2s
  have hS1len : S₁.length = 2 * t := by
    have h1 := (mergeSorted_length_eq_add_iff hIs hJ1s).mpr hdisj1
    change S₁.length = I.length + J₁.length at h1; omega
  have hS2len : S₂.length = 2 * t := by
    have h2 := (mergeSorted_length_eq_add_iff hIs hJ2s).mpr hdisj2
    change S₂.length = I.length + J₂.length at h2; omega
  have hextract : ∀ S : List Nat, IsStrictlySorted S → S.length = 2 * t → isExactAP S = true →
      ∃ a d : Nat, 0 < d ∧ ∀ idx : Nat, idx < 2 * t → S.getD idx 0 = a + idx * d := by
    intro S _ hSlen hap
    cases S with
    | nil => simp at hSlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp at hSlen; omega
      | cons b cs =>
        simp only [isExactAP] at hap
        have hab : a < b := by by_cases h : a < b; exact h; simp [h] at hap
        simp only [hab, ↓reduceIte] at hap
        have hgo := (isExactAP_go_iff (b - a) b cs).mp hap
        refine ⟨a, b - a, by omega, fun idx hidx => ?_⟩
        have hidx' : idx < (a :: b :: cs).length := by omega
        simp only [List.getD, List.getElem?_eq_getElem hidx', Option.getD_some]
        cases idx with
        | zero => simp
        | succ idx' =>
          cases idx' with
          | zero => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
          | succ j =>
            simp only [List.getElem_cons_succ]
            have hj : j < cs.length := by simp at hSlen; omega
            rw [hgo j hj]
            have hmul : (j + 1 + 1) * (b - a) = (b - a) + (j + 1) * (b - a) := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            omega
  obtain ⟨a₁, d₁, _, hS1get⟩ := hextract S₁ hS1s hS1len hap1
  obtain ⟨a₂, d₂, _, hS2get⟩ := hextract S₂ hS2s hS2len hap2
  have hsub1 : ∀ x, x ∈ I → x ∈ S₁ := fun x hx => (mem_mergeSorted I J₁ x).mpr (Or.inl hx)
  have hsub2 : ∀ x, x ∈ I → x ∈ S₂ := fun x hx => (mem_mergeSorted I J₂ x).mpr (Or.inl hx)
  obtain ⟨hP1s, hP1len, hP1lt, hP1map⟩ := posInSorted_spec hIs hS1s hsub1
  obtain ⟨_, _, _, hP2map⟩ := posInSorted_spec hIs hS2s hsub2
  cases hPeq : posInSorted I S₁ with
  | nil => rw [hPeq] at hP1len; simp at hP1len; omega
  | cons p₀ rest =>
    cases rest with
    | nil => rw [hPeq] at hP1len; simp at hP1len; omega
    | cons p₁ ps =>
      have hp01 : p₀ < p₁ := by rw [hPeq] at hP1s; exact hP1s.1
      have hp0lt : p₀ < 2 * t := by
        rw [← hS1len]; exact hP1lt p₀ (hPeq ▸ List.mem_cons_self ..)
      have hp1lt : p₁ < 2 * t := by
        rw [← hS1len]; exact hP1lt p₁ (hPeq ▸ List.mem_cons_of_mem p₀ (List.mem_cons_self ..))
      have hmapEq : (posInSorted I S₁).map (fun idx => S₁.getD idx 0) =
          (posInSorted I S₁).map (fun idx => S₂.getD idx 0) := by
        rw [hP1map, hpos, hP2map]
      rw [hPeq, List.map_cons, List.map_cons, List.map_cons, List.map_cons] at hmapEq
      injection hmapEq with heq0 htail
      injection htail with heq1 _
      rw [hS1get p₀ hp0lt, hS2get p₀ hp0lt] at heq0
      rw [hS1get p₁ hp1lt, hS2get p₁ hp1lt] at heq1
      have hmul_eq : (p₁ - p₀) * d₁ = (p₁ - p₀) * d₂ := by
        have h1 : p₁ * d₁ = p₀ * d₁ + (p₁ - p₀) * d₁ := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : p₁ * d₂ = p₀ * d₂ + (p₁ - p₀) * d₂ := by rw [← Nat.add_mul]; congr 1; omega
        omega
      have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁ - p₀) hmul_eq
      subst hd_eq
      have ha_eq : a₁ = a₂ := by omega
      subst ha_eq
      have hS_eq : S₁ = S₂ := by
        apply List.ext_getElem (by omega)
        intro idx h1 h2
        have h1' : S₁.getD idx 0 = S₁[idx] := by simp [List.getD, h1]
        have h2' : S₂.getD idx 0 = S₂[idx] := by simp [List.getD, h2]
        rw [← h1', ← h2', hS1get idx (by omega), hS2get idx (by omega)]
      apply IsStrictlySorted.eq_of_mem_iff hJ1s hJ2s
      intro z; constructor
      · intro hz1
        have hzS : z ∈ S₂ := hS_eq ▸ (mem_mergeSorted I J₁ z).mpr (Or.inr hz1)
        rcases (mem_mergeSorted I J₂ z).mp hzS with hzI | hz2
        · exact absurd hz1 (hdisj1 z hzI)
        · exact hz2
      · intro hz2
        have hzS : z ∈ S₁ := hS_eq.symm ▸ (mem_mergeSorted I J₂ z).mpr (Or.inr hz2)
        rcases (mem_mergeSorted I J₁ z).mp hzS with hzI | hz1
        · exact absurd hz2 (hdisj2 z hzI)
        · exact hz1

theorem ap2t_partner_count_le {N t : Nat} (ht : 2 ≤ t) {I : List Nat}
    (hI : I ∈ subsetsOfSize N t) :
    sumList (subsetsOfSize N t) (fun J =>
      if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true then 1 else 0)
    ≤ (choose (2 * t) t : Int) := by
  obtain ⟨hIs, hIlen, _⟩ := subsetsOfSize_sorted N t I hI
  let partners := (subsetsOfSize N t).filter (fun J =>
    decide ((mergeSorted I J).length = 2 * t) && isExactAP (mergeSorted I J))
  have hsum_eq : sumList (subsetsOfSize N t) (fun J =>
      if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true then 1 else 0) =
      (partners.length : Int) := by
    have hgo : ∀ L : List (List Nat),
        sumList L (fun J =>
          if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true then 1 else 0) =
        ((L.filter (fun J => decide ((mergeSorted I J).length = 2 * t) && isExactAP (mergeSorted I J))).length : Int) := by
      intro L
      induction L with
      | nil => rfl
      | cons J Js ih =>
        rw [sumList_cons, List.filter_cons]
        by_cases hc : (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true
        · have hb : (decide ((mergeSorted I J).length = 2 * t) && isExactAP (mergeSorted I J)) = true := by
            simp [hc.1, hc.2]
          rw [hb]; split
          · simp only [↓reduceIte, List.length_cons, Int.natCast_succ, ih]; omega
          · contradiction
        · have hb : (decide ((mergeSorted I J).length = 2 * t) && isExactAP (mergeSorted I J)) = false := by
            cases h1 : decide ((mergeSorted I J).length = 2 * t) <;>
              cases h2 : isExactAP (mergeSorted I J) <;> simp_all
          rw [hb]; split
          · contradiction
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    exact hgo (subsetsOfSize N t)
  rw [hsum_eq]
  apply Int.ofNat_le.mpr
  let mapped := partners.map (fun J => posInSorted I (mergeSorted I J))
  have hlen_map : mapped.length = partners.length := List.length_map ..
  rw [← hlen_map, ← subsetsOfSize_length (2 * t) t]
  have hsub : ∀ P, P ∈ mapped → P ∈ subsetsOfSize (2 * t) t := by
    intro P hP
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hP
    have hJf := List.mem_filter.mp hJ
    obtain ⟨hJs, _, _⟩ := subsetsOfSize_sorted N t J hJf.1
    have hMlen : (mergeSorted I J).length = 2 * t := of_decide_eq_true (Bool.and_eq_true_iff.mp hJf.2).1
    have hMs := mergeSorted_sorted hIs hJs
    obtain ⟨hps, hplen, hplt, _⟩ := posInSorted_spec hIs hMs
      (fun x hx => (mem_mergeSorted I J x).mpr (Or.inl hx))
    exact (mem_subsetsOfSize_iff (2 * t) t _).mpr ⟨hps, by omega, fun x hx => by rw [← hMlen]; exact hplt x hx⟩
  have hnod_part : partners.Nodup := nodup_filter_list _ (subsetsOfSize_nodup N t)
  have hnod_map : mapped.Nodup := by
    have hgo : ∀ L : List (List Nat), L.Nodup → (∀ J ∈ L, J ∈ partners) →
        (L.map (fun J => posInSorted I (mergeSorted I J))).Nodup := by
      intro L hnd hsubP
      induction L with
      | nil => exact List.nodup_nil
      | cons J Js ihL =>
        have ⟨hJnot, hJsnd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ihL hJsnd (fun K hK => hsubP K (List.mem_cons_of_mem J hK))⟩
        intro hmem
        obtain ⟨K, hK, hpos⟩ := List.mem_map.mp hmem
        have hJp := List.mem_filter.mp (hsubP J (List.mem_cons_self ..))
        have hKp := List.mem_filter.mp (hsubP K (List.mem_cons_of_mem J hK))
        obtain ⟨hJs, hJlen, _⟩ := subsetsOfSize_sorted N t J hJp.1
        obtain ⟨hKs, hKlen, _⟩ := subsetsOfSize_sorted N t K hKp.1
        have hJlenM : (mergeSorted I J).length = 2 * t := of_decide_eq_true (Bool.and_eq_true_iff.mp hJp.2).1
        have hKlenM : (mergeSorted I K).length = 2 * t := of_decide_eq_true (Bool.and_eq_true_iff.mp hKp.2).1
        have hJap : isExactAP (mergeSorted I J) = true := (Bool.and_eq_true_iff.mp hJp.2).2
        have hKap : isExactAP (mergeSorted I K) = true := (Bool.and_eq_true_iff.mp hKp.2).2
        have hJdisj := (mergeSorted_length_eq_add_iff hIs hJs).mp (by omega)
        have hKdisj := (mergeSorted_length_eq_add_iff hIs hKs).mp (by omega)
        have hJK : J = K := ap2t_partner_injective ht hIs hIlen hJs hJlen hJdisj hKs hKlen hKdisj
          hJap hKap hpos.symm
        exact hJnot (hJK ▸ hK)
    exact hgo partners hnod_part (fun _ h => h)
  exact nodup_length_le_of_subset mapped (subsetsOfSize (2 * t) t) hnod_map hsub

/-! ## Section 6. Main All-Level Lasserre Barrier Theorems (`k ≥ 2t`, All `t ≥ 2`, All `N`) -/

def muAllLevel (a b : Int) (k t : Nat) (S : List Nat) : Int :=
  if k = 2 * t && S.length == 2 * t && isExactAP S then 0 else muBern a b t S

theorem muAllLevel_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (k t : Nat) (S : List Nat) :
    0 ≤ muAllLevel a b k t S := by
  unfold muAllLevel muBern
  split
  · exact Int.le_refl 0
  · exact Int.mul_nonneg (Int.pow_nonneg ha) (Int.pow_nonneg hb)

theorem muAllLevel_sumObj (a b : Int) (k t N : Nat) (_ht : 1 ≤ t) :
    sumObj N (muAllLevel a b k t) = (N : Int) * (a * b ^ (2 * t - 1)) := by
  unfold sumObj
  have hcongr : ∀ i, i ∈ List.range N → muAllLevel a b k t [i] = a * b ^ (2 * t - 1) := by
    intro i _
    unfold muAllLevel muBern
    have hne : (1 == 2 * t) = false := by simp; omega
    simp [hne, Int.pow_one]
  rw [sumList_congr hcongr, sumList_const, List.length_range]

theorem lasserre_binomial_barrier {k t a b : Nat} (ht : 2 ≤ t) (hk : 2 * t ≤ k)
    (ha : 0 < a) (hab : a < b)
    (hcrit : choose (2 * t) t * a ^ t ≤ (b - a) ^ t) (N : Nat) :
    FeasibleLt k t N (b ^ (2 * t)) (muAllLevel (a : Int) (b : Int) k t) ∧
    (∀ S, 0 ≤ muAllLevel (a : Int) (b : Int) k t S) ∧
    (b : Int) * sumObj N (muAllLevel (a : Int) (b : Int) k t) =
      (a : Int) * (N : Int) * ((b ^ (2 * t) : Nat) : Int) := by
  have hb_pos : 0 < b := by omega
  have hD_pos : 0 < b ^ (2 * t) := by
    have hpow : ∀ e : Nat, 0 < b ^ e := by
      intro e; induction e with | zero => exact Nat.zero_lt_one | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb_pos
    exact hpow (2 * t)
  refine ⟨⟨hD_pos, ?_, ?_, ?_⟩, muAllLevel_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b) k t, ?_⟩
  · unfold muAllLevel muBern
    have hne : (0 == 2 * t) = false := by simp; omega
    simp [hne]
  · intro S hSs hSlen _ hkap
    obtain ⟨p, d, hd, hmem⟩ := hkap
    let AP := (List.range k).map (fun i => p + i * d)
    have hAP_nod : AP.Nodup :=
      nodup_map_inj (fun i j heq => Nat.eq_of_mul_eq_mul_right hd (by omega)) List.nodup_range
    have hk_le : k ≤ S.length := by
      have h1 := nodup_length_le_of_subset AP S hAP_nod (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hmem i (List.mem_range.mp hi))
      simpa [AP] using h1
    have hk_eq : k = 2 * t := by omega
    have hlen_eq : S.length = 2 * t := by omega
    have hap : isExactAP S = true := (isExactAP_iff (by omega) hSs (by omega)).mpr ⟨p, d, hd, hmem⟩
    unfold muAllLevel; simp [hk_eq, hlen_eq, hap]
  · intro v
    have hbern := bern_quad_lower (a := (a : Int)) (b := (b : Int))
      (Int.natCast_nonneg a) (Int.ofNat_lt.mpr hab) N t v
    by_cases hk2t : k = 2 * t
    · let delta : List Nat → List Nat → Int := fun I J =>
        if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true
        then v I * v J * ((a : Int) ^ (2 * t))
        else 0
      have hquad_eq : quadLt N t (muAllLevel (a : Int) (b : Int) k t) v =
          quadLt N t (muBern (a : Int) (b : Int) t) v -
          sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J => delta I J)) := by
        have h1 : quadLt N t (muAllLevel (a : Int) (b : Int) k t) v =
            quadLt N t (muBern (a : Int) (b : Int) t) v -
            sumList (subsetsUpTo N t) (fun I => sumList (subsetsUpTo N t) (fun J => delta I J)) := by
          unfold quadLt; rw [← sumList_sub]
          apply sumList_congr; intro I _
          rw [← sumList_sub]
          apply sumList_congr; intro J _
          unfold muAllLevel muBern delta
          by_cases hc : (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true
          · have hb : (k = 2 * t && (mergeSorted I J).length == 2 * t && isExactAP (mergeSorted I J)) = true := by
              simp [hk2t, hc.1, hc.2]
            rw [hb]; split
            · simp only [hc.1, Nat.sub_self, Int.pow_zero, Int.mul_one]; omega
            · contradiction
          · have hb : (k = 2 * t && (mergeSorted I J).length == 2 * t && isExactAP (mergeSorted I J)) = false := by
              cases h1' : ((mergeSorted I J).length == 2 * t) <;>
                cases h2' : isExactAP (mergeSorted I J) <;> simp_all
            rw [hb]; split
            · contradiction
            · omega
        rw [h1]; congr 1
        have hrestrict : ∀ (f : List Nat → Int),
            (∀ K, K ∈ subsetsUpTo N t → K.length < t → f K = 0) →
            sumList (subsetsUpTo N t) f = sumList (subsetsOfSize N t) f := by
          intro f hzero
          unfold subsetsUpTo
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, sumList_append]
          have hz : sumList ((List.range t).flatMap (fun s => subsetsOfSize N s)) f = 0 := by
            apply sumList_eq_zero; intro K hK
            simp only [List.mem_flatMap, List.mem_range] at hK
            obtain ⟨s, hs, hKs⟩ := hK
            obtain ⟨hKsort, hKlen, hKlt⟩ := subsetsOfSize_sorted N s K hKs
            exact hzero K ((mem_subsetsUpTo_iff N t K).mpr ⟨hKsort, by omega, hKlt⟩) (by omega)
          omega
        rw [hrestrict]
        · apply sumList_congr; intro I hI
          obtain ⟨_, hIlen, _⟩ := subsetsOfSize_sorted N t I hI
          exact hrestrict _ (fun J hJ hJlt => by
            dsimp only [delta]
            have hle := mergeSorted_length_le I J
            have hne : ¬ ((mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true) := by omega
            simp [hne])
        · intro I hI hIlt
          apply sumList_eq_zero; intro J hJ
          obtain ⟨_, hJlen, _⟩ := (mem_subsetsUpTo_iff N t J).mp hJ
          dsimp only [delta]
          have hle := mergeSorted_length_le I J
          have hne : ¬ ((mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true) := by omega
          simp [hne]
      have hpert_le :
          sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J => delta I J)) ≤
          sumList (subsetsOfSize N t) (fun I => ((choose (2 * t) t : Int) * (a : Int) ^ (2 * t)) * (v I * v I)) := by
        apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 2)
        have hstep1 : 2 * sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J => delta I J)) ≤
            sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
              (if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true then 1 else 0) *
              ((a : Int) ^ (2 * t) * (v I * v I + v J * v J)))) := by
          rw [← sumList_mul_left]; apply sumList_le; intro I _
          rw [← sumList_mul_left]; apply sumList_le; intro J _
          dsimp only [delta]
          by_cases hc : (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true
          · split
            · rw [Int.one_mul]
              have hcs := two_mul_le_sq_add_sq (v I) (v J)
              have ha2t : (0 : Int) ≤ (a : Int) ^ (2 * t) := Int.pow_nonneg (Int.natCast_nonneg a)
              have hmul := Int.mul_le_mul_of_nonneg_left hcs ha2t
              have hL : 2 * (v I * v J * (a : Int) ^ (2 * t)) = (a : Int) ^ (2 * t) * (2 * (v I * v J)) := by ac_rfl
              rw [hL]; exact hmul
            · contradiction
          · simp [hc]
        have hsymm : ∀ I J : List Nat, IsStrictlySorted I → IsStrictlySorted J →
            mergeSorted I J = mergeSorted J I := by
          intro I J hIs hJs
          apply IsStrictlySorted.eq_of_mem_iff (mergeSorted_sorted hIs hJs) (mergeSorted_sorted hJs hIs)
          intro z; rw [mem_mergeSorted, mem_mergeSorted]; exact Or.comm
        let ind : List Nat → List Nat → Int := fun I J =>
          if (mergeSorted I J).length = 2 * t ∧ isExactAP (mergeSorted I J) = true then 1 else 0
        have hsplit :
            sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
              ind I J * ((a : Int) ^ (2 * t) * (v I * v I + v J * v J)))) =
            2 * sumList (subsetsOfSize N t) (fun I =>
              (sumList (subsetsOfSize N t) (fun J => ind I J)) * ((a : Int) ^ (2 * t) * (v I * v I))) := by
          have hadd :
              sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
                ind I J * ((a : Int) ^ (2 * t) * (v I * v I + v J * v J)))) =
              sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
                ind I J * ((a : Int) ^ (2 * t) * (v I * v I)))) +
              sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
                ind I J * ((a : Int) ^ (2 * t) * (v J * v J)))) := by
            rw [← sumList_add]; apply sumList_congr; intro I _
            rw [← sumList_add]; apply sumList_congr; intro J _
            rw [Int.mul_add, Int.mul_add]
          rw [hadd]
          have hT1 : sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
                ind I J * ((a : Int) ^ (2 * t) * (v I * v I)))) =
              sumList (subsetsOfSize N t) (fun I =>
                (sumList (subsetsOfSize N t) (fun J => ind I J)) * ((a : Int) ^ (2 * t) * (v I * v I))) :=
            sumList_congr (fun I _ => sumList_mul_right _ _ _)
          have hT2 : sumList (subsetsOfSize N t) (fun I => sumList (subsetsOfSize N t) (fun J =>
                ind I J * ((a : Int) ^ (2 * t) * (v J * v J)))) =
              sumList (subsetsOfSize N t) (fun I =>
                (sumList (subsetsOfSize N t) (fun J => ind I J)) * ((a : Int) ^ (2 * t) * (v I * v I))) := by
            rw [sumList_swap]
            apply sumList_congr; intro J hJ
            have hJs := (subsetsOfSize_sorted N t J hJ).1
            rw [sumList_mul_right]
            refine congrArg (· * ((a : Int) ^ (2 * t) * (v J * v J))) (sumList_congr fun I hI => ?_)
            have hIs := (subsetsOfSize_sorted N t I hI).1
            dsimp only [ind]; rw [hsymm I J hIs hJs]
          rw [hT1, hT2]; omega
        have hstep2 :
            sumList (subsetsOfSize N t) (fun I =>
              (sumList (subsetsOfSize N t) (fun J => ind I J)) * ((a : Int) ^ (2 * t) * (v I * v I))) ≤
            sumList (subsetsOfSize N t) (fun I => ((choose (2 * t) t : Int) * (a : Int) ^ (2 * t)) * (v I * v I)) := by
          apply sumList_le; intro I hI
          have hcnt := ap2t_partner_count_le ht hI
          have hnn : 0 ≤ (a : Int) ^ (2 * t) * (v I * v I) :=
            Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg a)) (sq_nonneg (v I))
          have hmul := Int.mul_le_mul_of_nonneg_right hcnt hnn
          have hR : (choose (2 * t) t : Int) * ((a : Int) ^ (2 * t) * (v I * v I)) =
              ((choose (2 * t) t : Int) * (a : Int) ^ (2 * t)) * (v I * v I) := by ac_rfl
          rw [← hR]; exact hmul
        rw [hsplit] at hstep1; omega
      have hcoeff_le : ((choose (2 * t) t : Int) * (a : Int) ^ (2 * t)) ≤ ((a : Int) * ((b : Int) - (a : Int))) ^ t := by
        have hcrit_int : ((choose (2 * t) t : Int) * (a : Int) ^ t) ≤ ((b : Int) - (a : Int)) ^ t := by
          have hsub : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
          have h1 : ((choose (2 * t) t * a ^ t : Nat) : Int) ≤ (((b - a) ^ t : Nat) : Int) :=
            Int.ofNat_le.mpr hcrit
          rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, hsub] at h1; exact h1
        have hmul := Int.mul_le_mul_of_nonneg_right hcrit_int (Int.pow_nonneg (Int.natCast_nonneg a) : (0 : Int) ≤ (a : Int) ^ t)
        have hL : (choose (2 * t) t : Int) * (a : Int) ^ t * (a : Int) ^ t =
            (choose (2 * t) t : Int) * (a : Int) ^ (2 * t) := by
          rw [Int.mul_assoc, ← Int.pow_add]; congr 2; omega
        have hR : ((b : Int) - (a : Int)) ^ t * (a : Int) ^ t = ((a : Int) * ((b : Int) - (a : Int))) ^ t := by
          rw [← Int.mul_pow, Int.mul_comm]
        rw [hL, hR] at hmul; exact hmul
      have hdiag_le :
          sumList (subsetsOfSize N t) (fun I => ((choose (2 * t) t : Int) * (a : Int) ^ (2 * t)) * (v I * v I)) ≤
          sumList (subsetsOfSize N t) (fun I => ((a : Int) * ((b : Int) - (a : Int))) ^ t * (v I * v I)) :=
        sumList_le (fun I _ => Int.mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg (v I)))
      omega
    · have heq : quadLt N t (muAllLevel (a : Int) (b : Int) k t) v =
          quadLt N t (muBern (a : Int) (b : Int) t) v := by
        unfold quadLt
        apply sumList_congr; intro I _; apply sumList_congr; intro J _
        unfold muAllLevel; simp [hk2t]
      rw [heq]
      have hnn : 0 ≤ sumList (subsetsOfSize N t) (fun I => ((a : Int) * ((b : Int) - (a : Int))) ^ t * (v I * v I)) :=
        sumList_nonneg (fun I _ => Int.mul_nonneg
          (Int.pow_nonneg (Int.mul_nonneg (Int.natCast_nonneg a) (by omega))) (sq_nonneg _))
      omega
  · rw [muAllLevel_sumObj (a : Int) (b : Int) k t N (by omega), Int.natCast_pow]
    have hpow : (b : Int) * (b : Int) ^ (2 * t - 1) = (b : Int) ^ (2 * t) := by
      have h1 : 2 * t = (2 * t - 1) + 1 := by omega
      conv => rhs; rw [h1, Int.pow_succ]
      exact Int.mul_comm _ _
    calc (b : Int) * ((N : Int) * ((a : Int) * (b : Int) ^ (2 * t - 1)))
        = (a : Int) * (N : Int) * ((b : Int) * (b : Int) ^ (2 * t - 1)) := by ac_rfl
      _ = (a : Int) * (N : Int) * (b : Int) ^ (2 * t) := by rw [hpow]

theorem lasserre_all_level_linear_barrier {k t : Nat} (ht : 2 ≤ t) (hk : 2 * t ≤ k) (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLt k t N (5 ^ (2 * t)) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      5 * sumObj N μ = (N : Int) * ((5 ^ (2 * t) : Nat) : Int) := by
  have hcrit : choose (2 * t) t * 1 ^ t ≤ (5 - 1) ^ t := by
    rw [Nat.one_pow, Nat.mul_one]; exact choose_central_le_four_pow t
  have h := lasserre_binomial_barrier ht hk (by decide : 0 < 1) (by decide : 1 < 5) hcrit N
  refine ⟨muAllLevel 1 5 k t, h.1, h.2.1, ?_⟩
  have hobj := h.2.2; simp only [Int.natCast_one, Int.one_mul] at hobj; exact hobj

theorem lasserre2_H4_two_sevenths (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLt 4 2 N 2401 μ ∧
      (∀ S, 0 ≤ μ S) ∧
      7 * sumObj N μ = 2 * (N : Int) * 2401 := by
  have h := lasserre_binomial_barrier (k := 4) (t := 2) (a := 2) (b := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) N
  exact ⟨muAllLevel 2 7 4 2, h.1, h.2.1, h.2.2⟩

theorem lasserre3_H6_four_fifteenths (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLt 6 3 N (15 ^ 6) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      15 * sumObj N μ = 4 * (N : Int) * ((15 ^ 6 : Nat) : Int) := by
  have h := lasserre_binomial_barrier (k := 6) (t := 3) (a := 4) (b := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) N
  exact ⟨muAllLevel 4 15 6 3, h.1, h.2.1, h.2.2⟩

theorem lasserre4_H8_quarter (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLt 8 4 N (4 ^ 8) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      4 * sumObj N μ = (N : Int) * ((4 ^ 8 : Nat) : Int) := by
  have h := lasserre_binomial_barrier (k := 8) (t := 4) (a := 1) (b := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) N
  refine ⟨muAllLevel 1 4 8 4, h.1, h.2.1, ?_⟩
  have hobj := h.2.2; simp only [Int.natCast_one, Int.one_mul] at hobj; exact hobj

/-! ## Section 7. Full Inequality-Localized Matrix PSD on `H_4(N)` (`M_1((3 - ∑_{x∈e} x) μ) ⪰ 0`) -/

def localizingQuad4 (N : Nat) (e0 e1 e2 e3 : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (subsetsUpTo N 1) (fun I =>
    sumList (subsetsUpTo N 1) (fun J =>
      v I * v J * (3 * μ (mergeSorted I J)
        - μ (mergeSorted (mergeSorted I J) [e0])
        - μ (mergeSorted (mergeSorted I J) [e1])
        - μ (mergeSorted (mergeSorted I J) [e2])
        - μ (mergeSorted (mergeSorted I J) [e3]))))

private theorem subsetsOfSize_one_eq (N : Nat) :
    subsetsOfSize N 1 = (List.range N).map (fun i => [i]) := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [subsetsOfSize, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.nil_append, ih]

private theorem bernExpect_2_7_orth1 (n : Nat) (H : (Nat → Bool) → Int) (i : Nat) (hi : i < n)
    (hdep : ∀ x b0, H (fun u => if u = i then b0 else x u) = H x) :
    bernExpect 2 7 n (fun x => H x * orthPoly 2 7 [i] x) = 0 := by
  induction n generalizing H with
  | zero => omega
  | succ m ih =>
    simp only [bernExpect]
    by_cases him : i = m
    · subst him
      have hF : ∀ x : Nat → Bool, H (fun u => if u = i then false else x u) *
          orthPoly 2 7 [i] (fun u => if u = i then false else x u) = (-2) * H x := by
        intro x; rw [hdep x false]; simp [orthPoly_cons, orthPoly_nil]; ac_rfl
      have hT : ∀ x : Nat → Bool, H (fun u => if u = i then true else x u) *
          orthPoly 2 7 [i] (fun u => if u = i then true else x u) = 5 * H x := by
        intro x; rw [hdep x true]; simp [orthPoly_cons, orthPoly_nil]; ac_rfl
      rw [bernExpect_congr 2 7 i hF, bernExpect_congr 2 7 i hT,
        bernExpect_mul_const, bernExpect_mul_const]; omega
    · have hil : i < m := by omega
      have hF : ∀ x : Nat → Bool, H (fun u => if u = m then false else x u) *
          orthPoly 2 7 [i] (fun u => if u = m then false else x u) =
          H (fun u => if u = m then false else x u) * orthPoly 2 7 [i] x := by
        intro x; congr 1; simp [orthPoly_cons, orthPoly_nil, him]
      have hT : ∀ x : Nat → Bool, H (fun u => if u = m then true else x u) *
          orthPoly 2 7 [i] (fun u => if u = m then true else x u) =
          H (fun u => if u = m then true else x u) * orthPoly 2 7 [i] x := by
        intro x; congr 1; simp [orthPoly_cons, orthPoly_nil, him]
      have hdep_up : ∀ (b1 : Bool) (x : Nat → Bool) (b0 : Bool),
          H (fun u => if u = m then b1 else (if u = i then b0 else x u)) =
          H (fun u => if u = m then b1 else x u) := by
        intro b1 x b0
        have hfun : (fun u => if u = m then b1 else (if u = i then b0 else x u)) =
            (fun u => if u = i then b0 else (if u = m then b1 else x u)) := by
          funext u; by_cases hum : u = m <;> by_cases hui : u = i <;> simp_all
        rw [hfun, hdep]
      rw [bernExpect_congr 2 7 m hF, bernExpect_congr 2 7 m hT,
        ih _ hil (hdep_up false), ih _ hil (hdep_up true)]; omega

private theorem bernExpect_2_7_orth2 (n : Nat) (H : (Nat → Bool) → Int) (i j : Nat)
    (hi : i < n) (hj : j < n)
    (hdepi : ∀ x b0, H (fun u => if u = i then b0 else x u) = H x)
    (hdepj : ∀ x b0, H (fun u => if u = j then b0 else x u) = H x) :
    bernExpect 2 7 n (fun x => H x * (orthPoly 2 7 [i] x * orthPoly 2 7 [j] x)) =
      if i = j then 10 * bernExpect 2 7 n H else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    induction n generalizing H with
    | zero => omega
    | succ m ih =>
      simp only [bernExpect]
      by_cases him : i = m
      · subst him
        have hF : ∀ x : Nat → Bool, H (fun u => if u = i then false else x u) *
            (orthPoly 2 7 [i] (fun u => if u = i then false else x u) *
             orthPoly 2 7 [i] (fun u => if u = i then false else x u)) = 4 * H x := by
          intro x; rw [hdepi x false]; simp [orthPoly_cons, orthPoly_nil]; ac_rfl
        have hT : ∀ x : Nat → Bool, H (fun u => if u = i then true else x u) *
            (orthPoly 2 7 [i] (fun u => if u = i then true else x u) *
             orthPoly 2 7 [i] (fun u => if u = i then true else x u)) = 25 * H x := by
          intro x; rw [hdepi x true]; simp [orthPoly_cons, orthPoly_nil]; ac_rfl
        rw [bernExpect_congr 2 7 i hF, bernExpect_congr 2 7 i hT,
          bernExpect_congr 2 7 i (fun x => hdepi x false),
          bernExpect_congr 2 7 i (fun x => hdepi x true),
          bernExpect_mul_const, bernExpect_mul_const]; omega
      · have hil : i < m := by omega
        have hF : ∀ x : Nat → Bool, H (fun u => if u = m then false else x u) *
            (orthPoly 2 7 [i] (fun u => if u = m then false else x u) *
             orthPoly 2 7 [i] (fun u => if u = m then false else x u)) =
            H (fun u => if u = m then false else x u) * (orthPoly 2 7 [i] x * orthPoly 2 7 [i] x) := by
          intro x; congr 1; simp [orthPoly_cons, orthPoly_nil, him]
        have hT : ∀ x : Nat → Bool, H (fun u => if u = m then true else x u) *
            (orthPoly 2 7 [i] (fun u => if u = m then true else x u) *
             orthPoly 2 7 [i] (fun u => if u = m then true else x u)) =
            H (fun u => if u = m then true else x u) * (orthPoly 2 7 [i] x * orthPoly 2 7 [i] x) := by
          intro x; congr 1; simp [orthPoly_cons, orthPoly_nil, him]
        have hdep_up : ∀ (b1 : Bool) (x : Nat → Bool) (b0 : Bool),
            H (fun u => if u = m then b1 else (if u = i then b0 else x u)) =
            H (fun u => if u = m then b1 else x u) := by
          intro b1 x b0
          have hfun : (fun u => if u = m then b1 else (if u = i then b0 else x u)) =
              (fun u => if u = i then b0 else (if u = m then b1 else x u)) := by
            funext u; by_cases hum : u = m <;> by_cases hui : u = i <;> simp_all
          rw [hfun, hdepi]
        rw [bernExpect_congr 2 7 m hF, bernExpect_congr 2 7 m hT,
          ih _ hil (hdep_up false) hil (hdep_up false),
          ih _ hil (hdep_up true) hil (hdep_up true)]; omega
  · simp only [hij, ↓reduceIte]
    have hassoc : ∀ x, H x * (orthPoly 2 7 [i] x * orthPoly 2 7 [j] x) =
        (H x * orthPoly 2 7 [j] x) * orthPoly 2 7 [i] x := fun x => by ac_rfl
    rw [bernExpect_congr 2 7 n hassoc]
    apply bernExpect_2_7_orth1 n (fun x => H x * orthPoly 2 7 [j] x) i hi
    intro x b0; rw [hdepi x b0]; congr 1
    have hji : j ≠ i := fun h => hij h.symm
    simp [orthPoly_cons, orthPoly_nil, hji]

private theorem bernExpect_2_7_coord_ind (n : Nat) (L : List (Nat × Bool))
    (hnd : (L.map Prod.fst).Nodup) (hlt : ∀ p ∈ L, p.1 < n) :
    bernExpect 2 7 n (fun x => L.foldl (fun acc p => acc * (if x p.1 = p.2 then 1 else 0)) 1) =
    (7 : Int) ^ (n - L.length) * L.foldl (fun acc p => acc * (if p.2 then 2 else 5)) 1 := by
  have hfold_mul : ∀ (K : List (Nat × Bool)) (f : Nat × Bool → Int) (init : Int),
      K.foldl (fun acc p => acc * f p) init = init * K.foldl (fun acc p => acc * f p) 1 := by
    intro K f; induction K with
    | nil => intro init; simp
    | cons a xs ih => intro init; simp only [List.foldl_cons, Int.one_mul]; rw [ih (init * f a), ih (f a), Int.mul_assoc]
  have hfold_app : ∀ (K₁ K₂ : List (Nat × Bool)) (f : Nat × Bool → Int),
      (K₁ ++ K₂).foldl (fun acc p => acc * f p) 1 =
      K₁.foldl (fun acc p => acc * f p) 1 * K₂.foldl (fun acc p => acc * f p) 1 := fun K₁ K₂ f => by
    rw [List.foldl_append, hfold_mul]
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [bernExpect]
    | cons p _ => have := hlt p (List.mem_cons_self ..); omega
  | succ m ihm =>
    simp only [bernExpect]
    have hup_not : ∀ (K : List (Nat × Bool)), m ∉ K.map Prod.fst → ∀ (x : Nat → Bool) (v0 : Bool),
        K.foldl (fun (acc : Int) p => acc * (if (if p.1 = m then v0 else x p.1) = p.2 then 1 else 0)) 1 =
        K.foldl (fun (acc : Int) p => acc * (if x p.1 = p.2 then 1 else 0)) 1 := by
      intro K hKm x v0
      induction K with
      | nil => rfl
      | cons a xs ihK =>
        rw [List.map_cons] at hKm
        have hne : a.1 ≠ m := fun h => hKm (h ▸ List.mem_cons_self ..)
        have hxs : m ∉ xs.map Prod.fst := fun h => hKm (List.mem_cons_of_mem a.1 h)
        simp only [List.foldl_cons, hne, ↓reduceIte]
        rw [hfold_mul xs (fun p => if (if p.1 = m then v0 else x p.1) = p.2 then 1 else 0),
          hfold_mul xs (fun p => if x p.1 = p.2 then 1 else 0), ihK hxs]
    by_cases hm : m ∈ L.map Prod.fst
    · have hsplit : ∀ (M : List (Nat × Bool)), (M.map Prod.fst).Nodup → m ∈ M.map Prod.fst →
          ∃ M₁ M₂ b, M = M₁ ++ (m, b) :: M₂ ∧ m ∉ M₁.map Prod.fst ∧ m ∉ M₂.map Prod.fst ∧
            ((M₁ ++ M₂).map Prod.fst).Nodup := by
        intro M hMnd hMm
        induction M with
        | nil => simp at hMm
        | cons a xs ihM =>
          rw [List.map_cons] at hMnd hMm
          have ⟨hanot, hxs⟩ := List.nodup_cons.mp hMnd
          cases hMm with
          | head => exact ⟨[], xs, a.2, rfl, by simp, hanot, hxs⟩
          | tail _ hmx =>
            obtain ⟨M₁, M₂, b, hMeq, h1, h2, hnd'⟩ := ihM hxs hmx
            refine ⟨a :: M₁, M₂, b, by rw [hMeq]; rfl, ?_, h2, ?_⟩
            · rw [List.map_cons]; intro h; cases h with
              | head => exact hanot hmx
              | tail _ hm1 => exact h1 hm1
            · rw [List.cons_append, List.map_cons]
              refine List.nodup_cons.mpr ⟨?_, hnd'⟩
              intro hmem; apply hanot; rw [hMeq, List.map_append, List.map_cons]
              rw [List.map_append] at hmem
              rcases List.mem_append.mp hmem with h1' | h2'
              · exact List.mem_append_left _ h1'
              · exact List.mem_append_right _ (List.mem_cons_of_mem m h2')
      obtain ⟨M₁, M₂, b, hLeq, hm1, hm2, hMnd⟩ := hsplit L hnd hm
      have hMlt : ∀ p ∈ M₁ ++ M₂, p.1 < m := by
        intro p hp
        have hpL : p ∈ L := by
          rw [hLeq]; rcases List.mem_append.mp hp with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem (m, b) h2)
        have hne : p.1 ≠ m := by
          intro heq; rcases List.mem_append.mp hp with h1 | h2
          · exact hm1 (heq ▸ List.mem_map_of_mem h1)
          · exact hm2 (heq ▸ List.mem_map_of_mem h2)
        have := hlt p hpL; omega
      have hEval : ∀ (v0 : Bool) (x : Nat → Bool),
          L.foldl (fun (acc : Int) p => acc * (if (if p.1 = m then v0 else x p.1) = p.2 then 1 else 0)) 1 =
          (if v0 = b then (1 : Int) else 0) * (M₁ ++ M₂).foldl (fun (acc : Int) p => acc * (if x p.1 = p.2 then 1 else 0)) 1 := by
        intro v0 x
        rw [hLeq, hfold_app M₁ ((m, b) :: M₂), hfold_app M₁ M₂]
        simp only [List.foldl_cons, ↓reduceIte, Int.one_mul]
        rw [hfold_mul M₂, hup_not M₁ hm1, hup_not M₂ hm2]; ac_rfl
      rw [bernExpect_congr 2 7 m (hEval false), bernExpect_congr 2 7 m (hEval true),
        bernExpect_mul_const, bernExpect_mul_const, ihm (M₁ ++ M₂) hMnd hMlt]
      have hlen : L.length = (M₁ ++ M₂).length + 1 := by
        rw [hLeq, List.length_append, List.length_cons, List.length_append]; omega
      have hsub : m + 1 - L.length = m - (M₁ ++ M₂).length := by omega
      have hprod : L.foldl (fun (acc : Int) p => acc * (if p.2 then 2 else 5)) 1 =
          (if b then (2 : Int) else 5) * (M₁ ++ M₂).foldl (fun (acc : Int) p => acc * (if p.2 then 2 else 5)) 1 := by
        rw [hLeq, hfold_app M₁ ((m, b) :: M₂), hfold_app M₁ M₂]
        simp only [List.foldl_cons, Int.one_mul]; rw [hfold_mul M₂]; ac_rfl
      rw [hsub, hprod]
      cases b <;> simp <;> ac_rfl
    · have hMlt : ∀ p ∈ L, p.1 < m := by
        intro p hp; have hne : p.1 ≠ m := fun h => hm (h ▸ List.mem_map_of_mem hp); have := hlt p hp; omega
      rw [bernExpect_congr 2 7 m (fun x => hup_not L hm x false),
        bernExpect_congr 2 7 m (fun x => hup_not L hm x true), ihm L hnd hMlt]
      have hlen_le : L.length ≤ m := by
        have := nodup_length_le_of_subset (L.map Prod.fst) (List.range m) hnd
          (fun u hu => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu; exact List.mem_range.mpr (hMlt p hp))
        simpa using this
      have hsub : m + 1 - L.length = (m - L.length) + 1 := by omega
      rw [hsub, Int.pow_succ]
      let X := (7 : Int) ^ (m - L.length) * L.foldl (fun acc p => acc * (if p.2 then 2 else 5)) 1
      change (7 - 2) * X + 2 * X = (7 : Int) ^ (m - L.length) * 7 * L.foldl (fun acc p => acc * (if p.2 then 2 else 5)) 1
      have h7X : (7 - 2) * X + 2 * X = 7 * X := by omega
      rw [h7X]; dsimp only [X]; ac_rfl

private theorem bernExpect_2_7_four_var (n e0 e1 e2 e3 : Nat)
    (F4 : Bool → Bool → Bool → Bool → Int)
    (h0 : e0 < n) (h1 : e1 < n) (h2 : e2 < n) (h3 : e3 < n)
    (h01 : e0 < e1) (h12 : e1 < e2) (h23 : e2 < e3) :
    bernExpect 2 7 n (fun x => F4 (x e0) (x e1) (x e2) (x e3)) =
    (7 : Int) ^ (n - 4) *
      (625 * F4 false false false false
      + 250 * (F4 true false false false + F4 false true false false +
               F4 false false true false + F4 false false false true)
      + 100 * (F4 true true false false + F4 true false true false + F4 true false false true +
               F4 false true true false + F4 false true false true + F4 false false true true)
      + 40 * (F4 true true true false + F4 true true false true +
              F4 true false true true + F4 false true true true)
      + 16 * F4 true true true true) := by
  have hind : ∀ b0 b1 b2 b3 : Bool,
      bernExpect 2 7 n (fun x =>
        (if x e0 = b0 then 1 else 0) * (if x e1 = b1 then 1 else 0) *
        (if x e2 = b2 then 1 else 0) * (if x e3 = b3 then 1 else 0)) =
      (7 : Int) ^ (n - 4) *
        ((if b0 then 2 else 5) * (if b1 then 2 else 5) *
         (if b2 then 2 else 5) * (if b3 then 2 else 5)) := by
    intro b0 b1 b2 b3
    have h := bernExpect_2_7_coord_ind n [(e0, b0), (e1, b1), (e2, b2), (e3, b3)]
      (by simp; omega)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> assumption)
    simpa [List.foldl] using h
  let bools : List (Bool × Bool × Bool × Bool) :=
    [(false,false,false,false), (true,false,false,false), (false,true,false,false),
     (false,false,true,false), (false,false,false,true), (true,true,false,false),
     (true,false,true,false), (true,false,false,true), (false,true,true,false),
     (false,true,false,true), (false,false,true,true), (true,true,true,false),
     (true,true,false,true), (true,false,true,true), (false,true,true,true),
     (true,true,true,true)]
  have hdecomp : ∀ x : Nat → Bool, F4 (x e0) (x e1) (x e2) (x e3) =
      sumList bools (fun b => F4 b.1 b.2.1 b.2.2.1 b.2.2.2 *
        ((if x e0 = b.1 then 1 else 0) * (if x e1 = b.2.1 then 1 else 0) *
         (if x e2 = b.2.2.1 then 1 else 0) * (if x e3 = b.2.2.2 then 1 else 0))) := by
    intro x; dsimp only [bools]; simp only [sumList_cons, sumList_nil]
    cases x e0 <;> cases x e1 <;> cases x e2 <;> cases x e3 <;> simp
  rw [bernExpect_congr 2 7 n hdecomp, bernExpect_sumList]
  dsimp only [bools]; simp only [sumList_cons, sumList_nil, bernExpect_mul_const]
  rw [hind false false false false, hind true false false false, hind false true false false,
      hind false false true false, hind false false false true, hind true true false false,
      hind true false true false, hind true false false true, hind false true true false,
      hind false true false true, hind false false true true, hind true true true false,
      hind true true false true, hind true false true true, hind false true true true,
      hind true true true true]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hpull : ∀ k w : Int, k * ((7 : Int) ^ (n - 4) * w) = (7 : Int) ^ (n - 4) * (w * k) := fun k w => by ac_rfl
  simp only [hpull]
  have n625 : (5 : Int) * 5 * 5 * 5 = 625 := rfl
  have n250a : (2 : Int) * 5 * 5 * 5 = 250 := rfl
  have n250b : (5 : Int) * 2 * 5 * 5 = 250 := rfl
  have n250c : (5 : Int) * 5 * 2 * 5 = 250 := rfl
  have n250d : (5 : Int) * 5 * 5 * 2 = 250 := rfl
  have n100a : (2 : Int) * 2 * 5 * 5 = 100 := rfl
  have n100b : (2 : Int) * 5 * 2 * 5 = 100 := rfl
  have n100c : (2 : Int) * 5 * 5 * 2 = 100 := rfl
  have n100d : (5 : Int) * 2 * 2 * 5 = 100 := rfl
  have n100e : (5 : Int) * 2 * 5 * 2 = 100 := rfl
  have n100f : (5 : Int) * 5 * 2 * 2 = 100 := rfl
  have n40a : (2 : Int) * 2 * 2 * 5 = 40 := rfl
  have n40b : (2 : Int) * 2 * 5 * 2 = 40 := rfl
  have n40c : (2 : Int) * 5 * 2 * 2 = 40 := rfl
  have n40d : (5 : Int) * 2 * 2 * 2 = 40 := rfl
  have n16 : (2 : Int) * 2 * 2 * 2 = 16 := rfl
  simp only [n625, n250a, n250b, n250c, n250d, n100a, n100b, n100c, n100d, n100e, n100f,
    n40a, n40b, n40c, n40d, n16]
  simp only [Int.mul_add]
  omega

private theorem localizing_sos_5var (c0 u0 u1 u2 u3 : Int) :
    let F4 : Bool → Bool → Bool → Bool → Int := fun b0 b1 b2 b3 =>
      let w := 3 - (if b0 then 1 else 0) - (if b1 then 1 else 0) - (if b2 then 1 else 0) - (if b3 then 1 else 0)
      let val := c0 + (if b0 then u0 else 0) + (if b1 then u1 else 0) + (if b2 then u2 else 0) + (if b3 then u3 else 0)
      w * (val * val)
    0 ≤ 625 * F4 false false false false
      + 250 * (F4 true false false false + F4 false true false false +
               F4 false false true false + F4 false false false true)
      + 100 * (F4 true true false false + F4 true false true false + F4 true false false true +
               F4 false true true false + F4 false true false true + F4 false false true true)
      + 40 * (F4 true true true false + F4 true true false true +
              F4 true false true true + F4 false true true true)
      + 16 * F4 true true true true := by
  intro F4
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 13)
  rw [Int.mul_zero]
  let S := u0 + u1 + u2 + u3
  have hsos : 0 ≤ 7 * ((91 * c0 + 16 * S) * (91 * c0 + 16 * S) + (15 * S) * (15 * S)
      + 325 * ((u0 - u1) * (u0 - u1) + (u0 - u2) * (u0 - u2) + (u0 - u3) * (u0 - u3)
             + (u1 - u2) * (u1 - u2) + (u1 - u3) * (u1 - u3) + (u2 - u3) * (u2 - u3))) := by
    have s0 := sq_nonneg (91 * c0 + 16 * S)
    have s1 := sq_nonneg (15 * S)
    have d01 := sq_nonneg (u0 - u1); have d02 := sq_nonneg (u0 - u2); have d03 := sq_nonneg (u0 - u3)
    have d12 := sq_nonneg (u1 - u2); have d13 := sq_nonneg (u1 - u3); have d23 := sq_nonneg (u2 - u3)
    omega
  have hid : 13 * (625 * F4 false false false false
      + 250 * (F4 true false false false + F4 false true false false +
               F4 false false true false + F4 false false false true)
      + 100 * (F4 true true false false + F4 true false true false + F4 true false false true +
               F4 false true true false + F4 false true false true + F4 false false true true)
      + 40 * (F4 true true true false + F4 true true false true +
              F4 true false true true + F4 false true true true)
      + 16 * F4 true true true true) =
    7 * ((91 * c0 + 16 * S) * (91 * c0 + 16 * S) + (15 * S) * (15 * S)
      + 325 * ((u0 - u1) * (u0 - u1) + (u0 - u2) * (u0 - u2) + (u0 - u3) * (u0 - u3)
             + (u1 - u2) * (u1 - u2) + (u1 - u3) * (u1 - u3) + (u2 - u3) * (u2 - u3))) := by
    dsimp only [F4, S]
    simp only [↓reduceIte, Bool.false_eq_true, Int.add_zero]
    have hsq2 : ∀ a b : Int, (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := fun a b => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have hsqsub : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := fun a b => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have hsq3 : ∀ a b c : Int, (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + 2 * (a * b) + 2 * (a * c) + 2 * (b * c) := fun a b c => by
      rw [hsq2 (a + b) c, hsq2 a b, Int.add_mul]; omega
    have hsq4 : ∀ a b c d : Int, (a + b + c + d) * (a + b + c + d) =
        a * a + b * b + c * c + d * d + 2 * (a * b) + 2 * (a * c) + 2 * (a * d) +
        2 * (b * c) + 2 * (b * d) + 2 * (c * d) := fun a b c d => by
      rw [hsq2 (a + b + c) d, hsq3 a b c, Int.add_mul, Int.add_mul]; omega
    have hsq5 : ∀ a b c d e : Int, (a + b + c + d + e) * (a + b + c + d + e) =
        a * a + b * b + c * c + d * d + e * e + 2 * (a * b) + 2 * (a * c) + 2 * (a * d) + 2 * (a * e) +
        2 * (b * c) + 2 * (b * d) + 2 * (b * e) + 2 * (c * d) + 2 * (c * e) + 2 * (d * e) := fun a b c d e => by
      rw [hsq2 (a + b + c + d) e, hsq4 a b c d, Int.add_mul, Int.add_mul, Int.add_mul]; omega
    simp only [hsq5, hsq4, hsq3, hsq2, hsqsub]
    have m1 : (91 * c0) * (91 * c0) = 8281 * (c0 * c0) := by ac_rfl
    have m2 : (16 * (u0 + u1 + u2 + u3)) * (16 * (u0 + u1 + u2 + u3)) =
        256 * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by
      have : (16 : Int) * 16 = 256 := rfl
      calc (16 * (u0 + u1 + u2 + u3)) * (16 * (u0 + u1 + u2 + u3))
          = (16 * 16) * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by ac_rfl
        _ = 256 * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by rw [this]
    have m3 : (15 * (u0 + u1 + u2 + u3)) * (15 * (u0 + u1 + u2 + u3)) =
        225 * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by
      have : (15 : Int) * 15 = 225 := rfl
      calc (15 * (u0 + u1 + u2 + u3)) * (15 * (u0 + u1 + u2 + u3))
          = (15 * 15) * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by ac_rfl
        _ = 225 * ((u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)) := by rw [this]
    have m4 : (91 * c0) * (16 * (u0 + u1 + u2 + u3)) =
        1456 * (c0 * u0 + c0 * u1 + c0 * u2 + c0 * u3) := by
      have : (91 : Int) * 16 = 1456 := rfl
      calc (91 * c0) * (16 * (u0 + u1 + u2 + u3))
          = (91 * 16) * (c0 * (u0 + u1 + u2 + u3)) := by ac_rfl
        _ = 1456 * (c0 * u0 + c0 * u1 + c0 * u2 + c0 * u3) := by
            rw [this]; simp only [Int.mul_add]
    rw [m1, m2, m3, m4, hsq4 u0 u1 u2 u3]
    omega
  omega

theorem lasserre2_H4_localized_psd (N p d : Nat) (hd : 0 < d) (hbd : p + 3 * d < N)
    (v : List Nat → Int) :
    0 ≤ localizingQuad4 N p (p + d) (p + 2 * d) (p + 3 * d) (muAllLevel 2 7 4 2) v := by
  let e0 := p; let e1 := p + d; let e2 := p + 2 * d; let e3 := p + 3 * d
  have hbern_eq : localizingQuad4 N e0 e1 e2 e3 (muAllLevel 2 7 4 2) v =
      localizingQuad4 N e0 e1 e2 e3 (muBern 2 7 2) v := by
    unfold localizingQuad4
    apply sumList_congr; intro I hI
    obtain ⟨_, hIlen, _⟩ := (mem_subsetsUpTo_iff N 1 I).mp hI
    apply sumList_congr; intro J hJ
    obtain ⟨_, hJlen, _⟩ := (mem_subsetsUpTo_iff N 1 J).mp hJ
    have hIJ : (mergeSorted I J).length ≤ 2 := by have := mergeSorted_length_le I J; omega
    have hlt4 : ∀ S : List Nat, S.length ≤ 3 → muAllLevel 2 7 4 2 S = muBern 2 7 2 S := by
      intro S hS; unfold muAllLevel
      have hne : (S.length == 4) = false := by simp; omega
      simp [hne]
    rw [hlt4 _ (by omega),
        hlt4 _ (by have := mergeSorted_length_le (mergeSorted I J) [e0]; simp at this; omega),
        hlt4 _ (by have := mergeSorted_length_le (mergeSorted I J) [e1]; simp at this; omega),
        hlt4 _ (by have := mergeSorted_length_le (mergeSorted I J) [e2]; simp at this; omega),
        hlt4 _ (by have := mergeSorted_length_le (mergeSorted I J) [e3]; simp at this; omega)]
  rw [hbern_eq]
  have h7N_pos : (0 : Int) < (7 : Int) ^ N := int_pow_pos (by decide) N
  apply Int.le_of_mul_le_mul_left _ h7N_pos; rw [Int.mul_zero]
  let g : (Nat → Bool) → Int := fun x =>
    3 - (if x e0 then 1 else 0) - (if x e1 then 1 else 0) - (if x e2 then 1 else 0) - (if x e3 then 1 else 0)
  let F : (Nat → Bool) → Int := fun x =>
    49 * sumList (subsetsUpTo N 1) (fun I => v I * monom I x)
  have heq_exp : bernExpect 2 7 N (fun x => g x * (F x * F x)) =
      (7 : Int) ^ N * localizingQuad4 N e0 e1 e2 e3 (muBern 2 7 2) v := by
    have hpt : ∀ x, g x * (F x * F x) =
        sumList (subsetsUpTo N 1) (fun I =>
          sumList (subsetsUpTo N 1) (fun J =>
            (2401 * (v I * v J)) *
              (3 * monom (mergeSorted I J) x
                - monom (mergeSorted (mergeSorted I J) [e0]) x
                - monom (mergeSorted (mergeSorted I J) [e1]) x
                - monom (mergeSorted (mergeSorted I J) [e2]) x
                - monom (mergeSorted (mergeSorted I J) [e3]) x))) := by
      intro x; dsimp only [F, g]
      have hsq : (49 * sumList (subsetsUpTo N 1) (fun I => v I * monom I x)) *
          (49 * sumList (subsetsUpTo N 1) (fun I => v I * monom I x)) =
          2401 * (sumList (subsetsUpTo N 1) (fun I => v I * monom I x) *
            sumList (subsetsUpTo N 1) (fun I => v I * monom I x)) := by
        have : (49 : Int) * 49 = 2401 := rfl; rw [← this]; ac_rfl
      rw [hsq, ← sumList_mul_right, ← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro J _
      simp only [monom_merge, monom_cons, monom_nil, Int.mul_one]
      let M := monom I x * monom J x
      let x0 : Int := if x e0 then 1 else 0
      let x1 : Int := if x e1 then 1 else 0
      let x2 : Int := if x e2 then 1 else 0
      let x3 : Int := if x e3 then 1 else 0
      have hL1 : v I * monom I x * (v J * monom J x) = v I * v J * M := by dsimp only [M]; ac_rfl
      rw [hL1]
      change (3 - x0 - x1 - x2 - x3) * (2401 * (v I * v J * M)) =
        2401 * (v I * v J) * (3 * M - M * x0 - M * x1 - M * x2 - M * x3)
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul,
        Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a0 : 3 * (2401 * (v I * v J * M)) = 2401 * (v I * v J) * (3 * M) := by ac_rfl
      have a1 : x0 * (2401 * (v I * v J * M)) = 2401 * (v I * v J) * (M * x0) := by ac_rfl
      have a2 : x1 * (2401 * (v I * v J * M)) = 2401 * (v I * v J) * (M * x1) := by ac_rfl
      have a3 : x2 * (2401 * (v I * v J * M)) = 2401 * (v I * v J) * (M * x2) := by ac_rfl
      have a4 : x3 * (2401 * (v I * v J * M)) = 2401 * (v I * v J) * (M * x3) := by ac_rfl
      rw [a0, a1, a2, a3, a4]
    rw [bernExpect_congr 2 7 N hpt, bernExpect_sumList]
    unfold localizingQuad4; rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    obtain ⟨hIs, hIlen, hIlt⟩ := (mem_subsetsUpTo_iff N 1 I).mp hI
    rw [bernExpect_sumList, ← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨hJs, hJlen, hJlt⟩ := (mem_subsetsUpTo_iff N 1 J).mp hJ
    rw [bernExpect_mul_const, bernExpect_sub, bernExpect_sub, bernExpect_sub, bernExpect_sub, bernExpect_mul_const]
    have hterm : ∀ S : List Nat, IsStrictlySorted S → S.length ≤ 3 → (∀ x ∈ S, x < N) →
        2401 * bernExpect 2 7 N (monom S) = (7 : Int) ^ N * muBern 2 7 2 S := by
      intro S hSs hSlen hSlt
      rw [bernExpect_monom 2 7 N S hSs.nodup hSlt]
      unfold muBern
      have hSN : S.length ≤ N := by
        have := nodup_length_le_of_subset S (List.range N) hSs.nodup
          (fun x hx => List.mem_range.mpr (hSlt x hx))
        rwa [List.length_range] at this
      have h74 : (2401 : Int) = (7 : Int) ^ 4 := rfl
      have hbp : (7 : Int) ^ 4 * (7 : Int) ^ (N - S.length) = (7 : Int) ^ N * (7 : Int) ^ (4 - S.length) := by
        rw [← Int.pow_add, ← Int.pow_add]; congr 1; omega
      rw [h74]
      calc (7 : Int) ^ 4 * ((2 : Int) ^ S.length * (7 : Int) ^ (N - S.length))
          = ((7 : Int) ^ 4 * (7 : Int) ^ (N - S.length)) * (2 : Int) ^ S.length := by ac_rfl
        _ = ((7 : Int) ^ N * (7 : Int) ^ (4 - S.length)) * (2 : Int) ^ S.length := by rw [hbp]
        _ = (7 : Int) ^ N * ((2 : Int) ^ S.length * (7 : Int) ^ (4 - S.length)) := by ac_rfl
    have hMs := mergeSorted_sorted hIs hJs
    have hMlen : (mergeSorted I J).length ≤ 2 := by have := mergeSorted_length_le I J; omega
    have hMlt : ∀ x ∈ mergeSorted I J, x < N := fun x hx => by
      rcases (mem_mergeSorted I J x).mp hx with h1 | h2
      · exact hIlt x h1
      · exact hJlt x h2
    have hS0 := hterm (mergeSorted I J) hMs (by omega) hMlt
    have hSe : ∀ u : Nat, u < N →
        2401 * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [u])) =
        (7 : Int) ^ N * muBern 2 7 2 (mergeSorted (mergeSorted I J) [u]) := fun u hu =>
      hterm _ (mergeSorted_sorted hMs trivial)
        (by have := mergeSorted_length_le (mergeSorted I J) [u]; simp at this; omega)
        (fun x hx => by
          rcases (mem_mergeSorted (mergeSorted I J) [u] x).mp hx with h1 | h2
          · exact hMlt x h1
          · simp at h2; omega)
    have hS1 := hSe e0 (by omega); have hS2 := hSe e1 (by omega)
    have hS3 := hSe e2 (by omega); have hS4 := hSe e3 (by omega)
    simp only [Int.mul_sub]
    have r0 : 2401 * (v I * v J) * (3 * bernExpect 2 7 N (monom (mergeSorted I J))) =
        (7 : Int) ^ N * (v I * v J * (3 * muBern 2 7 2 (mergeSorted I J))) := by
      have : 2401 * (v I * v J) * (3 * bernExpect 2 7 N (monom (mergeSorted I J))) =
          v I * v J * (3 * (2401 * bernExpect 2 7 N (monom (mergeSorted I J)))) := by ac_rfl
      rw [this, hS0]; ac_rfl
    have r1 : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e0])) =
        (7 : Int) ^ N * (v I * v J * muBern 2 7 2 (mergeSorted (mergeSorted I J) [e0])) := by
      have : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e0])) =
          v I * v J * (2401 * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e0]))) := by ac_rfl
      rw [this, hS1]; ac_rfl
    have r2 : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e1])) =
        (7 : Int) ^ N * (v I * v J * muBern 2 7 2 (mergeSorted (mergeSorted I J) [e1])) := by
      have : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e1])) =
          v I * v J * (2401 * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e1]))) := by ac_rfl
      rw [this, hS2]; ac_rfl
    have r3 : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e2])) =
        (7 : Int) ^ N * (v I * v J * muBern 2 7 2 (mergeSorted (mergeSorted I J) [e2])) := by
      have : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e2])) =
          v I * v J * (2401 * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e2]))) := by ac_rfl
      rw [this, hS3]; ac_rfl
    have r4 : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e3])) =
        (7 : Int) ^ N * (v I * v J * muBern 2 7 2 (mergeSorted (mergeSorted I J) [e3])) := by
      have : 2401 * (v I * v J) * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e3])) =
          v I * v J * (2401 * bernExpect 2 7 N (monom (mergeSorted (mergeSorted I J) [e3]))) := by ac_rfl
      rw [this, hS4]; ac_rfl
    rw [r0, r1, r2, r3, r4]
  rw [← heq_exp]
  have hF_lin : ∀ x, F x = 49 * (v [] + sumList (List.range N) (fun i => v [i] * (if x i then 1 else 0))) := by
    intro x; dsimp only [F]; congr 1
    have hsub1 : subsetsUpTo N 1 = [] :: (List.range N).map (fun i => [i]) := by
      unfold subsetsUpTo
      have hr : List.range 2 = [0, 1] := rfl
      rw [hr, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [subsetsOfSize, List.cons_append, List.nil_append]
      exact congrArg (List.cons []) (subsetsOfSize_one_eq N)
    rw [hsub1, sumList_cons, monom_nil, Int.mul_one, sumList_map]
    congr 1
  let outIdx := (List.range N).filter (fun i => i != e0 && i != e1 && i != e2 && i != e3)
  let c_out : Int := sumList outIdx (fun i => v [i])
  let A : (Nat → Bool) → Int := fun x =>
    343 * v [] + 98 * c_out
    + 343 * v [e0] * (if x e0 then 1 else 0)
    + 343 * v [e1] * (if x e1 then 1 else 0)
    + 343 * v [e2] * (if x e2 then 1 else 0)
    + 343 * v [e3] * (if x e3 then 1 else 0)
  let B : (Nat → Bool) → Int := fun x =>
    49 * sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x)
  have h7F : ∀ x, 7 * F x = A x + B x := by
    intro x; rw [hF_lin x]
    have hsplit_range : ∀ f : Nat → Int,
        sumList (List.range N) f = f e0 + f e1 + f e2 + f e3 + sumList outIdx f := by
      intro f
      have hpart : ∀ (L' : List Nat),
          sumList L' f =
            sumList (L'.filter (fun i => !(i != e0 && i != e1 && i != e2 && i != e3))) f +
            sumList (L'.filter (fun i => i != e0 && i != e1 && i != e2 && i != e3)) f := by
        intro L'; induction L' with
        | nil => simp [sumList_nil]
        | cons a xs ihL =>
          rw [sumList_cons, List.filter_cons, List.filter_cons]
          cases (a != e0 && a != e1 && a != e2 && a != e3) <;> simp [sumList_cons, ihL] <;> omega
      rw [hpart (List.range N)]
      let F4 := (List.range N).filter (fun i => !(i != e0 && i != e1 && i != e2 && i != e3))
      have hF4_nod : F4.Nodup := nodup_filter_list _ List.nodup_range
      have hF4_mem : ∀ z, z ∈ F4 ↔ z ∈ [e0, e1, e2, e3] := by
        intro z; dsimp only [F4]; rw [List.mem_filter]
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨_, h⟩; rcases h with ((h | h) | h) | h <;> simp [h]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨List.mem_range.mpr (by omega), by left; left; left; rfl⟩
          · exact ⟨List.mem_range.mpr (by omega), by left; left; right; rfl⟩
          · exact ⟨List.mem_range.mpr (by omega), by left; right; rfl⟩
          · exact ⟨List.mem_range.mpr (by omega), by right; rfl⟩
      have herase_sum : ∀ (M : List Nat) (u : Nat), M.Nodup → u ∈ M →
          sumList M f = f u + sumList (M.erase u) f := by
        intro M u hMnd huM
        induction M with
        | nil => cases huM
        | cons a xs ihM =>
          have ⟨ha, hxs⟩ := List.nodup_cons.mp hMnd
          rw [sumList_cons]
          cases huM with
          | head => simp [List.erase_cons_head]
          | tail _ hux =>
            have hne : (a == u) = false := beq_false_of_ne (fun h => ha (h ▸ hux))
            rw [List.erase_cons_tail (by simp [hne]), sumList_cons, ihM hxs hux]; omega
      have he0_in : e0 ∈ F4 := (hF4_mem e0).mpr (by simp)
      have hF4eq : sumList F4 f = f e0 + f e1 + f e2 + f e3 := by
        rw [herase_sum F4 e0 hF4_nod he0_in]
        let F3 := F4.erase e0
        have hF3_nod : F3.Nodup := nodup_erase_list e0 hF4_nod
        have he1_in : e1 ∈ F3 := (List.mem_erase_of_ne (by omega)).mpr ((hF4_mem e1).mpr (by simp))
        rw [herase_sum F3 e1 hF3_nod he1_in]
        let F2 := F3.erase e1
        have hF2_nod : F2.Nodup := nodup_erase_list e1 hF3_nod
        have he2_in : e2 ∈ F2 := (List.mem_erase_of_ne (by omega)).mpr
          ((List.mem_erase_of_ne (by omega)).mpr ((hF4_mem e2).mpr (by simp)))
        rw [herase_sum F2 e2 hF2_nod he2_in]
        let F1 := F2.erase e2
        have hF1_nod : F1.Nodup := nodup_erase_list e2 hF2_nod
        have he3_in : e3 ∈ F1 := (List.mem_erase_of_ne (by omega)).mpr
          ((List.mem_erase_of_ne (by omega)).mpr
            ((List.mem_erase_of_ne (by omega)).mpr ((hF4_mem e3).mpr (by simp))))
        rw [herase_sum F1 e3 hF1_nod he3_in]
        have hF0_nil : F1.erase e3 = [] := by
          cases h0 : F1.erase e3 with
          | nil => rfl
          | cons z _ =>
            have hz : z ∈ F1.erase e3 := h0 ▸ List.mem_cons_self ..
            have hz3 : z ≠ e3 := fun h => absurd (h ▸ hz) (not_mem_erase_of_nodup hF1_nod)
            have hz1 : z ∈ F1 := List.mem_of_mem_erase hz
            have hz2' : z ≠ e2 := fun h => absurd (h ▸ hz1) (not_mem_erase_of_nodup hF2_nod)
            have hz2 : z ∈ F2 := List.mem_of_mem_erase hz1
            have hz1' : z ≠ e1 := fun h => absurd (h ▸ hz2) (not_mem_erase_of_nodup hF3_nod)
            have hz3_m : z ∈ F3 := List.mem_of_mem_erase hz2
            have hz0' : z ≠ e0 := fun h => absurd (h ▸ hz3_m) (not_mem_erase_of_nodup hF4_nod)
            have hz4 : z ∈ F4 := List.mem_of_mem_erase hz3_m
            have hmem := (hF4_mem z).mp hz4
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> omega
        rw [hF0_nil, sumList_nil]; omega
      change sumList F4 f + sumList outIdx f = f e0 + f e1 + f e2 + f e3 + sumList outIdx f
      rw [hF4eq]
    rw [hsplit_range]
    dsimp only [A, B, c_out]
    have hout_eq : 7 * sumList outIdx (fun i => v [i] * (if x i then 1 else 0)) =
        2 * sumList outIdx (fun i => v [i]) + sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x) := by
      rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
      apply sumList_congr; intro i _
      simp only [orthPoly_cons, orthPoly_nil, Int.mul_one]
      cases x i <;> simp <;> omega
    have hmul49 : 7 * (49 * (v [] + (v [e0] * (if x e0 then 1 else 0) +
        v [e1] * (if x e1 then 1 else 0) + v [e2] * (if x e2 then 1 else 0) +
        v [e3] * (if x e3 then 1 else 0) + sumList outIdx (fun i => v [i] * (if x i then 1 else 0))))) =
        343 * v [] + 343 * v [e0] * (if x e0 then 1 else 0) +
        343 * v [e1] * (if x e1 then 1 else 0) + 343 * v [e2] * (if x e2 then 1 else 0) +
        343 * v [e3] * (if x e3 then 1 else 0) +
        49 * (7 * sumList outIdx (fun i => v [i] * (if x i then 1 else 0))) := by
      simp only [Int.mul_add]
      have a0 : 7 * (49 * v []) = 343 * v [] := by omega
      have a1 : 7 * (49 * (v [e0] * (if x e0 then 1 else 0))) = 343 * v [e0] * (if x e0 then 1 else 0) := by
        cases x e0 <;> simp <;> omega
      have a2 : 7 * (49 * (v [e1] * (if x e1 then 1 else 0))) = 343 * v [e1] * (if x e1 then 1 else 0) := by
        cases x e1 <;> simp <;> omega
      have a3 : 7 * (49 * (v [e2] * (if x e2 then 1 else 0))) = 343 * v [e2] * (if x e2 then 1 else 0) := by
        cases x e2 <;> simp <;> omega
      have a4 : 7 * (49 * (v [e3] * (if x e3 then 1 else 0))) = 343 * v [e3] * (if x e3 then 1 else 0) := by
        cases x e3 <;> simp <;> omega
      have a5 : 7 * (49 * sumList outIdx (fun i => v [i] * (if x i then 1 else 0))) =
          49 * (7 * sumList outIdx (fun i => v [i] * (if x i then 1 else 0))) := by ac_rfl
      omega
    rw [hmul49, hout_eq, Int.mul_add]
    have : 49 * (2 * sumList outIdx (fun i => v [i])) = 98 * sumList outIdx (fun i => v [i]) := by omega
    omega
  apply Int.le_of_mul_le_mul_left _ (by decide : (0 : Int) < 49)
  rw [Int.mul_zero, ← bernExpect_mul_const]
  have h49eq : ∀ x, 49 * (g x * (F x * F x)) =
      g x * (A x * A x) + 2 * (g x * A x * B x) + g x * (B x * B x) := by
    intro x
    have h1 : 49 * (g x * (F x * F x)) = g x * ((7 * F x) * (7 * F x)) := by
      have : (7 : Int) * 7 = 49 := rfl; rw [← this]; ac_rfl
    rw [h1, h7F x]
    have hsq : ∀ u w : Int, (u + w) * (u + w) = u * u + 2 * (u * w) + w * w := fun u w => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm w u]; omega
    rw [hsq (A x) (B x), Int.mul_add, Int.mul_add]
    have : g x * (2 * (A x * B x)) = 2 * (g x * A x * B x) := by ac_rfl
    rw [this]
  rw [bernExpect_congr 2 7 N h49eq, bernExpect_add, bernExpect_add, bernExpect_mul_const]
  have hout_spec : ∀ i ∈ outIdx, i < N ∧ i ≠ e0 ∧ i ≠ e1 ∧ i ≠ e2 ∧ i ≠ e3 := by
    intro i hi
    have hf := List.mem_filter.mp hi
    have hlt := List.mem_range.mp hf.1
    have hb := hf.2
    simp only [Bool.and_eq_true, bne_iff_ne] at hb
    exact ⟨hlt, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩
  have hg_indep : ∀ i ∈ outIdx, ∀ x b0, g (fun u => if u = i then b0 else x u) = g x := by
    intro i hi x b0; obtain ⟨_, h0, h1, h2, h3⟩ := hout_spec i hi; dsimp only [g]
    have n0 : e0 ≠ i := h0.symm; have n1 : e1 ≠ i := h1.symm
    have n2 : e2 ≠ i := h2.symm; have n3 : e3 ≠ i := h3.symm
    simp [n0, n1, n2, n3]
  have hA_indep : ∀ i ∈ outIdx, ∀ x b0, A (fun u => if u = i then b0 else x u) = A x := by
    intro i hi x b0; obtain ⟨_, h0, h1, h2, h3⟩ := hout_spec i hi; dsimp only [A]
    have n0 : e0 ≠ i := h0.symm; have n1 : e1 ≠ i := h1.symm
    have n2 : e2 ≠ i := h2.symm; have n3 : e3 ≠ i := h3.symm
    simp [n0, n1, n2, n3]
  have hcross_zero : bernExpect 2 7 N (fun x => g x * A x * B x) = 0 := by
    have hpt : ∀ x, g x * A x * B x = sumList outIdx (fun i => (49 * v [i]) * ((g x * A x) * orthPoly 2 7 [i] x)) := by
      intro x; dsimp only [B]
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro i _; ac_rfl
    rw [bernExpect_congr 2 7 N hpt, bernExpect_sumList]
    apply sumList_eq_zero; intro i hi
    rw [bernExpect_mul_const]
    have hz := bernExpect_2_7_orth1 N (fun x => g x * A x) i (hout_spec i hi).1
      (fun x b0 => by rw [hg_indep i hi x b0, hA_indep i hi x b0])
    rw [hz, Int.mul_zero]
  have hEg_nonneg : 0 ≤ bernExpect 2 7 N g := by
    have hg_eq : bernExpect 2 7 N g =
        3 * bernExpect 2 7 N (monom []) - bernExpect 2 7 N (monom [e0])
        - bernExpect 2 7 N (monom [e1]) - bernExpect 2 7 N (monom [e2]) - bernExpect 2 7 N (monom [e3]) := by
      have hpt : ∀ x, g x = 3 * monom [] x - monom [e0] x - monom [e1] x - monom [e2] x - monom [e3] x := by
        intro x; dsimp only [g]; simp [monom_nil, monom_cons]
      rw [bernExpect_congr 2 7 N hpt, bernExpect_sub, bernExpect_sub, bernExpect_sub, bernExpect_sub, bernExpect_mul_const]
    rw [hg_eq, bernExpect_monom 2 7 N [] List.nodup_nil (fun _ h => nomatch h)]
    have hs : ∀ u, u < N → bernExpect 2 7 N (monom [u]) = 2 * (7 : Int) ^ (N - 1) := by
      intro u hu
      have := bernExpect_monom 2 7 N [u] (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) (fun x hx => by simp at hx; omega)
      simpa using this
    rw [hs e0 (by omega), hs e1 (by omega), hs e2 (by omega), hs e3 (by omega)]
    simp only [List.length_nil, Int.pow_zero, Int.one_mul, Nat.sub_zero]
    have h7pow : (7 : Int) ^ N = 7 * (7 : Int) ^ (N - 1) := by
      have h1 : N = (N - 1) + 1 := by omega
      conv => lhs; rw [h1, Int.pow_succ]
      exact Int.mul_comm _ _
    rw [h7pow]
    have hnn : (0 : Int) ≤ (7 : Int) ^ (N - 1) := Int.pow_nonneg (by decide)
    omega
  have hB2_nonneg : 0 ≤ bernExpect 2 7 N (fun x => g x * (B x * B x)) := by
    have hpt : ∀ x, g x * (B x * B x) =
        sumList outIdx (fun i => sumList outIdx (fun j =>
          (2401 * (v [i] * v [j])) * (g x * (orthPoly 2 7 [i] x * orthPoly 2 7 [j] x)))) := by
      intro x; dsimp only [B]
      have h1 : g x * ((49 * sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x)) *
          (49 * sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x))) =
          (2401 * g x) * (sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x) *
            sumList outIdx (fun i => v [i] * orthPoly 2 7 [i] x)) := by
        have : (49 : Int) * 49 = 2401 := rfl; rw [← this]; ac_rfl
      rw [h1, ← sumList_mul_right, ← sumList_mul_left]
      apply sumList_congr; intro i _
      rw [← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro j _; ac_rfl
    rw [bernExpect_congr 2 7 N hpt, bernExpect_sumList]
    apply sumList_nonneg; intro i hi
    rw [bernExpect_sumList]
    have hout_nod : outIdx.Nodup := nodup_filter_list _ List.nodup_range
    have hinner : sumList outIdx (fun j =>
        bernExpect 2 7 N (fun x => (2401 * (v [i] * v [j])) * (g x * (orthPoly 2 7 [i] x * orthPoly 2 7 [j] x)))) =
        sumList outIdx (fun j => if j = i then (2401 * (v [i] * v [j])) * (10 * bernExpect 2 7 N g) else 0) := by
      apply sumList_congr; intro j hj
      rw [bernExpect_mul_const, bernExpect_2_7_orth2 N g i j (hout_spec i hi).1 (hout_spec j hj).1
        (hg_indep i hi) (hg_indep j hj)]
      by_cases heq : j = i
      · subst heq; simp
      · have hne : i ≠ j := fun h => heq h.symm; simp [heq, hne]
    rw [hinner, sumList_single hout_nod hi]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (sq_nonneg _))
      (Int.mul_nonneg (by decide) hEg_nonneg)
  have hA2_nonneg : 0 ≤ bernExpect 2 7 N (fun x => g x * (A x * A x)) := by
    let c0 := 343 * v [] + 98 * c_out
    let u0 := 343 * v [e0]; let u1 := 343 * v [e1]; let u2 := 343 * v [e2]; let u3 := 343 * v [e3]
    let F4 : Bool → Bool → Bool → Bool → Int := fun b0 b1 b2 b3 =>
      let w := 3 - (if b0 then 1 else 0) - (if b1 then 1 else 0) - (if b2 then 1 else 0) - (if b3 then 1 else 0)
      let val := c0 + (if b0 then u0 else 0) + (if b1 then u1 else 0) + (if b2 then u2 else 0) + (if b3 then u3 else 0)
      w * (val * val)
    have hmatch : ∀ x, g x * (A x * A x) = F4 (x e0) (x e1) (x e2) (x e3) := by
      intro x; dsimp only [F4, g, A, c0, u0, u1, u2, u3]
      cases x e0 <;> cases x e1 <;> cases x e2 <;> cases x e3 <;> simp <;>
        (congr 1; congr 1 <;> omega)
    rw [bernExpect_congr 2 7 N hmatch,
      bernExpect_2_7_four_var N e0 e1 e2 e3 F4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]
    exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (localizing_sos_5var c0 u0 u1 u2 u3)
  omega

end LasserreAllLevelBarrier
