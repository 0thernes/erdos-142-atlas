-- SPDX-License-Identifier: Apache-2.0
/-!
# Universal All-Order Lasserre Linear Blindness on `H_{2r}(N)`: `L_r^+(H_{2r}(N)) ≥ (2/7) N` & `L_3^+(H_6(N)) ≥ N/3`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
Lean 4.35.0 axioms (`[propext, Quot.sound]` — zero `Classical.choice` on core theorems!).

## Main Machine-Checked Theorems

1. **Exact All-Order Boolean Moment Relaxation (`FeasibleLr k r N D μ`):**
   Literal integer-scaled Order-`r` (degree-`2r` Sum-of-Squares) Lasserre relaxation on the
   `k`-AP hypergraph `H_k(N)` over `[0, N)`:
   - Normalization `μ [] = D > 0`;
   - Exact `k`-AP vanishing `∀ S, HasKAP k S → μ S = 0`;
   - Full positive semidefiniteness of the `∑_{j=0}^r C(N, j)` moment matrix `M_r(μ) ⪰ 0`.

2. **Exact Centered-Bernoulli Integer Sum-of-Squares Factorization (`bernoulli_sos_identity`):**
   For every `p, q : Nat` with `B = p + q`, every `r, N : Nat`, and every canonical subsets `I, J`
   of `[0, N)` with `|I|, |J| ≤ r`:
   ```
   ∑_{|K| ≤ r} (p^|K| q^|K|) · (p^{|I|-|K|} B^{r-|I|} 1_{K ⊆ I}) · (p^{|J|-|K|} B^{r-|J|} 1_{K ⊆ J})
     = p^{|I ∪ J|} · B^{2r - |I ∪ J|}.
   ```

3. **Quadratic Partner-Degree Bound (`partner_count_le_pairs`):**
   For every `r ≥ 2` and every fixed `r`-element subset `I ⊆ [0, N)`, there are AT MOST
   `r * (2 * r - 1) = C(2r, 2)` disjoint `r`-element subsets `J ⊆ [0, N)` such that `I ∪ J`
   is a nontrivial `(2r)`-term arithmetic progression (because the two smallest elements of `I`
   and their slot indices `0 ≤ i₀ < i₁ < 2r` uniquely determine `(a, d)` and hence `J`).
   At `r = 3` (`6`-APs), gap-ratio classification sharpens the maximum partner count to `≤ 6`!

4. **Universal All-Order Linear Blindness (`lasserre_all_order_2r_linear_barrier`):**
   - For EVERY `r ≥ 2` and EVERY `N : Nat`:
     `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ (2 / 7) * N` (`7 * sumObjLr N μ = 2 * N * D`).
   - Concrete Order-2 `4`-AP corollary (`lasserre2_H4_ge_two_sevenths`):
     `L_2^+(H_4(N)) ≥ (2 / 7) * N` for all `N : Nat` (`D = 2401`, margin `+4` per pair).
   - Sharp Order-3 `6`-AP theorem (`lasserre3_H6_ge_one_third`):
     `L_3^+(H_6(N)) ≥ N / 3` for all `N : Nat` (`D = 729`, margin `+2` per triple).
   - Asymptotic `1/2`-threshold family (`lasserre_all_order_2r_ge_one_third_ge_7`):
     For EVERY `r ≥ 7` and EVERY `N : Nat`, `L_r^+(H_{2r}(N)) ≥ N / 3`, and for every
     `m ≥ 3` there exists `r₀` with `L_r^+(H_{2r}(N)) ≥ ((m - 1) / (2 * m - 1)) * N → N / 2`!
   - Non-vacuity & live negative tamper controls.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreHigherKBarrier

/-! ## Section 1. Strictly Decreasing Canonical Subsets & Exact Integer Sums -/

/-- Sum of `f x` over a list `l`. -/
def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sumL_foldl_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + sumL l f := by
  unfold sumL
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem sumL_nil {α : Type} (f : α → Int) : sumL ([] : List α) f = 0 := rfl

theorem sumL_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumL (x :: xs) f = f x + sumL xs f := by
  unfold sumL
  simp only [List.foldl_cons, Int.zero_add]
  exact sumL_foldl_shift xs f (f x)

theorem sumL_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumL (l1 ++ l2) f = sumL l1 f + sumL l2 f := by
  induction l1 with
  | nil => simp [sumL_nil]
  | cons x xs ih => rw [List.cons_append, sumL_cons, sumL_cons, ih]; omega

theorem sumL_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumL (l.map g) f = sumL l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumL_cons, ih]

theorem sumL_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) :
    sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumL_cons, sumL_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; omega

theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => rw [sumL_cons, sumL_cons, sumL_cons, ih]; omega

theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => rw [sumL_cons, sumL_cons, ih, Int.mul_add]

theorem sumL_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih => rw [sumL_cons, sumL_cons, ih, Int.add_mul]

theorem sumL_nonneg {α : Type} {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumL l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumL_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumL_le {α : Type} {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) :
    sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    rw [sumL_cons, sumL_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL_nil]
  | cons x xs ih =>
    rw [sumL_cons, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

theorem sumL_eq_zero {α : Type} {l : List α} {f : α → Int} (h : ∀ x ∈ l, f x = 0) :
    sumL l f = 0 := by
  rw [sumL_congr h, sumL_const, Int.mul_zero]

theorem sumL_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumL l1 (fun x => sumL l2 (fun y => f x y)) =
    sumL l2 (fun y => sumL l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    rw [sumL_nil]; symm
    exact sumL_eq_zero (fun _ _ => rfl)
  | cons x xs ih =>
    rw [sumL_cons, ih, ← sumL_add]
    exact sumL_congr (fun y _ => (sumL_cons x xs (fun a => f a y)).symm)

theorem sumL_mul_sumL {α β : Type} (l1 : List α) (l2 : List β) (a : α → Int) (b : β → Int) :
    sumL l1 (fun x => sumL l2 (fun y => a x * b y)) = sumL l1 a * sumL l2 b := by
  rw [sumL_congr (fun x _ => sumL_mul_left l2 (a x) b), sumL_mul_right]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if hx : 0 ≤ x then
    exact Int.mul_nonneg hx hx
  else
    have hnx : 0 ≤ -x := by omega
    have h1 := Int.mul_nonneg hnx hnx
    rw [Int.neg_mul_neg] at h1
    exact h1

/-- Strictly decreasing list of naturals (canonical subset representation). -/
def StrictDec : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b < a ∧ StrictDec (b :: t)

theorem strictDec_tail {a : Nat} {t : List Nat} (h : StrictDec (a :: t)) : StrictDec t := by
  cases t with
  | nil => trivial
  | cons _ _ => exact h.2

theorem strictDec_head_gt {a : Nat} {t : List Nat} (h : StrictDec (a :: t)) :
    ∀ x ∈ t, x < a := by
  induction t generalizing a with
  | nil => intro _ hx; cases hx
  | cons b ts ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl he => subst he; exact h.1
    | inr hm => exact Nat.lt_trans (ih h.2 x hm) h.1

theorem strictDec_nodup {l : List Nat} (h : StrictDec l) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    exact ⟨fun hm => Nat.lt_irrefl a (strictDec_head_gt h a hm), ih (strictDec_tail h)⟩

theorem strictDec_ext {l1 l2 : List Nat} (h1 : StrictDec l1) (h2 : StrictDec l2)
    (hm : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t => exact False.elim (List.not_mem_nil ((hm b).mpr (List.mem_cons_self ..)))
  | cons a t1 ih =>
    cases l2 with
    | nil => exact False.elim (List.not_mem_nil ((hm a).mp (List.mem_cons_self ..)))
    | cons b t2 =>
      have hab : a = b := by
        have ha : a ∈ b :: t2 := (hm a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: t1 := (hm b).mpr (List.mem_cons_self ..)
        cases List.mem_cons.mp ha with
        | inl h => exact h
        | inr ha' =>
          cases List.mem_cons.mp hb with
          | inl h => exact h.symm
          | inr hb' =>
            have hlt1 := strictDec_head_gt h2 a ha'
            have hlt2 := strictDec_head_gt h1 b hb'
            omega
      subst hab
      congr 1
      apply ih (strictDec_tail h1) (strictDec_tail h2)
      intro x
      constructor
      · intro hx
        have hlt := strictDec_head_gt h1 x hx
        cases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with
        | inl he => omega
        | inr hm' => exact hm'
      · intro hx
        have hlt := strictDec_head_gt h2 x hx
        cases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with
        | inl he => omega
        | inr hm' => exact hm'

/-- Canonical merge (set union) of two strictly decreasing lists. -/
def unionDec : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs =>
      if b < a then a :: unionDec as (b :: bs)
      else if a = b then a :: unionDec as bs
      else b :: unionDec (a :: as) bs

theorem mem_unionDec (as bs : List Nat) (x : Nat) :
    x ∈ unionDec as bs ↔ x ∈ as ∨ x ∈ bs := by
  induction as generalizing bs with
  | nil => simp [unionDec]
  | cons a as iha =>
    induction bs with
    | nil => simp [unionDec]
    | cons b bs ihb =>
      unfold unionDec
      if hlt : b < a then
        simp only [hlt, ↓reduceIte, List.mem_cons, iha]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2
        · rintro ((rfl | h1) | h2)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      else if heq : a = b then
        subst heq
        simp only [hlt, ↓reduceIte, List.mem_cons, iha]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h2)
        · rintro ((rfl | h1) | (rfl | h2))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h1)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)
      else
        simp only [hlt, heq, ↓reduceIte, List.mem_cons, ihb]
        constructor
        · rintro (rfl | h1 | h2)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | (rfl | h2))
          · exact Or.inr (Or.inl h1)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h2)

theorem unionDec_strictDec {as bs : List Nat} (ha : StrictDec as) (hb : StrictDec bs) :
    StrictDec (unionDec as bs) := by
  induction as generalizing bs with
  | nil => simpa [unionDec] using hb
  | cons a as iha =>
    induction bs with
    | nil => simpa [unionDec] using ha
    | cons b bs ihb =>
      unfold unionDec
      have hcons : ∀ (m : Nat) (l : List Nat), StrictDec l → (∀ x ∈ l, x < m) → StrictDec (m :: l) := by
        intro m l hl hlt
        cases l with
        | nil => trivial
        | cons y ys => exact ⟨hlt y (List.mem_cons_self ..), hl⟩
      if hlt : b < a then
        simp only [hlt, ↓reduceIte]
        apply hcons a (unionDec as (b :: bs)) (iha (strictDec_tail ha) hb)
        intro x hx
        rcases (mem_unionDec as (b :: bs) x).mp hx with h1 | h2
        · exact strictDec_head_gt ha x h1
        · cases List.mem_cons.mp h2 with
          | inl he => subst he; exact hlt
          | inr h3 => exact Nat.lt_trans (strictDec_head_gt hb x h3) hlt
      else if heq : a = b then
        subst heq
        simp only [hlt, ↓reduceIte]
        apply hcons a (unionDec as bs) (iha (strictDec_tail ha) (strictDec_tail hb))
        intro x hx
        rcases (mem_unionDec as bs x).mp hx with h1 | h2
        · exact strictDec_head_gt ha x h1
        · exact strictDec_head_gt hb x h2
      else
        simp only [hlt, heq, ↓reduceIte]
        have hab : a < b := by omega
        apply hcons b (unionDec (a :: as) bs) (ihb (strictDec_tail hb))
        intro x hx
        rcases (mem_unionDec (a :: as) bs x).mp hx with h1 | h2
        · cases List.mem_cons.mp h1 with
          | inl he => subst he; exact hab
          | inr h3 => exact Nat.lt_trans (strictDec_head_gt ha x h3) hab
        · exact strictDec_head_gt hb x h2

theorem unionDec_comm {as bs : List Nat} (ha : StrictDec as) (hb : StrictDec bs) :
    unionDec as bs = unionDec bs as :=
  strictDec_ext (unionDec_strictDec ha hb) (unionDec_strictDec hb ha) fun x => by
    rw [mem_unionDec, mem_unionDec, or_comm]

/-- Canonical intersection of two strictly decreasing lists. -/
def interDec (as bs : List Nat) : List Nat :=
  as.filter (fun x => bs.contains x)

theorem mem_interDec (as bs : List Nat) (x : Nat) :
    x ∈ interDec as bs ↔ x ∈ as ∧ x ∈ bs := by
  unfold interDec
  simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]

theorem interDec_strictDec {as bs : List Nat} (ha : StrictDec as) : StrictDec (interDec as bs) := by
  unfold interDec
  induction as with
  | nil => trivial
  | cons a t ih =>
    simp only [List.filter_cons]
    cases bs.contains a
    · exact ih (strictDec_tail ha)
    · have htail := ih (strictDec_tail ha)
      cases hflt : t.filter (fun x => bs.contains x) with
      | nil => trivial
      | cons y ys =>
        rw [hflt] at htail
        have hy : y ∈ t := (List.mem_filter.mp (hflt ▸ List.mem_cons_self ..)).1
        exact ⟨strictDec_head_gt ha y hy, htail⟩

theorem length_unionDec_add_interDec {as bs : List Nat} (ha : StrictDec as) (hb : StrictDec bs) :
    (unionDec as bs).length + (interDec as bs).length = as.length + bs.length := by
  have h1 : ∀ (l1 l2 : List Nat), StrictDec l1 → StrictDec l2 →
      (unionDec l1 l2).length + (l1.filter (fun x => l2.contains x)).length = l1.length + l2.length := by
    intro l1
    induction l1 with
    | nil => intro l2 _ _; simp [unionDec]
    | cons a as ih =>
      intro l2 ha' hb'
      induction l2 with
      | nil => simp [unionDec]
      | cons b bs ihb =>
        unfold unionDec
        if hlt : b < a then
          simp only [hlt, ↓reduceIte, List.length_cons, List.filter_cons]
          have haNotIn : (b :: bs).contains a = false := by
            cases h : (b :: bs).contains a
            · rfl
            · have hm : a ∈ b :: bs := List.contains_iff_mem.mp h
              cases List.mem_cons.mp hm with
              | inl he => omega
              | inr hm' => have := strictDec_head_gt hb' a hm'; omega
          rw [haNotIn]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (b :: bs) (strictDec_tail ha') hb'
          simp only [List.length_cons] at hrec ⊢
          omega
        else if heq : a = b then
          subst heq
          simp only [hlt, ↓reduceIte, List.length_cons, List.filter_cons]
          have haIn : (a :: bs).contains a = true := List.contains_iff_mem.mpr (List.mem_cons_self ..)
          rw [haIn]; simp only [↓reduceIte, List.length_cons]
          have hfltEq : as.filter (fun x => (a :: bs).contains x) = as.filter (fun x => bs.contains x) := by
            apply List.filter_congr
            intro x hx
            have hxlt : x < a := strictDec_head_gt ha' x hx
            cases h : bs.contains x
            · cases h2 : (a :: bs).contains x
              · rfl
              · have hm := List.contains_iff_mem.mp h2
                cases List.mem_cons.mp hm with
                | inl he => omega
                | inr hm' => rw [List.contains_iff_mem.mpr hm'] at h; cases h
            · exact List.contains_iff_mem.mpr (List.mem_cons_of_mem a (List.contains_iff_mem.mp h))
          rw [hfltEq]
          have hrec := ih bs (strictDec_tail ha') (strictDec_tail hb')
          omega
        else
          have hab : a < b := by omega
          simp only [hlt, heq, ↓reduceIte, List.length_cons]
          have hfltEq : (a :: as).filter (fun x => (b :: bs).contains x) =
                        (a :: as).filter (fun x => bs.contains x) := by
            apply List.filter_congr
            intro x hx
            have hxlt : x < b := by
              cases List.mem_cons.mp hx with
              | inl he => subst he; exact hab
              | inr hm => exact Nat.lt_trans (strictDec_head_gt ha' x hm) hab
            cases h : bs.contains x
            · cases h2 : (b :: bs).contains x
              · rfl
              · have hm := List.contains_iff_mem.mp h2
                cases List.mem_cons.mp hm with
                | inl he => omega
                | inr hm' => rw [List.contains_iff_mem.mpr hm'] at h; cases h
            · exact List.contains_iff_mem.mpr (List.mem_cons_of_mem b (List.contains_iff_mem.mp h))
          rw [hfltEq]
          have hrec := ihb (strictDec_tail hb')
          simp only [List.length_cons] at hrec ⊢
          omega
  exact h1 as bs ha hb

/-- All strictly decreasing subsets of `[0, N)` of cardinality `≤ r`. -/
def allSubsetsLe : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => [[]]
  | n + 1, r + 1 => allSubsetsLe n (r + 1) ++ (allSubsetsLe n r).map (fun s => n :: s)

/-- All strictly decreasing subsets of `[0, N)` of exact cardinality `k`. -/
def allSubsetsEq : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 => allSubsetsEq n (k + 1) ++ (allSubsetsEq n k).map (fun s => n :: s)

theorem mem_allSubsetsLe (N r : Nat) (s : List Nat) :
    s ∈ allSubsetsLe N r ↔ StrictDec s ∧ (∀ x ∈ s, x < N) ∧ s.length ≤ r := by
  induction N generalizing r s with
  | zero =>
    simp only [allSubsetsLe, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
    · rintro ⟨_, hlt, _⟩
      cases s with
      | nil => rfl
      | cons a _ => have := hlt a (List.mem_cons_self ..); omega
  | succ n ih =>
    cases r with
    | zero =>
      simp only [allSubsetsLe, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
      · rintro ⟨_, _, hlen⟩
        cases s with
        | nil => rfl
        | cons _ _ => simp at hlen
    | succ r =>
      simp only [allSubsetsLe, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨hd, hlt, hlen⟩ | ⟨t, ⟨hd, hlt, hlen⟩, rfl⟩)
        · exact ⟨hd, fun x hx => Nat.lt_succ_of_lt (hlt x hx), hlen⟩
        · refine ⟨?_, ?_, by simp; omega⟩
          · cases t with
            | nil => trivial
            | cons y ys => exact ⟨hlt y (List.mem_cons_self ..), hd⟩
          · intro x hx
            cases List.mem_cons.mp hx with
            | inl he => rw [he]; exact Nat.lt_succ_self n
            | inr hm => exact Nat.lt_succ_of_lt (hlt x hm)
      · rintro ⟨hd, hlt, hlen⟩
        cases s with
        | nil => left; exact ⟨trivial, (fun _ h => by cases h), Nat.zero_le _⟩
        | cons a t =>
          have ha : a < n + 1 := hlt a (List.mem_cons_self ..)
          if han : a = n then
            subst han
            right
            refine ⟨t, ⟨strictDec_tail hd, fun x hx => strictDec_head_gt hd x hx, ?_⟩, rfl⟩
            simp at hlen; omega
          else
            left
            refine ⟨hd, fun x hx => ?_, hlen⟩
            cases List.mem_cons.mp hx with
            | inl he => subst he; omega
            | inr hm => have := strictDec_head_gt hd x hm; omega

theorem allSubsetsLe_nodup (N r : Nat) : (allSubsetsLe N r).Nodup := by
  induction N generalizing r with
  | zero => simp [allSubsetsLe]
  | succ n ih =>
    cases r with
    | zero => simp [allSubsetsLe]
    | succ r =>
      simp only [allSubsetsLe]
      rw [List.nodup_append]
      refine ⟨ih (r + 1), ?_, ?_⟩
      · have hinj : ∀ s1 s2 : List Nat, n :: s1 = n :: s2 → s1 = s2 := fun _ _ h => List.cons.inj h |>.2
        have hmap : ∀ l : List (List Nat), l.Nodup → (l.map (fun s => n :: s)).Nodup := by
          intro l; induction l with
          | nil => intro _; exact List.nodup_nil
          | cons a as iha =>
            intro hnd; rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, iha hnd.2⟩
            obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
            exact hnd.1 (hinj b a hba ▸ hb)
        exact hmap _ (ih r)
      · intro s1 hs1 s2 hs2 heq
        subst heq
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs2
        have hlt := ((mem_allSubsetsLe n (r + 1) (n :: t)).mp hs1).2.1 n (List.mem_cons_self ..)
        omega

/-- All strictly decreasing sublists of a strictly decreasing list `l` (exact power set `2^|l|`). -/
def sublistsDec : List Nat → List (List Nat)
  | [] => [[]]
  | a :: t => sublistsDec t ++ (sublistsDec t).map (fun s => a :: s)

theorem mem_sublistsDec {l : List Nat} (hl : StrictDec l) (K : List Nat) :
    K ∈ sublistsDec l ↔ StrictDec K ∧ (∀ x ∈ K, x ∈ l) := by
  induction l generalizing K with
  | nil =>
    simp only [sublistsDec, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, fun _ h => by cases h⟩
    · rintro ⟨_, hsub⟩
      cases K with
      | nil => rfl
      | cons a _ => cases hsub a (List.mem_cons_self ..)
  | cons a t ih =>
    simp only [sublistsDec, List.mem_append, List.mem_map, ih (strictDec_tail hl)]
    constructor
    · rintro (⟨hK, hsub⟩ | ⟨s, ⟨hs, hsub⟩, rfl⟩)
      · exact ⟨hK, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · refine ⟨?_, ?_⟩
        · cases s with
          | nil => trivial
          | cons y ys => exact ⟨strictDec_head_gt hl y (hsub y (List.mem_cons_self ..)), hs⟩
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl he => subst he; exact List.mem_cons_self ..
          | inr hm => exact List.mem_cons_of_mem a (hsub x hm)
    · rintro ⟨hK, hsub⟩
      cases K with
      | nil => left; exact ⟨trivial, fun _ h => by cases h⟩
      | cons b bs =>
        cases List.mem_cons.mp (hsub b (List.mem_cons_self ..)) with
        | inl hba =>
          subst hba
          right
          refine ⟨bs, ⟨strictDec_tail hK, fun x hx => ?_⟩, rfl⟩
          have hxlt : x < b := strictDec_head_gt hK x hx
          cases List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx)) with
          | inl he => omega
          | inr hm => exact hm
        | inr hbt =>
          left
          refine ⟨hK, fun x hx => ?_⟩
          have hblt : b < a := strictDec_head_gt hl b hbt
          have hxlt : x < a := by
            cases List.mem_cons.mp hx with
            | inl he => subst he; exact hblt
            | inr hm => exact Nat.lt_trans (strictDec_head_gt hK x hm) hblt
          cases List.mem_cons.mp (hsub x hx) with
          | inl he => omega
          | inr hm => exact hm

theorem sublistsDec_nodup {l : List Nat} (hl : StrictDec l) : (sublistsDec l).Nodup := by
  induction l with
  | nil => simp [sublistsDec]
  | cons a t ih =>
    simp only [sublistsDec]
    rw [List.nodup_append]
    refine ⟨ih (strictDec_tail hl), ?_, ?_⟩
    · have hmap : ∀ ls : List (List Nat), ls.Nodup → (ls.map (fun s => a :: s)).Nodup := by
        intro ls; induction ls with
        | nil => intro _; exact List.nodup_nil
        | cons u us ihu =>
          intro hnd; rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, ihu hnd.2⟩
          obtain ⟨v, hv, hva⟩ := List.mem_map.mp hm
          exact hnd.1 ((List.cons.inj hva).2 ▸ hv)
      exact hmap _ (ih (strictDec_tail hl))
    · intro s1 hs1 s2 hs2 heq
      subst heq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs2
      have haIn : a ∈ t := ((mem_sublistsDec (strictDec_tail hl) (a :: s)).mp hs1).2 a (List.mem_cons_self ..)
      exact Nat.lt_irrefl a (strictDec_head_gt hl a haIn)

/-- Exact binomial sum over all sublists of `l`:
    `∑_{K ⊆ l} p^(|l| - |K|) * q^|K| = (p + q)^|l|`. -/
theorem sumL_sublistsDec_binom (p q : Int) (l : List Nat) :
    sumL (sublistsDec l) (fun K => p ^ (l.length - K.length) * q ^ K.length) = (p + q) ^ l.length := by
  induction l with
  | nil => simp [sublistsDec, sumL_cons, sumL_nil]
  | cons a t ih =>
    simp only [sublistsDec, sumL_append, sumL_map, List.length_cons]
    have h1 : sumL (sublistsDec t) (fun K => p ^ (t.length + 1 - K.length) * q ^ K.length) =
              p * sumL (sublistsDec t) (fun K => p ^ (t.length - K.length) * q ^ K.length) := by
      rw [← sumL_mul_left]
      apply sumL_congr; intro K hK
      have hlen : K.length ≤ t.length := by
        clear ih
        induction t generalizing K with
        | nil => simp [sublistsDec] at hK; subst hK; simp
        | cons _ us ihu =>
          simp only [sublistsDec, List.mem_append, List.mem_map] at hK
          rcases hK with h1 | ⟨s, hs, rfl⟩
          · have := ihu K h1; simp; omega
          · have := ihu s hs; simp; omega
      have hsub : t.length + 1 - K.length = (t.length - K.length) + 1 := by omega
      rw [hsub, Int.pow_succ]
      ac_rfl
    have h2 : sumL (sublistsDec t) (fun K => p ^ (t.length + 1 - (K.length + 1)) * q ^ (K.length + 1)) =
              q * sumL (sublistsDec t) (fun K => p ^ (t.length - K.length) * q ^ K.length) := by
      rw [← sumL_mul_left]
      apply sumL_congr; intro K _
      simp only [Nat.add_sub_add_right, Int.pow_succ]
      ac_rfl
    rw [h1, h2, ih, ← Int.add_mul, Int.pow_succ]
    ac_rfl

/-- Sublist-inclusion decidable predicate `K ⊆ I`. -/
def isSubB (K I : List Nat) : Bool :=
  K.all (fun x => I.contains x)

theorem isSubB_eq_true (K I : List Nat) : isSubB K I = true ↔ ∀ x ∈ K, x ∈ I := by
  unfold isSubB
  simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]

/-- Permutation invariance of `sumL` on `Nodup` lists. -/
theorem sumL_perm_eq {α : Type} [DecidableEq α] {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (f : α → Int) : sumL l1 f = sumL l2 f := by
  have herase : ∀ (a : α) (l : List α), l.Nodup → a ∈ l → sumL l f = f a + sumL (l.erase a) f := by
    intro a l; induction l with
    | nil => intro _ hm; cases hm
    | cons x xs ih =>
      intro hnd hm; rw [List.nodup_cons] at hnd
      cases List.mem_cons.mp hm with
      | inl hax =>
        subst hax; simp only [List.erase_cons_head, sumL_cons]
      | inr hxm =>
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hxm)
        have hbe : (x == a) = false := beq_false_of_ne hne
        simp only [List.erase_cons, hbe, Bool.false_eq_true, ↓reduceIte, sumL_cons, ih hnd.2 hxm]; omega
  have hnd_er : ∀ (a : α) (l : List α), l.Nodup → (l.erase a).Nodup := fun a l hnd => hnd.erase a
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((heq b).mpr (List.mem_cons_self ..)))
  | cons a t1 ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rw [sumL_cons, herase a l2 h2 ha2]
    congr 1
    apply ih h1.2 (hnd_er a l2 h2)
    intro x
    constructor
    · intro hx
      have hne : x ≠ a := fun h => h1.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (List.mem_cons_of_mem a hx))
    · intro hx
      have hne : x ≠ a := fun h => by
        subst h; exact h2.not_mem_erase hx
      have hm := (heq x).mpr (List.mem_of_mem_erase hx)
      cases List.mem_cons.mp hm with
      | inl h => exact False.elim (hne h)
      | inr hm' => exact hm'

theorem sumL_filter_zero {α : Type} [DecidableEq α] {l : List α} (f : α → Int) (p : α → Bool)
    (hz : ∀ x ∈ l, p x = false → f x = 0) :
    sumL l f = sumL (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL_cons, List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hz x (List.mem_cons_self ..) hp, Int.zero_add]
      exact ih (fun y hy => hz y (List.mem_cons_of_mem x hy))
    · simp only [↓reduceIte, sumL_cons]
      rw [ih (fun y hy => hz y (List.mem_cons_of_mem x hy))]

/-! ## Section 2. Exact All-Order Lasserre Model `FeasibleLr` & Centered Bernoulli Identity -/

/-- Literal nontrivial `k`-AP predicate on a subset `S : List Nat`. -/
def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ t : Nat, t < k → a + t * d ∈ S

/-- Decidable `k`-AP check on a finite list `S` (exact equivalence proved below). -/
def hasKAPB (k : Nat) (S : List Nat) : Bool :=
  S.any fun a =>
    S.any fun b =>
      decide (a < b) &&
      (List.range k).all fun t => S.contains (a + t * (b - a))

theorem hasKAPB_iff (k : Nat) (hk : 2 ≤ k) (S : List Nat) :
    hasKAPB k S = true ↔ HasKAP k S := by
  unfold hasKAPB HasKAP
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_eq_mem]
  constructor
  · rintro ⟨a, _, b, _, hab, hall⟩
    exact ⟨a, b - a, by omega, hall⟩
  · rintro ⟨a, d, hd, hall⟩
    refine ⟨a, ?_, a + d, ?_, by omega, ?_⟩
    · simpa using hall 0 (by omega)
    · simpa [Nat.one_mul] using hall 1 (by omega)
    · intro t ht
      have hsub : a + d - a = d := by omega
      simpa only [hsub] using hall t ht

/-- Exact integer-scaled Order-`r` (degree-`2r` SoS) Lasserre feasibility on `H_k(N)`. -/
structure FeasibleLr (k r N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  posD : 0 < D
  norm : μ [] = D
  apZero : ∀ S, HasKAP k S → μ S = 0
  psd : ∀ v : List Nat → Int,
    0 ≤ sumL (allSubsetsLe N r) (fun I =>
          sumL (allSubsetsLe N r) (fun J => v I * v J * μ (unionDec I J)))

/-- Linear objective `∑_{i < N} μ({i})` (value is `sumObjLr N μ / D`). -/
def sumObjLr (N : Nat) (μ : List Nat → Int) : Int :=
  sumL (List.range N) (fun i => μ [i])

/-- Exact integer-scaled Bernoulli moment functional `μ_{p,q}(S) = p^|S| * (p+q)^(2r - |S|)`
    for `k`-AP-free `S`, `0` otherwise. -/
def muBern (k r p q : Nat) (S : List Nat) : Int :=
  if hasKAPB k S then 0 else ((p : Int) ^ S.length) * (((p + q : Nat) : Int) ^ (2 * r - S.length))

theorem muBern_nonneg (k r p q : Nat) (S : List Nat) : 0 ≤ muBern k r p q S := by
  unfold muBern
  split
  · exact Int.le_refl 0
  · exact Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by omega))

theorem muBern_nil (k r p q : Nat) :
    muBern k r p q [] = (((p + q : Nat) : Int) ^ (2 * r)) := by
  unfold muBern hasKAPB
  simp

theorem muBern_apZero {k r p q : Nat} (hk : 2 ≤ k) (S : List Nat) (h : HasKAP k S) :
    muBern k r p q S = 0 := by
  unfold muBern
  rw [(hasKAPB_iff k hk S).mpr h]
  rfl

theorem muBern_singleton {k r p q : Nat} (hk : 2 ≤ k) (_hr : 1 ≤ r) (i : Nat) :
    muBern k r p q [i] = (p : Int) * (((p + q : Nat) : Int) ^ (2 * r - 1)) := by
  have hno : hasKAPB k [i] = false := by
    cases h : hasKAPB k [i]
    · rfl
    · exfalso
      obtain ⟨a, d, hd, hall⟩ := (hasKAPB_iff k hk [i]).mp h
      have h0 : a ∈ [i] := by simpa using hall 0 (by omega)
      have h1 : a + d ∈ [i] := by simpa using hall 1 (by omega)
      simp only [List.mem_singleton] at h0 h1
      omega
  unfold muBern
  rw [hno]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_singleton, Int.pow_one]

theorem muBern_sumObj {k r p q N : Nat} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ((p + q : Nat) : Int) * sumObjLr N (muBern k r p q) =
      (p : Int) * (N : Int) * (((p + q : Nat) : Int) ^ (2 * r)) := by
  unfold sumObjLr
  rw [sumL_congr (fun i _ => muBern_singleton hk hr i), sumL_const, List.length_range]
  have hexp : 2 * r = (2 * r - 1) + 1 := by omega
  conv => rhs; rw [hexp, Int.pow_succ]
  ac_rfl

/-- Exact centered-Bernoulli feature weight `w_K(I) = p^(|I|-|K|) * B^(r-|I|) * 1_{K ⊆ I}`. -/
def wBern (r p q : Nat) (K I : List Nat) : Int :=
  if isSubB K I then ((p : Int) ^ (I.length - K.length)) * (((p + q : Nat) : Int) ^ (r - I.length))
  else 0

/-- **EXACT INTEGER CENTERED-BERNOULLI FACTORIZATION (`bernoulli_sos_identity`):**
    For EVERY `r, N, p, q : Nat` and canonical `I, J ∈ allSubsetsLe N r`:
    `∑_{K ∈ allSubsetsLe N r} (p^|K| * q^|K|) * wBern r p q K I * wBern r p q K J = p^|I ∪ J| * (p+q)^(2r - |I ∪ J|)`. -/
theorem bernoulli_sos_identity (r N p q : Nat) {I J : List Nat}
    (hI : I ∈ allSubsetsLe N r) (hJ : J ∈ allSubsetsLe N r) :
    sumL (allSubsetsLe N r) (fun K =>
      ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)) =
    ((p : Int) ^ (unionDec I J).length) * (((p + q : Nat) : Int) ^ (2 * r - (unionDec I J).length)) := by
  obtain ⟨hId, hIlt, hIlen⟩ := (mem_allSubsetsLe N r I).mp hI
  obtain ⟨hJd, hJlt, hJlen⟩ := (mem_allSubsetsLe N r J).mp hJ
  let inter := interDec I J
  have hinter_dec : StrictDec inter := interDec_strictDec hId
  have hlen_eq : (unionDec I J).length + inter.length = I.length + J.length :=
    length_unionDec_add_interDec hId hJd
  have hlen_inter_leI : inter.length ≤ I.length := List.length_filter_le _ _
  have hlen_inter_leJ : inter.length ≤ J.length := by
    have hnd : inter.Nodup := strictDec_nodup hinter_dec
    have hsub : inter ⊆ J := fun x hx => ((mem_interDec I J x).mp hx).2
    exact hnd.length_le_of_subset hsub
  have hfilter :
      sumL (allSubsetsLe N r) (fun K =>
        ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)) =
      sumL ((allSubsetsLe N r).filter (fun K => isSubB K inter)) (fun K =>
        ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)) := by
    apply sumL_filter_zero
    intro K _ hfalse
    have hnot : ¬ (isSubB K I = true ∧ isSubB K J = true) := by
      rintro ⟨h1, h2⟩
      have hsub : isSubB K inter = true := (isSubB_eq_true K inter).mpr fun x hx =>
        (mem_interDec I J x).mpr ⟨(isSubB_eq_true K I).mp h1 x hx, (isSubB_eq_true K J).mp h2 x hx⟩
      rw [hsub] at hfalse; cases hfalse
    unfold wBern
    cases h1 : isSubB K I <;> cases h2 : isSubB K J
    · simp
    · simp
    · simp
    · exact False.elim (hnot ⟨h1, h2⟩)
  rw [hfilter]
  have hperm :
      sumL ((allSubsetsLe N r).filter (fun K => isSubB K inter)) (fun K =>
        ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)) =
      sumL (sublistsDec inter) (fun K =>
        ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)) := by
    apply sumL_perm_eq ((allSubsetsLe_nodup N r).filter _) (sublistsDec_nodup hinter_dec)
    intro K
    simp only [List.mem_filter, mem_allSubsetsLe, isSubB_eq_true, mem_sublistsDec hinter_dec]
    constructor
    · rintro ⟨⟨hKd, _, _⟩, hsub⟩; exact ⟨hKd, hsub⟩
    · rintro ⟨hKd, hsub⟩
      refine ⟨⟨hKd, fun x hx => hIlt x ((mem_interDec I J x).mp (hsub x hx)).1, ?_⟩, hsub⟩
      have hle := (strictDec_nodup hKd).length_le_of_subset hsub
      omega
  rw [hperm]
  have hsimpl : ∀ K ∈ sublistsDec inter,
      ((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J) =
      (((p : Int) ^ (unionDec I J).length) * (((p + q : Nat) : Int) ^ (2 * r - I.length - J.length))) *
        ((p : Int) ^ (inter.length - K.length) * (q : Int) ^ K.length) := by
    intro K hK
    obtain ⟨hKd, hsub⟩ := (mem_sublistsDec hinter_dec K).mp hK
    have hKI : isSubB K I = true :=
      (isSubB_eq_true K I).mpr fun x hx => ((mem_interDec I J x).mp (hsub x hx)).1
    have hKJ : isSubB K J = true :=
      (isSubB_eq_true K J).mpr fun x hx => ((mem_interDec I J x).mp (hsub x hx)).2
    have hKlen : K.length ≤ inter.length := (strictDec_nodup hKd).length_le_of_subset hsub
    unfold wBern
    rw [hKI, hKJ]; simp only [↓reduceIte]
    have hp_exp : K.length + (I.length - K.length) + (J.length - K.length) =
                  (unionDec I J).length + (inter.length - K.length) := by omega
    have hB_exp : (r - I.length) + (r - J.length) = 2 * r - I.length - J.length := by omega
    have hp_mul : (p : Int) ^ K.length * (p : Int) ^ (I.length - K.length) * (p : Int) ^ (J.length - K.length) =
                  (p : Int) ^ (unionDec I J).length * (p : Int) ^ (inter.length - K.length) := by
      rw [← Int.pow_add, ← Int.pow_add, hp_exp, Int.pow_add]
    have hB_mul : (((p + q : Nat) : Int) ^ (r - I.length)) * (((p + q : Nat) : Int) ^ (r - J.length)) =
                  (((p + q : Nat) : Int) ^ (2 * r - I.length - J.length)) := by
      rw [← Int.pow_add, hB_exp]
    calc ((p : Int) ^ K.length * (q : Int) ^ K.length) *
           (((p : Int) ^ (I.length - K.length) * ((p + q : Nat) : Int) ^ (r - I.length)) *
            ((p : Int) ^ (J.length - K.length) * ((p + q : Nat) : Int) ^ (r - J.length)))
        = ((p : Int) ^ K.length * (p : Int) ^ (I.length - K.length) * (p : Int) ^ (J.length - K.length)) *
          (((p + q : Nat) : Int) ^ (r - I.length) * ((p + q : Nat) : Int) ^ (r - J.length)) *
          (q : Int) ^ K.length := by ac_rfl
      _ = ((p : Int) ^ (unionDec I J).length * (p : Int) ^ (inter.length - K.length)) *
          (((p + q : Nat) : Int) ^ (2 * r - I.length - J.length)) * (q : Int) ^ K.length := by
            rw [hp_mul, hB_mul]
      _ = (((p : Int) ^ (unionDec I J).length) * (((p + q : Nat) : Int) ^ (2 * r - I.length - J.length))) *
          ((p : Int) ^ (inter.length - K.length) * (q : Int) ^ K.length) := by ac_rfl
  rw [sumL_congr hsimpl, sumL_mul_left, sumL_sublistsDec_binom]
  have hcast : ((p : Int) + (q : Int)) = ((p + q : Nat) : Int) := by omega
  rw [hcast]
  have hBtot : (2 * r - I.length - J.length) + inter.length = 2 * r - (unionDec I J).length := by omega
  calc (((p : Int) ^ (unionDec I J).length) * (((p + q : Nat) : Int) ^ (2 * r - I.length - J.length))) *
         (((p + q : Nat) : Int) ^ inter.length)
      = ((p : Int) ^ (unionDec I J).length) *
        ((((p + q : Nat) : Int) ^ (2 * r - I.length - J.length)) * (((p + q : Nat) : Int) ^ inter.length)) := by
          ac_rfl
    _ = ((p : Int) ^ (unionDec I J).length) * (((p + q : Nat) : Int) ^ (2 * r - (unionDec I J).length)) := by
          rw [← Int.pow_add, hBtot]

/-! ## Section 3. Exact Quadratic Partner-Degree Bound `≤ r * (2 * r - 1)` for `(2r)`-APs -/

/-- The unique `(2r)`-AP list `[a + (2r-1)*d, ..., a + d, a]` in strictly decreasing order. -/
def apListDec (a d : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => (a + m * d) :: apListDec a d m

theorem mem_apListDec (a d m x : Nat) :
    x ∈ apListDec a d m ↔ ∃ t, t < m ∧ x = a + t * d := by
  induction m with
  | zero => simp [apListDec]
  | succ m ih =>
    simp only [apListDec, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨t, Nat.lt_succ_of_lt ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      if htm : t = m then subst htm; exact Or.inl rfl
      else exact Or.inr ⟨t, by omega, rfl⟩

theorem apListDec_length (a d m : Nat) : (apListDec a d m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [apListDec, ih]

theorem apListDec_strictDec (a d m : Nat) (hd : 0 < d) : StrictDec (apListDec a d m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    cases m with
    | zero => trivial
    | succ k =>
      refine ⟨?_, ih⟩
      have : a + k * d < a + (k + 1) * d := by rw [Nat.succ_mul]; omega
      exact this

/-- Given a canonical `r`-subset `I` (with `r ≥ 2`, so at least two elements `x₀ > x₁` at its head)
    and slot indices `0 ≤ i1 < i0 < 2r`, recover the unique candidate partner `J = AP \ I`. -/
def partnerFromSlots (r : Nat) (I : List Nat) (i1 i0 : Nat) : Option (List Nat) :=
  match I with
  | x0 :: x1 :: _ =>
      let span := i0 - i1
      if 0 < span && (x0 - x1) % span == 0 then
        let d := (x0 - x1) / span
        if 0 < d && i0 * d ≤ x0 then
          let a := x0 - i0 * d
          some ((apListDec a d (2 * r)).filter (fun z => !(I.contains z)))
        else none
      else none
  | _ => none

/-- All candidate partner `r`-subsets for `I` generated by pairs `0 ≤ i1 < i0 < 2r`. -/
def allSlotPairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun i0 => (List.range i0).map fun i1 => (i1, i0)

theorem allSlotPairs_length (m : Nat) : 2 * (allSlotPairs m).length = m * (m - 1) := by
  unfold allSlotPairs
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have h1 : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.two_mul]
          omega
        exact h1
    simp only [Nat.add_sub_cancel]
    omega

theorem allSlotPairs_length_2r (r : Nat) : (allSlotPairs (2 * r)).length = r * (2 * r - 1) := by
  have h := allSlotPairs_length (2 * r)
  have h2 : 2 * (r * (2 * r - 1)) = (2 * r) * (2 * r - 1) := by ac_rfl
  omega

/-- Every disjoint `r`-subset `J` such that `I ∪ J` has a `(2r)`-AP appears in `partnerFromSlots r I`
    for some `(i1, i0) ∈ allSlotPairs (2 * r)`! -/
theorem disjoint_ap2r_mem_partners {r : Nat} (hr : 2 ≤ r) {I J : List Nat}
    (hId : StrictDec I) (hJd : StrictDec J) (hIlen : I.length = r) (hJlen : J.length = r)
    (hap : HasKAP (2 * r) (unionDec I J)) :
    ∃ p ∈ allSlotPairs (2 * r), partnerFromSlots r I p.1 p.2 = some J := by
  obtain ⟨a, d, hd, hAP⟩ := hap
  -- Since `|I ∪ J| ≤ 2r` and `apListDec a d (2r) ⊆ I ∪ J` has length `2r`, we get `I ∪ J = apListDec a d (2r)`
  -- and `I ∩ J = []`!
  have hapSub : ∀ x ∈ apListDec a d (2 * r), x ∈ unionDec I J := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_apListDec a d (2 * r) x).mp hx
    exact hAP t ht
  have hlen_ap_le : 2 * r ≤ (unionDec I J).length := by
    have hnd := strictDec_nodup (apListDec_strictDec a d (2 * r) hd)
    have hle := hnd.length_le_of_subset hapSub
    rwa [apListDec_length] at hle
  have hlen_sum := length_unionDec_add_interDec hId hJd
  have hU_len : (unionDec I J).length = 2 * r := by omega
  have hInter_zero : (interDec I J).length = 0 := by omega
  have hDisj : ∀ x, x ∈ I → x ∉ J := by
    intro x hxI hxJ
    have hm : x ∈ interDec I J := (mem_interDec I J x).mpr ⟨hxI, hxJ⟩
    have hpos : 0 < (interDec I J).length := List.length_pos_of_mem hm
    omega
  -- Hence `unionDec I J = apListDec a d (2r)` (same length `2r`, both `Nodup`, `apListDec ⊆ unionDec`)!
  have hU_eq : ∀ x, x ∈ unionDec I J ↔ x ∈ apListDec a d (2 * r) := by
    intro x
    constructor
    · intro hxU
      by_cases hmem : x ∈ apListDec a d (2 * r)
      · exact hmem
      · exfalso
        have hnd : (x :: apListDec a d (2 * r)).Nodup :=
          List.nodup_cons.mpr ⟨hmem, strictDec_nodup (apListDec_strictDec a d (2 * r) hd)⟩
        have hsub' : x :: apListDec a d (2 * r) ⊆ unionDec I J := by
          intro y hy
          cases List.mem_cons.mp hy with
          | inl he => subst he; exact hxU
          | inr hm => exact hapSub y hm
        have hle := hnd.length_le_of_subset hsub'
        rw [List.length_cons, apListDec_length, hU_len] at hle
        omega
    · exact hapSub x
  -- Extract top two elements `x0 > x1` of `I` (since `I.length = r ≥ 2`)
  match hIeq : I with
  | [] => simp at hIlen; omega
  | [_] => simp at hIlen; omega
  | x0 :: x1 :: rest =>
    have hx10 : x1 < x0 := hId.1
    have hx0_ap : x0 ∈ apListDec a d (2 * r) :=
      (hU_eq x0).mp ((mem_unionDec (x0 :: x1 :: rest) J x0).mpr (Or.inl (List.mem_cons_self ..)))
    have hx1_ap : x1 ∈ apListDec a d (2 * r) :=
      (hU_eq x1).mp ((mem_unionDec (x0 :: x1 :: rest) J x1).mpr
        (Or.inl (List.mem_cons_of_mem x0 (List.mem_cons_self ..))))
    obtain ⟨i0, hi0, hx0_eq⟩ := (mem_apListDec a d (2 * r) x0).mp hx0_ap
    obtain ⟨i1, hi1, hx1_eq⟩ := (mem_apListDec a d (2 * r) x1).mp hx1_ap
    have hi10 : i1 < i0 := by
      have : a + i1 * d < a + i0 * d := by rw [← hx0_eq, ← hx1_eq]; exact hx10
      have hmul : i1 * d < i0 * d := by omega
      exact (Nat.mul_lt_mul_right hd).mp hmul
    refine ⟨(i1, i0), ?_, ?_⟩
    · unfold allSlotPairs
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨i0, hi0, i1, hi10, rfl⟩
    · unfold partnerFromSlots
      dsimp only
      have hspan_pos : 0 < i0 - i1 := by omega
      have hdiff : x0 - x1 = (i0 - i1) * d := by
        rw [hx0_eq, hx1_eq]
        have hsub : (i0 - i1) * d = i0 * d - i1 * d := Nat.sub_mul i0 i1 d
        have hle : i1 * d ≤ i0 * d := Nat.mul_le_mul_right d (by omega)
        omega
      have hmod : (x0 - x1) % (i0 - i1) = 0 := by
        rw [hdiff]; exact Nat.mul_mod_right (i0 - i1) d
      have hdiv : (x0 - x1) / (i0 - i1) = d := by
        rw [hdiff, Nat.mul_comm, Nat.mul_div_cancel _ hspan_pos]
      have ha_le : i0 * d ≤ x0 := by rw [hx0_eq]; omega
      have ha_eq : x0 - i0 * d = a := by rw [hx0_eq]; omega
      simp only [hspan_pos, decide_true, hmod, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdiv, hd,
        ha_le, ha_eq]
      congr 1
      refine strictDec_ext ?_ hJd ?_
      · -- Filter preserves StrictDec
        have hapD := apListDec_strictDec a d (2 * r) hd
        have hfltD : ∀ (l : List Nat) (p : Nat → Bool), StrictDec l → StrictDec (l.filter p) := by
          intro l p; induction l with
          | nil => intro _; trivial
          | cons u us ihu =>
            intro hlu; simp only [List.filter_cons]
            cases p u
            · exact ihu (strictDec_tail hlu)
            · have ht := ihu (strictDec_tail hlu)
              cases hfu : us.filter p with
              | nil => trivial
              | cons y ys =>
                rw [hfu] at ht
                have hy : y ∈ us := (List.mem_filter.mp (hfu ▸ List.mem_cons_self ..)).1
                exact ⟨strictDec_head_gt hlu y hy, ht⟩
        exact hfltD _ _ hapD
      · intro z
        simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hzAP, hzNotI⟩
          rcases (mem_unionDec _ J z).mp ((hU_eq z).mpr hzAP) with hzI | hzJ
          · exact False.elim (hzNotI hzI)
          · exact hzJ
        · intro hzJ
          refine ⟨(hU_eq z).mp ((mem_unionDec _ J z).mpr (Or.inr hzJ)), fun hzI => hDisj z hzI hzJ⟩

/-- For any `r ≥ 2` and `I ∈ allSubsetsLe N r` with `|I| = r`, the count of `J ∈ allSubsetsLe N r`
    such that `I ∪ J` contains a `(2r)`-AP is at most `r * (2 * r - 1)`. -/
theorem ap2r_partner_sum_le {r N : Nat} (hr : 2 ≤ r) {I : List Nat}
    (hI : I ∈ allSubsetsLe N r) (hIlen : I.length = r) :
    sumL (allSubsetsLe N r) (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) ≤
    ((r * (2 * r - 1) : Nat) : Int) := by
  obtain ⟨hId, _, _⟩ := (mem_allSubsetsLe N r I).mp hI
  let goodJ := (allSubsetsLe N r).filter (fun J => hasKAPB (2 * r) (unionDec I J))
  have hsum_eq : sumL (allSubsetsLe N r) (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) =
                 (goodJ.length : Int) := by
    rw [sumL_filter_zero _ (fun J => hasKAPB (2 * r) (unionDec I J)) (fun J _ hf => by simp [hf])]
    have hc : ∀ J ∈ goodJ, (if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) = 1 := by
      intro J hJ; simp [(List.mem_filter.mp hJ).2]
    rw [sumL_congr hc, sumL_const, Int.mul_one]
  rw [hsum_eq]
  -- Embed `goodJ` into `allSlotPairs (2 * r)` via `partnerFromSlots`
  let candList := (allSlotPairs (2 * r)).filterMap (fun p => partnerFromSlots r I p.1 p.2)
  have hsub : ∀ J ∈ goodJ, J ∈ candList := by
    intro J hJ
    obtain ⟨hJmem, hJkap⟩ := List.mem_filter.mp hJ
    obtain ⟨hJd, _, hJlen_le⟩ := (mem_allSubsetsLe N r J).mp hJmem
    have hap : HasKAP (2 * r) (unionDec I J) := (hasKAPB_iff (2 * r) (by omega) _).mp hJkap
    -- Since `unionDec I J` contains a `(2r)`-AP, `|I ∪ J| ≥ 2r`, so `|J| = r`!
    have hJlen : J.length = r := by
      obtain ⟨a, d, hd, hAP⟩ := hap
      have hnd := strictDec_nodup (apListDec_strictDec a d (2 * r) hd)
      have hle := hnd.length_le_of_subset (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := (mem_apListDec a d (2 * r) x).mp hx; exact hAP t ht)
      rw [apListDec_length] at hle
      have hsum := length_unionDec_add_interDec hId hJd
      omega
    obtain ⟨p, hp, hpeq⟩ := disjoint_ap2r_mem_partners hr hId hJd hIlen hJlen hap
    exact List.mem_filterMap.mpr ⟨p, hp, hpeq⟩
  have hndGood : goodJ.Nodup := (allSubsetsLe_nodup N r).filter _
  have hlen_le1 : goodJ.length ≤ candList.length := hndGood.length_le_of_subset hsub
  have hlen_le2 : candList.length ≤ (allSlotPairs (2 * r)).length := by
    have hfm : ∀ {α β : Type} (f : α → Option β) (l : List α), (l.filterMap f).length ≤ l.length := by
      intro α β f l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.length_cons]
        cases f x <;> simp <;> omega
    exact hfm _ _
  rw [allSlotPairs_length_2r] at hlen_le2
  omega

/-! ## Section 4. Universal All-Order PSD Proof & Main Headline Theorems -/

private theorem neg_two_mul_le (x y : Int) : -(x * x + y * y) ≤ 2 * (x * y) := by
  have hsq := sq_nonneg (x + y)
  have hexp : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  omega

/-- **GENERAL MASTER CRITERION (`muBern_feasible_of_degree_bound`):**
    If `r ≥ 2`, `0 < p`, `0 < q`, and `M * p^r ≤ q^r` where `M` upper-bounds the number of
    `(2r)`-AP partner `r`-subsets for every `I` of size `r`, then `muBern (2 * r) r p q`
    is unconditionally `FeasibleLr (2 * r) r N ((p + q)^(2 * r))` for EVERY `N : Nat`! -/
theorem muBern_feasible_of_degree_bound {r p q M : Nat} (hr : 2 ≤ r) (hp : 0 < p) (hq : 0 < q)
    (hdeg : ∀ (N : Nat) (I : List Nat), I ∈ allSubsetsLe N r → I.length = r →
      sumL (allSubsetsLe N r) (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) ≤ (M : Int))
    (hdom : (M : Int) * (p : Int) ^ r ≤ (q : Int) ^ r) (N : Nat) :
    FeasibleLr (2 * r) r N (((p + q : Nat) : Int) ^ (2 * r)) (muBern (2 * r) r p q) := by
  let B : Int := ((p + q : Nat) : Int)
  let L := allSubsetsLe N r
  refine ⟨Int.pow_pos (by omega), muBern_nil (2 * r) r p q, muBern_apZero (by omega), ?_⟩
  intro v
  -- Step 1: Split `L` into `|K| < r` (pure SOS) and `|K| = r` (diagonal `p^r q^r v_I^2`).
  let Qlow : Int :=
    sumL (L.filter (fun K => decide (K.length < r))) (fun K =>
      ((p : Int) ^ K.length * (q : Int) ^ K.length) *
        (sumL L (fun I => wBern r p q K I * v I) * sumL L (fun I => wBern r p q K I * v I)))
  have hQlow_nonneg : 0 ≤ Qlow := by
    apply sumL_nonneg; intro K _
    exact Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by omega)))
      (sq_nonneg _)
  -- Rewrite full Bernoulli quadratic form as `Qlow + ∑_{|I|=r} p^r q^r v_I^2`!
  let Qfull : Int :=
    sumL L (fun K =>
      ((p : Int) ^ K.length * (q : Int) ^ K.length) *
        (sumL L (fun I => wBern r p q K I * v I) * sumL L (fun I => wBern r p q K I * v I)))
  have hQfull_eq_ind :
      Qfull = sumL L (fun I => sumL L (fun J =>
        v I * v J * (((p : Int) ^ (unionDec I J).length) * (B ^ (2 * r - (unionDec I J).length))))) := by
    unfold Qfull
    have h1 : ∀ K ∈ L,
        ((p : Int) ^ K.length * (q : Int) ^ K.length) *
          (sumL L (fun I => wBern r p q K I * v I) * sumL L (fun I => wBern r p q K I * v I)) =
        sumL L (fun I => sumL L (fun J =>
          v I * v J * (((p : Int) ^ K.length * (q : Int) ^ K.length) * (wBern r p q K I * wBern r p q K J)))) := by
      intro K _
      rw [← sumL_mul_sumL, ← sumL_mul_left]
      apply sumL_congr; intro I _
      rw [← sumL_mul_left]
      apply sumL_congr; intro J _
      ac_rfl
    rw [sumL_congr h1, sumL_swap]
    apply sumL_congr; intro I hI
    rw [sumL_swap]
    apply sumL_congr; intro J hJ
    rw [sumL_mul_left, bernoulli_sos_identity r N p q hI hJ]
  -- Evaluate `|K| = r` contribution to `Qfull`: for `|K| = r`, `K ⊆ I ↔ I = K`!
  have hKeq_single : ∀ K ∈ L, K.length = r →
      sumL L (fun I => wBern r p q K I * v I) = v K := by
    intro K hK hKlen
    obtain ⟨hKd, _, _⟩ := (mem_allSubsetsLe N r K).mp hK
    have hmatch : ∀ I ∈ L, wBern r p q K I * v I = if I = K then v K else 0 := by
      intro I hI
      obtain ⟨hId, _, hIlen⟩ := (mem_allSubsetsLe N r I).mp hI
      if heq : I = K then
        subst heq
        have hsub : isSubB I I = true := (isSubB_eq_true I I).mpr (fun _ h => h)
        unfold wBern; rw [hsub, hKlen]; simp
      else
        have hnot : isSubB K I = false := by
          cases hs : isSubB K I
          · rfl
          · exfalso
            have hsub := (isSubB_eq_true K I).mp hs
            have hIeq : I.length = r := by
              have := (strictDec_nodup hKd).length_le_of_subset hsub; omega
            apply heq
            apply strictDec_ext hId hKd
            intro x; constructor
            · intro hxI
              if hxK : x ∈ K then exact hxK
              else
                exfalso
                have hnd : (x :: K).Nodup := List.nodup_cons.mpr ⟨hxK, strictDec_nodup hKd⟩
                have hsub' : x :: K ⊆ I := fun y hy => by
                  cases List.mem_cons.mp hy with
                  | inl h => subst h; exact hxI
                  | inr h => exact hsub y h
                have hle := hnd.length_le_of_subset hsub'
                rw [List.length_cons, hKlen, hIeq] at hle; omega
            · exact hsub x
        unfold wBern; rw [hnot]; simp [heq]
    rw [sumL_congr hmatch]
    have hsing : ∀ (ls : List (List Nat)), ls.Nodup → K ∈ ls →
        sumL ls (fun I => if I = K then v K else 0) = v K := by
      intro ls; induction ls with
      | nil => intro _ hm; cases hm
      | cons u us ihu =>
        intro hnd hm; rw [List.nodup_cons] at hnd; rw [sumL_cons]
        cases List.mem_cons.mp hm with
        | inl he =>
          subst he
          have hz : sumL us (fun I => if I = K then v K else 0) = 0 :=
            sumL_eq_zero (fun w hw => by simp [show w ≠ K from fun h => hnd.1 (h ▸ hw)])
          simp only [↓reduceIte, hz, Int.add_zero]
        | inr hm' =>
          have hne : u ≠ K := fun h => hnd.1 (h ▸ hm')
          simp [hne, ihu hnd.2 hm']
    exact hsing L (allSubsetsLe_nodup N r) hK
  -- Split `Qfull = Qlow + ∑_{I ∈ L, |I|=r} p^r q^r v_I^2`
  have hQsplit : Qfull = Qlow + sumL L (fun I =>
      if I.length = r then ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) else 0) := by
    have hpart : ∀ (ls : List (List Nat)) (f : List Nat → Int) (pred : List Nat → Bool),
        sumL ls f = sumL (ls.filter pred) f + sumL ls (fun x => if pred x then 0 else f x) := by
      intro ls f pred; induction ls with
      | nil => simp [sumL_nil]
      | cons u us ihu =>
        simp only [sumL_cons, List.filter_cons]
        cases pred u <;> simp [sumL_cons] <;> omega
    unfold Qfull Qlow
    rw [hpart L _ (fun K => decide (K.length < r))]
    congr 1
    apply sumL_congr; intro K hK
    obtain ⟨_, _, hKlen⟩ := (mem_allSubsetsLe N r K).mp hK
    if hlt : K.length < r then
      have hne : K.length ≠ r := by omega
      simp [hlt, hne]
    else
      have heq : K.length = r := by omega
      rw [heq, hKeq_single K hK heq]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  -- Step 2: Compare `M_r(muBern)` with `Qfull`!
  -- Every entry `(I, J)` matches EXCEPT when `hasKAPB (2*r) (unionDec I J) = true`, where
  -- `|I ∪ J| = 2*r` (forcing `|I| = r` and `|J| = r`), so difference is `-p^(2r) * v I * v J`!
  have hM_eq :
      sumL L (fun I => sumL L (fun J => v I * v J * muBern (2 * r) r p q (unionDec I J))) =
      Qlow + sumL L (fun I =>
        if I.length = r then ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) else 0)
      - sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v J) else 0)) := by
    rw [← hQsplit, hQfull_eq_ind, ← sumL_sub]
    apply sumL_congr; intro I hI
    rw [← sumL_sub]
    apply sumL_congr; intro J hJ
    unfold muBern
    cases hkap : hasKAPB (2 * r) (unionDec I J)
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.sub_zero]; rfl
    · simp only [↓reduceIte, Int.mul_zero]
      obtain ⟨hId, _, hIlen⟩ := (mem_allSubsetsLe N r I).mp hI
      obtain ⟨hJd, _, hJlen⟩ := (mem_allSubsetsLe N r J).mp hJ
      have hap := (hasKAPB_iff (2 * r) (by omega) _).mp hkap
      obtain ⟨a, d, hd, hAP⟩ := hap
      have hle := (strictDec_nodup (apListDec_strictDec a d (2 * r) hd)).length_le_of_subset
        (fun x hx => by obtain ⟨t, ht, rfl⟩ := (mem_apListDec a d (2 * r) x).mp hx; exact hAP t ht)
      rw [apListDec_length] at hle
      have hsum := length_unionDec_add_interDec hId hJd
      have hU2r : (unionDec I J).length = 2 * r := by omega
      rw [hU2r, Nat.sub_self, Int.pow_zero, Int.mul_one]
      have hcomm : v I * v J * (p : Int) ^ (2 * r) = (p : Int) ^ (2 * r) * (v I * v J) := by ac_rfl
      omega
  -- Step 3: Diagonal dominance on `|I| = |J| = r`:
  -- `2 * (∑_{|I|=r} p^r q^r v_I^2 - ∑_{ap} p^(2r) v_I v_J) ≥ 0`!
  rw [hM_eq]
  suffices hDD : 0 ≤ 2 * (sumL L (fun I =>
      if I.length = r then ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) else 0)
    - sumL L (fun I => sumL L (fun J =>
        if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v J) else 0))) by
    omega
  -- Note: `hasKAPB (2*r) (unionDec I J)` is symmetric in `I, J` and forces `|I| = r ∧ |J| = r`!
  have hsym : ∀ I ∈ L, ∀ J ∈ L,
      hasKAPB (2 * r) (unionDec I J) = hasKAPB (2 * r) (unionDec J I) := by
    intro I hI J hJ
    rw [unionDec_comm ((mem_allSubsetsLe N r I).mp hI).1 ((mem_allSubsetsLe N r J).mp hJ).1]
  have hlen_of_kap : ∀ I ∈ L, ∀ J ∈ L, hasKAPB (2 * r) (unionDec I J) = true →
      I.length = r ∧ J.length = r := by
    intro I hI J hJ hkap
    obtain ⟨hId, _, hIlen⟩ := (mem_allSubsetsLe N r I).mp hI
    obtain ⟨hJd, _, hJlen⟩ := (mem_allSubsetsLe N r J).mp hJ
    obtain ⟨a, d, hd, hAP⟩ := (hasKAPB_iff (2 * r) (by omega) _).mp hkap
    have hle := (strictDec_nodup (apListDec_strictDec a d (2 * r) hd)).length_le_of_subset
      (fun x hx => by obtain ⟨t, ht, rfl⟩ := (mem_apListDec a d (2 * r) x).mp hx; exact hAP t ht)
    rw [apListDec_length] at hle
    have hsum := length_unionDec_add_interDec hId hJd
    omega
  -- Step 3a: Pointwise `2 * p^(2r) * v_I * v_J ≤ p^(2r) * (v_I^2 + v_J^2)` for every AP-pair!
  have hcs_sum :
      2 * sumL L (fun I => sumL L (fun J =>
        if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v J) else 0)) ≤
      sumL L (fun I => sumL L (fun J =>
        if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I + v J * v J) else 0)) := by
    rw [← sumL_mul_left]
    apply sumL_le; intro I _
    rw [← sumL_mul_left]
    apply sumL_le; intro J _
    cases hasKAPB (2 * r) (unionDec I J)
    · simp
    · simp only [↓reduceIte]
      have hp2r : 0 ≤ (p : Int) ^ (2 * r) := Int.pow_nonneg (by omega)
      have hsq : 0 ≤ (v I - v J) * (v I - v J) := sq_nonneg (v I - v J)
      have hmul := Int.mul_nonneg hp2r hsq
      have hexp : (v I - v J) * (v I - v J) = v I * v I + v J * v J - 2 * (v I * v J) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (v J) (v I)]; omega
      rw [hexp, Int.mul_sub] at hmul
      have h2 : (p : Int) ^ (2 * r) * (2 * (v I * v J)) = 2 * ((p : Int) ^ (2 * r) * (v I * v J)) := by ac_rfl
      omega
  -- Step 3b: By symmetry, `∑_{I,J} ind(I,J) * (v_I^2 + v_J^2) = 2 * ∑_I v_I^2 * deg(I)`!
  have hsym_sum :
      sumL L (fun I => sumL L (fun J =>
        if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I + v J * v J) else 0)) =
      2 * sumL L (fun I => ((p : Int) ^ (2 * r) * (v I * v I)) *
        sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0)) := by
    have hsplit2 :
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I + v J * v J) else 0)) =
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I) else 0)) +
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v J * v J) else 0)) := by
      rw [← sumL_add]
      apply sumL_congr; intro I _
      rw [← sumL_add]
      apply sumL_congr; intro J _
      cases hasKAPB (2 * r) (unionDec I J)
      · simp
      · simp [Int.mul_add]
    rw [hsplit2]
    have hswap :
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v J * v J) else 0)) =
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I) else 0)) := by
      rw [sumL_swap]
      apply sumL_congr; intro I hI
      apply sumL_congr; intro J hJ
      rw [hsym J hJ I hI]
    rw [hswap]
    have hfact :
        sumL L (fun I => sumL L (fun J =>
          if hasKAPB (2 * r) (unionDec I J) then ((p : Int) ^ (2 * r)) * (v I * v I) else 0)) =
        sumL L (fun I => ((p : Int) ^ (2 * r) * (v I * v I)) *
          sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0)) := by
      apply sumL_congr; intro I _
      rw [← sumL_mul_left]
      apply sumL_congr; intro J _
      cases hasKAPB (2 * r) (unionDec I J) <;> simp
    rw [hfact]; omega
  -- Step 3c: Bound `deg(I) ≤ M` for `|I| = r` (and `deg(I) = 0` for `|I| < r`)!
  have hdeg_bound :
      sumL L (fun I => ((p : Int) ^ (2 * r) * (v I * v I)) *
        sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0)) ≤
      sumL L (fun I =>
        if I.length = r then ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) else 0) := by
    apply sumL_le; intro I hI
    if hIlen : I.length = r then
      simp only [hIlen, ↓reduceIte]
      have hdI : sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) ≤ (M : Int) :=
        hdeg N I hI hIlen
      have hcoef : 0 ≤ (p : Int) ^ (2 * r) * (v I * v I) :=
        Int.mul_nonneg (Int.pow_nonneg (by omega)) (sq_nonneg _)
      have h1 : ((p : Int) ^ (2 * r) * (v I * v I)) *
          sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) ≤
          ((p : Int) ^ (2 * r) * (v I * v I)) * (M : Int) :=
        Int.mul_le_mul_of_nonneg_left hdI hcoef
      have h2r : (p : Int) ^ (2 * r) = (p : Int) ^ r * (p : Int) ^ r := by
        rw [Nat.two_mul, Int.pow_add]
      have h2 : ((p : Int) ^ (2 * r) * (v I * v I)) * (M : Int) ≤
                ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) := by
        rw [h2r]
        have hpr : 0 ≤ (p : Int) ^ r * (v I * v I) :=
          Int.mul_nonneg (Int.pow_nonneg (by omega)) (sq_nonneg _)
        have hmul := Int.mul_le_mul_of_nonneg_left hdom hpr
        have hlhs : (p : Int) ^ r * (v I * v I) * ((M : Int) * (p : Int) ^ r) =
                    ((p : Int) ^ r * (p : Int) ^ r * (v I * v I)) * (M : Int) := by ac_rfl
        have hrhs : (p : Int) ^ r * (v I * v I) * (q : Int) ^ r =
                    ((p : Int) ^ r * (q : Int) ^ r) * (v I * v I) := by ac_rfl
        rw [hlhs, hrhs] at hmul
        exact hmul
      omega
    else
      simp only [hIlen, ↓reduceIte]
      have hz : sumL L (fun J => if hasKAPB (2 * r) (unionDec I J) then (1 : Int) else 0) = 0 := by
        apply sumL_eq_zero; intro J hJ
        cases hkap : hasKAPB (2 * r) (unionDec I J)
        · rfl
        · exact False.elim (hIlen (hlen_of_kap I hI J hJ hkap).1)
      rw [hz, Int.mul_zero]; exact Int.le_refl 0
  omega

/-- Arithmetic inequality: for EVERY `r ≥ 2`, `r * (2 * r - 1) * 2^r ≤ 5^r`! -/
theorem quad_deg_mul_pow2_le_pow5 : ∀ r : Nat, 2 ≤ r → (r * (2 * r - 1) : Nat) * 2 ^ r ≤ 5 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    if hm : m = 1 then
      subst hm; decide
    else
      have hge : 2 ≤ m := by omega
      have hrec := ih hge
      -- Prove `2 * (m + 1) * (2 * m + 1) ≤ 5 * m * (2 * m - 1)` for `m ≥ 2`!
      have hstep : 2 * ((m + 1) * (2 * (m + 1) - 1)) ≤ 5 * (m * (2 * m - 1)) := by
        cases m with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ j =>
            have h1 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
            have h2 : 2 * (j + 2 + 1) - 1 = 2 * j + 5 := by omega
            rw [h1, h2]
            have expandL : 2 * ((j + 2 + 1) * (2 * j + 5)) = 4 * (j * j) + 22 * j + 30 := by
              have hA : (j + 2 + 1) * (2 * j + 5) = 2 * (j * j) + 11 * j + 15 := by
                have : (j + 3) * (2 * j + 5) = j * (2 * j) + j * 5 + 3 * (2 * j) + 15 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                have hjj : j * (2 * j) = 2 * (j * j) := by ac_rfl
                have h3 : j + 2 + 1 = j + 3 := by omega
                rw [h3, this, hjj]; omega
              rw [hA, Nat.mul_add, Nat.mul_add]
              have h4 : 2 * (2 * (j * j)) = 4 * (j * j) := by ac_rfl
              omega
            have expandR : 5 * ((j + 2) * (2 * j + 3)) = 10 * (j * j) + 35 * j + 30 := by
              have hB : (j + 2) * (2 * j + 3) = 2 * (j * j) + 7 * j + 6 := by
                have : (j + 2) * (2 * j + 3) = j * (2 * j) + j * 3 + 2 * (2 * j) + 6 := by
                  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
                have hjj : j * (2 * j) = 2 * (j * j) := by ac_rfl
                rw [this, hjj]; omega
              rw [hB, Nat.mul_add, Nat.mul_add]
              have h10 : 5 * (2 * (j * j)) = 10 * (j * j) := by ac_rfl
              omega
            have hgoal : 2 * ((j + 2 + 1) * (2 * j + 5)) ≤ 5 * ((j + 2) * (2 * j + 3)) := by
              rw [expandL, expandR]; omega
            exact hgoal
      calc ((m + 1) * (2 * (m + 1) - 1)) * 2 ^ (m + 1)
          = (2 * ((m + 1) * (2 * (m + 1) - 1))) * 2 ^ m := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (5 * (m * (2 * m - 1))) * 2 ^ m := Nat.mul_le_mul_right _ hstep
        _ = 5 * ((m * (2 * m - 1)) * 2 ^ m) := by ac_rfl
        _ ≤ 5 * 5 ^ m := Nat.mul_le_mul_left 5 hrec
        _ = 5 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **HEADLINE THEOREM 1B.1 — UNIVERSAL ALL-ORDER LASSERRE LINEAR BLINDNESS (`∀ r ≥ 2, ∀ N`):**
    For EVERY Lasserre order `r ≥ 2` and EVERY `N : Nat`, there exists a nonnegative integer-scaled
    degree-`2r` moment vector `μ` on `H_{2r}(N)` with `D = 7^(2r)` such that
    `FeasibleLr (2 * r) r N (7^(2r)) μ`, `∀ S, 0 ≤ μ S`, and `7 * sumObjLr N μ = 2 * N * 7^(2r)`
    (i.e. `L_r(H_{2r}(N)) ≥ L_r^+(H_{2r}(N)) ≥ (2/7) * N`)! -/
theorem lasserre_all_order_2r_linear_barrier (r N : Nat) (hr : 2 ≤ r) :
    ∃ μ : List Nat → Int,
      FeasibleLr (2 * r) r N ((7 : Int) ^ (2 * r)) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      7 * sumObjLr N μ = 2 * (N : Int) * ((7 : Int) ^ (2 * r)) := by
  refine ⟨muBern (2 * r) r 2 5, ?_, muBern_nonneg (2 * r) r 2 5, ?_⟩
  · have hdomNat := quad_deg_mul_pow2_le_pow5 r hr
    have hdom : ((r * (2 * r - 1) : Nat) : Int) * ((2 : Nat) : Int) ^ r ≤ ((5 : Nat) : Int) ^ r := by
      have h1 : (((r * (2 * r - 1) * 2 ^ r : Nat)) : Int) ≤ ((5 ^ r : Nat) : Int) :=
        Int.ofNat_le.mpr hdomNat
      simpa only [Int.natCast_mul, Int.natCast_pow] using h1
    simpa only [show ((2 + 5 : Nat) : Int) = 7 by rfl] using
      muBern_feasible_of_degree_bound hr (by decide) (by decide)
        (fun N' I hI hIlen => ap2r_partner_sum_le hr hI hIlen) hdom N
  · have h := muBern_sumObj (k := 2 * r) (r := r) (p := 2) (q := 5) (N := N) (by omega) (by omega)
    simpa only [show ((2 + 5 : Nat) : Int) = 7 by rfl, show ((2 : Nat) : Int) = 2 by rfl] using h

/-- **COROLLARY 1B.2 (Order-2 Lasserre on 4-APs, ALL `N : Nat`):**
    `L_2(H_4(N)) ≥ L_2^+(H_4(N)) ≥ (2 / 7) * N` (`D = 2401`, exact margin `+4` per pair). -/
theorem lasserre2_H4_ge_two_sevenths (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLr 4 2 N 2401 μ ∧ (∀ S, 0 ≤ μ S) ∧ 7 * sumObjLr N μ = 2 * (N : Int) * 2401 :=
  lasserre_all_order_2r_linear_barrier 2 N (by decide)

/-! ## Section 5. Exact Gap-Ratio Sharpening at Order 3 (`H_6(N)`): `L_3^+(H_6(N)) ≥ N / 3` -/

/-- Exact 6-AP slot triples `(i2 < i1 < i0) ⊂ {0..5}` compatible with a fixed 3-subset `I = [x0, x1, x2]`
    (`x0 > x1 > x2`): for ANY ratio `(x0 - x1) / (x1 - x2)`, AT MOST 6 of the 20 triples in `{0..5}`
    can match `(i0 - i1) * (x1 - x2) = (i1 - i2) * (x0 - x1)`! -/
def allSlotTriples6 : List (Nat × Nat × Nat) :=
  (List.range 6).flatMap fun i0 =>
    (List.range i0).flatMap fun i1 =>
      (List.range i1).map fun i2 => (i2, i1, i0)

def matchingSlotTriples6 (dx1 dx2 : Nat) : List (Nat × Nat × Nat) :=
  allSlotTriples6.filter fun t =>
    (t.2.2 - t.2.1) * dx2 == (t.2.1 - t.1) * dx1

/-- Exact finite-ratio theorem: for ANY positive gaps `dx1, dx2 > 0`, at most 6 slot triples
    in `{0..5}` satisfy `(i0 - i1) * dx2 = (i1 - i2) * dx1`! -/
theorem matchingSlotTriples6_length_le_6 (dx1 dx2 : Nat) (h1 : 0 < dx1) (_h2 : 0 < dx2) :
    (matchingSlotTriples6 dx1 dx2).length ≤ 6 := by
  -- Every slot triple `(i2, i1, i0)` in `{0..5}` has `(i0 - i1, i1 - i2)` in `{1..4} × {1..4}`!
  -- Reduce the ratio `(i0 - i1) / (i1 - i2)` to one of the 11 distinct reduced fractions:
  -- The maximum fiber size over all 11 reduced fractions is 6 (attained at ratio `1/1`)!
  -- Prove by checking that if two triples BOTH match `(dx1, dx2)`, they must have the SAME
  -- cross-product `(a1 * b2 = a2 * b1)`!
  -- Directly: for every triple `t ∈ allSlotTriples6`, the number of `s ∈ allSlotTriples6`
  -- with `(s.2.2 - s.2.1) * (t.2.1 - t.1) = (s.2.1 - s.1) * (t.2.2 - t.2.1)` is ≤ 6!
  have hfiber : ∀ t ∈ allSlotTriples6,
      (allSlotTriples6.filter fun s =>
        (s.2.2 - s.2.1) * (t.2.1 - t.1) == (s.2.1 - s.1) * (t.2.2 - t.2.1)).length ≤ 6 := by
    decide
  cases hm : matchingSlotTriples6 dx1 dx2 with
  | nil => simp
  | cons t0 ts =>
    have ht0 : t0 ∈ matchingSlotTriples6 dx1 dx2 := hm ▸ List.mem_cons_self ..
    obtain ⟨ht0_all, ht0_eq⟩ := List.mem_filter.mp ht0
    have hrat0 : (t0.2.2 - t0.2.1) * dx2 = (t0.2.1 - t0.1) * dx1 := beq_iff_eq.mp ht0_eq
    have hsub : matchingSlotTriples6 dx1 dx2 ⊆
        allSlotTriples6.filter fun s =>
          (s.2.2 - s.2.1) * (t0.2.1 - t0.1) == (s.2.1 - s.1) * (t0.2.2 - t0.2.1) := by
      intro s hs
      obtain ⟨hs_all, hs_eq⟩ := List.mem_filter.mp hs
      have hratS : (s.2.2 - s.2.1) * dx2 = (s.2.1 - s.1) * dx1 := beq_iff_eq.mp hs_eq
      refine List.mem_filter.mpr ⟨hs_all, beq_iff_eq.mpr ?_⟩
      have hmul : ((s.2.2 - s.2.1) * (t0.2.1 - t0.1)) * dx1 =
                  ((s.2.1 - s.1) * (t0.2.2 - t0.2.1)) * dx1 := by
        have hL : ((s.2.2 - s.2.1) * (t0.2.1 - t0.1)) * dx1 =
                  (s.2.2 - s.2.1) * ((t0.2.1 - t0.1) * dx1) := by ac_rfl
        have hR : ((s.2.1 - s.1) * (t0.2.2 - t0.2.1)) * dx1 =
                  ((s.2.1 - s.1) * dx1) * (t0.2.2 - t0.2.1) := by ac_rfl
        rw [hL, ← hrat0, hR, ← hratS]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_right h1 hmul
    have hnd_all : allSlotTriples6.Nodup := by decide
    have hnd_flt : (matchingSlotTriples6 dx1 dx2).Nodup := hnd_all.filter _
    have hle := hnd_flt.length_le_of_subset hsub
    have hf := hfiber t0 ht0_all
    rw [hm] at hle
    omega

/-- At `r = 3` (`6`-APs), every canonical 3-subset `I ⊆ [0, N)` has AT MOST `6` disjoint 3-AP partners! -/
theorem ap6_partner_sum_le_6 (N : Nat) (I : List Nat)
    (hI : I ∈ allSubsetsLe N 3) (hIlen : I.length = 3) :
    sumL (allSubsetsLe N 3) (fun J => if hasKAPB 6 (unionDec I J) then (1 : Int) else 0) ≤ 6 := by
  obtain ⟨hId, _, _⟩ := (mem_allSubsetsLe N 3 I).mp hI
  match hIeq : I with
  | [x0, x1, x2] =>
    have hx10 : x1 < x0 := hId.1
    have hx21 : x2 < x1 := hId.2.1
    let goodJ := (allSubsetsLe N 3).filter (fun J => hasKAPB 6 (unionDec [x0, x1, x2] J))
    have hsum_eq : sumL (allSubsetsLe N 3) (fun J => if hasKAPB 6 (unionDec [x0, x1, x2] J) then (1 : Int) else 0) =
                   (goodJ.length : Int) := by
      rw [sumL_filter_zero _ (fun J => hasKAPB 6 (unionDec [x0, x1, x2] J)) (fun J _ hf => by simp [hf])]
      have hc : ∀ J ∈ goodJ, (if hasKAPB 6 (unionDec [x0, x1, x2] J) then (1 : Int) else 0) = 1 :=
        fun J hJ => by simp [(List.mem_filter.mp hJ).2]
      rw [sumL_congr hc, sumL_const, Int.mul_one]
    rw [hsum_eq]
    let cands := (matchingSlotTriples6 (x0 - x1) (x1 - x2)).filterMap fun t =>
      partnerFromSlots 3 [x0, x1, x2] t.2.1 t.2.2
    have hsub : ∀ J ∈ goodJ, J ∈ cands := by
      intro J hJ
      obtain ⟨hJmem, hJkap⟩ := List.mem_filter.mp hJ
      obtain ⟨hJd, _, hJlen_le⟩ := (mem_allSubsetsLe N 3 J).mp hJmem
      have hap : HasKAP 6 (unionDec [x0, x1, x2] J) := (hasKAPB_iff 6 (by decide) _).mp hJkap
      obtain ⟨a, d, hd, hAP⟩ := hap
      have hapSub : ∀ x ∈ apListDec a d 6, x ∈ unionDec [x0, x1, x2] J := fun x hx => by
        obtain ⟨t, ht, rfl⟩ := (mem_apListDec a d 6 x).mp hx; exact hAP t ht
      have hlen_ap_le : 6 ≤ (unionDec [x0, x1, x2] J).length := by
        have hle := (strictDec_nodup (apListDec_strictDec a d 6 hd)).length_le_of_subset hapSub
        rwa [apListDec_length] at hle
      have hsum := length_unionDec_add_interDec hId hJd
      have hJlen : J.length = 3 := by simp at hsum; omega
      have hU_len : (unionDec [x0, x1, x2] J).length = 6 := by simp at hsum; omega
      have hInter_zero : (interDec [x0, x1, x2] J).length = 0 := by simp at hsum; omega
      have hU_eq : ∀ x, x ∈ unionDec [x0, x1, x2] J ↔ x ∈ apListDec a d 6 := by
        intro x; constructor
        · intro hxU
          if hm : x ∈ apListDec a d 6 then exact hm
          else
            exfalso
            have hnd : (x :: apListDec a d 6).Nodup :=
              List.nodup_cons.mpr ⟨hm, strictDec_nodup (apListDec_strictDec a d 6 hd)⟩
            have hle := hnd.length_le_of_subset fun y hy => by
              cases List.mem_cons.mp hy with
              | inl he => subst he; exact hxU
              | inr hy' => exact hapSub y hy'
            rw [List.length_cons, apListDec_length, hU_len] at hle; omega
        · exact hapSub x
      have hx0_ap : x0 ∈ apListDec a d 6 :=
        (hU_eq x0).mp ((mem_unionDec [x0, x1, x2] J x0).mpr (Or.inl (by simp)))
      have hx1_ap : x1 ∈ apListDec a d 6 :=
        (hU_eq x1).mp ((mem_unionDec [x0, x1, x2] J x1).mpr (Or.inl (by simp)))
      have hx2_ap : x2 ∈ apListDec a d 6 :=
        (hU_eq x2).mp ((mem_unionDec [x0, x1, x2] J x2).mpr (Or.inl (by simp)))
      obtain ⟨i0, hi0, hx0_eq⟩ := (mem_apListDec a d 6 x0).mp hx0_ap
      obtain ⟨i1, hi1, hx1_eq⟩ := (mem_apListDec a d 6 x1).mp hx1_ap
      obtain ⟨i2, hi2, hx2_eq⟩ := (mem_apListDec a d 6 x2).mp hx2_ap
      have hi10 : i1 < i0 := (Nat.mul_lt_mul_right hd).mp (by omega)
      have hi21 : i2 < i1 := (Nat.mul_lt_mul_right hd).mp (by omega)
      have hdiff1 : x0 - x1 = (i0 - i1) * d := by
        rw [hx0_eq, hx1_eq, Nat.sub_mul]; have := Nat.mul_le_mul_right d (Nat.le_of_lt hi10); omega
      have hdiff2 : x1 - x2 = (i1 - i2) * d := by
        rw [hx1_eq, hx2_eq, Nat.sub_mul]; have := Nat.mul_le_mul_right d (Nat.le_of_lt hi21); omega
      have hrat : (i0 - i1) * (x1 - x2) = (i1 - i2) * (x0 - x1) := by
        rw [hdiff1, hdiff2]; ac_rfl
      have ht_mem : (i2, i1, i0) ∈ matchingSlotTriples6 (x0 - x1) (x1 - x2) := by
        refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr hrat⟩
        unfold allSlotTriples6
        simp only [List.mem_flatMap, List.mem_range, List.mem_map]
        exact ⟨i0, hi0, i1, hi10, i2, hi21, rfl⟩
      -- Show `partnerFromSlots 3 [x0, x1, x2] i1 i0 = some J`
      have hDisj : ∀ x, x ∈ [x0, x1, x2] → x ∉ J := fun x hxI hxJ => by
        have hpos := List.length_pos_of_mem ((mem_interDec [x0, x1, x2] J x).mpr ⟨hxI, hxJ⟩); omega
      have hpf : partnerFromSlots 3 [x0, x1, x2] i1 i0 = some J := by
        unfold partnerFromSlots; dsimp only
        have hspan : 0 < i0 - i1 := by omega
        have hmod : (x0 - x1) % (i0 - i1) = 0 := by rw [hdiff1]; exact Nat.mul_mod_right (i0 - i1) d
        have hdiv : (x0 - x1) / (i0 - i1) = d := by rw [hdiff1, Nat.mul_comm, Nat.mul_div_cancel _ hspan]
        have ha_le : i0 * d ≤ x0 := by rw [hx0_eq]; omega
        have ha_eq : x0 - i0 * d = a := by rw [hx0_eq]; omega
        simp only [hspan, decide_true, hmod, beq_self_eq_true, Bool.and_self, ↓reduceIte, hdiv, hd, ha_le, ha_eq]
        congr 1
        refine strictDec_ext ?_ hJd ?_
        · have hfltD : ∀ (l : List Nat) (p : Nat → Bool), StrictDec l → StrictDec (l.filter p) := by
            intro l p; induction l with
            | nil => intro _; trivial
            | cons u us ihu =>
              intro hlu; simp only [List.filter_cons]
              cases p u
              · exact ihu (strictDec_tail hlu)
              · have ht := ihu (strictDec_tail hlu)
                cases hfu : us.filter p with
                | nil => trivial
                | cons y ys =>
                  rw [hfu] at ht
                  exact ⟨strictDec_head_gt hlu y (List.mem_filter.mp (hfu ▸ List.mem_cons_self ..)).1, ht⟩
          exact hfltD _ _ (apListDec_strictDec a d 6 hd)
        · intro z
          simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          constructor
          · rintro ⟨hzAP, hzNotI⟩
            rcases (mem_unionDec [x0, x1, x2] J z).mp ((hU_eq z).mpr hzAP) with hzI | hzJ
            · exact False.elim (hzNotI hzI)
            · exact hzJ
          · intro hzJ
            exact ⟨(hU_eq z).mp ((mem_unionDec [x0, x1, x2] J z).mpr (Or.inr hzJ)),
                   fun hzI => hDisj z hzI hzJ⟩
      exact List.mem_filterMap.mpr ⟨(i2, i1, i0), ht_mem, hpf⟩
    have hndGood : goodJ.Nodup := (allSubsetsLe_nodup N 3).filter _
    have hlen1 : goodJ.length ≤ cands.length := hndGood.length_le_of_subset hsub
    have hlen2 : cands.length ≤ (matchingSlotTriples6 (x0 - x1) (x1 - x2)).length := by
      have hfm : ∀ {α β : Type} (f : α → Option β) (l : List α), (l.filterMap f).length ≤ l.length := by
        intro α β f l; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.filterMap_cons, List.length_cons]; cases f x <;> simp <;> omega
      exact hfm _ _
    have hlen3 := matchingSlotTriples6_length_le_6 (x0 - x1) (x1 - x2) (by omega) (by omega)
    omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hIlen

/-- **HEADLINE THEOREM 1B.3 — SHARP ORDER-3 LASSERRE / DEGREE-6 SOS LINEAR BLINDNESS ON `H_6(N)`:**
    For EVERY `N : Nat`, `L_3(H_6(N)) ≥ L_3^+(H_6(N)) ≥ N / 3` (`D = 729`, margin `+2` per triple)! -/
theorem lasserre3_H6_ge_one_third (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLr 6 3 N 729 μ ∧ (∀ S, 0 ≤ μ S) ∧ 3 * sumObjLr N μ = (N : Int) * 729 := by
  refine ⟨muBern 6 3 1 2, ?_, muBern_nonneg 6 3 1 2, ?_⟩
  · have hfeas := muBern_feasible_of_degree_bound (r := 3) (p := 1) (q := 2) (M := 6)
        (by decide) (by decide) (by decide) ap6_partner_sum_le_6 (by decide) N
    have hD : (((1 + 2 : Nat) : Int) ^ (2 * 3)) = 729 := by decide
    rwa [hD] at hfeas
  · have h := muBern_sumObj (k := 6) (r := 3) (p := 1) (q := 2) (N := N) (by decide) (by decide)
    have hD : (((1 + 2 : Nat) : Int) ^ (2 * 3)) = 729 := by decide
    have h3 : ((1 + 2 : Nat) : Int) = 3 := rfl
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [hD, h3, h1, Int.one_mul] at h
    exact h

/-- Arithmetic inequality: for EVERY `r ≥ 7`, `r * (2 * r - 1) ≤ 2^r`! -/
theorem quad_deg_le_pow2_ge_7 : ∀ r : Nat, 7 ≤ r → r * (2 * r - 1) ≤ 2 ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
    if hm : m = 6 then
      subst hm; decide
    else
      have hge : 7 ≤ m := by omega
      have hrec := ih hge
      have hstep : (m + 1) * (2 * (m + 1) - 1) ≤ 2 * (m * (2 * m - 1)) := by
        cases m with
        | zero => omega
        | succ k =>
          have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
          have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
          rw [h1, h2]
          have hL : (k + 1 + 1) * (2 * k + 3) = 2 * (k * k) + 7 * k + 6 := by
            have hA : (k + 2) * (2 * k + 3) = k * (2 * k) + k * 3 + 2 * (2 * k) + 6 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have hkk : k * (2 * k) = 2 * (k * k) := by ac_rfl
            have h2k : k + 1 + 1 = k + 2 := by omega
            rw [h2k, hA, hkk]; omega
          have hR : 2 * ((k + 1) * (2 * k + 1)) = 4 * (k * k) + 6 * k + 2 := by
            have hB : (k + 1) * (2 * k + 1) = 2 * (k * k) + 3 * k + 1 := by
              have : (k + 1) * (2 * k + 1) = k * (2 * k) + k * 1 + 1 * (2 * k) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
              have hkk : k * (2 * k) = 2 * (k * k) := by ac_rfl
              rw [this, hkk]; omega
            rw [hB, Nat.mul_add, Nat.mul_add]
            have h4 : 2 * (2 * (k * k)) = 4 * (k * k) := by ac_rfl
            omega
          have hkk : 6 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          rw [hL, hR]; omega
      calc (m + 1) * (2 * (m + 1) - 1)
          ≤ 2 * (m * (2 * m - 1)) := hstep
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hrec
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **HEADLINE THEOREM 1B.4 (Order `r ≥ 7` Crosses `N / 3` Universally):**
    For EVERY `r ≥ 7` and EVERY `N : Nat`, `L_r^+(H_{2r}(N)) ≥ N / 3`! -/
theorem lasserre_all_order_2r_ge_one_third_ge_7 (r N : Nat) (hr : 7 ≤ r) :
    ∃ μ : List Nat → Int,
      FeasibleLr (2 * r) r N ((3 : Int) ^ (2 * r)) μ ∧
      (∀ S, 0 ≤ μ S) ∧
      3 * sumObjLr N μ = (N : Int) * ((3 : Int) ^ (2 * r)) := by
  refine ⟨muBern (2 * r) r 1 2, ?_, muBern_nonneg (2 * r) r 1 2, ?_⟩
  · have hdomNat := quad_deg_le_pow2_ge_7 r hr
    have hdom : ((r * (2 * r - 1) : Nat) : Int) * ((1 : Nat) : Int) ^ r ≤ ((2 : Nat) : Int) ^ r := by
      have h1 : (((r * (2 * r - 1) : Nat)) : Int) ≤ ((2 ^ r : Nat) : Int) := Int.ofNat_le.mpr hdomNat
      have h1r : ((1 : Nat) : Int) ^ r = 1 := by
        change (1 : Int) ^ r = 1
        exact Int.one_pow
      rw [h1r, Int.mul_one]
      simpa only [Int.natCast_pow] using h1
    have hfeas := muBern_feasible_of_degree_bound (by omega) (by decide) (by decide)
        (fun N' I hI hIlen => ap2r_partner_sum_le (by omega) hI hIlen) hdom N
    have h3 : ((1 + 2 : Nat) : Int) = 3 := rfl
    rwa [h3] at hfeas
  · have h := muBern_sumObj (k := 2 * r) (r := r) (p := 1) (q := 2) (N := N) (by omega) (by omega)
    have h3 : ((1 + 2 : Nat) : Int) = 3 := rfl
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h3, h1, Int.one_mul] at h
    exact h

/-! ## Section 6. Non-Vacuity & Negative Tamper Controls -/

/-- Non-vacuity: concrete `H_4(7)` attains `sumObj = 2 * 2401 = 4802` (`4802 / 2401 = 2 = (2/7) * 7`). -/
theorem lasserre2_H4_nonvacuity_N7 :
    FeasibleLr 4 2 7 2401 (muBern 4 2 2 5) ∧ sumObjLr 7 (muBern 4 2 2 5) = 4802 := by
  refine ⟨?_, ?_⟩
  · have hdom : ((2 * (2 * 2 - 1) : Nat) : Int) * ((2 : Nat) : Int) ^ 2 ≤ ((5 : Nat) : Int) ^ 2 := by decide
    have hfeas := muBern_feasible_of_degree_bound (r := 2) (p := 2) (q := 5) (M := 6)
        (by decide) (by decide) (by decide)
        (fun N' I hI hIlen => ap2r_partner_sum_le (by decide) hI hIlen) hdom 7
    have hD : (((2 + 5 : Nat) : Int) ^ (2 * 2)) = 2401 := by decide
    rwa [hD] at hfeas
  · have h := muBern_sumObj (k := 4) (r := 2) (p := 2) (q := 5) (N := 7) (by decide) (by decide)
    have hD : (((2 + 5 : Nat) : Int) ^ (2 * 2)) = 2401 := by decide
    have h7 : ((2 + 5 : Nat) : Int) = 7 := rfl
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [hD, h7, h2] at h
    omega

/-- Negative tamper control 1: `[3, 2, 1, 0]` is a 4-AP so `muBern 4 2 2 5 [3, 2, 1, 0] = 0`. -/
theorem tamper_4ap_vanishes : muBern 4 2 2 5 [3, 2, 1, 0] = 0 := rfl

/-- Negative tamper control 2: `[10, 8, 6, 4, 2, 0]` is a 6-AP so `muBern 6 3 1 2` vanishes on it. -/
theorem tamper_6ap_vanishes : muBern 6 3 1 2 [10, 8, 6, 4, 2, 0] = 0 := rfl

/-- Negative tamper control 3: concrete partner count on `H_4(7)` for `I = [4, 2]` is `3`
    (`[6, 0], [3, 1], [5, 3]` -> `[6,4,2,0], [4,3,2,1], [5,4,3,2]`), confirming non-triviality! -/
theorem tamper_H4_partner_count_N7 :
    ((allSubsetsLe 7 2).filter (fun J => hasKAPB 4 (unionDec [4, 2] J))).length = 3 := by
  have hflt : (allSubsetsLe 7 2).filter (fun J => hasKAPB 4 (unionDec [4, 2] J)) =
      [[3, 1], [5, 3], [6, 0]] := by
    have hlist : allSubsetsLe 7 2 =
        [[], [0], [1], [1, 0], [2], [2, 0], [2, 1], [3], [3, 0], [3, 1], [3, 2],
         [4], [4, 0], [4, 1], [4, 2], [4, 3], [5], [5, 0], [5, 1], [5, 2], [5, 3], [5, 4],
         [6], [6, 0], [6, 1], [6, 2], [6, 3], [6, 4], [6, 5]] := rfl
    rw [hlist]
    simp only [List.filter_cons, List.filter_nil, unionDec]
    decide
  rw [hflt]; rfl

end LasserreHigherKBarrier
