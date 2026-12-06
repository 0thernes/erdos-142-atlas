-- SPDX-License-Identifier: Apache-2.0
/-!
# Maximal Slice Rank of `k`-AP Tensors Over Every Field & Finite Abelian Group (`k ≥ 4`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms).

Formalizes the polynomial-method barrier of Sankeerth Rao Karingula and Shachar Lovett
(Sep 2026, `arXiv:2609.27044v1`, "On the Slice Rank of `k`-AP Tensors", External Track 3),
generalized uniformly to **every** finite abelian group `G` (`|G| = N ≥ 1`, including
characteristic-2 groups such as `(Z/2Z)^n` and `(Z/4Z)^n` with zero division by 2!),
**every** field `𝔽` (including `𝔽_2`, `𝔽_3`, `𝔽_5`, `ℚ`, `ℝ`, `ℂ`), and **every** `k ≥ 4`.

## Main Machine-Checked Theorems

1. **Universal Orthogonal Support Lemma Over Every Field (`exists_orth_large_support`):**
   Given any `r` vectors `f_0, ..., f_{r-1} ∈ 𝔽^m` over ANY field `𝔽` (including `𝔽_2`),
   constructs an explicit vector `w ∈ 𝔽^m` orthogonal to every `f_i` (`⟨f_i, w⟩ = 0`)
   with at most `r` zero coordinates (`|{x : w x = 0}| ≤ r`).

2. **Diagonal Submatrix Flattening Rank Lower Bound (`rank_ge_of_diag_submatrix`):**
   If a matrix `M : α → β → 𝔽` has rank `≤ R` and admits `K` paired witnesses `(a_s, b_s)`
   with `M(a_s, b_s) ≠ 0` and `M(a_s, b_t) = 0` for `s ≠ t`, then `K ≤ R`.

3. **HEADLINE THEOREM 2A — Maximal Slice Rank for All `k`-AP Tensors (`karingula_lovett_slice_rank_maximal`):**
   For EVERY finite abelian group `G` (`|G| = N ≥ 1`), EVERY field `𝔽`, EVERY `k ≥ 4`,
   and EVERY `k`-tensor `T : G^k → 𝔽` supported on `k`-APs and nonzero on every `k`-AP:
   every slice decomposition of `T` has at least **`|G|`** slices (`sliceRank(T) ≥ |G|`).

4. **HEADLINE THEOREM 2B — Nontrivial `k`-AP Tensor Barrier (`karingula_lovett_nontrivial_kap_ge_sub_one`):**
   If `T : G^k → 𝔽` (`k ≥ 4`) is supported on `k`-APs and nonzero on every nontrivial
   `k`-AP (`d ≠ 0`), then every slice decomposition has at least **`|G| - 1`** slices.

5. **Concrete Field & Group Instantiations + Non-Vacuity & Negative Tamper Controls:**
   - Explicit `FieldLike` instances for `𝔽_2` (`Bool`) and `𝔽_3` (`Fin 3`).
   - Explicit `FinAbelianGroup` instances for cyclic groups `Z_N` (`N ≥ 1`).
   - Concrete `4`-AP indicator tensor non-vacuity on `Z_5` over `𝔽_2` (`sliceRank ≥ 5`) and
     on `Z_4` over `𝔽_3` (`sliceRank ≥ 4`), plus negative tamper control at `k = 3` on `Z_4`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SliceRankObstruction

/-! ## Section 0. Elementary List & Nodup Utilities -/

private theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] {A B : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxB := hsub x (List.mem_cons_of_mem _ hx)
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr hxB
    have hrec := ih hnd_as hsub'
    have her : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]; omega

private theorem nodup_get_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (heq : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨b + 1, hb⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have hb' : b < xs.length := Nat.lt_of_succ_lt_succ hb
      have hmem : xs[b]'hb' ∈ xs := List.getElem_mem hb'
      rw [← heq] at hmem
      exact False.elim (hx_not hmem)
    | ⟨a + 1, ha⟩, ⟨0, _⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
      have ha' : a < xs.length := Nat.lt_of_succ_lt_succ ha
      have hmem : xs[a]'ha' ∈ xs := List.getElem_mem ha'
      rw [heq] at hmem
      exact False.elim (hx_not hmem)
    | ⟨a + 1, ha⟩, ⟨b + 1, hb⟩ =>
      simp only [List.get_eq_getElem, List.getElem_cons_succ] at heq
      have hrec := ih hnd_xs (i := ⟨a, Nat.lt_of_succ_lt_succ ha⟩) (j := ⟨b, Nat.lt_of_succ_lt_succ hb⟩) heq
      have hval := congrArg Fin.val hrec
      exact Fin.ext (by dsimp only at hval ⊢; omega)

private def allPairsList (N : Nat) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap (fun x0 => (List.finRange N).map (fun x1 => (x0, x1)))

private theorem allPairsList_nodup (N : Nat) : (allPairsList N).Nodup := by
  have hgen : ∀ (l : List (Fin N)), l.Nodup →
      (l.flatMap (fun x0 => (List.finRange N).map (fun x1 => (x0, x1)))).Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => by injection h) (List.nodup_finRange N), ih hnd_as, ?_⟩
      intro p hp1 q hp2 heq
      subst heq
      simp only [List.mem_map, List.mem_finRange, true_and] at hp1
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp2
      rcases hp1 with ⟨_, rfl⟩
      rcases hp2 with ⟨a', ha', _, hpair⟩
      injection hpair with hfst _
      exact ha_not (hfst ▸ ha')
  exact hgen (List.finRange N) (List.nodup_finRange N)

private theorem allPairsList_length (N : Nat) : (allPairsList N).length = N * N := by
  have hgen : ∀ (l : List (Fin N)),
      (l.flatMap (fun x0 => (List.finRange N).map (fun x1 => (x0, x1)))).length = l.length * N := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
          ih, List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [allPairsList, hgen, List.length_finRange]

/-! ## Section 1. Zero-Mathlib Field Typeclass & Finite Sums -/

/-- Minimal constructive field structure. -/
class FieldLike (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

section FieldLemmas
variable {F : Type} [FieldLike F]

open FieldLike

def fsub (a b : F) : F := add a (neg b)

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : F) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : F) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  have h : add (mul a b) (mul a (neg b)) = add (mul a b) (neg (mul a b)) := by
    rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]
  exact add_left_cancel h

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_zero : neg (zero : F) = zero := by
  have h : add (zero : F) (neg zero) = add zero zero := by
    rw [add_right_neg, zero_add]
  exact add_left_cancel h

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem mul_ne_zero {a b : F} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro hab
  have h1 := congrArg (mul (inv a)) hab
  rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
  exact hb h1

theorem fsub_self (a : F) : fsub a a = zero := add_right_neg a

theorem fsub_zero (a : F) : fsub a zero = a := by
  unfold fsub; rw [neg_zero, add_zero]

theorem mul_fsub (a b c : F) : mul a (fsub b c) = fsub (mul a b) (mul a c) := by
  unfold fsub; rw [left_distrib, mul_neg]

def listSum {α : Type} (l : List α) (f : α → F) : F :=
  l.foldr (fun x acc => add (f x) acc) zero

theorem listSum_nil {α : Type} (f : α → F) : listSum ([] : List α) f = zero := rfl

theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → F) :
    listSum (x :: xs) f = add (f x) (listSum xs f) := rfl

theorem listSum_congr {α : Type} {l : List α} {f g : α → F}
    (h : ∀ x ∈ l, f x = g x) : listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listSum_zero {α : Type} {l : List α} {f : α → F}
    (h : ∀ x ∈ l, f x = zero) : listSum l f = zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, h x (List.mem_cons_self ..), zero_add,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listSum_add {α : Type} (l : List α) (f g : α → F) :
    listSum l (fun x => add (f x) (g x)) = add (listSum l f) (listSum l g) := by
  induction l with
  | nil => simp [listSum_nil, zero_add]
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (g x), add_comm (g x) (listSum xs f), add_assoc]

theorem listSum_neg {α : Type} (l : List α) (f : α → F) :
    listSum l (fun x => neg (f x)) = neg (listSum l f) := by
  have h : add (listSum l f) (listSum l (fun x => neg (f x))) =
           add (listSum l f) (neg (listSum l f)) := by
    rw [← listSum_add, add_right_neg]
    exact listSum_zero (fun x _ => add_right_neg (f x))
  exact add_left_cancel h

theorem listSum_fsub {α : Type} (l : List α) (f g : α → F) :
    listSum l (fun x => fsub (f x) (g x)) = fsub (listSum l f) (listSum l g) := by
  unfold fsub; rw [listSum_add, listSum_neg]

theorem listSum_mul_left {α : Type} (l : List α) (c : F) (f : α → F) :
    listSum l (fun x => mul c (f x)) = mul c (listSum l f) := by
  induction l with
  | nil => simp [listSum_nil, mul_zero]
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, ih, left_distrib]

theorem listSum_mul_right {α : Type} (l : List α) (f : α → F) (c : F) :
    listSum l (fun x => mul (f x) c) = mul (listSum l f) c := by
  induction l with
  | nil => simp [listSum_nil, zero_mul]
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, ih, right_distrib]

theorem listSum_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → F) :
    listSum l1 (fun x => listSum l2 (fun y => f x y)) =
    listSum l2 (fun y => listSum l1 (fun x => f x y)) := by
  induction l1 with
  | nil =>
    rw [listSum_nil]; symm
    exact listSum_zero (fun _ _ => rfl)
  | cons x xs ih =>
    rw [listSum_cons, ih, ← listSum_add]
    exact listSum_congr (fun y _ => rfl)

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → F) :
    listSum (l1 ++ l2) f = add (listSum l1 f) (listSum l2 f) := by
  induction l1 with
  | nil => simp [listSum_nil, zero_add]
  | cons x xs ih =>
    rw [List.cons_append, listSum_cons, listSum_cons, ih, add_assoc]

theorem listSum_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {x0 : α} (hmem : x0 ∈ l) {f : α → F}
    (hzero : ∀ x ∈ l, x ≠ x0 → f x = zero) :
    listSum l f = f x0 := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    rw [listSum_cons]
    have ⟨hy_not_ys, hnd_ys⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hmem with
    | inl he =>
      subst he
      have hrest : listSum ys f = zero :=
        listSum_zero (fun z hz => hzero z (List.mem_cons_of_mem _ hz) (fun h => hy_not_ys (h ▸ hz)))
      rw [hrest, add_zero]
    | inr hm =>
      have hyne : y ≠ x0 := fun h => hy_not_ys (h ▸ hm)
      rw [hzero y (List.mem_cons_self ..) hyne, zero_add]
      exact ih hnd_ys hm (fun z hz hne => hzero z (List.mem_cons_of_mem _ hz) hne)

def finSum (n : Nat) (f : Fin n → F) : F :=
  listSum (List.finRange n) f

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g :=
  listSum_congr (fun i _ => h i)

theorem finSum_zero {n : Nat} {f : Fin n → F} (h : ∀ i, f i = zero) :
    finSum n f = zero :=
  listSum_zero (fun i _ => h i)

theorem finSum_fsub (n : Nat) (f g : Fin n → F) :
    finSum n (fun i => fsub (f i) (g i)) = fsub (finSum n f) (finSum n g) :=
  listSum_fsub _ f g

theorem finSum_mul_left (n : Nat) (c : F) (f : Fin n → F) :
    finSum n (fun i => mul c (f i)) = mul c (finSum n f) :=
  listSum_mul_left _ c f

theorem finSum_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    finSum n (fun i => mul (f i) c) = mul (finSum n f) c :=
  listSum_mul_right _ f c

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → F) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) :=
  listSum_swap _ _ f

theorem finSum_single {n : Nat} (i0 : Fin n) {f : Fin n → F}
    (hzero : ∀ i, i ≠ i0 → f i = zero) :
    finSum n f = f i0 :=
  listSum_single (List.nodup_finRange n) (List.mem_finRange i0) (fun i _ h => hzero i h)

def dot (m : Nat) (u v : Fin m → F) : F :=
  finSum m (fun x => mul (u x) (v x))

theorem dot_fsub_right (m : Nat) (u v1 v2 : Fin m → F) :
    dot m u (fun x => fsub (v1 x) (v2 x)) = fsub (dot m u v1) (dot m u v2) := by
  unfold dot
  rw [← finSum_fsub]
  exact finSum_congr (fun x => mul_fsub (u x) (v1 x) (v2 x))

theorem dot_mul_right (m : Nat) (u : Fin m → F) (c : F) (v : Fin m → F) :
    dot m u (fun x => mul c (v x)) = mul c (dot m u v) := by
  unfold dot
  rw [← finSum_mul_left]
  exact finSum_congr (fun x => by rw [← mul_assoc, mul_comm (u x) c, mul_assoc])

/-! ## Section 2. Universal Orthogonal Support Lemma & Flattening Rank Lower Bound -/

/-- **LEMMA A (Inductive Pivot-Basis Construction Over Every Field `𝔽`)**:
    Given `r` vectors `f : Fin r → Fin m → F`, constructs a pivot list `P ⊆ Fin m` of length
    `≤ r` and, for every non-pivot `q ∉ P`, a basis vector `b q : Fin m → F` supported in
    `P ∪ {q}` with `b q q = 1` and `⟨f i, b q⟩ = 0` for all `i : Fin r`. -/
theorem exists_pivot_orth_basis [DecidableEq F] (m r : Nat) (f : Fin r → Fin m → F) :
    ∃ (P : List (Fin m)) (b : Fin m → Fin m → F),
      P.length ≤ r ∧
      (∀ q, q ∉ P → b q q = one) ∧
      (∀ q x, q ∉ P → x ∉ P → x ≠ q → b q x = zero) ∧
      (∀ q i, q ∉ P → dot m (f i) (b q) = zero) := by
  induction r with
  | zero =>
    refine ⟨[], (fun q x => if x = q then one else zero), Nat.le_refl 0, ?_, ?_, ?_⟩
    · intro q _; simp
    · intro q x _ _ hne; simp [hne]
    · intro q i; exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨P, b, hPlen, hb_diag, hb_supp, hb_orth⟩ :=
      ih (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let flast : Fin m → F := f ⟨k, Nat.lt_succ_self k⟩
    let cands : List (Fin m) :=
      (List.finRange m).filter (fun q => decide (q ∉ P) && decide (dot m flast (b q) ≠ zero))
    cases hc : cands with
    | nil =>
      refine ⟨P, b, Nat.le_succ_of_le hPlen, hb_diag, hb_supp, ?_⟩
      intro q i hqP
      if hik : i.val < k then
        exact hb_orth q ⟨i.val, hik⟩ hqP
      else
        have hlt := i.isLt
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        if hne : dot m flast (b q) ≠ zero then
          have hmem : q ∈ cands := by
            simp only [cands, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
              decide_eq_true_eq, true_and]
            exact ⟨hqP, hne⟩
          rw [hc] at hmem; cases hmem
        else
          if hz : dot m flast (b q) = zero then exact hz else exact False.elim (hne hz)
    | cons q0 rest =>
      have hq0_mem : q0 ∈ cands := hc ▸ List.mem_cons_self ..
      simp only [cands, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
        decide_eq_true_eq, true_and] at hq0_mem
      obtain ⟨hq0_notP, hα0_ne⟩ := hq0_mem
      let α0 : F := dot m flast (b q0)
      let P' : List (Fin m) := q0 :: P
      let b' : Fin m → Fin m → F := fun q x =>
        fsub (b q x) (mul (mul (dot m flast (b q)) (inv α0)) (b q0 x))
      refine ⟨P', b', ?_, ?_, ?_, ?_⟩
      · simp only [P', List.length_cons]; omega
      · intro q hqP'
        have hq_ne_q0 : q ≠ q0 := fun h => hqP' (h ▸ List.mem_cons_self ..)
        have hq_notP : q ∉ P := fun h => hqP' (List.mem_cons_of_mem _ h)
        dsimp only [b']
        rw [hb_diag q hq_notP, hb_supp q0 q hq0_notP hq_notP hq_ne_q0, mul_zero, fsub_zero]
      · intro q x hqP' hxP' hxq
        have hq_notP : q ∉ P := fun h => hqP' (List.mem_cons_of_mem _ h)
        have hx_ne_q0 : x ≠ q0 := fun h => hxP' (h ▸ List.mem_cons_self ..)
        have hx_notP : x ∉ P := fun h => hxP' (List.mem_cons_of_mem _ h)
        dsimp only [b']
        rw [hb_supp q x hq_notP hx_notP hxq, hb_supp q0 x hq0_notP hx_notP hx_ne_q0, mul_zero, fsub_zero]
      · intro q i hqP'
        have hq_notP : q ∉ P := fun h => hqP' (List.mem_cons_of_mem _ h)
        dsimp only [b']
        rw [dot_fsub_right, dot_mul_right]
        if hik : i.val < k then
          have hi1 := hb_orth q ⟨i.val, hik⟩ hq_notP
          have hi2 := hb_orth q0 ⟨i.val, hik⟩ hq0_notP
          rw [hi1, hi2, mul_zero, fsub_zero]
        else
          have hlt := i.isLt
          have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp only; omega)
          rw [heq]
          change fsub (dot m flast (b q)) (mul (mul (dot m flast (b q)) (inv α0)) α0) = zero
          rw [mul_assoc, inv_mul_cancel hα0_ne, mul_one, fsub_self]

/-- **COROLLARY A.1 (Large-Support Orthogonal Vector Over Every Field `𝔽`)**:
    Given `r` vectors `f : Fin r → Fin m → F`, constructs `w : Fin m → F` orthogonal to all
    `f i` with at most `r` zero entries. -/
theorem exists_orth_large_support [DecidableEq F] (m r : Nat) (f : Fin r → Fin m → F) :
    ∃ w : Fin m → F,
      (∀ i : Fin r, dot m (f i) w = zero) ∧
      ((List.finRange m).filter (fun x => decide (w x = zero))).length ≤ r := by
  obtain ⟨P, b, hPlen, hb_diag, hb_supp, hb_orth⟩ := exists_pivot_orth_basis m r f
  let nonP : List (Fin m) := (List.finRange m).filter (fun q => decide (q ∉ P))
  let w : Fin m → F := fun x => listSum nonP (fun q => b q x)
  refine ⟨w, ?_, ?_⟩
  · intro i
    unfold dot
    dsimp only [w]
    have hmul : ∀ x : Fin m, mul (f i x) (listSum nonP (fun q => b q x)) =
                listSum nonP (fun q => mul (f i x) (b q x)) :=
      fun x => (listSum_mul_left nonP (f i x) (fun q => b q x)).symm
    rw [finSum_congr hmul]
    unfold finSum
    rw [listSum_swap]
    apply listSum_zero
    intro q hq
    have hq_notP : q ∉ P := by
      simp only [nonP, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hq
      exact hq
    exact hb_orth q i hq_notP
  · have hsub : ∀ x ∈ (List.finRange m).filter (fun x => decide (w x = zero)), x ∈ P := by
      intro x hx
      simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hx
      if hxP : x ∈ P then exact hxP
      else
        have hx_nonP : x ∈ nonP := by
          simp only [nonP, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
          exact hxP
        have hnd : nonP.Nodup := nodup_filter _ (List.nodup_finRange m)
        have hwx : w x = one := by
          dsimp only [w]
          rw [listSum_single hnd hx_nonP (fun q hq hne => by
            have hq_notP : q ∉ P := by
              simp only [nonP, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hq
              exact hq
            exact hb_supp q x hq_notP hxP (fun h => hne h.symm))]
          exact hb_diag x hxP
        rw [hwx] at hx
        exact False.elim (zero_ne_one hx.symm)
    exact Nat.le_trans (nodup_subset_length_le (nodup_filter _ (List.nodup_finRange m)) hsub) hPlen

/-- **LEMMA B (Flattening Rank Lower Bound From Diagonal Submatrix)**:
    If a matrix `M : α → β → F` admits a rank-`R` decomposition `M a b = ∑_{t : Fin R} U t a * V t b`
    and `K` paired points `(a_s, b_s)` (`s : Fin K`) with `M (a_s) (b_s) ≠ 0` and
    `M (a_s) (b_t) = 0` for `s ≠ t`, then `K ≤ R`! -/
theorem rank_ge_of_diag_submatrix [DecidableEq F] {α β : Type} (M : α → β → F)
    (R : Nat) (U : Fin R → α → F) (V : Fin R → β → F)
    (hM : ∀ a b, M a b = finSum R (fun t => mul (U t a) (V t b)))
    (K : Nat) (row : Fin K → α) (col : Fin K → β)
    (hdiag : ∀ s : Fin K, M (row s) (col s) ≠ zero)
    (hoff : ∀ s t : Fin K, s ≠ t → M (row s) (col t) = zero) :
    K ≤ R := by
  if hKR : K ≤ R then exact hKR
  else
    exfalso
    obtain ⟨P, b, hPlen, hb_diag, _, hb_orth⟩ :=
      exists_pivot_orth_basis K R (fun t s => U t (row s))
    have hnonempty : ∃ q0 : Fin K, q0 ∉ P := by
      let rem := (List.finRange K).filter (fun q => decide (q ∉ P))
      cases hrem : rem with
      | cons q0 _ =>
        have hq0 : q0 ∈ rem := hrem ▸ List.mem_cons_self ..
        simp only [rem, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hq0
        exact ⟨q0, hq0⟩
      | nil =>
        have hall : ∀ q ∈ List.finRange K, q ∈ P := by
          intro q _
          if hqP : q ∈ P then exact hqP
          else
            have hm : q ∈ rem := by
              simp only [rem, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
              exact hqP
            rw [hrem] at hm; cases hm
        have hle := nodup_subset_length_le (List.nodup_finRange K) hall
        rw [List.length_finRange] at hle
        omega
    obtain ⟨q0, hq0_notP⟩ := hnonempty
    let w : Fin K → F := b q0
    have hway1 : finSum K (fun s => mul (M (row s) (col q0)) (w s)) = M (row q0) (col q0) := by
      rw [finSum_single q0 (fun s hs => by rw [hoff s q0 hs, zero_mul])]
      dsimp only [w]
      rw [hb_diag q0 hq0_notP, mul_one]
    have hway2 : finSum K (fun s => mul (M (row s) (col q0)) (w s)) = zero := by
      have hexp : ∀ s : Fin K, mul (M (row s) (col q0)) (w s) =
          finSum R (fun t => mul (V t (col q0)) (mul (U t (row s)) (w s))) := by
        intro s
        rw [hM (row s) (col q0), ← finSum_mul_right]
        exact finSum_congr (fun t => by
          rw [mul_comm (U t (row s)) (V t (col q0)), mul_assoc])
      rw [finSum_congr hexp, finSum_swap]
      apply finSum_zero; intro t
      rw [finSum_mul_left]
      have horth : finSum K (fun s => mul (U t (row s)) (w s)) = zero := hb_orth q0 t hq0_notP
      rw [horth, mul_zero]
    rw [hway1] at hway2
    exact hdiag q0 hway2

end FieldLemmas

/-! ## Section 3. Finite Abelian Groups & Zero-Division-By-2 `k`-AP Geometry -/

/-- Finite abelian group on `Fin N` (`N ≥ 1`). -/
structure FinAbelianGroup (N : Nat) where
  posN : 0 < N
  z : Fin N
  op : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  op_assoc : ∀ a b c : Fin N, op (op a b) c = op a (op b c)
  op_comm : ∀ a b : Fin N, op a b = op b a
  z_op : ∀ a : Fin N, op z a = a
  inv_op : ∀ a : Fin N, op (inv a) a = z

namespace FinAbelianGroup

def sub {N : Nat} (G : FinAbelianGroup N) (a b : Fin N) : Fin N := G.op a (G.inv b)

def smul {N : Nat} (G : FinAbelianGroup N) : Nat → Fin N → Fin N
  | 0, _ => G.z
  | m + 1, x => G.op x (smul G m x)

theorem op_z {N : Nat} (G : FinAbelianGroup N) (a : Fin N) : G.op a G.z = a := by
  rw [G.op_comm, G.z_op]

theorem op_inv {N : Nat} (G : FinAbelianGroup N) (a : Fin N) : G.op a (G.inv a) = G.z := by
  rw [G.op_comm, G.inv_op]

theorem sub_add_cancel {N : Nat} (G : FinAbelianGroup N) (a b : Fin N) : G.op (G.sub a b) b = a := by
  unfold sub; rw [G.op_assoc, G.inv_op, G.op_z]

theorem add_sub_cancel {N : Nat} (G : FinAbelianGroup N) (a b : Fin N) : G.sub (G.op a b) b = a := by
  unfold sub; rw [G.op_assoc, G.op_inv, G.op_z]

theorem add_sub_cancel_left {N : Nat} (G : FinAbelianGroup N) (a b : Fin N) : G.sub (G.op a b) a = b := by
  rw [G.op_comm a b, G.add_sub_cancel]

/-- Canonical `m`-th point of the progression starting at `x0` with second term `x1`
    (`d = x1 - x0`, `apPoint x0 x1 m = x0 + m * (x1 - x0)`). -/
def apPoint {N : Nat} (G : FinAbelianGroup N) (x0 x1 : Fin N) (m : Nat) : Fin N :=
  G.op x0 (G.smul m (G.sub x1 x0))

theorem apPoint_zero {N : Nat} (G : FinAbelianGroup N) (x0 x1 : Fin N) : G.apPoint x0 x1 0 = x0 := by
  simp only [apPoint, smul, G.op_z]

theorem apPoint_one {N : Nat} (G : FinAbelianGroup N) (x0 x1 : Fin N) : G.apPoint x0 x1 1 = x1 := by
  simp only [apPoint, smul, G.op_z]
  rw [G.op_comm, G.sub_add_cancel]

theorem apPoint_succ {N : Nat} (G : FinAbelianGroup N) (x0 x1 : Fin N) (m : Nat) :
    G.apPoint x0 x1 (m + 1) = G.op (G.apPoint x0 x1 m) (G.sub x1 x0) := by
  simp only [apPoint, smul]
  rw [G.op_comm (G.sub x1 x0) (G.smul m _), ← G.op_assoc]

/-- **KEY ZERO-DIVISION-BY-2 INJECTIVITY LEMMA**:
    For ANY finite abelian group `G` (including characteristic-2 groups!), the map
    `(x0, x1) ↦ (apPoint x0 x1 2, apPoint x0 x1 3)` is INJECTIVE! -/
theorem ap_pair_23_injective {N : Nat} (G : FinAbelianGroup N) {x0 x1 y0 y1 : Fin N}
    (h2 : G.apPoint x0 x1 2 = G.apPoint y0 y1 2)
    (h3 : G.apPoint x0 x1 3 = G.apPoint y0 y1 3) :
    x0 = y0 ∧ x1 = y1 := by
  have hd_x : G.sub (G.apPoint x0 x1 3) (G.apPoint x0 x1 2) = G.sub x1 x0 := by
    rw [G.apPoint_succ x0 x1 2, G.add_sub_cancel_left]
  have hd_y : G.sub (G.apPoint y0 y1 3) (G.apPoint y0 y1 2) = G.sub y1 y0 := by
    rw [G.apPoint_succ y0 y1 2, G.add_sub_cancel_left]
  have hd : G.sub x1 x0 = G.sub y1 y0 := by rw [← hd_x, h2, h3, hd_y]
  have hx1 : G.sub (G.apPoint x0 x1 2) (G.sub x1 x0) = x1 := by
    rw [G.apPoint_succ x0 x1 1, G.apPoint_one, G.add_sub_cancel]
  have hy1 : G.sub (G.apPoint y0 y1 2) (G.sub y1 y0) = y1 := by
    rw [G.apPoint_succ y0 y1 1, G.apPoint_one, G.add_sub_cancel]
  have he1 : x1 = y1 := by rw [← hx1, h2, hd, hy1]
  have hx0 : G.sub x1 (G.sub x1 x0) = x0 := by
    have h := G.sub_add_cancel x1 x0
    rw [G.op_comm] at h
    have h' := congrArg (fun t => G.sub t (G.sub x1 x0)) h
    rw [G.add_sub_cancel] at h'
    exact h'.symm
  have hy0 : G.sub y1 (G.sub y1 y0) = y0 := by
    have h := G.sub_add_cancel y1 y0
    rw [G.op_comm] at h
    have h' := congrArg (fun t => G.sub t (G.sub y1 y0)) h
    rw [G.add_sub_cancel] at h'
    exact h'.symm
  exact ⟨by rw [← hx0, hd, he1, hy0], he1⟩

/-- Exact `k`-AP predicate in `G`. -/
def IsKAP {N : Nat} (G : FinAbelianGroup N) (k : Nat) (x : Fin k → Fin N) : Prop :=
  ∃ a d : Fin N, ∀ i : Fin k, x i = G.op a (G.smul i.val d)

/-- Any `k`-AP (`k ≥ 2`) is uniquely determined by its first two entries `(x 0, x 1)`. -/
theorem isKAP_eq_apPoint {N : Nat} (G : FinAbelianGroup N) {k : Nat} (hk : 2 ≤ k)
    {x : Fin k → Fin N} (h : G.IsKAP k x) :
    ∀ i : Fin k, x i = G.apPoint (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) i.val := by
  obtain ⟨a, d, hall⟩ := h
  have h0 : x ⟨0, by omega⟩ = a := by
    have := hall ⟨0, by omega⟩; simp only [smul, G.op_z] at this; exact this
  have h1 : x ⟨1, by omega⟩ = G.op a d := by
    have := hall ⟨1, by omega⟩; simp only [smul, G.op_z] at this; exact this
  have hd : G.sub (x ⟨1, by omega⟩) (x ⟨0, by omega⟩) = d := by
    rw [h0, h1, G.add_sub_cancel_left]
  intro i
  rw [hall i, apPoint, hd, h0]

/-- Exact fiber-cardinality theorem (ZERO `gcd(m, N)` assumption!):
    For EVERY `m : Nat` and EVERY `b : Fin N`, the number of pairs `(x0, x1) ∈ Fin N × Fin N`
    satisfying `apPoint x0 x1 m = b` is EXACTLY `N`! -/
theorem apPoint_fiber_length_eq {N : Nat} (G : FinAbelianGroup N) (m : Nat) (b : Fin N) :
    ((allPairsList N).filter (fun p => decide (G.apPoint p.1 p.2 m = b))).length = N := by
  let fiber := (allPairsList N).filter (fun p => decide (G.apPoint p.1 p.2 m = b))
  let φ : Fin N → Fin N × Fin N := fun d => (G.sub b (G.smul m d), G.op (G.sub b (G.smul m d)) d)
  let ψ : Fin N × Fin N → Fin N := fun p => G.sub p.2 p.1
  have hφ_mem : ∀ d : Fin N, φ d ∈ fiber := by
    intro d
    simp only [fiber, allPairsList, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨⟨G.sub b (G.smul m d), G.op (G.sub b (G.smul m d)) d, rfl⟩, ?_⟩
    dsimp only [φ, apPoint]
    rw [G.add_sub_cancel_left, G.sub_add_cancel]
  have hψ_φ : ∀ d : Fin N, ψ (φ d) = d := by
    intro d; dsimp only [ψ, φ]; exact G.add_sub_cancel_left _ _
  have hφ_ψ : ∀ p ∈ fiber, φ (ψ p) = p := by
    intro p hp
    simp only [fiber, List.mem_filter, decide_eq_true_eq] at hp
    have hap : G.op p.1 (G.smul m (G.sub p.2 p.1)) = b := hp.2
    have h1 : G.sub b (G.smul m (G.sub p.2 p.1)) = p.1 := by
      rw [← hap, G.add_sub_cancel]
    have h2 : G.op p.1 (G.sub p.2 p.1) = p.2 := by
      rw [G.op_comm, G.sub_add_cancel]
    rcases p with ⟨x0, x1⟩
    dsimp only [φ, ψ] at h1 h2 ⊢
    rw [h1, h2]
  have hnd_fib : fiber.Nodup := nodup_filter _ (allPairsList_nodup N)
  have hnd_img : ((List.finRange N).map φ).Nodup :=
    nodup_map_inj (fun d1 d2 h => by have := congrArg ψ h; rw [hψ_φ, hψ_φ] at this; exact this)
      (List.nodup_finRange N)
  have hle1 : ((List.finRange N).map φ).length ≤ fiber.length :=
    nodup_subset_length_le hnd_img (fun p hp => by
      simp only [List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with ⟨d, rfl⟩; exact hφ_mem d)
  have hle2 : fiber.length ≤ ((List.finRange N).map φ).length :=
    nodup_subset_length_le hnd_fib (fun p hp => by
      simp only [List.mem_map, List.mem_finRange, true_and]
      exact ⟨ψ p, hφ_ψ p hp⟩)
  rw [List.length_map, List.length_finRange] at hle1 hle2
  dsimp only [fiber] at hle1 hle2
  omega

end FinAbelianGroup

/-! ## Section 4. Slice Rank Definition, Tail Contraction & Karingula–Lovett Main Theorems -/

section SliceRank
variable {F : Type} [FieldLike F]
open FieldLike

/-- A single slice of a `k`-tensor on `Fin N`: `f (x coord) * g x`, where `g` is independent
    of coordinate `coord : Fin k`. -/
structure SliceTerm (F : Type) (N k : Nat) where
  coord : Fin k
  f : Fin N → F
  g : (Fin k → Fin N) → F
  indep : ∀ (x y : Fin k → Fin N), (∀ j : Fin k, j ≠ coord → x j = y j) → g x = g y

/-- A slice decomposition of `T : (Fin k → Fin N) → F` of rank `R` (`R` slice terms). -/
structure SliceDecomp (F : Type) [FieldLike F] (N k R : Nat) (T : (Fin k → Fin N) → F) where
  terms : Fin R → SliceTerm F N k
  eq_sum : ∀ x : Fin k → Fin N,
    T x = finSum R (fun t => mul ((terms t).f (x (terms t).coord)) ((terms t).g x))

/-- Join four head coordinates `(x0, x1, x2, x3)` with a tail `Fin m → Fin N` into `Fin (4 + m) → Fin N`. -/
def join4 {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) : Fin (4 + m) → Fin N :=
  fun i =>
    if h0 : i.val = 0 then x0
    else if h1 : i.val = 1 then x1
    else if h2 : i.val = 2 then x2
    else if h3 : i.val = 3 then x3
    else tail ⟨i.val - 4, by omega⟩

theorem join4_0 {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) :
    join4 x0 x1 x2 x3 tail ⟨0, by omega⟩ = x0 := rfl

theorem join4_1 {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) :
    join4 x0 x1 x2 x3 tail ⟨1, by omega⟩ = x1 := rfl

theorem join4_2 {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) :
    join4 x0 x1 x2 x3 tail ⟨2, by omega⟩ = x2 := rfl

theorem join4_3 {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) :
    join4 x0 x1 x2 x3 tail ⟨3, by omega⟩ = x3 := rfl

theorem join4_tail {N m : Nat} (x0 x1 x2 x3 : Fin N) (tail : Fin m → Fin N) (j : Fin m) :
    join4 x0 x1 x2 x3 tail ⟨4 + j.val, by omega⟩ = tail j := by
  unfold join4
  have h0 : ¬ 4 + j.val = 0 := by omega
  have h1 : ¬ 4 + j.val = 1 := by omega
  have h2 : ¬ 4 + j.val = 2 := by omega
  have h3 : ¬ 4 + j.val = 3 := by omega
  simp only [h0, h1, h2, h3, ↓reduceDIte]
  congr 1; exact Fin.ext (by dsimp only; omega)

def finCons {α : Type} {m : Nat} (a : α) (tail : Fin m → α) : Fin (m + 1) → α :=
  fun i => if h : i.val = 0 then a else tail ⟨i.val - 1, by omega⟩

def contractTail (N : Nat) : (m : Nat) → (Fin m → Fin N → F) → ((Fin m → Fin N) → F) → F
  | 0, _, T => T (fun i => Fin.elim0 i)
  | m + 1, w, T =>
      finSum N (fun a => mul (w ⟨0, Nat.zero_lt_succ m⟩ a)
        (contractTail N m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun tail => T (finCons a tail))))

theorem contractTail_congr (N : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F)
    (T1 T2 : (Fin m → Fin N) → F), (∀ tail, T1 tail = T2 tail) →
    contractTail N m w T1 = contractTail N m w T2
  | 0, _, _, _, h => h _
  | m + 1, w, _, _, h => by
    unfold contractTail
    apply finSum_congr; intro a
    rw [contractTail_congr N m _ _ _ (fun tail => h (finCons a tail))]

theorem contractTail_zero (N : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F),
    contractTail N m w (fun _ => zero) = zero
  | 0, _ => rfl
  | m + 1, w => by
    unfold contractTail
    apply finSum_zero; intro a
    rw [contractTail_zero N m, mul_zero]

theorem contractTail_finSum (N : Nat) (R : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F)
    (T : Fin R → (Fin m → Fin N) → F),
    contractTail N m w (fun tail => finSum R (fun t => T t tail)) =
    finSum R (fun t => contractTail N m w (T t)) := by
  intro m w T
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold contractTail
    have h1 : ∀ a : Fin N,
        mul (w ⟨0, Nat.zero_lt_succ k⟩ a)
          (contractTail N k (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun tail => finSum R (fun t => T t (finCons a tail)))) =
        finSum R (fun t => mul (w ⟨0, Nat.zero_lt_succ k⟩ a)
          (contractTail N k (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun tail => T t (finCons a tail)))) := by
      intro a
      rw [ih (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun t tail => T t (finCons a tail)),
          finSum_mul_left]
    rw [finSum_congr h1, finSum_swap]

theorem contractTail_mul_left (N : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F)
    (c : F) (T : (Fin m → Fin N) → F),
    contractTail N m w (fun tail => mul c (T tail)) = mul c (contractTail N m w T)
  | 0, _, _, _ => rfl
  | m + 1, w, c, T => by
    unfold contractTail
    rw [← finSum_mul_left]
    apply finSum_congr; intro a
    rw [contractTail_mul_left N m, ← mul_assoc, mul_comm (w ⟨0, Nat.zero_lt_succ m⟩ a) c, mul_assoc]

theorem contractTail_eq_zero_of_orth (N : Nat) (hN : 0 < N) :
    ∀ (m : Nat) (w : Fin m → Fin N → F) (j : Fin m) (f : Fin N → F) (g : (Fin m → Fin N) → F),
    (∀ t1 t2 : Fin m → Fin N, (∀ i : Fin m, i ≠ j → t1 i = t2 i) → g t1 = g t2) →
    dot N f (w j) = zero →
    contractTail N m w (fun tail => mul (f (tail j)) (g tail)) = zero
  | 0, _, j, _, _, _, _ => Fin.elim0 j
  | m + 1, w, j, f, g, hind, horth => by
    unfold contractTail
    if hj0 : j.val = 0 then
      have hjeq : j = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hj0
      subst hjeq
      let a0 : Fin N := ⟨0, hN⟩
      have hconst : ∀ (a : Fin N) (tail : Fin m → Fin N),
          g (finCons a tail) = g (finCons a0 tail) := by
        intro a tail
        apply hind; intro i hi
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp only [finCons, hi0, ↓reduceDIte]
      have hstep : ∀ a : Fin N,
          mul (w ⟨0, Nat.zero_lt_succ m⟩ a)
            (contractTail N m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
              (fun tail => mul (f (finCons a tail ⟨0, Nat.zero_lt_succ m⟩)) (g (finCons a tail)))) =
          mul (mul (f a) (w ⟨0, Nat.zero_lt_succ m⟩ a))
            (contractTail N m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
              (fun tail => g (finCons a0 tail))) := by
        intro a
        have he : ∀ tail, mul (f (finCons a tail ⟨0, Nat.zero_lt_succ m⟩)) (g (finCons a tail)) =
                          mul (f a) (g (finCons a0 tail)) := by
          intro tail; simp only [finCons, ↓reduceDIte, hconst a tail]
        rw [contractTail_congr N m _ _ _ he, contractTail_mul_left,
            ← mul_assoc, mul_comm (w ⟨0, Nat.zero_lt_succ m⟩ a) (f a)]
      rw [finSum_congr hstep, finSum_mul_right]
      unfold dot at horth
      rw [horth, zero_mul]
    else
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      apply finSum_zero; intro a
      have hsub : ∀ tail : Fin m → Fin N,
          mul (f (finCons a tail j)) (g (finCons a tail)) =
          mul (f (tail j')) (g (finCons a tail)) := by
        intro tail; simp only [finCons, hj0, ↓reduceDIte]; rfl
      rw [contractTail_congr N m _ _ _ hsub]
      have hj_eq : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (m + 1)) = j :=
        Fin.ext (by dsimp only [j']; omega)
      have hind' : ∀ t1 t2 : Fin m → Fin N, (∀ i : Fin m, i ≠ j' → t1 i = t2 i) →
          g (finCons a t1) = g (finCons a t2) := by
        intro t1 t2 ht
        apply hind; intro i hi
        if hi0 : i.val = 0 then simp only [finCons, hi0, ↓reduceDIte]
        else
          simp only [finCons, hi0, ↓reduceDIte]
          apply ht ⟨i.val - 1, by omega⟩
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only [j'] at hv
          apply hi; exact Fin.ext (by omega)
      have horth' : dot N f (w ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) = zero := by
        rw [hj_eq]; exact horth
      rw [contractTail_eq_zero_of_orth N hN m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            j' f (fun tail => g (finCons a tail)) hind' horth', mul_zero]

def tailWeight (N : Nat) : (m : Nat) → (Fin m → Fin N → F) → (Fin m → Fin N) → F
  | 0, _, _ => one
  | m + 1, w, tail =>
      mul (w ⟨0, Nat.zero_lt_succ m⟩ (tail ⟨0, Nat.zero_lt_succ m⟩))
          (tailWeight N m (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
            (fun i => tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem tailWeight_ne_zero (N : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F) (tail : Fin m → Fin N),
    (∀ i : Fin m, w i (tail i) ≠ zero) → tailWeight N m w tail ≠ zero
  | 0, _, _, _ => fun h => zero_ne_one h.symm
  | m + 1, _, _, h =>
      mul_ne_zero (h ⟨0, Nat.zero_lt_succ m⟩)
        (tailWeight_ne_zero N m _ _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem contractTail_single (N : Nat) : ∀ (m : Nat) (w : Fin m → Fin N → F)
    (T : (Fin m → Fin N) → F) (tail0 : Fin m → Fin N),
    (∀ tail, tail ≠ tail0 → T tail = zero) →
    contractTail N m w T = mul (tailWeight N m w tail0) (T tail0)
  | 0, _, T, tail0, _ => by
    unfold contractTail tailWeight
    rw [one_mul]
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, w, T, tail0, hzero => by
    unfold contractTail tailWeight
    let a0 := tail0 ⟨0, Nat.zero_lt_succ m⟩
    let t0 : Fin m → Fin N := fun i => tail0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hcons0 : finCons a0 t0 = tail0 := by
      funext i
      if hi : i.val = 0 then
        simp only [finCons, hi, ↓reduceDIte, a0]
        congr 1; exact Fin.ext hi.symm
      else
        simp only [finCons, hi, ↓reduceDIte, t0]
        congr 1; exact Fin.ext (by dsimp only; omega)
    rw [finSum_single a0 (fun a ha => by
      have hz : ∀ tail : Fin m → Fin N, T (finCons a tail) = zero := by
        intro tail
        apply hzero; intro heq
        have := congrFun heq ⟨0, Nat.zero_lt_succ m⟩
        simp only [finCons, ↓reduceDIte] at this
        exact ha this
      rw [contractTail_congr N m _ _ _ hz, contractTail_zero, mul_zero])]
    rw [contractTail_single N m _ _ t0 (fun tail hne => by
      apply hzero; intro heq
      apply hne; funext i
      have := congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simp only [finCons, Nat.add_one_ne_zero, ↓reduceDIte] at this
      exact this)]
    rw [hcons0, mul_assoc]

/-- Helper: splitting `finSum (P + Q)` into `finSum P` and `finSum Q`. -/
private theorem finSum_add_split (P Q : Nat) (f : Fin (P + Q) → F) :
    finSum (P + Q) f =
    add (finSum P (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right P Q)⟩))
        (finSum Q (fun j => f ⟨P + j.val, Nat.add_lt_add_left j.isLt P⟩)) := by
  have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (g : Fin n1 → F),
      finSum n1 g = finSum n2 (fun i => g ⟨i.val, he ▸ i.isLt⟩) := by
    intro n1 n2 he g; subst he; rfl
  have hmp : ∀ {a b : Nat} (xs : List (Fin a)) (φ : Fin a → Fin b) (g : Fin b → F),
      listSum (xs.map φ) g = listSum xs (fun i => g (φ i)) := by
    intro a b xs φ g; induction xs with | nil => rfl | cons y ys ih => simp only [List.map_cons, listSum_cons, ih]
  induction Q with
  | zero =>
    change finSum P f = add (finSum P f) zero
    rw [add_zero]
  | succ q ih =>
    rw [hcast (P + (q + 1)) ((P + q) + 1) (Nat.add_assoc P q 1).symm]
    unfold finSum
    rw [List.finRange_succ_last, listSum_append, listSum_cons, listSum_nil, add_zero, hmp]
    simp only [Fin.val_castSucc]
    have hrec := ih (fun i => f ⟨i.val, by omega⟩)
    unfold finSum at hrec
    rw [hrec, add_assoc]
    congr 1
    rw [List.finRange_succ_last, listSum_append, listSum_cons, listSum_nil, add_zero, hmp]
    simp only [Fin.val_castSucc]
    rfl

/-- Helper: collapsing nested `finSum A (fun i => finSum N (fun j => g i j))` into `finSum (A * N)`. -/
private theorem finSum_prod_collapse {N : Nat} (hN : 0 < N) (A : Nat) (g : Fin A → Fin N → F) :
    finSum A (fun i => finSum N (fun j => g i j)) =
    finSum (A * N) (fun idx =>
      g ⟨idx.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm A N ▸ idx.isLt)⟩
        ⟨idx.val % N, Nat.mod_lt idx.val hN⟩) := by
  have hcast : ∀ (n1 n2 : Nat) (he : n1 = n2) (h : Fin n1 → F),
      finSum n1 h = finSum n2 (fun i => h ⟨i.val, he ▸ i.isLt⟩) := by
    intro n1 n2 he h; subst he; rfl
  have hmp : ∀ {a b : Nat} (xs : List (Fin a)) (φ : Fin a → Fin b) (h : Fin b → F),
      listSum (xs.map φ) h = listSum xs (fun i => h (φ i)) := by
    intro a b xs φ h; induction xs with | nil => rfl | cons y ys ih => simp only [List.map_cons, listSum_cons, ih]
  induction A with
  | zero => rw [hcast (0 * N) 0 (Nat.zero_mul N)]; rfl
  | succ a ih =>
    unfold finSum
    rw [List.finRange_succ_last, listSum_append, listSum_cons, listSum_nil, add_zero, hmp]
    change add (finSum a (fun i => finSum N (fun j => g i.castSucc j))) (finSum N (fun j => g ⟨a, Nat.lt_succ_self a⟩ j)) =
           finSum ((a + 1) * N) _
    rw [ih (fun i j => g i.castSucc j)]
    rw [hcast ((a + 1) * N) (a * N + N) (Nat.succ_mul a N)]
    rw [finSum_add_split (a * N) N]
    congr 1
    apply finSum_congr; intro j
    have hdiv : (a * N + j.val) / N = a := by
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (a * N + j.val) % N = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1
    · exact Fin.ext (by dsimp only; rw [hdiv])
    · exact Fin.ext (by dsimp only; rw [hmod])

/-- **CORE THEOREM (`k = 4 + m`, All Finite Abelian Groups, All Fields)**:
    If `T : (Fin (4 + m) → Fin N) → F` is supported on `(4+m)`-APs of `G` and nonzero on all
    `(4+m)`-APs whose first pair `(x0, x1)` lies in a subset `Good ⊆ Fin N × Fin N`, then
    for ANY slice decomposition of `T` of size `R`: `Good.length ≤ R * N`! -/
theorem slice_rank_mul_N_ge_good [DecidableEq F] {N m R : Nat} (G : FinAbelianGroup N)
    (T : (Fin (4 + m) → Fin N) → F)
    (hsupp : ∀ x, T x ≠ zero → G.IsKAP (4 + m) x)
    (D : SliceDecomp F N (4 + m) R T)
    (Good : List (Fin N × Fin N)) (hndG : Good.Nodup)
    (hgood_nz : ∀ p ∈ Good, T (fun i => G.apPoint p.1 p.2 i.val) ≠ zero) :
    Good.length ≤ R * N := by
  let headIdx : List (Fin R) := (List.finRange R).filter (fun t => decide ((D.terms t).coord.val < 4))
  let tailIdx (j : Fin m) : List (Fin R) :=
    (List.finRange R).filter (fun t => decide ((D.terms t).coord.val = 4 + j.val))
  have hw_ex : ∀ j : Fin m, ∃ wj : Fin N → F,
      (∀ t ∈ tailIdx j, dot N (D.terms t).f wj = zero) ∧
      ((List.finRange N).filter (fun x => decide (wj x = zero))).length ≤ (tailIdx j).length := by
    intro j
    let L := tailIdx j
    let fj : Fin L.length → Fin N → F := fun i => (D.terms (L.get i)).f
    obtain ⟨wj, horth, hzeros⟩ := exists_orth_large_support N L.length fj
    refine ⟨wj, ?_, hzeros⟩
    intro t ht
    obtain ⟨i, hi⟩ := List.get_of_mem ht
    rw [← hi]; exact horth i
  have hw_all : ∃ w : Fin m → Fin N → F,
      (∀ j : Fin m, ∀ t ∈ tailIdx j, dot N (D.terms t).f (w j) = zero) ∧
      (∀ j : Fin m, ((List.finRange N).filter (fun x => decide (w j x = zero))).length ≤ (tailIdx j).length) := by
    have hfin : ∀ (k : Nat) (P : Fin k → (Fin N → F) → Prop),
        (∀ i : Fin k, ∃ u, P i u) → ∃ g : Fin k → Fin N → F, ∀ i : Fin k, P i (g i) := by
      intro k
      induction k with
      | zero => intro _ _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ k' ih =>
        intro P hP
        obtain ⟨u0, hu0⟩ := hP ⟨0, Nat.zero_lt_succ k'⟩
        obtain ⟨g', hg'⟩ := ih (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i => hP ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        refine ⟨finCons u0 g', fun i => ?_⟩
        if hi : i.val = 0 then
          have heq : i = ⟨0, Nat.zero_lt_succ k'⟩ := Fin.ext hi
          subst heq; simpa [finCons] using hu0
        else
          have hlt := i.isLt
          have heq : (⟨i.val - 1 + 1, Nat.succ_lt_succ (by omega : i.val - 1 < k')⟩ : Fin (k' + 1)) = i :=
            Fin.ext (by dsimp only; omega)
          simp only [finCons, hi, ↓reduceDIte]
          have := hg' ⟨i.val - 1, by omega⟩
          rwa [heq] at this
    exact hfin m (fun j wj =>
      (∀ t ∈ tailIdx j, dot N (D.terms t).f wj = zero) ∧
      ((List.finRange N).filter (fun x => decide (wj x = zero))).length ≤ (tailIdx j).length) hw_ex
    |> fun ⟨w, hw⟩ => ⟨w, fun j => (hw j).1, fun j => (hw j).2⟩
  obtain ⟨w, hw_orth, hw_zeros⟩ := hw_all
  let M : (Fin N × Fin N) → (Fin N × Fin N) → F := fun p q =>
    contractTail N m w (fun tail => T (join4 p.1 p.2 q.1 q.2 tail))
  have hslice_tail_zero : ∀ (t : Fin R) (p q : Fin N × Fin N),
      4 ≤ (D.terms t).coord.val →
      contractTail N m w (fun tail =>
        mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
            ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail))) = zero := by
    intro t p q hge4
    have hltc := (D.terms t).coord.isLt
    let j : Fin m := ⟨(D.terms t).coord.val - 4, by omega⟩
    have hce : (D.terms t).coord = ⟨4 + j.val, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
    have hfun : ∀ tail : Fin m → Fin N,
        mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
            ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) =
        mul ((D.terms t).f (tail j)) ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) := by
      intro tail; rw [hce, join4_tail]
    rw [contractTail_congr N m _ _ _ hfun]
    apply contractTail_eq_zero_of_orth N G.posN m w j (D.terms t).f
      (fun tail => (D.terms t).g (join4 p.1 p.2 q.1 q.2 tail))
    · intro t1 t2 ht
      apply (D.terms t).indep; intro i hi
      unfold join4
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      apply ht ⟨i.val - 4, by omega⟩
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [j] at hv
      apply hi; exact Fin.ext (by omega)
    · apply hw_orth j t
      simp only [tailIdx, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
      dsimp only [j]; omega
  let a0 : Fin N := ⟨0, G.posN⟩
  let sliceU (t : Fin R) (u : Fin N) (p : Fin N × Fin N) : F :=
    match (D.terms t).coord.val with
    | 0 => if p.2 = u then (D.terms t).f p.1 else zero
    | 1 => if p.1 = u then (D.terms t).f p.2 else zero
    | 2 => contractTail N m w (fun tail => (D.terms t).g (join4 p.1 p.2 a0 u tail))
    | _ => contractTail N m w (fun tail => (D.terms t).g (join4 p.1 p.2 u a0 tail))
  let sliceV (t : Fin R) (u : Fin N) (q : Fin N × Fin N) : F :=
    match (D.terms t).coord.val with
    | 0 => contractTail N m w (fun tail => (D.terms t).g (join4 a0 u q.1 q.2 tail))
    | 1 => contractTail N m w (fun tail => (D.terms t).g (join4 u a0 q.1 q.2 tail))
    | 2 => if q.2 = u then (D.terms t).f q.1 else zero
    | _ => if q.1 = u then (D.terms t).f q.2 else zero
  have hslice_head_eq : ∀ (t : Fin R) (p q : Fin N × Fin N),
      (D.terms t).coord.val < 4 →
      contractTail N m w (fun tail =>
        mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
            ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail))) =
      finSum N (fun u => mul (sliceU t u p) (sliceV t u q)) := by
    intro t p q hlt4
    have hc4 : (D.terms t).coord.val = 0 ∨ (D.terms t).coord.val = 1 ∨
               (D.terms t).coord.val = 2 ∨ (D.terms t).coord.val = 3 := by omega
    rcases hc4 with h0 | h1 | h2 | h3
    · have hce : (D.terms t).coord = ⟨0, by omega⟩ := Fin.ext h0
      have hg : ∀ tail, (D.terms t).g (join4 p.1 p.2 q.1 q.2 tail) =
                        (D.terms t).g (join4 a0 p.2 q.1 q.2 tail) := by
        intro tail; apply (D.terms t).indep; intro i hi
        have hi0 : ¬ i.val = 0 := fun h => hi (Fin.ext (by omega))
        unfold join4; simp only [hi0, ↓reduceDIte]
      have hfun : ∀ tail,
          mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
              ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) =
          mul ((D.terms t).f p.1) ((D.terms t).g (join4 a0 p.2 q.1 q.2 tail)) := by
        intro tail; rw [hce, join4_0, hg]
      rw [contractTail_congr N m _ _ _ hfun, contractTail_mul_left]
      symm
      rw [finSum_single p.2 (fun u hu => by
        dsimp only [sliceU, sliceV]; rw [h0]
        have hne : p.2 ≠ u := fun h => hu h.symm
        simp only [hne, ↓reduceIte, zero_mul])]
      dsimp only [sliceU, sliceV]; rw [h0]; simp
    · have hce : (D.terms t).coord = ⟨1, by omega⟩ := Fin.ext h1
      have hg : ∀ tail, (D.terms t).g (join4 p.1 p.2 q.1 q.2 tail) =
                        (D.terms t).g (join4 p.1 a0 q.1 q.2 tail) := by
        intro tail; apply (D.terms t).indep; intro i hi
        have hi1 : ¬ i.val = 1 := fun h => hi (Fin.ext (by omega))
        unfold join4
        if h0' : i.val = 0 then simp only [h0', ↓reduceDIte]
        else simp only [h0', hi1, ↓reduceDIte]
      have hfun : ∀ tail,
          mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
              ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) =
          mul ((D.terms t).f p.2) ((D.terms t).g (join4 p.1 a0 q.1 q.2 tail)) := by
        intro tail; rw [hce, join4_1, hg]
      rw [contractTail_congr N m _ _ _ hfun, contractTail_mul_left]
      symm
      rw [finSum_single p.1 (fun u hu => by
        dsimp only [sliceU, sliceV]; rw [h1]
        have hne : p.1 ≠ u := fun h => hu h.symm
        simp only [hne, ↓reduceIte, zero_mul])]
      dsimp only [sliceU, sliceV]; rw [h1]; simp
    · have hce : (D.terms t).coord = ⟨2, by omega⟩ := Fin.ext h2
      have hg : ∀ tail, (D.terms t).g (join4 p.1 p.2 q.1 q.2 tail) =
                        (D.terms t).g (join4 p.1 p.2 a0 q.2 tail) := by
        intro tail; apply (D.terms t).indep; intro i hi
        have hi2 : ¬ i.val = 2 := fun h => hi (Fin.ext (by omega))
        unfold join4
        if h0' : i.val = 0 then simp only [h0', ↓reduceDIte]
        else if h1' : i.val = 1 then simp only [h1', ↓reduceDIte]
        else simp only [h0', h1', hi2, ↓reduceDIte]
      have hfun : ∀ tail,
          mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
              ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) =
          mul ((D.terms t).f q.1) ((D.terms t).g (join4 p.1 p.2 a0 q.2 tail)) := by
        intro tail; rw [hce, join4_2, hg]
      rw [contractTail_congr N m _ _ _ hfun, contractTail_mul_left, mul_comm]
      symm
      rw [finSum_single q.2 (fun u hu => by
        dsimp only [sliceU, sliceV]; rw [h2]
        have hne : q.2 ≠ u := fun h => hu h.symm
        simp only [hne, ↓reduceIte, mul_zero])]
      dsimp only [sliceU, sliceV]; rw [h2]; simp
    · have hce : (D.terms t).coord = ⟨3, by omega⟩ := Fin.ext h3
      have hg : ∀ tail, (D.terms t).g (join4 p.1 p.2 q.1 q.2 tail) =
                        (D.terms t).g (join4 p.1 p.2 q.1 a0 tail) := by
        intro tail; apply (D.terms t).indep; intro i hi
        have hi3 : ¬ i.val = 3 := fun h => hi (Fin.ext (by omega))
        unfold join4
        if h0' : i.val = 0 then simp only [h0', ↓reduceDIte]
        else if h1' : i.val = 1 then simp only [h1', ↓reduceDIte]
        else if h2' : i.val = 2 then simp only [h2', ↓reduceDIte]
        else simp only [h0', h1', h2', hi3, ↓reduceDIte]
      have hfun : ∀ tail,
          mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
              ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)) =
          mul ((D.terms t).f q.2) ((D.terms t).g (join4 p.1 p.2 q.1 a0 tail)) := by
        intro tail; rw [hce, join4_3, hg]
      rw [contractTail_congr N m _ _ _ hfun, contractTail_mul_left, mul_comm]
      symm
      rw [finSum_single q.1 (fun u hu => by
        dsimp only [sliceU, sliceV]; rw [h3]
        have hne : q.1 ≠ u := fun h => hu h.symm
        simp only [hne, ↓reduceIte, mul_zero])]
      dsimp only [sliceU, sliceV]; rw [h3]; simp
  let Rflat := headIdx.length * N
  let idxPair (idx : Fin Rflat) : Fin headIdx.length × Fin N :=
    (⟨idx.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm headIdx.length N ▸ idx.isLt)⟩,
     ⟨idx.val % N, Nat.mod_lt idx.val G.posN⟩)
  let Uflat (idx : Fin Rflat) (p : Fin N × Fin N) : F :=
    sliceU (headIdx.get (idxPair idx).1) (idxPair idx).2 p
  let Vflat (idx : Fin Rflat) (q : Fin N × Fin N) : F :=
    sliceV (headIdx.get (idxPair idx).1) (idxPair idx).2 q
  have hM_rank : ∀ p q, M p q = finSum Rflat (fun idx => mul (Uflat idx p) (Vflat idx q)) := by
    intro p q
    dsimp only [M]
    rw [contractTail_congr N m _ _ _ (fun tail => D.eq_sum (join4 p.1 p.2 q.1 q.2 tail)),
        contractTail_finSum]
    have hsplit_R : ∀ (l : List (Fin R)) (g : Fin R → F),
        (∀ t ∈ l, ¬ ((D.terms t).coord.val < 4) → g t = zero) →
        listSum l g = listSum (l.filter (fun t => decide ((D.terms t).coord.val < 4))) g := by
      intro l g hg
      induction l with
      | nil => rfl
      | cons t ts ih =>
        rw [listSum_cons, List.filter_cons]
        if ht : (D.terms t).coord.val < 4 then
          simp only [ht, decide_true, ↓reduceIte, listSum_cons]
          rw [ih (fun s hs h => hg s (List.mem_cons_of_mem _ hs) h)]
        else
          simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hg t (List.mem_cons_self ..) ht, zero_add,
              ih (fun s hs h => hg s (List.mem_cons_of_mem _ hs) h)]
    unfold finSum
    rw [hsplit_R (List.finRange R) _ (fun t _ hnot => hslice_tail_zero t p q (by omega))]
    have hhead_rw : listSum headIdx (fun t =>
        contractTail N m w (fun tail =>
          mul ((D.terms t).f (join4 p.1 p.2 q.1 q.2 tail (D.terms t).coord))
              ((D.terms t).g (join4 p.1 p.2 q.1 q.2 tail)))) =
        listSum headIdx (fun t => finSum N (fun u => mul (sliceU t u p) (sliceV t u q))) := by
      apply listSum_congr; intro t ht
      simp only [headIdx, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at ht
      exact hslice_head_eq t p q ht
    rw [hhead_rw]
    have hlist_fin : ∀ (L : List (Fin R)) (h : Fin R → F),
        listSum L h = finSum L.length (fun i => h (L.get i)) := by
      intro L h
      induction L with
      | nil => rfl
      | cons a as ih =>
        rw [listSum_cons, ih]
        unfold finSum
        simp only [List.length_cons]
        rw [List.finRange_succ, listSum_cons]
        congr 1
        have hmap : ∀ (xs : List (Fin as.length)) (f : Fin (as.length + 1) → F),
            listSum (xs.map Fin.succ) f = listSum xs (fun i => f i.succ) := by
          intro xs f
          induction xs with
          | nil => rfl
          | cons y ys ihy => simp only [List.map_cons, listSum_cons, ihy]
        rw [hmap]
        rfl
    rw [hlist_fin headIdx]
    exact finSum_prod_collapse G.posN headIdx.length
      (fun i j => mul (sliceU (headIdx.get i) j p) (sliceV (headIdx.get i) j q))
  let Surv : List (Fin N × Fin N) :=
    Good.filter (fun p => (List.finRange m).all (fun j => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) ≠ zero)))
  let p23 (p : Fin N × Fin N) : Fin N × Fin N := (G.apPoint p.1 p.2 2, G.apPoint p.1 p.2 3)
  have hM_diag : ∀ s : Fin Surv.length, M (Surv.get s) (p23 (Surv.get s)) ≠ zero := by
    intro s
    let p := Surv.get s
    have hp_mem : p ∈ Surv := List.get_mem Surv s
    simp only [Surv, List.mem_filter, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hp_mem
    obtain ⟨hp_good, hp_wnz⟩ := hp_mem
    let tail0 : Fin m → Fin N := fun j => G.apPoint p.1 p.2 (4 + j.val)
    have hjoin0 : join4 p.1 p.2 (p23 p).1 (p23 p).2 tail0 = fun i : Fin (4 + m) => G.apPoint p.1 p.2 i.val := by
      funext i
      unfold join4
      split; · next h0 => rw [h0, G.apPoint_zero]
      split; · next _ h1 => rw [h1, G.apPoint_one]
      split; · next _ _ h2 => rw [h2]
      split; · next _ _ _ h3 => rw [h3]
      · dsimp only [tail0]; congr 1; omega
    have honly : ∀ tail : Fin m → Fin N, tail ≠ tail0 →
        T (join4 p.1 p.2 (p23 p).1 (p23 p).2 tail) = zero := by
      intro tail hne
      if hz : T (join4 p.1 p.2 (p23 p).1 (p23 p).2 tail) = zero then exact hz
      else
        exfalso
        have hkap := hsupp _ hz
        have heq := G.isKAP_eq_apPoint (by omega) hkap
        apply hne; funext j
        have hj := heq ⟨4 + j.val, by omega⟩
        rw [join4_tail, join4_0, join4_1] at hj
        exact hj
    dsimp only [M]
    rw [contractTail_single N m w _ tail0 honly, hjoin0]
    exact mul_ne_zero (tailWeight_ne_zero N m w tail0 hp_wnz) (hgood_nz p hp_good)
  have hM_off : ∀ s t : Fin Surv.length, s ≠ t → M (Surv.get s) (p23 (Surv.get t)) = zero := by
    intro s t hst
    have hndS : Surv.Nodup := nodup_filter _ hndG
    have hp_ne : Surv.get s ≠ Surv.get t := fun h => hst (nodup_get_inj hndS h)
    have h23_ne : p23 (Surv.get s) ≠ p23 (Surv.get t) := by
      intro heq
      have h2 := congrArg Prod.fst heq
      have h3 := congrArg Prod.snd heq
      obtain ⟨e1, e2⟩ := G.ap_pair_23_injective h2 h3
      apply hp_ne; exact Prod.ext e1 e2
    dsimp only [M]
    have hall_zero : ∀ tail : Fin m → Fin N,
        T (join4 (Surv.get s).1 (Surv.get s).2 (p23 (Surv.get t)).1 (p23 (Surv.get t)).2 tail) = zero := by
      intro tail
      if hz : T (join4 (Surv.get s).1 (Surv.get s).2 (p23 (Surv.get t)).1 (p23 (Surv.get t)).2 tail) = zero then
        exact hz
      else
        exfalso
        have hkap := hsupp _ hz
        have heq := G.isKAP_eq_apPoint (by omega) hkap
        have h2 := heq ⟨2, by omega⟩
        have h3 := heq ⟨3, by omega⟩
        rw [join4_0, join4_1, join4_2] at h2
        rw [join4_0, join4_1, join4_3] at h3
        exact h23_ne (Prod.ext h2.symm h3.symm)
    rw [contractTail_congr N m _ _ _ hall_zero, contractTail_zero]
  have hSurv_le : Surv.length ≤ headIdx.length * N :=
    rank_ge_of_diag_submatrix M Rflat Uflat Vflat hM_rank Surv.length
      (fun s => Surv.get s) (fun s => p23 (Surv.get s)) hM_diag hM_off
  let badFor (j : Fin m) : List (Fin N × Fin N) :=
    Good.filter (fun p => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) = zero))
  have hbad_le : ∀ j : Fin m, (badFor j).length ≤ (tailIdx j).length * N := by
    intro j
    let Zj : List (Fin N) := (List.finRange N).filter (fun b => decide (w j b = zero))
    have hsub_union : ∀ (zs : List (Fin N)) (L : List (Fin N × Fin N)),
        L.Nodup →
        (∀ p ∈ L, G.apPoint p.1 p.2 (4 + j.val) ∈ zs) →
        L.length ≤ zs.length * N := by
      intro zs
      induction zs with
      | nil =>
        intro L _ hmem
        cases L with
        | nil => simp
        | cons p _ => exact False.elim (List.not_mem_nil (hmem p (List.mem_cons_self ..)))
      | cons b bs ih =>
        intro L hndL hmem
        let Lb := L.filter (fun p => decide (G.apPoint p.1 p.2 (4 + j.val) = b))
        let Lr := L.filter (fun p => decide (G.apPoint p.1 p.2 (4 + j.val) ≠ b))
        have hpart : L.length = Lb.length + Lr.length := by
          have hgen : ∀ (xs : List (Fin N × Fin N)) (P : Fin N × Fin N → Bool),
              xs.length = (xs.filter P).length + (xs.filter (fun x => !P x)).length := by
            intro xs P
            induction xs with
            | nil => simp
            | cons x xs' ihx =>
              simp only [List.length_cons, List.filter_cons]
              cases P x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
          have heq : Lr = L.filter (fun p => !(decide (G.apPoint p.1 p.2 (4 + j.val) = b))) := rfl
          rw [heq]; exact hgen L _
        have hLb_le : Lb.length ≤ N := by
          have hfib := G.apPoint_fiber_length_eq (4 + j.val) b
          have hsub_fib : ∀ p ∈ Lb, p ∈ (allPairsList N).filter (fun p => decide (G.apPoint p.1 p.2 (4 + j.val) = b)) := by
            intro p hp
            simp only [Lb, List.mem_filter, decide_eq_true_eq] at hp
            simp only [allPairsList, List.mem_filter, List.mem_flatMap, List.mem_map,
              List.mem_finRange, true_and, decide_eq_true_eq]
            exact ⟨⟨p.1, p.2, rfl⟩, hp.2⟩
          have hle := nodup_subset_length_le (nodup_filter _ hndL) hsub_fib
          dsimp only [Lb] at hle ⊢
          omega
        have hLr_le : Lr.length ≤ bs.length * N := by
          apply ih Lr (nodup_filter _ hndL)
          intro p hp
          simp only [Lr, List.mem_filter, decide_eq_true_eq] at hp
          cases List.mem_cons.mp (hmem p hp.1) with
          | inl he => exact False.elim (hp.2 he)
          | inr hm => exact hm
        simp only [List.length_cons, Nat.succ_mul]; omega
    have h1 : (badFor j).length ≤ Zj.length * N := by
      apply hsub_union Zj (badFor j) (nodup_filter _ hndG)
      intro p hp
      simp only [badFor, List.mem_filter, decide_eq_true_eq] at hp
      simp only [Zj, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
      exact hp.2
    exact Nat.le_trans h1 (Nat.mul_le_mul_right N (hw_zeros j))
  have hGood_le : Good.length ≤ Surv.length + ((List.finRange m).map (fun j => (badFor j).length)).foldr (· + ·) 0 := by
    have hgen : ∀ (xs : List (Fin N × Fin N)),
        xs.length ≤ (xs.filter (fun p => (List.finRange m).all (fun j => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) ≠ zero)))).length +
          ((List.finRange m).map (fun j => (xs.filter (fun p => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) = zero))).length)).foldr (· + ·) 0 := by
      intro xs
      induction xs with
      | nil =>
        have h0 : ∀ (l : List (Fin m)), (l.map (fun _ => 0)).foldr (· + ·) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
        simp [h0]
      | cons p ps ih =>
        simp only [List.length_cons, List.filter_cons]
        have hmono : ∀ (ks : List (Fin m)),
            (ks.map (fun k => (ps.filter (fun x => decide (w k (G.apPoint x.1 x.2 (4 + k.val)) = zero))).length)).foldr (· + ·) 0 ≤
            (ks.map (fun k => ((if decide (w k (G.apPoint p.1 p.2 (4 + k.val)) = zero) = true then
              p :: ps.filter (fun x => decide (w k (G.apPoint x.1 x.2 (4 + k.val)) = zero))
              else ps.filter (fun x => decide (w k (G.apPoint x.1 x.2 (4 + k.val)) = zero))).length))).foldr (· + ·) 0 := by
          intro ks
          induction ks with
          | nil => exact Nat.le_refl 0
          | cons k ks' ihk =>
            simp only [List.map_cons, List.foldr_cons]
            cases decide (w k (G.apPoint p.1 p.2 (4 + k.val)) = zero)
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte, List.length_cons]; omega
        cases hall : (List.finRange m).all (fun j => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) ≠ zero))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep : ∀ (l : List (Fin m)),
              (∃ j0 ∈ l, w j0 (G.apPoint p.1 p.2 (4 + j0.val)) = zero) →
              (l.map (fun j => (ps.filter (fun x => decide (w j (G.apPoint x.1 x.2 (4 + j.val)) = zero))).length)).foldr (· + ·) 0 + 1 ≤
              (l.map (fun j => ((if decide (w j (G.apPoint p.1 p.2 (4 + j.val)) = zero) = true then
                p :: ps.filter (fun x => decide (w j (G.apPoint x.1 x.2 (4 + j.val)) = zero))
                else ps.filter (fun x => decide (w j (G.apPoint x.1 x.2 (4 + j.val)) = zero))).length))).foldr (· + ·) 0 := by
            intro l
            induction l with
            | nil => rintro ⟨_, h, _⟩; cases h
            | cons j js ihj =>
              rintro ⟨j0, hj0, hzero0⟩
              simp only [List.map_cons, List.foldr_cons]
              cases List.mem_cons.mp hj0 with
              | inl he =>
                subst he
                simp only [hzero0, decide_true, ↓reduceIte, List.length_cons]
                have := hmono js; omega
              | inr hm =>
                have hrec := ihj ⟨j0, hm, hzero0⟩
                cases decide (w j (G.apPoint p.1 p.2 (4 + j.val)) = zero)
                · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte, List.length_cons]; omega
          have hex0 : ∃ j0 ∈ List.finRange m, w j0 (G.apPoint p.1 p.2 (4 + j0.val)) = zero := by
            have hfind : ∀ (l : List (Fin m)), l.all (fun j => decide (w j (G.apPoint p.1 p.2 (4 + j.val)) ≠ zero)) = false →
                ∃ j0 ∈ l, w j0 (G.apPoint p.1 p.2 (4 + j0.val)) = zero := by
              intro l
              induction l with
              | nil => intro h; cases h
              | cons j js ihj =>
                intro h; simp only [List.all_cons, Bool.and_eq_false_iff] at h
                cases h with
                | inl hj =>
                  have hz : w j (G.apPoint p.1 p.2 (4 + j.val)) = zero := by
                    if h0 : w j (G.apPoint p.1 p.2 (4 + j.val)) = zero then exact h0
                    else rw [decide_eq_true h0] at hj; cases hj
                  exact ⟨j, List.mem_cons_self .., hz⟩
                | inr hjs =>
                  obtain ⟨j0, hj0, hz⟩ := ihj hjs
                  exact ⟨j0, List.mem_cons_of_mem _ hj0, hz⟩
            exact hfind (List.finRange m) hall
          have hinc := hstep (List.finRange m) hex0
          omega
        · simp only [↓reduceIte, List.length_cons]
          have := hmono (List.finRange m); omega
    exact hgen Good
  have hsum_bad : ((List.finRange m).map (fun j => (badFor j).length)).foldr (· + ·) 0 ≤
      (((List.finRange m).map (fun j => (tailIdx j).length)).foldr (· + ·) 0) * N := by
    have hgen : ∀ (l : List (Fin m)),
        (l.map (fun j => (badFor j).length)).foldr (· + ·) 0 ≤
        ((l.map (fun j => (tailIdx j).length)).foldr (· + ·) 0) * N := by
      intro l
      induction l with
      | nil => simp
      | cons j js ih =>
        simp only [List.map_cons, List.foldr_cons, Nat.add_mul]
        have hj := hbad_le j
        omega
    exact hgen (List.finRange m)
  have hpart_R : headIdx.length + ((List.finRange m).map (fun j => (tailIdx j).length)).foldr (· + ·) 0 = R := by
    have hgen : ∀ (l : List (Fin R)),
        (l.filter (fun t => decide ((D.terms t).coord.val < 4))).length +
        ((List.finRange m).map (fun j => (l.filter (fun t => decide ((D.terms t).coord.val = 4 + j.val))).length)).foldr (· + ·) 0 =
        l.length := by
      intro l
      induction l with
      | nil =>
        have h0 : ∀ (ks : List (Fin m)), (ks.map (fun _ => 0)).foldr (· + ·) 0 = 0 := by
          intro ks; induction ks with | nil => rfl | cons _ _ ih => simp [ih]
        simp [h0]
      | cons t ts ih =>
        simp only [List.length_cons, List.filter_cons]
        if ht4 : (D.terms t).coord.val < 4 then
          simp only [ht4, decide_true, ↓reduceIte, List.length_cons]
          have hno : ∀ (ks : List (Fin m)),
              (ks.map (fun j => (if decide ((D.terms t).coord.val = 4 + j.val) = true then
                t :: ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))
                else ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))).length)).foldr (· + ·) 0 =
              (ks.map (fun j => (ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))).length)).foldr (· + ·) 0 := by
            intro ks
            induction ks with
            | nil => rfl
            | cons j js ihk =>
              simp only [List.map_cons, List.foldr_cons]
              have hne : ¬ (D.terms t).coord.val = 4 + j.val := by omega
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, ihk]
          rw [hno]; omega
        else
          simp only [ht4, decide_false, Bool.false_eq_true, ↓reduceIte]
          let j0 : Fin m := ⟨(D.terms t).coord.val - 4, by have := (D.terms t).coord.isLt; omega⟩
          have huniq : ∀ (ks : List (Fin m)), ks.Nodup →
              (ks.map (fun j => (if decide ((D.terms t).coord.val = 4 + j.val) = true then
                t :: ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))
                else ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))).length)).foldr (· + ·) 0 =
              (ks.map (fun j => (ts.filter (fun s => decide ((D.terms s).coord.val = 4 + j.val))).length)).foldr (· + ·) 0 +
              (if j0 ∈ ks then 1 else 0) := by
            intro ks hndK
            induction ks with
            | nil => simp
            | cons j js ihk =>
              have ⟨hj_not, hnd_js⟩ := List.nodup_cons.mp hndK
              simp only [List.map_cons, List.foldr_cons, List.mem_cons]
              if heq : j = j0 then
                subst heq
                rw [ihk hnd_js]
                have hhit : (D.terms t).coord.val = 4 + j0.val := by dsimp only [j0]; omega
                simp only [hhit, decide_true, ↓reduceIte, List.length_cons, true_or, hj_not]
                omega
              else
                have hno : ¬ (D.terms t).coord.val = 4 + j.val := by
                  intro h; apply heq; apply Fin.ext; dsimp only [j0]; omega
                have hne' : j0 ≠ j := fun h => heq h.symm
                simp only [hno, decide_false, Bool.false_eq_true, ↓reduceIte, hne', false_or]
                rw [ihk hnd_js]; omega
          rw [huniq (List.finRange m) (List.nodup_finRange m)]
          simp only [List.mem_finRange, ↓reduceIte]; omega
    have h := hgen (List.finRange R)
    rw [List.length_finRange] at h
    exact h
  have hfinal : Good.length ≤ (headIdx.length + ((List.finRange m).map (fun j => (tailIdx j).length)).foldr (· + ·) 0) * N := by
    rw [Nat.add_mul]; omega
  rwa [hpart_R] at hfinal

/-- **HEADLINE THEOREM 2A (Karingula–Lovett 2026 — Maximal Slice Rank of `k`-AP Tensors, All `k ≥ 4`,
    All Finite Abelian Groups `G`, All Fields `𝔽`)**:
    If `T : (Fin k → Fin N) → F` (`k ≥ 4`) is supported on `k`-APs of `G` and nonzero on EVERY
    `k`-AP of `G`, then ANY slice decomposition of `T` has at least `N = |G|` slices! -/
theorem karingula_lovett_slice_rank_maximal [DecidableEq F] {N k R : Nat} (hk : 4 ≤ k) (G : FinAbelianGroup N)
    (T : (Fin k → Fin N) → F)
    (hsupp : ∀ x, T x ≠ zero → G.IsKAP k x)
    (hkap_nz : ∀ a d : Fin N, T (fun i => G.op a (G.smul i.val d)) ≠ zero)
    (D : SliceDecomp F N k R T) :
    N ≤ R := by
  let m := k - 4
  have hkm : 4 + m = k := by omega
  let castF : Fin (4 + m) → Fin k := fun i => ⟨i.val, hkm ▸ i.isLt⟩
  let castInv : Fin k → Fin (4 + m) := fun i => ⟨i.val, hkm.symm ▸ i.isLt⟩
  let T' : (Fin (4 + m) → Fin N) → F := fun x => T (fun i => x (castInv i))
  have hsupp' : ∀ x, T' x ≠ zero → G.IsKAP (4 + m) x := by
    intro x hnz
    obtain ⟨a, d, hall⟩ := hsupp _ hnz
    exact ⟨a, d, fun i => hall (castF i)⟩
  let D' : SliceDecomp F N (4 + m) R T' := {
    terms := fun t => {
      coord := castInv (D.terms t).coord
      f := (D.terms t).f
      g := fun x => (D.terms t).g (fun i => x (castInv i))
      indep := fun x y hxy => by
        apply (D.terms t).indep; intro j hj
        apply hxy (castInv j)
        intro heq; apply hj; apply Fin.ext
        exact congrArg (fun u : Fin (4 + m) => u.val) heq
    }
    eq_sum := fun x => D.eq_sum (fun i => x (castInv i))
  }
  have hgood_nz : ∀ p ∈ allPairsList N, T' (fun i => G.apPoint p.1 p.2 i.val) ≠ zero := by
    intro p _
    exact hkap_nz p.1 (G.sub p.2 p.1)
  have hmul := slice_rank_mul_N_ge_good G T' hsupp' D' (allPairsList N) (allPairsList_nodup N) hgood_nz
  rw [allPairsList_length] at hmul
  exact Nat.le_of_mul_le_mul_right hmul G.posN

/-- **HEADLINE THEOREM 2B (Nontrivial `k`-AP Tensor Barrier — `sliceRank ≥ |G| - 1`)**:
    If `T : (Fin k → Fin N) → F` (`k ≥ 4`) is supported on `k`-APs of `G` and nonzero on
    EVERY nontrivial `k`-AP (`d ≠ 0`), then ANY slice decomposition has at least `N - 1` slices! -/
theorem karingula_lovett_nontrivial_kap_ge_sub_one [DecidableEq F] {N k R : Nat} (hk : 4 ≤ k) (G : FinAbelianGroup N)
    (T : (Fin k → Fin N) → F)
    (hsupp : ∀ x, T x ≠ zero → G.IsKAP k x)
    (hnontriv_nz : ∀ a d : Fin N, d ≠ G.z → T (fun i => G.op a (G.smul i.val d)) ≠ zero)
    (D : SliceDecomp F N k R T) :
    N - 1 ≤ R := by
  let m := k - 4
  have hkm : 4 + m = k := by omega
  let castF : Fin (4 + m) → Fin k := fun i => ⟨i.val, hkm ▸ i.isLt⟩
  let castInv : Fin k → Fin (4 + m) := fun i => ⟨i.val, hkm.symm ▸ i.isLt⟩
  let T' : (Fin (4 + m) → Fin N) → F := fun x => T (fun i => x (castInv i))
  have hsupp' : ∀ x, T' x ≠ zero → G.IsKAP (4 + m) x := by
    intro x hnz
    obtain ⟨a, d, hall⟩ := hsupp _ hnz
    exact ⟨a, d, fun i => hall (castF i)⟩
  let D' : SliceDecomp F N (4 + m) R T' := {
    terms := fun t => {
      coord := castInv (D.terms t).coord
      f := (D.terms t).f
      g := fun x => (D.terms t).g (fun i => x (castInv i))
      indep := fun x y hxy => by
        apply (D.terms t).indep; intro j hj
        apply hxy (castInv j)
        intro heq; apply hj; apply Fin.ext
        exact congrArg (fun u : Fin (4 + m) => u.val) heq
    }
    eq_sum := fun x => D.eq_sum (fun i => x (castInv i))
  }
  let Good : List (Fin N × Fin N) := (allPairsList N).filter (fun p => decide (p.1 ≠ p.2))
  have hlen_good : Good.length = (N - 1) * N := by
    have hgen : ∀ (l : List (Fin N)),
        ((l.flatMap (fun x0 => (List.finRange N).map (fun x1 => (x0, x1)))).filter
          (fun p => decide (p.1 ≠ p.2))).length = l.length * (N - 1) := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
        have hrow : (((List.finRange N).map (fun x1 => (a, x1))).filter (fun p => decide (p.1 ≠ p.2))).length = N - 1 := by
          have h1 : ∀ (xs : List (Fin N)),
              ((xs.map (fun x1 => (a, x1))).filter (fun p => decide (p.1 ≠ p.2))).length =
              (xs.filter (fun x1 => decide (a ≠ x1))).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs' ihx =>
              simp only [List.map_cons, List.filter_cons]
              cases decide (a ≠ x)
              · simp only [Bool.false_eq_true, ↓reduceIte, ihx]
              · simp only [↓reduceIte, List.length_cons, ihx]
          rw [h1]
          have hpart : (List.finRange N).length =
              ((List.finRange N).filter (fun x1 => decide (a = x1))).length +
              ((List.finRange N).filter (fun x1 => decide (a ≠ x1))).length := by
            have h2 : ∀ (xs : List (Fin N)),
                xs.length = (xs.filter (fun x => decide (a = x))).length +
                            (xs.filter (fun x => decide (a ≠ x))).length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x xs' ihx =>
                simp only [List.length_cons, List.filter_cons]
                if hax : a = x then
                  have hd1 : decide (a = x) = true := decide_eq_true hax
                  have hd2 : decide (a ≠ x) = false := decide_eq_false (fun h => h hax)
                  rw [hd1, hd2]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
                else
                  have hd1 : decide (a = x) = false := decide_eq_false hax
                  have hd2 : decide (a ≠ x) = true := decide_eq_true hax
                  rw [hd1, hd2]
                  simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  omega
            exact h2 (List.finRange N)
          have heq1 : ((List.finRange N).filter (fun x1 => decide (a = x1))).length = 1 := by
            have hmem : ∀ x ∈ (List.finRange N).filter (fun x1 => decide (a = x1)), x = a := by
              intro x hx; simp only [List.mem_filter, decide_eq_true_eq] at hx; exact hx.2.symm
            have hnd1 := nodup_filter (fun x1 => decide (a = x1)) (List.nodup_finRange N)
            have ha_in : a ∈ (List.finRange N).filter (fun x1 => decide (a = x1)) := by
              simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, and_self]
            cases hf : (List.finRange N).filter (fun x1 => decide (a = x1)) with
            | nil => rw [hf] at ha_in; cases ha_in
            | cons x xs =>
              rw [hf] at hnd1 hmem
              have hx := hmem x (List.mem_cons_self ..)
              cases xs with
              | nil => rfl
              | cons y _ =>
                have hy := hmem y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                have ⟨hx_not, _⟩ := List.nodup_cons.mp hnd1
                exact False.elim (hx_not (hx ▸ hy ▸ List.mem_cons_self ..))
          rw [List.length_finRange, heq1] at hpart
          omega
        rw [hrow, List.length_cons, Nat.succ_mul, Nat.add_comm]
    dsimp only [Good, allPairsList]
    rw [hgen, List.length_finRange, Nat.mul_comm]
  have hgood_nz : ∀ p ∈ Good, T' (fun i => G.apPoint p.1 p.2 i.val) ≠ zero := by
    intro p hp
    simp only [Good, List.mem_filter, decide_eq_true_eq] at hp
    have hd_ne : G.sub p.2 p.1 ≠ G.z := by
      intro hd0
      have h := G.sub_add_cancel p.2 p.1
      rw [hd0, G.z_op] at h
      exact hp.2 h
    exact hnontriv_nz p.1 (G.sub p.2 p.1) hd_ne
  have hmul := slice_rank_mul_N_ge_good G T' hsupp' D' Good (nodup_filter _ (allPairsList_nodup N)) hgood_nz
  rw [hlen_good] at hmul
  exact Nat.le_of_mul_le_mul_right hmul G.posN

end SliceRank

/-! ## Section 5. Concrete Field & Group Instances, Non-Vacuity & Negative Tamper Controls -/

/-- Exact `𝔽_2` (`Bool`) field instance. -/
instance instFieldGF2 : FieldLike Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- Exact `𝔽_3` (`Fin 3`) field instance. -/
instance instFieldGF3 : FieldLike (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := a
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- Exact cyclic group `Z_N` for every `N ≥ 1`. -/
def cyclicGroup (N : Nat) (hN : 0 < N) : FinAbelianGroup N where
  posN := hN
  z := ⟨0, hN⟩
  op a b := ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  inv a := ⟨(N - a.val) % N, Nat.mod_lt _ hN⟩
  op_assoc := fun a b c => Fin.ext (by simp [Nat.add_assoc])
  op_comm := fun a b => Fin.ext (by simp [Nat.add_comm])
  z_op := fun a => Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  inv_op := fun a => Fin.ext (by
    dsimp only
    have ha : a.val < N := a.isLt
    if h0 : a.val = 0 then
      simp [h0]
    else
      have hsub : N - a.val < N := by omega
      rw [Nat.mod_eq_of_lt hsub, show N - a.val + a.val = N by omega, Nat.mod_self])

/-- Exact `k`-AP indicator tensor on `Z_N` over `𝔽_2` (`Bool`). -/
def kapIndicatorGF2 (N : Nat) (hN : 0 < N) (k : Nat) (x : Fin k → Fin N) : Bool :=
  (List.finRange N).any fun a =>
    (List.finRange N).any fun d =>
      (List.finRange k).all fun i =>
        x i == (cyclicGroup N hN).op a ((cyclicGroup N hN).smul i.val d)

/-- Non-vacuity theorem: over `𝔽_2`, the `4`-AP indicator tensor on `Z_5` has slice rank `≥ 5`. -/
theorem nonvacuity_Z5_GF2_4ap_slice_rank_ge_5 {R : Nat}
    (D : SliceDecomp Bool 5 4 R (kapIndicatorGF2 5 (by decide) 4)) :
    5 ≤ R := by
  apply karingula_lovett_slice_rank_maximal (by decide) (cyclicGroup 5 (by decide))
    (kapIndicatorGF2 5 (by decide) 4) _ _ D
  · intro x hnz
    have htrue : kapIndicatorGF2 5 (by decide) 4 x = true := by
      cases h : kapIndicatorGF2 5 (by decide) 4 x
      · exact False.elim (hnz h)
      · rfl
    simp only [kapIndicatorGF2, List.any_eq_true, List.all_eq_true, List.mem_finRange,
      true_and, true_implies, beq_iff_eq] at htrue
    exact htrue
  · intro a d hfalse
    have htrue : kapIndicatorGF2 5 (by decide) 4 (fun i => (cyclicGroup 5 (by decide)).op a ((cyclicGroup 5 (by decide)).smul i.val d)) = true := by
      simp only [kapIndicatorGF2, List.any_eq_true, List.all_eq_true, List.mem_finRange,
        true_and, true_implies, beq_iff_eq]
      exact ⟨a, d, fun _ => rfl⟩
    rw [htrue] at hfalse; cases hfalse

/-- Non-vacuity theorem over `𝔽_3` on `Z_4` (even order, zero division-by-2 dependence!). -/
theorem nonvacuity_Z4_GF3_4ap_slice_rank_ge_4 {R : Nat}
    (T : (Fin 4 → Fin 4) → Fin 3)
    (hsupp : ∀ x, T x ≠ FieldLike.zero → (cyclicGroup 4 (by decide)).IsKAP 4 x)
    (hnz : ∀ a d : Fin 4, T (fun i => (cyclicGroup 4 (by decide)).op a ((cyclicGroup 4 (by decide)).smul i.val d)) ≠ FieldLike.zero)
    (D : SliceDecomp (Fin 3) 4 4 R T) :
    4 ≤ R :=
  karingula_lovett_slice_rank_maximal (by decide) (cyclicGroup 4 (by decide)) T hsupp hnz D

/-- Negative tamper control: in `Z_4` (even order), the 3-AP map `(x0, x1) ↦ apPoint x0 x1 2`
    is NOT injective (`(0, 1)` and `(0, 3)` both map to `2`), sharply demarcating why `k ≥ 4`
    forces maximal slice rank while `k = 3` allows Ellenberg–Gijswijt exponential savings! -/
theorem tamper_k3_not_injective_on_Z4 :
    let G := cyclicGroup 4 (by decide)
    G.apPoint ⟨0, by decide⟩ ⟨1, by decide⟩ 2 = G.apPoint ⟨0, by decide⟩ ⟨3, by decide⟩ 2 ∧
    (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by
  refine ⟨?_, by decide⟩
  simp [cyclicGroup, FinAbelianGroup.apPoint, FinAbelianGroup.sub, FinAbelianGroup.smul]
  decide

end SliceRankObstruction
