import Challenge

-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Solution — Constructive Proofs of the Algebraic & Polynomial Obstruction Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) proofs discharging all six
challenge specifications in `Challenge.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-!
# Csajbók–Nagy (2026) Universal All-`m` Cyclic 3-AP Saturation Bound (`s_3(Z_m) < 2√m`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`, zero custom axioms!)
Lean 4.35.0 formalization of **Link 5** of the Algebraic & Polynomial Obstruction Chain,
formalizing the universal cyclic 3-AP saturation upper bound of
**Bence Csajbók & Zoltán Lóránt Nagy (Jun 2026, `arXiv:2606.30186v1`, External Track 8)**:

**Headline Theorem (`csajbok_nagy_all_m_lt_two_sqrt`):**
  `∀ m : Nat, 1 ≤ m → ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m`

i.e., for **EVERY** positive integer modulus `m ≥ 1`, there exists a maximal (complete /
saturated) 3-AP-free subset `A ⊆ Z/mZ` of size strictly less than `2√m` (`|A|^2 < 4m`),
extending our prior prime-base saturation theorem (`PrimeBaseSaturation.lean`) from
specific prime-power moduli to **EVERY** cyclic group `Z/mZ`!

## Proof Architecture (Pure Mixed-Radix `{3, 4}` Construction)
1. For any radix list `rs : List Nat` with all entries in `{3, 4}`, define recursively:
   - `mixedMax [] = 0`, `mixedMax (r :: rs) = 1 + r * mixedMax rs`
   - `mixedSet [] = [0]`, `mixedSet (r :: rs) = (mixedSet rs).map (r * ·) ++ (mixedSet rs).map (r * · + 1)`
2. Prove universally (zero `Int`, pure `Nat` induction):
   - `mixedSet_length`: `(mixedSet rs).length = 2 ^ rs.length`
   - `mixedSet_nodup`: `(mixedSet rs).Nodup`
   - `mixedSet_le_max`: `∀ x ∈ mixedSet rs, x ≤ mixedMax rs`
   - `mixedSet_ap3_free_nat`: `∀ x y z ∈ mixedSet rs, x + z = 2 * y → x = y ∧ y = z`
   - `mixedSet_covers_shifted`: `∀ v ≤ 3 * mixedMax rs, ∃ x y ∈ mixedSet rs, 2 * y + mixedMax rs = v + x`
3. Deduce `mixedSet_complete_3ap_free_mod`: for EVERY `m` in `[2 * mixedMax rs + 1, 3 * mixedMax rs + 1]`,
   `Complete3APFreeMod m (mixedSet rs)` holds!
4. Using ONLY 5 mixed-radix profiles `(k copies of 3) ++ (b copies of 4)` with `k ∈ {0, 1, 2, 3, 4}`
   (`k + b = a + 1`, `|A|^2 = 4^{a+1} < 4 * m`), tile EVERY dyadic-4 block `[4^a + 1, 4^{a+1}]` for
   all `a ≥ 4` (`m ≥ 257`), plus explicit `(k, b)` coverage for `m ∈ {1, 3, 4, 9..16, 27..64, 81..256}`,
   and pure kernel-checked (`decide`) small complete witnesses for the 31 remaining moduli
   `m ∈ {2, 5..8, 17..26, 65..80}`!
5. Includes concrete non-vacuity and negative tamper controls (`tamper_non_3ap_free_rejected`,
   `tamper_incomplete_rejected`).
-/


namespace CsajbokNagyAllMSat

/-! ## Section 1. Exact Definitions of Complete 3-AP-Free Subsets in `Z/mZ` -/

/-- A proper 3-term arithmetic progression `(x, y, z)` modulo `m`:
    `x ≠ z` and `x + z ≡ 2 * y (mod m)`.
    (Note: for `x, y, z < m`, `x ≠ z` and `(x + z) % m = (2 * y) % m` automatically implies
    `x ≠ y` and `y ≠ z`, because `x = y` forces `z % m = x % m`, hence `z = x`!) -/
def Is3APMod (m x y z : Nat) : Prop :=
  x ≠ z ∧ (x + z) % m = (2 * y) % m

/-- Fidelity helper: for residues `< m`, `Is3APMod m x y z` implies all three elements are pairwise distinct! -/
theorem is3APMod_pairwise_distinct {m x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m)
    (h : Is3APMod m x y z) : x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨?_, ?_, h.1⟩
  · intro hxy; subst hxy
    have hm := h.2
    have h1 : (x + z) % m = (x + x) % m := by rw [hm]; congr 1; omega
    have hzx : z = x := by
      have hsub : (x + z) - x = z := by omega
      have hq1 : x + z < 2 * m := by omega
      have hq2 : x + x < 2 * m := by omega
      by_cases hlt1 : x + z < m <;> by_cases hlt2 : x + x < m
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2 : (x + x) % m = x + x - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
      · have h2 : (x + z) % m = x + z - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2a : (x + z) % m = x + z - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2b : (x + x) % m = x + x - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2a, h2b] at h1; omega
    exact h.1 hzx.symm
  · intro hyz; subst hyz
    have hm := h.2
    have h1 : (x + y) % m = (y + y) % m := by rw [hm]; congr 1; omega
    have hxy : x = y := by
      by_cases hlt1 : x + y < m <;> by_cases hlt2 : y + y < m
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2 : (y + y) % m = y + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hlt1, h2] at h1; omega
      · have h2 : (x + y) % m = x + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2, Nat.mod_eq_of_lt hlt2] at h1; omega
      · have h2a : (x + y) % m = x + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2b : (y + y) % m = y + y - m := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h2a, h2b] at h1; omega
    exact h.1 hxy

/-- A list `A` represents a complete (maximal / saturated) 3-AP-free subset of `Z/mZ`. -/
structure Complete3APFreeMod (m : Nat) (A : List Nat) : Prop where
  nodup : A.Nodup
  in_range : ∀ x ∈ A, x < m
  ap3_free : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ¬ Is3APMod m x y z
  complete : ∀ w : Nat, w < m → w ∉ A →
    ∃ x ∈ A, ∃ y ∈ A, Is3APMod m x y w ∨ Is3APMod m x w y ∨ Is3APMod m w x y

/-! ## Section 2. Pure Mixed-Radix `{3, 4}` Construction (All-`rs` Universal Theorem) -/

/-- Maximum element of `mixedSet rs`. -/
def mixedMax : List Nat → Nat
  | [] => 0
  | r :: rs => 1 + r * mixedMax rs

/-- Mixed-radix `{0, 1}`-digit set for radix sequence `rs`. -/
def mixedSet : List Nat → List Nat
  | [] => [0]
  | r :: rs => (mixedSet rs).map (fun x => r * x) ++ (mixedSet rs).map (fun x => r * x + 1)

theorem mixedSet_length (rs : List Nat) : (mixedSet rs).length = 2 ^ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    simp only [mixedSet, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem mixedSet_le_max (rs : List Nat) : ∀ x ∈ mixedSet rs, x ≤ mixedMax rs := by
  induction rs with
  | nil =>
    intro x hx; simp only [mixedSet, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact Nat.le_refl 0
  | cons r rest ih =>
    intro x hx
    simp only [mixedSet, List.mem_append, List.mem_map] at hx
    simp only [mixedMax]
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := Nat.mul_le_mul_left r (ih y hy); omega
    · have := Nat.mul_le_mul_left r (ih y hy); omega

private theorem nodup_map_inj_cn {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

theorem mixedSet_nodup (rs : List Nat) (hrs : ∀ r ∈ rs, 2 ≤ r) : (mixedSet rs).Nodup := by
  induction rs with
  | nil => simp [mixedSet]
  | cons r rest ih =>
    have hr : 2 ≤ r := hrs r (List.mem_cons_self ..)
    have hnd := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    simp only [mixedSet, List.nodup_append]
    refine ⟨nodup_map_inj_cn (fun x y h => by
              have : r * x / r = r * y / r := congrArg (· / r) h
              rw [Nat.mul_div_cancel_left x (by omega), Nat.mul_div_cancel_left y (by omega)] at this
              exact this) hnd,
            nodup_map_inj_cn (fun x y h => by
              have h1 : r * x = r * y := by omega
              have : r * x / r = r * y / r := congrArg (· / r) h1
              rw [Nat.mul_div_cancel_left x (by omega), Nat.mul_div_cancel_left y (by omega)] at this
              exact this) hnd,
            fun a ha b hb hab => ?_⟩
    subst hab
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, heq⟩ := List.mem_map.mp hb
    have hm := congrArg (· % r) heq
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hm
    omega

/-- **LEMMA 1 (No-Carry 3-AP-Freeness in `Nat`)**:
    Whenever every radix in `rs` is `≥ 3`, `mixedSet rs` contains NO nontrivial integer 3-AP! -/
theorem mixedSet_ap3_free_nat (rs : List Nat) (hrs : ∀ r ∈ rs, 3 ≤ r) :
    ∀ x ∈ mixedSet rs, ∀ y ∈ mixedSet rs, ∀ z ∈ mixedSet rs, x + z = 2 * y → x = y ∧ y = z := by
  induction rs with
  | nil =>
    intro x hx y hy z hz _
    simp only [mixedSet, List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
    subst hx; subst hy; subst hz; exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    have hr : 3 ≤ r := hrs r (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    intro x hx y hy z hz heq
    have hsplit : ∀ w ∈ mixedSet (r :: rest), ∃ q ∈ mixedSet rest, ∃ d : Nat, (d = 0 ∨ d = 1) ∧ w = r * q + d := by
      intro w hw
      simp only [mixedSet, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨q, hq, 0, Or.inl rfl, (Nat.add_zero _).symm⟩
      · exact ⟨q, hq, 1, Or.inr rfl, rfl⟩
    obtain ⟨qx, hqx, dx, hdx, rfl⟩ := hsplit x hx
    obtain ⟨qy, hqy, dy, hdy, rfl⟩ := hsplit y hy
    obtain ⟨qz, hqz, dz, hdz, rfl⟩ := hsplit z hz
    have hre : r * (qx + qz) + (dx + dz) = r * (2 * qy) + 2 * dy := by
      rw [Nat.mul_add, Nat.mul_left_comm r 2 qy]; omega
    have hmod := congrArg (· % r) hre
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by rcases hdx with rfl | rfl <;> rcases hdz with rfl | rfl <;> omega),
        Nat.mod_eq_of_lt (by rcases hdy with rfl | rfl <;> omega)] at hmod
    have hdeq : dx = dy ∧ dy = dz := by
      rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> rcases hdz with rfl | rfl <;> omega
    have hqeq : qx + qz = 2 * qy := by
      have hmul : r * (qx + qz) = r * (2 * qy) := by omega
      have hdiv := congrArg (· / r) hmul
      rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at hdiv
      exact hdiv
    obtain ⟨hxy, hyz⟩ := hrest qx hqx qy hqy qz hqz hqeq
    subst hxy; subst hyz
    rw [hdeq.1, hdeq.2]; exact ⟨rfl, rfl⟩

/-- **LEMMA 2 (Exact Shifted Coverage Interval in `Nat`)**:
    Whenever every radix in `rs` is `3` or `4`, for EVERY `v ≤ 3 * mixedMax rs`,
    there exist `x, y ∈ mixedSet rs` satisfying `2 * y + mixedMax rs = v + x`! -/
theorem mixedSet_covers_shifted (rs : List Nat) (hrs : ∀ r ∈ rs, r = 3 ∨ r = 4) :
    ∀ v : Nat, v ≤ 3 * mixedMax rs →
      ∃ x ∈ mixedSet rs, ∃ y ∈ mixedSet rs, 2 * y + mixedMax rs = v + x := by
  induction rs with
  | nil =>
    intro v hv
    simp only [mixedMax] at hv
    have hv0 : v = 0 := by omega
    subst hv0
    exact ⟨0, List.mem_cons_self .., 0, List.mem_cons_self .., rfl⟩
  | cons r rest ih =>
    have hr := hrs r (List.mem_cons_self ..)
    have hrest := ih (fun u hu => hrs u (List.mem_cons_of_mem _ hu))
    intro v hv
    simp only [mixedMax] at hv ⊢
    let M' := mixedMax rest
    have hmem0 : ∀ q ∈ mixedSet rest, r * q ∈ mixedSet (r :: rest) := fun q hq =>
      List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hmem1 : ∀ q ∈ mixedSet rest, r * q + 1 ∈ mixedSet (r :: rest) := fun q hq =>
      List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rcases hr with rfl | rfl
    · -- Case `r = 3`: `v ≤ 3 + 3 * (3 * M')`
      if htop : v = 3 + 3 * (3 * M') then
        obtain ⟨x', hx', y', hy', heq⟩ := hrest (3 * M') (Nat.le_refl _)
        refine ⟨3 * x', hmem0 x' hx', 3 * y' + 1, hmem1 y' hy', ?_⟩
        dsimp only [M'] at htop heq ⊢; omega
      else
        have hq_le : v / 3 ≤ 3 * M' := by omega
        obtain ⟨x', hx', y', hy', heq⟩ := hrest (v / 3) hq_le
        have hdiv := Nat.div_add_mod v 3
        have hmod_lt : v % 3 < 3 := Nat.mod_lt v (by decide)
        have hrem : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
        rcases hrem with h0 | h1 | h2
        · refine ⟨3 * x' + 1, hmem1 x' hx', 3 * y', hmem0 y' hy', ?_⟩; omega
        · refine ⟨3 * x', hmem0 x' hx', 3 * y', hmem0 y' hy', ?_⟩; omega
        · refine ⟨3 * x' + 1, hmem1 x' hx', 3 * y' + 1, hmem1 y' hy', ?_⟩; omega
    · -- Case `r = 4`: `v ≤ 3 + 4 * (3 * M')`
      have hq_le : v / 4 ≤ 3 * M' := by omega
      obtain ⟨x', hx', y', hy', heq⟩ := hrest (v / 4) hq_le
      have hdiv := Nat.div_add_mod v 4
      have hmod_lt : v % 4 < 4 := Nat.mod_lt v (by decide)
      have hrem : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
      rcases hrem with h0 | h1 | h2 | h3
      · refine ⟨4 * x' + 1, hmem1 x' hx', 4 * y', hmem0 y' hy', ?_⟩; omega
      · refine ⟨4 * x', hmem0 x' hx', 4 * y', hmem0 y' hy', ?_⟩; omega
      · refine ⟨4 * x' + 1, hmem1 x' hx', 4 * y' + 1, hmem1 y' hy', ?_⟩; omega
      · refine ⟨4 * x', hmem0 x' hx', 4 * y' + 1, hmem1 y' hy', ?_⟩; omega

/-- **THEOREM 1 (Universal Mixed-Radix Mod-`m` Complete 3-AP-Free Theorem)**:
    For ANY `{3, 4}`-radix list `rs` and ANY modulus `m` in `[2 * mixedMax rs + 1, 3 * mixedMax rs + 1]`,
    `mixedSet rs` is a complete 3-AP-free subset of `Z/mZ` of size `2 ^ rs.length`! -/
theorem mixedSet_complete_3ap_free_mod (rs : List Nat) (hrs : ∀ r ∈ rs, r = 3 ∨ r = 4)
    (m : Nat) (hlo : 2 * mixedMax rs + 1 ≤ m) (hhi : m ≤ 3 * mixedMax rs + 1) :
    Complete3APFreeMod m (mixedSet rs) where
  nodup := mixedSet_nodup rs (fun r hr => by rcases hrs r hr with rfl | rfl <;> decide)
  in_range := fun x hx => by have := mixedSet_le_max rs x hx; omega
  ap3_free := by
    intro x hx y hy z hz ⟨hne, hmod⟩
    have hxM := mixedSet_le_max rs x hx
    have hyM := mixedSet_le_max rs y hy
    have hzM := mixedSet_le_max rs z hz
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have ⟨hxy, hyz⟩ := mixedSet_ap3_free_nat rs
      (fun r hr => by rcases hrs r hr with rfl | rfl <;> decide) x hx y hy z hz hmod
    exact hne (hxy.trans hyz)
  complete := by
    intro w hwm hwNot
    let M := mixedMax rs
    if hle : w ≤ 2 * M then
      obtain ⟨x, hx, y, hy, heq⟩ := mixedSet_covers_shifted rs hrs (w + M) (by dsimp only [M]; omega)
      refine ⟨x, hx, y, hy, Or.inl ⟨?_, ?_⟩⟩
      · intro hxw; subst hxw; exact hwNot hx
      · have hxw : x + w = 2 * y := by dsimp only [M] at heq; omega
        rw [hxw]
    else
      have hwm_ge : m ≤ w + M := by dsimp only [M]; omega
      have hv_le : w + M - m ≤ 3 * M := by dsimp only [M]; omega
      obtain ⟨x, hx, y, hy, heq⟩ := mixedSet_covers_shifted rs hrs (w + M - m) hv_le
      refine ⟨x, hx, y, hy, Or.inl ⟨?_, ?_⟩⟩
      · intro hxw; subst hxw; exact hwNot hx
      · have hxw : x + w = 2 * y + m := by dsimp only [M] at heq; omega
        rw [hxw, Nat.add_mod_right]

/-! ## Section 3. Closed-Form 5-Profile Tiling for ALL `m ≥ 257` (and `m ∈ [81, 256]`) -/

/-- The `(k, b)` mixed-radix list: `k` copies of `3` followed by `b` copies of `4`. -/
def radList (k b : Nat) : List Nat :=
  List.replicate k 3 ++ List.replicate b 4

theorem radList_length (k b : Nat) : (radList k b).length = k + b := by
  simp [radList]

theorem radList_valid (k b : Nat) : ∀ r ∈ radList k b, r = 3 ∨ r = 4 := by
  intro r hr
  simp only [radList, List.mem_append, List.mem_replicate] at hr
  rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mixedMax_replicate_four (b : Nat) : 3 * mixedMax (List.replicate b 4) + 1 = 4 ^ b := by
  induction b with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, mixedMax, Nat.pow_succ]
    omega

theorem mixedMax_radList (k b : Nat) :
    6 * mixedMax (radList k b) = 3 * (3 ^ k - 1) + 2 * 3 ^ k * (4 ^ b - 1) := by
  induction k with
  | zero =>
    have h4 := mixedMax_replicate_four b
    have h4pos : 1 ≤ 4 ^ b := Nat.pow_pos (by decide)
    change 6 * mixedMax (List.replicate b 4) = 3 * (1 - 1) + 2 * 1 * (4 ^ b - 1)
    omega
  | succ j ih =>
    have hcons : radList (j + 1) b = 3 :: radList j b := rfl
    rw [hcons, mixedMax]
    have h3pos : 1 ≤ 3 ^ j := Nat.pow_pos (by decide)
    have hpow3 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow3]
    have hmul : 2 * (3 * 3 ^ j) * (4 ^ b - 1) = 3 * (2 * 3 ^ j * (4 ^ b - 1)) := by ac_rfl
    omega

/-- Helper: exact power-of-4 existence (`m ≥ 257 → ∃ a ≥ 4, 4^a < m ≤ 4^(a+1)`). -/
theorem exists_pow4_bracket : ∀ (m : Nat), 257 ≤ m → ∃ a : Nat, 4 ≤ a ∧ 4 ^ a < m ∧ m ≤ 4 ^ (a + 1) := by
  intro m
  -- Strong induction on `m`!
  suffices ∀ (B m : Nat), m ≤ B → 257 ≤ m → ∃ a : Nat, 4 ≤ a ∧ 4 ^ a < m ∧ m ≤ 4 ^ (a + 1) by
    exact this m m (Nat.le_refl m)
  intro B
  induction B with
  | zero => intro m hm h257; omega
  | succ B' ih =>
    intro m hm h257
    if hle : m ≤ 1024 then
      exact ⟨4, Nat.le_refl 4, by omega, by omega⟩
    else
      let m' := (m + 3) / 4
      have hm'_le : m' ≤ B' := by dsimp only [m']; omega
      have hm'_ge : 257 ≤ m' := by dsimp only [m']; omega
      obtain ⟨a, ha4, hlo, hhi⟩ := ih m' hm'_le hm'_ge
      refine ⟨a + 1, by omega, ?_, ?_⟩
      · rw [Nat.pow_succ]; dsimp only [m'] at hlo; omega
      · rw [Nat.pow_succ]; dsimp only [m'] at hhi; omega

/-- Helper: size bound `(mixedSet (radList k b)).length ^ 2 = 4 ^ (k + b)`. -/
theorem mixedSet_radList_sq (k b : Nat) :
    (mixedSet (radList k b)).length * (mixedSet (radList k b)).length = 4 ^ (k + b) := by
  rw [mixedSet_length, radList_length]
  have hgen : ∀ t : Nat, 2 ^ t * 2 ^ t = 4 ^ t := by
    intro t; induction t with
    | zero => rfl
    | succ s ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : 2 ^ s * 2 * (2 ^ s * 2) = (2 ^ s * 2 ^ s) * 4 := by
        calc 2 ^ s * 2 * (2 ^ s * 2)
            = (2 ^ s * 2 ^ s) * (2 * 2) := by ac_rfl
          _ = (2 ^ s * 2 ^ s) * 4 := rfl
      rw [h1, ih]
  exact hgen (k + b)

/-- **THEOREM 2 (Universal Tiling for ALL `m ≥ 257`)**:
    For EVERY `m ≥ 257`, one of the 5 mixed-radix profiles `(4, a-3), (3, a-2), (2, a-1), (1, a), (0, a+1)`
    produces a complete 3-AP-free subset of `Z/mZ` with `|A|^2 < 4 * m`! -/
theorem all_m_ge_257_covered (m : Nat) (hm : 257 ≤ m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  obtain ⟨a, ha4, hlo, hhi⟩ := exists_pow4_bracket m hm
  let P := 4 ^ (a - 3)
  have hP_ge4 : 4 ≤ P := by
    have h1 : 1 ≤ a - 3 := by omega
    have h2 : 4 ^ 1 ≤ 4 ^ (a - 3) := Nat.pow_le_pow_right (by decide) h1
    simpa [P] using h2
  have h4_a2 : 4 ^ (a - 2) = 4 * P := by
    have : a - 2 = (a - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h4_a1 : 4 ^ (a - 1) = 16 * P := by
    have : a - 1 = (a - 2) + 1 := by omega
    rw [this, Nat.pow_succ, h4_a2]; omega
  have h4_a : 4 ^ a = 64 * P := by
    have : a = (a - 1) + 1 := by omega
    rw [this, Nat.pow_succ, h4_a1]; omega
  have h4_a_succ : 4 ^ (a + 1) = 256 * P := by
    rw [Nat.pow_succ, h4_a]; omega
  -- Compute exact `M` for all 5 profiles!
  have hM4 : mixedMax (radList 4 (a - 3)) = 27 * P + 13 := by
    have h := mixedMax_radList 4 (a - 3)
    change 6 * mixedMax (radList 4 (a - 3)) = 3 * (81 - 1) + 2 * 81 * (P - 1) at h
    omega
  have hM3 : mixedMax (radList 3 (a - 2)) = 36 * P + 4 := by
    have h := mixedMax_radList 3 (a - 2)
    rw [h4_a2] at h
    change 6 * mixedMax (radList 3 (a - 2)) = 3 * (27 - 1) + 2 * 27 * (4 * P - 1) at h
    omega
  have hM2 : mixedMax (radList 2 (a - 1)) = 48 * P + 1 := by
    have h := mixedMax_radList 2 (a - 1)
    rw [h4_a1] at h
    change 6 * mixedMax (radList 2 (a - 1)) = 3 * (9 - 1) + 2 * 9 * (16 * P - 1) at h
    omega
  have hM1 : mixedMax (radList 1 a) = 64 * P := by
    have h := mixedMax_radList 1 a
    rw [h4_a] at h
    change 6 * mixedMax (radList 1 a) = 3 * (3 - 1) + 2 * 3 * (64 * P - 1) at h
    omega
  have hM0 : 3 * mixedMax (radList 0 (a + 1)) + 1 = 256 * P := by
    have h := mixedMax_replicate_four (a + 1)
    rw [h4_a_succ] at h
    exact h
  -- Dispatch on the 5 overlapping subintervals of `[64*P + 1, 256*P]`!
  have hsz_lt : 4 ^ (a + 1) < 4 * m := by rw [h4_a_succ]; rw [h4_a] at hlo; omega
  if h1 : m ≤ 81 * P + 40 then
    refine ⟨mixedSet (radList 4 (a - 3)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 4 (a - 3)) m (by rw [hM4]; omega) (by rw [hM4]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 4 + (a - 3) = a + 1 by omega]; exact hsz_lt
  else if h2 : m ≤ 108 * P + 13 then
    refine ⟨mixedSet (radList 3 (a - 2)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 3 (a - 2)) m (by rw [hM3]; omega) (by rw [hM3]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 3 + (a - 2) = a + 1 by omega]; exact hsz_lt
  else if h3 : m ≤ 144 * P + 4 then
    refine ⟨mixedSet (radList 2 (a - 1)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 2 (a - 1)) m (by rw [hM2]; omega) (by rw [hM2]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 2 + (a - 1) = a + 1 by omega]; exact hsz_lt
  else if h4 : m ≤ 192 * P + 1 then
    refine ⟨mixedSet (radList 1 a),
      mixedSet_complete_3ap_free_mod _ (radList_valid 1 a) m (by rw [hM1]; omega) (by rw [hM1]; omega),
      ?_⟩
    rw [mixedSet_radList_sq, show 1 + a = a + 1 by omega]; exact hsz_lt
  else
    refine ⟨mixedSet (radList 0 (a + 1)),
      mixedSet_complete_3ap_free_mod _ (radList_valid 0 (a + 1)) m (by omega) (by rw [hM0, ← h4_a_succ]; exact hhi),
      ?_⟩
    rw [mixedSet_radList_sq, Nat.zero_add]; exact hsz_lt

/-! ## Section 4. Kernel-Checked Verifier for the 31 Small Moduli & Full `m ∈ [1, 256]` Closure -/

/-- Decidable Boolean checker for `Complete3APFreeMod m A ∧ A.length * A.length < 4 * m`. -/
def checkComplete3APFree (m : Nat) (A : List Nat) : Bool :=
  decide (A.length * A.length < 4 * m) &&
  A.all (fun x => decide (x < m)) &&
  (List.finRange A.length).all (fun i =>
    (List.finRange A.length).all (fun j =>
      if i.val < j.val then decide (A.get i ≠ A.get j) else true)) &&
  A.all (fun x => A.all (fun y => A.all (fun z =>
    !(decide (x ≠ z) && decide ((x + z) % m == (2 * y) % m))))) &&
  (List.range m).all (fun w =>
    A.any (fun a => decide (a = w)) ||
    A.any (fun x => A.any (fun y =>
      (decide (x ≠ w) && decide ((x + w) % m = (2 * y) % m)) ||
      (decide (x ≠ y) && decide ((x + y) % m = (2 * w) % m)) ||
      (decide (w ≠ y) && decide ((w + y) % m = (2 * x) % m)))))

private theorem nodup_of_finRange_ne (A : List Nat)
    (h : ∀ i j : Fin A.length, i.val < j.val → A.get i ≠ A.get j) : A.Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun i j hij => ?_)⟩
    · obtain ⟨j, hj⟩ := List.get_of_mem hm
      have hne := h ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.zero_lt_succ _)
      exact hne hj.symm
    · exact h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij)

theorem checkComplete3APFree_sound (m : Nat) (A : List Nat)
    (h : checkComplete3APFree m A = true) :
    Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  unfold checkComplete3APFree at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsz, hrange⟩, hndB⟩, hfreeB⟩, hcompB⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, of_decide_eq_true hsz⟩
  · apply nodup_of_finRange_ne
    intro i j hij
    have h1 := List.all_eq_true.mp hndB i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2
  · intro x hx
    exact of_decide_eq_true (List.all_eq_true.mp hrange x hx)
  · intro x hx y hy z hz ⟨hne, hmod⟩
    have h1 := List.all_eq_true.mp hfreeB x hx
    have h2 := List.all_eq_true.mp h1 y hy
    have h3 := List.all_eq_true.mp h2 z hz
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at h3
    rcases h3 with hne' | hmod'
    · exact hne' hne
    · exact hmod' hmod
  · intro w hwm hwNot
    have hw := List.all_eq_true.mp hcompB w (List.mem_range.mpr hwm)
    rcases Bool.or_eq_true_iff.mp hw with hin | hcov
    · obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp hin
      exact False.elim (hwNot ((of_decide_eq_true heq) ▸ ha))
    · obtain ⟨x, hx, hyEx⟩ := List.any_eq_true.mp hcov
      obtain ⟨y, hy, hdisj⟩ := List.any_eq_true.mp hyEx
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
      rcases hdisj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- Exact verified small witness table for the 31 moduli `m ∈ [1, 256]` not covered by `(k, b)`! -/
private def smallWitness (m : Nat) : List Nat :=
  match m with
  | 2 => [0, 1]
  | 5 => [0, 1]
  | 6 => [0, 1, 3, 4]
  | 7 => [0, 1, 3]
  | 8 => [0, 1, 3, 4]
  | 17 => [0, 1, 3, 4]
  | 18 => [3, 5, 6, 16, 17]
  | 19 => [0, 1, 3, 4, 9]
  | 20 => [0, 1, 3, 4, 9, 10]
  | 21 => [0, 1, 3, 4, 9, 10]
  | 22 => [0, 1, 3, 4, 9, 10]
  | 23 => [0, 1, 3, 4, 9, 10]
  | 24 => [1, 2, 4, 8, 9, 13, 21]
  | 25 => [0, 1, 3, 4, 9, 10, 12]
  | 26 => [0, 1, 3, 4, 9, 10, 12, 13]
  | 65 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 66 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 67 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 68 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 69 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 70 => [0, 2, 12, 19, 21, 32, 34, 37, 39, 48, 54, 61, 67]
  | 71 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31]
  | 72 => [3, 5, 6, 12, 13, 16, 17, 34, 36, 49, 53, 54, 58]
  | 73 => [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36]
  | 74 => [0, 3, 8, 11, 12, 15, 20, 31, 34, 39, 52, 55, 61]
  | 75 => [3, 6, 18, 19, 26, 31, 40, 51, 53, 64, 65, 70]
  | 76 => [1, 2, 7, 24, 27, 29, 36, 37, 58, 59, 62, 64, 74]
  | 77 => [2, 9, 10, 12, 19, 23, 38, 40, 46, 47, 60, 65]
  | 78 => [0, 20, 22, 28, 32, 33, 37, 43, 47, 59, 67, 70, 76]
  | 79 => [0, 3, 7, 16, 19, 23, 26, 40, 42, 47, 48, 50, 55]
  | 80 => [15, 17, 18, 22, 28, 33, 37, 50, 58, 61, 62, 69, 70]
  | _ => []

private def smallExceptions : List Nat :=
  [2, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

private theorem all_small_exceptions_ok :
    smallExceptions.all (fun m => checkComplete3APFree m (smallWitness m)) = true := by
  decide

private theorem small_exception_covered {m : Nat} (hm : m ∈ smallExceptions) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m :=
  ⟨smallWitness m, checkComplete3APFree_sound m (smallWitness m)
    (List.all_eq_true.mp all_small_exceptions_ok m hm)⟩

private theorem rad_cover_helper (k b M m : Nat)
    (hM : mixedMax (radList k b) = M)
    (hlo : 2 * M + 1 ≤ m)
    (hhi : m ≤ 3 * M + 1)
    (hsz : 4 ^ (k + b) < 4 * m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m :=
  ⟨mixedSet (radList k b),
    mixedSet_complete_3ap_free_mod (radList k b) (radList_valid k b) m (hM ▸ hlo) (hM ▸ hhi),
    by rw [mixedSet_radList_sq]; exact hsz⟩

theorem all_m_1_to_256_covered (m : Nat) (h1 : 1 ≤ m) (h256 : m ≤ 256) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  if hm1 : m = 1 then
    exact rad_cover_helper 0 0 0 m rfl (by omega) (by omega) (by omega)
  else if hm34 : 3 ≤ m ∧ m ≤ 4 then
    exact rad_cover_helper 0 1 1 m rfl (by omega) (by omega) (by omega)
  else if hm9 : 9 ≤ m ∧ m ≤ 13 then
    exact rad_cover_helper 2 0 4 m rfl (by omega) (by omega) (by omega)
  else if hm14 : 14 ≤ m ∧ m ≤ 16 then
    exact rad_cover_helper 0 2 5 m rfl (by omega) (by omega) (by omega)
  else if hm27 : 27 ≤ m ∧ m ≤ 40 then
    exact rad_cover_helper 3 0 13 m rfl (by omega) (by omega) (by omega)
  else if hm41 : 41 ≤ m ∧ m ≤ 49 then
    exact rad_cover_helper 1 2 16 m rfl (by omega) (by omega) (by omega)
  else if hm50 : 50 ≤ m ∧ m ≤ 64 then
    exact rad_cover_helper 0 3 21 m rfl (by omega) (by omega) (by omega)
  else if hm81 : 81 ≤ m ∧ m ≤ 121 then
    exact rad_cover_helper 3 1 40 m rfl (by omega) (by omega) (by omega)
  else if hm122 : 122 ≤ m ∧ m ≤ 148 then
    exact rad_cover_helper 2 2 49 m rfl (by omega) (by omega) (by omega)
  else if hm149 : 149 ≤ m ∧ m ≤ 193 then
    exact rad_cover_helper 1 3 64 m rfl (by omega) (by omega) (by omega)
  else if hm194 : 194 ≤ m ∧ m ≤ 256 then
    exact rad_cover_helper 0 4 85 m rfl (by omega) (by omega) (by omega)
  else
    have hmem : m ∈ smallExceptions := by
      have hcases : m = 2 ∨ (5 ≤ m ∧ m ≤ 8) ∨ (17 ≤ m ∧ m ≤ 26) ∨ (65 ≤ m ∧ m ≤ 80) := by omega
      have hfin : ∀ k : Nat, (k = 2 ∨ (5 ≤ k ∧ k ≤ 8) ∨ (17 ≤ k ∧ k ≤ 26) ∨ (65 ≤ k ∧ k ≤ 80)) →
          k ∈ smallExceptions := by
        intro k hk
        have hlt : k < 81 := by omega
        have hall : (List.range 81).all (fun t =>
            !(decide (t = 2) || (decide (5 ≤ t) && decide (t ≤ 8)) ||
              (decide (17 ≤ t) && decide (t ≤ 26)) || (decide (65 ≤ t) && decide (t ≤ 80))) ||
            smallExceptions.any (fun s => decide (s = t))) = true := by decide
        have ht := List.all_eq_true.mp hall k (List.mem_range.mpr hlt)
        have hcond : (decide (k = 2) || (decide (5 ≤ k) && decide (k ≤ 8)) ||
              (decide (17 ≤ k) && decide (k ≤ 26)) || (decide (65 ≤ k) && decide (k ≤ 80))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rcases hk with h | h | h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        rw [hcond] at ht
        simp only [Bool.not_true, Bool.false_or] at ht
        obtain ⟨s, hs, hsk⟩ := List.any_eq_true.mp ht
        exact (of_decide_eq_true hsk) ▸ hs
      exact hfin m hcases
    exact small_exception_covered hmem

/-! ## Section 5. Headline Theorem, Sharp `√(3/2)` Subsequence & Negative Tamper Controls -/

/-- **HEADLINE THEOREM 5A (Csajbók–Nagy 2026 Universal All-`m` Cyclic 3-AP Saturation `< 2√m`)**:
    For **EVERY** positive integer `m ≥ 1`, there exists a complete (saturated) 3-AP-free subset
    `A ⊆ Z/mZ` satisfying `|A|^2 < 4 * m` (i.e. `s_3(Z/mZ) < 2√m`)! -/
theorem csajbok_nagy_all_m_lt_two_sqrt (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m := by
  if h256 : m ≤ 256 then
    exact all_m_1_to_256_covered m hm h256
  else
    exact all_m_ge_257_covered m (by omega)

/-- **COROLLARY 5B (Infinite `√(3/2)` Density-Barrier Subsequence)**:
    For EVERY `a ≥ 1`, the pure base-4 Cantor set `mixedSet (radList 0 a)` is a complete
    3-AP-free subset of `Z / (4^a)Z` of EXACT size `2^a = √m` (`|A|^2 = m`)! -/
theorem cyclic_pow4_exact_sqrt_saturation (a : Nat) (ha : 1 ≤ a) :
    ∃ A : List Nat, Complete3APFreeMod (4 ^ a) A ∧ A.length = 2 ^ a ∧ A.length * A.length = 4 ^ a := by
  have hM := mixedMax_replicate_four a
  have h4pos : 4 ≤ 4 ^ a := by
    have := Nat.pow_le_pow_right (n := 4) (by decide) ha
    simpa using this
  refine ⟨mixedSet (radList 0 a),
    mixedSet_complete_3ap_free_mod (radList 0 a) (radList_valid 0 a) (4 ^ a)
      (by change 2 * mixedMax (List.replicate a 4) + 1 ≤ 4 ^ a; omega)
      (by change 4 ^ a ≤ 3 * mixedMax (List.replicate a 4) + 1; omega),
    by rw [mixedSet_length, radList_length, Nat.zero_add],
    by rw [mixedSet_radList_sq, Nat.zero_add]⟩

/-- Concrete non-vacuity check: `m = 1000` (`|A| = 32`, `32^2 = 1024 < 4000`). -/
theorem nonvacuity_m1000 :
    ∃ A : List Nat, Complete3APFreeMod 1000 A ∧ A.length * A.length < 4000 :=
  csajbok_nagy_all_m_lt_two_sqrt 1000 (by decide)

/-- Negative tamper control 1: `[0, 1, 2]` in `Z/7Z` fails `checkComplete3APFree` (contains 3-AP `0+2 = 2*1`). -/
theorem tamper_non_3ap_free_rejected : checkComplete3APFree 7 [0, 1, 2] = false := by decide

/-- Negative tamper control 2: `[0, 1]` in `Z/7Z` fails `checkComplete3APFree` (incomplete: `3` is uncovered!). -/
theorem tamper_incomplete_rejected : checkComplete3APFree 7 [0, 1] = false := by decide

end CsajbokNagyAllMSat


/-!
# Sabatini (2026) Even-Order Class-2 Nilpotent Baer Abelianization & Subgroup Density Transfer

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(standard Lean 4.35.0 axioms `[propext, Classical.choice, Quot.sound]`, zero custom axioms!)
Lean 4.35.0 formalization of **Link 4** of the Algebraic & Polynomial Obstruction Chain,
formalizing the algebraic core of **Luca Sabatini (Nov 10, 2026, `arXiv:2611.14464v1`, External Track 6)**:

1. **General `k`-AP Subgroup Density Transfer (`subgroup_density_transfer`, `subgroup_upper_bound_transfer`):**
   For ANY finite group `G` (`FinGroup n`), ANY subgroup embedding `emb : SubgroupEmb H G` (`H : FinGroup m`),
   ANY progression length `k`, and ANY `k`-AP-free subset `S ⊆ G`:
     `∃ g : Fin n, KAPFree H k (fun h => S (G.mul g (emb.embed h))) ∧ m * subsetCard S ≤ n * subsetCard (...)`
   Hence `r_k(G) / |G| ≤ r_k(H) / |H|` via exact double counting (zero coset-representative choice!).

2. **Exact Class-2 Nilpotent Commutator Calculus (`IsClass2Nilpotent G`):**
   Proves bimultiplicativity `[x, y*z] = [x, y]*[x, z]`, `[x*y, z] = [x, z]*[y, z]`,
   skew-symmetry `[x, y]⁻¹ = [y, x]`, and the square-product law `u^2 * v^2 = (u*v)^2 * [u, v]`.

3. **Sabatini Even-Order Baer Abelianization on `H_0 = G^2 Z(G)` (`sabatini_baer_hasKAP_iff`):**
   On ANY finite class-2 nilpotent group `G` (EVEN or ODD order!), let `H_0 = G^2 Z(G)` be the
   computably listed subgroup of elements `u^2 * z` (`z ∈ Z(G)`).
   We construct:
   - the canonical alternating bimultiplicative central 2-cocycle `β(u^2 z, v^2 t) = [u, v]^2`
     (proved 100% independent of root choice `(u, v)`!),
   - the **ABELIAN** group `H0_baer = (H_0, ⊕)` with `a ⊕ b := a * b * β(a, b)⁻¹`,
   - the EXACT progression identity `a ⊕ d^{⊕ j} = a * (d * β(a, d)⁻¹)^j` for EVERY `j : Nat`,
   yielding **`HasKAP H0_mul k S ↔ HasKAP H0_baer k S`** for **EVERY `k : Nat`** and **EVERY `S`**!

4. **Combined Sabatini Transfer & Odd-Order Zero-Loss Corollary:**
   - `sabatini_class2_abelian_density_transfer`: For ANY class-2 nilpotent group `G`, any `k`-AP
     upper bound `M` on the ABELIAN Baer group `H0_baer` transfers directly to `|H_0| * |S| ≤ |G| * M`!
   - `odd_class2_full_baer_exactMax_iff`: When every element of `G` has a square root (in particular
     every odd-order class-2 nilpotent group such as `H_p` for odd prime `p`), `H_0 = G` and
     `(G, ·)` has **IDENTICAL** `k`-AP-free subsets to the abelian Baer group `(G, ⊕)` for EVERY `k`!

5. **Concrete Algebraic & Kernel-Checked Instantiations + Negative Tamper Control:**
   - `H_3` (Heisenberg group over `F_3`, order `27`): non-abelian, class-2 nilpotent, odd-order
     (`∀ x, ∃ u, u^2 = x`), exact zero-loss Baer abelianization for ALL `k`!
   - `H_4` (Heisenberg group over `Z_4`, order `64`, imported directly from `Order64Abelian.H4`):
     non-abelian, class-2 nilpotent, `|H_4^2 Z(H_4)| = 16`, explicit abelian Baer subgroup of order `16`!
   - `S_3` (symmetric group of order `6`): proved `¬ IsClass2Nilpotent S3` (negative tamper control!).
-/


namespace SabatiniEvenBaerTransfer

structure FinGroup (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

def subsetCard {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

theorem FinGroup.mul_left_cancel {n : Nat} (G : FinGroup n) {a b c : Fin n}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 : G.mul (G.inv a) (G.mul a b) = G.mul (G.inv a) (G.mul a c) :=
    congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1



/-! ## Section 1. General Group Arithmetic & `k`-AP Definitions -/

/-- Right-iterated power `d^j` in a finite group `G`. -/
def powG {n : Nat} (G : FinGroup n) (d : Fin n) : Nat → Fin n
  | 0 => G.one
  | j + 1 => G.mul (powG G d j) d

/-- General `k`-distinct-term right arithmetic progression `{a, a*d, ..., a*d^{k-1}}` in `G`. -/
def HasKAP {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ∃ a d : Fin n,
    (∀ i j : Nat, i < j → j < k → G.mul a (powG G d i) ≠ G.mul a (powG G d j)) ∧
    (∀ j : Nat, j < k → S (G.mul a (powG G d j)) = true)

/-- A subset `S` of `G` is `k`-distinct-AP-free. -/
def KAPFree {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) : Prop :=
  ¬ HasKAP G k S

/-- Upper bound `r_k(G) ≤ M`. -/
def KAPUpperBound {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∀ S : Fin n → Bool, KAPFree G k S → subsetCard S ≤ M

/-- Lower bound `r_k(G) ≥ M`. -/
def KAPLowerBound {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  ∃ S : Fin n → Bool, KAPFree G k S ∧ subsetCard S = M

/-- Exact maximum `r_k(G) = M`. -/
def KAPExactMax {n : Nat} (G : FinGroup n) (k M : Nat) : Prop :=
  KAPLowerBound G k M ∧ KAPUpperBound G k M

section GroupBasics

variable {n : Nat} (G : FinGroup n)

theorem mul_right_cancel {a b c : Fin n} (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv, G.mul_one, G.mul_one] at h1
  exact h1

theorem inv_unique {a b : Fin n} (h : G.mul a b = G.one) : G.inv a = b := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h1
  exact h1.symm

theorem inv_one : G.inv G.one = G.one :=
  inv_unique G (G.one_mul G.one)

theorem inv_inv (a : Fin n) : G.inv (G.inv a) = a :=
  inv_unique G (G.inv_mul a)

theorem inv_mul_rev (a b : Fin n) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) (G.inv a), G.mul_inv, G.one_mul, G.mul_inv]

theorem powG_one (k : Nat) : powG G G.one k = G.one := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [powG, ih, G.mul_one]

theorem powG_add (d : Fin n) (j k : Nat) :
    powG G d (j + k) = G.mul (powG G d j) (powG G d k) := by
  induction k with
  | zero => simp [powG, G.mul_one]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [powG, ih, G.mul_assoc]

theorem powG_comm_mul (d z : Fin n) (hz : G.mul z d = G.mul d z) :
    ∀ k : Nat, powG G (G.mul d z) k = G.mul (powG G d k) (powG G z k) := by
  intro k; induction k with
  | zero => simp [powG, G.one_mul]
  | succ m ih =>
    have hzp : ∀ r : Nat, G.mul (powG G z r) d = G.mul d (powG G z r) := by
      intro r; induction r with
      | zero => simp [powG, G.one_mul, G.mul_one]
      | succ s ihs =>
        simp only [powG, hz, ← G.mul_assoc (powG G z s) d z, ihs, G.mul_assoc]
    simp only [powG, ih]
    rw [G.mul_assoc, ← G.mul_assoc (powG G z m) d z, hzp m, G.mul_assoc, ← G.mul_assoc (powG G d m) d]

end GroupBasics

/-! ## Section 2. General `k`-AP Subgroup Density Transfer (Double-Counting, Zero Choice) -/

/-- Explicit injective subgroup embedding `H ↪ G`. -/
structure SubgroupEmb {m n : Nat} (H : FinGroup m) (G : FinGroup n) where
  embed : Fin m → Fin n
  embed_inj : ∀ x y : Fin m, embed x = embed y → x = y
  embed_mul : ∀ x y : Fin m, embed (H.mul x y) = G.mul (embed x) (embed y)

theorem SubgroupEmb.embed_one {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (emb : SubgroupEmb H G) : emb.embed H.one = G.one := by
  have h : G.mul (emb.embed H.one) (emb.embed H.one) = G.mul (emb.embed H.one) G.one := by
    rw [← emb.embed_mul, H.one_mul, G.mul_one]
  exact G.mul_left_cancel h

theorem SubgroupEmb.embed_pow {m n : Nat} {H : FinGroup m} {G : FinGroup n}
    (emb : SubgroupEmb H G) (d : Fin m) :
    ∀ k : Nat, emb.embed (powG H d k) = powG G (emb.embed d) k
  | 0 => emb.embed_one
  | k + 1 => by simp only [powG, emb.embed_mul, emb.embed_pow d k]

private def sumNatS {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNatS f xs

private theorem sumNatS_add {α : Type} (f g : α → Nat) (l : List α) :
    sumNatS (fun x => f x + g x) l = sumNatS f l + sumNatS g l := by
  induction l with
  | nil => simp [sumNatS]
  | cons a as ih => simp only [sumNatS, ih]; omega

private theorem sumNatS_const {α : Type} (c : Nat) (l : List α) :
    sumNatS (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumNatS]
  | cons _ as ih => simp only [sumNatS, List.length_cons, Nat.succ_mul, ih]; omega

private theorem sumNatS_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumNatS (fun x => sumNatS (fun y => F x y) l2) l1 =
    sumNatS (fun y => sumNatS (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    have hz : ∀ ls : List β, sumNatS (fun _ => 0) ls = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [sumNatS, ih]
    simp only [sumNatS, hz]
  | cons a as ih =>
    simp only [sumNatS, ih, ← sumNatS_add]

private theorem sumNatS_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumNatS f l = sumNatS g l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNatS, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sumNatS_filter_eq {α : Type} (l : List α) (P : α → Bool) :
    sumNatS (fun x => if P x then 1 else 0) l = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNatS, List.filter_cons]
    cases P a <;> simp [ih] <;> omega

private theorem nodup_map_inj_s {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

private theorem exists_ge_avg_list {α : Type} (l : List α) (f : α → Nat) (T : Nat)
    (hne : l ≠ []) (hsum : T ≤ sumNatS f l) :
    ∃ x ∈ l, T ≤ l.length * f x := by
  induction l generalizing T with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [sumNatS, Nat.add_zero] at hsum
      exact ⟨a, List.mem_cons_self .., by simp; omega⟩
    | cons b bs =>
      if ha : T ≤ (a :: b :: bs).length * f a then
        exact ⟨a, List.mem_cons_self .., ha⟩
      else
        obtain ⟨x, hx, hx_ge⟩ := ih (sumNatS f (b :: bs)) (by simp) (Nat.le_refl _)
        refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
        simp only [List.length_cons, sumNatS] at ha hsum hx_ge ⊢
        have h1 : (bs.length + 1) * f a + f a < T := by
          rw [Nat.add_mul, Nat.one_mul] at ha; omega
        have h2 : (bs.length + 1) * f a < (bs.length + 1) * f x := by omega
        have h3 : f a < f x := by
          by_cases hle : f x ≤ f a
          · have := Nat.mul_le_mul_left (bs.length + 1) hle; omega
          · omega
        have h4 : (bs.length + 1 + 1) * f x = (bs.length + 1) * f x + f x := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **THEOREM 1 (Exact `k`-AP Subgroup Density Transfer)**:
    For ANY finite group `G` (`FinGroup n`), ANY subgroup `H ↪ G` (`FinGroup m`), ANY `k`,
    and ANY `k`-AP-free subset `S ⊆ G`, there exists a left coset shift `g ∈ G` whose
    pulled-back slice `S_g(h) := S(g * ι h)` is `k`-AP-free in `H` AND satisfies
      `m * |S| ≤ n * |S_g|`! -/
theorem subgroup_density_transfer {m n : Nat} (H : FinGroup m) (G : FinGroup n)
    (emb : SubgroupEmb H G) (k : Nat) (S : Fin n → Bool) (hfree : KAPFree G k S) :
    ∃ g : Fin n,
      KAPFree H k (fun h => S (G.mul g (emb.embed h))) ∧
      m * subsetCard S ≤ n * subsetCard (fun h => S (G.mul g (emb.embed h))) := by
  have hn_pos : 0 < n := Fin.pos G.one
  have hdouble :
      sumNatS (fun g => subsetCard (fun h => S (G.mul g (emb.embed h)))) (List.finRange n) =
      m * subsetCard S := by
    have h1 : sumNatS (fun g => subsetCard (fun h => S (G.mul g (emb.embed h)))) (List.finRange n) =
        sumNatS (fun g => sumNatS (fun h => if S (G.mul g (emb.embed h)) then 1 else 0) (List.finRange m)) (List.finRange n) := by
      apply sumNatS_congr; intro g _
      exact (sumNatS_filter_eq (List.finRange m) (fun h => S (G.mul g (emb.embed h)))).symm
    rw [h1, sumNatS_swap]
    have hinner : ∀ h ∈ List.finRange m,
        sumNatS (fun g => if S (G.mul g (emb.embed h)) then 1 else 0) (List.finRange n) = subsetCard S := by
      intro h _
      rw [sumNatS_filter_eq]
      let f : Fin n → Fin n := fun g => G.mul g (emb.embed h)
      have hnd : ((List.finRange n).map f).Nodup :=
        nodup_map_inj_s (fun _ _ heq => mul_right_cancel G heq) (List.nodup_finRange n)
      have hperm : ((List.finRange n).map f).Perm (List.finRange n) :=
        (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)).mpr fun y =>
          ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr
            ⟨G.mul y (G.inv (emb.embed h)), List.mem_finRange _,
              by dsimp only [f]; rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩⟩
      have hlen := (hperm.filter S).length_eq
      rw [List.filter_map, List.length_map] at hlen
      exact hlen
    rw [sumNatS_congr hinner, sumNatS_const, List.length_finRange]
  have hne_fin : List.finRange n ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  obtain ⟨g, _, hg_ge⟩ :=
    exists_ge_avg_list (List.finRange n)
      (fun g => subsetCard (fun h => S (G.mul g (emb.embed h))))
      (m * subsetCard S) hne_fin (by rw [hdouble]; exact Nat.le_refl _)
  rw [List.length_finRange] at hg_ge
  refine ⟨g, ?_, hg_ge⟩
  rintro ⟨a, d, hdist, hmem⟩
  apply hfree
  refine ⟨G.mul g (emb.embed a), emb.embed d, ?_, ?_⟩
  · intro i j hij hjk heq
    have hi : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) i) =
              G.mul g (emb.embed (H.mul a (powG H d i))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    have hj : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) j) =
              G.mul g (emb.embed (H.mul a (powG H d j))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    rw [hi, hj] at heq
    exact hdist i j hij hjk (emb.embed_inj _ _ (G.mul_left_cancel heq))
  · intro j hj
    have hterm : G.mul (G.mul g (emb.embed a)) (powG G (emb.embed d) j) =
                 G.mul g (emb.embed (H.mul a (powG H d j))) := by
      rw [G.mul_assoc, emb.embed_mul, emb.embed_pow]
    rw [hterm]
    exact hmem j hj

/-- **COROLLARY 1 (`r_k(G)/|G| ≤ r_k(H)/|H|`)**:
    Any `k`-AP upper bound `M` on subgroup `H` transfers directly to `G`:
    `m * |S| ≤ n * M` for every `k`-AP-free `S ⊆ G`! -/
theorem subgroup_upper_bound_transfer {m n : Nat} (H : FinGroup m) (G : FinGroup n)
    (emb : SubgroupEmb H G) (k M : Nat) (hH : KAPUpperBound H k M) :
    ∀ S : Fin n → Bool, KAPFree G k S → m * subsetCard S ≤ n * M := by
  intro S hfree
  obtain ⟨g, hfg, hge⟩ := subgroup_density_transfer H G emb k S hfree
  have hle := hH _ hfg
  exact Nat.le_trans hge (Nat.mul_le_mul_left n hle)

/-! ## Section 3. Class-2 Nilpotent Commutator Calculus -/

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹`. -/
def comm {n : Nat} (G : FinGroup n) (x y : Fin n) : Fin n :=
  G.mul (G.mul (G.mul x y) (G.inv x)) (G.inv y)

/-- `z` lies in the center `Z(G)`. -/
def IsCentral {n : Nat} (G : FinGroup n) (z : Fin n) : Prop :=
  ∀ w : Fin n, G.mul z w = G.mul w z

/-- Computable Boolean center test `isCentralB G z = true ↔ IsCentral G z`. -/
def isCentralB {n : Nat} (G : FinGroup n) (z : Fin n) : Bool :=
  (List.finRange n).all fun w => G.mul z w == G.mul w z

theorem isCentralB_iff {n : Nat} (G : FinGroup n) (z : Fin n) :
    isCentralB G z = true ↔ IsCentral G z := by
  unfold isCentralB IsCentral
  constructor
  · intro h w
    have := List.all_eq_true.mp h w (List.mem_finRange w)
    exact beq_iff_eq.mp this
  · intro h
    rw [List.all_eq_true]
    intro w _
    exact beq_iff_eq.mpr (h w)

/-- `G` is class-2 nilpotent (`[G, G] ⊆ Z(G)`, i.e. every commutator is central). -/
def IsClass2Nilpotent {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, IsCentral G (comm G x y)

/-- `G` is abelian (`∀ x y, x * y = y * x`). -/
def IsAbelian {n : Nat} (G : FinGroup n) : Prop :=
  ∀ x y : Fin n, G.mul x y = G.mul y x

section Class2Algebra

variable {n : Nat} (G : FinGroup n)

theorem central_one : IsCentral G G.one := fun w => by rw [G.one_mul, G.mul_one]

theorem central_mul {z1 z2 : Fin n} (h1 : IsCentral G z1) (h2 : IsCentral G z2) :
    IsCentral G (G.mul z1 z2) := fun w => by
  rw [G.mul_assoc, h2 w, ← G.mul_assoc, h1 w, G.mul_assoc]

theorem central_inv {z : Fin n} (hz : IsCentral G z) : IsCentral G (G.inv z) := fun w => by
  have h1 : G.mul z (G.mul (G.inv z) w) = G.mul z (G.mul w (G.inv z)) := by
    rw [← G.mul_assoc, G.mul_inv, G.one_mul, ← G.mul_assoc, hz w, G.mul_assoc, G.mul_inv, G.mul_one]
  exact G.mul_left_cancel h1

theorem comm_mul_yx (x y : Fin n) : G.mul (comm G x y) (G.mul y x) = G.mul x y := by
  unfold comm
  rw [G.mul_assoc, ← G.mul_assoc (G.inv y) y x, G.inv_mul, G.one_mul,
      G.mul_assoc, G.inv_mul, G.mul_one]

theorem mul_eq_swap_comm (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    G.mul x y = G.mul (G.mul y x) (comm G x y) := by
  rw [← hc2 x y (G.mul y x), comm_mul_yx]

theorem comm_self (x : Fin n) : comm G x x = G.one := by
  unfold comm
  rw [G.mul_assoc x x (G.inv x), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_central_left {z : Fin n} (hz : IsCentral G z) (y : Fin n) : comm G z y = G.one := by
  unfold comm
  rw [hz y, G.mul_assoc y z (G.inv z), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_central_right {z : Fin n} (hz : IsCentral G z) (x : Fin n) : comm G x z = G.one := by
  unfold comm
  rw [← hz x, G.mul_assoc z x (G.inv x), G.mul_inv, G.mul_one, G.mul_inv]

theorem comm_inv_swap (x y : Fin n) :
    G.inv (comm G x y) = comm G y x := by
  apply inv_unique G
  apply mul_right_cancel G (c := G.mul x y)
  rw [G.one_mul, G.mul_assoc, comm_mul_yx G y x, comm_mul_yx G x y]

theorem comm_mul_right (hc2 : IsClass2Nilpotent G) (x y z : Fin n) :
    comm G x (G.mul y z) = G.mul (comm G x y) (comm G x z) := by
  apply mul_right_cancel G (c := G.mul (G.mul y z) x)
  rw [comm_mul_yx G x (G.mul y z)]
  have h1 : G.mul x (G.mul y z) = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x y) (comm G x z)) := by
    calc G.mul x (G.mul y z)
        = G.mul (G.mul x y) z := (G.mul_assoc x y z).symm
      _ = G.mul (G.mul (G.mul y x) (comm G x y)) z := by rw [mul_eq_swap_comm G hc2 x y]
      _ = G.mul (G.mul (G.mul y x) z) (comm G x y) := by
            rw [G.mul_assoc, hc2 x y z, ← G.mul_assoc]
      _ = G.mul (G.mul y (G.mul x z)) (comm G x y) := by rw [G.mul_assoc y x z]
      _ = G.mul (G.mul y (G.mul (G.mul z x) (comm G x z))) (comm G x y) := by
            rw [mul_eq_swap_comm G hc2 x z]
      _ = G.mul (G.mul (G.mul (G.mul y z) x) (comm G x z)) (comm G x y) := by
            rw [← G.mul_assoc y (G.mul z x) (comm G x z), ← G.mul_assoc y z x]
      _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x z) (comm G x y)) := G.mul_assoc _ _ _
      _ = G.mul (G.mul (G.mul y z) x) (G.mul (comm G x y) (comm G x z)) := by
            rw [hc2 x z (comm G x y)]
  rw [h1, central_mul G (hc2 x y) (hc2 x z)]

theorem comm_mul_left (hc2 : IsClass2Nilpotent G) (x y z : Fin n) :
    comm G (G.mul x y) z = G.mul (comm G x z) (comm G y z) := by
  have h1 : G.inv (comm G z (G.mul x y)) = G.inv (G.mul (comm G z x) (comm G z y)) :=
    congrArg G.inv (comm_mul_right G hc2 z x y)
  rw [comm_inv_swap G z (G.mul x y), inv_mul_rev G,
      comm_inv_swap G z y, comm_inv_swap G z x, hc2 y z (comm G x z)] at h1
  exact h1

theorem comm_inv_right (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    comm G x (G.inv y) = G.inv (comm G x y) := by
  have h : G.mul (comm G x y) (comm G x (G.inv y)) = G.one := by
    rw [← comm_mul_right G hc2 x y (G.inv y), G.mul_inv, comm_central_right G (central_one G)]
  exact (inv_unique G h).symm

theorem comm_inv_left (hc2 : IsClass2Nilpotent G) (x y : Fin n) :
    comm G (G.inv x) y = G.inv (comm G x y) := by
  have h : G.mul (comm G x y) (comm G (G.inv x) y) = G.one := by
    rw [← comm_mul_left G hc2 x (G.inv x) y, G.mul_inv, comm_central_left G (central_one G)]
  exact (inv_unique G h).symm

/-- Exact class-2 square-product identity: `(u * v)^2 = u^2 * v^2 * [v, u]`. -/
theorem sq_mul_eq (hc2 : IsClass2Nilpotent G) (u v : Fin n) :
    G.mul (G.mul u v) (G.mul u v) = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
  calc G.mul (G.mul u v) (G.mul u v)
      = G.mul u (G.mul (G.mul v u) v) := by rw [G.mul_assoc, G.mul_assoc]
    _ = G.mul u (G.mul (G.mul (G.mul u v) (comm G v u)) v) := by rw [mul_eq_swap_comm G hc2 v u]
    _ = G.mul u (G.mul (G.mul (G.mul u v) v) (comm G v u)) := by
          congr 1; rw [G.mul_assoc (G.mul u v) (comm G v u) v, hc2 v u v, ← G.mul_assoc]
    _ = G.mul (G.mul u (G.mul (G.mul u v) v)) (comm G v u) := (G.mul_assoc _ _ _).symm
    _ = G.mul (G.mul (G.mul u u) (G.mul v v)) (comm G v u) := by
          rw [← G.mul_assoc u (G.mul u v) v, ← G.mul_assoc u u v, G.mul_assoc (G.mul u u) v v]

/-- Equivalent form: `u^2 * v^2 = (u * v)^2 * [u, v]`. -/
theorem sq_mul_sq (hc2 : IsClass2Nilpotent G) (u v : Fin n) :
    G.mul (G.mul u u) (G.mul v v) = G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v) := by
  rw [sq_mul_eq G hc2 u v, G.mul_assoc (G.mul (G.mul u u) (G.mul v v)),
      ← comm_inv_swap G v u, G.mul_inv, G.mul_one]

/-- Key invariance lemma for Sabatini's Baer 2-cocycle:
    if `u1^2 * z1 = u2^2 * z2` with `z1, z2 ∈ Z(G)`, then `[u1, v]^2 = [u2, v]^2` for EVERY `v`! -/
theorem comm_sq_well_defined (hc2 : IsClass2Nilpotent G) {u1 u2 z1 z2 : Fin n}
    (hz1 : IsCentral G z1) (hz2 : IsCentral G z2)
    (heq : G.mul (G.mul u1 u1) z1 = G.mul (G.mul u2 u2) z2) (v : Fin n) :
    G.mul (comm G u1 v) (comm G u1 v) = G.mul (comm G u2 v) (comm G u2 v) := by
  let w := G.mul u1 (G.inv u2)
  have hu12 : G.mul (G.mul u1 u1) (G.mul (G.inv u2) (G.inv u2)) = G.mul z2 (G.inv z1) := by
    have h1 : G.mul (G.mul u1 u1) (G.inv (G.mul u2 u2)) = G.mul z2 (G.inv z1) := by
      apply mul_right_cancel G (c := z1)
      rw [G.mul_assoc, ← hz1 (G.inv (G.mul u2 u2)), ← G.mul_assoc, heq,
          G.mul_assoc z2 (G.inv z1) z1, G.inv_mul, G.mul_one,
          G.mul_assoc, hz2 (G.inv (G.mul u2 u2)), ← G.mul_assoc, G.mul_inv, G.one_mul]
    rw [inv_mul_rev G u2 u2] at h1
    exact h1
  have hw2_central : IsCentral G (G.mul w w) := by
    have hsq := sq_mul_eq G hc2 u1 (G.inv u2)
    change G.mul w w = G.mul (G.mul (G.mul u1 u1) (G.mul (G.inv u2) (G.inv u2))) (comm G (G.inv u2) u1) at hsq
    rw [hsq, hu12]
    exact central_mul G (central_mul G hz2 (central_inv G hz1)) (hc2 (G.inv u2) u1)
  have hc_w2 : comm G (G.mul w w) v = G.one := comm_central_left G hw2_central v
  rw [comm_mul_left G hc2 w w v] at hc_w2
  have hc_w : comm G w v = G.mul (comm G u1 v) (G.inv (comm G u2 v)) := by
    dsimp only [w]
    rw [comm_mul_left G hc2 u1 (G.inv u2) v, comm_inv_left G hc2 u2 v]
  rw [hc_w] at hc_w2
  have hcomm_c : G.mul (G.mul (comm G u1 v) (G.inv (comm G u2 v)))
                       (G.mul (comm G u1 v) (G.inv (comm G u2 v))) =
                 G.mul (G.mul (comm G u1 v) (comm G u1 v))
                       (G.inv (G.mul (comm G u2 v) (comm G u2 v))) := by
    rw [inv_mul_rev G, G.mul_assoc, ← G.mul_assoc (G.inv (comm G u2 v)) (comm G u1 v),
        central_inv G (hc2 u2 v) (comm G u1 v), G.mul_assoc, ← G.mul_assoc (comm G u1 v) (comm G u1 v)]
  rw [hcomm_c] at hc_w2
  have hinv := inv_unique G hc_w2
  have h2 := congrArg G.inv hinv
  rw [inv_inv G, inv_inv G] at h2
  exact h2

end Class2Algebra

/-! ## Section 4. Sabatini Even-Order Baer Abelianization on `H_0 = G^2 Z(G)` -/

section SabatiniBaer

variable {n : Nat} (G : FinGroup n)

/-- Computable search for a root `u ∈ G` witnessing `a ∈ G^2 Z(G)` (i.e. `(u^2)⁻¹ * a ∈ Z(G)`). -/
def findRoot (a : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun u => isCentralB G (G.mul (G.inv (G.mul u u)) a)

/-- Computable Boolean membership test for Sabatini's subgroup `H_0 = G^2 Z(G)`. -/
def inH0 (a : Fin n) : Bool :=
  (findRoot G a).isSome

/-- Canonical list of elements of `H_0 = G^2 Z(G)`. -/
def h0List : List (Fin n) :=
  (List.finRange n).filter (inH0 G)

theorem findRoot_some_iff (a u : Fin n) :
    findRoot G a = some u → IsCentral G (G.mul (G.inv (G.mul u u)) a) := by
  intro h
  have hp := List.find?_some h
  exact (isCentralB_iff G _).mp hp

theorem inH0_iff (a : Fin n) :
    inH0 G a = true ↔ ∃ u z : Fin n, IsCentral G z ∧ a = G.mul (G.mul u u) z := by
  unfold inH0
  constructor
  · intro h
    cases hf : findRoot G a with
    | none => rw [hf] at h; cases h
    | some u =>
      refine ⟨u, G.mul (G.inv (G.mul u u)) a, findRoot_some_iff G a u hf, ?_⟩
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]
  · rintro ⟨u, z, hz, rfl⟩
    have htest : isCentralB G (G.mul (G.inv (G.mul u u)) (G.mul (G.mul u u) z)) = true := by
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      exact (isCentralB_iff G z).mpr hz
    cases hf : findRoot G (G.mul (G.mul u u) z) with
    | some _ => rfl
    | none =>
      have hall := List.find?_eq_none.mp hf u (List.mem_finRange u)
      rw [htest] at hall; exact False.elim (hall rfl)

theorem inH0_one : inH0 G G.one = true := by
  rw [inH0_iff]
  exact ⟨G.one, G.one, central_one G, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_of_central {z : Fin n} (hz : IsCentral G z) : inH0 G z = true := by
  rw [inH0_iff]
  exact ⟨G.one, z, hz, by rw [G.one_mul, G.one_mul]⟩

theorem inH0_mul (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) : inH0 G (G.mul a b) = true := by
  obtain ⟨u, z, hz, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, t, ht, rfl⟩ := (inH0_iff G b).mp hb
  rw [inH0_iff]
  refine ⟨G.mul u v, G.mul (comm G u v) (G.mul z t),
    central_mul G (hc2 u v) (central_mul G hz ht), ?_⟩
  calc G.mul (G.mul (G.mul u u) z) (G.mul (G.mul v v) t)
      = G.mul (G.mul (G.mul u u) (G.mul v v)) (G.mul z t) := by
          rw [G.mul_assoc, ← G.mul_assoc z (G.mul v v) t, hz (G.mul v v),
              G.mul_assoc (G.mul v v) z t, ← G.mul_assoc]
    _ = G.mul (G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v)) (G.mul z t) := by
          rw [sq_mul_sq G hc2 u v]
    _ = G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul z t)) :=
          G.mul_assoc _ _ _

theorem inH0_inv {a : Fin n} (ha : inH0 G a = true) : inH0 G (G.inv a) = true := by
  obtain ⟨u, z, hz, rfl⟩ := (inH0_iff G a).mp ha
  rw [inH0_iff]
  refine ⟨G.inv u, G.inv z, central_inv G hz, ?_⟩
  rw [inv_mul_rev G, inv_mul_rev G, central_inv G hz]

/-- Canonical root extractor `rootOf G a`: equals `u` when `findRoot G a = some u`, else `G.one`. -/
def rootOf (a : Fin n) : Fin n :=
  match findRoot G a with
  | some u => u
  | none => G.one

theorem rootOf_spec {a : Fin n} (ha : inH0 G a = true) :
    ∃ z : Fin n, IsCentral G z ∧ a = G.mul (G.mul (rootOf G a) (rootOf G a)) z := by
  unfold inH0 at ha
  unfold rootOf
  cases hf : findRoot G a with
  | none => rw [hf] at ha; cases ha
  | some u =>
    exact ⟨G.mul (G.inv (G.mul u u)) a, findRoot_some_iff G a u hf,
      by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩

/-- Sabatini's alternating bimultiplicative central 2-cocycle `β(a, b) = [rootOf a, rootOf b]^2`. -/
def baerBeta (a b : Fin n) : Fin n :=
  let c := comm G (rootOf G a) (rootOf G b)
  G.mul c c

theorem baerBeta_central (hc2 : IsClass2Nilpotent G) (a b : Fin n) :
    IsCentral G (baerBeta G a b) :=
  central_mul G (hc2 _ _) (hc2 _ _)

/-- Exact evaluation formula: for ANY representations `a = u^2 * z` and `b = v^2 * t`
    with `z, t ∈ Z(G)`, `baerBeta G a b = [u, v]^2`! -/
theorem baerBeta_eq_of_rep (hc2 : IsClass2Nilpotent G) {a b u v z t : Fin n}
    (hz : IsCentral G z) (ht : IsCentral G t)
    (ha : a = G.mul (G.mul u u) z) (hb : b = G.mul (G.mul v v) t) :
    baerBeta G a b = G.mul (comm G u v) (comm G u v) := by
  have ha0 : inH0 G a = true := (inH0_iff G a).mpr ⟨u, z, hz, ha⟩
  have hb0 : inH0 G b = true := (inH0_iff G b).mpr ⟨v, t, ht, hb⟩
  obtain ⟨za, hza, ha_root⟩ := rootOf_spec G ha0
  obtain ⟨zb, hzb, hb_root⟩ := rootOf_spec G hb0
  have h1 : G.mul (comm G (rootOf G a) (rootOf G b)) (comm G (rootOf G a) (rootOf G b)) =
            G.mul (comm G u (rootOf G b)) (comm G u (rootOf G b)) :=
    comm_sq_well_defined G hc2 hza hz (ha_root.symm.trans ha) (rootOf G b)
  have h2_swap : G.mul (comm G (rootOf G b) u) (comm G (rootOf G b) u) =
                 G.mul (comm G v u) (comm G v u) :=
    comm_sq_well_defined G hc2 hzb ht (hb_root.symm.trans hb) u
  have h2 : G.mul (comm G u (rootOf G b)) (comm G u (rootOf G b)) =
            G.mul (comm G u v) (comm G u v) := by
    have hi := congrArg G.inv h2_swap
    rw [inv_mul_rev G, inv_mul_rev G, comm_inv_swap G, comm_inv_swap G] at hi
    exact hi
  unfold baerBeta
  exact h1.trans h2

theorem baerBeta_self (a : Fin n) : baerBeta G a a = G.one := by
  unfold baerBeta; rw [comm_self G, G.one_mul]

theorem baerBeta_inv_swap (a b : Fin n) :
    G.inv (baerBeta G a b) = baerBeta G b a := by
  unfold baerBeta
  rw [inv_mul_rev G, comm_inv_swap G]

theorem baerBeta_central_left (hc2 : IsClass2Nilpotent G) {z : Fin n}
    (hz : IsCentral G z) {b : Fin n} (hb : inH0 G b = true) :
    baerBeta G z b = G.one := by
  obtain ⟨v, t, ht, rfl⟩ := (inH0_iff G b).mp hb
  rw [baerBeta_eq_of_rep G hc2 hz ht (by rw [G.one_mul, G.one_mul]) rfl,
      comm_central_left G (central_one G), G.one_mul]

theorem baerBeta_central_right (hc2 : IsClass2Nilpotent G) {a : Fin n}
    (ha : inH0 G a = true) {z : Fin n} (hz : IsCentral G z) :
    baerBeta G a z = G.one := by
  obtain ⟨u, r, hr, rfl⟩ := (inH0_iff G a).mp ha
  rw [baerBeta_eq_of_rep G hc2 hr hz rfl (by rw [G.one_mul, G.one_mul]),
      comm_central_right G (central_one G), G.one_mul]

theorem baerBeta_mul_left (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerBeta G (G.mul a b) c = G.mul (baerBeta G a c) (baerBeta G b c) := by
  obtain ⟨u, za, hza, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, zb, hzb, rfl⟩ := (inH0_iff G b).mp hb
  obtain ⟨w, zc, hzc, rfl⟩ := (inH0_iff G c).mp hc
  have hab : G.mul (G.mul (G.mul u u) za) (G.mul (G.mul v v) zb) =
             G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul za zb)) := by
    calc G.mul (G.mul (G.mul u u) za) (G.mul (G.mul v v) zb)
        = G.mul (G.mul (G.mul u u) (G.mul v v)) (G.mul za zb) := by
            rw [G.mul_assoc, ← G.mul_assoc za (G.mul v v) zb, hza (G.mul v v),
                G.mul_assoc (G.mul v v) za zb, ← G.mul_assoc]
      _ = G.mul (G.mul (G.mul (G.mul u v) (G.mul u v)) (comm G u v)) (G.mul za zb) := by
            rw [sq_mul_sq G hc2 u v]
      _ = G.mul (G.mul (G.mul u v) (G.mul u v)) (G.mul (comm G u v) (G.mul za zb)) :=
            G.mul_assoc _ _ _
  rw [baerBeta_eq_of_rep G hc2 (central_mul G (hc2 u v) (central_mul G hza hzb)) hzc hab rfl,
      baerBeta_eq_of_rep G hc2 hza hzc rfl rfl,
      baerBeta_eq_of_rep G hc2 hzb hzc rfl rfl,
      comm_mul_left G hc2 u v w]
  rw [G.mul_assoc, ← G.mul_assoc (comm G v w) (comm G u w),
      hc2 v w (comm G u w), G.mul_assoc, ← G.mul_assoc (comm G u w) (comm G u w)]

theorem baerBeta_mul_right (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerBeta G a (G.mul b c) = G.mul (baerBeta G a b) (baerBeta G a c) := by
  have h1 := congrArg G.inv (baerBeta_mul_left G hc2 hb hc ha)
  rw [baerBeta_inv_swap G, inv_mul_rev G, baerBeta_inv_swap G, baerBeta_inv_swap G,
      baerBeta_central G hc2 a c (baerBeta G a b)] at h1
  exact h1

/-- Commutator identity on `H_0`: `[a, b] = β(a, b)^2`! -/
theorem comm_eq_baerBeta_sq (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) :
    comm G a b = G.mul (baerBeta G a b) (baerBeta G a b) := by
  obtain ⟨u, za, hza, rfl⟩ := (inH0_iff G a).mp ha
  obtain ⟨v, zb, hzb, rfl⟩ := (inH0_iff G b).mp hb
  rw [baerBeta_eq_of_rep G hc2 hza hzb rfl rfl]
  rw [comm_mul_left G hc2 (G.mul u u) za, comm_central_left G hza, G.mul_one,
      comm_mul_right G hc2 (G.mul u u) (G.mul v v) zb, comm_central_right G hzb, G.mul_one,
      comm_mul_left G hc2 u u (G.mul v v), comm_mul_right G hc2 u v v]

/-- Sabatini's Baer-abelianized product on `H_0`: `a ⊕ b := a * b * β(a, b)⁻¹`. -/
def baerMul (a b : Fin n) : Fin n :=
  G.mul (G.mul a b) (G.inv (baerBeta G a b))

theorem inH0_baerMul (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) : inH0 G (baerMul G a b) = true :=
  inH0_mul G hc2 (inH0_mul G hc2 ha hb) (inH0_of_central G (central_inv G (baerBeta_central G hc2 a b)))

theorem baerMul_comm (hc2 : IsClass2Nilpotent G) {a b : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) :
    baerMul G a b = baerMul G b a := by
  unfold baerMul
  rw [mul_eq_swap_comm G hc2 a b, comm_eq_baerBeta_sq G hc2 ha hb,
      G.mul_assoc (G.mul b a), G.mul_assoc (baerBeta G a b), G.mul_inv, G.mul_one,
      ← baerBeta_inv_swap G b a]

theorem baerMul_assoc (hc2 : IsClass2Nilpotent G) {a b c : Fin n}
    (ha : inH0 G a = true) (hb : inH0 G b = true) (hc : inH0 G c = true) :
    baerMul G (baerMul G a b) c = baerMul G a (baerMul G b c) := by
  have hab : inH0 G (G.mul a b) = true := inH0_mul G hc2 ha hb
  have hbc : inH0 G (G.mul b c) = true := inH0_mul G hc2 hb hc
  have hbab : IsCentral G (G.inv (baerBeta G a b)) := central_inv G (baerBeta_central G hc2 a b)
  have hbbc : IsCentral G (G.inv (baerBeta G b c)) := central_inv G (baerBeta_central G hc2 b c)
  have hbl : baerBeta G (baerMul G a b) c = G.mul (baerBeta G a c) (baerBeta G b c) := by
    unfold baerMul
    rw [baerBeta_mul_left G hc2 hab (inH0_of_central G hbab) hc,
        baerBeta_central_left G hc2 hbab hc, G.mul_one,
        baerBeta_mul_left G hc2 ha hb hc]
  have hbr : baerBeta G a (baerMul G b c) = G.mul (baerBeta G a b) (baerBeta G a c) := by
    unfold baerMul
    rw [baerBeta_mul_right G hc2 ha hbc (inH0_of_central G hbbc),
        baerBeta_central_right G hc2 ha hbbc, G.mul_one,
        baerBeta_mul_right G hc2 ha hb hc]
  change G.mul (G.mul (baerMul G a b) c) (G.inv (baerBeta G (baerMul G a b) c)) =
         G.mul (G.mul a (baerMul G b c)) (G.inv (baerBeta G a (baerMul G b c)))
  rw [hbl, hbr, inv_mul_rev G, inv_mul_rev G]
  unfold baerMul
  have hL : G.mul (G.mul (G.mul (G.mul a b) (G.inv (baerBeta G a b))) c)
                  (G.mul (G.inv (baerBeta G b c)) (G.inv (baerBeta G a c))) =
            G.mul (G.mul (G.mul a b) c)
                  (G.mul (G.inv (baerBeta G a b)) (G.mul (G.inv (baerBeta G b c)) (G.inv (baerBeta G a c)))) := by
    rw [G.mul_assoc (G.mul a b) (G.inv (baerBeta G a b)) c, hbab c,
        ← G.mul_assoc (G.mul a b) c (G.inv (baerBeta G a b)), G.mul_assoc]
  have hR : G.mul (G.mul a (G.mul (G.mul b c) (G.inv (baerBeta G b c))))
                  (G.mul (G.inv (baerBeta G a c)) (G.inv (baerBeta G a b))) =
            G.mul (G.mul (G.mul a b) c)
                  (G.mul (G.inv (baerBeta G b c)) (G.mul (G.inv (baerBeta G a c)) (G.inv (baerBeta G a b)))) := by
    rw [← G.mul_assoc a (G.mul b c) (G.inv (baerBeta G b c)), ← G.mul_assoc a b c, G.mul_assoc]
  rw [hL, hR]
  congr 1
  rw [hbab _, G.mul_assoc]

theorem baerMul_one_left (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G G.one a = a := by
  unfold baerMul
  rw [G.one_mul, baerBeta_central_left G hc2 (central_one G) ha, inv_one G, G.mul_one]

theorem baerMul_one_right (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G a G.one = a := by
  rw [baerMul_comm G hc2 ha (inH0_one G), baerMul_one_left G hc2 ha]

theorem baerMul_inv_left (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G (G.inv a) a = G.one := by
  have hinv_b : baerBeta G (G.inv a) a = G.one := by
    have h1 := baerBeta_mul_left G hc2 (inH0_inv G ha) ha ha
    rw [G.inv_mul, baerBeta_central_left G hc2 (central_one G) ha, baerBeta_self G a, G.mul_one] at h1
    exact h1.symm
  unfold baerMul
  rw [G.inv_mul, hinv_b, inv_one G, G.mul_one]

theorem baerMul_inv_right (hc2 : IsClass2Nilpotent G) {a : Fin n} (ha : inH0 G a = true) :
    baerMul G a (G.inv a) = G.one := by
  rw [baerMul_comm G hc2 ha (inH0_inv G ha), baerMul_inv_left G hc2 ha]

/-! ### Explicit `FinGroup (h0List G).length` packaging for `(H_0, ·)` and `(H_0, ⊕)` -/

private theorem h0List_nodup : (h0List G).Nodup :=
  List.Pairwise.filter (inH0 G) (List.nodup_finRange n)

private theorem mem_h0List_iff (a : Fin n) : a ∈ h0List G ↔ inH0 G a = true := by
  simp [h0List]

/-- Lookup index of `a ∈ H_0` in `h0List G`. -/
def h0Idx (a : Fin n) (ha : inH0 G a = true) : Fin (h0List G).length :=
  let rec go : (l : List (Fin n)) → a ∈ l → Fin l.length
    | [], hm => False.elim (by cases hm)
    | x :: xs, hm =>
      if h : a = x then ⟨0, Nat.zero_lt_succ _⟩
      else
        let r := go xs (by
          cases List.mem_cons.mp hm with
          | inl he => exact False.elim (h he)
          | inr hr => exact hr)
        ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
  go (h0List G) ((mem_h0List_iff G a).mpr ha)

private theorem h0List_get_h0Idx (a : Fin n) (ha : inH0 G a = true) :
    (h0List G).get (h0Idx G a ha) = a := by
  unfold h0Idx
  have hgen : ∀ (l : List (Fin n)) (hm : a ∈ l), l.get (h0Idx.go a l hm) = a := by
    intro l; induction l with
    | nil => intro hm; cases hm
    | cons x xs ih =>
      intro hm; unfold h0Idx.go
      split
      · rename_i h; exact h.symm
      · exact ih _
  exact hgen (h0List G) ((mem_h0List_iff G a).mpr ha)

private theorem h0List_get_inj : ∀ i j : Fin (h0List G).length,
    (h0List G).get i = (h0List G).get j → i = j := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → ∀ (i j : Fin l.length), l.get i = l.get j → i = j := by
    intro l; induction l with
    | nil => intro _ i; exact Fin.elim0 i
    | cons x xs ih =>
      intro hnd i j heq
      have ⟨hx, hnd_xs⟩ := List.nodup_cons.mp hnd
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨b + 1, hb⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : xs[b]'(Nat.lt_of_succ_lt_succ hb) ∈ xs := List.getElem_mem _
        rw [← heq] at hm; exact False.elim (hx hm)
      | ⟨a + 1, ha⟩, ⟨0, _⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hm : xs[a]'(Nat.lt_of_succ_lt_succ ha) ∈ xs := List.getElem_mem _
        rw [heq] at hm; exact False.elim (hx hm)
      | ⟨a + 1, ha⟩, ⟨b + 1, hb⟩ =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ] at heq
        have h := ih hnd_xs ⟨a, Nat.lt_of_succ_lt_succ ha⟩ ⟨b, Nat.lt_of_succ_lt_succ hb⟩ heq
        exact Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega)
  exact hgen (h0List G) (h0List_nodup G)

private theorem h0List_get_inH0 (i : Fin (h0List G).length) :
    inH0 G ((h0List G).get i) = true :=
  (mem_h0List_iff G _).mp (List.get_mem (h0List G) i)

/-- The original (possibly non-abelian) subgroup `(H_0, ·)` as a `FinGroup`. -/
def sabatiniSubgroup (hc2 : IsClass2Nilpotent G) : FinGroup (h0List G).length where
  mul i j := h0Idx G (G.mul ((h0List G).get i) ((h0List G).get j))
    (inH0_mul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))
  one := h0Idx G G.one (inH0_one G)
  inv i := h0Idx G (G.inv ((h0List G).get i)) (inH0_inv G (h0List_get_inH0 G i))
  mul_assoc a b c := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_assoc])
  one_mul a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.one_mul])
  mul_one a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_one])
  inv_mul a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.inv_mul])
  mul_inv a := h0List_get_inj G _ _ (by simp only [h0List_get_h0Idx, G.mul_inv])

/-- Canonical subgroup embedding `H_0 ↪ G`. -/
def sabatiniSubgroupEmb (hc2 : IsClass2Nilpotent G) :
    SubgroupEmb (sabatiniSubgroup G hc2) G where
  embed i := (h0List G).get i
  embed_inj := h0List_get_inj G
  embed_mul i j := h0List_get_h0Idx G _ (inH0_mul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))

/-- Sabatini's **ABELIAN** Baer group `(H_0, ⊕)` on the EXACT same carrier `Fin (h0List G).length`! -/
def sabatiniBaerAbelian (hc2 : IsClass2Nilpotent G) : FinGroup (h0List G).length where
  mul i j := h0Idx G (baerMul G ((h0List G).get i) ((h0List G).get j))
    (inH0_baerMul G hc2 (h0List_get_inH0 G i) (h0List_get_inH0 G j))
  one := h0Idx G G.one (inH0_one G)
  inv i := h0Idx G (G.inv ((h0List G).get i)) (inH0_inv G (h0List_get_inH0 G i))
  mul_assoc a b c := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_assoc G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b) (h0List_get_inH0 G c))
  one_mul a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_one_left G hc2 (h0List_get_inH0 G a))
  mul_one a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_one_right G hc2 (h0List_get_inH0 G a))
  inv_mul a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_inv_left G hc2 (h0List_get_inH0 G a))
  mul_inv a := h0List_get_inj G _ _ (by
    simp only [h0List_get_h0Idx]
    exact baerMul_inv_right G hc2 (h0List_get_inH0 G a))

private theorem sabatiniSubgroup_mul_get (hc2 : IsClass2Nilpotent G) (a b : Fin (h0List G).length) :
    (h0List G).get ((sabatiniSubgroup G hc2).mul a b) = G.mul ((h0List G).get a) ((h0List G).get b) :=
  h0List_get_h0Idx G _ (inH0_mul G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b))

private theorem sabatiniBaerAbelian_mul_get (hc2 : IsClass2Nilpotent G) (a b : Fin (h0List G).length) :
    (h0List G).get ((sabatiniBaerAbelian G hc2).mul a b) = baerMul G ((h0List G).get a) ((h0List G).get b) :=
  h0List_get_h0Idx G _ (inH0_baerMul G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b))

/-- `sabatiniBaerAbelian G hc2` is strictly ABELIAN! -/
theorem sabatiniBaerAbelian_isAbelian (hc2 : IsClass2Nilpotent G) :
    IsAbelian (sabatiniBaerAbelian G hc2) := by
  intro a b
  apply h0List_get_inj G
  rw [sabatiniBaerAbelian_mul_get, sabatiniBaerAbelian_mul_get]
  exact baerMul_comm G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G b)

private theorem powG_inH0 (hc2 : IsClass2Nilpotent G) {d : Fin n} (hd : inH0 G d = true) :
    ∀ j : Nat, inH0 G (powG G d j) = true
  | 0 => inH0_one G
  | j + 1 => inH0_mul G hc2 (powG_inH0 hc2 hd j) hd

private theorem baerBeta_pow_right (hc2 : IsClass2Nilpotent G) {a d : Fin n}
    (ha : inH0 G a = true) (hd : inH0 G d = true) :
    ∀ j : Nat, baerBeta G a (powG G d j) = powG G (baerBeta G a d) j
  | 0 => baerBeta_central_right G hc2 ha (central_one G)
  | j + 1 => by
      simp only [powG]
      rw [baerBeta_mul_right G hc2 ha (powG_inH0 G hc2 hd j) hd, baerBeta_pow_right hc2 ha hd j]

private theorem baerBeta_pow_self (hc2 : IsClass2Nilpotent G) {d : Fin n} (hd : inH0 G d = true) :
    ∀ j : Nat, baerBeta G (powG G d j) d = G.one
  | 0 => baerBeta_central_left G hc2 (central_one G) hd
  | j + 1 => by
      simp only [powG]
      rw [baerBeta_mul_left G hc2 (powG_inH0 G hc2 hd j) hd hd,
          baerBeta_pow_self hc2 hd j, baerBeta_self G d, G.one_mul]

private theorem powG_sabatini_eq_baer (hc2 : IsClass2Nilpotent G) (d : Fin (h0List G).length) :
    ∀ j : Nat,
      (h0List G).get (powG (sabatiniBaerAbelian G hc2) d j) = powG G ((h0List G).get d) j
  | 0 => h0List_get_h0Idx G G.one (inH0_one G)
  | j + 1 => by
      simp only [powG]
      rw [sabatiniBaerAbelian_mul_get, powG_sabatini_eq_baer hc2 d j]
      unfold baerMul
      rw [baerBeta_pow_self G hc2 (h0List_get_inH0 G d) j, inv_one G, G.mul_one]

private theorem powG_sabatiniSubgroup_get (hc2 : IsClass2Nilpotent G) (d : Fin (h0List G).length) :
    ∀ j : Nat,
      (h0List G).get (powG (sabatiniSubgroup G hc2) d j) = powG G ((h0List G).get d) j
  | 0 => h0List_get_h0Idx G G.one (inH0_one G)
  | j + 1 => by
      simp only [powG]
      rw [sabatiniSubgroup_mul_get, powG_sabatiniSubgroup_get hc2 d j]

private theorem inv_powG_central {z : Fin n} (hz : IsCentral G z) :
    ∀ j : Nat, G.inv (powG G z j) = powG G (G.inv z) j
  | 0 => inv_one G
  | j + 1 => by
      simp only [powG, inv_mul_rev G, inv_powG_central hz j]
      exact central_inv G hz (powG G (G.inv z) j)

/-- **HEADLINE THEOREM 4A (Sabatini 2026 Even-Order Baer Abelianization `k`-AP Equivalence)**:
    For EVERY finite class-2 nilpotent group `G` (EVEN OR ODD order!), EVERY `k : Nat`,
    and EVERY subset `S : Fin |H_0| → Bool` of `H_0 = G^2 Z(G)`:
      `HasKAP (sabatiniSubgroup G hc2) k S ↔ HasKAP (sabatiniBaerAbelian G hc2) k S`! -/
theorem sabatini_baer_hasKAP_iff (hc2 : IsClass2Nilpotent G) (k : Nat)
    (S : Fin (h0List G).length → Bool) :
    HasKAP (sabatiniSubgroup G hc2) k S ↔ HasKAP (sabatiniBaerAbelian G hc2) k S := by
  let Hmul := sabatiniSubgroup G hc2
  let Hbaer := sabatiniBaerAbelian G hc2
  have hterm_eq : ∀ (a d : Fin (h0List G).length),
      let aG := (h0List G).get a
      let dG := (h0List G).get d
      let d' : Fin (h0List G).length :=
        h0Idx G (G.mul dG (G.inv (baerBeta G aG dG)))
          (inH0_mul G hc2 (h0List_get_inH0 G d)
            (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG dG))))
      ∀ j : Nat, Hbaer.mul a (powG Hbaer d j) = Hmul.mul a (powG Hmul d' j) := by
    intro a d aG dG d' j
    apply h0List_get_inj G
    rw [sabatiniBaerAbelian_mul_get, sabatiniSubgroup_mul_get,
        powG_sabatini_eq_baer G hc2 d j, powG_sabatiniSubgroup_get G hc2 d' j]
    have hd'_get : (h0List G).get d' = G.mul dG (G.inv (baerBeta G aG dG)) := h0List_get_h0Idx G _ _
    rw [hd'_get]
    unfold baerMul
    have hbc := baerBeta_central G hc2 aG dG
    rw [baerBeta_pow_right G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G d) j,
        inv_powG_central G hbc j,
        powG_comm_mul G dG (G.inv (baerBeta G aG dG)) (central_inv G hbc dG) j,
        G.mul_assoc]
  constructor
  · rintro ⟨a, d', hdist, hmem⟩
    let aG := (h0List G).get a
    let d'G := (h0List G).get d'
    let d : Fin (h0List G).length :=
      h0Idx G (G.mul d'G (baerBeta G aG d'G))
        (inH0_mul G hc2 (h0List_get_inH0 G d')
          (inH0_of_central G (baerBeta_central G hc2 aG d'G)))
    have hd_get : (h0List G).get d = G.mul d'G (baerBeta G aG d'G) := h0List_get_h0Idx G _ _
    have hbeta_eq : baerBeta G aG ((h0List G).get d) = baerBeta G aG d'G := by
      rw [hd_get,
          baerBeta_mul_right G hc2 (h0List_get_inH0 G a) (h0List_get_inH0 G d')
            (inH0_of_central G (baerBeta_central G hc2 aG d'G)),
          baerBeta_central_right G hc2 (h0List_get_inH0 G a) (baerBeta_central G hc2 aG d'G),
          G.mul_one]
    have hd'_recover :
        h0Idx G (G.mul ((h0List G).get d) (G.inv (baerBeta G aG ((h0List G).get d))))
          (inH0_mul G hc2 (h0List_get_inH0 G d)
            (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG ((h0List G).get d))))) = d' := by
      apply h0List_get_inj G
      rw [h0List_get_h0Idx, hbeta_eq, hd_get, G.mul_assoc, G.mul_inv, G.mul_one]
    have hmatch : ∀ j : Nat, Hbaer.mul a (powG Hbaer d j) = Hmul.mul a (powG Hmul d' j) := by
      intro j
      have h := hterm_eq a d j
      rw [hd'_recover] at h
      exact h
    refine ⟨a, d, ?_, ?_⟩
    · intro i j hij hjk; rw [hmatch i, hmatch j]; exact hdist i j hij hjk
    · intro j hj; rw [hmatch j]; exact hmem j hj
  · rintro ⟨a, d, hdist, hmem⟩
    let aG := (h0List G).get a
    let dG := (h0List G).get d
    let d' : Fin (h0List G).length :=
      h0Idx G (G.mul dG (G.inv (baerBeta G aG dG)))
        (inH0_mul G hc2 (h0List_get_inH0 G d)
          (inH0_of_central G (central_inv G (baerBeta_central G hc2 aG dG))))
    refine ⟨a, d', ?_, ?_⟩
    · intro i j hij hjk
      rw [← hterm_eq a d i, ← hterm_eq a d j]
      exact hdist i j hij hjk
    · intro j hj
      rw [← hterm_eq a d j]
      exact hmem j hj

/-- **HEADLINE THEOREM 4B (Combined Sabatini 2026 Class-2 Abelian Density Transfer)**:
    For ANY finite class-2 nilpotent group `G` (`FinGroup n`, even OR odd order!) and ANY `k`,
    if the **ABELIAN** Baer group `sabatiniBaerAbelian G hc2` of order `m = |G^2 Z(G)|` satisfies
    `r_k(H_0^{ab}) ≤ M`, then EVERY `k`-AP-free subset `S ⊆ G` satisfies:
      `|G^2 Z(G)| * |S| ≤ |G| * M`! -/
theorem sabatini_class2_abelian_density_transfer (hc2 : IsClass2Nilpotent G) (k M : Nat)
    (hAb : KAPUpperBound (sabatiniBaerAbelian G hc2) k M) :
    ∀ S : Fin n → Bool, KAPFree G k S → (h0List G).length * subsetCard S ≤ n * M := by
  have hSub : KAPUpperBound (sabatiniSubgroup G hc2) k M := by
    intro S hfree
    apply hAb S
    intro hbaer
    exact hfree ((sabatini_baer_hasKAP_iff G hc2 k S).mpr hbaer)
  exact subgroup_upper_bound_transfer (sabatiniSubgroup G hc2) G (sabatiniSubgroupEmb G hc2) k M hSub

/-- **COROLLARY 4C (Odd-Order / Square-Surjective Zero-Loss Baer Abelianization)**:
    When EVERY element of a class-2 nilpotent group `G` has a square root,
    the ABELIAN group `baerAbelianFull G hc2 hsq` on `Fin n` has **IDENTICAL**
    `k`-AP-free subsets to `(G, ·)` for EVERY `k : Nat`! -/
def baerAbelianFull (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) : FinGroup n where
  mul := baerMul G
  one := G.one
  inv := G.inv
  mul_assoc a b c := by
    have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
      obtain ⟨u, hu⟩ := hsq x
      exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
    exact baerMul_assoc G hc2 (hin a) (hin b) (hin c)
  one_mul a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_one_left G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  mul_one a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_one_right G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  inv_mul a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_inv_left G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)
  mul_inv a := by
    obtain ⟨u, hu⟩ := hsq a
    exact baerMul_inv_right G hc2 ((inH0_iff G a).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩)

theorem baerAbelianFull_isAbelian (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) :
    IsAbelian (baerAbelianFull G hc2 hsq) := by
  intro a b
  have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
    obtain ⟨u, hu⟩ := hsq x
    exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
  exact baerMul_comm G hc2 (hin a) (hin b)

theorem odd_class2_full_baer_hasKAP_iff (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) (k : Nat) (S : Fin n → Bool) :
    HasKAP G k S ↔ HasKAP (baerAbelianFull G hc2 hsq) k S := by
  have hin : ∀ x : Fin n, inH0 G x = true := fun x => by
    obtain ⟨u, hu⟩ := hsq x
    exact (inH0_iff G x).mpr ⟨u, G.one, central_one G, by rw [G.mul_one, hu]⟩
  let Gab := baerAbelianFull G hc2 hsq
  have hpow_eq : ∀ (d : Fin n) (j : Nat), powG Gab d j = powG G d j := by
    intro d j; induction j with
    | zero => rfl
    | succ m ih =>
      simp only [powG, ih]
      change baerMul G (powG G d m) d = G.mul (powG G d m) d
      unfold baerMul
      rw [baerBeta_pow_self G hc2 (hin d) m, inv_one G, G.mul_one]
  have hterm : ∀ (a d : Fin n) (j : Nat),
      Gab.mul a (powG Gab d j) = G.mul a (powG G (G.mul d (G.inv (baerBeta G a d))) j) := by
    intro a d j
    rw [hpow_eq d j]
    change baerMul G a (powG G d j) = _
    unfold baerMul
    have hbc := baerBeta_central G hc2 a d
    rw [baerBeta_pow_right G hc2 (hin a) (hin d) j,
        inv_powG_central G hbc j,
        powG_comm_mul G d (G.inv (baerBeta G a d)) (central_inv G hbc d) j,
        G.mul_assoc]
  constructor
  · rintro ⟨a, d', hdist, hmem⟩
    let d := G.mul d' (baerBeta G a d')
    have hbeta : baerBeta G a d = baerBeta G a d' := by
      dsimp only [d]
      rw [baerBeta_mul_right G hc2 (hin a) (hin d') (hin _),
          baerBeta_central_right G hc2 (hin a) (baerBeta_central G hc2 a d'), G.mul_one]
    have hd_rec : G.mul d (G.inv (baerBeta G a d)) = d' := by
      dsimp only [d]; rw [hbeta, G.mul_assoc, G.mul_inv, G.mul_one]
    refine ⟨a, d, ?_, ?_⟩
    · intro i j hij hjk; rw [hterm a d i, hterm a d j, hd_rec]; exact hdist i j hij hjk
    · intro j hj; rw [hterm a d j, hd_rec]; exact hmem j hj
  · rintro ⟨a, d, hdist, hmem⟩
    refine ⟨a, G.mul d (G.inv (baerBeta G a d)), ?_, ?_⟩
    · intro i j hij hjk; rw [← hterm a d i, ← hterm a d j]; exact hdist i j hij hjk
    · intro j hj; rw [← hterm a d j]; exact hmem j hj

theorem odd_class2_full_baer_exactMax_iff (hc2 : IsClass2Nilpotent G)
    (hsq : ∀ x : Fin n, ∃ u : Fin n, G.mul u u = x) (k M : Nat) :
    KAPExactMax G k M ↔ KAPExactMax (baerAbelianFull G hc2 hsq) k M := by
  have hfree_iff : ∀ S, KAPFree G k S ↔ KAPFree (baerAbelianFull G hc2 hsq) k S :=
    fun S => not_congr (odd_class2_full_baer_hasKAP_iff G hc2 hsq k S)
  constructor <;> rintro ⟨⟨S, hSf, hSc⟩, hU⟩
  · exact ⟨⟨S, (hfree_iff S).mp hSf, hSc⟩, fun T hTf => hU T ((hfree_iff T).mpr hTf)⟩
  · exact ⟨⟨S, (hfree_iff S).mpr hSf, hSc⟩, fun T hTf => hU T ((hfree_iff T).mp hTf)⟩

end SabatiniBaer

/-! ## Section 5. Concrete Algebraic & Kernel-Checked Instantiations (`H_3`, `H_4`, `S_3` Tamper) -/

private def h3Pack (x y z : Nat) : Fin 27 :=
  ⟨9 * (x % 3) + 3 * (y % 3) + z % 3, by omega⟩

private def h3X (a : Fin 27) : Nat := a.val / 9
private def h3Y (a : Fin 27) : Nat := (a.val / 3) % 3
private def h3Z (a : Fin 27) : Nat := a.val % 3

private theorem h3Pack_x (x y z : Nat) : h3X (h3Pack x y z) = x % 3 := by
  unfold h3X h3Pack; dsimp only; omega

private theorem h3Pack_y (x y z : Nat) : h3Y (h3Pack x y z) = y % 3 := by
  unfold h3Y h3Pack; dsimp only; omega

private theorem h3Pack_z (x y z : Nat) : h3Z (h3Pack x y z) = z % 3 := by
  unfold h3Z h3Pack; dsimp only; omega

private theorem h3Pack_eta (a : Fin 27) : h3Pack (h3X a) (h3Y a) (h3Z a) = a := by
  apply Fin.ext; unfold h3Pack h3X h3Y h3Z; have ha := a.isLt; dsimp only; omega

private theorem h3Pack_eq {x1 y1 z1 x2 y2 z2 : Nat}
    (hx : x1 % 3 = x2 % 3) (hy : y1 % 3 = y2 % 3) (hz : z1 % 3 = z2 % 3) :
    h3Pack x1 y1 z1 = h3Pack x2 y2 z2 := by
  apply Fin.ext; unfold h3Pack; dsimp only; rw [hx, hy, hz]

/-- Heisenberg group `H_3` over `F_3` (order `27`, non-abelian class-2 nilpotent odd-order group):
    `(x1, y1, z1) * (x2, y2, z2) = (x1+x2, y1+y2, z1+z2+x1*y2) mod 3`. -/
def H3 : FinGroup 27 where
  mul a b := h3Pack (h3X a + h3X b) (h3Y a + h3Y b) (h3Z a + h3Z b + h3X a * h3Y b)
  one := h3Pack 0 0 0
  inv a := h3Pack (3 - h3X a) (3 - h3Y a) (3 - (h3Z a + (3 - h3X a) * h3Y a) % 3)
  mul_assoc a b c := by
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · generalize h3X a = ax, h3Y a = ay, h3Z a = az,
                 h3X b = bx, h3Y b = by_, h3Z b = bz,
                 h3X c = cx, h3Y c = cy, h3Z c = cz
      have h1 : ((az + bz + ax * by_) % 3 + cz) % 3 = (az + bz + ax * by_ + cz) % 3 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (ax + bx) % 3 * cy % 3 = (ax * cy + bx * cy) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
      have h3 : (az + (bz + cz + bx * cy) % 3) % 3 = (az + bz + cz + bx * cy) % 3 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have h4 : ax * ((by_ + cy) % 3) % 3 = (ax * by_ + ax * cy) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
      rw [Nat.add_mod (az + (bz + cz + bx * cy) % 3), h3, h4, ← Nat.add_mod]
      congr 1; omega
  one_mul a := by
    rw [← h3Pack_eta a]; simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq <;> omega
  mul_one a := by
    rw [← h3Pack_eta a]; simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq <;> omega
  inv_mul a := by
    have hx : h3X a < 3 := by unfold h3X; have := a.isLt; omega
    have hy : h3Y a < 3 := by unfold h3Y; omega
    have hz : h3Z a < 3 := by unfold h3Z; omega
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · have hmod : (3 - h3X a) % 3 * h3Y a % 3 = (3 - h3X a) * h3Y a % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hsub : ((3 - (h3Z a + (3 - h3X a) * h3Y a) % 3) % 3 + h3Z a + (3 - h3X a) % 3 * h3Y a) % 3 = 0 := by
        rw [Nat.add_mod ((3 - _) % 3 + _), hmod, Nat.add_mod ((3 - _) % 3), Nat.mod_mod, ← Nat.add_mod]
        omega
      exact hsub
  mul_inv a := by
    have hx : h3X a < 3 := by unfold h3X; have := a.isLt; omega
    have hy : h3Y a < 3 := by unfold h3Y; omega
    have hz : h3Z a < 3 := by unfold h3Z; omega
    simp only [h3Pack_x, h3Pack_y, h3Pack_z]
    apply h3Pack_eq
    · omega
    · omega
    · have hprod : h3X a * ((3 - h3Y a) % 3) % 3 = ((3 - h3X a) * h3Y a) % 3 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : h3X a = 0 ∨ h3X a = 1 ∨ h3X a = 2 := by omega
        have h2 : h3Y a = 0 ∨ h3Y a = 1 ∨ h3Y a = 2 := by omega
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
      change _ % 3 = 0
      rw [Nat.add_mod (h3Z a + _), hprod, Nat.add_mod (h3Z a), Nat.mod_mod, ← Nat.add_mod]
      omega

theorem H3_nonAbelian : ¬ IsAbelian H3 := by
  intro h
  have := h ⟨9, by decide⟩ ⟨3, by decide⟩
  cases this

private theorem h3_mul_x (a b : Fin 27) : h3X (H3.mul a b) = (h3X a + h3X b) % 3 := h3Pack_x _ _ _
private theorem h3_mul_y (a b : Fin 27) : h3Y (H3.mul a b) = (h3Y a + h3Y b) % 3 := h3Pack_y _ _ _
private theorem h3_mul_z (a b : Fin 27) : h3Z (H3.mul a b) = (h3Z a + h3Z b + h3X a * h3Y b) % 3 := h3Pack_z _ _ _
private theorem h3_inv_x (a : Fin 27) : h3X (H3.inv a) = (3 - h3X a) % 3 := h3Pack_x _ _ _
private theorem h3_inv_y (a : Fin 27) : h3Y (H3.inv a) = (3 - h3Y a) % 3 := h3Pack_y _ _ _

theorem H3_isClass2Nilpotent : IsClass2Nilpotent H3 := by
  intro x y w
  have hcX : h3X (comm H3 x y) = 0 := by
    have hx : h3X x < 3 := by unfold h3X; have := x.isLt; omega
    have hy : h3X y < 3 := by unfold h3X; have := y.isLt; omega
    unfold comm
    rw [h3_mul_x, h3_mul_x, h3_mul_x, h3_inv_x, h3_inv_x]; omega
  have hcY : h3Y (comm H3 x y) = 0 := by
    have hx : h3Y x < 3 := by unfold h3Y; omega
    have hy : h3Y y < 3 := by unfold h3Y; omega
    unfold comm
    rw [h3_mul_y, h3_mul_y, h3_mul_y, h3_inv_y, h3_inv_y]; omega
  change h3Pack (h3X (comm H3 x y) + h3X w) (h3Y (comm H3 x y) + h3Y w)
           (h3Z (comm H3 x y) + h3Z w + h3X (comm H3 x y) * h3Y w) =
         h3Pack (h3X w + h3X (comm H3 x y)) (h3Y w + h3Y (comm H3 x y))
           (h3Z w + h3Z (comm H3 x y) + h3X w * h3Y (comm H3 x y))
  rw [hcX, hcY]
  apply h3Pack_eq <;> omega

theorem H3_has_sqrt : ∀ x : Fin 27, ∃ u : Fin 27, H3.mul u u = x := by
  intro x
  refine ⟨H3.mul x x, ?_⟩
  have hx : h3X x < 3 := by unfold h3X; have := x.isLt; omega
  have hy : h3Y x < 3 := by unfold h3Y; omega
  have hz : h3Z x < 3 := by unfold h3Z; omega
  refine Eq.trans ?_ (h3Pack_eta x)
  rw [← h3Pack_eta (H3.mul (H3.mul x x) (H3.mul x x)),
      h3_mul_x, h3_mul_y, h3_mul_z, h3_mul_x, h3_mul_y, h3_mul_z]
  apply h3Pack_eq
  · omega
  · omega
  · have h1 : h3X x = 0 ∨ h3X x = 1 ∨ h3X x = 2 := by omega
    have h2 : h3Y x = 0 ∨ h3Y x = 1 ∨ h3Y x = 2 := by omega
    have h3 : h3Z x = 0 ∨ h3Z x = 1 ∨ h3Z x = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
      simp [h1, h2, h3]

/-- Zero-loss exact equivalence for `H_3` (order 27): `H_3` and its abelian Baer group
    `baerAbelianFull H3 ...` have IDENTICAL `r_k` for EVERY `k : Nat`! -/
theorem H3_baer_exactMax_iff (k M : Nat) :
    KAPExactMax H3 k M ↔ KAPExactMax (baerAbelianFull H3 H3_isClass2Nilpotent H3_has_sqrt) k M :=
  odd_class2_full_baer_exactMax_iff H3 H3_isClass2Nilpotent H3_has_sqrt k M

/-- Symmetric group `S_3` (order `6`, non-nilpotent): `a = 3*s + r` (`s ∈ {0,1}`, `r ∈ {0,1,2}`),
    representing `ρ^r σ^s` with `σ ρ = ρ^2 σ`. -/
def S3 : FinGroup 6 where
  mul a b :=
    let sa := a.val / 3; let ra := a.val % 3
    let sb := b.val / 3; let rb := b.val % 3
    let s := (sa + sb) % 2
    let r := (ra + (if sa = 0 then rb else (3 - rb) % 3)) % 3
    ⟨s * 3 + r, by omega⟩
  one := ⟨0, by decide⟩
  inv a :=
    let sa := a.val / 3; let ra := a.val % 3
    if sa = 0 then ⟨(3 - ra) % 3, by omega⟩ else a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Negative tamper control: `S_3` (order 6) is NOT class-2 nilpotent (`[σ, ρ] = ρ^2 ∉ Z(S_3)`),
    confirming that class-2 nilpotency is a genuine, non-vacuous hypothesis! -/
theorem tamper_S3_not_class2 : ¬ IsClass2Nilpotent S3 := by
  intro hc2
  have h := hc2 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  cases h

end SabatiniEvenBaerTransfer


/-! ## Palomar Challenge Bridge Theorems -/

namespace PalomarObstructionChain

@[instance_reducible]
private def toSRField {F : Type} (inst : FieldLike F) : SliceRankObstruction.FieldLike F where
  zero := inst.zero
  one := inst.one
  add := inst.add
  neg := inst.neg
  mul := inst.mul
  inv := inst.inv
  add_comm := inst.add_comm
  add_assoc := inst.add_assoc
  zero_add := inst.zero_add
  add_left_neg := inst.add_left_neg
  mul_comm := inst.mul_comm
  mul_assoc := inst.mul_assoc
  one_mul := inst.one_mul
  left_distrib := inst.left_distrib
  mul_inv_cancel := inst.mul_inv_cancel
  zero_ne_one := inst.zero_ne_one

private def toSRGroup {N : Nat} (G : FinAbelianGroup N) : SliceRankObstruction.FinAbelianGroup N where
  posN := G.posN
  z := G.z
  op := G.op
  inv := G.inv
  op_assoc := G.op_assoc
  op_comm := G.op_comm
  z_op := G.z_op
  inv_op := G.inv_op

private theorem smul_bridge {N : Nat} (G : FinAbelianGroup N) (m : Nat) (x : Fin N) :
    (toSRGroup G).smul m x = G.smul m x := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change G.op x ((toSRGroup G).smul k x) = G.op x (G.smul k x)
    rw [ih]

private theorem isKAP_bridge {N k : Nat} (G : FinAbelianGroup N) (x : Fin k → Fin N) :
    (toSRGroup G).IsKAP k x ↔ G.IsKAP k x := by
  constructor <;> rintro ⟨a, d, h⟩ <;> refine ⟨a, d, fun i => ?_⟩
  · have hi := h i; rw [smul_bridge] at hi; exact hi
  · have hi := h i; rw [smul_bridge]; exact hi

private theorem finSum_bridge {F : Type} (inst : FieldLike F) (n : Nat) (f : Fin n → F) :
    @SliceRankObstruction.finSum F (toSRField inst) n f = @finSum F inst n f := by
  rfl

/-- Palomar Solution 1A: Karingula–Lovett maximal slice rank (`≥ N`) for all `k ≥ 4`. -/
theorem solve_karingula_lovett_maximal_slice_rank : Challenge_KaringulaLovett_MaximalSliceRank := by
  intro F inst decF N k R hk G T hsupp hnz D
  letI : SliceRankObstruction.FieldLike F := toSRField inst
  let D' : SliceRankObstruction.SliceDecomp F N k R T := {
    terms := fun t => {
      coord := (D.terms t).coord
      f := (D.terms t).f
      g := (D.terms t).g
      indep := (D.terms t).indep
    }
    eq_sum := fun x => by
      have hx := D.eq_sum x
      rw [← finSum_bridge inst] at hx
      exact hx
  }
  exact SliceRankObstruction.karingula_lovett_slice_rank_maximal hk (toSRGroup G) T
    (fun x hx => (isKAP_bridge G x).mpr (hsupp x hx))
    (fun a d => by
      have h := hnz a d
      have hfun : (fun i : Fin k => (toSRGroup G).op a ((toSRGroup G).smul i.val d)) =
                  (fun i : Fin k => G.op a (G.smul i.val d)) := by
        funext i; exact congrArg (G.op a) (smul_bridge G i.val d)
      rw [hfun]; exact h)
    D'

/-- Palomar Solution 1B: Karingula–Lovett nontrivial `k`-AP slice rank (`≥ N - 1`) for all `k ≥ 4`. -/
theorem solve_karingula_lovett_nontrivial_kap : Challenge_KaringulaLovett_NontrivialKAP := by
  intro F inst decF N k R hk G T hsupp hnz D
  letI : SliceRankObstruction.FieldLike F := toSRField inst
  let D' : SliceRankObstruction.SliceDecomp F N k R T := {
    terms := fun t => {
      coord := (D.terms t).coord
      f := (D.terms t).f
      g := (D.terms t).g
      indep := (D.terms t).indep
    }
    eq_sum := fun x => by
      have hx := D.eq_sum x
      rw [← finSum_bridge inst] at hx
      exact hx
  }
  exact SliceRankObstruction.karingula_lovett_nontrivial_kap_ge_sub_one hk (toSRGroup G) T
    (fun x hx => (isKAP_bridge G x).mpr (hsupp x hx))
    (fun a d hd => by
      have h := hnz a d hd
      have hfun : (fun i : Fin k => (toSRGroup G).op a ((toSRGroup G).smul i.val d)) =
                  (fun i : Fin k => G.op a (G.smul i.val d)) := by
        funext i; exact congrArg (G.op a) (smul_bridge G i.val d)
      rw [hfun]; exact h)
    D'

private theorem complete3AP_bridge {m : Nat} {A : List Nat}
    (h : CsajbokNagyAllMSat.Complete3APFreeMod m A) : Complete3APFreeMod m A :=
  ⟨h.nodup, h.in_range, h.ap3_free, h.complete⟩

/-- Palomar Solution 2A: Csajbók–Nagy universal all-`m` cyclic 3-AP saturation `< 2√m`. -/
theorem solve_csajbok_nagy_all_m_cyclic_3ap_sat : Challenge_CsajbokNagy_AllM_Cyclic3APSat := by
  intro m hm
  obtain ⟨A, hc, hlt⟩ := CsajbokNagyAllMSat.csajbok_nagy_all_m_lt_two_sqrt m hm
  exact ⟨A, complete3AP_bridge hc, hlt⟩

/-- Palomar Solution 2B: Sharp `√m` cyclic 3-AP saturation subsequence at `m = 4^a`. -/
theorem solve_csajbok_nagy_pow4_exact_sqrt : Challenge_CsajbokNagy_Pow4ExactSqrt := by
  intro a ha
  obtain ⟨A, hc, hlen, hsq⟩ := CsajbokNagyAllMSat.cyclic_pow4_exact_sqrt_saturation a ha
  exact ⟨A, complete3AP_bridge hc, hlen, hsq⟩

private def toSBGroup {n : Nat} (G : FinGroup n) : SabatiniEvenBaerTransfer.FinGroup n where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul := G.inv_mul
  mul_inv := G.mul_inv

private def fromSBGroup {n : Nat} (G : SabatiniEvenBaerTransfer.FinGroup n) : FinGroup n where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul := G.inv_mul
  mul_inv := G.mul_inv

private theorem powG_toSB {n : Nat} (G : FinGroup n) (d : Fin n) (j : Nat) :
    SabatiniEvenBaerTransfer.powG (toSBGroup G) d j = powG G d j := by
  induction j with
  | zero => rfl
  | succ m ih =>
    change G.mul (SabatiniEvenBaerTransfer.powG (toSBGroup G) d m) d = G.mul (powG G d m) d
    rw [ih]

private theorem powG_fromSB {n : Nat} (G : SabatiniEvenBaerTransfer.FinGroup n) (d : Fin n) (j : Nat) :
    powG (fromSBGroup G) d j = SabatiniEvenBaerTransfer.powG G d j := by
  induction j with
  | zero => rfl
  | succ m ih =>
    change G.mul (powG (fromSBGroup G) d m) d = G.mul (SabatiniEvenBaerTransfer.powG G d m) d
    rw [ih]

private theorem hasKAP_toSB {n : Nat} (G : FinGroup n) (k : Nat) (S : Fin n → Bool) :
    SabatiniEvenBaerTransfer.HasKAP (toSBGroup G) k S ↔ HasKAP G k S := by
  constructor <;> rintro ⟨a, d, h1, h2⟩ <;> refine ⟨a, d, ?_, ?_⟩
  · intro i j hij hjk; have h := h1 i j hij hjk; rw [powG_toSB, powG_toSB] at h; exact h
  · intro j hj; have h := h2 j hj; rw [powG_toSB] at h; exact h
  · intro i j hij hjk; have h := h1 i j hij hjk; rw [powG_toSB, powG_toSB]; exact h
  · intro j hj; have h := h2 j hj; rw [powG_toSB]; exact h

private theorem hasKAP_fromSB {n : Nat} (G : SabatiniEvenBaerTransfer.FinGroup n) (k : Nat) (S : Fin n → Bool) :
    HasKAP (fromSBGroup G) k S ↔ SabatiniEvenBaerTransfer.HasKAP G k S := by
  constructor <;> rintro ⟨a, d, h1, h2⟩ <;> refine ⟨a, d, ?_, ?_⟩
  · intro i j hij hjk; have h := h1 i j hij hjk; rw [powG_fromSB, powG_fromSB] at h; exact h
  · intro j hj; have h := h2 j hj; rw [powG_fromSB] at h; exact h
  · intro i j hij hjk; have h := h1 i j hij hjk; rw [powG_fromSB, powG_fromSB]; exact h
  · intro j hj; have h := h2 j hj; rw [powG_fromSB]; exact h

private theorem isClass2_toSB {n : Nat} (G : FinGroup n) (h : IsClass2Nilpotent G) :
    SabatiniEvenBaerTransfer.IsClass2Nilpotent (toSBGroup G) := h

private theorem h0List_toSB {n : Nat} (G : FinGroup n) :
    SabatiniEvenBaerTransfer.h0List (toSBGroup G) = h0List G := rfl

/-- Palomar Solution 3A: Sabatini even- and odd-order class-2 nilpotent Baer density transfer. -/
theorem solve_sabatini_class2_baer_transfer : Challenge_Sabatini_Class2BaerTransfer := by
  intro n G hc2
  let Gs := toSBGroup G
  have hc2s : SabatiniEvenBaerTransfer.IsClass2Nilpotent Gs := isClass2_toSB G hc2
  let Hab := SabatiniEvenBaerTransfer.sabatiniBaerAbelian Gs hc2s
  refine ⟨fromSBGroup Hab, SabatiniEvenBaerTransfer.sabatiniBaerAbelian_isAbelian Gs hc2s, ?_⟩
  intro k M hAb S hfree
  have hAbs : SabatiniEvenBaerTransfer.KAPUpperBound Hab k M := fun T hTf =>
    hAb T (fun h => hTf ((hasKAP_fromSB Hab k T).mp h))
  have hfrees : SabatiniEvenBaerTransfer.KAPFree Gs k S := fun h =>
    hfree ((hasKAP_toSB G k S).mp h)
  exact SabatiniEvenBaerTransfer.sabatini_class2_abelian_density_transfer Gs hc2s k M hAbs S hfrees

/-- Palomar Solution 3B: Zero-loss odd-order / full-square-root class-2 Baer abelianization. -/
theorem solve_sabatini_odd_class2_exact_max : Challenge_Sabatini_OddClass2ExactMax := by
  intro n G hc2 hsq
  let Gs := toSBGroup G
  have hc2s : SabatiniEvenBaerTransfer.IsClass2Nilpotent Gs := isClass2_toSB G hc2
  let A := SabatiniEvenBaerTransfer.baerAbelianFull Gs hc2s hsq
  refine ⟨fromSBGroup A, SabatiniEvenBaerTransfer.baerAbelianFull_isAbelian Gs hc2s hsq, ?_⟩
  intro k S
  rw [← hasKAP_toSB G k S, hasKAP_fromSB A k S]
  exact SabatiniEvenBaerTransfer.odd_class2_full_baer_hasKAP_iff Gs hc2s hsq k S

end PalomarObstructionChain
