-- SPDX-License-Identifier: Apache-2.0
import UniformDoublingK.Defs

/-!
# Core Theory: Binary-Tree Cantor Packing & All-k Uniform Interval Doubling

Zero-Mathlib Lean 4.35.0 proofs of:
- First-principles properties of `r k N` (`r_spec`, `r_le_of_valid`, `r_le_self`, `r_eq_self_of_lt`,
  `r_lt_self_of_ge`, `r_mono`, `r_subadd`) directly from `ValidSet` (no axioms!).
- General two-block and multi-block `k`-AP separation (`two_block_sep`, `two_block_sep_W`,
  `multi_block_uniform`).
- Exact integer Binary-Tree Cantor Packing (`cantor_tree_packing`) with zero rounding loss.
- Theorems 1–5 of `PalomarChallenge.lean`.
-/

namespace UniformDoublingK.Core

open UniformDoublingK.Palomar

/-! ## 1. Auxiliary list-cardinality & `maxUpTo` lemmas -/

private theorem nodup_filter {α : Type} {xs : List α} (p : α → Bool) (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hnot, hnd⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ih hnd
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnot (List.mem_filter.mp hm).1, ih hnd⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hnot, hnd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx y hy => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)) hnd⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have hba : b = a := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
    exact hnot (hba ▸ hb)

private theorem nodup_append {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    have ⟨hnot, hnd⟩ := List.nodup_cons.mp hx
    rw [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih hnd (fun b hb => hdisj b (List.Mem.tail _ hb))⟩
    intro hm
    rcases List.mem_append.mp hm with hr | hy'
    · exact hnot hr
    · exact hdisj a (List.Mem.head _) hy'

private theorem nodup_length_le_of_subset {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a (List.Mem.head _)
    have hsub' : ∀ x ∈ rest, x ∈ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.Mem.tail _ hx))
    have hlen : rest.length ≤ (ys.erase a).length := ih hnd' hsub'
    have herase : (ys.erase a).length + 1 = ys.length := by
      have h := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_length_le_bound {N : Nat} {A : List Nat}
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < N) : A.length ≤ N := by
  have h := nodup_length_le_of_subset hnd (ys := List.range N)
    (fun x hx => List.mem_range.mpr (hlt x hx))
  rw [List.length_range] at h
  exact h

private theorem maxUpTo_spec (P : Nat → Prop) (n : Nat) (h0 : P 0) : P (maxUpTo P n) := by
  induction n with
  | zero => exact h0
  | succ m ih =>
    unfold maxUpTo
    split
    · assumption
    · exact ih

private theorem le_maxUpTo (P : Nat → Prop) (n m : Nat) (hmn : m ≤ n) (hm : P m) :
    m ≤ maxUpTo P n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold maxUpTo
    split
    · omega
    · next hnot =>
      have hlt : m ≤ k := by
        by_cases heq : m = k + 1
        · exact absurd (heq ▸ hm) hnot
        · omega
      exact ih hlt

private theorem maxUpTo_le (P : Nat → Prop) (n : Nat) : maxUpTo P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold maxUpTo
    split
    · exact Nat.le_refl _
    · omega

/-! ## 2. First-principles properties of `r k N` -/

theorem valid_nil (k N : Nat) (hk : 1 ≤ k) : ValidSet k N [] :=
  ⟨List.nodup_nil, (fun _ hm => nomatch hm), (fun _ _ _ hmem => nomatch (hmem 0 (by omega)))⟩

theorem r_spec (k N : Nat) (hk : 1 ≤ k) : ∃ A : List Nat, ValidSet k N A ∧ A.length = r k N :=
  maxUpTo_spec (fun m => ∃ A : List Nat, ValidSet k N A ∧ A.length = m) N ⟨[], valid_nil k N hk, rfl⟩

theorem r_le_of_valid {k N : Nat} {A : List Nat} (hA : ValidSet k N A) : A.length ≤ r k N :=
  le_maxUpTo (fun m => ∃ A : List Nat, ValidSet k N A ∧ A.length = m) N A.length
    (nodup_length_le_bound hA.1 hA.2.1) ⟨A, hA, rfl⟩

theorem r_le_self (k N : Nat) : r k N ≤ N :=
  maxUpTo_le (fun m => ∃ A : List Nat, ValidSet k N A ∧ A.length = m) N

theorem r_zero (k : Nat) : r k 0 = 0 := rfl

theorem r_eq_self_of_lt {k N : Nat} (hNk : N < k) : r k N = N := by
  have hle : r k N ≤ N := r_le_self k N
  have hge : N ≤ r k N := by
    have hvalid : ValidSet k N (List.range N) := by
      refine ⟨List.nodup_range, fun x hx => List.mem_range.mp hx, fun a d hd hmem => ?_⟩
      have hlast := List.mem_range.mp (hmem (k - 1) (by omega))
      have hmul : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
      omega
    have h := r_le_of_valid hvalid
    rw [List.length_range] at h
    exact h
  omega

theorem r_lt_self_of_ge {k N : Nat} (hk : 3 ≤ k) (hkN : k ≤ N) : r k N ≤ N - 1 := by
  obtain ⟨A, hA, hlen⟩ := r_spec k N (by omega)
  have hle : A.length ≤ N := nodup_length_le_bound hA.1 hA.2.1
  by_cases heq : A.length = N
  · exfalso
    have hmem_all : ∀ x < N, x ∈ A := by
      intro x hx
      by_cases hmx : x ∈ A
      · exact hmx
      · exfalso
        have hsub : ∀ y ∈ A, y ∈ (List.range N).erase x := by
          intro y hy
          have hyx : y ≠ x := fun h => hmx (h ▸ hy)
          exact (List.mem_erase_of_ne hyx).mpr (List.mem_range.mpr (hA.2.1 y hy))
        have hlt := nodup_length_le_of_subset hA.1 hsub
        have her : ((List.range N).erase x).length + 1 = (List.range N).length := by
          have hm : x ∈ List.range N := List.mem_range.mpr hx
          have h1 := List.length_erase_of_mem hm
          have h2 : 0 < (List.range N).length := List.length_pos_of_mem hm
          omega
        rw [List.length_range] at her
        omega
    exact hA.2.2 0 1 (by omega) (fun i hi => by simpa using hmem_all i (by omega))
  · omega

theorem r_mono {k M N : Nat} (hk : 1 ≤ k) (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨A, hA, hlen⟩ := r_spec k M hk
  rw [← hlen]
  exact r_le_of_valid ⟨hA.1, fun x hx => Nat.lt_of_lt_of_le (hA.2.1 x hx) hMN, hA.2.2⟩

theorem r_subadd {k M N : Nat} (hk : 1 ≤ k) : r k (M + N) ≤ r k M + r k N := by
  obtain ⟨A, hA, hlen⟩ := r_spec k (M + N) hk
  let A1 := A.filter (fun x => decide (x < M))
  let A2 := (A.filter (fun x => decide (M ≤ x))).map (fun x => x - M)
  have hV1 : ValidSet k M A1 := by
    refine ⟨nodup_filter _ hA.1, fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2,
      fun a d hd hmem => hA.2.2 a d hd fun i hi => (List.mem_filter.mp (hmem i hi)).1⟩
  have hV2 : ValidSet k N A2 := by
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_of_inj
      · intro x hx y hy hxy
        have hx' := of_decide_eq_true (List.mem_filter.mp hx).2
        have hy' := of_decide_eq_true (List.mem_filter.mp hy).2
        omega
      · exact nodup_filter _ hA.1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hxA := (List.mem_filter.mp hx).1
      have hxge := of_decide_eq_true (List.mem_filter.mp hx).2
      have hxlt := hA.2.1 x hxA
      omega
    · intro a d hd hmem
      apply hA.2.2 (a + M) d hd
      intro i hi
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (hmem i hi)
      have hxA := (List.mem_filter.mp hx).1
      have hxge := of_decide_eq_true (List.mem_filter.mp hx).2
      have : x = a + M + i * d := by omega
      exact this ▸ hxA
  have hsum_len : A.length = A1.length + A2.length := by
    have hmap : A2.length = (A.filter (fun x => decide (M ≤ x))).length := List.length_map _
    rw [hmap]
    have hsplit : ∀ xs : List Nat,
        xs.length = (xs.filter (fun x => decide (x < M))).length +
                    (xs.filter (fun x => decide (M ≤ x))).length := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.length_cons, List.filter_cons]
        by_cases hlt : x < M
        · have hge : ¬(M ≤ x) := by omega
          simp [hlt, hge, ih]; omega
        · have hge : M ≤ x := by omega
          simp [hlt, hge, ih]; omega
    exact hsplit A
  have h1 := r_le_of_valid hV1
  have h2 := r_le_of_valid hV2
  omega

theorem r_k_mono {k1 k2 N : Nat} (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) : r k1 N ≤ r k2 N := by
  obtain ⟨A, hA, hlen⟩ := r_spec k1 N hk1
  rw [← hlen]
  exact r_le_of_valid ⟨hA.1, hA.2.1, fun a d hd hmem =>
    hA.2.2 a d hd fun i hi => hmem i (Nat.lt_of_lt_of_le hi hk)⟩

/-! ## 3. Core Separation Lemmas (Two-Block & Multi-Block) -/

/-- Find the index where a sequence crosses a threshold `B` if its first term `< B`
and its last term `≥ B`. -/
private theorem exists_crossing {k : Nat} (f : Nat → Nat) (B : Nat)
    (h0 : f 0 < B) (hlast : B ≤ f (k - 1)) (hk : 2 ≤ k) :
    ∃ t : Nat, t + 1 < k ∧ f t < B ∧ B ≤ f (t + 1) := by
  have hgo : ∀ n : Nat, n < k → B ≤ f n → ∃ t : Nat, t + 1 ≤ n ∧ f t < B ∧ B ≤ f (t + 1) := by
    intro n
    induction n with
    | zero => intro _ hB; omega
    | succ m ih =>
      intro hmk hBm
      by_cases hmB : f m < B
      · exact ⟨m, Nat.le_refl _, hmB, hBm⟩
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) (by omega)
        exact ⟨t, by omega, ht2, ht3⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := hgo (k - 1) (by omega) hlast
  exact ⟨t, by omega, ht2, ht3⟩

/-- **Fundamental Two-Block `k`-AP Separation Lemma:**
If `a + b + g ≤ (k - 1) * (g + 1)`, then placing an extremizer of length `a` on `[0, a)`
and an extremizer of length `b` on `[a + g, a + g + b)` creates zero cross-gap `k`-APs,
yielding `r_k(a) + r_k(b) ≤ r_k(a + b + g)`. -/
theorem two_block_sep {k a b g : Nat} (hk : 3 ≤ k)
    (hsep : a + b + g ≤ (k - 1) * (g + 1)) :
    r k a + r k b ≤ r k (a + b + g) := by
  obtain ⟨A, hA, hlenA⟩ := r_spec k a (by omega)
  obtain ⟨B, hB, hlenB⟩ := r_spec k b (by omega)
  let B' := B.map (fun x => x + a + g)
  let U := A ++ B'
  have hV : ValidSet k (a + b + g) U := by
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_append hA.1
      · exact nodup_map_of_inj (fun x _ y _ hxy => by omega) hB.1
      · intro x hx hm
        obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
        have hxlt := hA.2.1 x hx
        omega
    · intro x hx
      rcases List.mem_append.mp hx with hxA | hxB
      · have := hA.2.1 x hxA; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hxB
        have := hB.2.1 y hy; omega
    · intro s d hd hmem
      have hterm_mem : ∀ i < k, (s + i * d ∈ A ∧ s + i * d < a) ∨
          (∃ y ∈ B, s + i * d = y + a + g ∧ a + g ≤ s + i * d) := by
        intro i hi
        rcases List.mem_append.mp (hmem i hi) with h1 | h2
        · exact Or.inl ⟨h1, hA.2.1 _ h1⟩
        · obtain ⟨y, hy, heq⟩ := List.mem_map.mp h2
          exact Or.inr ⟨y, hy, heq.symm, by omega⟩
      by_cases hallA : s + (k - 1) * d < a
      · apply hA.2.2 s d hd
        intro i hi
        rcases hterm_mem i hi with ⟨h1, _⟩ | ⟨_, _, _, hge⟩
        · exact h1
        · have hle : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
      · by_cases hallB : a + g ≤ s
        · apply hB.2.2 (s - (a + g)) d hd
          intro i hi
          rcases hterm_mem i hi with ⟨_, hlt⟩ | ⟨y, hy, heq, _⟩
          · omega
          · have : y = s - (a + g) + i * d := by omega
            exact this ▸ hy
        · -- s < a + g and a <= s + (k-1)*d: since no points lie in [a, a+g), s < a and a+g <= s+(k-1)*d!
          have hs_lt : s < a := by
            rcases hterm_mem 0 (by omega) with ⟨_, hlt⟩ | ⟨_, _, _, hge⟩
            · simpa using hlt
            · simp at hge; omega
          have hlast_ge : a + g ≤ s + (k - 1) * d := by
            rcases hterm_mem (k - 1) (by omega) with ⟨_, hlt⟩ | ⟨_, _, _, hge⟩
            · omega
            · exact hge
          obtain ⟨t, ht_lt, hft, hft1⟩ :=
            exists_crossing (k := k) (fun i => s + i * d) a (by simpa using hs_lt) (by omega) (by omega)
          have hft1_ge : a + g ≤ s + (t + 1) * d := by
            rcases hterm_mem (t + 1) ht_lt with ⟨_, hlt⟩ | ⟨_, _, _, hge⟩
            · omega
            · exact hge
          have hd_ge : g + 1 ≤ d := by
            have hstep : s + (t + 1) * d = s + t * d + d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            omega
          have hspan : (k - 1) * (g + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd_ge
          have hlast_lt : s + (k - 1) * d < a + b + g := by
            rcases hterm_mem (k - 1) (by omega) with ⟨_, hlt⟩ | ⟨y, hy, heq, _⟩
            · omega
            · have := hB.2.1 y hy; omega
          omega
  have hle := r_le_of_valid hV
  have hlenU : U.length = r k a + r k b := by
    simp only [U, B', List.length_append, List.length_map, hlenA, hlenB]
  omega

/-- Two-block separation stated directly in terms of total width `W`:
holds whenever `a + b ≤ W` and `(k - 1) * (a + b) ≤ (k - 2) * W + (k - 1)`. -/
theorem two_block_sep_W {k a b W : Nat} (hk : 3 ≤ k)
    (habW : a + b ≤ W) (hcond : (k - 1) * (a + b) ≤ (k - 2) * W + (k - 1)) :
    r k a + r k b ≤ r k W := by
  let g := W - (a + b)
  have hW : a + b + g = W := by omega
  have hsep : a + b + g ≤ (k - 1) * (g + 1) := by
    have hmul : (k - 1) * (g + 1) + (k - 1) * (a + b) = (k - 1) * (W + 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    have hmul2 : (k - 1) * (W + 1) = (k - 2) * W + W + (k - 1) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  rw [← hW]
  exact two_block_sep hk hsep

/-- **Uniform Multi-Block Separation:**
For `c` blocks of length `a` plus `1` block of length `b` separated by `c` gaps of size `g`,
whenever the total width `W = c * a + b + c * g ≤ (k - 1) * (g + 1)`, we have
`c * r_k(a) + r_k(b) ≤ r_k(c * a + b + c * g)`. -/
theorem multi_block_uniform {k c a b g : Nat} (hk : 3 ≤ k)
    (hsep : c * a + b + c * g ≤ (k - 1) * (g + 1)) :
    c * r k a + r k b ≤ r k (c * a + b + c * g) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hsub : c * a + b + c * g ≤ (k - 1) * (g + 1) := by
      have h1 : (c + 1) * a = c * a + a := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (c + 1) * g = c * g + g := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hih := ih hsub
    have hstep : r k a + r k (c * a + b + c * g) ≤ r k (a + (c * a + b + c * g) + g) := by
      apply two_block_sep hk
      have h1 : (c + 1) * a = c * a + a := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (c + 1) * g = c * g + g := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have heq : a + (c * a + b + c * g) + g = (c + 1) * a + b + (c + 1) * g := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]; omega
    rw [heq] at hstep
    have hmul : (c + 1) * r k a = c * r k a + r k a := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## 4. Exact Integer Binary-Tree Cantor Packing (Zero Rounding Loss!) -/

/-- Exact integer gap needed to combine two separated subtrees of spans `L` and `R`:
`G = max(0, ⌈(L + R - (k - 1)) / (k - 2)⌉) = ((L + R) - 2) / (k - 2)` (when `L + R ≥ 2`, else `0`).
Miracle property: `(k - 2) * G ≤ L + R` AND `L + R + G ≤ (k - 1) * (G + 1)` ALWAYS! -/
def treeGap (k s : Nat) : Nat :=
  if s ≤ k - 1 then 0 else (s - 2) / (k - 2)

private theorem treeGap_sep {k s : Nat} (hk : 4 ≤ k) :
    s + treeGap k s ≤ (k - 1) * (treeGap k s + 1) := by
  unfold treeGap
  split
  · omega
  · next hgt =>
    have hdiv := Nat.div_add_mod (s - 2) (k - 2)
    have hmod := Nat.mod_lt (s - 2) (show 0 < k - 2 by omega)
    have hmul : (k - 1) * ((s - 2) / (k - 2) + 1) = (k - 2) * ((s - 2) / (k - 2)) + (s - 2) / (k - 2) + (k - 1) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

private theorem treeGap_le_linear {k s : Nat} (_hk : 4 ≤ k) :
    (k - 2) * treeGap k s ≤ s := by
  unfold treeGap
  split
  · simp
  · have h := Nat.mul_div_le (s - 2) (k - 2)
    omega

/-- **Exact Integer Binary-Tree Cantor Packing Theorem:**
For every `k ≥ 4`, tree depth `d`, block width `g`, and leaf count `m` with `1 ≤ m ≤ 2^d`,
there exists an integer total span `W` such that:
1. `m * r_k(g) ≤ r_k(W)`, and
2. `(k - 2)^d * W ≤ m * (k - 1)^d * g` (ZERO rounding loss relative to continuous Cantor scaling!). -/
theorem cantor_tree_packing (k d g m : Nat) (hk : 4 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ d) :
    ∃ W : Nat, m * r k g ≤ r k W ∧ (k - 2) ^ d * W ≤ m * (k - 1) ^ d * g := by
  induction d generalizing m with
  | zero =>
    have hm_eq : m = 1 := by simp at hm2; omega
    subst hm_eq
    refine ⟨g, by simp, by simp⟩
  | succ d ih =>
    by_cases hle : m ≤ 2 ^ d
    · obtain ⟨W, hW1, hW2⟩ := ih m hm1 hle
      refine ⟨W, hW1, ?_⟩
      have h1 : (k - 2) ^ (d + 1) * W = (k - 2) * ((k - 2) ^ d * W) := by
        rw [Nat.pow_succ, Nat.mul_comm ((k - 2) ^ d), Nat.mul_assoc]
      have h2 : m * (k - 1) ^ (d + 1) * g = (k - 1) * (m * (k - 1) ^ d * g) := by
        calc m * (k - 1) ^ (d + 1) * g
            = m * ((k - 1) ^ d * (k - 1)) * g := by rw [Nat.pow_succ]
          _ = (k - 1) * (m * (k - 1) ^ d) * g := by
                rw [Nat.mul_comm ((k - 1) ^ d) (k - 1), Nat.mul_left_comm m (k - 1) ((k - 1) ^ d)]
          _ = (k - 1) * (m * (k - 1) ^ d * g) := Nat.mul_assoc _ _ _
      rw [h1, h2]
      exact Nat.le_trans (Nat.mul_le_mul_left (k - 2) hW2) (Nat.mul_le_mul_right _ (by omega))
    · let a := m / 2
      let b := m - a
      have ha1 : 1 ≤ a := by
        have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        omega
      have ha2 : a ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        omega
      have hb1 : 1 ≤ b := by omega
      have hb2 : b ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
        omega
      obtain ⟨Wa, hWa1, hWa2⟩ := ih a ha1 ha2
      obtain ⟨Wb, hWb1, hWb2⟩ := ih b hb1 hb2
      let s := Wa + Wb
      let gap := treeGap k s
      let W := s + gap
      have hW_pack : m * r k g ≤ r k W := by
        have hsep : Wa + Wb + gap ≤ (k - 1) * (gap + 1) := treeGap_sep hk
        have h2 := two_block_sep (k := k) (a := Wa) (b := Wb) (g := gap) (by omega) hsep
        have hsum : (a + b) * r k g = a * r k g + b * r k g := Nat.add_mul a b (r k g)
        have hab : a + b = m := by omega
        rw [hab] at hsum
        have : W = Wa + Wb + gap := rfl
        rw [this]; omega
      have hW_span : (k - 2) ^ (d + 1) * W ≤ m * (k - 1) ^ (d + 1) * g := by
        have hgap_lin : (k - 2) * W ≤ (k - 1) * s := by
          have hg : (k - 2) * gap ≤ s := treeGap_le_linear (k := k) (s := s) hk
          have h1 : (k - 2) * W = (k - 2) * s + (k - 2) * gap := Nat.mul_add (k - 2) s gap
          have h2 : (k - 1) * s = (k - 2) * s + s := by
            have : k - 1 = (k - 2) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
        have hs_span : (k - 2) ^ d * s ≤ m * (k - 1) ^ d * g := by
          have h1 : (k - 2) ^ d * (Wa + Wb) = (k - 2) ^ d * Wa + (k - 2) ^ d * Wb := Nat.mul_add _ _ _
          have h2 : m * (k - 1) ^ d * g = a * (k - 1) ^ d * g + b * (k - 1) ^ d * g := by
            have hab : m = a + b := by omega
            rw [hab, Nat.add_mul, Nat.add_mul]
          dsimp only [s]; omega
        calc (k - 2) ^ (d + 1) * W
            = (k - 2) ^ d * ((k - 2) * W) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ (k - 2) ^ d * ((k - 1) * s) := Nat.mul_le_mul_left _ hgap_lin
          _ = (k - 1) * ((k - 2) ^ d * s) := by rw [Nat.mul_left_comm]
          _ ≤ (k - 1) * (m * (k - 1) ^ d * g) := Nat.mul_le_mul_left _ hs_span
          _ = m * (k - 1) ^ (d + 1) * g := by
                rw [← Nat.mul_assoc (k - 1) (m * (k - 1) ^ d) g,
                    Nat.mul_left_comm (k - 1) m ((k - 1) ^ d),
                    Nat.mul_comm (k - 1) ((k - 1) ^ d), ← Nat.pow_succ]
      exact ⟨W, hW_pack, hW_span⟩

/-! ## 5. Main Theorems 1–5 -/

/-- **Theorem 2 (General Multiplier `M ≥ 2` Binary-Tree Cantor Packing):** -/
theorem all_k_general_multiplier_cantor_proof (M k d m N : Nat)
    (hM : 2 ≤ M) (hk : M + 2 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ d)
    (hpack : M * m * (k - 1) ^ d ≤ (k - 1 - M) * (k - 2) ^ d)
    (hN : 1 ≤ N) :
    (m * M + 1) * r k N ≤ (m + 1) * r k (M * N) := by
  have hk4 : 4 ≤ k := by omega
  let g := (M * N - 1) / (k - 1)
  have hMN_pos : 1 ≤ M * N := Nat.mul_pos (by omega) hN
  have hgap_sep : M * N ≤ (k - 1) * (g + 1) := by
    have hdiv : (k - 1) * g + (M * N - 1) % (k - 1) = M * N - 1 := Nat.div_add_mod (M * N - 1) (k - 1)
    have hmod := Nat.mod_lt (M * N - 1) (show 0 < k - 1 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hg_lt : (k - 1) * g ≤ M * N - 1 := Nat.mul_div_le (M * N - 1) (k - 1)
  have hg_le_N : g ≤ N := by
    have h1 : (k - 1) * g < M * N := by omega
    have h2 : M * N < (k - 1) * N + 1 := by
      have : M ≤ k - 1 := by omega
      have := Nat.mul_le_mul_right N this
      omega
    have h3 : (k - 1) * g < (k - 1) * N := by
      have : M * N ≤ (k - 1) * N := Nat.mul_le_mul_right N (by omega)
      omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h3)
  -- Inequality (1): (M - 1) blocks of size (N - g) + 1 block of size N with (M - 1) gaps of size g fit in M * N!
  have h1_pack : (M - 1) * r k (N - g) + r k N ≤ r k (M * N) := by
    have hwidth : (M - 1) * (N - g) + N + (M - 1) * g = M * N := by
      have h1 : (M - 1) * (N - g) + (M - 1) * g = (M - 1) * N := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (M - 1) * N + N = M * N := by
        calc (M - 1) * N + N = (M - 1) * N + 1 * N := by rw [Nat.one_mul]
          _ = (M - 1 + 1) * N := by rw [← Nat.add_mul]
          _ = M * N := by congr 1; omega
      omega
    have hmb := multi_block_uniform (k := k) (c := M - 1) (a := N - g) (b := N) (g := g) (by omega)
      (by rw [hwidth]; exact hgap_sep)
    rw [hwidth] at hmb
    exact hmb
  have hsub : r k N ≤ r k (N - g) + r k g := by
    have h := r_subadd (k := k) (M := N - g) (N := g) (by omega)
    have : N - g + g = N := by omega
    rw [this] at h; exact h
  have hIneq1 : M * r k N ≤ r k (M * N) + (M - 1) * r k g := by
    have hmul : (M - 1) * r k N ≤ (M - 1) * r k (N - g) + (M - 1) * r k g := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (M - 1) hsub
    have hMsplit : M * r k N = (M - 1) * r k N + r k N := by
      calc M * r k N = (M - 1 + 1) * r k N := by congr 1; omega
        _ = (M - 1) * r k N + 1 * r k N := Nat.add_mul _ _ _
        _ = (M - 1) * r k N + r k N := by rw [Nat.one_mul]
    omega
  -- Inequality (2): Pack m copies of g inside EACH of the (M - 1) blocks of size (N - g)!
  obtain ⟨W, hW_pack, hW_span⟩ := cantor_tree_packing k d g m hk4 hm1 hm2
  have hW_le_Ng : W ≤ N - g := by
    have hpow_pos : 0 < (k - 2) ^ d := Nat.pow_pos (by omega)
    have hstep1 : M * ((k - 2) ^ d * W) ≤ M * (m * (k - 1) ^ d * g) := Nat.mul_le_mul_left M hW_span
    have hstep2 : M * (m * (k - 1) ^ d * g) = (M * m * (k - 1) ^ d) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
    have hstep3 : (M * m * (k - 1) ^ d) * g ≤ ((k - 1 - M) * (k - 2) ^ d) * g :=
      Nat.mul_le_mul_right g hpack
    have hstep4 : (k - 1 - M) * g ≤ M * (N - g) := by
      have h1 : (k - 1 - M) * g + M * g = (k - 1) * g := by
        rw [← Nat.add_mul]; congr 1; omega
      have h2 : M * (N - g) + M * g = M * N := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hstep5 : ((k - 1 - M) * (k - 2) ^ d) * g ≤ (k - 2) ^ d * (M * (N - g)) := by
      have heq : ((k - 1 - M) * (k - 2) ^ d) * g = (k - 2) ^ d * ((k - 1 - M) * g) := by
        rw [Nat.mul_comm (k - 1 - M), Nat.mul_assoc]
      rw [heq]
      exact Nat.mul_le_mul_left _ hstep4
    have hcomb : (k - 2) ^ d * (M * W) ≤ (k - 2) ^ d * (M * (N - g)) := by
      have hL : (k - 2) ^ d * (M * W) = M * ((k - 2) ^ d * W) := by rw [Nat.mul_left_comm]
      rw [hL]
      exact Nat.le_trans hstep1 (by rw [hstep2]; exact Nat.le_trans hstep3 hstep5)
    have hMW : M * W ≤ M * (N - g) := Nat.le_of_mul_le_mul_left hcomb hpow_pos
    exact Nat.le_of_mul_le_mul_left hMW (by omega)
  have hm_le_rNg : m * r k g ≤ r k (N - g) :=
    Nat.le_trans hW_pack (r_mono (by omega) hW_le_Ng)
  have hIneq2 : (M - 1) * (m * r k g) + r k N ≤ r k (M * N) := by
    have := Nat.mul_le_mul_left (M - 1) hm_le_rNg
    omega
  -- Eliminate (M - 1) * r k g between hIneq1 and hIneq2:
  have hI1m : m * (M * r k N) ≤ m * r k (M * N) + m * ((M - 1) * r k g) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hIneq1
  have hcomm : m * ((M - 1) * r k g) = (M - 1) * (m * r k g) := by rw [Nat.mul_left_comm]
  have hL : (m * M + 1) * r k N = m * (M * r k N) + r k N := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hR : (m + 1) * r k (M * N) = m * r k (M * N) + r k (M * N) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [hL, hR]; rw [hcomm] at hI1m; omega

/-- **Theorem 1 (All-`k`, All-`N` Binary-Tree Cantor Packing Doubling):** -/
theorem all_k_cantor_doubling_proof (k d m N : Nat)
    (hk : 4 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ d)
    (hpack : 2 * m * (k - 1) ^ d ≤ (k - 3) * (k - 2) ^ d)
    (hN : 1 ≤ N) :
    (2 * m + 1) * r k N ≤ (m + 1) * r k (2 * N) := by
  have h := all_k_general_multiplier_cantor_proof 2 k d m N (by omega) (by omega) hm1 hm2
    (by
      have hk3 : k - 1 - 2 = k - 3 := by omega
      rw [hk3]
      exact hpack) hN
  have : m * 2 = 2 * m := Nat.mul_comm m 2
  rw [this] at h; exact h

/-- **Theorem 3 (Matching Universal Upper Ceiling for Every Multiplier `M ≥ 2`):** -/
theorem universal_ceiling_all_M_proof (M k : Nat) (hM : 2 ≤ M) (hk : M + 1 ≤ k) :
    let N0 := (k + M - 1) / M
    1 ≤ N0 ∧ N0 * r k (M * N0) ≤ (M * N0 - 1) * r k N0 := by
  dsimp only
  let N0 := (k + M - 1) / M
  have hdiv : M * N0 + (k + M - 1) % M = k + M - 1 := Nat.div_add_mod (k + M - 1) M
  have hmod : (k + M - 1) % M < M := Nat.mod_lt (k + M - 1) (show 0 < M by omega)
  have hN0_ge1 : 1 ≤ N0 := by
    have : M ≤ k + M - 1 := by omega
    have h := Nat.div_le_div_right (c := M) this
    rw [Nat.div_self (by omega)] at h
    exact h
  have hN0_lt_k : N0 < k := by
    have hMN : M * N0 ≤ k + M - 1 := by omega
    have h2 : 2 * N0 ≤ M * N0 := Nat.mul_le_mul_right N0 hM
    omega
  have hMN0_ge_k : k ≤ M * N0 := by omega
  have hrN0 : r k N0 = N0 := r_eq_self_of_lt hN0_lt_k
  have hrMN0 : r k (M * N0) ≤ M * N0 - 1 := r_lt_self_of_ge (by omega) hMN0_ge_k
  refine ⟨hN0_ge1, ?_⟩
  rw [hrN0]
  have h1 := Nat.mul_le_mul_left N0 hrMN0
  rw [Nat.mul_comm N0 (M * N0 - 1)] at h1
  exact h1

/-- Integer Bernoulli inequality: for `k ≥ 3` and `d ≤ k - 1`,
`(k - 1)^d * (k - 1 - d) ≤ (k - 2)^d * (k - 1)`. -/
theorem bernoulli_nat (k d : Nat) (hk : 3 ≤ k) (hd : d ≤ k - 1) :
    (k - 1) ^ d * (k - 1 - d) ≤ (k - 2) ^ d * (k - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hih := ih (by omega)
    have hstep1 : (k - 1) * (k - 1 - (d + 1)) ≤ (k - 2) * (k - 1 - d) := by
      have h1 : (k - 1) * (k - 1 - (d + 1)) + (k - 1) = (k - 1) * (k - 1 - d) := by
        calc (k - 1) * (k - 1 - (d + 1)) + (k - 1)
            = (k - 1) * (k - 1 - (d + 1)) + (k - 1) * 1 := by rw [Nat.mul_one]
          _ = (k - 1) * (k - 1 - (d + 1) + 1) := by rw [← Nat.mul_add]
          _ = (k - 1) * (k - 1 - d) := by congr 1; omega
      have h2 : (k - 1) * (k - 1 - d) = (k - 2) * (k - 1 - d) + (k - 1 - d) := by
        calc (k - 1) * (k - 1 - d)
            = (k - 2 + 1) * (k - 1 - d) := by congr 1; omega
          _ = (k - 2) * (k - 1 - d) + 1 * (k - 1 - d) := Nat.add_mul _ _ _
          _ = (k - 2) * (k - 1 - d) + (k - 1 - d) := by rw [Nat.one_mul]
      omega
    calc (k - 1) ^ (d + 1) * (k - 1 - (d + 1))
        = (k - 1) ^ d * ((k - 1) * (k - 1 - (d + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (k - 1) ^ d * ((k - 2) * (k - 1 - d)) := Nat.mul_le_mul_left _ hstep1
      _ = (k - 2) * ((k - 1) ^ d * (k - 1 - d)) := by rw [Nat.mul_left_comm]
      _ ≤ (k - 2) * ((k - 2) ^ d * (k - 1)) := Nat.mul_le_mul_left _ hih
      _ = (k - 2) ^ (d + 1) * (k - 1) := by
            rw [Nat.pow_succ, Nat.mul_comm ((k - 2) ^ d) (k - 2), Nat.mul_assoc]

theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [bitLen]
    | succ m =>
      unfold bitLen
      have hhalf : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
      have hih := ih ((m + 1) / 2) hhalf
      rw [Nat.pow_add, Nat.pow_one]
      omega

theorem bitLen_le_half_add_one (n : Nat) (hn : 4 ≤ n) : bitLen n ≤ n / 2 + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsmall : n < 8
    · have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [bitLen]
    · cases n with
      | zero => omega
      | succ m =>
        unfold bitLen
        have hhalf : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        have hih := ih ((m + 1) / 2) hhalf (by omega)
        omega

/-- **Theorem 4 (Exact First-Order `2 - 2/k - O((log k)/k²)` All-`k` Rate via Bernoulli):** -/
theorem all_k_exact_first_order_rate_proof (k N : Nat) (hk : 10 ≤ k) (hN : 1 ≤ N) :
    let d := bitLen k
    let m := ((k - 3) * (k - 1 - d)) / (2 * (k - 1))
    1 ≤ m ∧ (2 * m + 1) * r k N ≤ (m + 1) * r k (2 * N) := by
  dsimp only
  let d := bitLen k
  let m := ((k - 3) * (k - 1 - d)) / (2 * (k - 1))
  have hd_ub : d ≤ k / 2 + 1 := bitLen_le_half_add_one k (by omega)
  have hd_le : d ≤ k - 1 := by omega
  have hm1 : 1 ≤ m := by
    have hnum : 2 * (k - 1) ≤ (k - 3) * (k - 1 - d) := by
      have hk1d : 3 ≤ k - 1 - d := by omega
      have hlin : 2 * (k - 1) ≤ 3 * (k - 3) := by omega
      calc 2 * (k - 1) ≤ 3 * (k - 3) := hlin
        _ = (k - 3) * 3 := Nat.mul_comm _ _
        _ ≤ (k - 3) * (k - 1 - d) := Nat.mul_le_mul_left _ hk1d
    have hdiv := Nat.div_le_div_right (c := 2 * (k - 1)) hnum
    rw [Nat.div_self (by omega)] at hdiv
    exact hdiv
  have hm_le_k : m ≤ k := by
    have h1 : (k - 3) * (k - 1 - d) ≤ k * (2 * (k - 1)) := by
      have ha : k - 3 ≤ k := by omega
      have hb : k - 1 - d ≤ 2 * (k - 1) := by omega
      exact Nat.mul_le_mul ha hb
    have hdiv := Nat.div_le_div_right (c := 2 * (k - 1)) h1
    rw [Nat.mul_div_cancel k (show 0 < 2 * (k - 1) by omega)] at hdiv
    exact hdiv
  have hm2 : m ≤ 2 ^ d := Nat.le_trans hm_le_k (Nat.le_of_lt (lt_two_pow_bitLen k))
  have hpack : 2 * m * (k - 1) ^ d ≤ (k - 3) * (k - 2) ^ d := by
    have hdiv : 2 * (k - 1) * m ≤ (k - 3) * (k - 1 - d) := Nat.mul_div_le _ _
    have hbern := bernoulli_nat k d (by omega) hd_le
    have hpos : 0 < k - 1 := by omega
    have hstep1 : (k - 1) * (2 * m * (k - 1) ^ d) = (2 * (k - 1) * m) * (k - 1) ^ d := by
      calc (k - 1) * (2 * m * (k - 1) ^ d)
          = ((k - 1) * (2 * m)) * (k - 1) ^ d := (Nat.mul_assoc (k - 1) (2 * m) ((k - 1) ^ d)).symm
        _ = (2 * (k - 1) * m) * (k - 1) ^ d := by
              rw [Nat.mul_comm (k - 1) (2 * m), Nat.mul_assoc 2 m (k - 1),
                  Nat.mul_comm m (k - 1), ← Nat.mul_assoc 2 (k - 1) m]
    have hstep2 : (2 * (k - 1) * m) * (k - 1) ^ d ≤ ((k - 3) * (k - 1 - d)) * (k - 1) ^ d :=
      Nat.mul_le_mul_right _ hdiv
    have hstep3 : ((k - 3) * (k - 1 - d)) * (k - 1) ^ d = (k - 3) * ((k - 1) ^ d * (k - 1 - d)) := by
      rw [Nat.mul_assoc, Nat.mul_comm (k - 1 - d)]
    have hstep4 : (k - 3) * ((k - 1) ^ d * (k - 1 - d)) ≤ (k - 3) * ((k - 2) ^ d * (k - 1)) :=
      Nat.mul_le_mul_left _ hbern
    have hstep5 : (k - 3) * ((k - 2) ^ d * (k - 1)) = (k - 1) * ((k - 3) * (k - 2) ^ d) := by
      rw [Nat.mul_comm ((k - 2) ^ d), ← Nat.mul_assoc, Nat.mul_comm (k - 3), Nat.mul_assoc]
    have hcomb : (k - 1) * (2 * m * (k - 1) ^ d) ≤ (k - 1) * ((k - 3) * (k - 2) ^ d) := by
      rw [hstep1]
      exact Nat.le_trans hstep2 (by rw [hstep3]; exact Nat.le_trans hstep4 (Nat.le_of_eq hstep5))
    exact Nat.le_of_mul_le_mul_left hcomb hpos
  exact ⟨hm1, all_k_cantor_doubling_proof k d m N (by omega) hm1 hm2 hpack hN⟩

/-- **Theorem 5 (Uniform All-`N` Convergence to `2` as `k → ∞`):** -/
theorem inf_doubling_tends_to_two_proof (q : Nat) (hq : 1 ≤ q) :
    ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → ∀ N : Nat, 1 ≤ N →
      (2 * q - 1) * r k N ≤ q * r k (2 * N) := by
  refine ⟨4 * q + 12, fun k hk N hN => ?_⟩
  have hk10 : 10 ≤ k := by omega
  have h4 := all_k_exact_first_order_rate_proof k N hk10 hN
  let d := bitLen k
  let m := ((k - 3) * (k - 1 - d)) / (2 * (k - 1))
  have hm_ge : q - 1 ≤ m := by
    have hd_ub : d ≤ k / 2 + 1 := bitLen_le_half_add_one k (by omega)
    have hnum : (q - 1) * (2 * (k - 1)) ≤ (k - 3) * (k - 1 - d) := by
      have h1 : 2 * (q - 1) + 5 ≤ k - 1 - d := by omega
      have h2 : (k - 3) * (2 * (q - 1) + 5) ≤ (k - 3) * (k - 1 - d) := Nat.mul_le_mul_left _ h1
      have h3 : (k - 3) * (2 * (q - 1) + 5) = 2 * (q - 1) * (k - 3) + 5 * (k - 3) := by
        rw [Nat.mul_add, Nat.mul_comm (k - 3) (2 * (q - 1)), Nat.mul_comm (k - 3) 5]
      have h4' : (q - 1) * (2 * (k - 1)) = 2 * (q - 1) * (k - 3) + 4 * (q - 1) := by
        calc (q - 1) * (2 * (k - 1))
            = (q - 1) * (2 * ((k - 3) + 2)) := by congr 2; omega
          _ = (q - 1) * (2 * (k - 3) + 4) := by rw [Nat.mul_add]
          _ = (q - 1) * (2 * (k - 3)) + (q - 1) * 4 := Nat.mul_add _ _ _
          _ = 2 * (q - 1) * (k - 3) + 4 * (q - 1) := by
                rw [← Nat.mul_assoc (q - 1) 2 (k - 3), Nat.mul_comm (q - 1) 2, Nat.mul_comm (q - 1) 4]
      have h5 : 4 * (q - 1) ≤ 5 * (k - 3) := by omega
      omega
    have hdiv := Nat.div_le_div_right (c := 2 * (k - 1)) hnum
    rw [Nat.mul_div_cancel (q - 1) (show 0 < 2 * (k - 1) by omega)] at hdiv
    exact hdiv
  -- Monotonicity of (2*m + 1)/(m + 1) in m: since q - 1 <= m (i.e. q <= m + 1),
  -- (2*q - 1)/(q) = 2 - 1/q <= 2 - 1/(m + 1) = (2*m + 1)/(m + 1)!
  have hmono : (2 * q - 1) * (m + 1) ≤ q * (2 * m + 1) := by
    have hL : (2 * q - 1) * (m + 1) + (m + 1) = 2 * q * (m + 1) := by
      calc (2 * q - 1) * (m + 1) + (m + 1)
          = (2 * q - 1) * (m + 1) + 1 * (m + 1) := by rw [Nat.one_mul]
        _ = (2 * q - 1 + 1) * (m + 1) := by rw [← Nat.add_mul]
        _ = 2 * q * (m + 1) := by congr 1; omega
    have hR : q * (2 * m + 1) + q = 2 * q * (m + 1) := by
      calc q * (2 * m + 1) + q
          = q * (2 * m) + q * 1 + q := by rw [Nat.mul_add]
        _ = 2 * q * m + 2 * q := by rw [Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm q 2]; omega
        _ = 2 * q * m + 2 * q * 1 := by rw [Nat.mul_one]
        _ = 2 * q * (m + 1) := (Nat.mul_add (2 * q) m 1).symm
    omega
  have hstep1 : (m + 1) * ((2 * q - 1) * r k N) ≤ q * ((2 * m + 1) * r k N) := by
    calc (m + 1) * ((2 * q - 1) * r k N)
        = ((2 * q - 1) * (m + 1)) * r k N := by rw [← Nat.mul_assoc, Nat.mul_comm (m + 1)]
      _ ≤ (q * (2 * m + 1)) * r k N := Nat.mul_le_mul_right _ hmono
      _ = q * ((2 * m + 1) * r k N) := Nat.mul_assoc _ _ _
  have hstep2 : q * ((2 * m + 1) * r k N) ≤ q * ((m + 1) * r k (2 * N)) :=
    Nat.mul_le_mul_left q h4.2
  have hcomb : (m + 1) * ((2 * q - 1) * r k N) ≤ (m + 1) * (q * r k (2 * N)) := by
    rw [Nat.mul_left_comm (m + 1) q]
    exact Nat.le_trans hstep1 hstep2
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

end UniformDoublingK.Core
