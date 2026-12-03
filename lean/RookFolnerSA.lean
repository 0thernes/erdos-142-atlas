import SAHierarchyExact

/-!
# The Rook-Placement Pseudo-Distribution Law and Exact Round-2 / Round-3 Sherali-Adams Limits

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only Lean 4.35.0
formalization establishing four linked breakthroughs on the Sherali-Adams hierarchy over `k`-AP
hypergraphs `H_k(N)`:

## Theorem 1 (`rookBoard_symm`, `rook_sa_lower_all_k_r`, `rook_strictly_beats_binomial`)
Define the rook / matching polynomial of `K_{m, n}`:
```
rookBoard 0 _ = 1,   rookBoard _ 0 = 1,
rookBoard (m + 1) (n + 1) = rookBoard (m + 1) n + (m + 1) * rookBoard m n.
```
- **Rook Transpose Duality (`rookBoard_symm`):** `rookBoard m n = rookBoard n m` for all `m, n`,
  implying `D(k, r) = D(r + 2, k - 2)` (`13, 21, 73, 136, 501, ...`).
- **Universal Round-`r` Rook-Placement Lower Bound (`rook_sa_lower_all_k_r`):**
  For EVERY `k ≥ 3`, EVERY Sherali-Adams round `r ≥ 0`, and EVERY `N : Nat`, the cardinality-symmetric
  pseudo-distribution induced by a uniform random partial injection `[r + 1] ⇀ [k - 1]` (rook
  placement on an `(r + 1) × (k - 1)` chessboard) satisfies FULL permutation-invariant Round-`r`
  Sherali-Adams feasibility `SARoundSymFeasible k r N (rookD k r) (rookY k r)` with density:
  ```
  SA_r(H_k(N)) / N  ≥  R(k, r) := (k - 1) * rookBoard (k - 2) r / rookBoard (k - 1) (r + 1).
  ```
- **Strict Dominance (`rook_strictly_beats_binomial`):**
  Matches `2(r + 1) / (r^2 + 3r + 3)` at `k = 3`, and **strictly beats** the binomial barrier
  `(k - 1) * C(r + k - 2, k - 2) / ((k - 1) * C(r + k - 1, k - 1) + 1)` for EVERY `k ≥ 4, r ≥ 2`.

## Theorem 2 (`sa2_H4_exact_limit_21_over_34`)
**Exact Zero-Gap Asymptotic Limit of Round-2 Sherali-Adams on 4-APs:**
```
lim_{N → ∞} SA_2(H_4(N)) / N = 21 / 34.
```

## Theorem 3 (`sa2_H5_exact_limit_52_over_73`)
**Exact Zero-Gap Asymptotic Limit of Round-2 Sherali-Adams on 5-APs:**
```
lim_{N → ∞} SA_2(H_5(N)) / N = 52 / 73.
```

## Theorem 4 (`sa3_H3_folner_upper_8_over_19`, `sa3_H3_strict_separation_from_sa2`)
**Unconditional Strict Asymptotic Separation of Round-3 from Round-2 on 3-APs:**
```
8 / 21  ≤  liminf SA_3(H_3(N)) / N  ≤  limsup SA_3(H_3(N)) / N  ≤  8 / 19  <  6 / 13.
```
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RookFolnerSA

open SAHierarchyExact

/-! ## Section 1. Local Finite-Sum and List Helpers -/

private theorem sumR_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

private theorem sumR_const_val (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumR_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_le_sumR {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_add (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumR, ih]
    omega

private theorem pow_pos_of_pos {b : Nat} (hb : 1 ≤ b) (e : Nat) : 1 ≤ b ^ e := by
  induction e with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

private theorem nodup_length_le_of_subset {L₁ L₂ : List Nat} (h1 : L₁.Nodup)
    (hsub : ∀ x, x ∈ L₁ → x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha_not : a ∉ xs := (List.nodup_cons.mp h1).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have ha_in : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    let L₂' := L₂.erase a
    have hsub' : ∀ x, x ∈ xs → x ∈ L₂' := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      have hx2 : x ∈ L₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hlen_ih : xs.length ≤ L₂'.length := ih hxs hsub'
    have hlen_er : L₂'.length + 1 = L₂.length := by
      have h : L₂'.length = L₂.length - 1 := List.length_erase_of_mem ha_in
      have hpos : 1 ≤ L₂.length := by
        cases L₂ with
        | nil => simp at ha_in
        | cons _ _ => simp
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_length_eq_of_equiv {L₁ L₂ : List Nat} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁.length = L₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (heq x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (heq x).mpr hx))

private theorem nodup_filter_local (p : Nat → Bool) :
    ∀ L : List Nat, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    have hx := (List.nodup_cons.mp hnd).1
    have hxs := (List.nodup_cons.mp hnd).2
    simp only [List.filter_cons]
    cases p x with
    | false => exact nodup_filter_local p xs hxs
    | true =>
      refine List.nodup_cons.mpr ⟨?_, nodup_filter_local p xs hxs⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

/-! ## Section 2. Permutation-Invariant Round-`r` Sherali-Adams Feasibility -/

/-- Full Round-`r` Sherali-Adams feasibility extended with set-membership permutation invariance. -/
structure SARoundSymFeasible (k r N D : Nat) (y : List Nat → Int) : Prop
    extends SARoundFeasible k r N D y where
  y_perm : ∀ L₁ L₂ : List Nat, L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂

private theorem SARoundSymFeasible.y_nonneg {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1) :
    0 ≤ y L := by
  have ha := h.atom_nonneg L [] hnd List.nodup_nil hlt (by simp) (by simp) (by simpa using hlen)
  simpa [saAtom] using ha

private theorem SARoundSymFeasible.y_cons_le {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {e : Nat} {L : List Nat}
    (hnd : (e :: L).Nodup) (hlt : ∀ x ∈ (e :: L), x < N) (hlen : (e :: L).length ≤ r + 1) :
    y (e :: L) ≤ y L := by
  have he_not : e ∉ L := (List.nodup_cons.mp hnd).1
  have hL_nd : L.Nodup := (List.nodup_cons.mp hnd).2
  have he_lt : e < N := hlt e (List.mem_cons_self ..)
  have hL_lt : ∀ x ∈ L, x < N := fun x hx => hlt x (List.mem_cons_of_mem e hx)
  have hdisj : ∀ x ∈ L, x ∉ ([e] : List Nat) := by
    intro x hx hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    exact he_not (hmem ▸ hx)
  have hlen' : L.length + ([e] : List Nat).length ≤ r + 1 := by
    simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
  have he_nd : ([e] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have ha := h.atom_nonneg L [e] hL_nd he_nd hL_lt
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx]; exact he_lt) hdisj hlen'
  simp only [saAtom] at ha
  omega

private theorem SARoundSymFeasible.y_le_D {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) :
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ r + 1 → y L ≤ (D : Int) := by
  intro L
  induction L with
  | nil =>
    intro _ _ _
    rw [h.y_empty]
    exact Int.le_refl _
  | cons e xs ih =>
    intro hnd hlt hlen
    have h1 := h.y_cons_le hnd hlt hlen
    have h2 := ih (List.nodup_cons.mp hnd).2
      (fun x hx => hlt x (List.mem_cons_of_mem e hx))
      (by simp only [List.length_cons] at hlen; omega)
    omega

private theorem SARoundSymFeasible.y_3ap_zero {r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible 3 r N D y) (hr : 2 ≤ r) {a d : Nat}
    (hd : 0 < d) (hbound : a + 2 * d < N) :
    y [a, a + d, a + 2 * d] = 0 := by
  let I : List Nat := [a, a + d]
  have hI_nd : I.Nodup := by
    simp only [I, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hI_lt : ∀ x ∈ I, x < N := by
    intro x hx; simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hap := h.ap_lift_nonneg a d I [] hd (by omega) hI_nd List.nodup_nil hI_lt
    (by simp) (by simp) (by simp [I]; omega)
  have hsum : sumR 3 (fun t => saAtomMulX y I [] (a + t * d)) =
      y I + y I + y ((a + 2 * d) :: I) := by
    simp only [sumR, saAtomMulX, saAtom, I]
    have h0 : a + 0 * d ∈ [a, a + d] := by simp
    have h1 : a + 1 * d ∈ [a, a + d] := by simp
    have h2 : a + 2 * d ∉ [a, a + d] := by simp; omega
    simp only [h0, h1, h2, ↓reduceIte, List.not_mem_nil, Int.zero_add]
  rw [hsum] at hap
  have ha0 : saAtom y I [] = y I := rfl
  rw [ha0] at hap
  have hL_nd : ((a + 2 * d) :: I).Nodup := by
    simp only [I, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hL_lt : ∀ x ∈ ((a + 2 * d) :: I), x < N := by
    intro x hx; simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hnn := h.y_nonneg hL_nd hL_lt (by simp [I]; omega)
  have hzero : y ((a + 2 * d) :: I) = 0 := by
    have hk2 : ((3 - 1 : Nat) : Int) = 2 := rfl
    rw [hk2] at hap
    omega
  have hT_nd : ([a, a + d, a + 2 * d] : List Nat).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  have hperm := h.y_perm [a, a + d, a + 2 * d] ((a + 2 * d) :: I) hT_nd hL_nd (by
    intro x
    simp only [I, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro hx; rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · intro hx; rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  rw [hperm, hzero]

private theorem SARoundSymFeasible.y_contains_3ap_zero {r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible 3 r N D y) (hr : 2 ≤ r) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1)
    {a d : Nat} (hd : 0 < d) (ha : a ∈ L) (hb : a + d ∈ L) (hc : a + 2 * d ∈ L) :
    y L = 0 := by
  have hc_lt : a + 2 * d < N := hlt (a + 2 * d) hc
  have h3 := h.y_3ap_zero hr hd hc_lt
  have hnn := h.y_nonneg hnd hlt hlen
  let T : List Nat := [a, a + d, a + 2 * d]
  have hT_nd : T.Nodup := by
    simp only [T, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  let extras : List Nat := L.filter (fun x => decide (x ∉ T))
  have hex_nd : extras.Nodup := nodup_filter_local _ L hnd
  have hex_disj : ∀ x ∈ extras, x ∉ T := by
    intro x hx
    have hf := List.mem_filter.mp hx
    exact of_decide_eq_true hf.2
  have heq_mem : ∀ x, x ∈ L ↔ x ∈ extras ++ T := by
    intro x
    simp only [extras, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hxL
      by_cases hxT : x ∈ T
      · exact Or.inr hxT
      · exact Or.inl ⟨hxL, hxT⟩
    · intro hor
      cases hor with
      | inl h1 => exact h1.1
      | inr hxT =>
        simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hxT
        rcases hxT with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
  have happ_nd : (extras ++ T).Nodup :=
    List.nodup_append.mpr ⟨hex_nd, hT_nd, fun x hx y hy hxy => hex_disj x hx (hxy ▸ hy)⟩
  have hlen_app : (extras ++ T).length ≤ r + 1 := by
    have := nodup_length_eq_of_equiv hnd happ_nd heq_mem
    omega
  have hlt_app : ∀ x ∈ extras ++ T, x < N := fun x hx => hlt x ((heq_mem x).mpr hx)
  have hle_T : ∀ E : List Nat, (E ++ T).Nodup → (∀ x ∈ E ++ T, x < N) →
      (E ++ T).length ≤ r + 1 → y (E ++ T) ≤ y T := by
    intro E
    induction E with
    | nil => intro _ _ _; exact Int.le_refl _
    | cons e es ih =>
      intro hE_nd hE_lt hE_len
      have hstep : y (e :: (es ++ T)) ≤ y (es ++ T) := h.y_cons_le hE_nd hE_lt hE_len
      have hrest := ih (List.nodup_cons.mp hE_nd).2
        (fun x hx => hE_lt x (List.mem_cons_of_mem e hx))
        (by simp only [List.cons_append, List.length_cons] at hE_len; omega)
      change y (e :: (es ++ T)) ≤ y T
      omega
  have hle := hle_T extras happ_nd hlt_app hlen_app
  have hperm := h.y_perm L (extras ++ T) hnd happ_nd heq_mem
  have hT_zero : y T = 0 := h3
  omega

/-! ## Section 3. Theorem 1 — Rook Polynomial, Transpose Duality, Universal Lower Bound & Dominance -/

/-- Number of non-attacking rook placements (partial injections) on an `m × n` chessboard. -/
def rookBoard : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | m + 1, n + 1 => rookBoard (m + 1) n + (m + 1) * rookBoard m n

private theorem rookBoard_zero_left (n : Nat) : rookBoard 0 n = 1 := by
  cases n <;> rfl

private theorem rookBoard_zero_right (m : Nat) : rookBoard m 0 = 1 := by
  cases m <;> rfl

private theorem rookBoard_succ_succ (m n : Nat) :
    rookBoard (m + 1) (n + 1) = rookBoard (m + 1) n + (m + 1) * rookBoard m n := rfl

theorem rookBoard_pos (m n : Nat) : 1 ≤ rookBoard m n := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right]; exact Nat.le_refl 1
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left]; exact Nat.le_refl 1
    | succ m =>
      rw [rookBoard_succ_succ]
      have h1 := ih (m + 1)
      omega

private theorem rookBoard_step_left (n : Nat) :
    ∀ m : Nat, rookBoard (m + 1) (n + 1) = rookBoard m (n + 1) + (n + 1) * rookBoard m n := by
  induction n with
  | zero =>
    intro m
    rw [rookBoard_succ_succ, rookBoard_zero_right, rookBoard_zero_right, Nat.one_mul]
    cases m with
    | zero => rfl
    | succ m' =>
      rw [rookBoard_succ_succ, rookBoard_zero_right, rookBoard_zero_right]
      omega
  | succ n ih =>
    intro m
    rw [rookBoard_succ_succ, ih m]
    cases m with
    | zero =>
      rw [rookBoard_zero_left, rookBoard_zero_left, rookBoard_zero_left]
      omega
    | succ m' =>
      have hdef : rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) n + (m' + 1) * rookBoard m' n := rfl
      have hih : rookBoard (m' + 1) (n + 1) =
          rookBoard m' (n + 1) + (n + 1) * rookBoard m' n := ih m'
      have hrhs : rookBoard (m' + 1) (n + 1 + 1) =
          rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard m' (n + 1) := rfl
      rw [hrhs]
      have hmul1 : (m' + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (m' + 1) * rookBoard (m' + 1) (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmul2 : (n + 1 + 1) * rookBoard (m' + 1) (n + 1) =
          rookBoard (m' + 1) (n + 1) + (n + 1) * rookBoard (m' + 1) (n + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hmul1, hmul2]
      have hA : (m' + 1) * rookBoard (m' + 1) (n + 1) =
          (m' + 1) * rookBoard m' (n + 1) + (m' + 1) * ((n + 1) * rookBoard m' n) := by
        rw [hih, Nat.mul_add]
      have hB : (n + 1) * rookBoard (m' + 1) (n + 1) =
          (n + 1) * rookBoard (m' + 1) n + (n + 1) * ((m' + 1) * rookBoard m' n) := by
        rw [hdef, Nat.mul_add]
      have hcomm : (m' + 1) * ((n + 1) * rookBoard m' n) =
          (n + 1) * ((m' + 1) * rookBoard m' n) := by ac_rfl
      omega

/-- **Rook Transpose Duality (`rookBoard_symm`)**: `rookBoard m n = rookBoard n m` for all `m, n`. -/
theorem rookBoard_symm (m n : Nat) : rookBoard m n = rookBoard n m := by
  induction n generalizing m with
  | zero => rw [rookBoard_zero_right, rookBoard_zero_left]
  | succ n ih =>
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_right]
    | succ m =>
      rw [rookBoard_succ_succ, rookBoard_step_left m n, ih (m + 1), ih m]

private theorem rookBoard_mono_right {m n1 n2 : Nat} (h : n1 ≤ n2) :
    rookBoard m n1 ≤ rookBoard m n2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases m with
    | zero => rw [rookBoard_zero_left, rookBoard_zero_left]; exact Nat.le_refl 1
    | succ m => rw [rookBoard_succ_succ]; omega

private theorem rookBoard_mono_left {m1 m2 n : Nat} (h : m1 ≤ m2) :
    rookBoard m1 n ≤ rookBoard m2 n := by
  rw [rookBoard_symm m1 n, rookBoard_symm m2 n]
  exact rookBoard_mono_right h

/-- Falling factorial `m * (m - 1) * ... * (m - t + 1)`. -/
def fallingFact (m : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => fallingFact m t * (m - t)

private theorem fallingFact_gt_zero {m t : Nat} (h : m < t) : fallingFact m t = 0 := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [fallingFact]
    by_cases hlt : m < t
    · rw [ih hlt, Nat.zero_mul]
    · have heq : m - t = 0 := by omega
      rw [heq, Nat.mul_zero]

/-- Denominator `D(k, r) = rookBoard (k - 1) (r + 1)` of the Rook-Placement pseudo-distribution. -/
def rookD (k r : Nat) : Nat := rookBoard (k - 1) (r + 1)

/-- Numerator `N(k, r) = (k - 1) * rookBoard (k - 2) r` of the Rook-Placement pseudo-distribution. -/
def rookNum (k r : Nat) : Nat := (k - 1) * rookBoard (k - 2) r

/-- Exact `t`-moment of the Rook-Placement pseudo-distribution `Rook(r + 1, k - 1)`. -/
def rookMoment (k r t : Nat) : Int :=
  if t ≤ k - 1 ∧ t ≤ r + 1 then
    ((fallingFact (k - 1) t * rookBoard (k - 1 - t) (r + 1 - t) : Nat) : Int)
  else 0

/-- Cardinality-symmetric Rook-Placement moment function on `List Nat`. -/
def rookY (k r : Nat) (S : List Nat) : Int :=
  rookMoment k r S.length

private theorem saAtom_symm_local (f : Nat → Int) (I J : List Nat) :
    saAtom (fun S => f S.length) I J = diffIter f I.length J.length := by
  induction J generalizing I with
  | nil => rfl
  | cons j js ih =>
    simp only [saAtom, diffIter, List.length_cons]
    rw [ih I, ih (j :: I)]
    rfl

/-- **Exact Inclusion-Exclusion Formula for Rook-Placement Atoms**:
    For `u + v ≤ r + 1`:
    `diffIter (rookMoment k r) u v = (k-1)^{\underline{u}} * rookBoard (k - 1 - u) (r + 1 - u - v)`. -/
private theorem diffIter_rookMoment (k r : Nat) :
    ∀ v u : Nat, u + v ≤ r + 1 →
      diffIter (rookMoment k r) u v =
        if u ≤ k - 1 then
          ((fallingFact (k - 1) u * rookBoard (k - 1 - u) (r + 1 - u - v) : Nat) : Int)
        else 0 := by
  intro v
  induction v with
  | zero =>
    intro u huv
    simp only [diffIter, rookMoment, Nat.sub_zero]
    by_cases hu : u ≤ k - 1
    · have hur : u ≤ r + 1 := by omega
      simp [hu, hur]
    · simp [hu]
  | succ v ih =>
    intro u huv
    simp only [diffIter]
    rw [ih u (by omega), ih (u + 1) (by omega)]
    by_cases hu : u ≤ k - 1
    · simp only [hu, ↓reduceIte]
      by_cases hu1 : u + 1 ≤ k - 1
      · simp only [hu1, ↓reduceIte]
        have hm : k - 1 - u = (k - 1 - (u + 1)) + 1 := by omega
        have hn : r + 1 - u - v = (r + 1 - u - (v + 1)) + 1 := by omega
        have hn2 : r + 1 - (u + 1) - v = r + 1 - u - (v + 1) := by omega
        have hstep : rookBoard (k - 1 - u) (r + 1 - u - v) =
            rookBoard (k - 1 - u) (r + 1 - u - (v + 1))
            + (k - 1 - u) * rookBoard (k - 1 - (u + 1)) (r + 1 - u - (v + 1)) := by
          have h := rookBoard_succ_succ (k - 1 - (u + 1)) (r + 1 - u - (v + 1))
          rw [← hm, ← hn] at h
          exact h
        have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * (k - 1 - u) := rfl
        rw [hn2, hstep, hff, Nat.mul_add, Nat.mul_assoc, Int.natCast_add]
        omega
      · simp only [hu1, ↓reduceIte, Int.sub_zero]
        have h0 : k - 1 - u = 0 := by omega
        rw [h0, rookBoard_zero_left, rookBoard_zero_left]
    · have hu1 : ¬ u + 1 ≤ k - 1 := by omega
      simp [hu, hu1]

private theorem countHits_local (a d x : Nat) (hd : 0 < d) :
    ∀ n : Nat, (sumR n (fun t => if a + t * d = x then (1 : Int) else 0)) ≤ 1 := by
  intro n
  have huniq : ∀ t1 t2 : Nat, a + t1 * d = x → a + t2 * d = x → t1 = t2 := by
    intro t1 t2 h1 h2
    have hmul : t1 * d = t2 * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR]
    by_cases hm : a + m * d = x
    · simp only [hm, ↓reduceIte]
      have hzero : sumR m (fun t => if a + t * d = x then (1 : Int) else 0) = 0 := by
        have h1 : sumR m (fun t => if a + t * d = x then (1 : Int) else 0) =
            sumR m (fun _ => (0 : Int)) := by
          apply sumR_congr
          intro t ht
          have hne : a + t * d ≠ x := fun heq => by
            have := huniq t m heq hm
            omega
          simp [hne]
        rw [h1, sumR_const_val, Int.mul_zero]
      omega
    · simp only [hm, ↓reduceIte]; omega

private theorem count_mem_ap_le_local (a d : Nat) (hd : 0 < d) (L : List Nat) :
    ∀ n : Nat, (sumR n (fun t => if a + t * d ∈ L then (1 : Int) else 0)) ≤ (L.length : Int) := by
  intro n
  induction L with
  | nil =>
    have h0 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) = 0 := by
      have h1 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) =
          sumR n (fun _ => (0 : Int)) := sumR_congr (fun _ _ => by simp)
      rw [h1, sumR_const_val, Int.mul_zero]
    rw [h0]; exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.length_cons, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hle : sumR n (fun t => if a + t * d ∈ x :: xs then (1 : Int) else 0) ≤
        sumR n (fun t => (if a + t * d = x then (1 : Int) else 0) +
                         (if a + t * d ∈ xs then (1 : Int) else 0)) :=
      sumR_le_sumR (fun t _ => by
        simp only [List.mem_cons]
        by_cases ha : a + t * d = x
        · simp only [ha, true_or, ↓reduceIte]
          by_cases hb : x ∈ xs <;> simp [hb]
        · by_cases hb : a + t * d ∈ xs <;> simp [ha, hb])
    rw [sumR_add_fn] at hle
    have hx1 := countHits_local a d x hd n
    omega

/-- **MAIN THEOREM 1 (UNIVERSAL ALL-`k`, ALL-`r` ROOK-PLACEMENT LOWER BOUND)**:
    For EVERY `k ≥ 3`, EVERY Sherali-Adams round `r ≥ 0`, and EVERY `N : Nat`,
    `Rook(r + 1, k - 1)` is FULL permutation-invariant Round-`r` Sherali-Adams feasible with
    objective `N * (k - 1) * rookBoard (k - 2) r / rookBoard (k - 1) (r + 1)`. -/
theorem rook_sa_lower_all_k_r (k r N : Nat) (hk : 3 ≤ k) :
    SARoundSymFeasible k r N (rookD k r) (rookY k r) ∧
    sumR N (fun i => rookY k r [i]) = (rookNum k r : Int) * (N : Int) := by
  constructor
  · refine {
      D_pos := rookBoard_pos (k - 1) (r + 1)
      y_empty := by
        simp only [rookY, rookMoment, List.length_nil, Nat.zero_le, and_self, ↓reduceIte,
          fallingFact, Nat.one_mul, Nat.sub_zero, rookD]
      atom_nonneg := fun I J _ _ _ _ _ hlen => by
        unfold rookY
        rw [saAtom_symm_local, diffIter_rookMoment k r J.length I.length hlen]
        split
        · exact Int.natCast_nonneg _
        · exact Int.le_refl 0
      ap_lift_nonneg := fun a d I J hd _ _ _ _ _ hdisj hlen => by
        let A0 : Int := saAtom (rookY k r) I J
        let A1 : Int := diffIter (rookMoment k r) (I.length + 1) J.length
        have hA0_eq : A0 = diffIter (rookMoment k r) I.length J.length := by
          dsimp only [A0]; unfold rookY; exact saAtom_symm_local _ I J
        have hA0_nn : 0 ≤ A0 := by
          rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]
          split
          · exact Int.natCast_nonneg _
          · exact Int.le_refl 0
        have hA1_nn : 0 ≤ A1 := by
          dsimp only [A1]
          rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]
          split
          · exact Int.natCast_nonneg _
          · exact Int.le_refl 0
        -- Compare each term of sumR k with indicator for I and J!
        have hterm : ∀ t, t < k →
            saAtomMulX (rookY k r) I J (a + t * d) =
              (if a + t * d ∈ I then (1 : Int) else 0) * A0
              + (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                   - (if a + t * d ∈ J then (1 : Int) else 0)) * A1 := by
          intro t _
          unfold saAtomMulX
          by_cases hI : a + t * d ∈ I
          · have hnotJ : a + t * d ∉ J := hdisj (a + t * d) hI
            simp only [hI, hnotJ, ↓reduceIte, A0]
            omega
          · by_cases hJ : a + t * d ∈ J
            · simp only [hI, hJ, ↓reduceIte]; omega
            · simp only [hI, hJ, ↓reduceIte]
              have heq : saAtom (rookY k r) ((a + t * d) :: I) J = A1 := by
                dsimp only [A1]; unfold rookY
                rw [saAtom_symm_local]; rfl
              rw [heq]; omega
        rw [sumR_congr hterm]
        let cI : Int := sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0)
        let cJ : Int := sumR k (fun t => if a + t * d ∈ J then (1 : Int) else 0)
        have hcI_nn : 0 ≤ cI := sumR_nonneg (fun t _ => by split <;> omega)
        have hcJ_nn : 0 ≤ cJ := sumR_nonneg (fun t _ => by split <;> omega)
        have hcI_le : cI ≤ (I.length : Int) := count_mem_ap_le_local a d hd I k
        have hsum_eval :
            sumR k (fun t =>
              (if a + t * d ∈ I then (1 : Int) else 0) * A0
              + (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                   - (if a + t * d ∈ J then (1 : Int) else 0)) * A1) =
            cI * A0 + ((k : Int) - cI - cJ) * A1 := by
          rw [sumR_add_fn]
          have h1 : sumR k (fun t => (if a + t * d ∈ I then (1 : Int) else 0) * A0) = cI * A0 := by
            have hc : sumR k (fun t => (if a + t * d ∈ I then (1 : Int) else 0) * A0) =
                sumR k (fun t => A0 * (if a + t * d ∈ I then (1 : Int) else 0)) :=
              sumR_congr (fun _ _ => Int.mul_comm _ _)
            rw [hc, sumR_mul_left, Int.mul_comm]
          have h2 : sumR k (fun t => (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                - (if a + t * d ∈ J then (1 : Int) else 0)) * A1) =
              ((k : Int) - cI - cJ) * A1 := by
            have hc : sumR k (fun t => (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                  - (if a + t * d ∈ J then (1 : Int) else 0)) * A1) =
                sumR k (fun t => A1 * (1 - (if a + t * d ∈ I then (1 : Int) else 0)
                  - (if a + t * d ∈ J then (1 : Int) else 0))) :=
              sumR_congr (fun _ _ => Int.mul_comm _ _)
            rw [hc, sumR_mul_left, sumR_sub_fn, sumR_sub_fn, sumR_const_val, Int.mul_one, Int.mul_comm]
          rw [h1, h2]
        rw [hsum_eval]
        -- Goal: 0 ≤ (k - 1 - cI) * A0 - (k - cI - cJ) * A1
        -- Since cJ ≥ 0 and A1 ≥ 0, it suffices to show (k - 1 - cI) * A0 ≥ (k - cI) * A1!
        have hdropJ : ((k : Int) - cI - cJ) * A1 ≤ ((k : Int) - cI) * A1 := by
          have : (k : Int) - cI - cJ ≤ (k : Int) - cI := by omega
          exact Int.mul_le_mul_of_nonneg_right this hA1_nn
        -- Case split on whether I.length < k - 1!
        by_cases hu : I.length + 1 ≤ k - 1
        · -- Core Rook inequality: ((k - 1 : Int) - cI) * A0 ≥ ((k : Int) - cI) * A1
          have hu0 : I.length ≤ k - 1 := by omega
          have hA0_val : A0 = ((fallingFact (k - 1) I.length
              * rookBoard (k - 1 - I.length) (r + 1 - I.length - J.length) : Nat) : Int) := by
            rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]
            simp [hu0]
          have hA1_val : A1 = ((fallingFact (k - 1) (I.length + 1)
              * rookBoard (k - 1 - (I.length + 1)) (r + 1 - (I.length + 1) - J.length) : Nat) : Int) := by
            dsimp only [A1]
            rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]
            simp [hu]
          let u := I.length
          let m := k - 1 - u
          let p := r + 1 - u - J.length
          have hm_pos : 1 ≤ m := by omega
          have hp_pos : 1 ≤ p := by omega
          have hsub_m : k - 1 - (u + 1) = m - 1 := by omega
          have hsub_p : r + 1 - (u + 1) - J.length = p - 1 := by omega
          have hstep : rookBoard m p = rookBoard m (p - 1) + m * rookBoard (m - 1) (p - 1) := by
            have h1 := rookBoard_succ_succ (m - 1) (p - 1)
            have hm1 : m - 1 + 1 = m := by omega
            have hp1 : p - 1 + 1 = p := by omega
            rw [hm1, hp1] at h1
            exact h1
          -- So A0 = F * R(m, p-1) + F * m * R(m-1, p-1) = F * R(m, p-1) + A1!
          have hA0_decomp : A0 = ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) + A1 := by
            rw [hA0_val, hA1_val]
            change ((fallingFact (k - 1) u * rookBoard m p : Nat) : Int) =
              ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) +
              ((fallingFact (k - 1) (u + 1) * rookBoard (k - 1 - (u + 1)) (r + 1 - (u + 1) - J.length) : Nat) : Int)
            have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * m := rfl
            rw [hsub_m, hsub_p, hff, hstep, Nat.mul_add, Nat.mul_assoc, Int.natCast_add]
          -- Now ((k-1) - cI) * A0 - (k - cI) * A1 = ((k-1) - cI) * (F * R(m, p-1)) - A1!
          -- And since cI ≤ u, (k-1) - cI ≥ k - 1 - u = m ≥ 1!
          -- And R(m, p-1) ≥ R(m-1, p-1) by rookBoard_mono_left!
          have hmono : rookBoard (m - 1) (p - 1) ≤ rookBoard m (p - 1) :=
            rookBoard_mono_left (by omega)
          have hF_mono : fallingFact (k - 1) (u + 1) * rookBoard (m - 1) (p - 1) ≤
              m * (fallingFact (k - 1) u * rookBoard m (p - 1)) := by
            have hff : fallingFact (k - 1) (u + 1) = fallingFact (k - 1) u * m := rfl
            rw [hff]
            have h1 : fallingFact (k - 1) u * m * rookBoard (m - 1) (p - 1) =
                m * (fallingFact (k - 1) u * rookBoard (m - 1) (p - 1)) := by ac_rfl
            rw [h1]
            exact Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ hmono)
          have hA1_le_m : A1 ≤ (m : Int) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) := by
            rw [hA1_val]
            change ((fallingFact (k - 1) (u + 1) * rookBoard (k - 1 - (u + 1)) (r + 1 - (u + 1) - J.length) : Nat) : Int) ≤ _
            rw [hsub_m, hsub_p, ← Int.natCast_mul]
            exact Int.ofNat_le.mpr hF_mono
          have hcoeff : (m : Int) ≤ ((k - 1 : Nat) : Int) - cI := by omega
          have hmul_le : (m : Int) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) ≤
              (((k - 1 : Nat) : Int) - cI) * ((fallingFact (k - 1) u * rookBoard m (p - 1) : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right hcoeff (Int.natCast_nonneg _)
          have hmain : ((k : Int) - cI) * A1 ≤ (((k - 1 : Nat) : Int) - cI) * A0 := by
            rw [hA0_decomp, Int.mul_add]
            have hdiff : ((k : Int) - cI) * A1 = (((k - 1 : Nat) : Int) - cI) * A1 + A1 := by
              have hk1 : (k : Int) = ((k - 1 : Nat) : Int) + 1 := by omega
              rw [hk1]
              have hre : (((k - 1 : Nat) : Int) + 1 - cI) = (((k - 1 : Nat) : Int) - cI) + 1 := by omega
              rw [hre, Int.add_mul, Int.one_mul]
            omega
          have hsplit : (((k - 1 : Nat) : Int) - cI) * A0 = ((k - 1 : Nat) : Int) * A0 - cI * A0 :=
            Int.sub_mul _ _ _
          change 0 ≤ ((k - 1 : Nat) : Int) * A0 - (cI * A0 + ((k : Int) - cI - cJ) * A1)
          omega
        · -- I.length ≥ k - 1: A1 = 0!
          have hA1_zero : A1 = 0 := by
            dsimp only [A1]
            rw [diffIter_rookMoment k r J.length (I.length + 1) (by omega)]
            simp [hu]
          change 0 ≤ ((k - 1 : Nat) : Int) * A0 - (cI * A0 + ((k : Int) - cI - cJ) * A1)
          rw [hA1_zero, Int.mul_zero, Int.add_zero]
          by_cases hu0 : I.length ≤ k - 1
          · have hge : 0 ≤ ((k - 1 : Nat) : Int) - cI := by omega
            have h1 := Int.mul_nonneg hge hA0_nn
            rw [Int.sub_mul] at h1
            omega
          · have hA0_zero : A0 = 0 := by
              rw [hA0_eq, diffIter_rookMoment k r J.length I.length (by omega)]
              simp [hu0]
            rw [hA0_zero, Int.mul_zero, Int.mul_zero]
            exact Int.le_refl 0
      y_perm := fun L₁ L₂ h1 h2 heq => by
        unfold rookY
        rw [nodup_length_eq_of_equiv h1 h2 heq]
    }
  · have hsingle : ∀ i : Nat, rookY k r [i] = (rookNum k r : Int) := by
      intro i
      simp only [rookY, rookMoment, List.length_cons, List.length_nil, rookNum]
      have h1 : 1 ≤ k - 1 := by omega
      have h2 : 1 ≤ r + 1 := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      have hff : fallingFact (k - 1) 1 = k - 1 := by simp [fallingFact]
      have hsub1 : k - 1 - 1 = k - 2 := by omega
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hff, hsub1, hsub2]
    rw [sumR_congr (fun i _ => hsingle i), sumR_const_val, Int.mul_comm]

/-- At `k = 3`, the Rook-Placement bound reproduces `2 * (r + 1) / (r^2 + 3 * r + 3)` exactly. -/
theorem rook_matches_k3 (r : Nat) :
    rookNum 3 r = 2 * (r + 1) ∧ rookD 3 r = r * r + 3 * r + 3 := by
  have h1 : ∀ n : Nat, rookBoard 1 n = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [rookBoard_succ_succ, ih, rookBoard_zero_left]
  have h2 : ∀ n : Nat, rookBoard 2 n = n * n + n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [rookBoard_succ_succ, ih, h1 m]
      have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
  constructor
  · simp only [rookNum, h1]
  · simp only [rookD, h2]
    have hsq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

private theorem binom_zero_right_local (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_zero_local : ∀ n m : Nat, n < m → binom n m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, m + 1, h => by
    simp only [binom]
    rw [binom_gt_zero_local n m (by omega), binom_gt_zero_local n (m + 1) (by omega)]

private theorem binom_succ_mul_local (n m : Nat) :
    (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ k => simp [binom]
  | succ x ih =>
    cases m with
    | zero =>
      have hb1 : ∀ z, binom z 1 = z := by
        intro z; induction z with
        | zero => rfl
        | succ w ihw =>
          have hdef : binom (w + 1) 1 = binom w 0 + binom w 1 := rfl
          rw [hdef, binom_zero_right_local, ihw]; omega
      rw [Nat.zero_add, Nat.one_mul, hb1, binom_zero_right_local, Nat.mul_one]
    | succ k =>
      have hdef : binom (x + 1 + 1) (k + 1 + 1) =
          binom (x + 1) (k + 1) + binom (x + 1) (k + 1 + 1) := rfl
      rw [hdef, Nat.mul_add]
      have h1 := ih (k + 1)
      have h2 := ih k
      have hsplit : (k + 1 + 1) * binom (x + 1) (k + 1) =
          (k + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hpascal : binom (x + 1) (k + 1) = binom x k + binom x (k + 1) := rfl
      have hsum : (x + 1 + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsum]
      have hmul : (x + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom x k + (x + 1) * binom x (k + 1) := by
        rw [hpascal, Nat.mul_add]
      omega

private theorem binom_absorb_local :
    ∀ s a b : Nat, a + b = s → (b + 1) * binom (a + b) (b + 1) = a * binom (a + b) b := by
  intro s
  induction s with
  | zero =>
    intro a b h0
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ s ih =>
    intro a b h0
    cases a with
    | zero =>
      rw [Nat.zero_add, binom_gt_zero_local b (b + 1) (Nat.lt_succ_self b), Nat.mul_zero, Nat.zero_mul]
    | succ a1 =>
      have hs1 : a1 + 1 + b = (a1 + b) + 1 := by omega
      rw [hs1, binom_succ_mul_local (a1 + b) b]
      cases b with
      | zero =>
        rw [binom_zero_right_local, binom_zero_right_local]
      | succ b1 =>
        have hp : binom (a1 + (b1 + 1) + 1) (b1 + 1) =
            binom (a1 + (b1 + 1)) b1 + binom (a1 + (b1 + 1)) (b1 + 1) := rfl
        rw [hp, Nat.mul_add]
        have hrec := ih (a1 + 1) b1 (by omega)
        have hs2 : a1 + 1 + b1 = a1 + (b1 + 1) := by omega
        rw [hs2] at hrec
        have hsplit : (a1 + (b1 + 1) + 1) * binom (a1 + (b1 + 1)) (b1 + 1) =
            (a1 + 1) * binom (a1 + (b1 + 1)) (b1 + 1)
            + (b1 + 1) * binom (a1 + (b1 + 1)) (b1 + 1) := by
          have : a1 + (b1 + 1) + 1 = (a1 + 1) + (b1 + 1) := by omega
          rw [this, Nat.add_mul]
        omega

private theorem rookBoard_le_mul (m q : Nat) (hm : 3 ≤ m) (hq : 2 ≤ q) :
    rookBoard m q ≤ q * rookBoard (m - 1) q := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 3 := ⟨m - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 2 := ⟨q - 2, by omega⟩
  have hstep1 : rookBoard (a + 3) (b + 2) =
      rookBoard (a + 2) (b + 2) + (b + 2) * rookBoard (a + 2) (b + 1) :=
    rookBoard_step_left (b + 1) (a + 2)
  have hstep2 : rookBoard (a + 2) (b + 2) =
      rookBoard (a + 2) (b + 1) + (a + 2) * rookBoard (a + 1) (b + 1) := rfl
  have hstep3 : rookBoard (a + 2) (b + 1) =
      rookBoard (a + 1) (b + 1) + (b + 1) * rookBoard (a + 1) b :=
    rookBoard_step_left b (a + 1)
  have hmono : rookBoard (a + 1) b ≤ rookBoard (a + 1) (b + 1) :=
    rookBoard_mono_right (by omega)
  have h1 : rookBoard (a + 2) (b + 1) ≤ (b + 2) * rookBoard (a + 1) (b + 1) := by
    have hmul : (b + 1) * rookBoard (a + 1) b ≤ (b + 1) * rookBoard (a + 1) (b + 1) :=
      Nat.mul_le_mul_left (b + 1) hmono
    have hadd : (b + 2) * rookBoard (a + 1) (b + 1) =
        rookBoard (a + 1) (b + 1) + (b + 1) * rookBoard (a + 1) (b + 1) := by
      have hb2 : b + 2 = 1 + (b + 1) := by omega
      rw [hb2, Nat.add_mul, Nat.one_mul]
    omega
  have h2 : b + 2 ≤ (b + 1) * (a + 2) := by
    have ha2 : 2 ≤ a + 2 := by omega
    have hmul : (b + 1) * 2 ≤ (b + 1) * (a + 2) := Nat.mul_le_mul_left (b + 1) ha2
    omega
  have h3 : rookBoard (a + 2) (b + 1) ≤ (b + 1) * ((a + 2) * rookBoard (a + 1) (b + 1)) := by
    have hmul := Nat.mul_le_mul_right (rookBoard (a + 1) (b + 1)) h2
    rw [Nat.mul_assoc] at hmul
    exact Nat.le_trans h1 hmul
  have h4 : (b + 2) * rookBoard (a + 2) (b + 1) ≤ (b + 1) * rookBoard (a + 2) (b + 2) := by
    rw [hstep2, Nat.mul_add]
    have hsplit : (b + 2) * rookBoard (a + 2) (b + 1) =
        (b + 1) * rookBoard (a + 2) (b + 1) + rookBoard (a + 2) (b + 1) := by
      have hb2 : b + 2 = (b + 1) + 1 := by omega
      rw [hb2, Nat.add_mul, Nat.one_mul]
    omega
  have hsub : a + 3 - 1 = a + 2 := by omega
  rw [hsub, hstep1]
  have hsplit2 : (b + 2) * rookBoard (a + 2) (b + 2) =
      rookBoard (a + 2) (b + 2) + (b + 1) * rookBoard (a + 2) (b + 2) := by
    have hb2 : b + 2 = 1 + (b + 1) := by omega
    rw [hb2, Nat.add_mul, Nat.one_mul]
  omega

/-- **Strict Dominance of Rook-Placement over the Binomial Barrier (`rook_strictly_beats_binomial`)**:
    For EVERY `k ≥ 4` and EVERY `r ≥ 2`:
    `R(k, r) > (k - 1) * C(r + k - 2, k - 2) / ((k - 1) * C(r + k - 1, k - 1) + 1)`. -/
theorem rook_strictly_beats_binomial (k r : Nat) (hk : 4 ≤ k) (hr : 2 ≤ r) :
    sharpNum k r * rookD k r < rookNum k r * sharpD k r := by
  let m := k - 1
  have hm : 3 ≤ m := by omega
  have hkm1 : k - 1 = m := rfl
  have hkm2 : k - 2 = m - 1 := by omega
  have hrk1 : r + k - 1 = r + m := by omega
  have hrk2 : r + k - 2 = r + m - 1 := by omega
  have hpas : binom (r + m) m = binom (r + m - 1) (m - 1) + binom (r + m - 1) m := by
    have hdef : binom ((r + m - 1) + 1) ((m - 1) + 1) =
        binom (r + m - 1) (m - 1) + binom (r + m - 1) ((m - 1) + 1) := rfl
    have h1 : (r + m - 1) + 1 = r + m := by omega
    have h2 : (m - 1) + 1 = m := by omega
    rw [h1, h2] at hdef
    exact hdef
  have habs_mr : m * binom (r + m - 1) m = r * binom (r + m - 1) (m - 1) := by
    have h := binom_absorb_local (r + (m - 1)) r (m - 1) rfl
    have hm1 : m - 1 + 1 = m := by omega
    have hrm : r + (m - 1) = r + m - 1 := by omega
    rw [hm1, hrm] at h
    exact h
  unfold sharpNum sharpD rookNum rookD
  rw [hkm1, hkm2, hrk1, hrk2, hpas]
  have hrook_step : rookBoard m (r + 1) = rookBoard m r + m * rookBoard (m - 1) r := by
    have h := rookBoard_succ_succ (m - 1) r
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at h
    exact h
  rw [hrook_step]
  have hR_le : rookBoard m r ≤ r * rookBoard (m - 1) r := rookBoard_le_mul m r hm hr
  let C := binom (r + m - 1) (m - 1)
  let R1 := rookBoard (m - 1) r
  let R0 := rookBoard m r
  have hpos1 : 1 ≤ m * R1 := Nat.mul_pos (by omega) (rookBoard_pos (m - 1) r)
  have hRHS_eq : m * R1 * (m * (C + binom (r + m - 1) m) + 1) =
      m * C * (r * R1 + m * R1) + m * R1 := by
    rw [Nat.mul_add m C, habs_mr, Nat.mul_add (m * R1), Nat.mul_one, Nat.mul_add (m * R1)]
    have e1 : m * R1 * (m * C) = m * C * (m * R1) := by ac_rfl
    have e2 : m * R1 * (r * C) = m * C * (r * R1) := by ac_rfl
    rw [e1, e2, Nat.mul_add (m * C)]
    omega
  change m * C * (R0 + m * R1) < m * R1 * (m * (C + binom (r + m - 1) m) + 1)
  rw [hRHS_eq]
  have hle_mul : m * C * (R0 + m * R1) ≤ m * C * (r * R1 + m * R1) :=
    Nat.mul_le_mul_left (m * C) (Nat.add_le_add_right hR_le (m * R1))
  omega

/-- Concrete sanity check on Rook values and Rook Transpose Duality. -/
theorem rook_concrete_values :
    rookNum 3 2 = 6 ∧ rookD 3 2 = 13 ∧
    rookNum 3 3 = 8 ∧ rookD 3 3 = 21 ∧
    rookNum 4 2 = 21 ∧ rookD 4 2 = 34 ∧
    rookNum 4 3 = 39 ∧ rookD 4 3 = 73 ∧
    rookNum 5 2 = 52 ∧ rookD 5 2 = 73 ∧
    rookNum 6 2 = 105 ∧ rookD 6 2 = 136 ∧
    rookD 4 1 = rookD 3 2 ∧ rookD 5 2 = rookD 4 3 := by
  decide

/-! ## Section 4. Reflective Shifted-Template & Multi-Dimensional Følner Engine -/

/-- A single lifted `k`-AP template `w * ((k-1)*atom(I, J) - ∑_{j<k} atomMulX(I, J, a0 + j*d0))`. -/
structure SATemplate where
  w : Nat
  a0 : Nat
  d0 : Nat
  I : List Nat
  J : List Nat
  deriving Repr

def shiftList (t s : Nat) (L : List Nat) : List Nat :=
  L.map (fun o => t + o * s)

def evalTemplate (k : Nat) (y : List Nat → Int) (t s : Nat) (tpl : SATemplate) : Int :=
  (tpl.w : Int) *
    (((k - 1 : Nat) : Int) * saAtom y (shiftList t s tpl.I) (shiftList t s tpl.J)
     - sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J)
         (t + (tpl.a0 + j * tpl.d0) * s)))

def evalTemplates (k : Nat) (y : List Nat → Int) (t s : Nat) : List SATemplate → Int
  | [] => 0
  | tpl :: rest => evalTemplate k y t s tpl + evalTemplates k y t s rest

def listNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodupBool xs

def listDisjointBool (A B : List Nat) : Bool :=
  A.all (fun x => !(B.elem x))

def validTemplateBool (k r M : Nat) (tpl : SATemplate) : Bool :=
  (0 < tpl.d0) &&
  (tpl.a0 + (k - 1) * tpl.d0 ≤ M) &&
  listNodupBool tpl.I &&
  listNodupBool tpl.J &&
  listDisjointBool tpl.I tpl.J &&
  (tpl.I.all (fun x => x ≤ M)) &&
  (tpl.J.all (fun x => x ≤ M)) &&
  (tpl.I.length + tpl.J.length ≤ r)

def validTemplatesBool (k r M : Nat) (ts : List SATemplate) : Bool :=
  ts.all (validTemplateBool k r M)

private theorem listNodupBool_sound : ∀ L : List Nat, listNodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupBool_sound xs h.2⟩
    intro hmem
    have : xs.elem x = true := List.elem_eq_true_of_mem hmem
    rw [h.1] at this; cases this

private theorem listDisjointBool_sound {A B : List Nat} (h : listDisjointBool A B = true) :
    ∀ x ∈ A, x ∉ B := by
  intro x hx hmem
  have h1 := List.all_eq_true.mp h x hx
  simp only [Bool.not_eq_true'] at h1
  have h2 : B.elem x = true := List.elem_eq_true_of_mem hmem
  rw [h1] at h2; cases h2

private theorem shift_inj {t s : Nat} (hs : 1 ≤ s) {a b : Nat} (h : t + a * s = t + b * s) :
    a = b := by
  have hmul : a * s = b * s := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private theorem nodup_shiftList {t s : Nat} (hs : 1 ≤ s) {L : List Nat} (hnd : L.Nodup) :
    (shiftList t s L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have ha := (List.nodup_cons.mp hnd).1
    have hxs := (List.nodup_cons.mp hnd).2
    refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hbeq⟩ := hmem
    exact ha (shift_inj hs hbeq ▸ hb)

private theorem evalTemplate_nonneg {k r N D M t s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (ht : t + M * s < N)
    {tpl : SATemplate} (hv : validTemplateBool k r M tpl = true) :
    0 ≤ evalTemplate k y t s tpl := by
  simp only [validTemplateBool, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hd0, haM⟩, hInd⟩, hJnd⟩, hdisj⟩, hIM⟩, hJM⟩, hlen⟩ := hv
  have hI_nd : tpl.I.Nodup := listNodupBool_sound tpl.I hInd
  have hJ_nd : tpl.J.Nodup := listNodupBool_sound tpl.J hJnd
  have hIJ : ∀ x ∈ tpl.I, x ∉ tpl.J := listDisjointBool_sound hdisj
  have hI_lt : ∀ x ∈ shiftList t s tpl.I, x < N := by
    intro x hx
    simp only [shiftList, List.mem_map] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    have hoM : o ≤ M := of_decide_eq_true (List.all_eq_true.mp hIM o ho)
    have hmul : o * s ≤ M * s := Nat.mul_le_mul_right s hoM
    omega
  have hJ_lt : ∀ x ∈ shiftList t s tpl.J, x < N := by
    intro x hx
    simp only [shiftList, List.mem_map] at hx
    obtain ⟨o, ho, rfl⟩ := hx
    have hoM : o ≤ M := of_decide_eq_true (List.all_eq_true.mp hJM o ho)
    have hmul : o * s ≤ M * s := Nat.mul_le_mul_right s hoM
    omega
  have hdisj_s : ∀ x ∈ shiftList t s tpl.I, x ∉ shiftList t s tpl.J := by
    intro x hx hmem
    simp only [shiftList, List.mem_map] at hx hmem
    obtain ⟨o1, ho1, rfl⟩ := hx
    obtain ⟨o2, ho2, heq⟩ := hmem
    exact hIJ o1 ho1 (shift_inj hs heq ▸ ho2)
  have hds_pos : 0 < tpl.d0 * s := Nat.mul_pos hd0 hs
  have hbound : (t + tpl.a0 * s) + (k - 1) * (tpl.d0 * s) < N := by
    have heq : tpl.a0 * s + (k - 1) * (tpl.d0 * s) = (tpl.a0 + (k - 1) * tpl.d0) * s := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hmul : (tpl.a0 + (k - 1) * tpl.d0) * s ≤ M * s := Nat.mul_le_mul_right s haM
    omega
  have hap := h.ap_lift_nonneg (t + tpl.a0 * s) (tpl.d0 * s)
    (shiftList t s tpl.I) (shiftList t s tpl.J) hds_pos hbound
    (nodup_shiftList hs hI_nd) (nodup_shiftList hs hJ_nd) hI_lt hJ_lt hdisj_s
    (by simp only [shiftList, List.length_map]; exact hlen)
  have hcongr : sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J)
        ((t + tpl.a0 * s) + j * (tpl.d0 * s))) =
      sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J)
        (t + (tpl.a0 + j * tpl.d0) * s)) := by
    apply sumR_congr
    intro j _
    have heq : (t + tpl.a0 * s) + j * (tpl.d0 * s) = t + (tpl.a0 + j * tpl.d0) * s := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [heq]
  rw [hcongr] at hap
  unfold evalTemplate
  exact Int.mul_nonneg (Int.natCast_nonneg tpl.w) hap

private theorem evalTemplates_nonneg {k r N D M t s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (ht : t + M * s < N)
    {ts : List SATemplate} (hv : validTemplatesBool k r M ts = true) :
    0 ≤ evalTemplates k y t s ts := by
  induction ts with
  | nil => exact Int.le_refl 0
  | cons tpl rest ih =>
    simp only [validTemplatesBool, List.all_cons, Bool.and_eq_true] at hv
    simp only [evalTemplates]
    have h1 := evalTemplate_nonneg h hs ht hv.1
    have h2 := ih hv.2
    omega

/-! ### Exact Expansion of Templates into Normalized Shifted-to-0 Patterns -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertSorted x ys

def sortDedup : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

private theorem mem_insertSorted (x a : Nat) (L : List Nat) :
    a ∈ insertSorted x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · split
      · next hnotlt hxy =>
        subst hxy
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h
          cases h with
          | inl h1 => exact Or.inl h1
          | inr h2 => exact h2
      · simp only [List.mem_cons, ih]
        constructor
        · intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)
        · intro h
          cases h with
          | inl h1 => exact Or.inr (Or.inl h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact Or.inl h3
            | inr h4 => exact Or.inr (Or.inr h4)

private theorem mem_sortDedup (a : Nat) (L : List Nat) :
    a ∈ sortDedup L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih =>
    simp only [sortDedup, mem_insertSorted, ih, List.mem_cons]

private def StrictSorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictSorted xs

private theorem nodup_of_strictSorted : ∀ L : List Nat, StrictSorted L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, ⟨hlt, hxs⟩ =>
    List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl x (hlt x hmem), nodup_of_strictSorted xs hxs⟩

private theorem strictSorted_insertSorted (x : Nat) :
    ∀ L : List Nat, StrictSorted L → StrictSorted (insertSorted x L)
  | [], _ => ⟨fun _ h => by simp at h, trivial⟩
  | y :: ys, ⟨hy, hys⟩ => by
    simp only [insertSorted]
    split
    · next hxy =>
      refine ⟨?_, ⟨hy, hys⟩⟩
      intro z hz
      simp only [List.mem_cons] at hz
      cases hz with
      | inl h => rw [h]; exact hxy
      | inr h => exact Nat.lt_trans hxy (hy z h)
    · split
      · exact ⟨hy, hys⟩
      · next hnotlt hnotEq =>
        refine ⟨?_, strictSorted_insertSorted x ys hys⟩
        intro z hz
        rw [mem_insertSorted] at hz
        cases hz with
        | inl h => rw [h]; omega
        | inr h => exact hy z h

private theorem strictSorted_sortDedup : ∀ L : List Nat, StrictSorted (sortDedup L)
  | [] => trivial
  | x :: xs => strictSorted_insertSorted x (sortDedup xs) (strictSorted_sortDedup xs)

private theorem nodup_sortDedup (L : List Nat) : (sortDedup L).Nodup :=
  nodup_of_strictSorted (sortDedup L) (strictSorted_sortDedup L)

private theorem head_le_of_strictSorted : ∀ L : List Nat, StrictSorted L →
    ∀ x ∈ L, L.head! ≤ x
  | [], _, _, h => by simp at h
  | a :: xs, ⟨hlt, _⟩, x, hx => by
    change a ≤ x
    simp only [List.mem_cons] at hx
    cases hx with
    | inl h => rw [h]; exact Nat.le_refl a
    | inr h => exact Nat.le_of_lt (hlt x h)

/-- Expand `c * saAtom y I J` into a flat list of `(offset_list, coeff)` pairs. -/
def expandAtomList (I : List Nat) : List Nat → Int → List (List Nat × Int)
  | [], c => [(I, c)]
  | j :: js, c => expandAtomList I js c ++ expandAtomList (j :: I) js (-c)

def expandAtomMulX (I J : List Nat) (e : Nat) (c : Int) : List (List Nat × Int) :=
  if I.elem e then expandAtomList I J c
  else if J.elem e then []
  else expandAtomList (e :: I) J c

def expandRangeMulX (I J : List Nat) (a0 d0 : Nat) (c : Int) : Nat → List (List Nat × Int)
  | 0 => []
  | n + 1 => expandRangeMulX I J a0 d0 c n ++ expandAtomMulX I J (a0 + n * d0) c

def expandOneTemplate (k : Nat) (tpl : SATemplate) : List (List Nat × Int) :=
  expandAtomList tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int))
  ++ expandRangeMulX tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k

def expandTemplates (k : Nat) : List SATemplate → List (List Nat × Int)
  | [] => []
  | tpl :: rest => expandOneTemplate k tpl ++ expandTemplates k rest

def evalTermList (y : List Nat → Int) (t s : Nat) : List (List Nat × Int) → Int
  | [] => 0
  | (S, c) :: rest => c * y (shiftList t s S) + evalTermList y t s rest

private theorem evalTermList_append (y : List Nat → Int) (t s : Nat)
    (L₁ L₂ : List (List Nat × Int)) :
    evalTermList y t s (L₁ ++ L₂) = evalTermList y t s L₁ + evalTermList y t s L₂ := by
  induction L₁ with
  | nil => simp [evalTermList]
  | cons p ps ih =>
    cases p with
    | mk S c =>
      simp only [List.cons_append, evalTermList, ih]
      omega

private theorem evalTermList_expandAtomList (y : List Nat → Int) (t s : Nat) :
    ∀ J I : List Nat, ∀ c : Int,
      evalTermList y t s (expandAtomList I J c) =
        c * saAtom y (shiftList t s I) (shiftList t s J) := by
  intro J
  induction J with
  | nil =>
    intro I c
    simp [expandAtomList, evalTermList, saAtom, shiftList]
  | cons j js ih =>
    intro I c
    simp only [expandAtomList, evalTermList_append, shiftList, List.map_cons, saAtom]
    rw [ih I c, ih (j :: I) (-c)]
    simp only [shiftList, List.map_cons, Int.neg_mul, Int.mul_sub]
    omega

private theorem elem_eq_true_iff_local (L : List Nat) (e : Nat) :
    L.elem e = true ↔ e ∈ L :=
  ⟨List.mem_of_elem_eq_true, List.elem_eq_true_of_mem⟩

private theorem evalTermList_expandAtomMulX (y : List Nat → Int) {t s : Nat} (hs : 1 ≤ s)
    (I J : List Nat) (e : Nat) (c : Int) :
    evalTermList y t s (expandAtomMulX I J e c) =
      c * saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s) := by
  unfold expandAtomMulX saAtomMulX
  have hmemI : (I.elem e = true) ↔ (t + e * s ∈ shiftList t s I) := by
    rw [elem_eq_true_iff_local]
    simp only [shiftList, List.mem_map]
    constructor
    · intro h; exact ⟨e, h, rfl⟩
    · intro ⟨o, ho, heq⟩; rw [← shift_inj hs heq]; exact ho
  have hmemJ : (J.elem e = true) ↔ (t + e * s ∈ shiftList t s J) := by
    rw [elem_eq_true_iff_local]
    simp only [shiftList, List.mem_map]
    constructor
    · intro h; exact ⟨e, h, rfl⟩
    · intro ⟨o, ho, heq⟩; rw [← shift_inj hs heq]; exact ho
  by_cases hI : t + e * s ∈ shiftList t s I
  · have hIb : I.elem e = true := hmemI.mpr hI
    simp only [hIb, hI, ↓reduceIte]
    exact evalTermList_expandAtomList y t s J I c
  · have hIb : I.elem e = false := by
      cases hc : I.elem e with
      | false => rfl
      | true => exact absurd (hmemI.mp hc) hI
    simp only [hIb, hI, ↓reduceIte, Bool.false_eq_true]
    by_cases hJ : t + e * s ∈ shiftList t s J
    · have hJb : J.elem e = true := hmemJ.mpr hJ
      simp only [hJb, hJ, ↓reduceIte, evalTermList, Int.mul_zero]
    · have hJb : J.elem e = false := by
        cases hc : J.elem e with
        | false => rfl
        | true => exact absurd (hmemJ.mp hc) hJ
      simp only [hJb, hJ, ↓reduceIte, Bool.false_eq_true]
      rw [evalTermList_expandAtomList y t s J (e :: I) c]
      rfl

private theorem evalTermList_expandRangeMulX (y : List Nat → Int) {t s : Nat} (hs : 1 ≤ s)
    (I J : List Nat) (a0 d0 : Nat) (c : Int) :
    ∀ k : Nat,
      evalTermList y t s (expandRangeMulX I J a0 d0 c k) =
        c * sumR k (fun j => saAtomMulX y (shiftList t s I) (shiftList t s J)
          (t + (a0 + j * d0) * s)) := by
  intro k
  induction k with
  | zero => simp [expandRangeMulX, evalTermList, sumR]
  | succ m ih =>
    simp only [expandRangeMulX, evalTermList_append, ih, sumR, Int.mul_add]
    rw [evalTermList_expandAtomMulX y hs I J (a0 + m * d0) c]

private theorem evalTermList_expandTemplates (k : Nat) (y : List Nat → Int) {t s : Nat}
    (hs : 1 ≤ s) (ts : List SATemplate) :
    evalTermList y t s (expandTemplates k ts) = evalTemplates k y t s ts := by
  induction ts with
  | nil => rfl
  | cons tpl rest ih =>
    simp only [expandTemplates, evalTermList_append, evalTemplates, ih]
    unfold expandOneTemplate evalTemplate
    rw [evalTermList_append, evalTermList_expandAtomList, evalTermList_expandRangeMulX y hs]
    rw [Int.mul_sub, Int.neg_mul, Int.mul_assoc]
    omega

/-- Track invariant on all terms produced by `expandTemplates`: every `S` is `Nodup`,
    has `S.length ≤ r + 1`, and `∀ x ∈ S, x ≤ M`. -/
private def TermWellFormed (r M : Nat) (L : List (List Nat × Int)) : Prop :=
  ∀ p ∈ L, p.1.Nodup ∧ p.1.length ≤ r + 1 ∧ ∀ x ∈ p.1, x ≤ M

private theorem wf_append {r M : Nat} {L₁ L₂ : List (List Nat × Int)}
    (h1 : TermWellFormed r M L₁) (h2 : TermWellFormed r M L₂) :
    TermWellFormed r M (L₁ ++ L₂) := by
  intro p hp
  rw [List.mem_append] at hp
  cases hp with
  | inl h => exact h1 p h
  | inr h => exact h2 p h

private theorem wf_expandAtomList {r M : Nat} :
    ∀ J I : List Nat, ∀ c : Int,
      I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      I.length + J.length ≤ r + 1 →
      (∀ x ∈ I, x ≤ M) → (∀ x ∈ J, x ≤ M) →
      TermWellFormed r M (expandAtomList I J c) := by
  intro J
  induction J with
  | nil =>
    intro I c hI _ _ hlen hIM _
    intro p hp
    simp only [expandAtomList, List.mem_singleton] at hp
    rw [hp]
    exact ⟨hI, by simpa using hlen, hIM⟩
  | cons j js ih =>
    intro I c hI hJ hdisj hlen hIM hJM
    have hj_not : j ∉ js := (List.nodup_cons.mp hJ).1
    have hjs_nd : js.Nodup := (List.nodup_cons.mp hJ).2
    have hj_notI : j ∉ I := fun hmem => hdisj j hmem (List.mem_cons_self ..)
    have hdisj1 : ∀ x ∈ I, x ∉ js := fun x hx hmem => hdisj x hx (List.mem_cons_of_mem j hmem)
    have hdisj2 : ∀ x ∈ j :: I, x ∉ js := by
      intro x hx hmem
      simp only [List.mem_cons] at hx
      cases hx with
      | inl h => exact hj_not (h ▸ hmem)
      | inr h => exact hdisj1 x h hmem
    have hjM : j ≤ M := hJM j (List.mem_cons_self ..)
    have hjsM : ∀ x ∈ js, x ≤ M := fun x hx => hJM x (List.mem_cons_of_mem j hx)
    have hIM2 : ∀ x ∈ j :: I, x ≤ M := by
      intro x hx; simp only [List.mem_cons] at hx
      cases hx with
      | inl h => rw [h]; exact hjM
      | inr h => exact hIM x h
    simp only [expandAtomList]
    exact wf_append
      (ih I c hI hjs_nd hdisj1 (by simp only [List.length_cons] at hlen; omega) hIM hjsM)
      (ih (j :: I) (-c) (List.nodup_cons.mpr ⟨hj_notI, hI⟩) hjs_nd hdisj2
        (by simp only [List.length_cons] at hlen ⊢; omega) hIM2 hjsM)

private theorem wf_expandTemplates {k r M : Nat} {ts : List SATemplate}
    (hv : validTemplatesBool k r M ts = true) :
    TermWellFormed r M (expandTemplates k ts) := by
  induction ts with
  | nil => intro p hp; simp [expandTemplates] at hp
  | cons tpl rest ih =>
    simp only [validTemplatesBool, List.all_cons, Bool.and_eq_true] at hv
    simp only [expandTemplates]
    refine wf_append ?_ (ih hv.2)
    have ht := hv.1
    simp only [validTemplateBool, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨hd0, haM⟩, hInd⟩, hJnd⟩, hdisj⟩, hIM⟩, hJM⟩, hlen⟩ := ht
    have hI_nd := listNodupBool_sound tpl.I hInd
    have hJ_nd := listNodupBool_sound tpl.J hJnd
    have hIJ := listDisjointBool_sound hdisj
    have hIM' : ∀ x ∈ tpl.I, x ≤ M := fun x hx => of_decide_eq_true (List.all_eq_true.mp hIM x hx)
    have hJM' : ∀ x ∈ tpl.J, x ≤ M := fun x hx => of_decide_eq_true (List.all_eq_true.mp hJM x hx)
    unfold expandOneTemplate
    refine wf_append (wf_expandAtomList tpl.J tpl.I _ hI_nd hJ_nd hIJ (by omega) hIM' hJM') ?_
    have hrange : ∀ n : Nat, n ≤ k →
        TermWellFormed r M (expandRangeMulX tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) n) := by
      intro n
      induction n with
      | zero => intro _; intro p hp; simp [expandRangeMulX] at hp
      | succ m ihm =>
        intro hm
        simp only [expandRangeMulX]
        refine wf_append (ihm (by omega)) ?_
        unfold expandAtomMulX
        let e := tpl.a0 + m * tpl.d0
        have heM : e ≤ M := by
          have h1 : m * tpl.d0 ≤ (k - 1) * tpl.d0 := Nat.mul_le_mul_right tpl.d0 (by omega)
          omega
        cases hI : tpl.I.elem e with
        | true =>
          simp only [↓reduceIte]
          exact wf_expandAtomList tpl.J tpl.I _ hI_nd hJ_nd hIJ (by omega) hIM' hJM'
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hJ : tpl.J.elem e with
          | true =>
            simp only [↓reduceIte]; intro p hp; simp at hp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have heI : e ∉ tpl.I := fun hmem => by
              have h1 := List.elem_eq_true_of_mem hmem; rw [hI] at h1; cases h1
            have heJ : e ∉ tpl.J := fun hmem => by
              have h1 := List.elem_eq_true_of_mem hmem; rw [hJ] at h1; cases h1
            have hdisj' : ∀ x ∈ e :: tpl.I, x ∉ tpl.J := by
              intro x hx
              simp only [List.mem_cons] at hx
              cases hx with
              | inl h => rw [h]; exact heJ
              | inr h => exact hIJ x h
            have hIM2 : ∀ x ∈ e :: tpl.I, x ≤ M := by
              intro x hx; simp only [List.mem_cons] at hx
              cases hx with
              | inl h => rw [h]; exact heM
              | inr h => exact hIM' x h
            exact wf_expandAtomList tpl.J (e :: tpl.I) _
              (List.nodup_cons.mpr ⟨heI, hI_nd⟩) hJ_nd hdisj'
              (by simp only [List.length_cons]; omega) hIM2 hJM'
    exact hrange k (Nat.le_refl k)

/-! ### 3-AP Zeroing Filter, Pattern Aggregation, and Shift-Sum Approximation -/

def has3APBool (S : List Nat) : Bool :=
  S.any (fun a => S.any (fun b => (a < b) && S.elem (2 * b - a)))

private theorem has3APBool_sound {S : List Nat} (h : has3APBool S = true) :
    ∃ a d : Nat, 0 < d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S := by
  unfold has3APBool at h
  rw [List.any_eq_true] at h
  obtain ⟨a, ha, hb⟩ := h
  rw [List.any_eq_true] at hb
  obtain ⟨b, hb_mem, hcond⟩ := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hc : 2 * b - a ∈ S := List.mem_of_elem_eq_true hcond.2
  refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
  · have : a + (b - a) = b := by omega
    rw [this]; exact hb_mem
  · have : a + 2 * (b - a) = 2 * b - a := by omega
    rw [this]; exact hc

def shift0 : List Nat → List Nat
  | [] => []
  | h :: rest => (h :: rest).map (fun x => x - h)

def maxEl : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxEl xs)

private theorem mem_le_maxEl : ∀ L : List Nat, ∀ x ∈ L, x ≤ maxEl L
  | [], _, h => by simp at h
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [maxEl]
    cases hx with
    | inl h => rw [h]; exact Nat.le_max_left a (maxEl xs)
    | inr h => exact Nat.le_trans (mem_le_maxEl xs x h) (Nat.le_max_right a (maxEl xs))

private theorem maxEl_le_of_all {M : Nat} : ∀ L : List Nat, (∀ x ∈ L, x ≤ M) → maxEl L ≤ M
  | [], _ => Nat.zero_le M
  | a :: xs, h => by
    simp only [maxEl]
    have h1 : a ≤ M := h a (List.mem_cons_self ..)
    have h2 : maxEl xs ≤ M := maxEl_le_of_all xs (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Canonical full-interval pattern sum on `[0, N)`:
    `patSum N s y p = ∑_{u < N} (if u + maxEl p * s < N then y (shiftList u s p) else 0)`. -/
def patSum (N s : Nat) (y : List Nat → Int) (p : List Nat) : Int :=
  sumR N (fun u => if u + maxEl p * s < N then y (shiftList u s p) else 0)

private theorem patSum_nil {k r N D s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) :
    patSum N s y [] = (N : Int) * (D : Int) := by
  unfold patSum
  have h1 : sumR N (fun u => if u + maxEl [] * s < N then y (shiftList u s []) else 0) =
      sumR N (fun _ => (D : Int)) := by
    apply sumR_congr
    intro u hu
    simp only [maxEl, Nat.zero_mul, Nat.add_zero, hu, ↓reduceIte, shiftList, List.map_nil, h.y_empty]
  rw [h1, sumR_const_val]

private theorem patSum_zero_singleton (N s : Nat) (y : List Nat → Int) :
    patSum N s y [0] = sumR N (fun i => y [i]) := by
  unfold patSum
  apply sumR_congr
  intro u hu
  have hm0 : maxEl [0] = 0 := rfl
  rw [hm0]
  simp only [Nat.zero_mul, Nat.add_zero, hu, ↓reduceIte, shiftList, List.map_cons, List.map_nil]

private theorem patSum_bounds {k r N D s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) {p : List Nat}
    (hnd : p.Nodup) (hlen : p.length ≤ r + 1) :
    0 ≤ patSum N s y p ∧ patSum N s y p ≤ (N : Int) * (D : Int) := by
  unfold patSum
  constructor
  · apply sumR_nonneg
    intro u _
    by_cases hlt : u + maxEl p * s < N
    · simp only [hlt, ↓reduceIte]
      refine h.y_nonneg (nodup_shiftList hs hnd) ?_ (by simp [shiftList, hlen])
      intro x hx
      simp only [shiftList, List.mem_map] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      have hle : o * s ≤ maxEl p * s := Nat.mul_le_mul_right s (mem_le_maxEl p o ho)
      omega
    · simp only [hlt, ↓reduceIte]; exact Int.le_refl 0
  · rw [← sumR_const_val N (D : Int)]
    apply sumR_le_sumR
    intro u _
    by_cases hlt : u + maxEl p * s < N
    · simp only [hlt, ↓reduceIte]
      refine h.y_le_D (shiftList u s p) (nodup_shiftList hs hnd) ?_ (by simp [shiftList, hlen])
      intro x hx
      simp only [shiftList, List.mem_map] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      have hle : o * s ≤ maxEl p * s := Nat.mul_le_mul_right s (mem_le_maxEl p o ho)
      omega
    · simp only [hlt, ↓reduceIte]; exact Int.natCast_nonneg D

/-- Core shift-approximation lemma: for any `S` with `S.Nodup`, `S.length ≤ r + 1`, `∀ x ∈ S, x ≤ M`,
    the truncated sum `∑_{t < N - M*s} y(shift t s S)` equals `patSum N s y (shift0 (sortDedup S))`
    up to an additive gap in `[0, M * s * D]`. -/
private theorem shift_sum_approx_patSum {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N)
    {S : List Nat} (hnd : S.Nodup) (hlen : S.length ≤ r + 1) (hSM : ∀ x ∈ S, x ≤ M) :
    0 ≤ patSum N s y (shift0 (sortDedup S)) - sumR (N - M * s) (fun t => y (shiftList t s S)) ∧
    patSum N s y (shift0 (sortDedup S)) - sumR (N - M * s) (fun t => y (shiftList t s S)) ≤
      (M : Int) * (s : Int) * (D : Int) := by
  let S' := sortDedup S
  have hS'_ss : StrictSorted S' := strictSorted_sortDedup S
  have hS'_nd : S'.Nodup := nodup_sortDedup S
  have hS'_mem : ∀ x, x ∈ S ↔ x ∈ S' := fun x => (mem_sortDedup x S).symm
  have hS'_len : S'.length ≤ r + 1 := by
    rw [← nodup_length_eq_of_equiv hnd hS'_nd hS'_mem]; exact hlen
  have hS'_M : ∀ x ∈ S', x ≤ M := fun x hx => hSM x ((hS'_mem x).mpr hx)
  have hperm_t : ∀ t, y (shiftList t s S) = y (shiftList t s S') := by
    intro t
    refine h.y_perm _ _ (nodup_shiftList hs hnd) (nodup_shiftList hs hS'_nd) ?_
    intro z
    simp only [shiftList, List.mem_map]
    constructor
    · intro ⟨o, ho, hEq⟩; exact ⟨o, (hS'_mem o).mp ho, hEq⟩
    · intro ⟨o, ho, hEq⟩; exact ⟨o, (hS'_mem o).mpr ho, hEq⟩
  rw [sumR_congr (fun t _ => hperm_t t)]
  change 0 ≤ patSum N s y (shift0 S') - sumR (N - M * s) (fun t => y (shiftList t s S')) ∧
         patSum N s y (shift0 S') - sumR (N - M * s) (fun t => y (shiftList t s S')) ≤
           (M : Int) * (s : Int) * (D : Int)
  cases hS'_eq : S' with
  | nil =>
    simp only [shift0]
    rw [patSum_nil h]
    have h0 : sumR (N - M * s) (fun t => y (shiftList t s [])) = ((N - M * s : Nat) : Int) * (D : Int) := by
      have hc : sumR (N - M * s) (fun t => y (shiftList t s [])) = sumR (N - M * s) (fun _ => (D : Int)) :=
        sumR_congr (fun _ _ => by simp [shiftList, h.y_empty])
      rw [hc, sumR_const_val]
    rw [h0]
    have hdiff : (N : Int) - ((N - M * s : Nat) : Int) = (M : Int) * (s : Int) := by
      rw [← Int.natCast_mul]; omega
    have hsub : (N : Int) * (D : Int) - ((N - M * s : Nat) : Int) * (D : Int) =
        ((N : Int) - ((N - M * s : Nat) : Int)) * (D : Int) := (Int.sub_mul _ _ _).symm
    rw [hsub, hdiff]
    exact ⟨Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg s)) (Int.natCast_nonneg D),
      Int.le_refl _⟩
  | cons a rest =>
    rw [hS'_eq] at hS'_ss hS'_nd hS'_len hS'_M
    let p := shift0 (a :: rest)
    have ha_le : ∀ x ∈ a :: rest, a ≤ x := head_le_of_strictSorted (a :: rest) hS'_ss
    have haM : a ≤ M := hS'_M a (List.mem_cons_self ..)
    have hp_max : a + maxEl p ≤ M := by
      have hle : maxEl p ≤ M - a := by
        apply maxEl_le_of_all
        intro z hz
        simp only [p, shift0, List.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        have h1 := hS'_M x hx
        have h2 := ha_le x hx
        omega
      omega
    have hp_nd : p.Nodup := by
      have hinj : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, a ≤ x) → (L.map (fun x => x - a)).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons u us ih =>
          intro hnd_u hge_u
          have hu := (List.nodup_cons.mp hnd_u).1
          have hus := (List.nodup_cons.mp hnd_u).2
          refine List.nodup_cons.mpr ⟨?_, ih hus (fun x hx => hge_u x (List.mem_cons_of_mem u hx))⟩
          intro hmem
          simp only [List.mem_map] at hmem
          obtain ⟨v, hv, hveq⟩ := hmem
          have h1 := hge_u u (List.mem_cons_self ..)
          have h2 := hge_u v (List.mem_cons_of_mem u hv)
          have heq : v = u := by omega
          exact hu (heq ▸ hv)
      exact hinj (a :: rest) hS'_nd ha_le
    have hp_len : p.length ≤ r + 1 := by simp only [p, shift0, List.length_map]; exact hS'_len
    have hshift_eq : ∀ t : Nat, shiftList t s (a :: rest) = shiftList (t + a * s) s p := by
      intro t
      simp only [shiftList, p, shift0, List.map_map]
      apply List.map_congr_left
      intro x hx
      have hge := ha_le x hx
      have hmul : a * s + (x - a) * s = x * s := by
        rw [← Nat.add_mul]
        have : a + (x - a) = x := by omega
        rw [this]
      change t + x * s = (t + a * s) + (x - a) * s
      omega
    let f : Nat → Int := fun u => if u + maxEl p * s < N then y (shiftList u s p) else 0
    have hf_bounds : ∀ u : Nat, 0 ≤ f u ∧ f u ≤ (D : Int) := by
      intro u
      dsimp only [f]
      by_cases hlt : u + maxEl p * s < N
      · simp only [hlt, ↓reduceIte]
        have hlt_s : ∀ x ∈ shiftList u s p, x < N := by
          intro x hx
          simp only [shiftList, List.mem_map] at hx
          obtain ⟨o, ho, rfl⟩ := hx
          have hmul : o * s ≤ maxEl p * s := Nat.mul_le_mul_right s (mem_le_maxEl p o ho)
          omega
        exact ⟨h.y_nonneg (nodup_shiftList hs hp_nd) hlt_s (by simp [shiftList, hp_len]),
               h.y_le_D _ (nodup_shiftList hs hp_nd) hlt_s (by simp [shiftList, hp_len])⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨Int.le_refl 0, Int.natCast_nonneg D⟩
    have hN_split : a * s + (N - M * s) + (M - a) * s = N := by
      have h1 : a * s + (M - a) * s = M * s := by
        rw [← Nat.add_mul]
        have : a + (M - a) = M := by omega
        rw [this]
      omega
    have hpat_split : patSum N s y p =
        sumR (a * s) f
        + sumR (N - M * s) (fun t => f (a * s + t))
        + sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) := by
      change sumR N f = _
      conv => lhs; rw [← hN_split]
      rw [sumR_add, sumR_add]
    have hmid : sumR (N - M * s) (fun t => f (a * s + t)) =
        sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) := by
      apply sumR_congr
      intro t ht
      dsimp only [f]
      have hlt : (a * s + t) + maxEl p * s < N := by
        have h1 : a * s + maxEl p * s = (a + maxEl p) * s := (Nat.add_mul a (maxEl p) s).symm
        have h2 : (a + maxEl p) * s ≤ M * s := Nat.mul_le_mul_right s hp_max
        omega
      simp only [hlt, ↓reduceIte]
      rw [hshift_eq t, Nat.add_comm t (a * s)]
    change 0 ≤ patSum N s y p - sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) ∧
           patSum N s y p - sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) ≤
             (M : Int) * (s : Int) * (D : Int)
    rw [hpat_split, hmid]
    have h1_nn : 0 ≤ sumR (a * s) f := sumR_nonneg (fun u _ => (hf_bounds u).1)
    have h2_nn : 0 ≤ sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) :=
      sumR_nonneg (fun i _ => (hf_bounds _).1)
    have h1_le : sumR (a * s) f ≤ ((a * s : Nat) : Int) * (D : Int) := by
      rw [← sumR_const_val (a * s) (D : Int)]
      exact sumR_le_sumR (fun u _ => (hf_bounds u).2)
    have h2_le : sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) ≤
        (((M - a) * s : Nat) : Int) * (D : Int) := by
      rw [← sumR_const_val ((M - a) * s) (D : Int)]
      exact sumR_le_sumR (fun i _ => (hf_bounds _).2)
    have hsum_bound : ((a * s : Nat) : Int) * (D : Int) + (((M - a) * s : Nat) : Int) * (D : Int) =
        (M : Int) * (s : Int) * (D : Int) := by
      rw [← Int.add_mul, ← Int.natCast_add]
      have h1 : a * s + (M - a) * s = M * s := by
        rw [← Nat.add_mul]
        have : a + (M - a) = M := by omega
        rw [this]
      rw [h1, Int.natCast_mul]
    omega

/-- Aggregate `(p, c)` into a sorted association list of `(pattern, coeff)`. -/
def aggAdd (p : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => [(p, c)]
  | (q, d) :: rest =>
    if p == q then (q, d + c) :: rest
    else (q, d) :: aggAdd p c rest

def normalizeTermsAux (drop3AP : Bool) : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => acc
  | (S, c) :: rest, acc =>
    let S' := sortDedup S
    if drop3AP && has3APBool S' then
      normalizeTermsAux drop3AP rest acc
    else
      normalizeTermsAux drop3AP rest (aggAdd (shift0 S') c acc)

def normalizeTerms (drop3AP : Bool) (L : List (List Nat × Int)) : List (List Nat × Int) :=
  (normalizeTermsAux drop3AP L []).filter (fun p => p.2 != 0)

def evalPatMap (N s : Nat) (y : List Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (p, c) :: rest => c * patSum N s y p + evalPatMap N s y rest

def absSumCoeffs : List (List Nat × Int) → Nat
  | [] => 0
  | (_, c) :: rest => c.natAbs + absSumCoeffs rest

private theorem evalPatMap_aggAdd (N s : Nat) (y : List Nat → Int) (p : List Nat) (c : Int) :
    ∀ acc : List (List Nat × Int),
      evalPatMap N s y (aggAdd p c acc) = evalPatMap N s y acc + c * patSum N s y p := by
  intro acc
  induction acc with
  | nil => simp [aggAdd, evalPatMap]
  | cons qd rest ih =>
    cases qd with
    | mk q d =>
      simp only [aggAdd]
      cases h : (p == q) with
      | true =>
        have hpq : p = q := beq_iff_eq.mp h
        simp only [↓reduceIte, evalPatMap, hpq, Int.add_mul]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalPatMap, ih]
        omega

private theorem evalPatMap_filter_nonzero (N s : Nat) (y : List Nat → Int) :
    ∀ L : List (List Nat × Int),
      evalPatMap N s y (L.filter (fun p => p.2 != 0)) = evalPatMap N s y L := by
  intro L
  induction L with
  | nil => rfl
  | cons pc rest ih =>
    cases pc with
    | mk p c =>
      simp only [List.filter_cons]
      cases hcb : (c != 0) with
      | true =>
        simp only [↓reduceIte, evalPatMap, ih]
      | false =>
        have h0 : c = 0 := by
          unfold bne at hcb
          simp only [Bool.not_eq_false', beq_iff_eq] at hcb
          exact hcb
        simp only [Bool.false_eq_true, ↓reduceIte, evalPatMap, h0, Int.zero_mul, Int.zero_add, ih]

private theorem sumR_evalTermList_le_patMap {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N)
    (drop3AP : Bool) (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r)
    (L : List (List Nat × Int)) (hwf : TermWellFormed r M L) :
    sumR (N - M * s) (fun t => evalTermList y t s L) ≤
      evalPatMap N s y (normalizeTerms drop3AP L)
      + (absSumCoeffs L : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
  unfold normalizeTerms
  rw [evalPatMap_filter_nonzero]
  have hgen : ∀ L acc, TermWellFormed r M L →
      sumR (N - M * s) (fun t => evalTermList y t s L) + evalPatMap N s y acc ≤
        evalPatMap N s y (normalizeTermsAux drop3AP L acc)
        + (absSumCoeffs L : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
    intro L
    induction L with
    | nil =>
      intro acc _
      have h0 : sumR (N - M * s) (fun _ => (0 : Int)) = 0 := by
        rw [sumR_const_val, Int.mul_zero]
      simp only [evalTermList, h0, Int.zero_add, normalizeTermsAux, absSumCoeffs,
        Int.natCast_zero, Int.zero_mul, Int.add_zero]
      exact Int.le_refl _
    | cons pc rest ih =>
      intro acc hwf'
      cases pc with
      | mk S c =>
        have hS := hwf' (S, c) (List.mem_cons_self ..)
        have hrest : TermWellFormed r M rest :=
          fun p hp => hwf' p (List.mem_cons_of_mem (S, c) hp)
        simp only [evalTermList, sumR_add_fn, sumR_mul_left, absSumCoeffs, Int.natCast_add,
          Int.add_mul, normalizeTermsAux]
        have hMS_nn : (0 : Int) ≤ (M : Int) * (s : Int) * (D : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg s))
            (Int.natCast_nonneg D)
        cases hd : (drop3AP && has3APBool (sortDedup S)) with
        | true =>
          simp only [↓reduceIte]
          simp only [Bool.and_eq_true] at hd
          obtain ⟨hk3, hr2⟩ := hdrop hd.1
          subst hk3
          obtain ⟨a, d, hd_pos, ha, hb, hc3⟩ := has3APBool_sound hd.2
          have hzero_t : ∀ t, t < N - M * s → y (shiftList t s S) = 0 := by
            intro t ht
            have hlt_s : ∀ x ∈ shiftList t s S, x < N := by
              intro x hx
              simp only [shiftList, List.mem_map] at hx
              obtain ⟨o, ho, rfl⟩ := hx
              have hmul : o * s ≤ M * s := Nat.mul_le_mul_right s (hS.2.2 o ho)
              omega
            have haS : a ∈ S := (mem_sortDedup a S).mp ha
            have hbS : a + d ∈ S := (mem_sortDedup (a + d) S).mp hb
            have hcS : a + 2 * d ∈ S := (mem_sortDedup (a + 2 * d) S).mp hc3
            have hds_pos : 0 < d * s := Nat.mul_pos hd_pos hs
            have ha_sh : t + a * s ∈ shiftList t s S := List.mem_map.mpr ⟨a, haS, rfl⟩
            have hb_sh : (t + a * s) + d * s ∈ shiftList t s S := by
              have : (t + a * s) + d * s = t + (a + d) * s := by rw [Nat.add_mul]; omega
              rw [this]; exact List.mem_map.mpr ⟨a + d, hbS, rfl⟩
            have hc_sh : (t + a * s) + 2 * (d * s) ∈ shiftList t s S := by
              have : (t + a * s) + 2 * (d * s) = t + (a + 2 * d) * s := by
                rw [Nat.add_mul, Nat.mul_assoc]; omega
              rw [this]; exact List.mem_map.mpr ⟨a + 2 * d, hcS, rfl⟩
            exact h.y_contains_3ap_zero hr2 (nodup_shiftList hs hS.1) hlt_s
              (by simp [shiftList, hS.2.1]) hds_pos ha_sh hb_sh hc_sh
          have hsum0 : sumR (N - M * s) (fun t => y (shiftList t s S)) = 0 := by
            rw [sumR_congr hzero_t, sumR_const_val, Int.mul_zero]
          rw [hsum0, Int.mul_zero, Int.zero_add]
          have hih := ih acc hrest
          have hnn : 0 ≤ (c.natAbs : Int) * ((M : Int) * (s : Int) * (D : Int)) :=
            Int.mul_nonneg (Int.natCast_nonneg _) hMS_nn
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hih := ih (aggAdd (shift0 (sortDedup S)) c acc) hrest
          rw [evalPatMap_aggAdd] at hih
          have happ := shift_sum_approx_patSum h hs hNM hS.1 hS.2.1 hS.2.2
          have hterm_le : c * sumR (N - M * s) (fun t => y (shiftList t s S)) ≤
              c * patSum N s y (shift0 (sortDedup S))
              + (c.natAbs : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
            let delta := patSum N s y (shift0 (sortDedup S)) - sumR (N - M * s) (fun t => y (shiftList t s S))
            have h0 : 0 ≤ delta := happ.1
            have h1 : delta ≤ (M : Int) * (s : Int) * (D : Int) := happ.2
            have hdiff : c * sumR (N - M * s) (fun t => y (shiftList t s S)) =
                c * patSum N s y (shift0 (sortDedup S)) - c * delta := by
              have : sumR (N - M * s) (fun t => y (shiftList t s S)) =
                  patSum N s y (shift0 (sortDedup S)) - delta := by dsimp only [delta]; omega
              rw [this, Int.mul_sub]
            rw [hdiff]
            by_cases hc : 0 ≤ c
            · have hcd : 0 ≤ c * delta := Int.mul_nonneg hc h0
              have hnn : 0 ≤ (c.natAbs : Int) * ((M : Int) * (s : Int) * (D : Int)) :=
                Int.mul_nonneg (Int.natCast_nonneg _) hMS_nn
              omega
            · have hcneg : 0 ≤ -c := by omega
              have hnat : (c.natAbs : Int) = -c := by omega
              rw [hnat]
              have hmul : (-c) * delta ≤ (-c) * ((M : Int) * (s : Int) * (D : Int)) :=
                Int.mul_le_mul_of_nonneg_left h1 hcneg
              have hneg : (-c) * delta = -(c * delta) := Int.neg_mul c delta
              omega
          omega
  have h0 := hgen L [] hwf
  simp only [evalPatMap, Int.add_zero] at h0
  exact h0

/-! ### Multi-Dimensional Multiplicative Følner Box & Generic Certified Limit Theorem -/

/-- Recursive `d`-dimensional multiplicative Følner box sum over `ms` with side `L`. -/
def folnerSum (L : Nat) : List Nat → Nat → (Nat → Int) → Int
  | [], base, f => f base
  | m :: ms, base, f => sumR L (fun i => folnerSum L ms (base * m ^ i) f)

def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

private theorem folnerSum_congr (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ {f g : Nat → Int}, (∀ x, f x = g x) →
      folnerSum L ms base f = folnerSum L ms base g
  | [], base, _, _, h => h base
  | m :: ms, base, _, _, h => by
    simp only [folnerSum]
    exact sumR_congr (fun i _ => folnerSum_congr L ms (base * m ^ i) h)

private theorem folnerSum_add (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ f g : Nat → Int,
      folnerSum L ms base (fun x => f x + g x) = folnerSum L ms base f + folnerSum L ms base g
  | [], _, _, _ => rfl
  | m :: ms, base, f, g => by
    simp only [folnerSum]
    rw [sumR_congr (fun i _ => folnerSum_add L ms (base * m ^ i) f g), sumR_add_fn]

private theorem folnerSum_mul_left (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ c : Int, ∀ f : Nat → Int,
      folnerSum L ms base (fun x => c * f x) = c * folnerSum L ms base f
  | [], _, _, _ => rfl
  | m :: ms, base, c, f => by
    simp only [folnerSum]
    rw [sumR_congr (fun i _ => folnerSum_mul_left L ms (base * m ^ i) c f), sumR_mul_left]

private theorem folnerSum_const (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ c : Int,
      folnerSum L ms base (fun _ => c) = ((L ^ ms.length : Nat) : Int) * c
  | [], _, c => by simp [folnerSum]
  | m :: ms, base, c => by
    simp only [folnerSum, List.length_cons]
    rw [sumR_congr (fun i _ => folnerSum_const L ms (base * m ^ i) c), sumR_const_val]
    rw [Nat.pow_succ, Int.natCast_mul]
    ac_rfl

private theorem folnerSum_le (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ {f g : Nat → Int},
      (∀ x, 1 ≤ x → x ≤ base * (listProd ms) ^ L → f x ≤ g x) →
      1 ≤ base → (∀ m ∈ ms, 2 ≤ m) →
      folnerSum L ms base f ≤ folnerSum L ms base g
  | [], base, _, _, h, hb, _ => by
    simp only [folnerSum, listProd, Nat.one_pow, Nat.mul_one] at *
    exact h base hb (Nat.le_refl base)
  | m :: ms, base, _, _, h, hb, hms => by
    simp only [folnerSum]
    apply sumR_le_sumR
    intro i hi
    have hm2 : 2 ≤ m := hms m (List.mem_cons_self ..)
    have hms2 : ∀ q ∈ ms, 2 ≤ q := fun q hq => hms q (List.mem_cons_of_mem m hq)
    have hpow_pos : 1 ≤ m ^ i := pow_pos_of_pos (by omega) i
    have hb' : 1 ≤ base * m ^ i := Nat.mul_pos hb hpow_pos
    apply folnerSum_le L ms (base * m ^ i) _ hb' hms2
    intro x hx1 hx2
    apply h x hx1
    have hmi_le : m ^ i ≤ m ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (base * m ^ i) * (listProd ms) ^ L ≤ (base * m ^ L) * (listProd ms) ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left base hmi_le)
    have hprod : (base * m ^ L) * (listProd ms) ^ L = base * (listProd (m :: ms)) ^ L := by
      simp only [listProd, Nat.mul_pow]; ac_rfl
    omega

private theorem folnerSum_nonneg (L : Nat) (ms : List Nat) (base : Nat) {f : Nat → Int}
    (h : ∀ x, 1 ≤ x → x ≤ base * (listProd ms) ^ L → 0 ≤ f x)
    (hb : 1 ≤ base) (hms : ∀ m ∈ ms, 2 ≤ m) :
    0 ≤ folnerSum L ms base f := by
  have h0 : folnerSum L ms base (fun _ => (0 : Int)) = 0 := by
    rw [folnerSum_const, Int.mul_zero]
  rw [← h0]
  exact folnerSum_le L ms base h hb hms

private theorem sumR_pow_le {m : Nat} (hm : 2 ≤ m) :
    ∀ L : Nat, sumR L (fun i => ((m ^ i : Nat) : Int)) ≤ ((m ^ L : Nat) : Int) := by
  intro L
  induction L with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR, Nat.pow_succ, Int.natCast_mul]
    have h2 : (2 : Int) * ((m ^ n : Nat) : Int) ≤ ((m ^ n : Nat) : Int) * (m : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (2 : Int) ≤ (m : Int)) (Int.natCast_nonneg (m ^ n))
      rw [Int.mul_comm] at h1
      exact h1
    omega

private theorem folnerSum_id_le (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, (∀ m ∈ ms, 2 ≤ m) →
      folnerSum L ms base (fun x => (x : Int)) ≤ (base : Int) * (((listProd ms) ^ L : Nat) : Int)
  | [], base, _ => by simp [folnerSum, listProd]
  | m :: ms, base, hms => by
    simp only [folnerSum, listProd, Nat.mul_pow, Int.natCast_mul]
    have hm2 : 2 ≤ m := hms m (List.mem_cons_self ..)
    have hms2 : ∀ q ∈ ms, 2 ≤ q := fun q hq => hms q (List.mem_cons_of_mem m hq)
    have hstep : ∀ i, i < L →
        folnerSum L ms (base * m ^ i) (fun x => (x : Int)) ≤
          ((base : Int) * (((listProd ms) ^ L : Nat) : Int)) * ((m ^ i : Nat) : Int) := by
      intro i _
      have h1 := folnerSum_id_le L ms (base * m ^ i) hms2
      rw [Int.natCast_mul] at h1
      have heq : (base : Int) * ((m ^ i : Nat) : Int) * (((listProd ms) ^ L : Nat) : Int) =
          ((base : Int) * (((listProd ms) ^ L : Nat) : Int)) * ((m ^ i : Nat) : Int) := by ac_rfl
      omega
    have h2 := sumR_le_sumR hstep
    rw [sumR_mul_left] at h2
    have h3 := Int.mul_le_mul_of_nonneg_left (sumR_pow_le hm2 L)
      (Int.mul_nonneg (Int.natCast_nonneg base) (Int.natCast_nonneg ((listProd ms) ^ L)))
    have heq : (base : Int) * (((listProd ms) ^ L : Nat) : Int) * ((m ^ L : Nat) : Int) =
        (base : Int) * (((m ^ L : Nat) : Int) * (((listProd ms) ^ L : Nat) : Int)) := by ac_rfl
    omega

private theorem sumR_telescope_1d (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g (i + 1) - g i) = g L - g 0 := by
  induction L with
  | zero => simp [sumR]
  | succ n ih => simp only [sumR, ih]; omega

private theorem folnerSum_tele_prime (L : Nat) {p : Nat} :
    ∀ ms : List Nat, p ∈ ms → ∀ base : Nat, ∀ {f : Nat → Int} {B : Int},
      (∀ x, 0 ≤ f x ∧ f x ≤ B) →
      -(((L ^ (ms.length - 1) : Nat) : Int) * B) ≤ folnerSum L ms base (fun x => f (p * x) - f x) ∧
      folnerSum L ms base (fun x => f (p * x) - f x) ≤ ((L ^ (ms.length - 1) : Nat) : Int) * B
  | [], hmem, _, _, _, _ => by simp at hmem
  | m :: ms, hmem, base, f, B, hf => by
    simp only [List.mem_cons] at hmem
    have hB_nn : 0 ≤ B := by have := hf 0; omega
    cases hmem with
    | inl hpm =>
      subst hpm
      simp only [folnerSum, List.length_cons, Nat.add_sub_cancel]
      have hrew : ∀ i, i < L →
          folnerSum L ms (base * p ^ i) (fun x => f (p * x) - f x) =
            folnerSum L ms (base * p ^ (i + 1)) f - folnerSum L ms (base * p ^ i) f := by
        intro i _
        have hsub : folnerSum L ms (base * p ^ i) (fun x => f (p * x) - f x) =
            folnerSum L ms (base * p ^ i) (fun x => f (p * x) + (-1) * f x) :=
          folnerSum_congr L ms _ (fun x => by omega)
        rw [hsub, folnerSum_add, folnerSum_mul_left]
        have hshift : ∀ ms' : List Nat, ∀ b : Nat,
            folnerSum L ms' b (fun x => f (p * x)) = folnerSum L ms' (b * p) f := by
          intro ms'
          induction ms' with
          | nil =>
            intro b; simp only [folnerSum]; rw [Nat.mul_comm]
          | cons q qs ihq =>
            intro b
            simp only [folnerSum]
            apply sumR_congr
            intro j _
            rw [ihq (b * q ^ j)]
            have heq : b * q ^ j * p = b * p * q ^ j := by ac_rfl
            rw [heq]
        rw [hshift ms (base * p ^ i)]
        have hpow : base * p ^ i * p = base * p ^ (i + 1) := by rw [Nat.pow_succ]; ac_rfl
        rw [hpow]; omega
      rw [sumR_congr hrew, sumR_telescope_1d L (fun i => folnerSum L ms (base * p ^ i) f)]
      have hbox_bounds : ∀ b : Nat, 0 ≤ folnerSum L ms b f ∧
          folnerSum L ms b f ≤ ((L ^ ms.length : Nat) : Int) * B := by
        intro b
        have hbox : ∀ ms' : List Nat, ∀ b' : Nat,
            0 ≤ folnerSum L ms' b' f ∧ folnerSum L ms' b' f ≤ ((L ^ ms'.length : Nat) : Int) * B := by
          intro ms'
          induction ms' with
          | nil => intro b'; simp only [folnerSum, List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul]; exact hf b'
          | cons q qs ihq =>
            intro b'
            simp only [folnerSum, List.length_cons]
            constructor
            · exact sumR_nonneg (fun j _ => (ihq _).1)
            · have hle : sumR L (fun j => folnerSum L qs (b' * q ^ j) f) ≤
                  sumR L (fun _ => ((L ^ qs.length : Nat) : Int) * B) :=
                sumR_le_sumR (fun j _ => (ihq _).2)
              rw [sumR_const_val] at hle
              rw [Nat.pow_succ, Int.natCast_mul]
              have heq : (L : Int) * (((L ^ qs.length : Nat) : Int) * B) =
                  ((L ^ qs.length : Nat) : Int) * (L : Int) * B := by ac_rfl
              omega
        exact hbox ms b
      have hL := hbox_bounds (base * p ^ L)
      have h0 := hbox_bounds (base * p ^ 0)
      omega
    | inr htail =>
      simp only [folnerSum, List.length_cons]
      have hms_pos : 1 ≤ ms.length := by
        cases ms with
        | nil => simp at htail
        | cons _ _ => simp
      have hsub_len : ms.length + 1 - 1 = (ms.length - 1) + 1 := by omega
      rw [hsub_len, Nat.pow_succ, Int.natCast_mul]
      constructor
      · have hle : sumR L (fun _ => -(((L ^ (ms.length - 1) : Nat) : Int) * B)) ≤
            sumR L (fun i => folnerSum L ms (base * m ^ i) (fun x => f (p * x) - f x)) :=
          sumR_le_sumR (fun i _ => (folnerSum_tele_prime L ms htail (base * m ^ i) hf).1)
        rw [sumR_const_val] at hle
        have heq : (L : Int) * -(((L ^ (ms.length - 1) : Nat) : Int) * B) =
            -(((L ^ (ms.length - 1) : Nat) : Int) * (L : Int) * B) := by
          rw [Int.mul_neg]; congr 1; ac_rfl
        omega
      · have hle : sumR L (fun i => folnerSum L ms (base * m ^ i) (fun x => f (p * x) - f x)) ≤
            sumR L (fun _ => ((L ^ (ms.length - 1) : Nat) : Int) * B) :=
          sumR_le_sumR (fun i _ => (folnerSum_tele_prime L ms htail (base * m ^ i) hf).2)
        rw [sumR_const_val] at hle
        have heq : (L : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * B) =
            ((L ^ (ms.length - 1) : Nat) : Int) * (L : Int) * B := by ac_rfl
        omega

/-- Telescoping bound for any composite factor `g = listProd ps` where every `p ∈ ps` lies in `ms`. -/
private theorem folnerSum_tele_factors (L : Nat) {ms : List Nat} (base : Nat)
    {f : Nat → Int} {B : Int} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    ∀ ps : List Nat, (∀ p ∈ ps, p ∈ ms) →
      -((ps.length : Int) * ((L ^ (ms.length - 1) : Nat) : Int) * B) ≤
        folnerSum L ms base (fun x => f (listProd ps * x) - f x) ∧
      folnerSum L ms base (fun x => f (listProd ps * x) - f x) ≤
        (ps.length : Int) * ((L ^ (ms.length - 1) : Nat) : Int) * B := by
  intro ps
  induction ps with
  | nil =>
    intro _
    have h0 : folnerSum L ms base (fun x => f (listProd [] * x) - f x) = 0 := by
      have hc : folnerSum L ms base (fun x => f (1 * x) - f x) =
          folnerSum L ms base (fun _ => (0 : Int)) :=
        folnerSum_congr L ms base (fun x => by rw [Nat.one_mul]; omega)
      rw [listProd, hc, folnerSum_const, Int.mul_zero]
    rw [h0]
    simp
  | cons p qs ih =>
    intro hmem
    have hp : p ∈ ms := hmem p (List.mem_cons_self ..)
    have hqs : ∀ q ∈ qs, q ∈ ms := fun q hq => hmem q (List.mem_cons_of_mem p hq)
    have h1 := ih hqs
    have hf' : ∀ x, 0 ≤ f (listProd qs * x) ∧ f (listProd qs * x) ≤ B := fun x => hf (listProd qs * x)
    have h2 := folnerSum_tele_prime L ms hp base hf'
    have hsplit : folnerSum L ms base (fun x => f (listProd (p :: qs) * x) - f x) =
        folnerSum L ms base (fun x => f (listProd qs * (p * x)) - f (listProd qs * x))
        + folnerSum L ms base (fun x => f (listProd qs * x) - f x) := by
      rw [← folnerSum_add]
      apply folnerSum_congr
      intro x
      have heq : listProd (p :: qs) * x = listProd qs * (p * x) := by
        simp only [listProd]; ac_rfl
      rw [heq]; omega
    rw [hsplit]
    simp only [List.length_cons, Int.natCast_add, Int.add_mul]
    have h1i : ((1 : Nat) : Int) = 1 := rfl
    rw [h1i, Int.one_mul]
    omega

/-! ### Automated Primitive-Shape Grouping & Følner Certificate Checker -/

def gcdList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (gcdList xs)

private theorem gcdList_dvd_all : ∀ L : List Nat, ∀ x ∈ L, gcdList L ∣ x
  | [], _, h => by simp at h
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [gcdList]
    cases hx with
    | inl h => rw [h]; exact Nat.gcd_dvd_left a (gcdList xs)
    | inr h => exact Nat.dvd_trans (Nat.gcd_dvd_right a (gcdList xs)) (gcdList_dvd_all xs x h)

private theorem gcdList_pos_of_pos {L : List Nat} {x : Nat} (hx : x ∈ L) (hpos : 0 < x) :
    0 < gcdList L := by
  have hdvd := gcdList_dvd_all L x hx
  cases hg : gcdList L with
  | zero =>
    rw [hg] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    omega
  | succ _ => omega

def divList (g : Nat) (L : List Nat) : List Nat :=
  L.map (fun x => x / g)

def mulList (g : Nat) (L : List Nat) : List Nat :=
  L.map (fun x => g * x)

private theorem mulList_divList {g : Nat} (hg : 0 < g) :
    ∀ L : List Nat, (∀ x ∈ L, g ∣ x) → mulList g (divList g L) = L
  | [], _ => rfl
  | x :: xs, hdvd => by
    simp only [mulList, divList, List.map_cons]
    have h1 : g ∣ x := hdvd x (List.mem_cons_self ..)
    have h2 : g * (x / g) = x := Nat.mul_div_cancel' h1
    have hrest : mulList g (divList g xs) = xs :=
      mulList_divList hg xs (fun y hy => hdvd y (List.mem_cons_of_mem x hy))
    rw [h2]
    exact congrArg (x :: ·) hrest

private theorem patSum_mulList (N s g : Nat) (y : List Nat → Int) (p : List Nat) :
    patSum N s y (mulList g p) = patSum N (g * s) y p := by
  unfold patSum
  have hmax : ∀ L : List Nat, maxEl (mulList g L) = g * maxEl L := by
    intro L
    induction L with
    | nil => simp [mulList, maxEl]
    | cons a xs ih =>
      simp only [mulList, List.map_cons, maxEl]
      change max (g * a) (maxEl (mulList g xs)) = g * max a (maxEl xs)
      rw [ih]
      by_cases h : a ≤ maxEl xs
      · have hm : g * a ≤ g * maxEl xs := Nat.mul_le_mul_left g h
        have h1 : max a (maxEl xs) = maxEl xs := Nat.max_eq_right h
        have h2 : max (g * a) (g * maxEl xs) = g * maxEl xs := Nat.max_eq_right hm
        rw [h1, h2]
      · have h' : maxEl xs ≤ a := by omega
        have hm : g * maxEl xs ≤ g * a := Nat.mul_le_mul_left g h'
        have h1 : max a (maxEl xs) = a := Nat.max_eq_left h'
        have h2 : max (g * a) (g * maxEl xs) = g * a := Nat.max_eq_left hm
        rw [h1, h2]
  rw [hmax p]
  apply sumR_congr
  intro u _
  have hm1 : g * maxEl p * s = maxEl p * (g * s) := by ac_rfl
  rw [hm1]
  by_cases hlt : u + maxEl p * (g * s) < N
  · simp only [hlt, ↓reduceIte]
    congr 1
    simp only [shiftList, mulList, List.map_map]
    apply List.map_congr_left
    intro o _
    change u + (g * o) * s = u + o * (g * s)
    have hm2 : g * o * s = o * (g * s) := by ac_rfl
    rw [hm2]
  · simp only [hlt, ↓reduceIte]

/-- Factor `n ≥ 1` greedily using primes from `ms`. Returns `some ps` with `listProd ps = n` and `∀ p ∈ ps, p ∈ ms`. -/
def factorUsing : List Nat → Nat → Nat → Option (List Nat)
  | _, 0, _ => none
  | _, 1, _ => some []
  | [], _, _ => none
  | _ :: _, _, 0 => none
  | m :: ms, n, fuel + 1 =>
    if m ≥ 2 && n % m == 0 then
      match factorUsing (m :: ms) (n / m) fuel with
      | some ps => some (m :: ps)
      | none => none
    else
      factorUsing ms n fuel

private theorem factorUsing_sound :
    ∀ fuel : Nat, ∀ ms : List Nat, ∀ n : Nat, ∀ ps : List Nat,
      factorUsing ms n fuel = some ps →
      listProd ps = n ∧ ∀ p ∈ ps, p ∈ ms := by
  intro fuel
  induction fuel with
  | zero =>
    intro ms n ps h
    cases n with
    | zero => simp [factorUsing] at h
    | succ n' =>
      cases n' with
      | zero =>
        have h1 : factorUsing ms 1 0 = some [] := by cases ms <;> rfl
        rw [h1] at h
        simp only [Option.some.injEq] at h
        rw [← h]; exact ⟨rfl, fun _ hm => by simp at hm⟩
      | succ n'' =>
        cases ms <;> simp [factorUsing] at h
  | succ f ih =>
    intro ms n ps h
    cases n with
    | zero => simp [factorUsing] at h
    | succ n' =>
      cases n' with
      | zero =>
        have h1 : factorUsing ms 1 (f + 1) = some [] := by cases ms <;> rfl
        rw [h1] at h
        simp only [Option.some.injEq] at h
        rw [← h]; exact ⟨rfl, fun _ hm => by simp at hm⟩
      | succ n'' =>
        cases ms with
        | nil => simp [factorUsing] at h
        | cons m ms' =>
          simp only [factorUsing] at h
          cases hc : (m ≥ 2 && (n'' + 2) % m == 0) with
          | true =>
            simp only [hc, ↓reduceIte] at h
            cases hrec : factorUsing (m :: ms') ((n'' + 2) / m) f with
            | none => rw [hrec] at h; cases h
            | some qs =>
              rw [hrec] at h
              simp only [Option.some.injEq] at h
              rw [← h]
              obtain ⟨hprod, hmem⟩ := ih (m :: ms') ((n'' + 2) / m) qs hrec
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              refine ⟨?_, ?_⟩
              · simp only [listProd, hprod]
                have hdvd : m ∣ (n'' + 2) := Nat.dvd_of_mod_eq_zero hc.2
                exact Nat.mul_div_cancel' hdvd
              · intro p hp
                simp only [List.mem_cons] at hp
                cases hp with
                | inl heq => rw [heq]; exact List.mem_cons_self ..
                | inr hq => exact hmem p hq
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hprod, hmem⟩ := ih ms' (n'' + 2) ps h
            exact ⟨hprod, fun p hp => List.mem_cons_of_mem m (hmem p hp)⟩

/-- Group non-trivial patterns `p` (`p ≠ []` and `p ≠ [0]`) by their primitive shape `divList (gcdList p) p`,
    computing for each primitive shape `sh` the sum of coefficients `sum_c` and total telescoping step cost `tele_cost`. -/
def groupAdd (sh : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => [(sh, c)]
  | (q, d) :: rest =>
    if sh == q then (q, d + c) :: rest
    else (q, d) :: groupAdd sh c rest

def checkAndCostPatterns (ms : List Nat) (r : Nat) (constC y1C : Int)
    (P : List (List Nat × Int)) : Option Nat :=
  let rec go (rem : List (List Nat × Int)) (c0 c1 : Int) (groups : List (List Nat × Int)) (cost : Nat) : Option Nat :=
    match rem with
    | [] =>
      if c0 == constC && c1 == y1C && groups.all (fun g => g.2 ≤ 0) then some cost
      else none
    | (p, c) :: rest =>
      if p == [] then go rest (c0 + c) c1 groups cost
      else if p == [0] then go rest c0 (c1 + c) groups cost
      else
        let g := gcdList p
        if g == 0 || !(listNodupBool p) || !(p.length ≤ r + 1) then none
        else
          let sh := divList g p
          match factorUsing ms g 20 with
          | none => none
          | some ps => go rest c0 c1 (groupAdd sh c groups) (cost + c.natAbs * ps.length)
  go P 0 0 [] 0

/-- Soundness of `checkAndCostPatterns`: for EVERY `SARoundSymFeasible k r N D y`,
    `folnerSum L ms 1 (evalPatMap N · y P)` is bounded above by
    `constC * L^d * N * D + y1C * L^d * sumY1 + cost * L^(d-1) * N * D`. -/
private theorem checkAndCostPatterns_sound {k r N D L : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (ms : List Nat) (hms : ∀ m ∈ ms, 2 ≤ m)
    {constC y1C : Int} {P : List (List Nat × Int)} {cost : Nat}
    (hchk : checkAndCostPatterns ms r constC y1C P = some cost) :
    folnerSum L ms 1 (fun s => evalPatMap N s y P) ≤
      ((L ^ ms.length : Nat) : Int) * (constC * ((N : Int) * (D : Int)) + y1C * sumR N (fun i => y [i]))
      + (cost : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) := by
  let S1 := sumR N (fun i => y [i])
  let ND := (N : Int) * (D : Int)
  let Ld := ((L ^ ms.length : Nat) : Int)
  let Ld1 := ((L ^ (ms.length - 1) : Nat) : Int)
  let evalGroups (s : Nat) (G : List (List Nat × Int)) : Int :=
    G.foldr (fun (sh, c) acc => c * patSum N s y sh + acc) 0
  have hevalGroups_add : ∀ s sh c G,
      evalGroups s (groupAdd sh c G) = evalGroups s G + c * patSum N s y sh := by
    intro s sh c G
    induction G with
    | nil => simp [evalGroups, groupAdd]
    | cons qd rest ih =>
      cases qd with
      | mk q d =>
        simp only [groupAdd]
        cases hq : (sh == q) with
        | true =>
          have heq : sh = q := beq_iff_eq.mp hq
          dsimp only [evalGroups]
          simp only [↓reduceIte, List.foldr_cons, heq, Int.add_mul]
          omega
        | false =>
          dsimp only [evalGroups] at ih ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, List.foldr_cons] at ih ⊢
          omega
  have hgo : ∀ rem c0 c1 G accCost,
      (∀ g ∈ G, g.1.Nodup ∧ g.1.length ≤ r + 1) →
      checkAndCostPatterns.go ms r constC y1C rem c0 c1 G accCost = some cost →
      folnerSum L ms 1 (fun s => evalPatMap N s y rem + c0 * ND + c1 * S1 + evalGroups s G) ≤
        Ld * (constC * ND + y1C * S1)
        + ((cost - accCost : Nat) : Int) * (Ld1 * ND) := by
    intro rem
    induction rem with
    | nil =>
      intro c0 c1 G accCost hG hres
      simp only [checkAndCostPatterns.go] at hres
      split at hres
      · next hcond =>
        simp only [Option.some.injEq] at hres
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hc0, hc1⟩, hall⟩ := hcond
        rw [← hres, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
        have hle_pt : ∀ s, 1 ≤ s → s ≤ 1 * (listProd ms) ^ L →
            evalPatMap N s y [] + c0 * ND + c1 * S1 + evalGroups s G ≤ constC * ND + y1C * S1 := by
          intro s hs _
          simp only [evalPatMap, Int.zero_add, hc0, hc1]
          have hG_le : evalGroups s G ≤ 0 := by
            have hall_le : ∀ G', (∀ g ∈ G', g.1.Nodup ∧ g.1.length ≤ r + 1) →
                G'.all (fun g => g.2 ≤ 0) = true → evalGroups s G' ≤ 0 := by
              intro G'
              induction G' with
              | nil => intro _ _; exact Int.le_refl 0
              | cons qd rest' ih' =>
                intro hG' ha'
                cases qd with
                | mk q d =>
                  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha'
                  have hd_le : d ≤ 0 := ha'.1
                  have hq : q.Nodup ∧ q.length ≤ r + 1 := hG' (q, d) (List.mem_cons_self ..)
                  have hnn : 0 ≤ patSum N s y q := (patSum_bounds h hs hq.1 hq.2).1
                  have hmul : d * patSum N s y q ≤ 0 := by
                    have h1 := Int.mul_nonneg (by omega : 0 ≤ -d) hnn
                    rw [Int.neg_mul] at h1; omega
                  have hrest := ih' (fun g hg => hG' g (List.mem_cons_of_mem _ hg)) ha'.2
                  dsimp only [evalGroups] at hrest ⊢
                  simp only [List.foldr_cons] at hrest ⊢
                  omega
            exact hall_le G hG hall
          omega
        have hbox := folnerSum_le L ms 1 hle_pt (Nat.le_refl 1) hms
        rw [folnerSum_const] at hbox
        exact hbox
      · cases hres
    | cons pc rest ih =>
      intro c0 c1 G accCost hG hres
      cases pc with
      | mk p c =>
        simp only [checkAndCostPatterns.go] at hres
        cases hp0 : (p == []) with
        | true =>
          have hp_eq : p = [] := beq_iff_eq.mp hp0
          simp only [hp0, ↓reduceIte] at hres
          have hih := ih (c0 + c) c1 G accCost hG hres
          have hcongr : folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + evalGroups s G) =
              folnerSum L ms 1 (fun s => evalPatMap N s y rest + (c0 + c) * ND + c1 * S1 + evalGroups s G) := by
            apply folnerSum_congr
            intro s
            simp only [evalPatMap, hp_eq, patSum_nil h, Int.add_mul]
            dsimp only [ND]; omega
          rw [hcongr]; exact hih
        | false =>
          simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hres
          cases hp1 : (p == [0]) with
          | true =>
            have hp_eq : p = [0] := beq_iff_eq.mp hp1
            simp only [hp1, ↓reduceIte] at hres
            have hih := ih c0 (c1 + c) G accCost hG hres
            have hcongr : folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + evalGroups s G) =
                folnerSum L ms 1 (fun s => evalPatMap N s y rest + c0 * ND + (c1 + c) * S1 + evalGroups s G) := by
              apply folnerSum_congr
              intro s
              simp only [evalPatMap, hp_eq, patSum_zero_singleton, Int.add_mul]
              dsimp only [S1]; omega
            rw [hcongr]; exact hih
          | false =>
            simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hres
            let g := gcdList p
            cases hbad : (g == 0 || !listNodupBool p || !decide (p.length ≤ r + 1)) with
            | true =>
              simp only [g] at hbad
              simp only [hbad, ↓reduceIte] at hres; cases hres
            | false =>
              simp only [g] at hbad
              simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hres
              have hg_pos : 0 < g := by
                have hne : (gcdList p == 0) = false := by
                  cases h0 : (gcdList p == 0) with
                  | false => rfl
                  | true => simp [h0] at hbad
                have hne0 : gcdList p ≠ 0 := by
                  intro heq; rw [heq] at hne; cases hne
                dsimp only [g]; omega
              have hp_nd : p.Nodup := by
                have hb : listNodupBool p = true := by
                  cases h0 : listNodupBool p with
                  | true => rfl
                  | false => simp [h0] at hbad
                exact listNodupBool_sound p hb
              have hp_len : p.length ≤ r + 1 := by
                have hb : decide (p.length ≤ r + 1) = true := by
                  cases h0 : decide (p.length ≤ r + 1) with
                  | true => rfl
                  | false => simp [h0] at hbad
                exact of_decide_eq_true hb
              let sh := divList g p
              have hsh_mul : mulList g sh = p := mulList_divList hg_pos p (gcdList_dvd_all p)
              have hsh_nd : sh.Nodup := by
                have hnd_map : ∀ L' : List Nat, (L'.map (fun x => g * x)).Nodup → L'.Nodup := by
                  intro L'
                  induction L' with
                  | nil => intro _; exact List.nodup_nil
                  | cons u us ihL =>
                    intro hnd'
                    have hu := (List.nodup_cons.mp hnd').1
                    have hus := (List.nodup_cons.mp hnd').2
                    refine List.nodup_cons.mpr ⟨?_, ihL hus⟩
                    intro hmem
                    exact hu (List.mem_map.mpr ⟨u, hmem, rfl⟩)
                have hmap_eq : sh.map (fun x => g * x) = p := hsh_mul
                exact hnd_map sh (hmap_eq ▸ hp_nd)
              have hsh_len : sh.length ≤ r + 1 := by simp only [sh, divList, List.length_map]; exact hp_len
              cases hfac : factorUsing ms g 20 with
              | none => simp only [g] at hfac; rw [hfac] at hres; cases hres
              | some ps =>
                simp only [g] at hfac
                rw [hfac] at hres
                obtain ⟨hprod, hps_mem⟩ := factorUsing_sound 20 ms (gcdList p) ps hfac
                have hcost_ge : ∀ rem' c0' c1' G' acc',
                    checkAndCostPatterns.go ms r constC y1C rem' c0' c1' G' acc' = some cost →
                    acc' ≤ cost := by
                  intro rem'
                  induction rem' with
                  | nil =>
                    intro c0' c1' G' acc' hr'
                    simp only [checkAndCostPatterns.go] at hr'
                    split at hr'
                    · simp only [Option.some.injEq] at hr'; omega
                    · cases hr'
                  | cons q' r' ihr =>
                    intro c0' c1' G' acc' hr'
                    cases q' with
                    | mk p' c' =>
                      simp only [checkAndCostPatterns.go] at hr'
                      split at hr'
                      · exact ihr _ _ _ _ hr'
                      · split at hr'
                        · exact ihr _ _ _ _ hr'
                        · split at hr'
                          · cases hr'
                          · cases hf' : factorUsing ms (gcdList p') 20 with
                            | none => rw [hf'] at hr'; cases hr'
                            | some ps' =>
                              rw [hf'] at hr'
                              have := ihr _ _ _ _ hr'
                              omega
                have hge_next := hcost_ge rest c0 c1 (groupAdd sh c G) (accCost + c.natAbs * ps.length) hres
                have hG_next : ∀ q ∈ groupAdd sh c G, q.1.Nodup ∧ q.1.length ≤ r + 1 := by
                  have hga : ∀ G', (∀ q ∈ G', q.1.Nodup ∧ q.1.length ≤ r + 1) →
                      ∀ q ∈ groupAdd sh c G', q.1.Nodup ∧ q.1.length ≤ r + 1 := by
                    intro G'
                    induction G' with
                    | nil =>
                      intro _ q hq
                      simp only [groupAdd, List.mem_singleton] at hq
                      rw [hq]; exact ⟨hsh_nd, hsh_len⟩
                    | cons qd rG ihG =>
                      intro hG' q hq
                      cases qd with
                      | mk q0 d0 =>
                        simp only [groupAdd] at hq
                        split at hq
                        · simp only [List.mem_cons] at hq
                          cases hq with
                          | inl heq =>
                            rw [heq]; exact hG' (q0, d0) (List.mem_cons_self ..)
                          | inr htail => exact hG' q (List.mem_cons_of_mem _ htail)
                        · simp only [List.mem_cons] at hq
                          cases hq with
                          | inl heq => rw [heq]; exact hG' (q0, d0) (List.mem_cons_self ..)
                          | inr htail => exact ihG (fun z hz => hG' z (List.mem_cons_of_mem _ hz)) q htail
                  exact hga G hG
                have hih := ih c0 c1 (groupAdd sh c G) (accCost + c.natAbs * ps.length) hG_next hres
                have hsplit_sum :
                    folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + evalGroups s G) =
                    folnerSum L ms 1 (fun s => evalPatMap N s y rest + c0 * ND + c1 * S1 + evalGroups s (groupAdd sh c G))
                    + c * folnerSum L ms 1 (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) := by
                  rw [← folnerSum_mul_left, ← folnerSum_add]
                  apply folnerSum_congr
                  intro s
                  simp only [evalPatMap]
                  rw [hevalGroups_add s sh c G, hprod]
                  have hps : patSum N s y p = patSum N (g * s) y sh := by
                    rw [← hsh_mul, patSum_mulList]
                  change c * patSum N s y p + evalPatMap N s y rest + c0 * ND + c1 * S1 + evalGroups s G =
                    evalPatMap N s y rest + c0 * ND + c1 * S1 + (evalGroups s G + c * patSum N s y sh) +
                    c * (patSum N (g * s) y sh - patSum N s y sh)
                  rw [hps, Int.mul_sub]
                  omega
                let f_safe : Nat → Int := fun x => if 1 ≤ x then patSum N x y sh else 0
                have hf_safe : ∀ x : Nat, 0 ≤ f_safe x ∧ f_safe x ≤ ND := by
                  intro x
                  dsimp only [f_safe]
                  by_cases hx : 1 ≤ x
                  · simp only [hx, ↓reduceIte]; exact patSum_bounds h hx hsh_nd hsh_len
                  · simp only [hx, ↓reduceIte]; exact ⟨Int.le_refl 0, Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D)⟩
                have htele := folnerSum_tele_factors L 1 hf_safe ps hps_mem
                have hcongr_safe :
                    folnerSum L ms 1 (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) =
                    folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s) := by
                  have hge1 : ∀ ms' : List Nat, ∀ b : Nat, 1 ≤ b → (∀ m ∈ ms', 2 ≤ m) →
                      folnerSum L ms' b (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) =
                      folnerSum L ms' b (fun s => f_safe (listProd ps * s) - f_safe s) := by
                    intro ms'
                    induction ms' with
                    | nil =>
                      intro b hb _
                      have hp_pos : 1 ≤ listProd ps := by rw [hprod]; dsimp only [g] at hg_pos; omega
                      have hpb : 1 ≤ listProd ps * b := Nat.mul_pos hp_pos hb
                      simp [folnerSum, f_safe, hb, hpb]
                    | cons q qs ihq =>
                      intro b hb hq2
                      simp only [folnerSum]
                      apply sumR_congr
                      intro i _
                      have hq_ge : 2 ≤ q := hq2 q (List.mem_cons_self ..)
                      have hb' : 1 ≤ b * q ^ i := Nat.mul_pos hb (pow_pos_of_pos (by omega) i)
                      exact ihq (b * q ^ i) hb' (fun z hz => hq2 z (List.mem_cons_of_mem q hz))
                  exact hge1 ms 1 (Nat.le_refl 1) hms
                rw [hsplit_sum, hcongr_safe]
                have hmul_tele : c * folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s) ≤
                    ((c.natAbs * ps.length : Nat) : Int) * (Ld1 * ND) := by
                  let T := folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s)
                  have hB : (ps.length : Int) * Ld1 * ND = (ps.length : Int) * (Ld1 * ND) := Int.mul_assoc _ _ _
                  rw [hB] at htele
                  rw [Int.natCast_mul, Int.mul_assoc]
                  change c * T ≤ (c.natAbs : Int) * ((ps.length : Int) * (Ld1 * ND))
                  by_cases hc : 0 ≤ c
                  · have hnat : (c.natAbs : Int) = c := by omega
                    rw [hnat]
                    exact Int.mul_le_mul_of_nonneg_left htele.2 hc
                  · have hnat : (c.natAbs : Int) = -c := by omega
                    rw [hnat]
                    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : -T ≤ (ps.length : Int) * (Ld1 * ND)) (by omega : 0 ≤ -c)
                    have h2 : (-c) * (-T) = c * T := Int.neg_mul_neg c T
                    omega
                have hsub_eq : ((cost - accCost : Nat) : Int) =
                    ((cost - (accCost + c.natAbs * ps.length) : Nat) : Int) + ((c.natAbs * ps.length : Nat) : Int) := by
                  omega
                rw [hsub_eq, Int.add_mul]
                omega
  have hres := hgo P 0 0 [] 0 (fun _ hm => by simp at hm) hchk
  simp only [Nat.sub_zero, Int.zero_mul, Int.add_zero] at hres
  have hcongr0 : folnerSum L ms 1 (fun s => evalPatMap N s y P + evalGroups s []) =
      folnerSum L ms 1 (fun s => evalPatMap N s y P) :=
    folnerSum_congr L ms 1 (fun _ => by simp [evalGroups])
  rw [hcongr0] at hres
  exact hres

/-- **Universal Certified Følner Asymptotic Upper Bound Theorem**:
    Given ANY finite template list `ts` passing `validTemplatesBool` and `checkAndCostPatterns`
    with `constC = num > 0` and `y1C = -den < 0` over prime list `ms` (`ms.length ≥ 1`),
    proves unconditionally for EVERY `m ≥ 1` and explicit `N ≥ N₀(m)`:
    `den * m * sumY1 N y ≤ (num * m + den) * N * D` (i.e. `SA_r(H_k(N)) / N ≤ num/den + 1/m`). -/
private theorem certified_folner_upper_limit
    (k r M : Nat) (ms : List Nat) (drop3AP : Bool)
    (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r)
    (hms : ∀ p ∈ ms, 2 ≤ p) (hms_ne : 1 ≤ ms.length)
    (num den : Nat) (hden : 1 ≤ den)
    (ts : List SATemplate) (cost : Nat)
    (hvalid : validTemplatesBool k r M ts = true)
    (hchk : checkAndCostPatterns ms r (num : Int) (-(den : Int))
      (normalizeTerms drop3AP (expandTemplates k ts)) = some cost) :
    let E := absSumCoeffs (expandTemplates k ts) * M
    let K := cost + 1
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, max (M + 1) (E + 1) * (listProd ms) ^ (2 * K * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible k r N D y →
            (den : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int) := by
  intro E K m hm N hN D y h
  let L := 2 * K * m
  have hK_pos : 1 ≤ K := by dsimp only [K]; omega
  have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) hm
  let P := normalizeTerms drop3AP (expandTemplates k ts)
  have hwf := wf_expandTemplates hvalid
  have hP_le : folnerSum L ms 1 (fun s => evalPatMap N s y P) ≤
      ((L ^ ms.length : Nat) : Int) * ((num : Int) * ((N : Int) * (D : Int)) + (-(den : Int)) * sumR N (fun i => y [i]))
      + (cost : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) :=
    checkAndCostPatterns_sound h ms hms hchk
  have hpt : ∀ s : Nat, 1 ≤ s → s ≤ 1 * (listProd ms) ^ L →
      0 ≤ evalPatMap N s y P + (E : Int) * ((s : Int) * (D : Int)) := by
    intro s hs hs_le
    have hMs_lt : M * s < N := by
      have h1 : M + 1 ≤ max (M + 1) (E + 1) := Nat.le_max_left _ _
      have h2 : (M + 1) * (listProd ms) ^ L ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ h1) hN
      have h3 : (M + 1) * s ≤ (M + 1) * (listProd ms) ^ L := by
        rw [Nat.one_mul] at hs_le; exact Nat.mul_le_mul_left _ hs_le
      have h4 : M * s + s = (M + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have h0 : 0 ≤ sumR (N - M * s) (fun t => evalTemplates k y t s ts) := by
      apply sumR_nonneg
      intro t ht
      exact evalTemplates_nonneg h hs (by omega) hvalid
    have heq : sumR (N - M * s) (fun t => evalTemplates k y t s ts) =
        sumR (N - M * s) (fun t => evalTermList y t s (expandTemplates k ts)) :=
      sumR_congr (fun t _ => (evalTermList_expandTemplates k y hs ts).symm)
    rw [heq] at h0
    have happ : sumR (N - M * s) (fun t => evalTermList y t s (expandTemplates k ts)) ≤
        evalPatMap N s y P + (absSumCoeffs (expandTemplates k ts) : Int) * ((M : Int) * (s : Int) * (D : Int)) :=
      sumR_evalTermList_le_patMap h hs (by omega) drop3AP hdrop (expandTemplates k ts) hwf
    have hE_eq : (absSumCoeffs (expandTemplates k ts) : Int) * ((M : Int) * (s : Int) * (D : Int)) =
        (E : Int) * ((s : Int) * (D : Int)) := by
      dsimp only [E]; rw [Int.natCast_mul]; ac_rfl
    omega
  have hsum_nn := folnerSum_nonneg L ms 1 hpt (Nat.le_refl 1) hms
  rw [folnerSum_add] at hsum_nn
  have herr_le : folnerSum L ms 1 (fun s => (E : Int) * ((s : Int) * (D : Int))) ≤
      (E : Int) * (((listProd ms) ^ L : Nat) : Int) * (D : Int) := by
    have hfac : folnerSum L ms 1 (fun s => (E : Int) * ((s : Int) * (D : Int))) =
        ((E : Int) * (D : Int)) * folnerSum L ms 1 (fun s => (s : Int)) := by
      rw [← folnerSum_mul_left]
      exact folnerSum_congr L ms 1 (fun s => by ac_rfl)
    rw [hfac]
    have h1 := Int.mul_le_mul_of_nonneg_left (folnerSum_id_le L ms 1 hms)
      (Int.mul_nonneg (Int.natCast_nonneg E) (Int.natCast_nonneg D))
    have h1i : ((1 : Nat) : Int) = 1 := rfl
    rw [h1i, Int.one_mul] at h1
    have heq : (E : Int) * (D : Int) * (((listProd ms) ^ L : Nat) : Int) =
        (E : Int) * (((listProd ms) ^ L : Nat) : Int) * (D : Int) := by ac_rfl
    omega
  have hE_ND : (E : Int) * (((listProd ms) ^ L : Nat) : Int) * (D : Int) ≤ (N : Int) * (D : Int) := by
    have h1 : E ≤ max (M + 1) (E + 1) := by have := Nat.le_max_right (M + 1) (E + 1); omega
    have h2 : E * (listProd ms) ^ L ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ h1) hN
    have h3 : (E : Int) * (((listProd ms) ^ L : Nat) : Int) ≤ (N : Int) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr h2
    exact Int.mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg D)
  have hLd1_pos : (1 : Int) ≤ ((L ^ (ms.length - 1) : Nat) : Int) := by
    have := pow_pos_of_pos hL_pos (ms.length - 1); omega
  have hND_nn : (0 : Int) ≤ (N : Int) * (D : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D)
  have hE_Ld1 : (E : Int) * (((listProd ms) ^ L : Nat) : Int) * (D : Int) ≤
      ((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hLd1_pos hND_nn
    rw [Int.one_mul] at h1
    exact Int.le_trans hE_ND h1
  have hmain1 : ((L ^ ms.length : Nat) : Int) * ((den : Int) * sumR N (fun i => y [i])) ≤
      ((L ^ ms.length : Nat) : Int) * ((num : Int) * ((N : Int) * (D : Int)))
      + (K : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) := by
    rw [Int.mul_add, Int.neg_mul, Int.mul_neg] at hP_le
    have hK_eq : (K : Int) = (cost : Int) + 1 := by dsimp only [K]; rw [Int.natCast_add]; rfl
    rw [hK_eq, Int.add_mul, Int.one_mul]
    omega
  have hmain_m := Int.mul_le_mul_of_nonneg_left hmain1 (by omega : (0 : Int) ≤ (m : Int))
  rw [Int.mul_add] at hmain_m
  have hL_pow : (L : Int) * ((L ^ (ms.length - 1) : Nat) : Int) = ((L ^ ms.length : Nat) : Int) := by
    have h1 : ms.length = (ms.length - 1) + 1 := by omega
    conv => rhs; rw [h1, Nat.pow_succ, Int.natCast_mul]
    exact Int.mul_comm _ _
  have hKm_le_denL : (m : Int) * (K : Int) ≤ (den : Int) * (L : Int) := by
    have h1 : m * K ≤ L := by
      dsimp only [L]
      have hmul : 1 * (K * m) ≤ 2 * (K * m) := Nat.mul_le_mul_right _ (by decide)
      rw [Nat.one_mul] at hmul
      have heq1 : 2 * K * m = 2 * (K * m) := by ac_rfl
      have heq2 : m * K = K * m := Nat.mul_comm m K
      omega
    have h2 : L ≤ den * L := by
      have := Nat.mul_le_mul_right L hden
      rwa [Nat.one_mul] at this
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr (Nat.le_trans h1 h2)
  have herr_m : (m : Int) * ((K : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int)))) ≤
      ((L ^ ms.length : Nat) : Int) * ((den : Int) * ((N : Int) * (D : Int))) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hKm_le_denL
      (Int.mul_nonneg (Int.natCast_nonneg (L ^ (ms.length - 1))) hND_nn)
    have hL_eq : (den : Int) * (L : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) =
        ((L ^ ms.length : Nat) : Int) * ((den : Int) * ((N : Int) * (D : Int))) := by
      have : (den : Int) * (L : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) =
          ((L : Int) * ((L ^ (ms.length - 1) : Nat) : Int)) * ((den : Int) * ((N : Int) * (D : Int))) := by ac_rfl
      rw [this, hL_pow]
    have hM_eq : (m : Int) * ((K : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int)))) =
        (m : Int) * (K : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) := by ac_rfl
    omega
  have hcomb : ((L ^ ms.length : Nat) : Int) * ((den : Int) * (m : Int) * sumR N (fun i => y [i])) ≤
      ((L ^ ms.length : Nat) : Int) * (((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int)) := by
    have e1 : (m : Int) * (((L ^ ms.length : Nat) : Int) * ((den : Int) * sumR N (fun i => y [i]))) =
        ((L ^ ms.length : Nat) : Int) * ((den : Int) * (m : Int) * sumR N (fun i => y [i])) := by ac_rfl
    have e2 : (m : Int) * (((L ^ ms.length : Nat) : Int) * ((num : Int) * ((N : Int) * (D : Int)))) =
        ((L ^ ms.length : Nat) : Int) * ((num : Int) * (m : Int) * ((N : Int) * (D : Int))) := by ac_rfl
    have e3 : ((L ^ ms.length : Nat) : Int) * (((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int)) =
        ((L ^ ms.length : Nat) : Int) * ((num : Int) * (m : Int) * ((N : Int) * (D : Int)))
        + ((L ^ ms.length : Nat) : Int) * ((den : Int) * ((N : Int) * (D : Int))) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add]
      have a1 : (num : Int) * (m : Int) * (N : Int) * (D : Int) = (num : Int) * (m : Int) * ((N : Int) * (D : Int)) := by ac_rfl
      have a2 : (den : Int) * (N : Int) * (D : Int) = (den : Int) * ((N : Int) * (D : Int)) := by ac_rfl
      rw [a1, a2]
    omega
  have hLd_pos : (0 : Int) < ((L ^ ms.length : Nat) : Int) := by
    have := pow_pos_of_pos hL_pos ms.length; omega
  exact Int.le_of_mul_le_mul_left hcomb hLd_pos

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

private theorem scale_div_le {g : Int} (hg : 0 < g) {a b : Int}
    (h : g * a ≤ g * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hg

/-! ## Section 5. Theorem 2 — Exact Zero-Gap Limit `lim SA_2(H_4(N)) / N = 21 / 34` -/

/-- The 5 symmetrized affine templates (10 total, offsets in `0..7`) certifying `SA_2(H_4) ≤ 21/34`
    over the 3D multiplicative Følner box `[2, 3, 5]`. -/
def templates_SA2_H4 : List SATemplate := [
  -- 2 * ap20(2, 5) + reflection (x ↦ 7 - x)
  { w := 2,  a0 := 2, d0 := 1, I := [2, 5], J := [] },
  { w := 2,  a0 := 2, d0 := 1, I := [5, 2], J := [] },
  -- 11 * ap20(3, 4) + reflection
  { w := 11, a0 := 2, d0 := 1, I := [3, 4], J := [] },
  { w := 11, a0 := 2, d0 := 1, I := [4, 3], J := [] },
  -- 11 * ap11(3, 1) + reflection (4, 6)
  { w := 11, a0 := 2, d0 := 1, I := [3], J := [1] },
  { w := 11, a0 := 2, d0 := 1, I := [4], J := [6] },
  -- 7 * ap11(3, 7) + reflection (4, 0)
  { w := 7,  a0 := 2, d0 := 1, I := [3], J := [7] },
  { w := 7,  a0 := 2, d0 := 1, I := [4], J := [0] },
  -- 7 * ap02(6, 7) + reflection (1, 0)
  { w := 7,  a0 := 2, d0 := 1, I := [], J := [6, 7] },
  { w := 7,  a0 := 2, d0 := 1, I := [], J := [1, 0] }
]

private theorem hvalid_SA2_H4 : validTemplatesBool 4 2 7 templates_SA2_H4 = true := by decide
private theorem hchk_SA2_H4 :
    checkAndCostPatterns [2, 3, 5] 2 42 (-68)
      (normalizeTerms false (expandTemplates 4 templates_SA2_H4)) = some 134 := by decide
private theorem hE_SA2_H4 : absSumCoeffs (expandTemplates 4 templates_SA2_H4) * 7 = 7546 := by decide

/-- **MAIN THEOREM 2 (EXACT ZERO-GAP LIMIT `lim SA_2(H_4(N)) / N = 21 / 34`)**:
    1. Exact lower bound for every `N : Nat`: `SA_2(H_4(N)) ≥ (21 / 34) * N` via `Rook(3, 3)`.
    2. Exact upper convergence for every `m ≥ 1` and `N ≥ 7547 * 30^(270 * m)`:
       `34 * m * sumY1 N y ≤ (21 * m + 34) * N * D` (i.e. `SA_2(H_4(N)) / N ≤ 21/34 + 1/m`). -/
theorem sa2_H4_exact_limit_21_over_34 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 4 2 N 34 y ∧
      sumR N (fun i => y [i]) = 21 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 7547 * 30 ^ (270 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 4 2 N D y →
            34 * (m : Int) * sumR N (fun i => y [i]) ≤
              (21 * (m : Int) + 34) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 4 2 N (by decide)
    exact ⟨rookY 4 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 4 2 7 [2, 3, 5] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> omega)
      (by decide) 42 68 (by decide) templates_SA2_H4 134 hvalid_SA2_H4 hchk_SA2_H4 m hm N
      (by
        rw [hE_SA2_H4]
        have hp : listProd [2, 3, 5] = 30 := rfl
        rw [hp]
        have hmax : max (7 + 1) (7546 + 1) = 7547 := rfl
        have hexp : 2 * (134 + 1) * m = 270 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 2) (by decide)
    have hL : (2 : Int) * (34 * (m : Int) * sumR N (fun i => y [i])) =
        (68 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (2 : Int) * 34 = 68 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (2 : Int) * ((21 * (m : Int) + 34) * (N : Int) * (D : Int)) =
        (42 * (m : Int) + 68) * (N : Int) * (D : Int) := by
      have h1 : (2 : Int) * (21 * (m : Int) + 34) = 42 * (m : Int) + 68 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 6. Theorem 3 — Exact Zero-Gap Limit `lim SA_2(H_5(N)) / N = 52 / 73` -/

/-- The 11 symmetrized step-2 affine templates (22 total, offsets in `0..12`) certifying
    `SA_2(H_5) ≤ 52/73` over the 4D multiplicative Følner box `[2, 3, 5, 7]`. -/
def templates_SA2_H5 : List SATemplate := [
  { w := 16,  a0 := 2, d0 := 2, I := [], J := [3, 7] },
  { w := 16,  a0 := 2, d0 := 2, I := [], J := [9, 5] },
  { w := 31,  a0 := 2, d0 := 2, I := [], J := [3, 9] },
  { w := 31,  a0 := 2, d0 := 2, I := [], J := [9, 3] },
  { w := 53,  a0 := 2, d0 := 2, I := [], J := [5, 7] },
  { w := 53,  a0 := 2, d0 := 2, I := [], J := [7, 5] },
  { w := 30,  a0 := 2, d0 := 2, I := [], J := [7, 12] },
  { w := 30,  a0 := 2, d0 := 2, I := [], J := [5, 0] },
  { w := 30,  a0 := 2, d0 := 2, I := [2], J := [5] },
  { w := 30,  a0 := 2, d0 := 2, I := [10], J := [7] },
  { w := 62,  a0 := 2, d0 := 2, I := [4], J := [3] },
  { w := 62,  a0 := 2, d0 := 2, I := [8], J := [9] },
  { w := 92,  a0 := 2, d0 := 2, I := [4], J := [5] },
  { w := 92,  a0 := 2, d0 := 2, I := [8], J := [7] },
  { w := 120, a0 := 2, d0 := 2, I := [4], J := [7] },
  { w := 120, a0 := 2, d0 := 2, I := [8], J := [5] },
  { w := 16,  a0 := 2, d0 := 2, I := [8], J := [11] },
  { w := 16,  a0 := 2, d0 := 2, I := [4], J := [1] },
  { w := 190, a0 := 2, d0 := 2, I := [2, 4], J := [] },
  { w := 190, a0 := 2, d0 := 2, I := [10, 8], J := [] },
  { w := 20,  a0 := 2, d0 := 2, I := [2, 8], J := [] },
  { w := 20,  a0 := 2, d0 := 2, I := [10, 4], J := [] }
]

private theorem hvalid_SA2_H5 : validTemplatesBool 5 2 12 templates_SA2_H5 = true := by decide
private theorem hchk_SA2_H5 :
    checkAndCostPatterns [2, 3, 5, 7] 2 1040 (-1460)
      (normalizeTerms false (expandTemplates 5 templates_SA2_H5)) = some 4230 := by decide
private theorem hE_SA2_H5 : absSumCoeffs (expandTemplates 5 templates_SA2_H5) * 12 = 295920 := by decide

/-- **MAIN THEOREM 3 (EXACT ZERO-GAP LIMIT `lim SA_2(H_5(N)) / N = 52 / 73`)**:
    1. Exact lower bound for every `N : Nat`: `SA_2(H_5(N)) ≥ (52 / 73) * N` via `Rook(3, 4)`.
    2. Exact upper convergence for every `m ≥ 1` and `N ≥ 295921 * 210^(8462 * m)`:
       `73 * m * sumY1 N y ≤ (52 * m + 73) * N * D` (i.e. `SA_2(H_5(N)) / N ≤ 52/73 + 1/m`). -/
theorem sa2_H5_exact_limit_52_over_73 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 5 2 N 73 y ∧
      sumR N (fun i => y [i]) = 52 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 295921 * 210 ^ (8462 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 5 2 N D y →
            73 * (m : Int) * sumR N (fun i => y [i]) ≤
              (52 * (m : Int) + 73) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 5 2 N (by decide)
    exact ⟨rookY 5 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 5 2 12 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1040 1460 (by decide) templates_SA2_H5 4230 hvalid_SA2_H5 hchk_SA2_H5 m hm N
      (by
        rw [hE_SA2_H5]
        have hp : listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (12 + 1) (295920 + 1) = 295921 := rfl
        have hexp : 2 * (4230 + 1) * m = 8462 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 20) (by decide)
    have hL : (20 : Int) * (73 * (m : Int) * sumR N (fun i => y [i])) =
        (1460 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (20 : Int) * 73 = 1460 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (20 : Int) * ((52 * (m : Int) + 73) * (N : Int) * (D : Int)) =
        (1040 * (m : Int) + 1460) * (N : Int) * (D : Int) := by
      have h1 : (20 : Int) * (52 * (m : Int) + 73) = 1040 * (m : Int) + 1460 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 7. Theorem 4 — Strict Round-3 vs Round-2 Asymptotic Separation `SA_3(H_3) ∈ [8/21, 8/19] < 6/13` -/

/-- The 9 symmetrized affine templates (18 total, offsets in `0..12`, `A = {5, 6, 7}`) certifying
    `limsup SA_3(H_3(N)) / N ≤ 8 / 19 < 6 / 13` over the 4D Følner box `[2, 3, 5, 7]`. -/
def templates_SA3_H3 : List SATemplate := [
  -- 2 * ap11(5, 3) + refl (7, 9)
  { w := 2, a0 := 5, d0 := 1, I := [5], J := [3] },
  { w := 2, a0 := 5, d0 := 1, I := [7], J := [9] },
  -- 6 * ap11(5, 9) + refl (7, 3)
  { w := 6, a0 := 5, d0 := 1, I := [5], J := [9] },
  { w := 6, a0 := 5, d0 := 1, I := [7], J := [3] },
  -- 2 * ap03(2, 4, 8) + refl (10, 8, 4)
  { w := 2, a0 := 5, d0 := 1, I := [], J := [2, 4, 8] },
  { w := 2, a0 := 5, d0 := 1, I := [], J := [10, 8, 4] },
  -- 2 * ap03(9, 10, 12) + refl (3, 2, 0)
  { w := 2, a0 := 5, d0 := 1, I := [], J := [9, 10, 12] },
  { w := 2, a0 := 5, d0 := 1, I := [], J := [3, 2, 0] },
  -- 7 * ap12(5, [3, 4]) + refl (7, [9, 8])
  { w := 7, a0 := 5, d0 := 1, I := [5], J := [3, 4] },
  { w := 7, a0 := 5, d0 := 1, I := [7], J := [9, 8] },
  -- 2 * ap12(7, [2, 12]) + refl (5, [10, 0])
  { w := 2, a0 := 5, d0 := 1, I := [7], J := [2, 12] },
  { w := 2, a0 := 5, d0 := 1, I := [5], J := [10, 0] },
  -- 2 * ap1_2out(5, [1, 11]) + refl (7, [11, 1])
  { w := 2, a0 := 5, d0 := 1, I := [5, 1, 11], J := [] },
  { w := 2, a0 := 5, d0 := 1, I := [7, 11, 1], J := [] },
  -- 2 * ap1_2out(6, [1, 3]) + refl (6, [11, 9])
  { w := 2, a0 := 5, d0 := 1, I := [6, 1, 3], J := [] },
  { w := 2, a0 := 5, d0 := 1, I := [6, 11, 9], J := [] },
  -- 2 * ap1_2out(6, [2, 9]) + refl (6, [10, 3])
  { w := 2, a0 := 5, d0 := 1, I := [6, 2, 9], J := [] },
  { w := 2, a0 := 5, d0 := 1, I := [6, 10, 3], J := [] }
]

private theorem hvalid_SA3_H3 : validTemplatesBool 3 3 12 templates_SA3_H3 = true := by decide
private theorem hchk_SA3_H3 :
    checkAndCostPatterns [2, 3, 5, 7] 3 16 (-38)
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3)) = some 124 := by decide
private theorem hE_SA3_H3 : absSumCoeffs (expandTemplates 3 templates_SA3_H3) * 12 = 10800 := by decide

/-- **MAIN THEOREM 4 (UNCONDITIONAL ROUND-3 WINDOW & STRICT SEPARATION FROM ROUND-2)**:
    1. Exact lower bound for every `N : Nat`: `SA_3(H_3(N)) ≥ (8 / 21) * N` via `Rook(4, 2)`.
    2. Exact upper bound for every `m ≥ 1` and `N ≥ 10801 * 210^(250 * m)`:
       `19 * m * sumY1 N y ≤ (8 * m + 19) * N * D` (i.e. `limsup SA_3(H_3(N)) / N ≤ 8 / 19`).
    3. Strict asymptotic separation from Round-2 (`6 / 13`): `8 / 19 < 6 / 13` (`104 < 114`). -/
theorem sa3_H3_strict_separation_from_sa2 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 3 N 21 y ∧
      sumR N (fun i => y [i]) = 8 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 10801 * 210 ^ (250 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            19 * (m : Int) * sumR N (fun i => y [i]) ≤
              (8 * (m : Int) + 19) * (N : Int) * (D : Int)) ∧
    (8 * 13 < 6 * 19) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 3 N (by decide)
    exact ⟨rookY 3 3, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 12 [2, 3, 5, 7] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 16 38 (by decide) templates_SA3_H3 124 hvalid_SA3_H3 hchk_SA3_H3 m hm N
      (by
        rw [hE_SA3_H3]
        have hp : listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (12 + 1) (10800 + 1) = 10801 := rfl
        have hexp : 2 * (124 + 1) * m = 250 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 2) (by decide)
    have hL : (2 : Int) * (19 * (m : Int) * sumR N (fun i => y [i])) =
        (38 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (2 : Int) * 19 = 38 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (2 : Int) * ((8 * (m : Int) + 19) * (N : Int) * (D : Int)) =
        (16 * (m : Int) + 38) * (N : Int) * (D : Int) := by
      have h1 : (2 : Int) * (8 * (m : Int) + 19) = 16 * (m : Int) + 38 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

end RookFolnerSA

