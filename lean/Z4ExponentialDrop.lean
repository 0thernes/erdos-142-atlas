-- SPDX-License-Identifier: Apache-2.0
import Z4RankObstruction

/-!
# Exponential `F_2`-Rank Drop for `α_4(Z_4^n)`: `α_4(Z_4^n) ≤ 2^(2n-1) + n + 3` (`∀ n ≥ 4`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
Lean 4.35.0 axioms (`[propext, Quot.sound]` — zero `Classical.choice`!).

Upgrades the strict-drop theorem of `Z4RankObstruction.lean` (`α_4(Z_4^n) ≤ 2^(2n-1) + 2^(n-1) - 1`,
constant drop `1`) to an **exponentially growing drop `Δ ≥ 2^(n-1) - n - 3`** for **every**
dimension `n ≥ 4`, collapsing the excess above the half-group density `|Z_4^n| / 2 = 2^(2n-1)`
from exponential `2^(n-1)` down to linear `n + 3`!

## Proof Architecture (Elementary Four-Coset Subspace Closure + `F_2^U` Rank-Defect Pigeonhole)

1. **Three-Fourths Subspace Closure Lemma (`subspace_closure_three_fourths`):**
   For any nonempty `A ⊆ F_2^n` with sumset `S = A ⊕ A`: if `4 * |A| > 3 * |S|`, then
   every `s ∈ S` has `|A ∩ (A ⊕ s)| ≥ 2|A| - |S| > |S|/2`, so `I_s ∩ I_t ≠ ∅` for all `s, t ∈ S`,
   forcing `S` to be an XOR-closed subspace of `F_2^n`.

2. **Four-Coset Index Dichotomy (`subspace_card_four_cosets` & `hyperplane_of_gt_three_eighths`):**
   If an XOR-closed `S ⊆ F_2^n` satisfies `|S| < 2^(n-1)`, picking `x_1 ∉ S` and
   `x_2 ∉ S ∪ (x_1 ⊕ S)` produces four pairwise disjoint cosets of `S`, giving `4 * |S| ≤ 2^n`.
   Hence for every fiber `A` with `|A| > 3 * 2^(n-3)`:
   - `|A ⊕ A| ≥ 2^(n-1)` (equivalently `|H(A)| ≤ 2^(n-1)`), and
   - equality `|H(A)| = 2^(n-1)` forces `A ⊕ A` to be an index-2 hyperplane subgroup, so
     `avoidsDir n A` is a linear functional `d ↦ ⟨a_c, d⟩` over `F_2`!

3. **Quantitative Fiber-Slack Double-Counting:**
   For any 4-AP-free `S ⊆ Z_4^n` with a heavy fiber (translated to `c = 0`), partition the
   `2^n - 1` nonzero fibers into `H_lin` (hyperplane, `h`), `B_nonhyp` (large non-hyperplane, `b`),
   and `G_small` (`|A_c| ≤ 3 * 2^(n-3)`, `g`). Using the universal bound `|A_c ⊕ A_c| ≥ |A_c|`
   (`deg(c) ≤ (2^(n-1) - 1) + r_c` for every `c ≠ 0`), exact edge-counting over `nz` yields:
     `|E_dbl(H_lin)| + b ≤ Δ`   and   `2^(n-3) * g ≤ Δ`.

4. **`F_2^U` Pigeonhole Rank-Defect Bound (`hyperplane_rank_defect_bound`):**
   Let `U ⊆ H_lin` be the vertices incident to double-covered edges (`|U| ≤ 2 * |E_dbl(H_lin)|`).
   Any vector `v : H_lin → F_2` with `⊕ v = 0`, `⊕ v_c c = 0`, `⊕ v_c a_c = 0`, and `v|_U = 0`
   satisfies `v_c = (M v)_c = 0` for all `c ∉ U`, forcing `v = 0`. Pigeonhole on
   `2^h > 2^(1 + 2n + |U|)` gives `h ≤ 1 + 2n + 2 * |E_dbl(H_lin)|`.

5. **HEADLINE THEOREMS:**
   - `z4Pow_exponential_drop_exact`: `∀ n ≥ 4`, `(2^(n-2) + 1) * Δ ≥ 2^(n-3) * (2^n - 2 - 2n)`.
   - `z4Pow_upper_half_plus_linear`: `∀ n ≥ 4`, `α_4(Z_4^n) ≤ 2^(2n-1) + n + 3`.
   - Concrete sharp corollaries: `α_4(Z_4^4) ≤ 133`, `α_4(Z_4^5) ≤ 519`, `α_4(Z_4^10) ≤ 524300`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Z4ExponentialDrop

open Order64Abelian Exponent4GroupBound Z4RankObstruction

/-! ## Section 1. Bitwise XOR & Cardinality Helpers -/

private theorem pow2_pos_ed (n : Nat) : 0 < 2 ^ n := Nat.pow_pos (by decide)

private theorem xor_self_ed (a : Nat) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; simp

private theorem xor_assoc_ed (a b c : Nat) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

private theorem xor_cancel_invol_left_ed (a d : Nat) : d ^^^ (d ^^^ a) = a := by
  rw [← xor_assoc_ed, xor_self_ed, Nat.zero_xor]

private theorem xor_cancel_left_ed {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  have h1 := congrArg (fun x => c ^^^ x) h
  rw [xor_cancel_invol_left_ed, xor_cancel_invol_left_ed] at h1
  exact h1

private theorem xor_eq_zero_iff_ed {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : a ^^^ b = a ^^^ a := by rw [h, xor_self_ed]
    exact (xor_cancel_left_ed h1).symm
  · rintro rfl; exact xor_self_ed a

private def fxor {n : Nat} (x y : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

private theorem fxor_comm {n : Nat} (x y : Fin (2 ^ n)) : fxor x y = fxor y x :=
  Fin.ext (Nat.xor_comm x.val y.val)

private theorem fxor_assoc {n : Nat} (x y z : Fin (2 ^ n)) :
    fxor (fxor x y) z = fxor x (fxor y z) :=
  Fin.ext (xor_assoc_ed x.val y.val z.val)

private theorem fxor_self {n : Nat} (x : Fin (2 ^ n)) : fxor x x = ⟨0, pow2_pos_ed n⟩ :=
  Fin.ext (xor_self_ed x.val)

private theorem fxor_zero_left {n : Nat} (x : Fin (2 ^ n)) :
    fxor ⟨0, pow2_pos_ed n⟩ x = x :=
  Fin.ext (Nat.zero_xor x.val)

private theorem fxor_zero_right {n : Nat} (x : Fin (2 ^ n)) :
    fxor x ⟨0, pow2_pos_ed n⟩ = x :=
  Fin.ext (Nat.xor_zero x.val)

private theorem fxor_invol_left {n : Nat} (d x : Fin (2 ^ n)) :
    fxor d (fxor d x) = x :=
  Fin.ext (xor_cancel_invol_left_ed x.val d.val)

private theorem fxor_inj_left {n : Nat} (d : Fin (2 ^ n)) :
    ∀ x y : Fin (2 ^ n), fxor d x = fxor d y → x = y := by
  intro x y h
  have := congrArg (fxor d) h
  rw [fxor_invol_left, fxor_invol_left] at this
  exact this

private theorem nodup_filter_ed {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) :
    (l.filter p).Nodup :=
  List.Pairwise.filter p h

private theorem nodup_map_inj_ed {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) h

private theorem nodup_subset_len_ed {α : Type} [DecidableEq α] {A B : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hrec := ih hnd_as (fun x hx =>
      (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    have her : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]; omega

/-- Constructive existence of an element with `P x = true` when `0 < subsetCard P`. -/
private theorem exists_of_card_pos {m : Nat} {P : Fin m → Bool} (h : 0 < subsetCard P) :
    ∃ x : Fin m, P x = true := by
  unfold subsetCard at h
  cases hf : (List.finRange m).filter P with
  | nil => rw [hf] at h; simp at h
  | cons x _ =>
    have hx : x ∈ (List.finRange m).filter P := hf ▸ List.mem_cons_self ..
    exact ⟨x, (List.mem_filter.mp hx).2⟩

/-- Cardinality of a shifted subset `u ↦ P (fxor d u)` equals `subsetCard P`. -/
private theorem card_fxor_shift {n : Nat} (P : Fin (2 ^ n) → Bool) (d : Fin (2 ^ n)) :
    subsetCard (fun u => P (fxor d u)) = subsetCard P := by
  have hperm : ((List.finRange (2 ^ n)).map (fxor d)).Perm (List.finRange (2 ^ n)) :=
    (List.perm_ext_iff_of_nodup (nodup_map_inj_ed (fxor_inj_left d) (List.nodup_finRange _))
      (List.nodup_finRange _)).mpr fun y =>
      ⟨fun _ => List.mem_finRange y,
       fun _ => List.mem_map.mpr ⟨fxor d y, List.mem_finRange _, fxor_invol_left d y⟩⟩
  have hlen := (hperm.filter P).length_eq
  rw [List.filter_map, List.length_map] at hlen
  exact hlen

/-- Complement cardinality: `subsetCard P + subsetCard (fun x => !P x) = m`. -/
private theorem card_add_not {m : Nat} (P : Fin m → Bool) :
    subsetCard P + subsetCard (fun x => !P x) = m := by
  have hgen : ∀ l : List (Fin m), (l.filter P).length + (l.filter (fun x => !P x)).length = l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases P x <;> simp <;> omega
  have h := hgen (List.finRange m)
  rw [List.length_finRange] at h; exact h

/-- Monotonicity of `subsetCard`: if `P x = true → Q x = true` then `subsetCard P ≤ subsetCard Q`. -/
private theorem card_le_of_imp {m : Nat} {P Q : Fin m → Bool}
    (h : ∀ x, P x = true → Q x = true) : subsetCard P ≤ subsetCard Q := by
  apply nodup_subset_len_ed (nodup_filter_ed P (List.nodup_finRange m))
  intro x hx
  simp only [List.mem_filter, List.mem_finRange, true_and] at hx ⊢
  exact h x hx

/-- Inclusion–exclusion on Boolean predicates: `|P ∧ Q| + |P ∨ Q| = |P| + |Q|`. -/
private theorem card_and_add_or {m : Nat} (P Q : Fin m → Bool) :
    subsetCard (fun x => P x && Q x) + subsetCard (fun x => P x || Q x) =
    subsetCard P + subsetCard Q := by
  have hgen : ∀ l : List (Fin m),
      (l.filter (fun x => P x && Q x)).length + (l.filter (fun x => P x || Q x)).length =
      (l.filter P).length + (l.filter Q).length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      cases P x <;> cases Q x <;> simp <;> omega
  exact hgen (List.finRange m)

/-! ## Section 2. Three-Fourths Subspace Closure & Four-Coset Hyperplane Lemma -/

/-- Exact sumset indicator `inSumset n A s = true ↔ s ∈ A ⊕ A` (complement of `avoidsDir`). -/
def inSumset (n : Nat) (A : Fin (2 ^ n) → Bool) (s : Fin (2 ^ n)) : Bool :=
  !avoidsDir n A s

theorem inSumset_iff {n : Nat} {A : Fin (2 ^ n) → Bool} {s : Fin (2 ^ n)} :
    inSumset n A s = true ↔ ∃ v : Fin (2 ^ n), A v = true ∧ A (fxor v s) = true := by
  unfold inSumset avoidsDir
  constructor
  · intro h
    have hf : ((List.finRange (2 ^ n)).all fun v => !(A v && A (fxor v s))) = false := by
      cases hh : ((List.finRange (2 ^ n)).all fun v => !(A v && A (fxor v s)))
      · rfl
      · change (!(List.all (List.finRange (2 ^ n)) fun v => !(A v && A (fxor v s)))) = true at h
        rw [hh] at h; cases h
    have hfind : ∀ l : List (Fin (2 ^ n)),
        (l.all fun v => !(A v && A (fxor v s))) = false →
        ∃ v ∈ l, A v = true ∧ A (fxor v s) = true := by
      intro l; induction l with
      | nil => intro h0; cases h0
      | cons u us ih =>
        intro h0; simp only [List.all_cons, Bool.and_eq_false_iff] at h0
        rcases h0 with hu | hus
        · cases ha1 : A u <;> cases ha2 : A (fxor u s)
          · simp [ha1, ha2] at hu
          · simp [ha1, ha2] at hu
          · simp [ha1, ha2] at hu
          · exact ⟨u, List.mem_cons_self .., ha1, ha2⟩
        · obtain ⟨v, hv, h1, h2⟩ := ih hus
          exact ⟨v, List.mem_cons_of_mem _ hv, h1, h2⟩
    obtain ⟨v, _, h1, h2⟩ := hfind (List.finRange (2 ^ n)) hf
    exact ⟨v, h1, h2⟩
  · rintro ⟨v, hv1, hv2⟩
    have hf : ((List.finRange (2 ^ n)).all fun u => !(A u && A (fxor u s))) = false := by
      cases hh : ((List.finRange (2 ^ n)).all fun u => !(A u && A (fxor u s)))
      · rfl
      · have := List.all_eq_true.mp hh v (List.mem_finRange v)
        simp [hv1, hv2] at this
    change (!(List.all (List.finRange (2 ^ n)) fun u => !(A u && A (fxor u s)))) = true
    rw [hf]; rfl

theorem card_inSumset_add_avoids (n : Nat) (A : Fin (2 ^ n) → Bool) :
    subsetCard (inSumset n A) + subsetCard (avoidsDir n A) = 2 ^ n := by
  have h := card_add_not (avoidsDir n A)
  unfold inSumset; omega

/-- Universal sumset lower bound: for any nonempty `A ⊆ F_2^n`, `|A| ≤ |A ⊕ A|`. -/
theorem card_le_card_inSumset {n : Nat} {A : Fin (2 ^ n) → Bool} (hpos : 0 < subsetCard A) :
    subsetCard A ≤ subsetCard (inSumset n A) := by
  obtain ⟨a0, ha0⟩ := exists_of_card_pos hpos
  rw [← card_fxor_shift A a0]
  apply card_le_of_imp; intro u hu
  rw [inSumset_iff]
  exact ⟨a0, ha0, hu⟩

/-- **LEMMA 1 (Three-Fourths Subspace Closure Lemma)**:
    For ANY nonempty `A ⊆ F_2^n`, if `3 * |A ⊕ A| < 4 * |A|`, then `A ⊕ A` is an
    XOR-closed subspace of `F_2^n` (`0 ∈ A ⊕ A` and `s, t ∈ A ⊕ A → s ⊕ t ∈ A ⊕ A`)! -/
theorem subspace_closure_three_fourths {n : Nat} {A : Fin (2 ^ n) → Bool}
    (hpos : 0 < subsetCard A) (h34 : 3 * subsetCard (inSumset n A) < 4 * subsetCard A) :
    inSumset n A ⟨0, pow2_pos_ed n⟩ = true ∧
    (∀ s t : Fin (2 ^ n), inSumset n A s = true → inSumset n A t = true →
      inSumset n A (fxor s t) = true) := by
  have hAleS := card_le_card_inSumset hpos
  constructor
  · obtain ⟨a0, ha0⟩ := exists_of_card_pos hpos
    rw [inSumset_iff]
    exact ⟨a0, ha0, by rw [fxor_zero_right]; exact ha0⟩
  · intro s t hs ht
    -- For any `r ∈ A ⊕ A`, `|{v : A v ∧ A (v ⊕ r)}| ≥ 2 * |A| - |A ⊕ A|`!
    have hinter_ge : ∀ r : Fin (2 ^ n), inSumset n A r = true →
        2 * subsetCard A ≤ subsetCard (fun v => A v && A (fxor v r)) + subsetCard (inSumset n A) := by
      intro r hr
      obtain ⟨a1, ha1, ha2⟩ := inSumset_iff.mp hr
      let a2 := fxor a1 r
      let P : Fin (2 ^ n) → Bool := fun u => A (fxor a1 u)
      let Q : Fin (2 ^ n) → Bool := fun u => A (fxor a2 u)
      have hP : subsetCard P = subsetCard A := card_fxor_shift A a1
      have hQ : subsetCard Q = subsetCard A := card_fxor_shift A a2
      have hPQ_or_le : subsetCard (fun u => P u || Q u) ≤ subsetCard (inSumset n A) := by
        apply card_le_of_imp; intro u hu
        rcases Bool.or_eq_true_iff.mp hu with hp | hq
        · exact inSumset_iff.mpr ⟨a1, ha1, hp⟩
        · exact inSumset_iff.mpr ⟨a2, ha2, hq⟩
      have hPQ_and_eq : subsetCard (fun u => P u && Q u) =
                        subsetCard (fun v => A v && A (fxor v r)) := by
        have hshift := card_fxor_shift (fun v => A v && A (fxor v r)) a1
        rw [← hshift]
        congr 1; funext u
        dsimp only [P, Q, a2]
        have heq : fxor (fxor a1 u) r = fxor (fxor a1 r) u := by
          rw [fxor_assoc, fxor_comm u r, ← fxor_assoc]
        rw [heq]
      have hie := card_and_add_or P Q
      rw [hP, hQ, hPQ_and_eq] at hie
      omega
    have hIs := hinter_ge s hs
    have hIt := hinter_ge t ht
    let Is : Fin (2 ^ n) → Bool := fun v => A v && A (fxor v s)
    let It : Fin (2 ^ n) → Bool := fun v => A v && A (fxor v t)
    have hor_le : subsetCard (fun v => Is v || It v) ≤ subsetCard A := by
      apply card_le_of_imp; intro v hv
      rcases Bool.or_eq_true_iff.mp hv with h1 | h2
      · exact (Bool.and_eq_true_iff.mp h1).1
      · exact (Bool.and_eq_true_iff.mp h2).1
    have hie2 := card_and_add_or Is It
    change 2 * subsetCard A ≤ subsetCard Is + subsetCard (inSumset n A) at hIs
    change 2 * subsetCard A ≤ subsetCard It + subsetCard (inSumset n A) at hIt
    have hpos_int : 0 < subsetCard (fun v => Is v && It v) := by omega
    obtain ⟨v, hv⟩ := exists_of_card_pos hpos_int
    have h1 := (Bool.and_eq_true_iff.mp hv).1
    have h2 := (Bool.and_eq_true_iff.mp hv).2
    have hvs : A (fxor v s) = true := (Bool.and_eq_true_iff.mp h1).2
    have hvt : A (fxor v t) = true := (Bool.and_eq_true_iff.mp h2).2
    rw [inSumset_iff]
    refine ⟨fxor v s, hvs, ?_⟩
    have heq : fxor (fxor v s) (fxor s t) = fxor v t := by
      rw [fxor_assoc, fxor_invol_left]
    rw [heq]; exact hvt

/-- **LEMMA 2 (Four-Coset Index Dichotomy)**:
    If `S ⊆ F_2^n` is XOR-closed (`0 ∈ S` and `x, y ∈ S → x ⊕ y ∈ S`) and `2 * |S| < 2^n`,
    then `4 * |S| ≤ 2^n`! -/
theorem subspace_four_cosets {n : Nat} {S : Fin (2 ^ n) → Bool}
    (_h0 : S ⟨0, pow2_pos_ed n⟩ = true)
    (hclosed : ∀ x y, S x = true → S y = true → S (fxor x y) = true)
    (hlt : 2 * subsetCard S < 2 ^ n) :
    4 * subsetCard S ≤ 2 ^ n := by
  -- Pick `x1 ∉ S` (exists since `|S| < 2^n`).
  have hnotS_pos : 0 < subsetCard (fun x => !S x) := by
    have := card_add_not S; omega
  obtain ⟨x1, hx1_not⟩ := exists_of_card_pos hnotS_pos
  have hx1 : S x1 = false := by cases h : S x1 <;> simp_all
  -- Define `U2 := S ∪ (x1 ⊕ S)`, check disjointness and `|U2| = 2 * |S| < 2^n`.
  let C1 : Fin (2 ^ n) → Bool := fun x => S (fxor x1 x)
  have hC1_card : subsetCard C1 = subsetCard S := card_fxor_shift S x1
  have hdisj01 : ∀ x, ¬ (S x = true ∧ C1 x = true) := by
    intro x ⟨h1, h2⟩
    have := hclosed x (fxor x1 x) h1 h2
    have heq : fxor x (fxor x1 x) = x1 := by rw [fxor_comm x1 x, ← fxor_assoc, fxor_comm x x, fxor_self, fxor_zero_left]
    rw [heq, hx1] at this; cases this
  have hU2_card : subsetCard (fun x => S x || C1 x) = 2 * subsetCard S := by
    have hie := card_and_add_or S C1
    have hand0 : subsetCard (fun x => S x && C1 x) = 0 := by
      unfold subsetCard
      have hf : (List.finRange (2 ^ n)).filter (fun x => S x && C1 x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x _ h
        exact hdisj01 x (Bool.and_eq_true_iff.mp h)
      rw [hf]; rfl
    rw [hand0, hC1_card] at hie; omega
  -- Pick `x2 ∉ S ∪ (x1 ⊕ S)` (exists since `2 * |S| < 2^n`)!
  have hnotU2_pos : 0 < subsetCard (fun x => !(S x || C1 x)) := by
    have := card_add_not (fun x => S x || C1 x); omega
  obtain ⟨x2, hx2_not⟩ := exists_of_card_pos hnotU2_pos
  have hx2_f : (S x2 || C1 x2) = false := by cases h : (S x2 || C1 x2) <;> simp_all
  have hx2 : S x2 = false := by cases h : S x2 <;> simp_all
  have hx12 : S (fxor x1 x2) = false := by
    dsimp only [C1] at hx2_f; cases h : S (fxor x1 x2) <;> simp_all
  -- Define `U2_shift := x2 ⊕ U2` (`= (x2 ⊕ S) ∪ ((x1 ⊕ x2) ⊕ S)`), disjoint from `U2`!
  let U2 : Fin (2 ^ n) → Bool := fun x => S x || C1 x
  let U2s : Fin (2 ^ n) → Bool := fun x => U2 (fxor x2 x)
  have hU2s_card : subsetCard U2s = 2 * subsetCard S := by
    rw [card_fxor_shift U2 x2, hU2_card]
  have hdisj_U2 : ∀ x, ¬ (U2 x = true ∧ U2s x = true) := by
    intro x ⟨h1, h2⟩
    have hS_xor_false : ∀ a b, S a = true → S b = true → ∀ d, fxor a b = d → S d = false → False := by
      intro a b ha hb d hd hsf; have := hclosed a b ha hb; rw [hd, hsf] at this; cases this
    rcases Bool.or_eq_true_iff.mp h1 with hS | hC1 <;>
    rcases Bool.or_eq_true_iff.mp h2 with hS2 | hC12
    · exact hS_xor_false x (fxor x2 x) hS hS2 x2
        (by rw [fxor_comm x2 x, ← fxor_assoc, fxor_self, fxor_zero_left]) hx2
    · exact hS_xor_false x (fxor x1 (fxor x2 x)) hS hC12 (fxor x1 x2)
        (by rw [← fxor_assoc x1 x2 x, fxor_comm (fxor x1 x2) x, ← fxor_assoc, fxor_self, fxor_zero_left]) hx12
    · exact hS_xor_false (fxor x1 x) (fxor x2 x) hC1 hS2 (fxor x1 x2)
        (by
          apply Fin.ext; dsimp only [fxor]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_xor]
          cases x1.val.testBit k <;> cases x2.val.testBit k <;> cases x.val.testBit k <;> rfl) hx12
    · exact hS_xor_false (fxor x1 x) (fxor x1 (fxor x2 x)) hC1 hC12 x2
        (by
          apply Fin.ext; dsimp only [fxor]; apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_xor]
          cases x1.val.testBit k <;> cases x2.val.testBit k <;> cases x.val.testBit k <;> rfl) hx2
  have hie_tot := card_and_add_or U2 U2s
  have hand_tot : subsetCard (fun x => U2 x && U2s x) = 0 := by
    unfold subsetCard
    have hf : (List.finRange (2 ^ n)).filter (fun x => U2 x && U2s x) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _ h; exact hdisj_U2 x (Bool.and_eq_true_iff.mp h)
    rw [hf]; rfl
  have hor_tot_le : subsetCard (fun x => U2 x || U2s x) ≤ 2 ^ n := by
    unfold subsetCard
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  rw [hand_tot, hU2_card, hU2s_card] at hie_tot
  omega

/-- **COROLLARY 2 (Large-Fiber Hyperplane Dichotomy — Works for EVERY `|A| > 3 * 2^(n-3)`)**:
    For `n ≥ 3` and ANY `A ⊆ F_2^n` with `3 * 2^(n-3) < |A|`:
    1. `|avoidsDir n A| ≤ 2^(n-1)`, AND
    2. If `|avoidsDir n A| = 2^(n-1)`, then `avoidsDir n A` is a group homomorphism `F_2^n → F_2`! -/
theorem hyperplane_of_gt_three_eighths {n : Nat} (hn : 3 ≤ n) (A : Fin (2 ^ n) → Bool)
    (hA : 3 * 2 ^ (n - 3) < subsetCard A) :
    subsetCard (avoidsDir n A) ≤ 2 ^ (n - 1) ∧
    (subsetCard (avoidsDir n A) = 2 ^ (n - 1) →
      avoidsDir n A ⟨0, pow2_pos_ed n⟩ = false ∧
      ∀ x y : Fin (2 ^ n), avoidsDir n A (fxor x y) = xor (avoidsDir n A x) (avoidsDir n A y)) := by
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hsum := card_inSumset_add_avoids n A
  have hposA : 0 < subsetCard A := by omega
  have hS_ge : 2 ^ (n - 1) ≤ subsetCard (inSumset n A) := by
    if hge : 2 ^ (n - 1) ≤ subsetCard (inSumset n A) then exact hge
    else
      exfalso
      have h34 : 3 * subsetCard (inSumset n A) < 4 * subsetCard A := by omega
      obtain ⟨h0, hcl⟩ := subspace_closure_three_fourths hposA h34
      have h4 := subspace_four_cosets h0 hcl (by omega)
      have hAleS := card_le_card_inSumset hposA
      omega
  refine ⟨by omega, ?_⟩
  intro heqH
  have hS_eq : subsetCard (inSumset n A) = 2 ^ (n - 1) := by omega
  have h34 : 3 * subsetCard (inSumset n A) < 4 * subsetCard A := by omega
  obtain ⟨h0, hcl⟩ := subspace_closure_three_fourths hposA h34
  have hav0 : avoidsDir n A ⟨0, pow2_pos_ed n⟩ = false := by
    unfold inSumset at h0; cases h : avoidsDir n A ⟨0, pow2_pos_ed n⟩ <;> simp_all
  refine ⟨hav0, ?_⟩
  intro x y
  -- Index-2 subgroup homomorphism law on `S = inSumset n A`!
  have hav_iff_notS : ∀ z, avoidsDir n A z = !inSumset n A z := fun z => by
    unfold inSumset; cases avoidsDir n A z <;> rfl
  rw [hav_iff_notS, hav_iff_notS, hav_iff_notS]
  cases hx : inSumset n A x <;> cases hy : inSumset n A y
  · -- Both `x ∉ S` and `y ∉ S`: since `|S| = 2^(n-1)`, `S` and `x ⊕ S` partition `F_2^n`,
    -- so `y ∈ x ⊕ S`, i.e., `x ⊕ y ∈ S`!
    have hxy : inSumset n A (fxor x y) = true := by
      let Cx : Fin (2 ^ n) → Bool := fun z => inSumset n A (fxor x z)
      have hCx_card : subsetCard Cx = 2 ^ (n - 1) := by rw [card_fxor_shift, hS_eq]
      have hdisj : ∀ z, ¬ (inSumset n A z = true ∧ Cx z = true) := by
        intro z ⟨hz1, hz2⟩
        have := hcl z (fxor x z) hz1 hz2
        have heq : fxor z (fxor x z) = x := by
          rw [fxor_comm x z, ← fxor_assoc, fxor_self, fxor_zero_left]
        rw [heq, hx] at this; cases this
      have hand0 : subsetCard (fun z => inSumset n A z && Cx z) = 0 := by
        unfold subsetCard
        have hf : (List.finRange (2 ^ n)).filter (fun z => inSumset n A z && Cx z) = [] := by
          rw [List.filter_eq_nil_iff]; intro z _ h; exact hdisj z (Bool.and_eq_true_iff.mp h)
        rw [hf]; rfl
      have hie := card_and_add_or (inSumset n A) Cx
      rw [hand0, hS_eq, hCx_card] at hie
      have hfull : subsetCard (fun z => !(inSumset n A z || Cx z)) = 0 := by
        have := card_add_not (fun z => inSumset n A z || Cx z); omega
      cases hcy : Cx y
      · exfalso
        have hmem : y ∈ (List.finRange (2 ^ n)).filter (fun z => !(inSumset n A z || Cx z)) := by
          simp [hy, hcy]
        have hpos : 0 < subsetCard (fun z => !(inSumset n A z || Cx z)) := List.length_pos_of_mem hmem
        omega
      · exact hcy
    rw [hxy]; rfl
  · -- `x ∉ S`, `y ∈ S` -> `x ⊕ y ∉ S`!
    cases hxy : inSumset n A (fxor x y)
    · rfl
    · exfalso
      have := hcl (fxor x y) y hxy hy
      have heq : fxor (fxor x y) y = x := by rw [fxor_assoc, fxor_self, fxor_zero_right]
      rw [heq, hx] at this; cases this
  · -- `x ∈ S`, `y ∉ S` -> `x ⊕ y ∉ S`!
    cases hxy : inSumset n A (fxor x y)
    · rfl
    · exfalso
      have := hcl x (fxor x y) hx hxy
      rw [fxor_invol_left, hy] at this; cases this
  · -- Both `x ∈ S` and `y ∈ S` -> `x ⊕ y ∈ S`!
    rw [hcl x y hx hy]; rfl

/-! ## Section 3. `F_2^U` Pigeonhole Rank-Defect Theorem (Zero Matrix-Rank Library!) -/

private def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumNat f xs

private theorem sumNat_le {α : Type} (f g : α → Nat) (l : List α)
    (h : ∀ x ∈ l, f x ≤ g x) : sumNat f l ≤ sumNat g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [sumNat]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem sumNat_const {α : Type} (c : Nat) (l : List α) :
    sumNat (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons _ xs ih => simp only [sumNat, List.length_cons, Nat.succ_mul, ih]; omega

private theorem sumNat_add {α : Type} (f g : α → Nat) (l : List α) :
    sumNat (fun x => f x + g x) l = sumNat f l + sumNat g l := by
  induction l with
  | nil => simp [sumNat]
  | cons a as ih => simp only [sumNat, ih]; omega

private theorem sumNat_swap {α β : Type} (l1 : List α) (l2 : List β) (F : α → β → Nat) :
    sumNat (fun x => sumNat (fun y => F x y) l2) l1 =
    sumNat (fun y => sumNat (fun x => F x y) l1) l2 := by
  induction l1 with
  | nil =>
    have hz : ∀ ls : List β, sumNat (fun _ => 0) ls = 0 := by
      intro ls; induction ls with | nil => rfl | cons _ _ ih => simp [sumNat, ih]
    simp only [sumNat, hz]
  | cons a as ih =>
    simp only [sumNat, ih, ← sumNat_add]

private theorem sumNat_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : sumNat f l = sumNat g l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNat, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem sumNat_filter_eq {α : Type} (l : List α) (P : α → Bool) :
    sumNat (fun x => if P x then 1 else 0) l = (l.filter P).length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumNat, List.filter_cons]
    cases P a <;> simp [ih] <;> omega

/-- XOR of a function over a list of indices selected by bitmask `M : Nat`. -/
private def maskXorNat (l : List Nat) (f : Nat → Nat) (M : Nat) : Nat :=
  (List.finRange l.length).foldr
    (fun i acc => (if M.testBit i.val then f (l.get i) else 0) ^^^ acc) 0

private def maskParityBool (h : Nat) (M : Nat) : Bool :=
  (List.finRange h).foldr (fun i acc => xor (M.testBit i.val) acc) false

/-- Restrict bitmask `M` on `Fin h` to indices whose entry lies in `U`. -/
private def maskRestrictU (l : List Nat) (inU : Nat → Bool) (M : Nat) : Nat :=
  let uIdx : List (Fin l.length) := (List.finRange l.length).filter (fun i => inU (l.get i))
  (List.finRange uIdx.length).foldr
    (fun k acc => (if M.testBit (uIdx.get k).val then 1 <<< k.val else 0) ||| acc) 0

private theorem maskXorNat_lt {n : Nat} (l : List Nat) (f : Nat → Nat)
    (hf : ∀ x ∈ l, f x < 2 ^ n) (M : Nat) : maskXorNat l f M < 2 ^ n := by
  unfold maskXorNat
  have hgen : ∀ (is : List (Fin l.length)),
      is.foldr (fun i acc => (if M.testBit i.val then f (l.get i) else 0) ^^^ acc) 0 < 2 ^ n := by
    intro is; induction is with
    | nil => exact pow2_pos_ed n
    | cons i rest ih =>
      simp only [List.foldr_cons]
      cases M.testBit i.val
      · simpa using ih
      · simp only [↓reduceIte]
        exact Nat.xor_lt_two_pow (hf (l.get i) (List.get_mem l i)) ih
  exact hgen (List.finRange l.length)

private theorem maskXorNat_xor (l : List Nat) (f : Nat → Nat) (M1 M2 : Nat) :
    maskXorNat l f (M1 ^^^ M2) = maskXorNat l f M1 ^^^ maskXorNat l f M2 := by
  unfold maskXorNat
  have hgen : ∀ (is : List (Fin l.length)),
      is.foldr (fun i acc => (if (M1 ^^^ M2).testBit i.val then f (l.get i) else 0) ^^^ acc) 0 =
      is.foldr (fun i acc => (if M1.testBit i.val then f (l.get i) else 0) ^^^ acc) 0 ^^^
      is.foldr (fun i acc => (if M2.testBit i.val then f (l.get i) else 0) ^^^ acc) 0 := by
    intro is; induction is with
    | nil => simp
    | cons i rest ih =>
      simp only [List.foldr_cons]
      rw [ih, Nat.testBit_xor]
      have hre : ∀ a b c d : Nat, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
        intro a b c d
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_xor]
        cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl
      rw [hre]
      congr 1
      cases M1.testBit i.val <;> cases M2.testBit i.val <;> simp
  exact hgen (List.finRange l.length)

private theorem maskParityBool_xor (h M1 M2 : Nat) :
    maskParityBool h (M1 ^^^ M2) = xor (maskParityBool h M1) (maskParityBool h M2) := by
  unfold maskParityBool
  have hgen : ∀ (is : List (Fin h)),
      is.foldr (fun i acc => xor ((M1 ^^^ M2).testBit i.val) acc) false =
      xor (is.foldr (fun i acc => xor (M1.testBit i.val) acc) false)
          (is.foldr (fun i acc => xor (M2.testBit i.val) acc) false) := by
    intro is; induction is with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldr_cons]
      rw [ih, Nat.testBit_xor]
      cases M1.testBit i.val <;> cases M2.testBit i.val <;>
        cases rest.foldr (fun i acc => xor (M1.testBit i.val) acc) false <;>
        cases rest.foldr (fun i acc => xor (M2.testBit i.val) acc) false <;> rfl
  exact hgen (List.finRange h)

private theorem maskRestrictU_lt (l : List Nat) (inU : Nat → Bool) (M : Nat) :
    maskRestrictU l inU M < 2 ^ ((List.finRange l.length).filter (fun i => inU (l.get i))).length := by
  unfold maskRestrictU
  let uIdx := (List.finRange l.length).filter (fun i => inU (l.get i))
  have hgen : ∀ (ks : List (Fin uIdx.length)),
      ks.foldr (fun k acc => (if M.testBit (uIdx.get k).val then 1 <<< k.val else 0) ||| acc) 0 < 2 ^ uIdx.length := by
    intro ks; induction ks with
    | nil => exact pow2_pos_ed _
    | cons k rest ih =>
      simp only [List.foldr_cons]
      apply Nat.or_lt_two_pow _ ih
      cases M.testBit (uIdx.get k).val
      · exact pow2_pos_ed _
      · simp only [↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) k.isLt
  exact hgen (List.finRange uIdx.length)

private theorem maskRestrictU_testBit (l : List Nat) (inU : Nat → Bool) (M : Nat)
    (k : Fin ((List.finRange l.length).filter (fun i => inU (l.get i))).length) :
    (maskRestrictU l inU M).testBit k.val =
    M.testBit (((List.finRange l.length).filter (fun i => inU (l.get i))).get k).val := by
  unfold maskRestrictU
  let uIdx := (List.finRange l.length).filter (fun i => inU (l.get i))
  have hgen : ∀ (ks : List (Fin uIdx.length)),
      (ks.foldr (fun j acc => (if M.testBit (uIdx.get j).val then 1 <<< j.val else 0) ||| acc) 0).testBit k.val =
      if k ∈ ks then M.testBit (uIdx.get k).val else false := by
    intro ks; induction ks with
    | nil => simp
    | cons j rest ih =>
      simp only [List.foldr_cons, Nat.testBit_or, ih, List.mem_cons]
      have hbit : (if M.testBit (uIdx.get j).val = true then 1 <<< j.val else 0).testBit k.val =
                  if k = j then M.testBit (uIdx.get j).val else false := by
        if hkj : k = j then
          subst hkj
          simp only [↓reduceIte]
          cases M.testBit (uIdx.get k).val
          · simp
          · simp only [↓reduceIte]; rw [testBit_shiftLeft_one]; simp
        else
          have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          simp only [hkj, ↓reduceIte]
          cases M.testBit (uIdx.get j).val
          · simp
          · simp only [↓reduceIte]; rw [testBit_shiftLeft_one]; simp [hne]
      rw [hbit]
      if hkj : k = j then
        subst hkj
        simp only [↓reduceIte, true_or]
        cases M.testBit (uIdx.get k).val <;> cases (decide (k ∈ rest)) <;> simp
      else
        simp [hkj]
  have h := hgen (List.finRange uIdx.length)
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

private theorem parityDot_maskXorNat (n : Nat) (l : List Nat) (f : Nat → Nat) (M x : Nat) :
    parityDot n x (maskXorNat l f M) =
    (List.finRange l.length).foldr
      (fun i acc => xor (if M.testBit i.val then parityDot n x (f (l.get i)) else false) acc) false := by
  unfold maskXorNat
  have hgen : ∀ (is : List (Fin l.length)),
      parityDot n x (is.foldr (fun i acc => (if M.testBit i.val then f (l.get i) else 0) ^^^ acc) 0) =
      is.foldr (fun i acc => xor (if M.testBit i.val then parityDot n x (f (l.get i)) else false) acc) false := by
    intro is; induction is with
    | nil => exact parityDot_zero_right n x
    | cons i rest ih =>
      simp only [List.foldr_cons, parityDot_xor_right, ih]
      congr 1
      cases M.testBit i.val
      · exact parityDot_zero_right n x
      · rfl
  exact hgen (List.finRange l.length)

private theorem parityDot_maskXorNat_left (n : Nat) (l : List Nat) (f : Nat → Nat) (M x : Nat) :
    parityDot n (maskXorNat l f M) x =
    (List.finRange l.length).foldr
      (fun i acc => xor (if M.testBit i.val then parityDot n (f (l.get i)) x else false) acc) false := by
  rw [parityDot_comm, parityDot_maskXorNat]
  have hcongr : ∀ (is : List (Fin l.length)),
      is.foldr (fun i acc => xor (if M.testBit i.val then parityDot n x (f (l.get i)) else false) acc) false =
      is.foldr (fun i acc => xor (if M.testBit i.val then parityDot n (f (l.get i)) x else false) acc) false := by
    intro is; induction is with
    | nil => rfl
    | cons i rest ih => simp only [List.foldr_cons, ih, parityDot_comm]
  exact hcongr _

/-- **LEMMA 3 (`F_2^U` Pigeonhole Rank-Defect Bound)**:
    Given `H : List Nat` (`H.Nodup`) of elements `< 2^n`, linear functionals `a : Nat → Nat`
    (`a c < 2^n`), and a set `inU : Nat → Bool` such that for EVERY `c0 ∈ H` with `inU c0 = false`
    and EVERY `c ∈ H` with `c ≠ c0`, the skew-tournament identity
    `xor (parityDot n (a c0) c) (parityDot n (a c) c0) = true` holds:
    THEN `H.length ≤ 1 + 2 * n + (H.filter inU).length`!! -/
theorem hyperplane_rank_defect_bound {n : Nat} (H : List Nat) (hndH : H.Nodup)
    (hH_lt : ∀ c ∈ H, c < 2 ^ n)
    (a : Nat → Nat) (ha_lt : ∀ c ∈ H, a c < 2 ^ n)
    (inU : Nat → Bool)
    (hskew_outside_U : ∀ c0 ∈ H, inU c0 = false → ∀ c ∈ H, c ≠ c0 →
      xor (parityDot n (a c0) c) (parityDot n (a c) c0) = true) :
    H.length ≤ 1 + 2 * n + (H.filter inU).length := by
  let h := H.length
  let uIdx := (List.finRange h).filter (fun i => inU (H.get i))
  have hu_len : uIdx.length = (H.filter inU).length := by
    have hgen : ∀ (l : List Nat),
        ((List.finRange l.length).filter (fun i => inU (l.get i))).length = (l.filter inU).length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.length_cons, List.finRange_succ, List.filter_cons, List.filter_map]
        have hcomp : ((List.finRange xs.length).filter ((fun i : Fin (xs.length + 1) => inU ((x :: xs).get i)) ∘ Fin.succ)).length =
                     ((List.finRange xs.length).filter (fun i => inU (xs.get i))).length := rfl
        have h0 : (x :: xs).get 0 = x := rfl
        rw [h0]
        cases hx : inU x
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, hcomp, ih]
        · simp only [↓reduceIte, List.length_cons, List.length_map, hcomp, ih]
    exact hgen H
  let u := uIdx.length
  if hle : h ≤ 1 + 2 * n + u then
    omega
  else
    exfalso
    -- Pack `(popParity, xorSum c, xorSum a_c, restrictU)` into `Fin (2^(1 + 2n + u))`!
    have hpow_split : 2 ^ (1 + 2 * n + u) = 2 * (2 ^ n * (2 ^ n * 2 ^ u)) := by
      rw [Nat.pow_add, Nat.pow_add, show 2 ^ (2 * n) = 2 ^ n * 2 ^ n by rw [Nat.two_mul, Nat.pow_add]]
      simp [Nat.pow_one]; ac_rfl
    let pack (M : Fin (2 ^ h)) : Fin (2 ^ (1 + 2 * n + u)) :=
      let b0 := if maskParityBool h M.val then 1 else 0
      let s1 := maskXorNat H id M.val
      let s2 := maskXorNat H a M.val
      let su := maskRestrictU H inU M.val
      have hs1 : s1 < 2 ^ n := maskXorNat_lt H id hH_lt M.val
      have hs2 : s2 < 2 ^ n := maskXorNat_lt H a ha_lt M.val
      have hsu : su < 2 ^ u := maskRestrictU_lt H inU M.val
      have hb0 : b0 < 2 := by dsimp only [b0]; cases maskParityBool h M.val <;> decide
      have h1 : s2 * 2 ^ u + su < 2 ^ n * 2 ^ u := by
        have hle1 : s2 + 1 ≤ 2 ^ n := hs2
        have hmul := Nat.mul_le_mul_right (2 ^ u) hle1
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have h2 : s1 * (2 ^ n * 2 ^ u) + (s2 * 2 ^ u + su) < 2 ^ n * (2 ^ n * 2 ^ u) := by
        have hle1 : s1 + 1 ≤ 2 ^ n := hs1
        have hmul := Nat.mul_le_mul_right (2 ^ n * 2 ^ u) hle1
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have h3 : b0 * (2 ^ n * (2 ^ n * 2 ^ u)) + (s1 * (2 ^ n * 2 ^ u) + (s2 * 2 ^ u + su)) < 2 ^ (1 + 2 * n + u) := by
        rw [hpow_split]
        have hle1 : b0 + 1 ≤ 2 := hb0
        have hmul := Nat.mul_le_mul_right (2 ^ n * (2 ^ n * 2 ^ u)) hle1
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      ⟨b0 * (2 ^ n * (2 ^ n * 2 ^ u)) + (s1 * (2 ^ n * 2 ^ u) + (s2 * 2 ^ u + su)), h3⟩
    have hlt_pow : 2 ^ (1 + 2 * n + u) < 2 ^ h := Nat.pow_lt_pow_right (by decide) (by omega)
    obtain ⟨M1, M2, hneM, hpackEq⟩ := finite_pigeonhole hlt_pow pack
    -- Unpack equal components of `pack M1 = pack M2`!
    have hvalEq := congrArg Fin.val hpackEq
    have hP_eq : maskParityBool h M1.val = maskParityBool h M2.val ∧
                 maskXorNat H id M1.val = maskXorNat H id M2.val ∧
                 maskXorNat H a M1.val = maskXorNat H a M2.val ∧
                 maskRestrictU H inU M1.val = maskRestrictU H inU M2.val := by
      dsimp only [pack] at hvalEq
      have hs1_1 := maskXorNat_lt H id hH_lt M1.val
      have hs1_2 := maskXorNat_lt H id hH_lt M2.val
      have hs2_1 := maskXorNat_lt H a ha_lt M1.val
      have hs2_2 := maskXorNat_lt H a ha_lt M2.val
      have hsu_1 := maskRestrictU_lt H inU M1.val
      have hsu_2 := maskRestrictU_lt H inU M2.val
      let P1 := 2 ^ n * (2 ^ n * 2 ^ u)
      let P2 := 2 ^ n * 2 ^ u
      let P3 := 2 ^ u
      change maskRestrictU H inU M1.val < P3 at hsu_1
      change maskRestrictU H inU M2.val < P3 at hsu_2
      have hP2_eq : 2 ^ n * P3 = P2 := rfl
      have hP1_eq : 2 ^ n * P2 = P1 := rfl
      have hb_div : ∀ (b1 b2 r1 r2 D : Nat), r1 < D → r2 < D → b1 * D + r1 = b2 * D + r2 → b1 = b2 ∧ r1 = r2 := by
        intro b1 b2 r1 r2 D hr1 hr2 heq
        have hD : 0 < D := by omega
        have hd := congrArg (· / D) heq
        have hm := congrArg (· % D) heq
        rw [Nat.mul_comm b1 D, Nat.mul_comm b2 D, Nat.mul_add_div hD, Nat.mul_add_div hD,
            Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, Nat.add_zero, Nat.add_zero] at hd
        rw [Nat.mul_comm b1 D, Nat.mul_comm b2 D, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hm
        exact ⟨hd, hm⟩
      have hr2_1 : maskXorNat H a M1.val * P3 + maskRestrictU H inU M1.val < P2 := by
        have := Nat.mul_le_mul_right P3 (show maskXorNat H a M1.val + 1 ≤ 2 ^ n from hs2_1)
        rw [Nat.add_mul, Nat.one_mul, hP2_eq] at this; omega
      have hr2_2 : maskXorNat H a M2.val * P3 + maskRestrictU H inU M2.val < P2 := by
        have := Nat.mul_le_mul_right P3 (show maskXorNat H a M2.val + 1 ≤ 2 ^ n from hs2_2)
        rw [Nat.add_mul, Nat.one_mul, hP2_eq] at this; omega
      have hr1_1 : maskXorNat H id M1.val * P2 + (maskXorNat H a M1.val * P3 + maskRestrictU H inU M1.val) < P1 := by
        have := Nat.mul_le_mul_right P2 (show maskXorNat H id M1.val + 1 ≤ 2 ^ n from hs1_1)
        rw [Nat.add_mul, Nat.one_mul, hP1_eq] at this; omega
      have hr1_2 : maskXorNat H id M2.val * P2 + (maskXorNat H a M2.val * P3 + maskRestrictU H inU M2.val) < P1 := by
        have := Nat.mul_le_mul_right P2 (show maskXorNat H id M2.val + 1 ≤ 2 ^ n from hs1_2)
        rw [Nat.add_mul, Nat.one_mul, hP1_eq] at this; omega
      obtain ⟨hb0_eq, hrem1⟩ := hb_div _ _ _ _ P1 hr1_1 hr1_2 hvalEq
      obtain ⟨hs1_eq, hrem2⟩ := hb_div _ _ _ _ P2 hr2_1 hr2_2 hrem1
      obtain ⟨hs2_eq, hsu_eq⟩ := hb_div _ _ _ _ P3 hsu_1 hsu_2 hrem2
      have hpar : maskParityBool h M1.val = maskParityBool h M2.val := by
        cases p1 : maskParityBool h M1.val <;> cases p2 : maskParityBool h M2.val <;> simp_all
      exact ⟨hpar, hs1_eq, hs2_eq, hsu_eq⟩
    -- Set `D = M1 ^^^ M2`: `0 < D < 2^h`, zero parity, zero sums, zero on `U`!
    let D := M1.val ^^^ M2.val
    have hD_lt : D < 2 ^ h := Nat.xor_lt_two_pow M1.isLt M2.isLt
    have hD_ne0 : D ≠ 0 := fun hz => hneM (Fin.ext (xor_eq_zero_iff_ed.mp hz))
    have hD_par : maskParityBool h D = false := by
      dsimp only [D]; rw [maskParityBool_xor, hP_eq.1]; cases maskParityBool h M2.val <;> rfl
    have hD_sumC : maskXorNat H id D = 0 := by
      dsimp only [D]; rw [maskXorNat_xor, hP_eq.2.1, xor_self_ed]
    have hD_sumA : maskXorNat H a D = 0 := by
      dsimp only [D]; rw [maskXorNat_xor, hP_eq.2.2.1, xor_self_ed]
    obtain ⟨i0, hi0_lt, hi0_bit⟩ := exists_bit_of_ne_zero hD_lt hD_ne0
    let idx0 : Fin h := ⟨i0, hi0_lt⟩
    let c0 := H.get idx0
    -- Case 1: `inU c0 = true` contradicts `maskRestrictU M1 = maskRestrictU M2`!
    cases hu0 : inU c0
    · -- Case 2: `inU c0 = false`! Compute `⊕_{i : Fin h} [D_i] * (⟨a c0, H_i⟩ ⊕ ⟨a H_i, c0⟩)` two ways!
      have hway1 :
          (List.finRange h).foldr
            (fun i acc => xor (if D.testBit i.val then xor (parityDot n (a c0) (H.get i)) (parityDot n (a (H.get i)) c0) else false) acc)
            false = false := by
        have hsplit : ∀ (is : List (Fin h)),
            is.foldr (fun i acc => xor (if D.testBit i.val then xor (parityDot n (a c0) (H.get i)) (parityDot n (a (H.get i)) c0) else false) acc) false =
            xor (is.foldr (fun i acc => xor (if D.testBit i.val then parityDot n (a c0) (H.get i) else false) acc) false)
                (is.foldr (fun i acc => xor (if D.testBit i.val then parityDot n (a (H.get i)) c0 else false) acc) false) := by
          intro is; induction is with
          | nil => rfl
          | cons i rest ih =>
            simp only [List.foldr_cons, ih]
            cases D.testBit i.val <;> cases parityDot n (a c0) (H.get i) <;>
              cases parityDot n (a (H.get i)) c0 <;>
              cases rest.foldr (fun i acc => xor (if D.testBit i.val then parityDot n (a c0) (H.get i) else false) acc) false <;>
              cases rest.foldr (fun i acc => xor (if D.testBit i.val then parityDot n (a (H.get i)) c0 else false) acc) false <;> rfl
        rw [hsplit]
        have hd1 := parityDot_maskXorNat n H id D (a c0)
        have hd2 := parityDot_maskXorNat_left n H a D c0
        rw [hD_sumC, parityDot_zero_right] at hd1
        rw [hD_sumA, parityDot_zero_left] at hd2
        change false = (List.finRange h).foldr
          (fun i acc => xor (if D.testBit i.val then parityDot n (a c0) (H.get i) else false) acc) false at hd1
        change false = (List.finRange h).foldr
          (fun i acc => xor (if D.testBit i.val then parityDot n (a (H.get i)) c0 else false) acc) false at hd2
        rw [← hd1, ← hd2]; rfl
      have hway2 :
          (List.finRange h).foldr
            (fun i acc => xor (if D.testBit i.val then xor (parityDot n (a c0) (H.get i)) (parityDot n (a (H.get i)) c0) else false) acc)
            false = xor (maskParityBool h D) (D.testBit idx0.val) := by
        have hnodup_get : ∀ i j : Fin h, H.get i = H.get j → i = j := by
          intro i j heq
          have hgen : ∀ (l : List Nat), l.Nodup → ∀ (a b : Fin l.length), l.get a = l.get b → a = b := by
            intro l; induction l with
            | nil => intro _ a; exact Fin.elim0 a
            | cons x xs ih =>
              intro hnd a b heq'
              have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
              match a, b with
              | ⟨0, _⟩, ⟨0, _⟩ => rfl
              | ⟨0, _⟩, ⟨b' + 1, hb'⟩ =>
                simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq'
                have hb'' : b' < xs.length := Nat.lt_of_succ_lt_succ hb'
                have hm : xs[b']'hb'' ∈ xs := List.getElem_mem hb''
                rw [← heq'] at hm; exact False.elim (hx_not hm)
              | ⟨a' + 1, ha'⟩, ⟨0, _⟩ =>
                simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at heq'
                have ha'' : a' < xs.length := Nat.lt_of_succ_lt_succ ha'
                have hm : xs[a']'ha'' ∈ xs := List.getElem_mem ha''
                rw [heq'] at hm; exact False.elim (hx_not hm)
              | ⟨a' + 1, ha'⟩, ⟨b' + 1, hb'⟩ =>
                simp only [List.get_eq_getElem, List.getElem_cons_succ] at heq'
                have := ih hnd_xs ⟨a', Nat.lt_of_succ_lt_succ ha'⟩ ⟨b', Nat.lt_of_succ_lt_succ hb'⟩ heq'
                exact Fin.ext (by have hv := congrArg Fin.val this; dsimp only at hv ⊢; omega)
          exact hgen H hndH i j heq
        have hterm : ∀ i : Fin h,
            (if D.testBit i.val then xor (parityDot n (a c0) (H.get i)) (parityDot n (a (H.get i)) c0) else false) =
            if i = idx0 then false else D.testBit i.val := by
          intro i
          if hi : i = idx0 then
            subst hi
            simp only [↓reduceIte]
            cases D.testBit idx0.val
            · rfl
            · simp only [↓reduceIte]
              change xor (parityDot n (a c0) c0) (parityDot n (a c0) c0) = false
              cases parityDot n (a c0) c0 <;> rfl
          else
            have hne : H.get i ≠ c0 := fun h => hi (hnodup_get i idx0 h)
            have hsk := hskew_outside_U c0 (List.get_mem H idx0) hu0 (H.get i) (List.get_mem H i) hne
            simp only [hi, ↓reduceIte, hsk]
            cases D.testBit i.val <;> rfl
        have hfold_diff : ∀ (is : List (Fin h)), is.Nodup →
            is.foldr (fun i acc => xor (if i = idx0 then false else D.testBit i.val) acc) false =
            xor (is.foldr (fun i acc => xor (D.testBit i.val) acc) false)
                (if idx0 ∈ is then D.testBit idx0.val else false) := by
          intro is; induction is with
          | nil => intro _; rfl
          | cons i rest ih =>
            intro hnd
            have ⟨hi_not, hnd_r⟩ := List.nodup_cons.mp hnd
            simp only [List.foldr_cons, ih hnd_r, List.mem_cons]
            if hi : i = idx0 then
              subst hi
              simp only [↓reduceIte, true_or, hi_not]
              cases D.testBit idx0.val <;> cases rest.foldr (fun i acc => xor (D.testBit i.val) acc) false <;> rfl
            else
              have hne : idx0 ≠ i := fun h => hi h.symm
              simp only [hi, hne, false_or, ↓reduceIte]
              cases D.testBit i.val <;> cases rest.foldr (fun i acc => xor (D.testBit i.val) acc) false <;>
                cases (if idx0 ∈ rest then D.testBit idx0.val else false) <;> rfl
        have hcongr : ∀ (is : List (Fin h)),
            is.foldr (fun i acc => xor (if D.testBit i.val then xor (parityDot n (a c0) (H.get i)) (parityDot n (a (H.get i)) c0) else false) acc) false =
            is.foldr (fun i acc => xor (if i = idx0 then false else D.testBit i.val) acc) false := by
          intro is; induction is with
          | nil => rfl
          | cons i rest ih => simp only [List.foldr_cons, hterm i, ih]
        rw [hcongr, hfold_diff (List.finRange h) (List.nodup_finRange h)]
        simp only [List.mem_finRange, ↓reduceIte]; rfl
      rw [hway1, hD_par, Bool.false_xor] at hway2
      change false = D.testBit i0 at hway2
      rw [hi0_bit] at hway2; cases hway2
    · -- `inU c0 = true`: `idx0 ∈ uIdx`, so `M1.testBit i0 = M2.testBit i0`, contradicting `D.testBit i0 = true`!
      have hmemU : idx0 ∈ uIdx := by
        simp only [uIdx, List.mem_filter, List.mem_finRange, true_and]
        exact hu0
      obtain ⟨k, hk⟩ := List.get_of_mem hmemU
      have hb1 := maskRestrictU_testBit H inU M1.val k
      have hb2 := maskRestrictU_testBit H inU M2.val k
      rw [hP_eq.2.2.2] at hb1
      have heq_bit : M1.val.testBit i0 = M2.val.testBit i0 := by
        have h1 : (uIdx.get k).val = i0 := congrArg Fin.val hk
        change (maskRestrictU H inU M2.val).testBit k.val = M1.val.testBit (uIdx.get k).val at hb1
        change (maskRestrictU H inU M2.val).testBit k.val = M2.val.testBit (uIdx.get k).val at hb2
        rw [h1] at hb1 hb2
        rw [← hb1, hb2]
      dsimp only [D] at hi0_bit
      rw [Nat.testBit_xor, heq_bit] at hi0_bit
      cases hbit : M2.val.testBit i0 <;> simp [hbit] at hi0_bit

/-! ## Section 4. Main Exponential Rank-Drop Theorem for `Z_4^n` (`∀ n ≥ 4`) -/

private def z4CEd (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val / 2 ^ n
private def z4VEd (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : Nat := x.val % 2 ^ n

private theorem z4CEd_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4CEd n x < 2 ^ n :=
  Nat.div_lt_of_lt_mul x.isLt

private theorem z4VEd_lt (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) : z4VEd n x < 2 ^ n :=
  Nat.mod_lt _ (pow2_pos_ed n)

private def z4PackEd (n : Nat) (c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) : Fin (2 ^ n * 2 ^ n) :=
  ⟨c * 2 ^ n + v, by
    have hm : (c + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hc
    rw [Nat.succ_mul] at hm; omega⟩

private theorem z4PackEd_ext {n c1 v1 c2 v2 : Nat} {hc1 : c1 < 2 ^ n} {hv1 : v1 < 2 ^ n}
    {hc2 : c2 < 2 ^ n} {hv2 : v2 < 2 ^ n} (hc : c1 = c2) (hv : v1 = v2) :
    z4PackEd n c1 v1 hc1 hv1 = z4PackEd n c2 v2 hc2 hv2 := by
  apply Fin.ext; dsimp only [z4PackEd]; rw [hc, hv]

private theorem z4CEd_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4CEd n (z4PackEd n c v hc hv) = c := by
  dsimp only [z4CEd, z4PackEd]
  rw [Nat.mul_comm, Nat.mul_add_div (pow2_pos_ed n), Nat.div_eq_of_lt hv, Nat.add_zero]

private theorem z4VEd_pack (n c v : Nat) (hc : c < 2 ^ n) (hv : v < 2 ^ n) :
    z4VEd n (z4PackEd n c v hc hv) = v := by
  dsimp only [z4VEd, z4PackEd]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private theorem z4PackEd_eta (n : Nat) (x : Fin (2 ^ n * 2 ^ n)) :
    z4PackEd n (z4CEd n x) (z4VEd n x) (z4CEd_lt n x) (z4VEd_lt n x) = x := by
  apply Fin.ext
  change x.val / 2 ^ n * 2 ^ n + x.val % 2 ^ n = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem z4Pow_mul_packEd (n c1 v1 c2 v2 : Nat)
    (hc1 : c1 < 2 ^ n) (hv1 : v1 < 2 ^ n) (hc2 : c2 < 2 ^ n) (hv2 : v2 < 2 ^ n) :
    (Z4Pow n).mul (z4PackEd n c1 v1 hc1 hv1) (z4PackEd n c2 v2 hc2 hv2) =
      z4PackEd n (c1 ^^^ c2) (v1 ^^^ v2 ^^^ (c1 &&& c2))
        (Nat.xor_lt_two_pow hc1 hc2)
        (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hv1 hv2) (Nat.lt_of_le_of_lt Nat.and_le_left hc1)) := by
  apply Fin.ext
  change ((z4PackEd n c1 v1 hc1 hv1).val / 2 ^ n ^^^ (z4PackEd n c2 v2 hc2 hv2).val / 2 ^ n) * 2 ^ n +
         ((z4PackEd n c1 v1 hc1 hv1).val % 2 ^ n ^^^ (z4PackEd n c2 v2 hc2 hv2).val % 2 ^ n ^^^
          ((z4PackEd n c1 v1 hc1 hv1).val / 2 ^ n &&& (z4PackEd n c2 v2 hc2 hv2).val / 2 ^ n)) =
         (c1 ^^^ c2) * 2 ^ n + (v1 ^^^ v2 ^^^ (c1 &&& c2))
  have hc1' := z4CEd_pack n c1 v1 hc1 hv1
  have hv1' := z4VEd_pack n c1 v1 hc1 hv1
  have hc2' := z4CEd_pack n c2 v2 hc2 hv2
  have hv2' := z4VEd_pack n c2 v2 hc2 hv2
  dsimp only [z4CEd, z4VEd] at hc1' hv1' hc2' hv2'
  rw [hc1', hv1', hc2', hv2']

/-- Left-translation of `S` in `Z4Pow n` preserves `AP4Free` and `subsetCard` (reproved concisely). -/
private theorem z4Pow_translate_pres {n : Nat} (e : Fin (2 ^ n * 2 ^ n))
    {S : Fin (2 ^ n * 2 ^ n) → Bool} (hfree : (Z4Pow n).AP4Free S) :
    (Z4Pow n).AP4Free (fun x => S ((Z4Pow n).mul e x)) ∧
    subsetCard (fun x => S ((Z4Pow n).mul e x)) = subsetCard S := by
  let G := Z4Pow n
  constructor
  · intro ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have h1 : G.mul (G.mul e a) g = G.mul e (G.mul a g) := G.mul_assoc e a g
    have h2 : G.mul (G.mul (G.mul e a) g) g = G.mul e (G.mul (G.mul a g) g) := by rw [h1, G.mul_assoc]
    have h3 : G.mul (G.mul (G.mul (G.mul e a) g) g) g = G.mul e (G.mul (G.mul (G.mul a g) g) g) := by rw [h2, G.mul_assoc]
    apply hfree
    refine ⟨G.mul e a, g, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1]; exact m1
    · rw [h2]; exact m2
    · rw [h3]; exact m3
    · rw [h1]; intro h; exact d01 (G.mul_left_cancel h)
    · rw [h2]; intro h; exact d02 (G.mul_left_cancel h)
    · rw [h3]; intro h; exact d03 (G.mul_left_cancel h)
    · rw [h2, h1]; intro h; exact d12 (G.mul_left_cancel h)
    · rw [h3, h1]; intro h; exact d13 (G.mul_left_cancel h)
    · rw [h3, h2]; intro h; exact d23 (G.mul_left_cancel h)
  · have hnd : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Nodup :=
      nodup_map_inj_ed (fun _ _ h => G.mul_left_cancel h) (List.nodup_finRange _)
    have hperm : ((List.finRange (2 ^ n * 2 ^ n)).map (G.mul e)).Perm (List.finRange (2 ^ n * 2 ^ n)) :=
      (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange _)).mpr fun y =>
        ⟨fun _ => List.mem_finRange y, fun _ => List.mem_map.mpr
          ⟨G.mul (G.inv e) y, List.mem_finRange _, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩⟩
    have hlen := (hperm.filter S).length_eq
    rw [List.filter_map, List.length_map] at hlen
    exact hlen

/-- Sum of fiber sizes equals `subsetCard S` (matching `Z4RankObstruction.subsetCard_eq_sum_slices`). -/
private theorem card_eq_sumNat_slices (n : Nat) (S : Fin (2 ^ n * 2 ^ n) → Bool) :
    subsetCard S = sumNat (fun c => subsetCard (sliceAt n S c)) (List.finRange (2 ^ n)) := by
  let pairs : List (Fin (2 ^ n * 2 ^ n)) :=
    (List.finRange (2 ^ n)).flatMap fun c =>
      (List.finRange (2 ^ n)).map fun v => z4PackEd n c.val v.val c.isLt v.isLt
  have hsum_flat : ∀ (cs : List (Fin (2 ^ n))),
      ((cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4PackEd n c.val v.val c.isLt v.isLt).filter S).length =
      sumNat (fun c => subsetCard (sliceAt n S c)) cs := by
    intro cs; induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
        List.length_map, sumNat, ih, subsetCard]
      rfl
  rw [← hsum_flat (List.finRange (2 ^ n))]
  have hnd_pairs : pairs.Nodup := by
    have haux : ∀ cs : List (Fin (2 ^ n)), cs.Nodup →
        (cs.flatMap fun c => (List.finRange (2 ^ n)).map fun v => z4PackEd n c.val v.val c.isLt v.isLt).Nodup := by
      intro cs; induction cs with
      | nil => intro _; exact List.nodup_nil
      | cons c rest ih =>
        intro hnd; rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_inj_ed (fun v1 v2 h => Fin.ext (by have := congrArg (z4VEd n) h; simpa [z4VEd_pack] using this)) (List.nodup_finRange _),
          ih hnd.2, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c2, hc2, hy2⟩ := List.mem_flatMap.mp hy
        obtain ⟨v2, _, heq⟩ := List.mem_map.mp hy2
        have hcEq : c = c2 := Fin.ext (by have := congrArg (z4CEd n) heq; simpa [z4CEd_pack] using this.symm)
        exact hnd.1 (hcEq ▸ hc2)
    exact haux _ (List.nodup_finRange _)
  have hperm : pairs.Perm (List.finRange (2 ^ n * 2 ^ n)) :=
    (List.perm_ext_iff_of_nodup hnd_pairs (List.nodup_finRange _)).mpr fun x =>
      ⟨fun _ => List.mem_finRange x, fun _ => List.mem_flatMap.mpr
        ⟨⟨z4CEd n x, z4CEd_lt n x⟩, List.mem_finRange _, List.mem_map.mpr
          ⟨⟨z4VEd n x, z4VEd_lt n x⟩, List.mem_finRange _, z4PackEd_eta n x⟩⟩⟩
  exact (hperm.filter S).length_eq.symm

/-- **HEADLINE THEOREM 3A (Exact Quantitative Exponential Drop on `Z_4^n`, All `n ≥ 4`)**:
    For EVERY `n ≥ 4` and EVERY 4-AP-free subset `S ⊆ Z_4^n`, letting
    `Δ := 2^(n-1) * (2^n + 1) - subsetCard S`:
      `2^(n-3) * (2^n - 2 - 2 * n) ≤ (2^(n-2) + 1) * Δ`! -/
theorem z4Pow_exponential_drop_exact {n : Nat} (hn : 4 ≤ n)
    (S : Fin (2 ^ n * 2 ^ n) → Bool) (hfree : (Z4Pow n).AP4Free S) :
    2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) ≤
    (2 ^ (n - 2) + 1) * (2 ^ (n - 1) * (2 ^ n + 1) - subsetCard S) := by
  have hn1 : 1 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have h2n_lt : 2 * n < 2 ^ n - 2 := two_mul_lt_pow_sub_two hn
  have hup := z4Pow_upper hn1 S hfree
  let B0 := 2 ^ (n - 1) * (2 ^ n + 1)
  let Δ := B0 - subsetCard S
  -- Case 1: No fiber exceeds `2^(n-1)` -> `|S| ≤ 2^(2n-1)`, so `Δ ≥ 2^(n-1)`, immediately huge!
  cases hfHeavy : (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) with
  | nil =>
    have hall : ∀ c ∈ List.finRange (2 ^ n), subsetCard (sliceAt n S c) ≤ 2 ^ (n - 1) := by
      intro c hc
      if hgt : 2 ^ (n - 1) < subsetCard (sliceAt n S c) then
        have hm : c ∈ (List.finRange (2 ^ n)).filter (fun c => decide (2 ^ (n - 1) < subsetCard (sliceAt n S c))) :=
          List.mem_filter.mpr ⟨hc, decide_eq_true hgt⟩
        rw [hfHeavy] at hm; cases hm
      else omega
    have hsum := sumNat_le (fun c => subsetCard (sliceAt n S c)) (fun _ => 2 ^ (n - 1)) _ hall
    rw [← card_eq_sumNat_slices, sumNat_const, List.length_finRange] at hsum
    have hΔ_ge : 2 ^ (n - 1) ≤ Δ := by
      dsimp only [Δ, B0]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (n - 1))]
      omega
    have h1 : 2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) ≤ 2 ^ (n - 3) * 2 ^ n :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ^ (n - 3) * 2 ^ n = 2 ^ (n - 2) * 2 ^ (n - 1) := by
      rw [hpow1, hpow3]; ac_rfl
    have h3 : 2 ^ (n - 2) * 2 ^ (n - 1) ≤ (2 ^ (n - 2) + 1) * Δ := by
      calc 2 ^ (n - 2) * 2 ^ (n - 1)
          ≤ (2 ^ (n - 2) + 1) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 ^ (n - 2) + 1) * Δ := Nat.mul_le_mul_left _ hΔ_ge
    exact Nat.le_trans h1 (h2 ▸ h3)
  | cons c0 _ =>
    -- Case 2: Fiber `c0` has `|A_{c0}| > 2^(n-1)`. Translate `c0` to `0`!
    have hc0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n S c0) := by
      have hm := List.mem_filter.mp (hfHeavy ▸ List.mem_cons_self ..)
      exact of_decide_eq_true hm.2
    let e0 := z4PackEd n c0.val 0 c0.isLt (pow2_pos_ed n)
    let T : Fin (2 ^ n * 2 ^ n) → Bool := fun x => S ((Z4Pow n).mul e0 x)
    have ⟨hTfree, hTcardEq⟩ := z4Pow_translate_pres e0 hfree
    have hT0_heavy : 2 ^ (n - 1) < subsetCard (sliceAt n T ⟨0, pow2_pos_ed n⟩) := by
      have hsame : sliceAt n T ⟨0, pow2_pos_ed n⟩ = sliceAt n S c0 := by
        funext v
        change S ((Z4Pow n).mul (z4PackEd n c0.val 0 c0.isLt (pow2_pos_ed n))
                  (z4PackEd n 0 v.val (pow2_pos_ed n) v.isLt)) =
               S (z4PackEd n c0.val v.val c0.isLt v.isLt)
        rw [z4Pow_mul_packEd]; congr 1
        apply z4PackEd_ext
        · exact Nat.xor_zero _
        · rw [Nat.zero_xor, Nat.and_zero, Nat.xor_zero]
      rw [hsame]; exact hc0_heavy
    -- Every nonzero fiber `c ≠ 0` avoids direction `c` and hence has size `≤ 2^(n-1)`!
    have hT0_no_avoid : ∀ d : Fin (2 ^ n), d.val ≠ 0 → avoidsDir n (sliceAt n T ⟨0, pow2_pos_ed n⟩) d = false := by
      intro d _
      cases hav : avoidsDir n (sliceAt n T ⟨0, pow2_pos_ed n⟩) d
      · rfl
      · exfalso
        have hsumA := card_inSumset_add_avoids n (sliceAt n T ⟨0, pow2_pos_ed n⟩)
        -- `avoidsDir d = true` -> disjoint pairs `{v, v ⊕ d}`, so `|A_0| ≤ 2^(n-1)`!
        have hpair_disj : ∀ v : Fin (2 ^ n), ¬ (sliceAt n T ⟨0, pow2_pos_ed n⟩ v = true ∧
            sliceAt n T ⟨0, pow2_pos_ed n⟩ (fxor d v) = true) := by
          intro v ⟨h1, h2⟩
          have hall := List.all_eq_true.mp hav v (List.mem_finRange v)
          have hcomm : (⟨v.val ^^^ d.val, Nat.xor_lt_two_pow v.isLt d.isLt⟩ : Fin (2 ^ n)) = fxor d v :=
            Fin.ext (Nat.xor_comm v.val d.val)
          rw [hcomm] at hall; simp [h1, h2] at hall
        have hie := card_and_add_or (sliceAt n T ⟨0, pow2_pos_ed n⟩) (fun v => sliceAt n T ⟨0, pow2_pos_ed n⟩ (fxor d v))
        have hand0 : subsetCard (fun v => sliceAt n T ⟨0, pow2_pos_ed n⟩ v && sliceAt n T ⟨0, pow2_pos_ed n⟩ (fxor d v)) = 0 := by
          unfold subsetCard
          have hf : (List.finRange (2 ^ n)).filter (fun v => sliceAt n T ⟨0, pow2_pos_ed n⟩ v && sliceAt n T ⟨0, pow2_pos_ed n⟩ (fxor d v)) = [] := by
            rw [List.filter_eq_nil_iff]; intro v _ h; exact hpair_disj v (Bool.and_eq_true_iff.mp h)
          rw [hf]; rfl
        have hor_le : subsetCard (fun v => sliceAt n T ⟨0, pow2_pos_ed n⟩ v || sliceAt n T ⟨0, pow2_pos_ed n⟩ (fxor d v)) ≤ 2 ^ n :=
          Nat.le_trans (List.length_filter_le _ _) (by simp)
        rw [hand0, card_fxor_shift] at hie
        omega
    have hTc_avoids_c : ∀ c : Fin (2 ^ n), c.val ≠ 0 → avoidsDir n (sliceAt n T c) c = true := by
      intro c hc0
      have hne0 : (⟨0, pow2_pos_ed n⟩ : Fin (2 ^ n)) ≠ c := fun h => hc0 (congrArg Fin.val h).symm
      have hcross := ap4Free_avoids_cross hTfree hne0
      have hd_eq : (⟨0 ^^^ c.val, Nat.xor_lt_two_pow (pow2_pos_ed n) c.isLt⟩ : Fin (2 ^ n)) = c :=
        Fin.ext (Nat.zero_xor c.val)
      rw [hd_eq] at hcross
      rcases hcross with h0 | hc
      · rw [hT0_no_avoid c hc0] at h0; cases h0
      · exact hc
    have hTc_le_half : ∀ c : Fin (2 ^ n), c.val ≠ 0 → subsetCard (sliceAt n T c) ≤ 2 ^ (n - 1) := by
      intro c hc0
      have hav := hTc_avoids_c c hc0
      have hpair_disj : ∀ v : Fin (2 ^ n), ¬ (sliceAt n T c v = true ∧ sliceAt n T c (fxor c v) = true) := by
        intro v ⟨h1, h2⟩
        have hall := List.all_eq_true.mp hav v (List.mem_finRange v)
        have hcomm : (⟨v.val ^^^ c.val, Nat.xor_lt_two_pow v.isLt c.isLt⟩ : Fin (2 ^ n)) = fxor c v :=
          Fin.ext (Nat.xor_comm v.val c.val)
        rw [hcomm] at hall; simp [h1, h2] at hall
      have hie := card_and_add_or (sliceAt n T c) (fun v => sliceAt n T c (fxor c v))
      have hand0 : subsetCard (fun v => sliceAt n T c v && sliceAt n T c (fxor c v)) = 0 := by
        unfold subsetCard
        have hf : (List.finRange (2 ^ n)).filter (fun v => sliceAt n T c v && sliceAt n T c (fxor c v)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v _ h; exact hpair_disj v (Bool.and_eq_true_iff.mp h)
        rw [hf]; rfl
      have hor_le : subsetCard (fun v => sliceAt n T c v || sliceAt n T c (fxor c v)) ≤ 2 ^ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      rw [hand0, card_fxor_shift] at hie
      omega
    -- Nonzero fibers list `nz` (length `2^n - 1`) and deficit `r c := 2^(n-1) - |A_c|`!
    let nz : List (Fin (2 ^ n)) := (List.finRange (2 ^ n)).filter (fun c => decide (c.val ≠ 0))
    have hnz_nd : nz.Nodup := nodup_filter_ed _ (List.nodup_finRange _)
    have hnz_mem : ∀ c : Fin (2 ^ n), c ∈ nz ↔ c.val ≠ 0 := fun c => by simp [nz]
    have hnz_len : nz.length = 2 ^ n - 1 := by
      have hpart : nz.length + ((List.finRange (2 ^ n)).filter (fun c => decide (c.val = 0))).length = 2 ^ n := by
        have haux : ∀ l : List (Fin (2 ^ n)),
            (l.filter (fun c => decide (c.val ≠ 0))).length +
            (l.filter (fun c => decide (c.val = 0))).length = l.length := by
          intro l; induction l with
          | nil => simp
          | cons u us ih =>
            simp only [List.filter_cons, List.length_cons]
            if hu : u.val = 0 then simp [hu] at ih ⊢; omega else simp [hu] at ih ⊢; omega
        have h := haux (List.finRange (2 ^ n))
        rw [List.length_finRange] at h; exact h
      have hz1 : ((List.finRange (2 ^ n)).filter (fun c => decide (c.val = 0))).length = 1 := by
        have hp : ((List.finRange (2 ^ n)).filter (fun c => decide (c.val = 0))).Perm [⟨0, pow2_pos_ed n⟩] :=
          (List.perm_ext_iff_of_nodup (nodup_filter_ed _ (List.nodup_finRange _)) (by simp)).mpr fun x => by
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
              List.not_mem_nil, or_false]
            exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
        exact hp.length_eq
      omega
    -- Total deficit across `nz`: `sumNat (fun c => 2^(n-1) - |A_c|) nz ≤ Δ`!
    let deficit (c : Fin (2 ^ n)) : Nat := 2 ^ (n - 1) - subsetCard (sliceAt n T c)
    have hsum_deficit_le : sumNat deficit nz ≤ Δ := by
      have hsplit0 : subsetCard T = subsetCard (sliceAt n T ⟨0, pow2_pos_ed n⟩) +
          sumNat (fun c => subsetCard (sliceAt n T c)) nz := by
        rw [card_eq_sumNat_slices]
        have hperm : (List.finRange (2 ^ n)).Perm (⟨0, pow2_pos_ed n⟩ :: nz) :=
          (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
            (List.nodup_cons.mpr ⟨by simp [nz], hnz_nd⟩)).mpr fun c => by
            simp only [List.mem_finRange, List.mem_cons, hnz_mem, true_iff]
            if hc0 : c.val = 0 then exact Or.inl (Fin.ext hc0) else exact Or.inr hc0
        have hsum_perm : ∀ {l1 l2 : List (Fin (2 ^ n))}, l1.Perm l2 →
            sumNat (fun c => subsetCard (sliceAt n T c)) l1 =
            sumNat (fun c => subsetCard (sliceAt n T c)) l2 := by
          intro l1 l2 hp
          induction hp with
          | nil => rfl
          | cons x _ ih => simp only [sumNat, ih]
          | swap x y l => simp only [sumNat]; omega
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        rw [hsum_perm hperm]; rfl
      have hadd_def : sumNat (fun c => subsetCard (sliceAt n T c)) nz + sumNat deficit nz =
          nz.length * 2 ^ (n - 1) := by
        rw [← sumNat_add, ← sumNat_const]
        apply sumNat_congr; intro c hc
        have hle := hTc_le_half c ((hnz_mem c).mp hc)
        dsimp only [deficit]; omega
      have hT0_le : subsetCard (sliceAt n T ⟨0, pow2_pos_ed n⟩) ≤ 2 ^ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hB0_eq : 2 ^ n + nz.length * 2 ^ (n - 1) = B0 := by
        dsimp only [B0]; rw [hnz_len]
        have h1 : 1 ≤ 2 ^ n := pow2_pos_ed n
        have h2 : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n * 2 ^ (n - 1) := by
          have : 2 ^ n - 1 + 1 = 2 ^ n := by omega
          calc (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1)
              = (2 ^ n - 1 + 1) * 2 ^ (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = 2 ^ n * 2 ^ (n - 1) := by rw [this]
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ (n - 1)) (2 ^ n)]
        omega
      change subsetCard T = subsetCard S at hTcardEq
      dsimp only [Δ]; rw [← hTcardEq]; omega
    -- Directed avoided indicator `ind c1 c2` and out-degree `deg c` inside `nz`!
    let ind (c1 c2 : Fin (2 ^ n)) : Nat :=
      if decide (c1 ≠ c2) && avoidsDir n (sliceAt n T c1) (fxor c1 c2) then 1 else 0
    let deg (c : Fin (2 ^ n)) : Nat := sumNat (fun c2 => ind c c2) nz
    -- Exact relation between `deg c` and `subsetCard (avoidsDir n (sliceAt n T c))`!
    have hdeg_le_card : ∀ c ∈ nz,
        (0 < subsetCard (sliceAt n T c) → deg c + 1 = subsetCard (avoidsDir n (sliceAt n T c))) ∧
        deg c ≤ 2 ^ (n - 1) - 1 + deficit c := by
      intro c hc
      have hc0 : c.val ≠ 0 := (hnz_mem c).mp hc
      have hdeg_filter : deg c = (nz.filter (fun c2 => decide (c2 ≠ c) && avoidsDir n (sliceAt n T c) (fxor c c2))).length := by
        dsimp only [deg]
        rw [← sumNat_filter_eq]
        apply sumNat_congr; intro c2 _
        dsimp only [ind]
        have hne : decide (c ≠ c2) = decide (c2 ≠ c) := by
          if h : c = c2 then simp [h] else simp [h, Ne.symm]
        rw [hne]
      -- Biject `c2 ∈ nz \ {c}` to `d = c ⊕ c2 ∈ Fin(2^n) \ {0, c}`!
      let L1 := (nz.filter (fun c2 => decide (c2 ≠ c) && avoidsDir n (sliceAt n T c) (fxor c c2))).map (fxor c)
      let L2 := ((List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c))).filter
                  (fun d => decide (d.val ≠ 0) && decide (d ≠ c))
      have hpermL : L1.Perm L2 := by
        rw [List.perm_ext_iff_of_nodup
            (nodup_map_inj_ed (fxor_inj_left c) (nodup_filter_ed _ hnz_nd))
            (nodup_filter_ed _ (nodup_filter_ed _ (List.nodup_finRange _)))]
        intro d
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, hnz_mem]
        constructor
        · rintro ⟨c2, ⟨hc2_0, hc2_ne, hav⟩, rfl⟩
          refine ⟨hav, ?_, ?_⟩
          · intro h0; exact hc2_ne (Fin.ext (xor_eq_zero_iff_ed.mp h0).symm)
          · intro hEq
            have hv : c.val ^^^ c2.val = c.val := congrArg Fin.val hEq
            exact hc2_0 (xor_cancel_left_ed (by rw [Nat.xor_zero]; exact hv))
        · rintro ⟨hav, hd0, hdne⟩
          refine ⟨fxor c d, ⟨?_, ?_, ?_⟩, fxor_invol_left c d⟩
          · intro h0; exact hdne (Fin.ext (xor_eq_zero_iff_ed.mp h0).symm)
          · intro hEq
            have := congrArg (fxor c) hEq
            rw [fxor_invol_left, fxor_self] at this
            exact hd0 (congrArg Fin.val this)
          · rw [fxor_invol_left]; exact hav
      have hdeg_eq_L2 : deg c = L2.length := by rw [hdeg_filter, ← List.length_map (f := fxor c)]; exact hpermL.length_eq
      have havC : avoidsDir n (sliceAt n T c) c = true := hTc_avoids_c c hc0
      have hc_in_av : c ∈ (List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c)) :=
        List.mem_filter.mpr ⟨List.mem_finRange c, havC⟩
      have hpos_card : 0 < subsetCard (sliceAt n T c) → deg c + 1 = subsetCard (avoidsDir n (sliceAt n T c)) := by
        intro hpos
        have hav0 : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos_ed n⟩ = false := by
          obtain ⟨v0, hv0⟩ := exists_of_card_pos hpos
          have hin0 : inSumset n (sliceAt n T c) ⟨0, pow2_pos_ed n⟩ = true :=
            inSumset_iff.mpr ⟨v0, hv0, by rw [fxor_zero_right]; exact hv0⟩
          unfold inSumset at hin0; cases h : avoidsDir n (sliceAt n T c) ⟨0, pow2_pos_ed n⟩ <;> simp_all
        have hL2_eq : L2 = ((List.finRange (2 ^ n)).filter (avoidsDir n (sliceAt n T c))).filter (fun d => decide (d ≠ c)) := by
          apply List.filter_congr; intro d hd
          have hd_av := (List.mem_filter.mp hd).2
          have hd0 : d.val ≠ 0 := by
            intro h0; have : d = ⟨0, pow2_pos_ed n⟩ := Fin.ext h0; rw [this, hav0] at hd_av; cases hd_av
          simp [hd0]
        have hrem1 : ∀ l : List (Fin (2 ^ n)), l.Nodup → c ∈ l →
            (l.filter (fun d => decide (d ≠ c))).length + 1 = l.length := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons u us ih =>
            intro hnd hm; rw [List.nodup_cons] at hnd
            simp only [List.filter_cons, List.length_cons]
            cases List.mem_cons.mp hm with
            | inl he =>
              subst he
              have hkeep : us.filter (fun d => decide (d ≠ c)) = us := by
                rw [List.filter_eq_self]; intro d hd; simp only [decide_eq_true_eq]
                exact fun h => hnd.1 (h ▸ hd)
              simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [hkeep]
            | inr hm' =>
              have hne : u ≠ c := fun h => hnd.1 (h ▸ hm')
              have hrec := ih hnd.2 hm'
              simp [hne]; omega
        rw [hdeg_eq_L2, hL2_eq]
        exact hrem1 _ (nodup_filter_ed _ (List.nodup_finRange _)) hc_in_av
      refine ⟨hpos_card, ?_⟩
      if hpos : 0 < subsetCard (sliceAt n T c) then
        have h1 := hpos_card hpos
        have h2 := card_le_card_inSumset hpos
        have h3 := card_inSumset_add_avoids n (sliceAt n T c)
        have h4 := hTc_le_half c hc0
        dsimp only [deficit]
        omega
      else
        have h0 : subsetCard (sliceAt n T c) = 0 := by omega
        have hdeg_max : deg c ≤ nz.length - 1 := by
          have hsub : nz.filter (fun c2 => decide (c2 ≠ c) && avoidsDir n (sliceAt n T c) (fxor c c2)) ⊆
                      nz.filter (fun c2 => decide (c2 ≠ c)) := by
            intro x hx; simp only [List.mem_filter, Bool.and_eq_true] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
          have hle1 := nodup_subset_len_ed (nodup_filter_ed _ hnz_nd) hsub
          have hrem1 : (nz.filter (fun c2 => decide (c2 ≠ c))).length + 1 = nz.length := by
            have hgen : ∀ l : List (Fin (2 ^ n)), l.Nodup → c ∈ l →
                (l.filter (fun d => decide (d ≠ c))).length + 1 = l.length := by
              intro l; induction l with
              | nil => intro _ hm; cases hm
              | cons u us ih =>
                intro hnd hm; rw [List.nodup_cons] at hnd
                simp only [List.filter_cons, List.length_cons]
                cases List.mem_cons.mp hm with
                | inl he =>
                  subst he
                  have hkeep : us.filter (fun d => decide (d ≠ c)) = us := by
                    rw [List.filter_eq_self]; intro d hd; simp only [decide_eq_true_eq]
                    exact fun h => hnd.1 (h ▸ hd)
                  simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
                  rw [hkeep]
                | inr hm' =>
                  have hne : u ≠ c := fun h => hnd.1 (h ▸ hm')
                  have hrec := ih hnd.2 hm'
                  simp [hne]; omega
            exact hgen nz hnz_nd hc
          rw [hdeg_filter]; omega
        dsimp only [deficit]; rw [h0, Nat.sub_zero]; omega
    -- Partition `nz` into 3 buckets:
    --   `isSmall c`  : `|A_c| ≤ 3 * 2^(n-3)` (`deficit c ≥ 2^(n-3)`)
    --   `isNonHyp c` : `|A_c| > 3 * 2^(n-3) ∧ |H(A_c)| < 2^(n-1)`
    --   `isHyp c`    : `|A_c| > 3 * 2^(n-3) ∧ |H(A_c)| = 2^(n-1)`
    let isSmall (c : Fin (2 ^ n)) : Bool := decide (subsetCard (sliceAt n T c) ≤ 3 * 2 ^ (n - 3))
    let isHyp (c : Fin (2 ^ n)) : Bool :=
      decide (3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c)) &&
      decide (subsetCard (avoidsDir n (sliceAt n T c)) = 2 ^ (n - 1))
    let isNonHyp (c : Fin (2 ^ n)) : Bool :=
      decide (3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c)) &&
      decide (subsetCard (avoidsDir n (sliceAt n T c)) < 2 ^ (n - 1))
    let Hlin := nz.filter isHyp
    let Bnon := nz.filter isNonHyp
    let Gsm  := nz.filter isSmall
    have hbucket_part : Hlin.length + Bnon.length + Gsm.length = 2 ^ n - 1 := by
      have hgen : ∀ l : List (Fin (2 ^ n)), (∀ c ∈ l, c.val ≠ 0) →
          (l.filter isHyp).length + (l.filter isNonHyp).length + (l.filter isSmall).length = l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons c rest ih =>
          intro hne
          have hrec := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
          simp only [List.filter_cons, List.length_cons]
          if hsm : subsetCard (sliceAt n T c) ≤ 3 * 2 ^ (n - 3) then
            have h1 : isSmall c = true := decide_eq_true hsm
            have h2 : isHyp c = false := by dsimp only [isHyp]; simp [show ¬ 3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c) by omega]
            have h3 : isNonHyp c = false := by dsimp only [isNonHyp]; simp [show ¬ 3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c) by omega]
            rw [h1, h2, h3]; simp; omega
          else
            have hlg : 3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c) := by omega
            have hleH := (hyperplane_of_gt_three_eighths hn3 (sliceAt n T c) hlg).1
            have h1 : isSmall c = false := decide_eq_false hsm
            if heqH : subsetCard (avoidsDir n (sliceAt n T c)) = 2 ^ (n - 1) then
              have h2 : isHyp c = true := by dsimp only [isHyp]; simp [hlg, heqH]
              have h3 : isNonHyp c = false := by dsimp only [isNonHyp]; simp [hlg, heqH]
              rw [h1, h2, h3]; simp; omega
            else
              have hltH : subsetCard (avoidsDir n (sliceAt n T c)) < 2 ^ (n - 1) := by omega
              have h2 : isHyp c = false := by dsimp only [isHyp]; simp [hlg, heqH]
              have h3 : isNonHyp c = true := by dsimp only [isNonHyp]; simp [hlg, hltH]
              rw [h1, h2, h3]; simp; omega
      have h := hgen nz (fun c hc => (hnz_mem c).mp hc)
      rw [hnz_len] at h; exact h
    -- Small-fiber deficit budget: `2^(n-3) * Gsm.length ≤ Δ`!
    have hg_budget : 2 ^ (n - 3) * Gsm.length ≤ Δ := by
      have h1 : 2 ^ (n - 3) * Gsm.length ≤ sumNat deficit Gsm := by
        rw [Nat.mul_comm, ← sumNat_const]
        apply sumNat_le; intro c hc
        have hc_nz : c ∈ nz := (List.mem_filter.mp hc).1
        have hsm : subsetCard (sliceAt n T c) ≤ 3 * 2 ^ (n - 3) :=
          of_decide_eq_true (List.mem_filter.mp hc).2
        have hle := hTc_le_half c ((hnz_mem c).mp hc_nz)
        dsimp only [deficit]; omega
      have h2 : sumNat deficit Gsm ≤ sumNat deficit nz := by
        have hgen : ∀ l : List (Fin (2 ^ n)), sumNat deficit (l.filter isSmall) ≤ sumNat deficit l := by
          intro l; induction l with
          | nil => exact Nat.le_refl 0
          | cons c rest ih =>
            simp only [List.filter_cons, sumNat]
            cases isSmall c <;> simp [sumNat] <;> omega
        exact hgen nz
      omega
    -- Double-covered edges count `dbl2 := ∑_{c1, c2 ∈ nz} [ind c1 c2 = 1 ∧ ind c2 c1 = 1]` (`= 2 * |E_dbl(nz)|`)!
    let dblPair (c1 c2 : Fin (2 ^ n)) : Nat :=
      if decide (c1 ≠ c2) && avoidsDir n (sliceAt n T c1) (fxor c1 c2) &&
         avoidsDir n (sliceAt n T c2) (fxor c1 c2) then 1 else 0
    have hind_sum_eq : ∀ c1 ∈ nz, ∀ c2 ∈ nz,
        ind c1 c2 + ind c2 c1 = (if c1 = c2 then 0 else 1) + dblPair c1 c2 := by
      intro c1 _ c2 _
      dsimp only [ind, dblPair]
      if hEq : c1 = c2 then
        simp [hEq]
      else
        have hne21 : c2 ≠ c1 := fun h => hEq h.symm
        have hcr := ap4Free_avoids_cross hTfree hEq
        have hcomm : fxor c2 c1 = fxor c1 c2 := fxor_comm c2 c1
        rw [hcomm]
        rcases hcr with h1 | h2
        · change avoidsDir n (sliceAt n T c1) (fxor c1 c2) = true at h1
          cases avoidsDir n (sliceAt n T c2) (fxor c1 c2) <;> simp [hEq, hne21, h1]
        · change avoidsDir n (sliceAt n T c2) (fxor c1 c2) = true at h2
          cases avoidsDir n (sliceAt n T c1) (fxor c1 c2) <;> simp [hEq, hne21, h2]
    let dblTot := sumNat (fun c1 => sumNat (fun c2 => dblPair c1 c2) nz) nz
    have hdbl_double_count :
        (2 ^ n - 1) * (2 ^ n - 2) + dblTot = 2 * sumNat deg nz := by
      have hlow_row : ∀ c1 ∈ nz, sumNat (fun c2 => if c1 = c2 then 0 else 1) nz = nz.length - 1 := by
        intro c1 hc1
        have haux : ∀ l : List (Fin (2 ^ n)), l.Nodup → c1 ∈ l →
            sumNat (fun c2 => if c1 = c2 then 0 else 1) l + 1 = l.length := by
          intro l; induction l with
          | nil => intro _ hm; cases hm
          | cons u us ih =>
            intro hnd hm; rw [List.nodup_cons] at hnd
            simp only [sumNat, List.length_cons]
            cases List.mem_cons.mp hm with
            | inl he =>
              subst he
              have hall1 : sumNat (fun c2 => if c1 = c2 then 0 else 1) us = us.length := by
                have hc : ∀ w ∈ us, (if c1 = w then 0 else 1) = 1 :=
                  fun w hw => by simp [show c1 ≠ w from fun h => hnd.1 (h ▸ hw)]
                rw [sumNat_congr hc, sumNat_const, Nat.mul_one]
              simp [hall1]
            | inr hm' =>
              have hne : c1 ≠ u := fun h => hnd.1 (h ▸ hm')
              have hrec := ih hnd.2 hm'
              simp [hne]; omega
        have := haux nz hnz_nd hc1; omega
      have hlow_tot : sumNat (fun c1 => sumNat (fun c2 => if c1 = c2 then 0 else 1) nz) nz =
          (2 ^ n - 1) * (2 ^ n - 2) := by
        rw [sumNat_congr (fun c1 hc1 => hlow_row c1 hc1), sumNat_const, hnz_len]
        have : 2 ^ n - 1 - 1 = 2 ^ n - 2 := by omega
        rw [this]
      have hsum_lhs : sumNat (fun c1 => sumNat (fun c2 => ind c1 c2 + ind c2 c1) nz) nz =
          (2 ^ n - 1) * (2 ^ n - 2) + dblTot := by
        rw [← hlow_tot]
        dsimp only [dblTot]
        rw [← sumNat_add]
        apply sumNat_congr; intro c1 hc1
        rw [← sumNat_add]
        exact sumNat_congr (fun c2 hc2 => hind_sum_eq c1 hc1 c2 hc2)
      have hsum_rhs : sumNat (fun c1 => sumNat (fun c2 => ind c1 c2 + ind c2 c1) nz) nz =
          2 * sumNat deg nz := by
        have h1 : sumNat (fun c1 => sumNat (fun c2 => ind c1 c2 + ind c2 c1) nz) nz =
            sumNat (fun c1 => sumNat (fun c2 => ind c1 c2) nz) nz +
            sumNat (fun c1 => sumNat (fun c2 => ind c2 c1) nz) nz := by
          rw [← sumNat_add]
          exact sumNat_congr (fun c1 _ => sumNat_add _ _ _)
        rw [h1, sumNat_swap nz nz (fun c1 c2 => ind c2 c1)]
        change sumNat deg nz + sumNat deg nz = 2 * sumNat deg nz
        omega
      omega
    -- Upper bound `sumNat deg nz` bucket by bucket:
    --   `deg c + b_ind c ≤ (2^(n-1) - 1) + deficit c`!
    have hdeg_bucket_le : ∀ c ∈ nz,
        deg c + (if isNonHyp c then 1 else 0) ≤ (2 ^ (n - 1) - 1) + deficit c := by
      intro c hc
      have ⟨hpos_eq, hdeg_def⟩ := hdeg_le_card c hc
      cases hnh : isNonHyp c
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hdeg_def
      · simp only [↓reduceIte]
        have ⟨hlg, hltH⟩ := Bool.and_eq_true_iff.mp hnh
        have hlg' : 3 * 2 ^ (n - 3) < subsetCard (sliceAt n T c) := of_decide_eq_true hlg
        have hltH' : subsetCard (avoidsDir n (sliceAt n T c)) < 2 ^ (n - 1) := of_decide_eq_true hltH
        have heq := hpos_eq (by omega)
        omega
    have hsum_deg_ub : sumNat deg nz + Bnon.length ≤ (2 ^ n - 1) * (2 ^ (n - 1) - 1) + Δ := by
      have h1 := sumNat_le (fun c => deg c + (if isNonHyp c then 1 else 0))
        (fun c => (2 ^ (n - 1) - 1) + deficit c) nz hdeg_bucket_le
      rw [sumNat_add, sumNat_filter_eq, sumNat_add, sumNat_const, hnz_len] at h1
      change sumNat deg nz + Bnon.length ≤ (2 ^ n - 1) * (2 ^ (n - 1) - 1) + sumNat deficit nz at h1
      omega
    have hprod_eq : 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1)) = (2 ^ n - 1) * (2 ^ n - 2) := by
      have h2e : 2 * (2 ^ (n - 1) - 1) = 2 ^ n - 2 := by
        have : 1 ≤ 2 ^ (n - 1) := pow2_pos_ed (n - 1); omega
      calc 2 * ((2 ^ n - 1) * (2 ^ (n - 1) - 1))
          = (2 ^ n - 1) * (2 * (2 ^ (n - 1) - 1)) := by ac_rfl
        _ = (2 ^ n - 1) * (2 ^ n - 2) := by rw [h2e]
    -- **EXACT EDGE + NON-HYPERPLANE DEFICIT BOUND**: `dblTot + 2 * Bnon.length ≤ 2 * Δ`!
    have hdbl_plus_2b : dblTot + 2 * Bnon.length ≤ 2 * Δ := by omega
    -- Now extract the vertex set `U ⊆ Hlin` incident to double-covered edges inside `Hlin`!
    let inU (x : Nat) : Bool :=
      Hlin.any (fun c2 => decide (c2.val ≠ x) &&
        if hx : x < 2 ^ n then
          avoidsDir n (sliceAt n T ⟨x, hx⟩) ⟨x ^^^ c2.val, Nat.xor_lt_two_pow hx c2.isLt⟩ &&
          avoidsDir n (sliceAt n T c2) ⟨x ^^^ c2.val, Nat.xor_lt_two_pow hx c2.isLt⟩
        else false)
    -- Bound `(Hlin.filter (fun c => inU c.val)).length ≤ dblTot`!
    have hU_le_dblTot : (Hlin.filter (fun c => inU c.val)).length ≤ dblTot := by
      have hrow_ge1 : ∀ c1 ∈ Hlin, (if inU c1.val then 1 else 0) ≤ sumNat (fun c2 => dblPair c1 c2) nz := by
        intro c1 hc1
        cases hu : inU c1.val
        · exact Nat.zero_le _
        · simp only [↓reduceIte]
          dsimp only [inU] at hu
          obtain ⟨c2, hc2_H, hhit⟩ := List.any_eq_true.mp hu
          have hc2_nz : c2 ∈ nz := (List.mem_filter.mp hc2_H).1
          simp only [c1.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hhit
          have hne12 : c1 ≠ c2 := fun h => hhit.1 (congrArg Fin.val h).symm
          have hdbl1 : dblPair c1 c2 = 1 := by
            dsimp only [dblPair]
            simp [hne12, fxor, hhit.2.1, hhit.2.2]
          have hmem_le : ∀ l : List (Fin (2 ^ n)), c2 ∈ l → 1 ≤ sumNat (fun x => dblPair c1 x) l := by
            intro l; induction l with
            | nil => intro hm; cases hm
            | cons x xs ih =>
              intro hm; simp only [sumNat]
              cases List.mem_cons.mp hm with
              | inl he => subst he; rw [hdbl1]; omega
              | inr hm' => have := ih hm'; omega
          exact hmem_le nz hc2_nz
      have h1 : (Hlin.filter (fun c => inU c.val)).length ≤
                sumNat (fun c1 => sumNat (fun c2 => dblPair c1 c2) nz) Hlin := by
        rw [← sumNat_filter_eq]
        exact sumNat_le _ _ Hlin hrow_ge1
      have h2 : sumNat (fun c1 => sumNat (fun c2 => dblPair c1 c2) nz) Hlin ≤ dblTot := by
        dsimp only [dblTot, Hlin]
        have hgen : ∀ l : List (Fin (2 ^ n)),
            sumNat (fun c1 => sumNat (fun c2 => dblPair c1 c2) nz) (l.filter isHyp) ≤
            sumNat (fun c1 => sumNat (fun c2 => dblPair c1 c2) nz) l := by
          intro l; induction l with
          | nil => exact Nat.le_refl 0
          | cons c rest ih =>
            simp only [List.filter_cons, sumNat]
            cases isHyp c <;> simp [sumNat] <;> omega
        exact hgen nz
      omega
    -- Apply `hyperplane_rank_defect_bound` to `H_nat := Hlin.map Fin.val`!
    let Hnat : List Nat := Hlin.map Fin.val
    have hnd_Hnat : Hnat.Nodup := nodup_map_inj_ed (fun _ _ h => Fin.ext h) (nodup_filter_ed _ hnz_nd)
    let χ : Nat → Nat → Bool := fun c x =>
      if hc : c < 2 ^ n then
        if hx : x < 2 ^ n then avoidsDir n (sliceAt n T ⟨c, hc⟩) ⟨x, hx⟩ else false
      else false
    let aFn : Nat → Nat := fun c => bitMask (fun i => χ c (1 <<< i)) n
    have hHnat_lt : ∀ c ∈ Hnat, c < 2 ^ n := by
      intro c hc; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hc; exact f.isLt
    have ha_lt : ∀ c ∈ Hnat, aFn c < 2 ^ n := fun _ _ => bitMask_lt _ n
    have ha_dot : ∀ f ∈ Hlin, ∀ x, x < 2 ^ n → χ f.val x = parityDot n (aFn f.val) x := by
      intro f hf x hxn
      have ⟨_, hHyp⟩ := List.mem_filter.mp hf
      have ⟨hlg, heqH⟩ := Bool.and_eq_true_iff.mp hHyp
      have ⟨hav0, hhom⟩ := (hyperplane_of_gt_three_eighths hn3 (sliceAt n T f) (of_decide_eq_true hlg)).2
        (of_decide_eq_true heqH)
      have h0 : χ f.val 0 = false := by simp [χ, f.isLt, pow2_pos_ed n, hav0]
      have hxor : ∀ u v, u < 2 ^ n → v < 2 ^ n → χ f.val (u ^^^ v) = xor (χ f.val u) (χ f.val v) := by
        intro u v hu hv
        have huv := Nat.xor_lt_two_pow hu hv
        simp only [χ, f.isLt, hu, hv, huv, ↓reduceDIte]
        exact hhom ⟨u, hu⟩ ⟨v, hv⟩
      exact hom_eq_parityDot n (χ f.val) h0 hxor x hxn
    have hskew : ∀ c1 ∈ Hnat, inU c1 = false → ∀ c2 ∈ Hnat, c2 ≠ c1 →
        xor (parityDot n (aFn c1) c2) (parityDot n (aFn c2) c1) = true := by
      intro c1 hc1 hu1 c2 hc2 hne21
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp hc1
      obtain ⟨f2, hf2, rfl⟩ := List.mem_map.mp hc2
      have hf1_nz := (hnz_mem f1).mp (List.mem_filter.mp hf1).1
      have hf2_nz := (hnz_mem f2).mp (List.mem_filter.mp hf2).1
      have hne_f : f1 ≠ f2 := fun h => hne21 (congrArg Fin.val h).symm
      -- Since `inU f1.val = false`, `(f1, f2)` is NOT double-covered!
      have hnot_both : ¬ (avoidsDir n (sliceAt n T f1) (fxor f1 f2) = true ∧
                          avoidsDir n (sliceAt n T f2) (fxor f1 f2) = true) := by
        rintro ⟨hb1, hb2⟩
        have htrue : inU f1.val = true := by
          dsimp only [inU]
          rw [List.any_eq_true]
          refine ⟨f2, hf2, ?_⟩
          simp only [f1.isLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hne21, hb1, hb2⟩
        rw [htrue] at hu1; cases hu1
      -- And by `ap4Free_avoids_cross`, at least ONE of them avoids `f1 ⊕ f2`!
      have hcr := ap4Free_avoids_cross hTfree hne_f
      have hxor_dir : xor (avoidsDir n (sliceAt n T f1) (fxor f1 f2))
                          (avoidsDir n (sliceAt n T f2) (fxor f1 f2)) = true := by
        cases h1 : avoidsDir n (sliceAt n T f1) (fxor f1 f2) <;>
        cases h2 : avoidsDir n (sliceAt n T f2) (fxor f1 f2)
        · rcases hcr with ha | hb
          · change avoidsDir n (sliceAt n T f1) (fxor f1 f2) = true at ha; rw [h1] at ha; cases ha
          · change avoidsDir n (sliceAt n T f2) (fxor f1 f2) = true at hb; rw [h2] at hb; cases hb
        · rfl
        · rfl
        · exact False.elim (hnot_both ⟨h1, h2⟩)
      have hdot1 : avoidsDir n (sliceAt n T f1) (fxor f1 f2) =
                   xor (parityDot n (aFn f1.val) f1.val) (parityDot n (aFn f1.val) f2.val) := by
        have h := ha_dot f1 hf1 (f1.val ^^^ f2.val) (Nat.xor_lt_two_pow f1.isLt f2.isLt)
        rw [parityDot_xor_right] at h
        simpa [χ, f1.isLt, fxor, Nat.xor_lt_two_pow f1.isLt f2.isLt] using h
      have hdot2 : avoidsDir n (sliceAt n T f2) (fxor f1 f2) =
                   xor (parityDot n (aFn f2.val) f1.val) (parityDot n (aFn f2.val) f2.val) := by
        have h := ha_dot f2 hf2 (f1.val ^^^ f2.val) (Nat.xor_lt_two_pow f1.isLt f2.isLt)
        rw [parityDot_xor_right] at h
        simpa [χ, f2.isLt, fxor, Nat.xor_lt_two_pow f1.isLt f2.isLt] using h
      have hdiag1 : parityDot n (aFn f1.val) f1.val = true := by
        have h := ha_dot f1 hf1 f1.val f1.isLt
        have hav := hTc_avoids_c f1 hf1_nz
        simp only [χ, f1.isLt, ↓reduceDIte] at h
        exact h.symm.trans hav
      have hdiag2 : parityDot n (aFn f2.val) f2.val = true := by
        have h := ha_dot f2 hf2 f2.val f2.isLt
        have hav := hTc_avoids_c f2 hf2_nz
        simp only [χ, f2.isLt, ↓reduceDIte] at h
        exact h.symm.trans hav
      rw [hdot1, hdot2, hdiag1, hdiag2] at hxor_dir
      cases p1 : parityDot n (aFn f1.val) f2.val <;> cases p2 : parityDot n (aFn f2.val) f1.val <;>
        simp [p1, p2] at hxor_dir ⊢
    have hrank := hyperplane_rank_defect_bound Hnat hnd_Hnat hHnat_lt aFn ha_lt inU hskew
    have hHnat_len : Hnat.length = Hlin.length := List.length_map ..
    have hU_eq : (Hnat.filter inU).length = (Hlin.filter (fun c => inU c.val)).length := by
      dsimp only [Hnat]; rw [List.filter_map, List.length_map]; rfl
    rw [hHnat_len, hU_eq] at hrank
    -- Final algebraic combination:
    --   `2^n - 2 - 2n ≤ dblTot + Bnon.length + Gsm.length ≤ (dblTot + 2 * Bnon.length) + Gsm.length`
    --   Multiply by `2^(n-3)`:
    --   `2^(n-3) * (2^n - 2 - 2n) ≤ 2^(n-3) * (2 * Δ) + 2^(n-3) * Gsm.length ≤ (2^(n-2) + 1) * Δ`!
    have hcomb1 : 2 ^ n - 2 - 2 * n ≤ (dblTot + 2 * Bnon.length) + Gsm.length := by omega
    have hcomb2 : 2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) ≤
                  2 ^ (n - 3) * (dblTot + 2 * Bnon.length) + 2 ^ (n - 3) * Gsm.length := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hcomb1
    have hcomb3 : 2 ^ (n - 3) * (dblTot + 2 * Bnon.length) ≤ 2 ^ (n - 2) * Δ := by
      calc 2 ^ (n - 3) * (dblTot + 2 * Bnon.length)
          ≤ 2 ^ (n - 3) * (2 * Δ) := Nat.mul_le_mul_left _ hdbl_plus_2b
        _ = (2 * 2 ^ (n - 3)) * Δ := by ac_rfl
        _ = 2 ^ (n - 2) * Δ := by rw [← hpow3]
    have hcomb4 : 2 ^ (n - 2) * Δ + Δ = (2 ^ (n - 2) + 1) * Δ := by
      rw [Nat.add_mul, Nat.one_mul]
    change 2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) ≤ (2 ^ (n - 2) + 1) * Δ
    omega

/-- **HEADLINE THEOREM 3B (Universal Half-Plus-Linear Ceiling for `Z_4^n`, All `n ≥ 4`)**:
    For **EVERY** `n ≥ 4`, every 4-AP-free subset `S ⊆ Z_4^n` satisfies:
      `subsetCard S ≤ 2 ^ (2 * n - 1) + n + 3`
    (dropping `2^(n-1) - n - 3` exponentially below the universal bound `2^(2n-1) + 2^(n-1)`!). -/
theorem z4Pow_upper_half_plus_linear {n : Nat} (hn : 4 ≤ n) :
    (Z4Pow n).UpperBound (2 ^ (2 * n - 1) + n + 3) := by
  intro S hfree
  have hmain := z4Pow_exponential_drop_exact hn S hfree
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow_2n : 2 ^ (2 * n - 1) = 2 ^ (n - 1) * 2 ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  have hB0 : 2 ^ (n - 1) * (2 ^ n + 1) = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
    rw [Nat.mul_add, Nat.mul_one, hpow_2n]
  have h2n_ge : 2 * n + 4 ≤ 2 ^ n := by
    have := two_mul_lt_pow_sub_two hn
    cases n with
    | zero => omega
    | succ m =>
      have : 2 ^ (m + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      omega
  -- If `subsetCard S > 2^(2n-1) + n + 3`, then `Δ ≤ 2^(n-1) - n - 4`, contradicting `hmain`!
  let Δ := 2 ^ (n - 1) * (2 ^ n + 1) - subsetCard S
  if hle : subsetCard S ≤ 2 ^ (2 * n - 1) + n + 3 then exact hle
  else
    exfalso
    have hΔ_le : Δ ≤ 2 ^ (n - 1) - (n + 4) := by
      dsimp only [Δ]; rw [hB0]; omega
    have hΔ_mul := Nat.mul_le_mul_left (2 ^ (n - 2) + 1) hΔ_le
    change 2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) ≤ (2 ^ (n - 2) + 1) * Δ at hmain
    -- Compute `(2^(n-2) + 1) * (2^(n-1) - (n + 4)) < 2^(n-3) * (2^n - 2 - 2*n)`!
    have hge_sub : n + 4 ≤ 2 ^ (n - 1) := by
      have hind : ∀ k : Nat, 4 ≤ k → k + 4 ≤ 2 ^ (k - 1) := by
        intro k; induction k with
        | zero => intro h; omega
        | succ m ih =>
          intro h
          if hm : m = 3 then subst hm; decide
          else
            have hrec := ih (by omega)
            have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
              cases m with | zero => omega | succ r => simp [Nat.pow_succ, Nat.mul_comm]
            simp only [Nat.add_sub_cancel]
            omega
      exact hind n hn
    have hlhs : (2 ^ (n - 2) + 1) * (2 ^ (n - 1) - (n + 4)) + (2 ^ (n - 2) + 1) * (n + 4) =
                (2 ^ (n - 2) + 1) * 2 ^ (n - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge_sub]
    have hmul_expand : (2 ^ (n - 2) + 1) * 2 ^ (n - 1) =
                       2 ^ (n - 3) * 2 ^ n + 2 ^ (n - 3) * 4 := by
      rw [Nat.add_mul, Nat.one_mul, hpow1, hpow2, hpow3]
      have hleft : 2 * 2 ^ (n - 3) * (2 * (2 * 2 ^ (n - 3))) =
                   2 ^ (n - 3) * (2 * (2 * (2 * 2 ^ (n - 3)))) := by ac_rfl
      rw [hleft]
      omega
    have hrhs_expand : 2 ^ (n - 3) * (2 ^ n - 2 - 2 * n) + 2 ^ (n - 3) * (2 * n + 2) =
                       2 ^ (n - 3) * 2 ^ n := by
      rw [← Nat.mul_add]
      congr 1; omega
    have hdiff : (2 ^ (n - 2) + 1) * (n + 4) = 2 ^ (n - 3) * (2 * n + 8) + (n + 4) := by
      rw [Nat.add_mul, Nat.one_mul, hpow3]
      have hterm : 2 * 2 ^ (n - 3) * (n + 4) = 2 ^ (n - 3) * (2 * n + 8) := by
        have hre : 2 * 2 ^ (n - 3) * (n + 4) = 2 ^ (n - 3) * (2 * (n + 4)) := by ac_rfl
        rw [hre]; congr 1
      rw [hterm]
    have h48 : 2 ^ (n - 3) * (2 * n + 8) = 2 ^ (n - 3) * (2 * n + 2) + 2 ^ (n - 3) * 6 := by
      rw [← Nat.mul_add]
    have hpos3 : 0 < 2 ^ (n - 3) := pow2_pos_ed (n - 3)
    omega

/-! ## Section 5. Concrete Sharp Corollaries & Non-Vacuity / Tamper Controls -/

/-- **Order 256 Sharp Corollary (`n = 4`)**: `α_4(Z_4^4) ≤ 133` (upgrading `135` by `-2`,
    drop `Δ ≥ 3` below `136`)! -/
theorem upper_Z4Pow4_133 : (Z4Pow 4).UpperBound 133 := by
  intro S hfree
  have h := z4Pow_exponential_drop_exact (n := 4) (by decide) S hfree
  have hup := z4Pow_upper (n := 4) (by decide) S hfree
  change 2 * (16 - 2 - 8) ≤ (4 + 1) * (136 - subsetCard S) at h
  change subsetCard S ≤ 136 at hup
  omega

/-- **Order 1024 Sharp Corollary (`n = 5`)**: `α_4(Z_4^5) ≤ 519` (upgrading `527` by `-8`,
    drop `Δ ≥ 9` below `528`)! -/
theorem upper_Z4Pow5_519 : (Z4Pow 5).UpperBound 519 := by
  intro S hfree
  have h := z4Pow_exponential_drop_exact (n := 5) (by decide) S hfree
  have hup := z4Pow_upper (n := 5) (by decide) S hfree
  change 4 * (32 - 2 - 10) ≤ (8 + 1) * (528 - subsetCard S) at h
  change subsetCard S ≤ 528 at hup
  omega

/-- **Order 1,048,576 Sharp Corollary (`n = 10`)**: `α_4(Z_4^10) ≤ 524300` (upgrading `524799`
    by `-499`, drop `Δ ≥ 500` out of `512` excess above `|G|/2 = 524288`)! -/
theorem upper_Z4Pow10_524300 : (Z4Pow 10).UpperBound 524300 := by
  intro S hfree
  have h := z4Pow_exponential_drop_exact (n := 10) (by decide) S hfree
  have hup := z4Pow_upper (n := 10) (by decide) S hfree
  change 128 * (1024 - 2 - 20) ≤ (256 + 1) * (524800 - subsetCard S) at h
  change subsetCard S ≤ 524800 at hup
  omega

/-- Negative tamper control: at `n = 3` (`Z_4^3`, order `64`), `2^3 - 2 - 2*3 = 0` so the
    exponential rank-defect RHS vanishes identically — matching exact attainment `α_4(Z_4^3) = 36`! -/
theorem tamper_n3_threshold_sharp :
    2 ^ 3 - 2 - 2 * 3 = 0 ∧ Z4xZ4xZ4.ExactMax 36 :=
  ⟨rfl, exact_Z4xZ4xZ4⟩

end Z4ExponentialDrop
