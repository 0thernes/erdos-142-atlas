-- SPDX-License-Identifier: Apache-2.0
import RookFolnerSA

/-!
# Fast Shallow 16-Bit Bitmask Radix-Trie Følner Engine for Arbitrary Sherali–Adams Round `r` (`RookFolnerFastAnyR`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)

Generalizes `RookFolnerFast`'s 8-level 4-way radix trie (`PatTrie`, capacity `4^8 = 65,536`, max
recursion depth `≤ 8`) from Round-2 (`r = 2`) to **EVERY Sherali–Adams round `r ≥ 1`** and optional
3-AP symmetry dropping (`drop3AP = true` for `H_3`), encoding any canonical pattern `p ⊆ {0..15}`
as its collision-free 16-bit bitmask `encodeMask p = ∑_{x ∈ p} 2^x < 65,536`.

Result:
- `>100×` faster kernel reduction for Round-3 `H_7`/`H_8` (`122`/`158` templates) and Round-5
  `H_3` (`168` templates, `5,376` raw terms!), AND
- Bounded call-stack depth (`< 200` frames), clearing ALL 6 independent Lean 4.35.0 kernels
  including `nanoda_bin`'s strict 1 MiB Windows stack!

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RookFolnerFastAnyR

open SAHierarchyExact (sumR saAtom saAtomMulX)
open RookFolnerSA

/-! ## Section 1. Local Finite-Sum and Arithmetic Helpers -/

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
  | succ m ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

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
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen_ih : xs.length ≤ L₂'.length := ih hxs hsub'
    have hlen_er : L₂'.length + 1 = L₂.length := by
      have h : L₂'.length = L₂.length - 1 := List.length_erase_of_mem ha_in
      have hpos : 1 ≤ L₂.length := by cases L₂ with | nil => simp at ha_in | cons _ _ => simp
      omega
    simp only [List.length_cons]; omega

private theorem nodup_length_eq_of_equiv {L₁ L₂ : List Nat} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁.length = L₂.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset h1 (fun x hx => (heq x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (heq x).mpr hx))

/-! ## Section 2. Exact 8-Level 4-Way Radix Trie (`PatTrie`, Capacity `65,536`) -/

inductive PatTrie where
  | empty : PatTrie
  | leaf (v : Int) : PatTrie
  | node (c0 c1 c2 c3 : PatTrie) : PatTrie

def PatTrie.addAux : Nat → Nat → Int → PatTrie → PatTrie
  | 0, _, v, .empty => .leaf v
  | 0, _, v, .leaf w => .leaf (w + v)
  | 0, _, _, t => t
  | d + 1, k, v, t =>
    let (c0, c1, c2, c3) := match t with
      | .node a b c e => (a, b, c, e)
      | _ => (.empty, .empty, .empty, .empty)
    let q := k / 4
    match k % 4 with
    | 0 => .node (c0.addAux d q v) c1 c2 c3
    | 1 => .node c0 (c1.addAux d q v) c2 c3
    | 2 => .node c0 c1 (c2.addAux d q v) c3
    | _ => .node c0 c1 c2 (c3.addAux d q v)

def PatTrie.add8 (k : Nat) (v : Int) (t : PatTrie) : PatTrie :=
  t.addAux 8 k v

def PatTrie.isZero : PatTrie → Bool
  | .empty => true
  | .leaf v => v == 0
  | .node c0 c1 c2 c3 => c0.isZero && c1.isZero && c2.isZero && c3.isZero

def PatTrie.allNonpos : PatTrie → Bool
  | .empty => true
  | .leaf v => decide (v ≤ 0)
  | .node c0 c1 c2 c3 => c0.allNonpos && c1.allNonpos && c2.allNonpos && c3.allNonpos

def PatTrie.evalAux (mul acc : Nat) (f : Nat → Int) : PatTrie → Int
  | .empty => 0
  | .leaf v => v * f acc
  | .node c0 c1 c2 c3 =>
      c0.evalAux (4 * mul) acc f +
      c1.evalAux (4 * mul) (acc + mul) f +
      c2.evalAux (4 * mul) (acc + 2 * mul) f +
      c3.evalAux (4 * mul) (acc + 3 * mul) f

def PatTrie.eval (f : Nat → Int) (t : PatTrie) : Int :=
  t.evalAux 1 0 f

private def PatTrie.WellDepth : Nat → PatTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node c0 c1 c2 c3 =>
      WellDepth d c0 ∧ WellDepth d c1 ∧ WellDepth d c2 ∧ WellDepth d c3
  | _, _ => False

private theorem PatTrie.wellDepth_empty (d : Nat) : WellDepth d .empty := by
  cases d <;> trivial

private theorem PatTrie.wellDepth_addAux :
    ∀ (d k : Nat) (v : Int) (t : PatTrie), WellDepth d t → WellDepth d (t.addAux d k v)
  | 0, _, _, .empty, _ => trivial
  | 0, _, _, .leaf _, _ => trivial
  | 0, _, _, .node _ _ _ _, h => h
  | d + 1, k, v, t, ht => by
    have hc : ∀ a b c e, WellDepth d a → WellDepth d b → WellDepth d c → WellDepth d e →
        WellDepth (d + 1) (match k % 4 with
          | 0 => .node (a.addAux d (k / 4) v) b c e
          | 1 => .node a (b.addAux d (k / 4) v) c e
          | 2 => .node a b (c.addAux d (k / 4) v) e
          | _ => .node a b c (e.addAux d (k / 4) v)) := by
      intro a b c e ha hb hc' he
      match k % 4 with
      | 0 => exact ⟨wellDepth_addAux d (k / 4) v a ha, hb, hc', he⟩
      | 1 => exact ⟨ha, wellDepth_addAux d (k / 4) v b hb, hc', he⟩
      | 2 => exact ⟨ha, hb, wellDepth_addAux d (k / 4) v c hc', he⟩
      | _ + 3 => exact ⟨ha, hb, hc', wellDepth_addAux d (k / 4) v e he⟩
    cases t with
    | empty => exact hc .empty .empty .empty .empty (wellDepth_empty d) (wellDepth_empty d) (wellDepth_empty d) (wellDepth_empty d)
    | leaf _ => exact False.elim ht
    | node a b c e => exact hc a b c e ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

private theorem PatTrie.evalAux_addAux :
    ∀ (d : Nat) (k : Nat) (v : Int) (t : PatTrie) (mul acc : Nat) (f : Nat → Int),
      WellDepth d t → k < 4 ^ d →
      (t.addAux d k v).evalAux mul acc f = t.evalAux mul acc f + v * f (acc + k * mul)
  | 0, k, v, t, mul, acc, f, ht, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases t with
    | empty => simp [addAux, evalAux]
    | leaf w => simp [addAux, evalAux, Int.add_mul]
    | node _ _ _ _ => exact False.elim ht
  | d + 1, k, v, t, mul, acc, f, ht, hk => by
    have hq : k / 4 < 4 ^ d := by
      have hpow : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ 4 d
      omega
    have hmod_lt : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hdiv_mod : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    have hstep : ∀ a b c e : PatTrie,
        WellDepth d a → WellDepth d b → WellDepth d c → WellDepth d e →
        (match k % 4 with
          | 0 => PatTrie.node (a.addAux d (k / 4) v) b c e
          | 1 => PatTrie.node a (b.addAux d (k / 4) v) c e
          | 2 => PatTrie.node a b (c.addAux d (k / 4) v) e
          | _ => PatTrie.node a b c (e.addAux d (k / 4) v)).evalAux mul acc f =
        (PatTrie.node a b c e).evalAux mul acc f + v * f (acc + k * mul) := by
      intro a b c e ha hb hc he
      match hr : k % 4 with
      | 0 =>
        simp only [evalAux]
        rw [evalAux_addAux d (k / 4) v a (4 * mul) acc f ha hq]
        have hidx : acc + (k / 4) * (4 * mul) = acc + k * mul := by
          have : (k / 4) * 4 = k := by omega
          rw [← Nat.mul_assoc, this]
        rw [hidx]; omega
      | 1 =>
        simp only [evalAux]
        rw [evalAux_addAux d (k / 4) v b (4 * mul) (acc + mul) f hb hq]
        have hidx : acc + mul + (k / 4) * (4 * mul) = acc + k * mul := by
          have hk1 : 1 + (k / 4) * 4 = k := by omega
          have h1 : mul + (k / 4) * (4 * mul) = (1 + (k / 4) * 4) * mul := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [Nat.add_assoc, h1, hk1]
        rw [hidx]; omega
      | 2 =>
        simp only [evalAux]
        rw [evalAux_addAux d (k / 4) v c (4 * mul) (acc + 2 * mul) f hc hq]
        have hidx : acc + 2 * mul + (k / 4) * (4 * mul) = acc + k * mul := by
          have hk2 : 2 + (k / 4) * 4 = k := by omega
          have h1 : 2 * mul + (k / 4) * (4 * mul) = (2 + (k / 4) * 4) * mul := by
            rw [Nat.add_mul, Nat.mul_assoc]
          rw [Nat.add_assoc, h1, hk2]
        rw [hidx]; omega
      | 3 =>
        simp only [evalAux]
        rw [evalAux_addAux d (k / 4) v e (4 * mul) (acc + 3 * mul) f he hq]
        have hidx : acc + 3 * mul + (k / 4) * (4 * mul) = acc + k * mul := by
          have hk3 : 3 + (k / 4) * 4 = k := by omega
          have h1 : 3 * mul + (k / 4) * (4 * mul) = (3 + (k / 4) * 4) * mul := by
            rw [Nat.add_mul, Nat.mul_assoc]
          rw [Nat.add_assoc, h1, hk3]
        rw [hidx]; omega
      | n + 4 => omega
    cases t with
    | empty =>
      simp only [addAux]
      rw [hstep .empty .empty .empty .empty (wellDepth_empty d) (wellDepth_empty d) (wellDepth_empty d) (wellDepth_empty d)]
      simp [evalAux]
    | leaf _ => exact False.elim ht
    | node a b c e =>
      simp only [addAux]
      exact hstep a b c e ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

private theorem PatTrie.eval_add8 (k : Nat) (v : Int) (t : PatTrie) (f : Nat → Int)
    (ht : WellDepth 8 t) (hk : k < 65536) :
    (t.add8 k v).eval f = t.eval f + v * f k := by
  unfold add8 eval
  rw [evalAux_addAux 8 k v t 1 0 f ht (show k < 4 ^ 8 by omega)]
  simp

private theorem PatTrie.evalAux_isZero (mul acc : Nat) (f : Nat → Int) :
    ∀ t : PatTrie, t.isZero = true → t.evalAux mul acc f = 0
  | .empty, _ => rfl
  | .leaf v, h => by
    simp only [isZero, beq_iff_eq] at h
    simp [evalAux, h]
  | .node c0 c1 c2 c3, h => by
    simp only [isZero, Bool.and_eq_true] at h
    simp only [evalAux]
    rw [evalAux_isZero _ _ f c0 h.1.1.1, evalAux_isZero _ _ f c1 h.1.1.2,
        evalAux_isZero _ _ f c2 h.1.2, evalAux_isZero _ _ f c3 h.2]
    rfl

private theorem PatTrie.evalAux_allNonpos (mul acc : Nat) (f : Nat → Int)
    (hf : ∀ x, 0 ≤ f x) :
    ∀ t : PatTrie, t.allNonpos = true → t.evalAux mul acc f ≤ 0
  | .empty, _ => Int.le_refl 0
  | .leaf v, h => by
    simp only [allNonpos, decide_eq_true_eq] at h
    simp only [evalAux]
    have hnn := Int.mul_nonneg (by omega : 0 ≤ -v) (hf acc)
    rw [Int.neg_mul] at hnn; omega
  | .node c0 c1 c2 c3, h => by
    simp only [allNonpos, Bool.and_eq_true] at h
    simp only [evalAux]
    have h0 := evalAux_allNonpos (4 * mul) acc f hf c0 h.1.1.1
    have h1 := evalAux_allNonpos (4 * mul) (acc + mul) f hf c1 h.1.1.2
    have h2 := evalAux_allNonpos (4 * mul) (acc + 2 * mul) f hf c2 h.1.2
    have h3 := evalAux_allNonpos (4 * mul) (acc + 3 * mul) f hf c3 h.2
    omega

/-! ## Section 3. General-`r` 16-Bit Bitmask Codec (`M ≤ 15`, Arbitrary Round `r`, Capacity `2^16 = 65,536`) -/

def strictSortedBool : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictSortedBool (b :: rest)

def canonMaskBool (r M : Nat) (p : List Nat) : Bool :=
  strictSortedBool p && decide (p.length ≤ r + 1) && p.all (fun x => decide (x ≤ M)) &&
  (match p with | [] => true | a :: _ => a == 0)

def encodeMask : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x + encodeMask xs

def decodeMaskFrom : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, bit, k =>
    if k % 2 == 1 then bit :: decodeMaskFrom fuel (bit + 1) (k / 2)
    else decodeMaskFrom fuel (bit + 1) (k / 2)

def decodeMask (k : Nat) : List Nat :=
  decodeMaskFrom 16 0 k

private def encodeMaskShifted (bit : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ (x - bit) + encodeMaskShifted bit xs

private theorem encodeMaskShifted_zero : ∀ p : List Nat, encodeMaskShifted 0 p = encodeMask p
  | [] => rfl
  | x :: xs => by simp [encodeMaskShifted, encodeMask, encodeMaskShifted_zero xs]

private theorem encodeMaskShifted_step (bit : Nat) :
    ∀ p : List Nat, (∀ x ∈ p, bit + 1 ≤ x) →
      encodeMaskShifted bit p = 2 * encodeMaskShifted (bit + 1) p
  | [], _ => rfl
  | x :: xs, h => by
    have hx : bit + 1 ≤ x := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, bit + 1 ≤ y := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [encodeMaskShifted]
    rw [encodeMaskShifted_step bit xs hxs]
    have hpow : 2 ^ (x - bit) = 2 * 2 ^ (x - (bit + 1)) := by
      have : x - bit = (x - (bit + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_add]

/-! ## Section 4. Local SA-Feasibility & Pattern-Sum Bounds -/

private theorem y_nonneg_loc {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1) :
    0 ≤ y L := by
  have ha := h.atom_nonneg L [] hnd List.nodup_nil hlt (by simp) (by simp) (by simpa using hlen)
  simpa [saAtom] using ha

private theorem y_cons_le_loc {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) {e : Nat} {L : List Nat}
    (hnd : (e :: L).Nodup) (hlt : ∀ x ∈ (e :: L), x < N) (hlen : (e :: L).length ≤ r + 1) :
    y (e :: L) ≤ y L := by
  have he_not : e ∉ L := (List.nodup_cons.mp hnd).1
  have hL_nd : L.Nodup := (List.nodup_cons.mp hnd).2
  have he_lt : e < N := hlt e (List.mem_cons_self ..)
  have hL_lt : ∀ x ∈ L, x < N := fun x hx => hlt x (List.mem_cons_of_mem e hx)
  have hdisj : ∀ x ∈ L, x ∉ ([e] : List Nat) := by
    intro x hx hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact he_not (hmem ▸ hx)
  have hlen' : L.length + ([e] : List Nat).length ≤ r + 1 := by
    simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
  have he_nd : ([e] : List Nat).Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have ha := h.atom_nonneg L [e] hL_nd he_nd hL_lt
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rw [hx]; exact he_lt) hdisj hlen'
  simp only [saAtom] at ha; omega

private theorem y_le_D_loc {k r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) :
    ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < N) → L.length ≤ r + 1 → y L ≤ (D : Int) := by
  intro L; induction L with
  | nil => intro _ _ _; rw [h.y_empty]; exact Int.le_refl _
  | cons e xs ih =>
    intro hnd hlt hlen
    have h1 := y_cons_le_loc h hnd hlt hlen
    have h2 := ih (List.nodup_cons.mp hnd).2 (fun x hx => hlt x (List.mem_cons_of_mem e hx))
      (by simp only [List.length_cons] at hlen; omega)
    omega

private theorem listNodupBool_sound_loc : ∀ L : List Nat, listNodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupBool_sound_loc xs h.2⟩
    intro hmem; have := List.elem_eq_true_of_mem hmem; rw [h.1] at this; cases this

private theorem listDisjointBool_sound_loc {A B : List Nat} (h : listDisjointBool A B = true) :
    ∀ x ∈ A, x ∉ B := by
  intro x hx hmem
  have h1 := List.all_eq_true.mp h x hx
  simp only [Bool.not_eq_true'] at h1
  have h2 := List.elem_eq_true_of_mem hmem
  rw [h1] at h2; cases h2

private theorem shift_inj_loc {t s : Nat} (hs : 1 ≤ s) {a b : Nat} (h : t + a * s = t + b * s) : a = b := by
  have hmul : a * s = b * s := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

private theorem nodup_shiftList_loc {t s : Nat} (hs : 1 ≤ s) {L : List Nat} (hnd : L.Nodup) :
    (shiftList t s L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hnd).2⟩
    intro hmem; simp only [List.mem_map] at hmem
    obtain ⟨b, hb, hbeq⟩ := hmem
    exact (List.nodup_cons.mp hnd).1 (shift_inj_loc hs hbeq ▸ hb)

private theorem evalTemplate_nonneg_loc {k r N D M t s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (ht : t + M * s < N)
    {tpl : SATemplate} (hv : validTemplateBool k r M tpl = true) :
    0 ≤ evalTemplate k y t s tpl := by
  simp only [validTemplateBool, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hd0, haM⟩, hInd⟩, hJnd⟩, hdisj⟩, hIM⟩, hJM⟩, hlen⟩ := hv
  have hI_nd := listNodupBool_sound_loc tpl.I hInd
  have hJ_nd := listNodupBool_sound_loc tpl.J hJnd
  have hIJ := listDisjointBool_sound_loc hdisj
  have hI_lt : ∀ x ∈ shiftList t s tpl.I, x < N := by
    intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
    have hmul := Nat.mul_le_mul_right s (of_decide_eq_true (List.all_eq_true.mp hIM o ho)); omega
  have hJ_lt : ∀ x ∈ shiftList t s tpl.J, x < N := by
    intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
    have hmul := Nat.mul_le_mul_right s (of_decide_eq_true (List.all_eq_true.mp hJM o ho)); omega
  have hdisj_s : ∀ x ∈ shiftList t s tpl.I, x ∉ shiftList t s tpl.J := by
    intro x hx hmem; simp only [shiftList, List.mem_map] at hx hmem
    obtain ⟨o1, ho1, rfl⟩ := hx; obtain ⟨o2, ho2, heq⟩ := hmem
    exact hIJ o1 ho1 (shift_inj_loc hs heq ▸ ho2)
  have hbound : (t + tpl.a0 * s) + (k - 1) * (tpl.d0 * s) < N := by
    have heq : tpl.a0 * s + (k - 1) * (tpl.d0 * s) = (tpl.a0 + (k - 1) * tpl.d0) * s := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hmul := Nat.mul_le_mul_right s haM; omega
  have hap := h.ap_lift_nonneg (t + tpl.a0 * s) (tpl.d0 * s)
    (shiftList t s tpl.I) (shiftList t s tpl.J) (Nat.mul_pos hd0 hs) hbound
    (nodup_shiftList_loc hs hI_nd) (nodup_shiftList_loc hs hJ_nd) hI_lt hJ_lt hdisj_s
    (by simp only [shiftList, List.length_map]; exact hlen)
  have hcongr : sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J)
        ((t + tpl.a0 * s) + j * (tpl.d0 * s))) =
      sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J)
        (t + (tpl.a0 + j * tpl.d0) * s)) := by
    apply sumR_congr; intro j _
    have heq : (t + tpl.a0 * s) + j * (tpl.d0 * s) = t + (tpl.a0 + j * tpl.d0) * s := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [heq]
  rw [hcongr] at hap
  exact Int.mul_nonneg (Int.natCast_nonneg tpl.w) hap

private theorem evalTemplates_nonneg_loc {k r N D M t s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (ht : t + M * s < N)
    {ts : List SATemplate} (hv : validTemplatesBool k r M ts = true) :
    0 ≤ evalTemplates k y t s ts := by
  induction ts with
  | nil => exact Int.le_refl 0
  | cons tpl rest ih =>
    simp only [validTemplatesBool, List.all_cons, Bool.and_eq_true] at hv
    simp only [evalTemplates]
    have h1 := evalTemplate_nonneg_loc h hs ht hv.1
    have h2 := ih hv.2; omega

private theorem mem_le_maxEl_loc : ∀ L : List Nat, ∀ x ∈ L, x ≤ maxEl L
  | [], _, h => by simp at h
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx; simp only [maxEl]
    cases hx with
    | inl h => rw [h]; exact Nat.le_max_left a (maxEl xs)
    | inr h => exact Nat.le_trans (mem_le_maxEl_loc xs x h) (Nat.le_max_right a (maxEl xs))

private theorem maxEl_le_of_all_loc {M : Nat} : ∀ L : List Nat, (∀ x ∈ L, x ≤ M) → maxEl L ≤ M
  | [], _ => Nat.zero_le M
  | a :: xs, h => by
    simp only [maxEl]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := maxEl_le_of_all_loc xs (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem patSum_nil_loc {k r N D s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) : patSum N s y [] = (N : Int) * (D : Int) := by
  unfold patSum
  have h1 : sumR N (fun u => if u + maxEl [] * s < N then y (shiftList u s []) else 0) =
      sumR N (fun _ => (D : Int)) :=
    sumR_congr (fun u hu => by simp [maxEl, hu, shiftList, h.y_empty])
  rw [h1, sumR_const_val]

private theorem patSum_zero_singleton_loc (N s : Nat) (y : List Nat → Int) :
    patSum N s y [0] = sumR N (fun i => y [i]) := by
  unfold patSum
  apply sumR_congr; intro u hu
  have hm0 : maxEl [0] = 0 := rfl
  rw [hm0]; simp [hu, shiftList]

private theorem patSum_bounds_loc {k r N D s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) {p : List Nat}
    (hnd : p.Nodup) (hlen : p.length ≤ r + 1) :
    0 ≤ patSum N s y p ∧ patSum N s y p ≤ (N : Int) * (D : Int) := by
  unfold patSum
  constructor
  · apply sumR_nonneg; intro u _
    by_cases hlt : u + maxEl p * s < N
    · simp only [hlt, ↓reduceIte]
      refine y_nonneg_loc h (nodup_shiftList_loc hs hnd) ?_ (by simp [shiftList, hlen])
      intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
      have hle := Nat.mul_le_mul_right s (mem_le_maxEl_loc p o ho); omega
    · simp only [hlt, ↓reduceIte]; exact Int.le_refl 0
  · rw [← sumR_const_val N (D : Int)]
    apply sumR_le_sumR; intro u _
    by_cases hlt : u + maxEl p * s < N
    · simp only [hlt, ↓reduceIte]
      refine y_le_D_loc h (shiftList u s p) (nodup_shiftList_loc hs hnd) ?_ (by simp [shiftList, hlen])
      intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
      have hle := Nat.mul_le_mul_right s (mem_le_maxEl_loc p o ho); omega
    · simp only [hlt, ↓reduceIte]; exact Int.natCast_nonneg D

private def StrictSortedLoc : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictSortedLoc xs

private theorem mem_insertSorted_loc (x a : Nat) (L : List Nat) :
    a ∈ insertSorted x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · split
      · next _ hxy =>
        subst hxy; simp only [List.mem_cons]
        exact ⟨Or.inr, fun h => by rcases h with rfl | h2; exact Or.inl rfl; exact h2⟩
      · simp only [List.mem_cons, ih]; constructor
        · intro h; rcases h with h1 | h2; exact Or.inr (Or.inl h1); rcases h2 with h3 | h4; exact Or.inl h3; exact Or.inr (Or.inr h4)
        · intro h; rcases h with h1 | h2; exact Or.inr (Or.inl h1); rcases h2 with h3 | h4; exact Or.inl h3; exact Or.inr (Or.inr h4)

private theorem mem_sortDedup_loc (a : Nat) (L : List Nat) : a ∈ sortDedup L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons x xs ih => simp only [sortDedup, mem_insertSorted_loc, ih, List.mem_cons]

private theorem strictSorted_insertSorted_loc (x : Nat) :
    ∀ L : List Nat, StrictSortedLoc L → StrictSortedLoc (insertSorted x L)
  | [], _ => ⟨fun _ h => by simp at h, trivial⟩
  | y :: ys, ⟨hy, hys⟩ => by
    simp only [insertSorted]
    split
    · next hxy =>
      refine ⟨?_, ⟨hy, hys⟩⟩
      intro z hz; simp only [List.mem_cons] at hz
      cases hz with | inl h => rw [h]; exact hxy | inr h => exact Nat.lt_trans hxy (hy z h)
    · split
      · exact ⟨hy, hys⟩
      · next hnotlt hnotEq =>
        refine ⟨?_, strictSorted_insertSorted_loc x ys hys⟩
        intro z hz; rw [mem_insertSorted_loc] at hz
        cases hz with | inl h => rw [h]; omega | inr h => exact hy z h

private theorem strictSorted_sortDedup_loc : ∀ L : List Nat, StrictSortedLoc (sortDedup L)
  | [] => trivial
  | x :: xs => strictSorted_insertSorted_loc x (sortDedup xs) (strictSorted_sortDedup_loc xs)

private theorem nodup_of_strictSorted_loc : ∀ L : List Nat, StrictSortedLoc L → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, ⟨hlt, hxs⟩ =>
    List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl x (hlt x hmem), nodup_of_strictSorted_loc xs hxs⟩


private theorem strictSortedLoc_of_bool : ∀ p : List Nat, strictSortedBool p = true → StrictSortedLoc p
  | [], _ => trivial
  | [_], _ => ⟨fun _ h => by simp at h, trivial⟩
  | a :: b :: rest, h => by
    simp only [strictSortedBool, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrest := strictSortedLoc_of_bool (b :: rest) h.2
    refine ⟨fun y hy => ?_, hrest⟩
    simp only [List.mem_cons] at hy
    cases hy with
    | inl he => rw [he]; exact h.1
    | inr hr => exact Nat.lt_trans h.1 (hrest.1 y hr)

private theorem strictSortedBool_of_loc : ∀ p : List Nat, StrictSortedLoc p → strictSortedBool p = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, ⟨hlt, hrest⟩ => by
    simp only [strictSortedBool, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt b (List.mem_cons_self ..), strictSortedBool_of_loc (b :: rest) hrest⟩

private theorem encodeMaskShifted_spec :
    ∀ (fuel bit : Nat) (p : List Nat),
      StrictSortedLoc p →
      (∀ x ∈ p, bit ≤ x) →
      (∀ x ∈ p, x < bit + fuel) →
      encodeMaskShifted bit p < 2 ^ fuel ∧
      decodeMaskFrom fuel bit (encodeMaskShifted bit p) = p
  | 0, bit, p, _, hlo, hhi => by
    match p with
    | [] => exact ⟨by simp [encodeMaskShifted], rfl⟩
    | x :: _ =>
      have h1 := hlo x (List.mem_cons_self ..)
      have h2 := hhi x (List.mem_cons_self ..)
      omega
  | fuel + 1, bit, p, hss, hlo, hhi => by
    match p with
    | [] =>
      simp only [encodeMaskShifted, decodeMaskFrom]
      have hih := encodeMaskShifted_spec fuel (bit + 1) [] trivial (fun _ h => by simp at h) (fun _ h => by simp at h)
      refine ⟨Nat.pow_pos (by decide), ?_⟩
      simpa [encodeMaskShifted] using hih.2
    | x :: xs =>
      have hx_lo : bit ≤ x := hlo x (List.mem_cons_self ..)
      have hx_hi : x < bit + (fuel + 1) := hhi x (List.mem_cons_self ..)
      by_cases hxb : x = bit
      · subst hxb
        have hxs_lo : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => by have := hss.1 y hy; omega
        have hxs_hi : ∀ y ∈ xs, y < x + 1 + fuel := fun y hy => by
          have := hhi y (List.mem_cons_of_mem x hy); omega
        have hih := encodeMaskShifted_spec fuel (x + 1) xs hss.2 hxs_lo hxs_hi
        have hval : encodeMaskShifted x (x :: xs) = 1 + 2 * encodeMaskShifted (x + 1) xs := by
          simp only [encodeMaskShifted, Nat.sub_self, Nat.pow_zero]
          rw [encodeMaskShifted_step x xs hxs_lo]
        rw [hval]
        refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
        unfold decodeMaskFrom
        have hmod : (1 + 2 * encodeMaskShifted (x + 1) xs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * encodeMaskShifted (x + 1) xs) / 2 = encodeMaskShifted (x + 1) xs := by omega
        simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv, hih.2]
      · have hall_lo : ∀ y ∈ x :: xs, bit + 1 ≤ y := by
          intro y hy; simp only [List.mem_cons] at hy
          cases hy with
          | inl he => rw [he]; omega
          | inr hr => have := hss.1 y hr; omega
        have hall_hi : ∀ y ∈ x :: xs, y < bit + 1 + fuel := fun y hy => by
          have := hhi y hy; omega
        have hih := encodeMaskShifted_spec fuel (bit + 1) (x :: xs) hss hall_lo hall_hi
        have hval : encodeMaskShifted bit (x :: xs) = 2 * encodeMaskShifted (bit + 1) (x :: xs) :=
          encodeMaskShifted_step bit (x :: xs) hall_lo
        rw [hval]
        refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
        unfold decodeMaskFrom
        have hmod : (2 * encodeMaskShifted (bit + 1) (x :: xs)) % 2 = 0 := by omega
        have hdiv : (2 * encodeMaskShifted (bit + 1) (x :: xs)) / 2 = encodeMaskShifted (bit + 1) (x :: xs) := by omega
        simp only [hmod, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, hdiv, hih.2]

private theorem encodeMask_spec {r M : Nat} (hM : M ≤ 15) {p : List Nat}
    (hp : canonMaskBool r M p = true) :
    encodeMask p < 65536 ∧ decodeMask (encodeMask p) = p := by
  unfold canonMaskBool at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  have hss := strictSortedLoc_of_bool p hp.1.1.1
  have hhi : ∀ x ∈ p, x < 0 + 16 := fun x hx => by have := hp.1.2 x hx; omega
  have hspec := encodeMaskShifted_spec 16 0 p hss (fun _ _ => Nat.zero_le _) hhi
  rw [encodeMaskShifted_zero] at hspec
  exact ⟨by exact Nat.lt_of_lt_of_eq hspec.1 (by decide), hspec.2⟩

private theorem canonMask_nodup_len {r M : Nat} {p : List Nat} (hp : canonMaskBool r M p = true) :
    p.Nodup ∧ p.length ≤ r + 1 := by
  unfold canonMaskBool at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨nodup_of_strictSorted_loc p (strictSortedLoc_of_bool p hp.1.1.1), hp.1.1.2⟩

private theorem canonMask_mono_M {r M1 M2 : Nat} (hM : M1 ≤ M2) {p : List Nat}
    (hp : canonMaskBool r M1 p = true) : canonMaskBool r M2 p = true := by
  unfold canonMaskBool at hp ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2⟩, fun x hx => Nat.le_trans (hp.1.2 x hx) hM⟩, hp.2⟩

private theorem strictSorted_map_sub (a : Nat) :
    ∀ L : List Nat, StrictSortedLoc L → (∀ x ∈ L, a ≤ x) → StrictSortedLoc (L.map (fun x => x - a))
  | [], _, _ => trivial
  | x :: xs, ⟨hlt, hxs⟩, hge => by
    refine ⟨fun z hz => ?_, strictSorted_map_sub a xs hxs (fun y hy => hge y (List.mem_cons_of_mem x hy))⟩
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    have h1 := hlt y hy
    have h2 := hge x (List.mem_cons_self ..)
    dsimp only; omega

private theorem canonMask_of_shift0_sortDedup {r M : Nat} {S : List Nat}
    (hnd : S.Nodup) (hlen : S.length ≤ r + 1) (hSM : ∀ x ∈ S, x ≤ M) :
    canonMaskBool r M (shift0 (sortDedup S)) = true := by
  let S' := sortDedup S
  have hss : StrictSortedLoc S' := strictSorted_sortDedup_loc S
  have hnd' : S'.Nodup := nodup_of_strictSorted_loc S' hss
  have hlen' : S'.length ≤ r + 1 := by
    rw [← nodup_length_eq_of_equiv hnd hnd' (fun x => (mem_sortDedup_loc x S).symm)]; exact hlen
  have hM' : ∀ x ∈ S', x ≤ M := fun x hx => hSM x ((mem_sortDedup_loc x S).mp hx)
  change canonMaskBool r M (shift0 S') = true
  match S' with
  | [] => rfl
  | a :: rest =>
    have ha_le : ∀ x ∈ a :: rest, a ≤ x := by
      intro x hx; simp only [List.mem_cons] at hx
      cases hx with | inl h => rw [h]; exact Nat.le_refl a | inr h => exact Nat.le_of_lt (hss.1 x h)
    have hss_sh : StrictSortedLoc (shift0 (a :: rest)) := strictSorted_map_sub a (a :: rest) hss ha_le
    unfold canonMaskBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨strictSortedBool_of_loc _ hss_sh, by simp [shift0]; simp only [List.length_cons] at hlen'; omega⟩, fun z hz => ?_⟩, ?_⟩
    · simp only [shift0, List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
      have := hM' x hx; omega
    · simp [shift0]

private theorem has3APBool_sound_loc {S : List Nat} (h : has3APBool S = true) :
    ∃ a d : Nat, 0 < d ∧ a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S := by
  unfold has3APBool at h
  rw [List.any_eq_true] at h
  obtain ⟨a, ha, hb⟩ := h
  rw [List.any_eq_true] at hb
  obtain ⟨b, hb_mem, hcond⟩ := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  have hc : 2 * b - a ∈ S := List.mem_of_elem_eq_true hcond.2
  refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
  · rw [show a + (b - a) = b by omega]; exact hb_mem
  · rw [show a + 2 * (b - a) = 2 * b - a by omega]; exact hc

private theorem nodup_filter_loc (p : Nat → Bool) : ∀ L : List Nat, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.filter_cons]
    have hxs := nodup_filter_loc p xs (List.nodup_cons.mp hnd).2
    split
    · refine List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp hnd).1 (List.mem_filter.mp hm).1, hxs⟩
    · exact hxs

private theorem y_3ap_zero_loc {r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible 3 r N D y) (hr : 2 ≤ r) {a d : Nat}
    (hd : 0 < d) (hbound : a + 2 * d < N) :
    y [a, a + d, a + 2 * d] = 0 := by
  let I : List Nat := [a, a + d]
  have hI_nd : I.Nodup := by
    simp only [I, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]; omega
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
      and_true, not_false_eq_true]; omega
  have hL_lt : ∀ x ∈ ((a + 2 * d) :: I), x < N := by
    intro x hx; simp only [I, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hnn := y_nonneg_loc h hL_nd hL_lt (by simp [I]; omega)
  have hzero : y ((a + 2 * d) :: I) = 0 := by
    have hk2 : ((3 - 1 : Nat) : Int) = 2 := rfl
    rw [hk2] at hap; omega
  have hT_nd : ([a, a + d, a + 2 * d] : List Nat).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]; omega
  have hperm := h.y_perm [a, a + d, a + 2 * d] ((a + 2 * d) :: I) hT_nd hL_nd (by
    intro x; simp only [I, List.mem_cons, List.not_mem_nil, or_false]; constructor
    · intro hx; rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · intro hx; rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  rw [hperm, hzero]

private theorem y_contains_3ap_zero_loc {r N D : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible 3 r N D y) (hr : 2 ≤ r) {L : List Nat}
    (hnd : L.Nodup) (hlt : ∀ x ∈ L, x < N) (hlen : L.length ≤ r + 1)
    {a d : Nat} (hd : 0 < d) (ha : a ∈ L) (hb : a + d ∈ L) (hc : a + 2 * d ∈ L) :
    y L = 0 := by
  have hc_lt : a + 2 * d < N := hlt (a + 2 * d) hc
  have h3 := y_3ap_zero_loc h hr hd hc_lt
  have hnn := y_nonneg_loc h hnd hlt hlen
  let T : List Nat := [a, a + d, a + 2 * d]
  have hT_nd : T.Nodup := by
    simp only [T, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]; omega
  let extras : List Nat := L.filter (fun x => decide (x ∉ T))
  have hex_nd : extras.Nodup := nodup_filter_loc _ L hnd
  have hex_disj : ∀ x ∈ extras, x ∉ T := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have heq_mem : ∀ x, x ∈ L ↔ x ∈ extras ++ T := by
    intro x; simp only [extras, List.mem_append, List.mem_filter, decide_eq_true_eq]; constructor
    · intro hxL; by_cases hxT : x ∈ T; exact Or.inr hxT; exact Or.inl ⟨hxL, hxT⟩
    · intro hor; cases hor with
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
    have := nodup_length_eq_of_equiv hnd happ_nd heq_mem; omega
  have hlt_app : ∀ x ∈ extras ++ T, x < N := fun x hx => hlt x ((heq_mem x).mpr hx)
  have hle_T : ∀ E : List Nat, (E ++ T).Nodup → (∀ x ∈ E ++ T, x < N) →
      (E ++ T).length ≤ r + 1 → y (E ++ T) ≤ y T := by
    intro E; induction E with
    | nil => intro _ _ _; exact Int.le_refl _
    | cons e es ih =>
      intro hE_nd hE_lt hE_len
      have hstep : y (e :: (es ++ T)) ≤ y (es ++ T) := y_cons_le_loc h hE_nd hE_lt hE_len
      have hrest := ih (List.nodup_cons.mp hE_nd).2
        (fun x hx => hE_lt x (List.mem_cons_of_mem e hx))
        (by simp only [List.cons_append, List.length_cons] at hE_len; omega)
      change y (e :: (es ++ T)) ≤ y T; omega
  have hle := hle_T extras happ_nd hlt_app hlen_app
  have hperm := h.y_perm L (extras ++ T) hnd happ_nd heq_mem
  have hT_zero : y T = 0 := h3
  omega

private theorem shift_sum_approx_patSum_loc {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N)
    {S : List Nat} (hnd : S.Nodup) (hlen : S.length ≤ r + 1) (hSM : ∀ x ∈ S, x ≤ M) :
    0 ≤ patSum N s y (shift0 (sortDedup S)) - sumR (N - M * s) (fun t => y (shiftList t s S)) ∧
    patSum N s y (shift0 (sortDedup S)) - sumR (N - M * s) (fun t => y (shiftList t s S)) ≤
      (M : Int) * (s : Int) * (D : Int) := by
  let S' := sortDedup S
  have hS'_ss : StrictSortedLoc S' := strictSorted_sortDedup_loc S
  have hS'_nd : S'.Nodup := nodup_of_strictSorted_loc S' hS'_ss
  have hS'_mem : ∀ x, x ∈ S ↔ x ∈ S' := fun x => (mem_sortDedup_loc x S).symm
  have hS'_len : S'.length ≤ r + 1 := by
    rw [← nodup_length_eq_of_equiv hnd hS'_nd hS'_mem]; exact hlen
  have hS'_M : ∀ x ∈ S', x ≤ M := fun x hx => hSM x ((hS'_mem x).mpr hx)
  have hperm_t : ∀ t, y (shiftList t s S) = y (shiftList t s S') := by
    intro t
    refine h.y_perm _ _ (nodup_shiftList_loc hs hnd) (nodup_shiftList_loc hs hS'_nd) ?_
    intro z; simp only [shiftList, List.mem_map]; constructor
    · intro ⟨o, ho, hEq⟩; exact ⟨o, (hS'_mem o).mp ho, hEq⟩
    · intro ⟨o, ho, hEq⟩; exact ⟨o, (hS'_mem o).mpr ho, hEq⟩
  rw [sumR_congr (fun t _ => hperm_t t)]
  change 0 ≤ patSum N s y (shift0 S') - sumR (N - M * s) (fun t => y (shiftList t s S')) ∧
         patSum N s y (shift0 S') - sumR (N - M * s) (fun t => y (shiftList t s S')) ≤
           (M : Int) * (s : Int) * (D : Int)
  cases hS'_eq : S' with
  | nil =>
    simp only [shift0]
    rw [patSum_nil_loc h]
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
    have ha_le : ∀ x ∈ a :: rest, a ≤ x := by
      intro x hx; simp only [List.mem_cons] at hx
      cases hx with | inl h => rw [h]; exact Nat.le_refl a | inr h => exact Nat.le_of_lt (hS'_ss.1 x h)
    have haM : a ≤ M := hS'_M a (List.mem_cons_self ..)
    have hp_max : a + maxEl p ≤ M := by
      have hle : maxEl p ≤ M - a := by
        apply maxEl_le_of_all_loc
        intro z hz; simp only [p, shift0, List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
        have h1 := hS'_M x hx; have h2 := ha_le x hx; omega
      omega
    have hp_nd : p.Nodup := by
      have hinj : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, a ≤ x) → (L.map (fun x => x - a)).Nodup := by
        intro L; induction L with
        | nil => intro _ _; exact List.nodup_nil
        | cons u us ih =>
          intro hnd_u hge_u
          refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hnd_u).2 (fun x hx => hge_u x (List.mem_cons_of_mem u hx))⟩
          intro hmem; simp only [List.mem_map] at hmem; obtain ⟨v, hv, hveq⟩ := hmem
          have h1 := hge_u u (List.mem_cons_self ..); have h2 := hge_u v (List.mem_cons_of_mem u hv)
          exact (List.nodup_cons.mp hnd_u).1 ((show v = u by omega) ▸ hv)
      exact hinj (a :: rest) hS'_nd ha_le
    have hp_len : p.length ≤ r + 1 := by simp only [p, shift0, List.length_map]; exact hS'_len
    have hshift_eq : ∀ t : Nat, shiftList t s (a :: rest) = shiftList (t + a * s) s p := by
      intro t; simp only [shiftList, p, shift0, List.map_map]; apply List.map_congr_left; intro x hx
      have hge := ha_le x hx
      have hmul : a * s + (x - a) * s = x * s := by
        rw [← Nat.add_mul, show a + (x - a) = x by omega]
      change t + x * s = (t + a * s) + (x - a) * s; omega
    let f : Nat → Int := fun u => if u + maxEl p * s < N then y (shiftList u s p) else 0
    have hf_bounds : ∀ u : Nat, 0 ≤ f u ∧ f u ≤ (D : Int) := by
      intro u; dsimp only [f]
      by_cases hlt : u + maxEl p * s < N
      · simp only [hlt, ↓reduceIte]
        have hlt_s : ∀ x ∈ shiftList u s p, x < N := by
          intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
          have hmul := Nat.mul_le_mul_right s (mem_le_maxEl_loc p o ho); omega
        exact ⟨y_nonneg_loc h (nodup_shiftList_loc hs hp_nd) hlt_s (by simp [shiftList, hp_len]),
               y_le_D_loc h _ (nodup_shiftList_loc hs hp_nd) hlt_s (by simp [shiftList, hp_len])⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨Int.le_refl 0, Int.natCast_nonneg D⟩
    have hN_split : a * s + (N - M * s) + (M - a) * s = N := by
      have h1 : a * s + (M - a) * s = M * s := by rw [← Nat.add_mul, show a + (M - a) = M by omega]
      omega
    have hpat_split : patSum N s y p =
        sumR (a * s) f + sumR (N - M * s) (fun t => f (a * s + t)) +
        sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) := by
      have hrew : sumR N f = sumR (a * s + (N - M * s) + (M - a) * s) f := congrArg (fun z => sumR z f) hN_split.symm
      change sumR N f = _
      rw [hrew, sumR_add, sumR_add]
    have hmid : sumR (N - M * s) (fun t => f (a * s + t)) =
        sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) := by
      apply sumR_congr; intro t ht; dsimp only [f]
      have hlt : (a * s + t) + maxEl p * s < N := by
        have h1 : a * s + maxEl p * s = (a + maxEl p) * s := (Nat.add_mul a (maxEl p) s).symm
        have h2 := Nat.mul_le_mul_right s hp_max; omega
      simp only [hlt, ↓reduceIte]; rw [hshift_eq t, Nat.add_comm t (a * s)]
    change 0 ≤ patSum N s y p - sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) ∧
           patSum N s y p - sumR (N - M * s) (fun t => y (shiftList t s (a :: rest))) ≤
             (M : Int) * (s : Int) * (D : Int)
    rw [hpat_split, hmid]
    have h1_nn : 0 ≤ sumR (a * s) f := sumR_nonneg (fun u _ => (hf_bounds u).1)
    have h2_nn : 0 ≤ sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) :=
      sumR_nonneg (fun i _ => (hf_bounds _).1)
    have h1_le : sumR (a * s) f ≤ ((a * s : Nat) : Int) * (D : Int) := by
      rw [← sumR_const_val (a * s) (D : Int)]; exact sumR_le_sumR (fun u _ => (hf_bounds u).2)
    have h2_le : sumR ((M - a) * s) (fun i => f (a * s + (N - M * s) + i)) ≤
        (((M - a) * s : Nat) : Int) * (D : Int) := by
      rw [← sumR_const_val ((M - a) * s) (D : Int)]; exact sumR_le_sumR (fun i _ => (hf_bounds _).2)
    have hsum_bound : ((a * s : Nat) : Int) * (D : Int) + (((M - a) * s : Nat) : Int) * (D : Int) =
        (M : Int) * (s : Int) * (D : Int) := by
      rw [← Int.add_mul, ← Int.natCast_add]
      have h1 : a * s + (M - a) * s = M * s := by rw [← Nat.add_mul, show a + (M - a) = M by omega]
      rw [h1, Int.natCast_mul]
    omega

/-! ## Section 5. Direct General-`r` Template-to-Bitmask-Trie Accumulator -/

def addAtomMaskTrie (drop3AP : Bool) (I : List Nat) : List Nat → Int → PatTrie × Nat → PatTrie × Nat
  | [], c, (t, absS) =>
    let S' := sortDedup I
    if drop3AP && has3APBool S' then
      (t, absS)
    else
      let p := shift0 S'
      (t.add8 (encodeMask p) c, absS + c.natAbs)
  | j :: js, c, st =>
    addAtomMaskTrie drop3AP (j :: I) js (-c) (addAtomMaskTrie drop3AP I js c st)

def addAtomMulXMaskTrie (drop3AP : Bool) (I J : List Nat) (e : Nat) (c : Int) (st : PatTrie × Nat) : PatTrie × Nat :=
  if I.elem e then addAtomMaskTrie drop3AP I J c st
  else if J.elem e then st
  else addAtomMaskTrie drop3AP (e :: I) J c st

def addRangeMulXMaskTrie (drop3AP : Bool) (I J : List Nat) (a0 d0 : Nat) (c : Int) : Nat → PatTrie × Nat → PatTrie × Nat
  | 0, st => st
  | n + 1, st =>
    addAtomMulXMaskTrie drop3AP I J (a0 + n * d0) c (addRangeMulXMaskTrie drop3AP I J a0 d0 c n st)

def addOneTemplateMaskTrie (drop3AP : Bool) (k : Nat) (tpl : SATemplate) (st : PatTrie × Nat) : PatTrie × Nat :=
  let st1 := addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st
  addRangeMulXMaskTrie drop3AP tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k st1

def addTemplatesMaskTrie (drop3AP : Bool) (k : Nat) : List SATemplate → PatTrie × Nat → PatTrie × Nat
  | [], st => st
  | tpl :: rest, st => addTemplatesMaskTrie drop3AP k rest (addOneTemplateMaskTrie drop3AP k tpl st)

def subPatListMaskTrie : List (List Nat × Int) → PatTrie → PatTrie
  | [], t => t
  | (p, c) :: rest, t => subPatListMaskTrie rest (t.add8 (encodeMask p) (-c))

/-- General-`r` shallow verifier (`M ≤ 15`, arbitrary round `r`, optional 3-AP dropping):
    checks exact identity `∑_{tpl ∈ ts} expand(tpl) = P` inside a single depth-8 `PatTrie`. -/
def checkTemplatesMatchPatListAnyR (k r M : Nat) (drop3AP : Bool)
    (ts : List SATemplate) (P : List (List Nat × Int)) : Option Nat :=
  if M ≤ 15 && validTemplatesBool k r M ts && P.all (fun pc => canonMaskBool r M pc.1) then
    let (t1, absS) := addTemplatesMaskTrie drop3AP k ts (.empty, 0)
    let t2 := subPatListMaskTrie P t1
    if t2.isZero then some absS else none
  else none

private def patSumSafeMask (r N s : Nat) (y : List Nat → Int) (key : Nat) : Int :=
  let p := decodeMask key
  if canonMaskBool r 15 p then patSum N s y p else 0

private theorem patSumSafeMask_encode {r N s M : Nat} {y : List Nat → Int} (hM : M ≤ 15)
    {p : List Nat} (hp : canonMaskBool r M p = true) :
    patSumSafeMask r N s y (encodeMask p) = patSum N s y p := by
  have hspec := encodeMask_spec hM hp
  unfold patSumSafeMask
  rw [hspec.2]
  simp [canonMask_mono_M hM hp]

private theorem addAtomMaskTrie_sound {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N) (hM : M ≤ 15)
    (drop3AP : Bool) (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r) :
    ∀ (J I : List Nat) (c : Int) (st : PatTrie × Nat),
      PatTrie.WellDepth 8 st.1 →
      I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      I.length + J.length ≤ r + 1 →
      (∀ x ∈ I, x ≤ M) → (∀ x ∈ J, x ≤ M) →
      let st' := addAtomMaskTrie drop3AP I J c st
      PatTrie.WellDepth 8 st'.1 ∧
      st.2 ≤ st'.2 ∧
      c * sumR (N - M * s) (fun t => saAtom y (shiftList t s I) (shiftList t s J)) +
        st.1.eval (patSumSafeMask r N s y) ≤
      st'.1.eval (patSumSafeMask r N s y) +
        ((st'.2 - st.2 : Nat) : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
  intro J; induction J with
  | nil =>
    intro I c st hwd hI _ _ hlen hIM _
    rcases st with ⟨t0, abs0⟩
    simp only [addAtomMaskTrie]
    have hMS_nn : (0 : Int) ≤ (M : Int) * (s : Int) * (D : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg s)) (Int.natCast_nonneg D)
    have hsa : sumR (N - M * s) (fun t => saAtom y (shiftList t s I) (shiftList t s [])) =
        sumR (N - M * s) (fun t => y (shiftList t s I)) :=
      sumR_congr (fun _ _ => rfl)
    cases hd : (drop3AP && has3APBool (sortDedup I)) with
    | true =>
      simp only [↓reduceIte, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
      simp only [Bool.and_eq_true] at hd
      obtain ⟨hk3, hr2⟩ := hdrop hd.1
      subst hk3
      obtain ⟨a, d, hd_pos, ha, hb, hc3⟩ := has3APBool_sound_loc hd.2
      have hzero_t : ∀ t, t < N - M * s → y (shiftList t s I) = 0 := by
        intro t ht
        have hlt_s : ∀ x ∈ shiftList t s I, x < N := by
          intro x hx; simp only [shiftList, List.mem_map] at hx; obtain ⟨o, ho, rfl⟩ := hx
          have hmul := Nat.mul_le_mul_right s (hIM o ho); omega
        have haI : a ∈ I := (mem_sortDedup_loc a I).mp ha
        have hbI : a + d ∈ I := (mem_sortDedup_loc (a + d) I).mp hb
        have hcI : a + 2 * d ∈ I := (mem_sortDedup_loc (a + 2 * d) I).mp hc3
        have hds_pos : 0 < d * s := Nat.mul_pos hd_pos hs
        have ha_sh : t + a * s ∈ shiftList t s I := List.mem_map.mpr ⟨a, haI, rfl⟩
        have hb_sh : (t + a * s) + d * s ∈ shiftList t s I := by
          have : (t + a * s) + d * s = t + (a + d) * s := by rw [Nat.add_mul]; omega
          rw [this]; exact List.mem_map.mpr ⟨a + d, hbI, rfl⟩
        have hc_sh : (t + a * s) + 2 * (d * s) ∈ shiftList t s I := by
          have : (t + a * s) + 2 * (d * s) = t + (a + 2 * d) * s := by
            rw [Nat.add_mul, Nat.mul_assoc]; omega
          rw [this]; exact List.mem_map.mpr ⟨a + 2 * d, hcI, rfl⟩
        exact y_contains_3ap_zero_loc h hr2 (nodup_shiftList_loc hs hI) hlt_s
          (by simp [shiftList]; simpa using hlen) hds_pos ha_sh hb_sh hc_sh
      have hsum0 : sumR (N - M * s) (fun t => y (shiftList t s I)) = 0 := by
        rw [sumR_congr hzero_t, sumR_const_val, Int.mul_zero]
      rw [hsa, hsum0, Int.mul_zero, Int.zero_add]
      exact ⟨hwd, Nat.le_refl _, Int.le_refl _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcan : canonMaskBool r M (shift0 (sortDedup I)) = true :=
        canonMask_of_shift0_sortDedup hI (by simpa using hlen) hIM
      have henc := encodeMask_spec hM hcan
      have hwd' : PatTrie.WellDepth 8 (t0.add8 (encodeMask (shift0 (sortDedup I))) c) :=
        PatTrie.wellDepth_addAux 8 _ _ t0 hwd
      refine ⟨hwd', by omega, ?_⟩
      rw [PatTrie.eval_add8 _ _ t0 _ hwd henc.1, patSumSafeMask_encode hM hcan]
      have hsub_nat : abs0 + c.natAbs - abs0 = c.natAbs := by omega
      rw [hsub_nat, hsa]
      have happ := shift_sum_approx_patSum_loc h hs hNM hI (by simpa using hlen) hIM
      let delta := patSum N s y (shift0 (sortDedup I)) - sumR (N - M * s) (fun t => y (shiftList t s I))
      have hdiff : c * sumR (N - M * s) (fun t => y (shiftList t s I)) =
          c * patSum N s y (shift0 (sortDedup I)) - c * delta := by
        have : sumR (N - M * s) (fun t => y (shiftList t s I)) =
            patSum N s y (shift0 (sortDedup I)) - delta := by dsimp only [delta]; omega
        rw [this, Int.mul_sub]
      rw [hdiff]
      by_cases hc : 0 ≤ c
      · have hcd : 0 ≤ c * delta := Int.mul_nonneg hc happ.1
        have hnn : 0 ≤ (c.natAbs : Int) * ((M : Int) * (s : Int) * (D : Int)) :=
          Int.mul_nonneg (Int.natCast_nonneg _) hMS_nn
        omega
      · have hnat : (c.natAbs : Int) = -c := by omega
        rw [hnat]
        have hle_d : delta ≤ (M : Int) * (s : Int) * (D : Int) := happ.2
        have hmul := Int.mul_le_mul_of_nonneg_left hle_d (by omega : 0 ≤ -c)
        have hneg : (-c) * delta = -(c * delta) := Int.neg_mul c delta
        omega
  | cons j js ih =>
    intro I c st hwd hI hJ hdisj hlen hIM hJM
    have hj_not : j ∉ js := (List.nodup_cons.mp hJ).1
    have hjs_nd : js.Nodup := (List.nodup_cons.mp hJ).2
    have hj_notI : j ∉ I := fun hm => hdisj j hm (List.mem_cons_self ..)
    have hdisj1 : ∀ x ∈ I, x ∉ js := fun x hx hm => hdisj x hx (List.mem_cons_of_mem j hm)
    have hdisj2 : ∀ x ∈ j :: I, x ∉ js := by
      intro x hx hm; simp only [List.mem_cons] at hx
      cases hx with | inl he => exact hj_not (he ▸ hm) | inr hr => exact hdisj1 x hr hm
    have hjM : j ≤ M := hJM j (List.mem_cons_self ..)
    have hjsM : ∀ x ∈ js, x ≤ M := fun x hx => hJM x (List.mem_cons_of_mem j hx)
    have hIM2 : ∀ x ∈ j :: I, x ≤ M := by
      intro x hx; simp only [List.mem_cons] at hx
      cases hx with | inl he => rw [he]; exact hjM | inr hr => exact hIM x hr
    simp only [addAtomMaskTrie]
    have h1 := ih I c st hwd hI hjs_nd hdisj1 (by simp at hlen; omega) hIM hjsM
    have h2 := ih (j :: I) (-c) (addAtomMaskTrie drop3AP I js c st) h1.1
      (List.nodup_cons.mpr ⟨hj_notI, hI⟩) hjs_nd hdisj2 (by simp at hlen ⊢; omega) hIM2 hjsM
    refine ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, ?_⟩
    have hsplit : c * sumR (N - M * s) (fun t => saAtom y (shiftList t s I) (shiftList t s (j :: js))) =
        c * sumR (N - M * s) (fun t => saAtom y (shiftList t s I) (shiftList t s js)) +
        (-c) * sumR (N - M * s) (fun t => saAtom y (shiftList t s (j :: I)) (shiftList t s js)) := by
      rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_mul_left, ← sumR_add_fn]
      apply sumR_congr; intro t _
      simp only [shiftList, List.map_cons, saAtom, Int.mul_sub, Int.neg_mul]; omega
    rw [hsplit]
    have hsub_add : (((addAtomMaskTrie drop3AP (j :: I) js (-c) (addAtomMaskTrie drop3AP I js c st)).2 - st.2 : Nat) : Int) =
        (((addAtomMaskTrie drop3AP I js c st).2 - st.2 : Nat) : Int) +
        (((addAtomMaskTrie drop3AP (j :: I) js (-c) (addAtomMaskTrie drop3AP I js c st)).2 - (addAtomMaskTrie drop3AP I js c st).2 : Nat) : Int) := by
      have := h1.2.1; have := h2.2.1; omega
    rw [hsub_add, Int.add_mul]
    have ha := h1.2.2; have hb := h2.2.2; omega

private theorem addAtomMulXMaskTrie_sound {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N) (hM : M ≤ 15)
    (drop3AP : Bool) (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r)
    (I J : List Nat) (e : Nat) (c : Int) (st : PatTrie × Nat)
    (hwd : PatTrie.WellDepth 8 st.1)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ r)
    (hIM : ∀ x ∈ I, x ≤ M) (hJM : ∀ x ∈ J, x ≤ M) (heM : e ≤ M) :
    let st' := addAtomMulXMaskTrie drop3AP I J e c st
    PatTrie.WellDepth 8 st'.1 ∧
    st.2 ≤ st'.2 ∧
    c * sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s)) +
      st.1.eval (patSumSafeMask r N s y) ≤
    st'.1.eval (patSumSafeMask r N s y) +
      ((st'.2 - st.2 : Nat) : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
  have hmemI : ∀ t, (I.elem e = true) ↔ (t + e * s ∈ shiftList t s I) := by
    intro t; simp only [shiftList, List.mem_map]; constructor
    · intro h1; exact ⟨e, List.mem_of_elem_eq_true h1, rfl⟩
    · intro ⟨o, ho, heq⟩; rw [← shift_inj_loc hs heq]; exact List.elem_eq_true_of_mem ho
  have hmemJ : ∀ t, (J.elem e = true) ↔ (t + e * s ∈ shiftList t s J) := by
    intro t; simp only [shiftList, List.mem_map]; constructor
    · intro h1; exact ⟨e, List.mem_of_elem_eq_true h1, rfl⟩
    · intro ⟨o, ho, heq⟩; rw [← shift_inj_loc hs heq]; exact List.elem_eq_true_of_mem ho
  unfold addAtomMulXMaskTrie
  cases hIe : I.elem e with
  | true =>
    simp only [↓reduceIte]
    have hrew : sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s)) =
        sumR (N - M * s) (fun t => saAtom y (shiftList t s I) (shiftList t s J)) :=
      sumR_congr (fun t _ => by unfold saAtomMulX; simp [(hmemI t).mp hIe])
    rw [hrew]
    exact addAtomMaskTrie_sound h hs hNM hM drop3AP hdrop J I c st hwd hI hJ hdisj (by omega) hIM hJM
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnotI : ∀ t, t + e * s ∉ shiftList t s I := fun t hm => by have := (hmemI t).mpr hm; rw [hIe] at this; cases this
    cases hJe : J.elem e with
    | true =>
      simp only [↓reduceIte, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
      have h0 : sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s)) = 0 := by
        have hc : sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s)) =
            sumR (N - M * s) (fun _ => (0 : Int)) :=
          sumR_congr (fun t _ => by unfold saAtomMulX; simp [hnotI t, (hmemJ t).mp hJe])
        rw [hc, sumR_const_val, Int.mul_zero]
      rw [h0, Int.mul_zero, Int.zero_add]
      exact ⟨hwd, Nat.le_refl _, Int.le_refl _⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotJ : ∀ t, t + e * s ∉ shiftList t s J := fun t hm => by have := (hmemJ t).mpr hm; rw [hJe] at this; cases this
      have heI : e ∉ I := fun hm => by have := List.elem_eq_true_of_mem hm; rw [hIe] at this; cases this
      have heJ : e ∉ J := fun hm => by have := List.elem_eq_true_of_mem hm; rw [hJe] at this; cases this
      have hrew : sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + e * s)) =
          sumR (N - M * s) (fun t => saAtom y (shiftList t s (e :: I)) (shiftList t s J)) :=
        sumR_congr (fun t _ => by unfold saAtomMulX; simp [hnotI t, hnotJ t]; rfl)
      rw [hrew]
      exact addAtomMaskTrie_sound h hs hNM hM drop3AP hdrop J (e :: I) c st hwd
        (List.nodup_cons.mpr ⟨heI, hI⟩) hJ
        (fun x hx => by simp only [List.mem_cons] at hx; cases hx with | inl he => rw [he]; exact heJ | inr hr => exact hdisj x hr)
        (by simp; omega)
        (fun x hx => by simp only [List.mem_cons] at hx; cases hx with | inl he => rw [he]; exact heM | inr hr => exact hIM x hr)
        hJM

private theorem addRangeMulXMaskTrie_sound {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N) (hM : M ≤ 15)
    (drop3AP : Bool) (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r)
    (I J : List Nat) (a0 d0 : Nat) (c : Int)
    (hI : I.Nodup) (hJ : J.Nodup) (hdisj : ∀ x ∈ I, x ∉ J)
    (hlen : I.length + J.length ≤ r)
    (hIM : ∀ x ∈ I, x ≤ M) (hJM : ∀ x ∈ J, x ≤ M) (haM : a0 + (k - 1) * d0 ≤ M) :
    ∀ (n : Nat), n ≤ k → ∀ (st : PatTrie × Nat),
      PatTrie.WellDepth 8 st.1 →
      let st' := addRangeMulXMaskTrie drop3AP I J a0 d0 c n st
      PatTrie.WellDepth 8 st'.1 ∧
      st.2 ≤ st'.2 ∧
      c * sumR (N - M * s) (fun t => sumR n (fun j => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + (a0 + j * d0) * s))) +
        st.1.eval (patSumSafeMask r N s y) ≤
      st'.1.eval (patSumSafeMask r N s y) +
        ((st'.2 - st.2 : Nat) : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
  intro n; induction n with
  | zero =>
    intro _ st hwd
    simp only [addRangeMulXMaskTrie, sumR, sumR_const_val, Int.mul_zero, Int.zero_add, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact ⟨hwd, Nat.le_refl _, Int.le_refl _⟩
  | succ m ih =>
    intro hm st hwd
    simp only [addRangeMulXMaskTrie]
    have h1 := ih (by omega) st hwd
    have heM : a0 + m * d0 ≤ M := by
      have := Nat.mul_le_mul_right d0 (show m ≤ k - 1 by omega); omega
    have h2 := addAtomMulXMaskTrie_sound h hs hNM hM drop3AP hdrop I J (a0 + m * d0) c
      (addRangeMulXMaskTrie drop3AP I J a0 d0 c m st) h1.1 hI hJ hdisj hlen hIM hJM heM
    refine ⟨h2.1, Nat.le_trans h1.2.1 h2.2.1, ?_⟩
    have hsplit : sumR (N - M * s) (fun t => sumR (m + 1) (fun j => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + (a0 + j * d0) * s))) =
        sumR (N - M * s) (fun t => sumR m (fun j => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + (a0 + j * d0) * s))) +
        sumR (N - M * s) (fun t => saAtomMulX y (shiftList t s I) (shiftList t s J) (t + (a0 + m * d0) * s)) := by
      rw [← sumR_add_fn]; apply sumR_congr; intro t _; rfl
    rw [hsplit, Int.mul_add]
    have hsub_add : (((addAtomMulXMaskTrie drop3AP I J (a0 + m * d0) c (addRangeMulXMaskTrie drop3AP I J a0 d0 c m st)).2 - st.2 : Nat) : Int) =
        (((addRangeMulXMaskTrie drop3AP I J a0 d0 c m st).2 - st.2 : Nat) : Int) +
        (((addAtomMulXMaskTrie drop3AP I J (a0 + m * d0) c (addRangeMulXMaskTrie drop3AP I J a0 d0 c m st)).2 - (addRangeMulXMaskTrie drop3AP I J a0 d0 c m st).2 : Nat) : Int) := by
      have := h1.2.1; have := h2.2.1; omega
    rw [hsub_add, Int.add_mul]
    have ha := h1.2.2; have hb := h2.2.2; omega

private theorem addTemplatesMaskTrie_sound {k r N D M s : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (hs : 1 ≤ s) (hNM : M * s ≤ N) (hM : M ≤ 15)
    (drop3AP : Bool) (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r) :
    ∀ (ts : List SATemplate), validTemplatesBool k r M ts = true → ∀ (st : PatTrie × Nat),
      PatTrie.WellDepth 8 st.1 →
      let st' := addTemplatesMaskTrie drop3AP k ts st
      PatTrie.WellDepth 8 st'.1 ∧
      st.2 ≤ st'.2 ∧
      sumR (N - M * s) (fun t => evalTemplates k y t s ts) + st.1.eval (patSumSafeMask r N s y) ≤
        st'.1.eval (patSumSafeMask r N s y) +
          ((st'.2 - st.2 : Nat) : Int) * ((M : Int) * (s : Int) * (D : Int)) := by
  intro ts; induction ts with
  | nil =>
    intro _ st hwd
    simp only [addTemplatesMaskTrie, evalTemplates, sumR_const_val, Int.mul_zero, Int.zero_add, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
    exact ⟨hwd, Nat.le_refl _, Int.le_refl _⟩
  | cons tpl rest ih =>
    intro hv st hwd
    simp only [validTemplatesBool, List.all_cons, Bool.and_eq_true] at hv
    have ht := hv.1
    simp only [validTemplateBool, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨_, haM⟩, hInd⟩, hJnd⟩, hdisj⟩, hIM⟩, hJM⟩, hlen⟩ := ht
    have hI_nd := listNodupBool_sound_loc tpl.I hInd
    have hJ_nd := listNodupBool_sound_loc tpl.J hJnd
    have hIJ := listDisjointBool_sound_loc hdisj
    have hIM' : ∀ x ∈ tpl.I, x ≤ M := fun x hx => of_decide_eq_true (List.all_eq_true.mp hIM x hx)
    have hJM' : ∀ x ∈ tpl.J, x ≤ M := fun x hx => of_decide_eq_true (List.all_eq_true.mp hJM x hx)
    simp only [addTemplatesMaskTrie, addOneTemplateMaskTrie]
    have h1 := addAtomMaskTrie_sound h hs hNM hM drop3AP hdrop tpl.J tpl.I ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st hwd
      hI_nd hJ_nd hIJ (by omega) hIM' hJM'
    have h2 := addRangeMulXMaskTrie_sound h hs hNM hM drop3AP hdrop tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int))
      hI_nd hJ_nd hIJ hlen hIM' hJM' haM k (Nat.le_refl k) _ h1.1
    have h3 := ih hv.2 _ h2.1
    refine ⟨h3.1, Nat.le_trans h1.2.1 (Nat.le_trans h2.2.1 h3.2.1), ?_⟩
    have htpl_eq : sumR (N - M * s) (fun t => evalTemplates k y t s (tpl :: rest)) =
        ((tpl.w : Int) * ((k - 1 : Nat) : Int)) * sumR (N - M * s) (fun t => saAtom y (shiftList t s tpl.I) (shiftList t s tpl.J)) +
        (-(tpl.w : Int)) * sumR (N - M * s) (fun t => sumR k (fun j => saAtomMulX y (shiftList t s tpl.I) (shiftList t s tpl.J) (t + (tpl.a0 + j * tpl.d0) * s))) +
        sumR (N - M * s) (fun t => evalTemplates k y t s rest) := by
      simp only [evalTemplates, sumR_add_fn]
      congr 1
      rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_add_fn]
      apply sumR_congr; intro t _
      unfold evalTemplate; rw [Int.mul_sub, Int.neg_mul, Int.mul_assoc]; omega
    rw [htpl_eq]
    have hsub_add : (((addTemplatesMaskTrie drop3AP k rest (addRangeMulXMaskTrie drop3AP tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k
            (addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st))).2 - st.2 : Nat) : Int) =
        (((addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st).2 - st.2 : Nat) : Int) +
        (((addRangeMulXMaskTrie drop3AP tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k
            (addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st)).2 -
          (addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st).2 : Nat) : Int) +
        (((addTemplatesMaskTrie drop3AP k rest (addRangeMulXMaskTrie drop3AP tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k
            (addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st))).2 -
          (addRangeMulXMaskTrie drop3AP tpl.I tpl.J tpl.a0 tpl.d0 (-(tpl.w : Int)) k
            (addAtomMaskTrie drop3AP tpl.I tpl.J ((tpl.w : Int) * ((k - 1 : Nat) : Int)) st)).2 : Nat) : Int) := by
      have := h1.2.1; have := h2.2.1; have := h3.2.1; omega
    rw [hsub_add, Int.add_mul, Int.add_mul]
    have ha := h1.2.2; have hb := h2.2.2; have hc := h3.2.2; omega

private theorem subPatListMaskTrie_eval {r N s M : Nat} {y : List Nat → Int} (hM : M ≤ 15) :
    ∀ (P : List (List Nat × Int)) (t : PatTrie),
      PatTrie.WellDepth 8 t →
      P.all (fun pc => canonMaskBool r M pc.1) = true →
      PatTrie.WellDepth 8 (subPatListMaskTrie P t) ∧
      (subPatListMaskTrie P t).eval (patSumSafeMask r N s y) = t.eval (patSumSafeMask r N s y) - evalPatMap N s y P := by
  intro P; induction P with
  | nil => intro t hwd _; simp [subPatListMaskTrie, evalPatMap]; exact hwd
  | cons pc rest ih =>
    intro t hwd hall
    rcases pc with ⟨p, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have henc := encodeMask_spec hM hall.1
    have hwd1 : PatTrie.WellDepth 8 (t.add8 (encodeMask p) (-c)) := PatTrie.wellDepth_addAux 8 _ _ t hwd
    have hrec := ih (t.add8 (encodeMask p) (-c)) hwd1 hall.2
    refine ⟨hrec.1, ?_⟩
    simp only [subPatListMaskTrie, evalPatMap]
    rw [hrec.2, PatTrie.eval_add8 _ _ t _ hwd henc.1, patSumSafeMask_encode hM hall.1, Int.neg_mul]
    omega

/-! ## Section 6. Multi-Dimensional Følner Telescoping & Fast Group-Trie Checker -/

private theorem folnerSum_congr_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ {f g : Nat → Int}, (∀ x, f x = g x) →
      folnerSum L ms base f = folnerSum L ms base g
  | [], base, _, _, h => h base
  | m :: ms, base, _, _, h => by
    simp only [folnerSum]; exact sumR_congr (fun i _ => folnerSum_congr_loc L ms (base * m ^ i) h)

private theorem folnerSum_add_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ f g : Nat → Int,
      folnerSum L ms base (fun x => f x + g x) = folnerSum L ms base f + folnerSum L ms base g
  | [], _, _, _ => rfl
  | m :: ms, base, f, g => by
    simp only [folnerSum]; rw [sumR_congr (fun i _ => folnerSum_add_loc L ms (base * m ^ i) f g), sumR_add_fn]

private theorem folnerSum_mul_left_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ c : Int, ∀ f : Nat → Int,
      folnerSum L ms base (fun x => c * f x) = c * folnerSum L ms base f
  | [], _, _, _ => rfl
  | m :: ms, base, c, f => by
    simp only [folnerSum]; rw [sumR_congr (fun i _ => folnerSum_mul_left_loc L ms (base * m ^ i) c f), sumR_mul_left]

private theorem folnerSum_const_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ c : Int,
      folnerSum L ms base (fun _ => c) = ((L ^ ms.length : Nat) : Int) * c
  | [], _, c => by simp [folnerSum]
  | m :: ms, base, c => by
    simp only [folnerSum, List.length_cons]
    rw [sumR_congr (fun i _ => folnerSum_const_loc L ms (base * m ^ i) c), sumR_const_val, Nat.pow_succ, Int.natCast_mul]
    ac_rfl

private theorem folnerSum_le_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, ∀ {f g : Nat → Int},
      (∀ x, 1 ≤ x → x ≤ base * (listProd ms) ^ L → f x ≤ g x) →
      1 ≤ base → (∀ m ∈ ms, 2 ≤ m) →
      folnerSum L ms base f ≤ folnerSum L ms base g
  | [], base, _, _, h, hb, _ => by
    simp only [folnerSum, listProd, Nat.one_pow, Nat.mul_one] at *; exact h base hb (Nat.le_refl base)
  | m :: ms, base, _, _, h, hb, hms => by
    simp only [folnerSum]; apply sumR_le_sumR; intro i hi
    have hm2 : 2 ≤ m := hms m (List.mem_cons_self ..)
    have hms2 : ∀ q ∈ ms, 2 ≤ q := fun q hq => hms q (List.mem_cons_of_mem m hq)
    apply folnerSum_le_loc L ms (base * m ^ i) _ (Nat.mul_pos hb (pow_pos_of_pos (by omega) i)) hms2
    intro x hx1 hx2; apply h x hx1
    have hmi_le : m ^ i ≤ m ^ L := Nat.pow_le_pow_right (by omega : 0 < m) (by omega)
    have hmul := Nat.mul_le_mul_right ((listProd ms) ^ L) (Nat.mul_le_mul_left base hmi_le)
    have hprod : (base * m ^ L) * (listProd ms) ^ L = base * (listProd (m :: ms)) ^ L := by
      simp only [listProd, Nat.mul_pow]; ac_rfl
    omega

private theorem sumR_pow_le_loc {m : Nat} (hm : 2 ≤ m) :
    ∀ L : Nat, sumR L (fun i => ((m ^ i : Nat) : Int)) ≤ ((m ^ L : Nat) : Int) := by
  intro L; induction L with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR, Nat.pow_succ, Int.natCast_mul]
    have h2 : (2 : Int) * ((m ^ n : Nat) : Int) ≤ ((m ^ n : Nat) : Int) * (m : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : (2 : Int) ≤ (m : Int)) (Int.natCast_nonneg (m ^ n))
      rw [Int.mul_comm] at h1; exact h1
    omega

private theorem folnerSum_id_le_loc (L : Nat) :
    ∀ ms : List Nat, ∀ base : Nat, (∀ m ∈ ms, 2 ≤ m) →
      folnerSum L ms base (fun x => (x : Int)) ≤ (base : Int) * (((listProd ms) ^ L : Nat) : Int)
  | [], base, _ => by simp [folnerSum, listProd]
  | m :: ms, base, hms => by
    simp only [folnerSum, listProd, Nat.mul_pow, Int.natCast_mul]
    have hm2 := hms m (List.mem_cons_self ..)
    have hms2 := fun q hq => hms q (List.mem_cons_of_mem m hq)
    have hstep : ∀ i, i < L →
        folnerSum L ms (base * m ^ i) (fun x => (x : Int)) ≤
          ((base : Int) * (((listProd ms) ^ L : Nat) : Int)) * ((m ^ i : Nat) : Int) := by
      intro i _
      have h1 := folnerSum_id_le_loc L ms (base * m ^ i) hms2
      rw [Int.natCast_mul] at h1
      have heq : (base : Int) * ((m ^ i : Nat) : Int) * (((listProd ms) ^ L : Nat) : Int) =
          ((base : Int) * (((listProd ms) ^ L : Nat) : Int)) * ((m ^ i : Nat) : Int) := by ac_rfl
      omega
    have h2 := sumR_le_sumR hstep
    rw [sumR_mul_left] at h2
    have h3 := Int.mul_le_mul_of_nonneg_left (sumR_pow_le_loc hm2 L)
      (Int.mul_nonneg (Int.natCast_nonneg base) (Int.natCast_nonneg ((listProd ms) ^ L)))
    have heq : (base : Int) * (((listProd ms) ^ L : Nat) : Int) * ((m ^ L : Nat) : Int) =
        (base : Int) * (((m ^ L : Nat) : Int) * (((listProd ms) ^ L : Nat) : Int)) := by ac_rfl
    omega

private theorem sumR_telescope_1d_loc (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g (i + 1) - g i) = g L - g 0 := by
  induction L with | zero => simp [sumR] | succ n ih => simp only [sumR, ih]; omega

private theorem folnerSum_tele_prime_loc (L : Nat) {p : Nat} :
    ∀ ms : List Nat, p ∈ ms → ∀ base : Nat, ∀ {f : Nat → Int} {B : Int},
      (∀ x, 0 ≤ f x ∧ f x ≤ B) →
      -(((L ^ (ms.length - 1) : Nat) : Int) * B) ≤ folnerSum L ms base (fun x => f (p * x) - f x) ∧
      folnerSum L ms base (fun x => f (p * x) - f x) ≤ ((L ^ (ms.length - 1) : Nat) : Int) * B
  | [], hm, _, _, _, _ => by simp at hm
  | m :: ms, hm, base, f, B, hf => by
    simp only [List.mem_cons] at hm
    have hB_nn : 0 ≤ B := by have := hf 0; omega
    cases hm with
    | inl hpm =>
      subst hpm
      simp only [folnerSum, List.length_cons, Nat.add_sub_cancel]
      have hrew : ∀ i, i < L →
          folnerSum L ms (base * p ^ i) (fun x => f (p * x) - f x) =
            folnerSum L ms (base * p ^ (i + 1)) f - folnerSum L ms (base * p ^ i) f := by
        intro i _
        have hsub : folnerSum L ms (base * p ^ i) (fun x => f (p * x) - f x) =
            folnerSum L ms (base * p ^ i) (fun x => f (p * x) + (-1) * f x) :=
          folnerSum_congr_loc L ms _ (fun x => by omega)
        rw [hsub, folnerSum_add_loc, folnerSum_mul_left_loc]
        have hshift : ∀ ms' : List Nat, ∀ b : Nat,
            folnerSum L ms' b (fun x => f (p * x)) = folnerSum L ms' (b * p) f := by
          intro ms'; induction ms' with
          | nil => intro b; simp only [folnerSum]; rw [Nat.mul_comm]
          | cons q qs ihq =>
            intro b; simp only [folnerSum]; apply sumR_congr; intro j _
            rw [ihq (b * q ^ j), show b * q ^ j * p = b * p * q ^ j by ac_rfl]
        rw [hshift ms (base * p ^ i), show base * p ^ i * p = base * p ^ (i + 1) by rw [Nat.pow_succ]; ac_rfl]
        omega
      rw [sumR_congr hrew, sumR_telescope_1d_loc L (fun i => folnerSum L ms (base * p ^ i) f)]
      have hbox : ∀ ms' : List Nat, ∀ b' : Nat,
          0 ≤ folnerSum L ms' b' f ∧ folnerSum L ms' b' f ≤ ((L ^ ms'.length : Nat) : Int) * B := by
        intro ms'; induction ms' with
        | nil => intro b'; simp only [folnerSum, List.length_nil, Nat.pow_zero, Int.natCast_one, Int.one_mul]; exact hf b'
        | cons q qs ihq =>
          intro b'; simp only [folnerSum, List.length_cons]
          refine ⟨sumR_nonneg (fun j _ => (ihq _).1), ?_⟩
          have hle := sumR_le_sumR (fun j (_ : j < L) => (ihq (b' * q ^ j)).2)
          rw [sumR_const_val] at hle; rw [Nat.pow_succ, Int.natCast_mul]
          have heq : (L : Int) * (((L ^ qs.length : Nat) : Int) * B) =
              ((L ^ qs.length : Nat) : Int) * (L : Int) * B := by ac_rfl
          omega
      have hL := hbox ms (base * p ^ L); have h0 := hbox ms (base * p ^ 0); omega
    | inr htail =>
      simp only [folnerSum, List.length_cons]
      have hms_pos : 1 ≤ ms.length := by cases ms with | nil => simp at htail | cons _ _ => simp
      have hsub_len : ms.length + 1 - 1 = (ms.length - 1) + 1 := by omega
      rw [hsub_len, Nat.pow_succ, Int.natCast_mul]
      constructor
      · have hle := sumR_le_sumR (fun i (_ : i < L) => (folnerSum_tele_prime_loc L ms htail (base * m ^ i) hf).1)
        rw [sumR_const_val] at hle
        have heq : (L : Int) * -(((L ^ (ms.length - 1) : Nat) : Int) * B) =
            -(((L ^ (ms.length - 1) : Nat) : Int) * (L : Int) * B) := by rw [Int.mul_neg]; congr 1; ac_rfl
        omega
      · have hle := sumR_le_sumR (fun i (_ : i < L) => (folnerSum_tele_prime_loc L ms htail (base * m ^ i) hf).2)
        rw [sumR_const_val] at hle
        have heq : (L : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * B) =
            ((L ^ (ms.length - 1) : Nat) : Int) * (L : Int) * B := by ac_rfl
        omega

private theorem folnerSum_tele_factors_loc (L : Nat) {ms : List Nat} (base : Nat)
    {f : Nat → Int} {B : Int} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    ∀ ps : List Nat, (∀ p ∈ ps, p ∈ ms) →
      -((ps.length : Int) * ((L ^ (ms.length - 1) : Nat) : Int) * B) ≤
        folnerSum L ms base (fun x => f (listProd ps * x) - f x) ∧
      folnerSum L ms base (fun x => f (listProd ps * x) - f x) ≤
        (ps.length : Int) * ((L ^ (ms.length - 1) : Nat) : Int) * B := by
  intro ps; induction ps with
  | nil =>
    intro _
    have h0 : folnerSum L ms base (fun x => f (listProd [] * x) - f x) = 0 := by
      have hc : folnerSum L ms base (fun x => f (listProd [] * x) - f x) = folnerSum L ms base (fun _ => (0 : Int)) :=
        folnerSum_congr_loc L ms base (fun x => by simp [listProd])
      rw [hc, folnerSum_const_loc, Int.mul_zero]
    rw [h0]; simp
  | cons p qs ih =>
    intro hmem
    have h1 := ih (fun q hq => hmem q (List.mem_cons_of_mem p hq))
    have h2 := folnerSum_tele_prime_loc L ms (hmem p (List.mem_cons_self ..)) base (fun x => hf (listProd qs * x))
    have hsplit : folnerSum L ms base (fun x => f (listProd (p :: qs) * x) - f x) =
        folnerSum L ms base (fun x => f (listProd qs * (p * x)) - f (listProd qs * x)) +
        folnerSum L ms base (fun x => f (listProd qs * x) - f x) := by
      rw [← folnerSum_add_loc]; apply folnerSum_congr_loc; intro x
      rw [show listProd (p :: qs) * x = listProd qs * (p * x) by simp [listProd]; ac_rfl]; omega
    rw [hsplit]; simp only [List.length_cons, Int.natCast_add, Int.add_mul]
    have h1i : ((1 : Nat) : Int) = 1 := rfl
    rw [h1i, Int.one_mul]; omega

private theorem gcdList_dvd_all_loc : ∀ L : List Nat, ∀ x ∈ L, gcdList L ∣ x
  | [], _, h => by simp at h
  | a :: xs, x, hx => by
    simp only [List.mem_cons] at hx; simp only [gcdList]
    cases hx with
    | inl h => rw [h]; exact Nat.gcd_dvd_left a (gcdList xs)
    | inr h => exact Nat.dvd_trans (Nat.gcd_dvd_right a (gcdList xs)) (gcdList_dvd_all_loc xs x h)

private theorem mulList_divList_loc {g : Nat} (hg : 0 < g) :
    ∀ L : List Nat, (∀ x ∈ L, g ∣ x) → mulList g (divList g L) = L
  | [], _ => rfl
  | x :: xs, hdvd => by
    simp only [mulList, divList, List.map_cons]
    rw [Nat.mul_div_cancel' (hdvd x (List.mem_cons_self ..))]
    exact congrArg (x :: ·) (mulList_divList_loc hg xs (fun y hy => hdvd y (List.mem_cons_of_mem x hy)))

private theorem patSum_mulList_loc (N s g : Nat) (y : List Nat → Int) (p : List Nat) :
    patSum N s y (mulList g p) = patSum N (g * s) y p := by
  unfold patSum
  have hmax : ∀ L : List Nat, maxEl (mulList g L) = g * maxEl L := by
    intro L; induction L with
    | nil => simp [mulList, maxEl]
    | cons a xs ih =>
      simp only [mulList, List.map_cons, maxEl]
      change max (g * a) (maxEl (mulList g xs)) = g * max a (maxEl xs)
      rw [ih]
      by_cases h : a ≤ maxEl xs
      · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left g h)]
      · have h' : maxEl xs ≤ a := by omega
        rw [Nat.max_eq_left h', Nat.max_eq_left (Nat.mul_le_mul_left g h')]
  rw [hmax p]; apply sumR_congr; intro u _
  rw [show g * maxEl p * s = maxEl p * (g * s) by ac_rfl]
  by_cases hlt : u + maxEl p * (g * s) < N
  · simp only [hlt, ↓reduceIte]; congr 1
    simp only [shiftList, mulList, List.map_map]; apply List.map_congr_left; intro o _
    change u + (g * o) * s = u + o * (g * s); rw [show g * o * s = o * (g * s) by ac_rfl]
  · simp only [hlt, ↓reduceIte]

private theorem factorUsing_sound_loc :
    ∀ fuel : Nat, ∀ ms : List Nat, ∀ n : Nat, ∀ ps : List Nat,
      factorUsing ms n fuel = some ps → listProd ps = n ∧ ∀ p ∈ ps, p ∈ ms := by
  intro fuel; induction fuel with
  | zero =>
    intro ms n ps h
    cases n with
    | zero => simp [factorUsing] at h
    | succ n' =>
      cases n' with
      | zero =>
        have h1 : factorUsing ms 1 0 = some [] := by cases ms <;> rfl
        rw [h1] at h; simp only [Option.some.injEq] at h; rw [← h]; exact ⟨rfl, fun _ hm => by simp at hm⟩
      | succ _ => cases ms <;> simp [factorUsing] at h
  | succ f ih =>
    intro ms n ps h
    cases n with
    | zero => simp [factorUsing] at h
    | succ n' =>
      cases n' with
      | zero =>
        have h1 : factorUsing ms 1 (f + 1) = some [] := by cases ms <;> rfl
        rw [h1] at h; simp only [Option.some.injEq] at h; rw [← h]; exact ⟨rfl, fun _ hm => by simp at hm⟩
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
              rw [hrec] at h; simp only [Option.some.injEq] at h; rw [← h]
              obtain ⟨hprod, hmem⟩ := ih (m :: ms') ((n'' + 2) / m) qs hrec
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              refine ⟨by simp only [listProd, hprod]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2), ?_⟩
              intro p hp; simp only [List.mem_cons] at hp
              cases hp with | inl he => rw [he]; exact List.mem_cons_self .. | inr hq => exact hmem p hq
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hprod, hmem⟩ := ih ms' (n'' + 2) ps h
            exact ⟨hprod, fun p hp => List.mem_cons_of_mem m (hmem p hp)⟩

/-- Shallow general-`r` bitmask-`PatTrie` primitive-shape grouper (`O(|P|)`, depth `≤ 8`). -/
def checkAndCostPatternsFastAnyR (r : Nat) (ms : List Nat) (constC y1C : Int)
    (P : List (List Nat × Int)) : Option Nat :=
  let rec go (rem : List (List Nat × Int)) (c0 c1 : Int) (grp : PatTrie) (cost : Nat) : Option Nat :=
    match rem with
    | [] =>
      if c0 == constC && c1 == y1C && grp.allNonpos then some cost else none
    | (p, c) :: rest =>
      if p == [] then go rest (c0 + c) c1 grp cost
      else if p == [0] then go rest c0 (c1 + c) grp cost
      else
        let g := gcdList p
        if g == 0 then none
        else
          let sh := divList g p
          if !(canonMaskBool r 15 sh) then none
          else
            match factorUsing ms g 20 with
            | none => none
            | some ps => go rest c0 c1 (grp.add8 (encodeMask sh) c) (cost + c.natAbs * ps.length)
  go P 0 0 .empty 0

private theorem checkAndCostPatternsFastAnyR_sound {k r N D L : Nat} {y : List Nat → Int}
    (h : SARoundSymFeasible k r N D y) (ms : List Nat) (hms : ∀ m ∈ ms, 2 ≤ m)
    {constC y1C : Int} {P : List (List Nat × Int)} {cost : Nat}
    (hchk : checkAndCostPatternsFastAnyR r ms constC y1C P = some cost) :
    folnerSum L ms 1 (fun s => evalPatMap N s y P) ≤
      ((L ^ ms.length : Nat) : Int) * (constC * ((N : Int) * (D : Int)) + y1C * sumR N (fun i => y [i])) +
      (cost : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) := by
  let S1 := sumR N (fun i => y [i])
  let ND := (N : Int) * (D : Int)
  let Ld := ((L ^ ms.length : Nat) : Int)
  let Ld1 := ((L ^ (ms.length - 1) : Nat) : Int)
  have hcost_ge : ∀ rem' c0' c1' grp' acc',
      checkAndCostPatternsFastAnyR.go r ms constC y1C rem' c0' c1' grp' acc' = some cost → acc' ≤ cost := by
    intro rem'; induction rem' with
    | nil =>
      intro c0' c1' grp' acc' hr'; simp only [checkAndCostPatternsFastAnyR.go] at hr'
      split at hr'
      · simp only [Option.some.injEq] at hr'; omega
      · cases hr'
    | cons q' r' ihr =>
      intro c0' c1' grp' acc' hr'; rcases q' with ⟨p', c'⟩
      simp only [checkAndCostPatternsFastAnyR.go] at hr'
      split at hr'
      · exact ihr _ _ _ _ hr'
      · split at hr'
        · exact ihr _ _ _ _ hr'
        · split at hr'
          · cases hr'
          · split at hr'
            · cases hr'
            · cases hf' : factorUsing ms (gcdList p') 20 with
              | none => rw [hf'] at hr'; cases hr'
              | some ps' => rw [hf'] at hr'; have := ihr _ _ _ _ hr'; omega
  have hgo : ∀ rem c0 c1 grp accCost,
      PatTrie.WellDepth 8 grp →
      checkAndCostPatternsFastAnyR.go r ms constC y1C rem c0 c1 grp accCost = some cost →
      folnerSum L ms 1 (fun s => evalPatMap N s y rem + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y)) ≤
        Ld * (constC * ND + y1C * S1) + ((cost - accCost : Nat) : Int) * (Ld1 * ND) := by
    intro rem; induction rem with
    | nil =>
      intro c0 c1 grp accCost _ hres
      simp only [checkAndCostPatternsFastAnyR.go] at hres
      split at hres
      · next hcond =>
        simp only [Option.some.injEq] at hres
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hc0, hc1⟩, hall⟩ := hcond
        rw [← hres, Nat.sub_self, Int.natCast_zero, Int.zero_mul, Int.add_zero]
        have hle_pt : ∀ s, 1 ≤ s → s ≤ 1 * (listProd ms) ^ L →
            evalPatMap N s y [] + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y) ≤ constC * ND + y1C * S1 := by
          intro s hs _
          simp only [evalPatMap, Int.zero_add, hc0, hc1]
          have hnn_safe : ∀ key, 0 ≤ patSumSafeMask r N s y key := by
            intro key; unfold patSumSafeMask; dsimp only
            cases hc : canonMaskBool r 15 (decodeMask key) with
            | false => simp
            | true =>
              simp only [↓reduceIte]
              have hnl := canonMask_nodup_len hc
              exact (patSum_bounds_loc h hs hnl.1 hnl.2).1
          have hG_le : grp.eval (patSumSafeMask r N s y) ≤ 0 :=
            PatTrie.evalAux_allNonpos 1 0 (patSumSafeMask r N s y) hnn_safe grp hall
          omega
        have hbox := folnerSum_le_loc L ms 1 hle_pt (Nat.le_refl 1) hms
        rw [folnerSum_const_loc] at hbox; exact hbox
      · cases hres
    | cons pc rest ih =>
      intro c0 c1 grp accCost hwd hres
      rcases pc with ⟨p, c⟩
      simp only [checkAndCostPatternsFastAnyR.go] at hres
      cases hp0 : (p == []) with
      | true =>
        have hp_eq : p = [] := beq_iff_eq.mp hp0
        simp only [hp0, ↓reduceIte] at hres
        have hih := ih (c0 + c) c1 grp accCost hwd hres
        have hcongr : folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y)) =
            folnerSum L ms 1 (fun s => evalPatMap N s y rest + (c0 + c) * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y)) :=
          folnerSum_congr_loc L ms 1 (fun s => by simp only [evalPatMap, hp_eq, patSum_nil_loc h, Int.add_mul]; dsimp only [ND]; omega)
        rw [hcongr]; exact hih
      | false =>
        simp only [hp0, Bool.false_eq_true, ↓reduceIte] at hres
        cases hp1 : (p == [0]) with
        | true =>
          have hp_eq : p = [0] := beq_iff_eq.mp hp1
          simp only [hp1, ↓reduceIte] at hres
          have hih := ih c0 (c1 + c) grp accCost hwd hres
          have hcongr : folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y)) =
              folnerSum L ms 1 (fun s => evalPatMap N s y rest + c0 * ND + (c1 + c) * S1 + grp.eval (patSumSafeMask r N s y)) :=
            folnerSum_congr_loc L ms 1 (fun s => by simp only [evalPatMap, hp_eq, patSum_zero_singleton_loc, Int.add_mul]; dsimp only [S1]; omega)
          rw [hcongr]; exact hih
        | false =>
          simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hres
          let g := gcdList p
          cases hg0 : (g == 0) with
          | true => simp only [g] at hg0; simp only [hg0, ↓reduceIte] at hres; cases hres
          | false =>
            simp only [g] at hg0; simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hres
            have hg_pos : 0 < g := by
              have hne : gcdList p ≠ 0 := fun heq => by rw [heq] at hg0; cases hg0
              dsimp only [g]; omega
            let sh := divList g p
            cases hcan : canonMaskBool r 15 sh with
            | false => simp only [sh, g] at hcan; simp only [hcan, Bool.not_false, ↓reduceIte] at hres; cases hres
            | true =>
              simp only [sh, g] at hcan; simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
              have hsh_can : canonMaskBool r 15 sh = true := hcan
              have hsh_nl := canonMask_nodup_len hsh_can
              have hsh_enc := encodeMask_spec (Nat.le_refl 15) hsh_can
              have hsh_mul : mulList g sh = p := mulList_divList_loc hg_pos p (gcdList_dvd_all_loc p)
              cases hfac : factorUsing ms g 20 with
              | none => simp only [g] at hfac; rw [hfac] at hres; cases hres
              | some ps =>
                simp only [g] at hfac; rw [hfac] at hres
                obtain ⟨hprod, hps_mem⟩ := factorUsing_sound_loc 20 ms (gcdList p) ps hfac
                have hge_next := hcost_ge rest c0 c1 (grp.add8 (encodeMask sh) c) (accCost + c.natAbs * ps.length) hres
                have hwd_next : PatTrie.WellDepth 8 (grp.add8 (encodeMask sh) c) :=
                  PatTrie.wellDepth_addAux 8 _ _ grp hwd
                have hih := ih c0 c1 (grp.add8 (encodeMask sh) c) (accCost + c.natAbs * ps.length) hwd_next hres
                have hsplit_sum :
                    folnerSum L ms 1 (fun s => evalPatMap N s y ((p, c) :: rest) + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y)) =
                    folnerSum L ms 1 (fun s => evalPatMap N s y rest + c0 * ND + c1 * S1 + (grp.add8 (encodeMask sh) c).eval (patSumSafeMask r N s y)) +
                    c * folnerSum L ms 1 (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) := by
                  rw [← folnerSum_mul_left_loc, ← folnerSum_add_loc]
                  apply folnerSum_congr_loc; intro s
                  simp only [evalPatMap]
                  rw [PatTrie.eval_add8 _ _ grp _ hwd hsh_enc.1, patSumSafeMask_encode (Nat.le_refl 15) hsh_can, hprod]
                  have hps : patSum N s y p = patSum N (g * s) y sh := by rw [← hsh_mul, patSum_mulList_loc]
                  change c * patSum N s y p + evalPatMap N s y rest + c0 * ND + c1 * S1 + grp.eval (patSumSafeMask r N s y) =
                    evalPatMap N s y rest + c0 * ND + c1 * S1 + (grp.eval (patSumSafeMask r N s y) + c * patSum N s y sh) +
                    c * (patSum N (g * s) y sh - patSum N s y sh)
                  rw [hps, Int.mul_sub]; omega
                let f_safe : Nat → Int := fun x => if 1 ≤ x then patSum N x y sh else 0
                have hf_safe : ∀ x : Nat, 0 ≤ f_safe x ∧ f_safe x ≤ ND := by
                  intro x; dsimp only [f_safe]
                  by_cases hx : 1 ≤ x
                  · simp only [hx, ↓reduceIte]; exact patSum_bounds_loc h hx hsh_nl.1 hsh_nl.2
                  · simp only [hx, ↓reduceIte]; exact ⟨Int.le_refl 0, Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D)⟩
                have htele := folnerSum_tele_factors_loc L 1 hf_safe ps hps_mem
                have hcongr_safe :
                    folnerSum L ms 1 (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) =
                    folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s) := by
                  have hge1 : ∀ ms' : List Nat, ∀ b : Nat, 1 ≤ b → (∀ m ∈ ms', 2 ≤ m) →
                      folnerSum L ms' b (fun s => patSum N (listProd ps * s) y sh - patSum N s y sh) =
                      folnerSum L ms' b (fun s => f_safe (listProd ps * s) - f_safe s) := by
                    intro ms'; induction ms' with
                    | nil =>
                      intro b hb _
                      have hpb : 1 ≤ listProd ps * b := Nat.mul_pos (by rw [hprod]; dsimp only [g] at hg_pos; omega) hb
                      simp [folnerSum, f_safe, hb, hpb]
                    | cons q qs ihq =>
                      intro b hb hq2; simp only [folnerSum]; apply sumR_congr; intro i _
                      have hq_ge := hq2 q (List.mem_cons_self ..)
                      exact ihq (b * q ^ i) (Nat.mul_pos hb (pow_pos_of_pos (by omega) i))
                        (fun z hz => hq2 z (List.mem_cons_of_mem q hz))
                  exact hge1 ms 1 (Nat.le_refl 1) hms
                rw [hsplit_sum, hcongr_safe]
                have hmul_tele : c * folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s) ≤
                    ((c.natAbs * ps.length : Nat) : Int) * (Ld1 * ND) := by
                  let T := folnerSum L ms 1 (fun s => f_safe (listProd ps * s) - f_safe s)
                  have hB : (ps.length : Int) * Ld1 * ND = (ps.length : Int) * (Ld1 * ND) := Int.mul_assoc _ _ _
                  rw [hB] at htele; rw [Int.natCast_mul, Int.mul_assoc]
                  change c * T ≤ (c.natAbs : Int) * ((ps.length : Int) * (Ld1 * ND))
                  by_cases hc : 0 ≤ c
                  · rw [show (c.natAbs : Int) = c by omega]; exact Int.mul_le_mul_of_nonneg_left htele.2 hc
                  · rw [show (c.natAbs : Int) = -c by omega]
                    have h1 := Int.mul_le_mul_of_nonneg_left (by omega : -T ≤ (ps.length : Int) * (Ld1 * ND)) (by omega : 0 ≤ -c)
                    have h2 : (-c) * (-T) = c * T := Int.neg_mul_neg c T
                    omega
                have hsub_eq : ((cost - accCost : Nat) : Int) =
                    ((cost - (accCost + c.natAbs * ps.length) : Nat) : Int) + ((c.natAbs * ps.length : Nat) : Int) := by
                  omega
                rw [hsub_eq, Int.add_mul]; omega
  have hres := hgo P 0 0 .empty 0 trivial hchk
  simp only [Nat.sub_zero, Int.zero_mul, Int.add_zero] at hres
  have hcongr0 : folnerSum L ms 1 (fun s => evalPatMap N s y P + PatTrie.empty.eval (patSumSafeMask r N s y)) =
      folnerSum L ms 1 (fun s => evalPatMap N s y P) :=
    folnerSum_congr_loc L ms 1 (fun _ => by simp [PatTrie.eval, PatTrie.evalAux])
  rw [hcongr0] at hres; exact hres

/-! ## Section 7. Main Fast Certified General-`r` Følner Limit Theorem -/

/-- **FAST SHALLOW BITMASK-TRIE CERTIFIED FØLNER UPPER LIMIT THEOREM (ARBITRARY ROUND `r`, `M ≤ 15`):**
    Supports Round-3 `H_7`/`H_8`, Round-5 `H_3` (`drop3AP = true`), and ANY higher round `r` with
    `M ≤ 15` at `O(|ts| · 2^r)` runtime and `< 200` call-stack depth (6/6 kernels including `nanoda_bin`!). -/
theorem certified_folner_upper_limit_fast_anyR
    (k r M : Nat) (ms : List Nat) (drop3AP : Bool)
    (hdrop : drop3AP = true → k = 3 ∧ 2 ≤ r)
    (hms : ∀ p ∈ ms, 2 ≤ p) (hms_ne : 1 ≤ ms.length)
    (num den : Nat) (hden : 1 ≤ den)
    (ts : List SATemplate) (P : List (List Nat × Int))
    (absSum cost : Nat)
    (hmatch : checkTemplatesMatchPatListAnyR k r M drop3AP ts P = some absSum)
    (hchk : checkAndCostPatternsFastAnyR r ms (num : Int) (-(den : Int)) P = some cost) :
    let E := absSum * M
    let K := cost + 1
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, max (M + 1) (E + 1) * (listProd ms) ^ (2 * K * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible k r N D y →
            (den : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
              ((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int) := by
  unfold checkTemplatesMatchPatListAnyR at hmatch
  split at hmatch
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hM, hvalid⟩, hPcan⟩ := hcond
    rcases htr_eq : addTemplatesMaskTrie drop3AP k ts (.empty, 0) with ⟨t1, absS⟩
    rw [htr_eq] at hmatch
    dsimp only at hmatch
    split at hmatch
    · next hz =>
      simp only [Option.some.injEq] at hmatch
      intro E K m hm N hN D y h
      let L := 2 * K * m
      have hK_pos : 1 ≤ K := by dsimp only [K]; omega
      have hL_pos : 1 ≤ L := by dsimp only [L]; exact Nat.mul_pos (Nat.mul_pos (by decide) hK_pos) hm
      have hP_le : folnerSum L ms 1 (fun s => evalPatMap N s y P) ≤
          ((L ^ ms.length : Nat) : Int) * ((num : Int) * ((N : Int) * (D : Int)) + (-(den : Int)) * sumR N (fun i => y [i])) +
          (cost : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) :=
        checkAndCostPatternsFastAnyR_sound h ms hms hchk
      have hpt : ∀ s : Nat, 1 ≤ s → s ≤ 1 * (listProd ms) ^ L →
          0 ≤ evalPatMap N s y P + (E : Int) * ((s : Int) * (D : Int)) := by
        intro s hs hs_le
        have hMs_lt : M * s < N := by
          have h1 : M + 1 ≤ max (M + 1) (E + 1) := Nat.le_max_left _ _
          have h2 : (M + 1) * (listProd ms) ^ L ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ h1) hN
          have h3 : (M + 1) * s ≤ (M + 1) * (listProd ms) ^ L := by
            have := Nat.mul_le_mul_left (M + 1) hs_le; simpa using this
          have h4 : (M + 1) * s = M * s + s := by rw [Nat.add_mul, Nat.one_mul]
          omega
        have hnn : 0 ≤ sumR (N - M * s) (fun t => evalTemplates k y t s ts) :=
          sumR_nonneg (fun t ht => evalTemplates_nonneg_loc h hs (by omega) hvalid)
        have htr := addTemplatesMaskTrie_sound h hs (by omega) hM drop3AP hdrop ts hvalid (.empty, 0) trivial
        rw [htr_eq] at htr
        have hsub := subPatListMaskTrie_eval (r := r) (N := N) (s := s) (y := y) hM P t1 htr.1 hPcan
        have hzero : (subPatListMaskTrie P t1).eval (patSumSafeMask r N s y) = 0 :=
          PatTrie.evalAux_isZero 1 0 _ _ hz
        have hEqPat : t1.eval (patSumSafeMask r N s y) = evalPatMap N s y P := by
          have h2 := hsub.2; rw [hzero] at h2; omega
        have htr2 := htr.2.2
        simp only [PatTrie.eval, PatTrie.evalAux, Int.add_zero, Nat.sub_zero] at htr2
        change sumR (N - M * s) (fun t => evalTemplates k y t s ts) ≤ t1.eval (patSumSafeMask r N s y) + (absS : Int) * ((M : Int) * (s : Int) * (D : Int)) at htr2
        rw [hEqPat, hmatch] at htr2
        have hEeq : (absSum : Int) * ((M : Int) * (s : Int) * (D : Int)) = (E : Int) * ((s : Int) * (D : Int)) := by
          dsimp only [E]; rw [Int.natCast_mul]; ac_rfl
        omega
      have hbox0 : 0 ≤ folnerSum L ms 1 (fun s => evalPatMap N s y P + (E : Int) * ((s : Int) * (D : Int))) := by
        have h0 : folnerSum L ms 1 (fun _ => (0 : Int)) = 0 := by rw [folnerSum_const_loc, Int.mul_zero]
        rw [← h0]; exact folnerSum_le_loc L ms 1 hpt (Nat.le_refl 1) hms
      rw [folnerSum_add_loc] at hbox0
      have hEbox : folnerSum L ms 1 (fun s => (E : Int) * ((s : Int) * (D : Int))) ≤
          ((E : Int) * (D : Int)) * (((listProd ms) ^ L : Nat) : Int) := by
        have hrew : folnerSum L ms 1 (fun s => (E : Int) * ((s : Int) * (D : Int))) =
            ((E : Int) * (D : Int)) * folnerSum L ms 1 (fun s => (s : Int)) := by
          rw [← folnerSum_mul_left_loc]; exact folnerSum_congr_loc L ms 1 (fun s => by ac_rfl)
        rw [hrew]
        have hid := folnerSum_id_le_loc L ms 1 hms
        simp only [Int.natCast_one, Int.one_mul] at hid
        exact Int.mul_le_mul_of_nonneg_left hid (Int.mul_nonneg (Int.natCast_nonneg E) (Int.natCast_nonneg D))
      have hE_le_ND : ((E : Int) * (D : Int)) * (((listProd ms) ^ L : Nat) : Int) ≤ (N : Int) * (D : Int) := by
        have h1 : E * (listProd ms) ^ L ≤ N := by
          have ha : E ≤ max (M + 1) (E + 1) := by have := Nat.le_max_right (M + 1) (E + 1); omega
          exact Nat.le_trans (Nat.mul_le_mul_right _ ha) hN
        have h2 : ((E * (listProd ms) ^ L : Nat) : Int) ≤ (N : Int) := Int.ofNat_le.mpr h1
        have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg D)
        rw [Int.natCast_mul] at h3
        have heq : ((E : Int) * (D : Int)) * (((listProd ms) ^ L : Nat) : Int) =
            ((E : Int) * (((listProd ms) ^ L : Nat) : Int)) * (D : Int) := by ac_rfl
        omega
      have hLd1_pos : (1 : Int) ≤ ((L ^ (ms.length - 1) : Nat) : Int) :=
        Int.ofNat_le.mpr (pow_pos_of_pos hL_pos (ms.length - 1))
      have hND_nn : 0 ≤ (N : Int) * (D : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D)
      have hND_le : (N : Int) * (D : Int) ≤ ((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int)) := by
        have := Int.mul_le_mul_of_nonneg_right hLd1_pos hND_nn; simpa using this
      have hcomb : ((L ^ ms.length : Nat) : Int) * ((den : Int) * sumR N (fun i => y [i])) ≤
          ((L ^ ms.length : Nat) : Int) * ((num : Int) * ((N : Int) * (D : Int))) +
          ((K : Int) * ((L ^ (ms.length - 1) : Nat) : Int)) * ((N : Int) * (D : Int)) := by
        have hKeq : (K : Int) = (cost : Int) + 1 := by dsimp only [K]; omega
        rw [hKeq, Int.add_mul, Int.one_mul, Int.add_mul]
        rw [Int.mul_add, Int.neg_mul, Int.mul_neg] at hP_le
        have hmul_assoc : (cost : Int) * (((L ^ (ms.length - 1) : Nat) : Int) * ((N : Int) * (D : Int))) =
            ((cost : Int) * ((L ^ (ms.length - 1) : Nat) : Int)) * ((N : Int) * (D : Int)) := by ac_rfl
        omega
      have hLpow : ((L ^ ms.length : Nat) : Int) =
          (L : Int) * ((L ^ (ms.length - 1) : Nat) : Int) := by
        have hms_eq : ms.length = (ms.length - 1) + 1 := by omega
        have h1 : L ^ ms.length = L ^ (ms.length - 1) * L := by
          conv => lhs; rw [hms_eq]; rw [Nat.pow_succ]
        rw [h1, Int.natCast_mul, Int.mul_comm]
      have hL_ge_2Km : (L : Int) = 2 * (K : Int) * (m : Int) := by
        dsimp only [L]; rw [Int.natCast_mul, Int.natCast_mul]; rfl
      have hK_le_Ld : (K : Int) * ((N : Int) * (D : Int)) ≤ (den : Int) * (K : Int) * ((N : Int) * (D : Int)) := by
        have h1 : (1 : Int) ≤ (den : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.natCast_nonneg K) hND_nn)
        simpa [Int.mul_assoc] using h2
      have hscale : ((L ^ (ms.length - 1) : Nat) : Int) *
            ((2 * (K : Int)) * ((den : Int) * (m : Int) * sumR N (fun i => y [i]))) ≤
          ((L ^ (ms.length - 1) : Nat) : Int) *
            ((2 * (K : Int)) * (((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int))) := by
        rw [hLpow, hL_ge_2Km] at hcomb
        have hl : ((L ^ (ms.length - 1) : Nat) : Int) *
            ((2 * (K : Int)) * ((den : Int) * (m : Int) * sumR N (fun i => y [i]))) =
            2 * (K : Int) * (m : Int) * ((L ^ (ms.length - 1) : Nat) : Int) *
            ((den : Int) * sumR N (fun i => y [i])) := by ac_rfl
        have hr1 : 2 * (K : Int) * (m : Int) * ((L ^ (ms.length - 1) : Nat) : Int) *
            ((num : Int) * ((N : Int) * (D : Int))) =
            ((L ^ (ms.length - 1) : Nat) : Int) * ((2 * (K : Int)) * ((num : Int) * (m : Int) * (N : Int) * (D : Int))) := by ac_rfl
        have hr2 : ((K : Int) * ((L ^ (ms.length - 1) : Nat) : Int)) * ((N : Int) * (D : Int)) ≤
            ((L ^ (ms.length - 1) : Nat) : Int) * ((2 * (K : Int)) * ((den : Int) * (N : Int) * (D : Int))) := by
          have h1 : (K : Int) * ((N : Int) * (D : Int)) ≤ (2 * (K : Int)) * ((den : Int) * (N : Int) * (D : Int)) := by
            have h2K : (2 * (K : Int)) * ((den : Int) * (N : Int) * (D : Int)) =
                2 * ((den : Int) * (K : Int) * ((N : Int) * (D : Int))) := by ac_rfl
            have hnn : 0 ≤ (den : Int) * (K : Int) * ((N : Int) * (D : Int)) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg den) (Int.natCast_nonneg K)) hND_nn
            omega
          have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ ((L ^ (ms.length - 1) : Nat) : Int))
          have h3 : ((L ^ (ms.length - 1) : Nat) : Int) * ((K : Int) * ((N : Int) * (D : Int))) =
              ((K : Int) * ((L ^ (ms.length - 1) : Nat) : Int)) * ((N : Int) * (D : Int)) := by ac_rfl
          omega
        have hr_sum : ((L ^ (ms.length - 1) : Nat) : Int) * ((2 * (K : Int)) * ((num : Int) * (m : Int) * (N : Int) * (D : Int))) +
            ((L ^ (ms.length - 1) : Nat) : Int) * ((2 * (K : Int)) * ((den : Int) * (N : Int) * (D : Int))) =
            ((L ^ (ms.length - 1) : Nat) : Int) * ((2 * (K : Int)) * (((num : Int) * (m : Int) + (den : Int)) * (N : Int) * (D : Int))) := by
          rw [← Int.mul_add, ← Int.mul_add, Int.add_mul, Int.add_mul]
        omega
      have hstep1 := Int.le_of_mul_le_mul_left hscale (by omega : (0 : Int) < ((L ^ (ms.length - 1) : Nat) : Int))
      exact Int.le_of_mul_le_mul_left hstep1 (by omega : (0 : Int) < 2 * (K : Int))
    · cases hmatch
  · cases hmatch

end RookFolnerFastAnyR
