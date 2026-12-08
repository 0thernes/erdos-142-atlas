-- SPDX-License-Identifier: Apache-2.0

import Lasserre3H4Final

/-!
# Full Localizing Order-3 Lasserre (Degree-6 SoS) Linear Barrier on `H_4(N)`:
  `L_3^{loc+}(H_4(N)) ≥ N / 17` for ALL `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `admit`, no `native_decide`.

Shatters the `k ≥ 2t` hypergraph localizing wall (`k = 6` at `t = 3`) by TWO full steps down to
`k = 4`: proves that the exact integer Order-3 moment witness `muL3H4 N` (`D17 = 8 * 17^6 = 193,100,552`)
from `Lasserre3H4Final` satisfies NOT ONLY the global Order-3 PSD matrix `M_3(muL3H4 N) ⪰ 0` and
nonnegativity `muL3H4 N U ≥ 0`, BUT ALSO **EVERY** Order-2 hyperedge-localizing PSD constraint
  `M_2((3 - x_a - x_b - x_c - x_d) · muL3H4 N) ⪰ 0`
for every 4-term arithmetic progression `a < b < c < d < N`!
-/

set_option autoImplicit false

namespace Lasserre3LocalizingH4

open Lasserre3H4 hiding ite_eq_left ite_eq_right

private theorem ite_eq_left {α : Type _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {α : Type _} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ## Section 1: Order-2 Rows, Localizing Matrix, Literal Soundness, and `FeasibleL3LocH4` -/

inductive Row2L3 where
  | empty : Row2L3
  | one   : Nat → Row2L3
  | two   : Nat → Nat → Row2L3
  deriving DecidableEq, Repr

def Row2L3.valid (N : Nat) : Row2L3 → Prop
  | .empty => True
  | .one i => i < N
  | .two a b => a < b ∧ b < N

def Row2L3.card : Row2L3 → Nat
  | .empty => 0
  | .one _ => 1
  | .two _ _ => 2

def Row2L3.toList : Row2L3 → List Nat
  | .empty => []
  | .one i => [i]
  | .two a b => [a, b]

def Row2L3.mem (x : Nat) : Row2L3 → Bool
  | .empty => false
  | .one i => x == i
  | .two a b => x == a || x == b

def Row2L3.sub (I K : Row2L3) : Bool :=
  match I with
  | .empty => true
  | .one i => K.mem i
  | .two a b => K.mem a && K.mem b

def unionRow2L3 (I J : Row2L3) : List Nat :=
  unionSorted I.toList J.toList

def sumRows2L3 (N : Nat) (f : Row2L3 → Int) : Int :=
  f .empty
  + sumRange N (fun i => f (.one i))
  + sumPairs N (fun a b => f (.two a b))

theorem sumRows2L3_congr {N : Nat} {f g : Row2L3 → Int}
    (h : ∀ I : Row2L3, I.valid N → f I = g I) :
    sumRows2L3 N f = sumRows2L3 N g := by
  dsimp only [sumRows2L3]
  rw [h .empty trivial,
      sumRange_congr (fun i hi => h (.one i) hi),
      sumPairs_congr (fun a b hab hb => h (.two a b) ⟨hab, hb⟩)]

theorem sumRows2L3_add (N : Nat) (f g : Row2L3 → Int) :
    sumRows2L3 N (fun I => f I + g I) = sumRows2L3 N f + sumRows2L3 N g := by
  dsimp only [sumRows2L3]
  rw [sumRange_add_fn, sumPairs_add_fn]; omega

theorem sumRows2L3_sub (N : Nat) (f g : Row2L3 → Int) :
    sumRows2L3 N (fun I => f I - g I) = sumRows2L3 N f - sumRows2L3 N g := by
  dsimp only [sumRows2L3]
  rw [sumRange_sub_fn, sumPairs_sub_fn]; omega

theorem sumRows2L3_mul_left (N : Nat) (c : Int) (f : Row2L3 → Int) :
    sumRows2L3 N (fun I => c * f I) = c * sumRows2L3 N f := by
  dsimp only [sumRows2L3]
  rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]

theorem sumRows2L3_mul_right (N : Nat) (f : Row2L3 → Int) (c : Int) :
    sumRows2L3 N (fun I => f I * c) = sumRows2L3 N f * c := by
  dsimp only [sumRows2L3]
  rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]

theorem sumRows2L3_mul_sumRows2L3 (N : Nat) (f g : Row2L3 → Int) :
    sumRows2L3 N (fun I => sumRows2L3 N (fun J => f I * g J)) =
    sumRows2L3 N f * sumRows2L3 N g := by
  have h1 : ∀ I, sumRows2L3 N (fun J => f I * g J) = f I * sumRows2L3 N g :=
    fun I => sumRows2L3_mul_left N (f I) g
  rw [sumRows2L3_congr (fun I _ => h1 I), sumRows2L3_mul_right]

theorem sumRows2L3_swap (N : Nat) (f : Row2L3 → Row2L3 → Int) :
    sumRows2L3 N (fun I => sumRows2L3 N (fun J => f I J)) =
    sumRows2L3 N (fun J => sumRows2L3 N (fun I => f I J)) := by
  simp only [sumRows2L3, sumRange_add_fn, sumPairs_add_fn]
  rw [sumRange_swap, sumPairs_swap_sumRange, sumPairs_swap_sumPairs]
  have h1 : sumRange N (fun i => sumPairs N (fun a b => f (.one i) (.two a b))) =
            sumPairs N (fun a b => sumRange N (fun i => f (.one i) (.two a b))) :=
    (sumPairs_swap_sumRange N N (fun a b i => f (.one i) (.two a b))).symm
  rw [h1]; omega

/-- Literal Order-2 hyperedge-localizing matrix entry for 4-AP `P = (a, b, c, d)`:
    `M_2((3 - x_a - x_b - x_c - x_d) · μ)[I, J]`. -/
def loc2H4Mat (μ : List Nat → Int) (a b c d : Nat) (I J : Row2L3) : Int :=
  let U := unionRow2L3 I J
  3 * μ U - μ (unionSorted [a] U) - μ (unionSorted [b] U)
          - μ (unionSorted [c] U) - μ (unionSorted [d] U)

/-- Literal Order-2 hyperedge-localizing quadratic form `v^T M_2(g_P μ) v`. -/
def quadLoc2H4 (N : Nat) (μ : List Nat → Int) (a b c d : Nat) (v : Row2L3 → Int) : Int :=
  sumRows2L3 N (fun I => sumRows2L3 N (fun J => v I * v J * loc2H4Mat μ a b c d I J))

/-- Literal soundness of Order-2 hyperedge-localizing PSDness: for EVERY genuine 4-AP-free subset
    `A : Nat → Bool` and EVERY 4-AP `a < b < c < d`, `M_2((3 - x_a - x_b - x_c - x_d) · 1_A) ⪰ 0`! -/
theorem indicator_loc2H4_nonneg (N : Nat) (A : Nat → Bool)
    (h4free : ∀ x s : Nat, 0 < s → ¬ (A x = true ∧ A (x + s) = true ∧ A (x + 2 * s) = true ∧ A (x + 3 * s) = true))
    (a b c d : Nat) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hap : is4AP4 a b c d = true) (v : Row2L3 → Int) :
    0 ≤ quadLoc2H4 N (muIndicator A) a b c d v := by
  have hnotall : ¬ (A a = true ∧ A b = true ∧ A c = true ∧ A d = true) := by
    simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hap
    intro ⟨ha, hb, hc, hd⟩
    have e1 : a + (b - a) = b := by omega
    have e2 : a + 2 * (b - a) = c := by omega
    have e3 : a + 3 * (b - a) = d := by omega
    exact h4free a (b - a) (by omega) ⟨ha, by rwa [e1], by rwa [e2], by rwa [e3]⟩
  let gA : Int := 3 - (if A a then 1 else 0) - (if A b then 1 else 0) - (if A c then 1 else 0) - (if A d then 1 else 0)
  have hgA : 0 ≤ gA := by
    dsimp only [gA]
    cases ha : A a <;> cases hb : A b <;> cases hc : A c <;> cases hd : A d <;> simp_all
  have hfac : ∀ I J : Row2L3,
      v I * v J * loc2H4Mat (muIndicator A) a b c d I J =
      gA * ((v I * muIndicator A I.toList) * (v J * muIndicator A J.toList)) := by
    intro I J
    dsimp only [loc2H4Mat, unionRow2L3, muIndicator, gA]
    simp only [allIn_unionSorted]
    have hsing : ∀ x : Nat, allIn A [x] = A x := fun x => by simp [allIn]
    rw [hsing a, hsing b, hsing c, hsing d]
    cases allIn A I.toList <;> cases allIn A J.toList <;>
      cases A a <;> cases A b <;> cases A c <;> cases A d <;>
      simp <;> ac_rfl
  unfold quadLoc2H4
  rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => hfac I J)),
      sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N gA _),
      sumRows2L3_mul_left, sumRows2L3_mul_sumRows2L3]
  exact Int.mul_nonneg hgA (sq_nonneg _)

/-- Full localizing Order-3 nonnegative Lasserre feasibility on `H_4(N)`. -/
def FeasibleL3LocH4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop :=
  FeasibleL3H4 N D μ ∧
  (∀ a b c d : Nat, a < b → b < c → c < d → d < N → is4AP4 a b c d = true →
    ∀ v : Row2L3 → Int, 0 ≤ quadLoc2H4 N μ a b c d v)

/-! ## Section 2: Centered-Basis Factorization via `chiEvalX` (`c6Count` Never Appears!) -/

def f0 (U : List Nat) : Int := if has4APList U then -1 else 0

private theorem has4APList_congr_mem {U V : List Nat}
    (h : ∀ z, memNat z U = memNat z V) : has4APList U = has4APList V := by
  have hiff : has4APList U = true ↔ has4APList V = true := by
    rw [has4APList_iff, has4APList_iff]
    constructor
    · rintro ⟨a, d, hd, m0, m1, m2, m3⟩
      exact ⟨a, d, hd, by rw [← h]; exact m0, by rw [← h]; exact m1, by rw [← h]; exact m2, by rw [← h]; exact m3⟩
    · rintro ⟨a, d, hd, m0, m1, m2, m3⟩
      exact ⟨a, d, hd, by rw [h]; exact m0, by rw [h]; exact m1, by rw [h]; exact m2, by rw [h]; exact m3⟩
  cases h1 : has4APList U <;> cases h2 : has4APList V <;> simp_all

private theorem f0_congr_mem {U V : List Nat} (h : ∀ z, memNat z U = memNat z V) :
    f0 U = f0 V := by
  unfold f0; rw [has4APList_congr_mem h]

private theorem muL3H4_eq_f0 {N : Nat} {U : List Nat} (hlen : U.length ≤ 5) :
    muL3H4 N U = 8 * pow17 (6 - U.length) * (1 + f0 U) := by
  unfold muL3H4 f0
  have hne6 : (U.length == 6) = false := beq_false_of_ne (by omega)
  cases h4 : has4APList U with
  | true => simp
  | false => simp [hne6]

/-- Exact centered evaluation of `17 · x_x · χ_I · χ_J` on a sorted list `U` for any function `f`. -/
def chiEvalX (x : Nat) (inI inJ : Nat → Bool) (f : List Nat → Int) : List Nat → Int
  | [] => f [x]
  | hd :: xs =>
    if hd == x then
      let c : Int := if inI hd && inJ hd then 256 else if inI hd || inJ hd then 16 else 1
      c * chiEval inI inJ (fun S => f (x :: S)) xs
    else
      let restTake := chiEvalX x inI inJ (fun S => f (hd :: S)) xs
      let restSkip := chiEvalX x inI inJ f xs
      match inI hd, inJ hd with
      | false, false => restSkip
      | true,  false => restTake - restSkip
      | false, true  => restTake - restSkip
      | true,  true  => 15 * restTake + restSkip

private theorem chiEvalX_congr_pred {x : Nat} {inI1 inJ1 inI2 inJ2 : Nat → Bool}
    {f1 f2 : List Nat → Int} {U : List Nat}
    (hI : ∀ z, memNat z U = true → inI1 z = inI2 z)
    (hJ : ∀ z, memNat z U = true → inJ1 z = inJ2 z)
    (hf : ∀ S, f1 S = f2 S) :
    chiEvalX x inI1 inJ1 f1 U = chiEvalX x inI2 inJ2 f2 U := by
  induction U generalizing f1 f2 with
  | nil => exact hf [x]
  | cons hd xs ih =>
    simp only [chiEvalX]
    have hIh : inI1 hd = inI2 hd := hI hd (by simp [memNat])
    have hJh : inJ1 hd = inJ2 hd := hJ hd (by simp [memNat])
    have hI' : ∀ z, memNat z xs = true → inI1 z = inI2 z := fun z hz => hI z (by simp [memNat, hz])
    have hJ' : ∀ z, memNat z xs = true → inJ1 z = inJ2 z := fun z hz => hJ z (by simp [memNat, hz])
    by_cases hxeq : (hd == x) = true
    · rw [ite_eq_left hxeq, ite_eq_left hxeq, hIh, hJh,
          chiEval_congr_pred hI' hJ' (fun S => hf (x :: S))]
    · rw [ite_eq_right hxeq, ite_eq_right hxeq, hIh, hJh,
          ih hI' hJ' (fun S => hf (hd :: S)), ih hI' hJ' hf]

private theorem chiEval_add (inI inJ : Nat → Bool) (f g : List Nat → Int) (U : List Nat) :
    chiEval inI inJ (fun S => f S + g S) U = chiEval inI inJ f U + chiEval inI inJ g U := by
  induction U generalizing f g with
  | nil => rfl
  | cons hd xs ih =>
    simp only [chiEval, ih]
    cases inI hd <;> cases inJ hd <;> simp <;> omega

private theorem chiEvalX_add (x : Nat) (inI inJ : Nat → Bool) (f g : List Nat → Int) (U : List Nat) :
    chiEvalX x inI inJ (fun S => f S + g S) U = chiEvalX x inI inJ f U + chiEvalX x inI inJ g U := by
  induction U generalizing f g with
  | nil => rfl
  | cons hd xs ih =>
    simp only [chiEvalX]
    by_cases hxeq : (hd == x) = true
    · rw [ite_eq_left hxeq, ite_eq_left hxeq, ite_eq_left hxeq, chiEval_add, Int.mul_add]
    · rw [ite_eq_right hxeq, ite_eq_right hxeq, ite_eq_right hxeq, ih, ih]
      cases inI hd <;> cases inJ hd <;> simp <;> omega

private theorem chiEval_symm (inI inJ : Nat → Bool) (f : List Nat → Int) (U : List Nat) :
    chiEval inI inJ f U = chiEval inJ inI f U := by
  induction U generalizing f with
  | nil => rfl
  | cons hd xs ih =>
    simp only [chiEval, ih]
    cases inI hd <;> cases inJ hd <;> rfl

private theorem chiEvalX_symm (x : Nat) (inI inJ : Nat → Bool) (f : List Nat → Int) (U : List Nat) :
    chiEvalX x inI inJ f U = chiEvalX x inJ inI f U := by
  induction U generalizing f with
  | nil => rfl
  | cons hd xs ih =>
    simp only [chiEvalX]
    by_cases hxeq : (hd == x) = true
    · rw [ite_eq_left hxeq, ite_eq_left hxeq, chiEval_symm]
      cases inI hd <;> cases inJ hd <;> rfl
    · rw [ite_eq_right hxeq, ite_eq_right hxeq, ih, ih]
      cases inI hd <;> cases inJ hd <;> rfl

private theorem chiEvalX_not_mem {x : Nat} {inI inJ : Nat → Bool} {f : List Nat → Int}
    (hf_mem : ∀ A B, (∀ z, memNat z A = memNat z B) → f A = f B)
    {U : List Nat} (hnot : memNat x U = false) :
    chiEvalX x inI inJ f U = chiEval inI inJ (fun S => f (x :: S)) U := by
  induction U generalizing f with
  | nil => rfl
  | cons hd xs ih =>
    have hne : (hd == x) = false := by
      cases h : (hd == x) with
      | false => rfl
      | true => have heq : hd = x := eq_of_beq h; subst heq; simp [memNat] at hnot
    have hnot_xs : memNat x xs = false := by
      simp only [memNat, Bool.or_eq_false_iff] at hnot; exact hnot.2
    simp only [chiEvalX, hne, Bool.false_eq_true, ite_false, chiEval]
    have htake : chiEvalX x inI inJ (fun S => f (hd :: S)) xs =
        chiEval inI inJ (fun S => f (x :: hd :: S)) xs := by
      have hf' : ∀ A B, (∀ z, memNat z A = memNat z B) → f (hd :: A) = f (hd :: B) := by
        intro A B hAB; apply hf_mem; intro z; simp only [memNat, hAB z]
      rw [ih hf' hnot_xs]
      apply chiEval_congr_pred (fun _ _ => rfl) (fun _ _ => rfl)
      intro S; apply hf_mem; intro z; simp only [memNat]; cases (z == hd) <;> cases (z == x) <;> rfl
    have hskip : chiEvalX x inI inJ f xs = chiEval inI inJ (fun S => f (x :: S)) xs :=
      ih hf_mem hnot_xs
    rw [htake, hskip]; rfl

private theorem chiEvalX_skip_extra {x : Nat} (inI inJ : Nat → Bool) {f : List Nat → Int}
    (hf_mem : ∀ A B, (∀ z, memNat z A = memNat z B) → f A = f B)
    {U : List Nat} (hs : StrictlySorted U) :
    chiEvalX x inI inJ f U = chiEvalX x inI inJ f (filterPred (fun z => inI z || inJ z) U) := by
  induction U generalizing f with
  | nil => rfl
  | cons hd xs ih =>
    have hst : StrictlySorted xs := strictlySorted_tail hs
    have hnot_hd : memNat hd xs = false := strictlySorted_not_mem_tail hs
    simp only [chiEvalX, filterPred]
    by_cases hxeq : (hd == x) = true
    · have hhd : hd = x := eq_of_beq hxeq
      subst hhd
      rw [ite_eq_left hxeq]
      by_cases hI : inI hd = true
      · by_cases hJ : inJ hd = true
        · simp only [hI, hJ, Bool.and_self, Bool.or_self, ite_true, chiEvalX, hxeq]
          rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs]
        · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
          simp only [hI, hJf, Bool.and_false, Bool.true_or, Bool.false_eq_true, ite_true, ite_false, chiEvalX, hxeq]
          rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs]
      · have hIf : inI hd = false := Bool.eq_false_iff.mpr hI
        by_cases hJ : inJ hd = true
        · simp only [hIf, hJ, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, chiEvalX, hxeq]
          rw [chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs]
        · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
          simp only [hIf, hJf, Bool.and_self, Bool.or_self, Bool.false_eq_true, ite_false, Int.one_mul]
          have hnot_f : memNat hd (filterPred (fun z => inI z || inJ z) xs) = false := by
            rw [memNat_filterPred, hnot_hd, Bool.and_false]
          rw [chiEvalX_not_mem hf_mem hnot_f, ← chiEval_skip_extra inI inJ (fun S => f (hd :: S)) xs]
    · rw [ite_eq_right hxeq]
      have hf' : ∀ A B, (∀ z, memNat z A = memNat z B) → f (hd :: A) = f (hd :: B) := by
        intro A B hAB; apply hf_mem; intro z; simp only [memNat, hAB z]
      by_cases hI : inI hd = true
      · by_cases hJ : inJ hd = true
        · simp only [hI, hJ, Bool.true_or, ite_true, chiEvalX, hxeq, Bool.false_eq_true, ite_false]
          rw [ih hf' hst, ih hf_mem hst]
        · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
          simp only [hI, hJf, Bool.true_or, ite_true, chiEvalX, hxeq, Bool.false_eq_true, ite_false]
          rw [ih hf' hst, ih hf_mem hst]
      · have hIf : inI hd = false := Bool.eq_false_iff.mpr hI
        by_cases hJ : inJ hd = true
        · simp only [hIf, hJ, Bool.false_or, ite_true, chiEvalX, hxeq, Bool.false_eq_true, ite_false]
          rw [ih hf' hst, ih hf_mem hst]
        · have hJf : inJ hd = false := Bool.eq_false_iff.mpr hJ
          simp only [hIf, hJf, Bool.false_or, Bool.false_eq_true, ite_false]
          exact ih hf_mem hst

/-- Universal `sumSub` factorization for `chiEvalX`. -/
private theorem sumSub_chiEvalX (x : Nat) (inK inL : Nat → Bool) (U : List Nat) (hs : StrictlySorted U)
    (f : List Nat → Int) (hf_mem : ∀ A B, (∀ z, memNat z A = memNat z B) → f A = f B) :
    sumSub inK U (fun inI => sumSub inL U (fun inJ => chiEvalX x inI inJ f U)) =
    pow17 (countBoth inK inL U + (if memNat x (filterPred (fun z => inK z || inL z) U) then 1 else 0)) *
      f (x :: filterPred (fun z => inK z || inL z) U) := by
  induction U generalizing f with
  | nil => simp [sumSub, chiEvalX, countBoth, filterPred, memNat, pow17]
  | cons hd xs ih =>
    have hnot : memNat hd xs = false := strictlySorted_not_mem_tail hs
    have hst : StrictlySorted xs := strictlySorted_tail hs
    have hupd_chi : ∀ (b1 b2 : Bool) (p q : Nat → Bool) (g : List Nat → Int),
        chiEval (fun y => if y == hd then b1 else p y) (fun y => if y == hd then b2 else q y) g xs =
        chiEval p q g xs := by
      intro b1 b2 p q g
      apply chiEval_congr_pred
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true => have heq : z = hd := eq_of_beq hzx; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true => have heq : z = hd := eq_of_beq hzx; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro _; rfl
    have hupd_chiX : ∀ (b1 b2 : Bool) (p q : Nat → Bool) (g : List Nat → Int),
        chiEvalX x (fun y => if y == hd then b1 else p y) (fun y => if y == hd then b2 else q y) g xs =
        chiEvalX x p q g xs := by
      intro b1 b2 p q g
      apply chiEvalX_congr_pred
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true => have heq : z = hd := eq_of_beq hzx; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro z hz
        have hne : (z == hd) = false := by
          cases hzx : (z == hd) with
          | false => rfl
          | true => have heq : z = hd := eq_of_beq hzx; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      · intro _; rfl
    by_cases hxeq : (hd == x) = true
    · have hhd : hd = x := eq_of_beq hxeq
      subst hhd
      have hnot_fxs : memNat hd (filterPred (fun z => inK z || inL z) xs) = false := by
        rw [memNat_filterPred, hnot, Bool.and_false]
      have evalPairX : ∀ (b1 b2 : Bool),
          sumSub inK xs (fun p => sumSub inL xs (fun q =>
            chiEvalX hd (fun y => if y == hd then b1 else p y)
                        (fun y => if y == hd then b2 else q y) f (hd :: xs))) =
          (if b1 && b2 then (256 : Int) else if b1 || b2 then 16 else 1) *
            (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs)) := by
        intro b1 b2
        have hsimp : ∀ p q,
            chiEvalX hd (fun y => if y == hd then b1 else p y)
                        (fun y => if y == hd then b2 else q y) f (hd :: xs) =
            (if b1 && b2 then (256 : Int) else if b1 || b2 then 16 else 1) *
              chiEval p q (fun S => f (hd :: S)) xs := by
          intro p q
          simp only [chiEvalX, beq_self_eq_true, ite_true]
          rw [hupd_chi b1 b2 p q]
        rw [sumSub_congr _ _ _ _ (fun p => sumSub_congr _ _ _ _ (fun q => hsimp p q)),
            sumSub_congr _ _ _ _ (fun _ => sumSub_mul_left _ _ _ _), sumSub_mul_left,
            sumSub_chiEval inK inL xs hst (fun S => f (hd :: S))]
      dsimp only [sumSub, countBoth, filterPred]
      have hf_dup : f (hd :: hd :: filterPred (fun z => inK z || inL z) xs) =
          f (hd :: filterPred (fun z => inK z || inL z) xs) := by
        apply hf_mem; intro z; simp only [memNat]; cases (z == hd) <;> rfl
      by_cases hKx : inK hd = true
      · by_cases hLx : inL hd = true
        · rw [ite_eq_left hKx]
          simp only [hKx, hLx, Bool.and_true, Bool.or_true, ite_true, memNat, beq_self_eq_true, Bool.true_or, hf_dup]
          rw [sumSub_add, sumSub_add, evalPairX true true, evalPairX true false, evalPairX false true, evalPairX false false]
          simp only [Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
                     Bool.false_eq_true, ite_true, ite_false]
          have hexp : 1 + countBoth inK inL xs + 1 = countBoth inK inL xs + 2 := by omega
          rw [hexp]
          have hp2 : pow17 (countBoth inK inL xs + 2) = 289 * pow17 (countBoth inK inL xs) := by
            have h1 : pow17 (countBoth inK inL xs + 2) = pow17 (2 + countBoth inK inL xs) := by congr 1; omega
            rw [h1, pow17_add]; rfl
          rw [hp2]
          have h289 : 289 * pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs) =
              289 * (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs)) := by ac_rfl
          rw [h289]; omega
        · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
          rw [ite_eq_left hKx]
          simp only [hKx, hLf, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_true, ite_false,
                     Nat.zero_add, memNat, beq_self_eq_true, Bool.true_or, hf_dup]
          rw [evalPairX true false, evalPairX false false]
          simp only [Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_true, ite_false]
          have hp1 : pow17 (countBoth inK inL xs + 1) = 17 * pow17 (countBoth inK inL xs) := rfl
          rw [hp1]
          have h17 : 17 * pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs) =
              17 * (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs)) := by ac_rfl
          rw [h17]; omega
      · have hKf : inK hd = false := Bool.eq_false_iff.mpr hKx
        by_cases hLx : inL hd = true
        · rw [ite_eq_right hKx]
          simp only [hKf, hLx, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false,
                     Nat.zero_add, memNat, beq_self_eq_true, Bool.true_or, hf_dup]
          rw [sumSub_add, evalPairX false true, evalPairX false false]
          simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false]
          have hp1 : pow17 (countBoth inK inL xs + 1) = 17 * pow17 (countBoth inK inL xs) := rfl
          rw [hp1]
          have h17 : 17 * pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs) =
              17 * (pow17 (countBoth inK inL xs) * f (hd :: filterPred (fun z => inK z || inL z) xs)) := by ac_rfl
          rw [h17]; omega
        · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
          rw [ite_eq_right hKx]
          simp only [hKf, hLf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false,
                     Nat.zero_add, Nat.add_zero, hnot_fxs]
          rw [evalPairX false false]
          simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Int.one_mul]
    · have hne_xhd : (x == hd) = false := by
        cases h : (x == hd) with
        | false => rfl
        | true => have heq : x = hd := eq_of_beq h; subst heq; simp at hxeq
      have hf' : ∀ A B, (∀ z, memNat z A = memNat z B) → f (hd :: A) = f (hd :: B) := by
        intro A B hAB; apply hf_mem; intro z; simp only [memNat, hAB z]
      let expTail := countBoth inK inL xs + (if memNat x (filterPred (fun z => inK z || inL z) xs) then 1 else 0)
      let T := pow17 expTail * f (x :: hd :: filterPred (fun z => inK z || inL z) xs)
      let S := pow17 expTail * f (x :: filterPred (fun z => inK z || inL z) xs)
      have hswap_f : f (hd :: x :: filterPred (fun z => inK z || inL z) xs) =
          f (x :: hd :: filterPred (fun z => inK z || inL z) xs) := by
        apply hf_mem; intro z; simp only [memNat]; cases (z == hd) <;> cases (z == x) <;> rfl
      have evalPair : ∀ (b1 b2 : Bool),
          sumSub inK xs (fun p => sumSub inL xs (fun q =>
            chiEvalX x (fun y => if y == hd then b1 else p y)
                       (fun y => if y == hd then b2 else q y) f (hd :: xs))) =
          match b1, b2 with
          | false, false => S
          | true,  false => T - S
          | false, true  => T - S
          | true,  true  => 15 * T + S := by
        intro b1 b2
        have hsimp : ∀ p q,
            chiEvalX x (fun y => if y == hd then b1 else p y)
                       (fun y => if y == hd then b2 else q y) f (hd :: xs) =
            match b1, b2 with
            | false, false => chiEvalX x p q f xs
            | true,  false => chiEvalX x p q (fun U' => f (hd :: U')) xs - chiEvalX x p q f xs
            | false, true  => chiEvalX x p q (fun U' => f (hd :: U')) xs - chiEvalX x p q f xs
            | true,  true  => 15 * chiEvalX x p q (fun U' => f (hd :: U')) xs + chiEvalX x p q f xs := by
          intro p q
          simp only [chiEvalX, hxeq, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
          rw [hupd_chiX b1 b2 p q, hupd_chiX b1 b2 p q]
          cases b1 <;> cases b2 <;> rfl
        rw [sumSub_congr _ _ _ _ (fun p => sumSub_congr _ _ _ _ (fun q => hsimp p q))]
        cases b1 <;> cases b2
        · exact ih hst f hf_mem
        · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub, ih hst _ hf', ih hst f hf_mem]
          dsimp only [T, S, expTail]; rw [hswap_f]
        · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub, ih hst _ hf', ih hst f hf_mem]
          dsimp only [T, S, expTail]; rw [hswap_f]
        · rw [sumSub_congr _ _ _ _ (fun _ => sumSub_add _ _ _ _), sumSub_add,
              sumSub_congr _ _ _ _ (fun _ => sumSub_mul_left _ _ _ _), sumSub_mul_left,
              ih hst _ hf', ih hst f hf_mem]
          dsimp only [T, S, expTail]; rw [hswap_f]
      dsimp only [sumSub, countBoth, filterPred]
      by_cases hKx : inK hd = true
      · by_cases hLx : inL hd = true
        · rw [ite_eq_left hKx]
          simp only [hKx, hLx, Bool.and_true, Bool.or_true, ite_true, memNat, hne_xhd, Bool.false_or]
          rw [sumSub_add, sumSub_add, evalPair true true, evalPair true false, evalPair false true, evalPair false false]
          have hexp : 1 + countBoth inK inL xs + (if memNat x (filterPred (fun z => inK z || inL z) xs) = true then 1 else 0) =
              expTail + 1 := by dsimp only [expTail]; omega
          rw [hexp]; dsimp only [pow17, T]
          have h17 : 17 * pow17 expTail * f (x :: hd :: filterPred (fun z => inK z || inL z) xs) =
              17 * (pow17 expTail * f (x :: hd :: filterPred (fun z => inK z || inL z) xs)) := by ac_rfl
          rw [h17]; omega
        · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
          rw [ite_eq_left hKx]
          simp only [hKx, hLf, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_true, ite_false,
                     Nat.zero_add, memNat, hne_xhd, Bool.false_or]
          rw [evalPair true false, evalPair false false]
          dsimp only [T, S, expTail]; omega
      · have hKf : inK hd = false := Bool.eq_false_iff.mpr hKx
        by_cases hLx : inL hd = true
        · rw [ite_eq_right hKx]
          simp only [hKf, hLx, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false,
                     Nat.zero_add, memNat, hne_xhd, Bool.false_or]
          rw [sumSub_add, evalPair false true, evalPair false false]
          dsimp only [T, S, expTail]; omega
        · have hLf : inL hd = false := Bool.eq_false_iff.mpr hLx
          rw [ite_eq_right hKx]
          simp only [hKf, hLf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Nat.zero_add]
          exact evalPair false false

/-- Centered coordinates on Order-2 rows: `W2 N v I = ∑_{K ⊇ I, |K| ≤ 2} 17^{2 - |K|} v_K`. -/
def W2 (N : Nat) (v : Row2L3 → Int) (I : Row2L3) : Int :=
  sumRows2L3 N (fun K => if I.sub K then pow17 (2 - K.card) * v K else 0)

/-- Exact integer Bernoulli centered localizing matrix `bernLoc2`. -/
def bernLoc2 (a b c d : Nat) (I J : Row2L3) : Int :=
  let U := unionRow2L3 I J
  let inI := fun z => I.mem z
  let inJ := fun z => J.mem z
  51 * chiEval inI inJ (fun _ => 1) U
  - chiEvalX a inI inJ (fun _ => 1) U
  - chiEvalX b inI inJ (fun _ => 1) U
  - chiEvalX c inI inJ (fun _ => 1) U
  - chiEvalX d inI inJ (fun _ => 1) U

/-- Exact integer centered localizing perturbation matrix `deltaLoc2`. -/
def deltaLoc2 (a b c d : Nat) (I J : Row2L3) : Int :=
  let U := unionRow2L3 I J
  let inI := fun z => I.mem z
  let inJ := fun z => J.mem z
  51 * chiEval inI inJ f0 U
  - chiEvalX a inI inJ f0 U
  - chiEvalX b inI inJ f0 U
  - chiEvalX c inI inJ f0 U
  - chiEvalX d inI inJ f0 U

private def row2L3OfList : List Nat → Row2L3
  | [] => .empty
  | [a] => .one a
  | [a, b] => .two a b
  | _ => .empty

private theorem row2L3OfList_toList {L : List Nat} (hlen : L.length ≤ 2) :
    (row2L3OfList L).toList = L := by
  match L with
  | [] | [_] | [_, _] => rfl
  | _ :: _ :: _ :: _ => simp at hlen

private theorem strictlySorted_row2L3_toList {N : Nat} {R : Row2L3} (hR : R.valid N) :
    StrictlySorted R.toList := by
  cases R with
  | empty => trivial
  | one _ => trivial
  | two _ _ => exact ⟨hR.1, trivial⟩

private theorem memNat_row2L3_toList (z : Nat) (R : Row2L3) :
    memNat z R.toList = R.mem z := by
  cases R with
  | empty => rfl
  | one i => simp [Row2L3.toList, Row2L3.mem, memNat]
  | two a b => simp [Row2L3.toList, Row2L3.mem, memNat]

private theorem deltaLoc2_symm {N a b c d : Nat} {I J : Row2L3}
    (hI : I.valid N) (hJ : J.valid N) :
    deltaLoc2 a b c d I J = deltaLoc2 a b c d J I := by
  have hU : unionRow2L3 I J = unionRow2L3 J I := by
    apply strictlySorted_ext
      (strictlySorted_unionSorted (strictlySorted_row2L3_toList hJ))
      (strictlySorted_unionSorted (strictlySorted_row2L3_toList hI))
    intro z
    simp only [memNat_unionSorted]
    cases memNat z I.toList <;> cases memNat z J.toList <;> rfl
  unfold deltaLoc2; dsimp only
  rw [hU, chiEval_symm, chiEvalX_symm a, chiEvalX_symm b, chiEvalX_symm c, chiEvalX_symm d]

private theorem sumSub_eq_of_none (inK : Nat → Bool) (V : List Nat)
    (hnone : ∀ z, memNat z V = true → inK z = false) (g : (Nat → Bool) → Int) :
    sumSub inK V g = g (fun _ => false) := by
  induction V generalizing g with
  | nil => rfl
  | cons hd xs ih =>
    simp only [sumSub, hnone hd (by simp [memNat]), Bool.false_eq_true, ite_false]
    rw [ih (fun z hz => hnone z (by simp [memNat, hz]))]
    have hfn : (fun y => if y == hd then false else false) = (fun _ => false) := by
      funext y; cases (y == hd) <;> rfl
    rw [hfn]

private theorem filterPred_congr_mem {p q : Nat → Bool} {V : List Nat}
    (h : ∀ z, memNat z V = true → p z = q z) :
    filterPred p V = filterPred q V := by
  induction V with
  | nil => rfl
  | cons hd xs ih =>
    simp only [filterPred, h hd (by simp [memNat]), ih (fun z hz => h z (by simp [memNat, hz]))]

private theorem filterPred_false (V : List Nat) : filterPred (fun _ => false) V = [] := by
  induction V with | nil => rfl | cons _ xs ih => simp [filterPred, ih]

private theorem sumRows2L3_sub_eq_sumSub {N : Nat} {K : Row2L3} (hK : K.valid N)
    (U : List Nat) (hU : StrictlySorted U)
    (hKU : ∀ z, K.mem z = true → memNat z U = true)
    (G : Row2L3 → Int) :
    sumRows2L3 N (fun I => if I.sub K then G I else 0) =
    sumSub (fun x => K.mem x) U (fun inI => G (row2L3OfList (filterPred inI U))) := by
  cases K with
  | empty =>
    dsimp only [sumRows2L3]
    have h1 : sumRange N (fun i => if (Row2L3.one i).sub .empty then G (.one i) else 0) = 0 :=
      sumRange_eq_zero (fun _ _ => rfl)
    have h2 : sumPairs N (fun a b => if (Row2L3.two a b).sub .empty then G (.two a b) else 0) = 0 :=
      sumPairs_eq_zero (fun _ _ _ _ => rfl)
    rw [h1, h2]
    dsimp only [Row2L3.mem]
    rw [sumSub_eq_of_none _ U (fun _ _ => rfl), filterPred_false]
    simp [Row2L3.sub, row2L3OfList]
  | one u =>
    have huN : u < N := hK
    dsimp only [sumRows2L3]
    have h1 : sumRange N (fun i => if (Row2L3.one i).sub (.one u) then G (.one i) else 0) = G (.one u) := by
      have hc : ∀ i, i < N →
          (if (Row2L3.one i).sub (.one u) then G (.one i) else 0) = (if i = u then G (.one i) else 0) := by
        intro i _; by_cases h : i = u <;> simp [Row2L3.sub, Row2L3.mem, h]
      rw [sumRange_congr hc, sumRange_single huN]
    have h2 : sumPairs N (fun a b => if (Row2L3.two a b).sub (.one u) then G (.two a b) else 0) = 0 :=
      sumPairs_eq_zero (fun a b hab _ => by
        have hf : (Row2L3.two a b).sub (.one u) = false := by
          simp only [Row2L3.sub, Row2L3.mem, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
        rw [hf]; rfl)
    rw [h1, h2]
    have hss : ∀ (V : List Nat) (hV : StrictlySorted V), memNat u V = true →
        ∀ (pref : List Nat → List Nat),
        sumSub (fun x => x == u) V (fun inI => G (row2L3OfList (pref (filterPred inI V)))) =
        G (row2L3OfList (pref [u])) + G (row2L3OfList (pref [])) := by
      intro V hV huV pref
      induction V generalizing pref with
      | nil => simp [memNat] at huV
      | cons hd xs ih =>
        have hst := strictlySorted_tail hV
        have hnot := strictlySorted_not_mem_tail hV
        have hne_xs : ∀ z, memNat z xs = true → (z == hd) = false := by
          intro z hz
          cases h : (z == hd) with
          | false => rfl
          | true => have heq := eq_of_beq h; subst heq; rw [hnot] at hz; cases hz
        simp only [sumSub]
        by_cases hhd : hd = u
        · subst hhd
          simp only [beq_self_eq_true, ite_true]
          rw [sumSub_eq_of_none _ xs hne_xs, sumSub_eq_of_none _ xs hne_xs]
          have hfpT : filterPred (fun y => if y == hd then true else false) (hd :: xs) = [hd] := by
            simp only [filterPred, beq_self_eq_true, ite_true]
            rw [filterPred_congr_mem (q := fun _ => false) (fun z hz => by simp [hne_xs z hz]), filterPred_false]
          have hfpF : filterPred (fun y => if y == hd then false else false) (hd :: xs) = [] := by
            rw [filterPred_congr_mem (q := fun _ => false) (fun z _ => by cases (z == hd) <;> rfl), filterPred_false]
          rw [hfpT, hfpF]
        · have hne : (hd == u) = false := beq_false_of_ne hhd
          simp only [hne, Bool.false_eq_true, ite_false]
          have hu_xs : memNat u xs = true := by
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at huV
            rcases huV with h | h
            · exact False.elim (hhd h.symm)
            · exact h
          have hrew : ∀ p : Nat → Bool,
              filterPred (fun y => if y == hd then false else p y) (hd :: xs) = filterPred p xs := fun p => by
            simp only [filterPred, beq_self_eq_true]
            exact filterPred_congr_mem (fun z hz => by simp [hne_xs z hz])
          rw [sumSub_congr _ _ _ _ (fun p => by rw [hrew p])]
          exact ih hst hu_xs pref
    have hmemU : memNat u U = true := hKU u (by simp [Row2L3.mem])
    have heq := hss U hU hmemU id
    dsimp only [id] at heq
    dsimp only [Row2L3.mem]
    rw [heq]; simp [Row2L3.sub, row2L3OfList]; omega
  | two u v =>
    obtain ⟨huv, hvN⟩ := hK
    have huN : u < N := Nat.lt_trans huv hvN
    have hne_uv : (u == v) = false := beq_false_of_ne (by omega)
    have hne_vu : (v == u) = false := beq_false_of_ne (by omega)
    dsimp only [sumRows2L3]
    have h1 : sumRange N (fun i => if (Row2L3.one i).sub (.two u v) then G (.one i) else 0) =
        G (.one u) + G (.one v) := by
      have hc : ∀ i, i < N →
          (if (Row2L3.one i).sub (.two u v) then G (.one i) else 0) =
          (if i = u then G (.one i) else 0) + (if i = v then G (.one i) else 0) := by
        intro i _
        by_cases hiu : i = u
        · subst hiu; simp [Row2L3.sub, Row2L3.mem, hne_uv]; omega
        · by_cases hiv : i = v
          · subst hiv; simp [Row2L3.sub, Row2L3.mem, hne_vu]; omega
          · have f1 : (i == u) = false := beq_false_of_ne hiu
            have f2 : (i == v) = false := beq_false_of_ne hiv
            simp [Row2L3.sub, Row2L3.mem, f1, f2, hiu, hiv]
      rw [sumRange_congr hc, sumRange_add_fn, sumRange_single huN, sumRange_single hvN]
    have h2 : sumPairs N (fun a b => if (Row2L3.two a b).sub (.two u v) then G (.two a b) else 0) =
        G (.two u v) := by
      have hc : ∀ a b, a < b → b < N →
          (if (Row2L3.two a b).sub (.two u v) then G (.two a b) else 0) =
          (if a = u ∧ b = v then G (.two a b) else 0) := by
        intro a b hab _
        by_cases h : a = u ∧ b = v
        · obtain ⟨rfl, rfl⟩ := h; simp [Row2L3.sub, Row2L3.mem]
        · have hf : (Row2L3.two a b).sub (.two u v) = false := by
            simp only [Row2L3.sub, Row2L3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            omega
          rw [hf, ite_eq_right h]; rfl
      rw [sumPairs_congr hc, sumPairs_single huv hvN]
    rw [h1, h2]
    have hss1 : ∀ (w : Nat) (V : List Nat) (hV : StrictlySorted V), memNat w V = true →
        (∀ z, memNat z V = true → z ≠ w → (z == u || z == v) = false) →
        (w == u || w == v) = true →
        ∀ (pref : List Nat → List Nat),
        sumSub (fun x => x == u || x == v) V (fun inI => G (row2L3OfList (pref (filterPred inI V)))) =
        G (row2L3OfList (pref [w])) + G (row2L3OfList (pref [])) := by
      intro w V hV hwV honly hwin pref
      induction V generalizing pref with
      | nil => simp [memNat] at hwV
      | cons hd xs ih =>
        have hst := strictlySorted_tail hV
        have hnot := strictlySorted_not_mem_tail hV
        have hne_xs : ∀ z, memNat z xs = true → (z == hd) = false := by
          intro z hz
          cases h : (z == hd) with
          | false => rfl
          | true => have heq := eq_of_beq h; subst heq; rw [hnot] at hz; cases hz
        simp only [sumSub]
        by_cases hhd : hd = w
        · subst hhd
          rw [ite_eq_left hwin]
          have hnone : ∀ z, memNat z xs = true → (z == u || z == v) = false := by
            intro z hz
            have hne : z ≠ hd := by intro heq; subst heq; rw [hnot] at hz; cases hz
            exact honly z (by simp [memNat, hz]) hne
          rw [sumSub_eq_of_none _ xs hnone, sumSub_eq_of_none _ xs hnone]
          have hfpT : filterPred (fun y => if y == hd then true else false) (hd :: xs) = [hd] := by
            simp only [filterPred, beq_self_eq_true, ite_true]
            rw [filterPred_congr_mem (q := fun _ => false) (fun z hz => by simp [hne_xs z hz]), filterPred_false]
          have hfpF : filterPred (fun y => if y == hd then false else false) (hd :: xs) = [] := by
            rw [filterPred_congr_mem (q := fun _ => false) (fun z _ => by cases (z == hd) <;> rfl), filterPred_false]
          rw [hfpT, hfpF]
        · have hf_hd : (hd == u || hd == v) = false := honly hd (by simp [memNat]) hhd
          rw [ite_eq_right (by rw [hf_hd]; exact Bool.false_ne_true)]
          have hw_xs : memNat w xs = true := by
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hwV
            rcases hwV with h | h
            · exact False.elim (hhd h.symm)
            · exact h
          have hrew : ∀ p : Nat → Bool,
              filterPred (fun y => if y == hd then false else p y) (hd :: xs) = filterPred p xs := fun p => by
            simp only [filterPred, beq_self_eq_true]
            exact filterPred_congr_mem (fun z hz => by simp [hne_xs z hz])
          rw [sumSub_congr _ _ _ _ (fun p => by rw [hrew p])]
          exact ih hst hw_xs (fun z hz => honly z (by simp [memNat, hz])) pref
    have hss2 : ∀ (V : List Nat) (hV : StrictlySorted V), memNat u V = true → memNat v V = true →
        ∀ (pref : List Nat → List Nat),
        sumSub (fun x => x == u || x == v) V (fun inI => G (row2L3OfList (pref (filterPred inI V)))) =
        G (row2L3OfList (pref [u, v])) + G (row2L3OfList (pref [u])) +
        G (row2L3OfList (pref [v])) + G (row2L3OfList (pref [])) := by
      intro V hV huV hvV pref
      induction V generalizing pref with
      | nil => simp [memNat] at huV
      | cons hd xs ih =>
        have hst := strictlySorted_tail hV
        have hnot := strictlySorted_not_mem_tail hV
        have hne_xs : ∀ z, memNat z xs = true → (z == hd) = false := by
          intro z hz
          cases h : (z == hd) with
          | false => rfl
          | true => have heq := eq_of_beq h; subst heq; rw [hnot] at hz; cases hz
        simp only [sumSub]
        by_cases hhd_u : hd = u
        · subst hhd_u
          have hwin : (hd == hd || hd == v) = true := by simp
          rw [ite_eq_left hwin]
          have hv_xs : memNat v xs = true := by
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hvV
            rcases hvV with h | h
            · omega
            · exact h
          have honly_v : ∀ z, memNat z xs = true → z ≠ v → (z == hd || z == v) = false := by
            intro z hz hzv
            have hzu : z ≠ hd := by intro heq; subst heq; rw [hnot] at hz; cases hz
            simp [beq_false_of_ne hzu, beq_false_of_ne hzv]
          have hrewT : ∀ p : Nat → Bool,
              filterPred (fun y => if y == hd then true else p y) (hd :: xs) = hd :: filterPred p xs := fun p => by
            simp only [filterPred, beq_self_eq_true, ite_true]
            congr 1; exact filterPred_congr_mem (fun z hz => by simp [hne_xs z hz])
          have hrewF : ∀ p : Nat → Bool,
              filterPred (fun y => if y == hd then false else p y) (hd :: xs) = filterPred p xs := fun p => by
            simp only [filterPred, beq_self_eq_true]
            exact filterPred_congr_mem (fun z hz => by simp [hne_xs z hz])
          have hsT : sumSub (fun x => x == hd || x == v) xs
              (fun p => G (row2L3OfList (pref (filterPred (fun y => if y == hd then true else p y) (hd :: xs))))) =
              sumSub (fun x => x == hd || x == v) xs (fun p => G (row2L3OfList (pref (hd :: filterPred p xs)))) :=
            sumSub_congr _ _ _ _ (fun p => by rw [hrewT p])
          have hsF : sumSub (fun x => x == hd || x == v) xs
              (fun p => G (row2L3OfList (pref (filterPred (fun y => if y == hd then false else p y) (hd :: xs))))) =
              sumSub (fun x => x == hd || x == v) xs (fun p => G (row2L3OfList (pref (filterPred p xs)))) :=
            sumSub_congr _ _ _ _ (fun p => by rw [hrewF p])
          rw [hsT, hsF,
              hss1 v xs hst hv_xs honly_v (by simp) (fun L => pref (hd :: L)),
              hss1 v xs hst hv_xs honly_v (by simp) pref]
          omega
        · have hhd_v : hd ≠ v := by
            intro heq; subst heq
            have hu_xs : memNat u xs = true := by
              simp only [memNat, Bool.or_eq_true, beq_iff_eq] at huV
              rcases huV with h | h
              · omega
              · exact h
            have := strictlySorted_head_lt hV hu_xs; omega
          have hf_hd : (hd == u || hd == v) = false := by
            simp [beq_false_of_ne hhd_u, beq_false_of_ne hhd_v]
          rw [ite_eq_right (by rw [hf_hd]; exact Bool.false_ne_true)]
          have hu_xs : memNat u xs = true := by
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at huV
            rcases huV with h | h
            · exact False.elim (hhd_u h.symm)
            · exact h
          have hv_xs : memNat v xs = true := by
            simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hvV
            rcases hvV with h | h
            · exact False.elim (hhd_v h.symm)
            · exact h
          have hrewF : ∀ p : Nat → Bool,
              filterPred (fun y => if y == hd then false else p y) (hd :: xs) = filterPred p xs := fun p => by
            simp only [filterPred, beq_self_eq_true]
            exact filterPred_congr_mem (fun z hz => by simp [hne_xs z hz])
          rw [sumSub_congr _ _ _ _ (fun p => by rw [hrewF p])]
          exact ih hst hu_xs hv_xs pref
    have huU : memNat u U = true := hKU u (by simp [Row2L3.mem])
    have hvU : memNat v U = true := hKU v (by simp [Row2L3.mem])
    have heq := hss2 U hU huU hvU id
    dsimp only [id] at heq
    dsimp only [Row2L3.mem]
    rw [heq]; simp [Row2L3.sub, row2L3OfList]; omega

/-- Exact pairwise centered-basis synthesis for `loc2H4Mat (muL3H4 N)`. -/
private theorem sumRows2L3_sub_centered_eq_loc2H4 {N a b c d : Nat} {K L : Row2L3}
    (hK : K.valid N) (hL : L.valid N) :
    8 * 17 * pow17 (4 - K.card - L.card) *
      sumRows2L3 N (fun I => if I.sub K then
        sumRows2L3 N (fun J => if J.sub L then bernLoc2 a b c d I J + deltaLoc2 a b c d I J else 0)
      else 0) =
    loc2H4Mat (muL3H4 N) a b c d K L := by
  let U := unionRow2L3 K L
  have hU : StrictlySorted U := strictlySorted_unionSorted (strictlySorted_row2L3_toList hL)
  have hKU : ∀ z, K.mem z = true → memNat z U = true := by
    intro z hz; unfold U unionRow2L3
    rw [memNat_unionSorted, memNat_row2L3_toList]; simp [hz]
  have hLU : ∀ z, L.mem z = true → memNat z U = true := by
    intro z hz; unfold U unionRow2L3
    rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList]; simp [hz]
  have hKlen : K.toList.length ≤ 2 := by cases K <;> simp [Row2L3.toList]
  have hLlen : L.toList.length ≤ 2 := by cases L <;> simp [Row2L3.toList]
  have hKcard : K.toList.length = K.card := by cases K <;> rfl
  have hLcard : L.toList.length = L.card := by cases L <;> rfl
  rw [sumRows2L3_sub_eq_sumSub hK U hU hKU]
  have hinner : ∀ inI : Nat → Bool,
      sumRows2L3 N (fun J => if J.sub L then
        bernLoc2 a b c d (row2L3OfList (filterPred inI U)) J
        + deltaLoc2 a b c d (row2L3OfList (filterPred inI U)) J
      else 0) =
      sumSub (fun x => L.mem x) U (fun inJ =>
        bernLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U))
        + deltaLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U))) :=
    fun inI => sumRows2L3_sub_eq_sumSub hL U hU hLU _
  rw [sumSub_congr _ _ _ _ hinner]
  have hfiltK_len : (filterPred (fun x => K.mem x) U).length ≤ 2 := by
    have heq : filterPred (fun x => K.mem x) U = K.toList :=
      strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row2L3_toList hK)
        (fun z => by rw [memNat_filterPred, memNat_row2L3_toList]; cases h : K.mem z <;> simp [h, hKU])
    rw [heq]; exact hKlen
  have hfiltL_len : (filterPred (fun x => L.mem x) U).length ≤ 2 := by
    have heq : filterPred (fun x => L.mem x) U = L.toList :=
      strictlySorted_ext (strictlySorted_filterPred _ hU) (strictlySorted_row2L3_toList hL)
        (fun z => by rw [memNat_filterPred, memNat_row2L3_toList]; cases h : L.mem z <;> simp [h, hLU])
    rw [heq]; exact hLlen
  let g1 : List Nat → Int := fun S => 1 + f0 S
  have hg1_mem : ∀ A B, (∀ z, memNat z A = memNat z B) → g1 A = g1 B := fun A B h => by
    dsimp only [g1]; rw [f0_congr_mem h]
  have hpoint : ∀ (inI inJ : Nat → Bool),
      (∀ z, inI z = true → K.mem z = true ∧ memNat z U = true) →
      (∀ z, inJ z = true → L.mem z = true ∧ memNat z U = true) →
      bernLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U))
      + deltaLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U)) =
      51 * chiEval inI inJ g1 U
      - chiEvalX a inI inJ g1 U - chiEvalX b inI inJ g1 U
      - chiEvalX c inI inJ g1 U - chiEvalX d inI inJ g1 U := by
    intro inI inJ hIK hJL
    let I := row2L3OfList (filterPred inI U)
    let J := row2L3OfList (filterPred inJ U)
    have hIlen : (filterPred inI U).length ≤ 2 :=
      Nat.le_trans (filterPred_sub_length U (fun x hx => (hIK x hx).1)) hfiltK_len
    have hJlen : (filterPred inJ U).length ≤ 2 :=
      Nat.le_trans (filterPred_sub_length U (fun x hx => (hJL x hx).1)) hfiltL_len
    have hImem : ∀ z, I.mem z = inI z := by
      intro z; rw [← memNat_row2L3_toList, row2L3OfList_toList hIlen, memNat_filterPred]
      cases hz : inI z <;> simp [hz, hIK]
    have hJmem : ∀ z, J.mem z = inJ z := by
      intro z; rw [← memNat_row2L3_toList, row2L3OfList_toList hJlen, memNat_filterPred]
      cases hz : inJ z <;> simp [hz, hJL]
    have hUij : unionRow2L3 I J = filterPred (fun x => inI x || inJ x) U := by
      have hJs : StrictlySorted J.toList := by rw [row2L3OfList_toList hJlen]; exact strictlySorted_filterPred _ hU
      apply strictlySorted_ext (strictlySorted_unionSorted hJs) (strictlySorted_filterPred _ hU)
      intro z
      simp only [memNat_unionSorted, memNat_row2L3_toList, memNat_filterPred, hImem z, hJmem z]
      cases h1 : inI z with
      | true => simp [(hIK z h1).2]
      | false =>
        cases h2 : inJ z with
        | true => simp [(hJL z h2).2]
        | false => simp
    have hc_main : chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)
        + chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J) =
        chiEval inI inJ g1 U := by
      rw [← chiEval_add, hUij,
          chiEval_congr_pred (fun z _ => hImem z) (fun z _ => hJmem z) (fun _ => rfl),
          ← chiEval_skip_extra inI inJ g1 U]
    have hc_x : ∀ x : Nat,
        chiEvalX x (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)
        + chiEvalX x (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J) =
        chiEvalX x inI inJ g1 U := by
      intro x
      rw [← chiEvalX_add, hUij,
          chiEvalX_congr_pred (fun z _ => hImem z) (fun z _ => hJmem z) (fun _ => rfl),
          ← chiEvalX_skip_extra inI inJ hg1_mem hU]
    dsimp only [bernLoc2, deltaLoc2]
    dsimp only [I, J] at hc_main hc_x
    have ha := hc_x a; have hb := hc_x b; have hc := hc_x c; have hd := hc_x d
    omega
  have hsum_eq :
      sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ =>
        bernLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U))
        + deltaLoc2 a b c d (row2L3OfList (filterPred inI U)) (row2L3OfList (filterPred inJ U)))) =
      sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ =>
        51 * chiEval inI inJ g1 U
        - chiEvalX a inI inJ g1 U - chiEvalX b inI inJ g1 U
        - chiEvalX c inI inJ g1 U - chiEvalX d inI inJ g1 U)) := by
    apply sumSub_congr_supported; intro inI hIK
    apply sumSub_congr_supported; intro inJ hJL
    exact hpoint inI inJ hIK hJL
  rw [hsum_eq]
  have hsplit :
      sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ =>
        51 * chiEval inI inJ g1 U
        - chiEvalX a inI inJ g1 U - chiEvalX b inI inJ g1 U
        - chiEvalX c inI inJ g1 U - chiEvalX d inI inJ g1 U)) =
      51 * sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEval inI inJ g1 U))
      - sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEvalX a inI inJ g1 U))
      - sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEvalX b inI inJ g1 U))
      - sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEvalX c inI inJ g1 U))
      - sumSub (fun x => K.mem x) U (fun inI => sumSub (fun x => L.mem x) U (fun inJ => chiEvalX d inI inJ g1 U)) := by
    rw [sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub,
        sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub,
        sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub,
        sumSub_congr _ _ _ _ (fun _ => sumSub_sub _ _ _ _), sumSub_sub,
        sumSub_congr _ _ _ _ (fun _ => sumSub_mul_left _ _ _ _), sumSub_mul_left]
  rw [hsplit, sumSub_chiEval _ _ U hU g1,
      sumSub_chiEvalX a _ _ U hU g1 hg1_mem,
      sumSub_chiEvalX b _ _ U hU g1 hg1_mem,
      sumSub_chiEvalX c _ _ U hU g1 hg1_mem,
      sumSub_chiEvalX d _ _ U hU g1 hg1_mem]
  have hfiltKL : filterPred (fun x => K.mem x || L.mem x) U = U := by
    apply strictlySorted_ext (strictlySorted_filterPred _ hU) hU
    intro z; rw [memNat_filterPred]
    cases h : memNat z U with
    | false => simp
    | true =>
      have hor : (K.mem z || L.mem z) = true := by
        unfold U unionRow2L3 at h
        rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList] at h; exact h
      simp [hor]
  rw [hfiltKL]
  have hcb_eq : countBoth (fun x => K.mem x) (fun x => L.mem x) U =
      countBoth (fun x => memNat x K.toList) (fun x => memNat x L.toList) (unionSorted K.toList L.toList) := by
    have h1 : ∀ V : List Nat,
        countBoth (fun x => K.mem x) (fun x => L.mem x) V =
        countBoth (fun x => memNat x K.toList) (fun x => memNat x L.toList) V := by
      intro V; induction V with
      | nil => rfl
      | cons x xs ih => simp only [countBoth, memNat_row2L3_toList, ih]
    exact h1 U
  have hlen_sum := length_unionSorted_add_inter K.toList L.toList
    (strictlySorted_row2L3_toList hK) (strictlySorted_row2L3_toList hL)
  rw [hKcard, hLcard] at hlen_sum
  have hUlen_le : U.length ≤ 4 := by
    have : U.length ≤ K.card + L.card := by unfold U unionRow2L3; omega
    have hKc : K.card ≤ 2 := by cases K <;> simp [Row2L3.card]
    have hLc : L.card ≤ 2 := by cases L <;> simp [Row2L3.card]
    omega
  have hterm_main :
      8 * 17 * pow17 (4 - K.card - L.card) * (51 * (pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) * g1 U)) =
      3 * muL3H4 N U := by
    rw [muL3H4_eq_f0 (by omega)]
    have hexp : 2 + (4 - K.card - L.card) + countBoth (fun x => K.mem x) (fun x => L.mem x) U = 6 - U.length := by
      rw [hcb_eq]; unfold U unionRow2L3 at hUlen_le ⊢
      have hKc : K.card ≤ 2 := by cases K <;> simp [Row2L3.card]
      have hLc : L.card ≤ 2 := by cases L <;> simp [Row2L3.card]
      omega
    have hp : 17 * 17 * pow17 (4 - K.card - L.card) * pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) =
        pow17 (6 - U.length) := by
      rw [← hexp, pow17_add, pow17_add]; dsimp only [pow17]; ac_rfl
    have h51 : (51 : Int) = 3 * 17 := rfl
    rw [h51]; dsimp only [g1]
    have hrew : 8 * 17 * pow17 (4 - K.card - L.card) * (3 * 17 * (pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U) * (1 + f0 U))) =
        3 * (8 * (17 * 17 * pow17 (4 - K.card - L.card) * pow17 (countBoth (fun x => K.mem x) (fun x => L.mem x) U)) * (1 + f0 U)) := by
      ac_rfl
    rw [hrew, hp]
  have hterm_x : ∀ x : Nat,
      8 * 17 * pow17 (4 - K.card - L.card) *
        (pow17 (countBoth (fun z => K.mem z) (fun z => L.mem z) U + (if memNat x U = true then 1 else 0)) * g1 (x :: U)) =
      muL3H4 N (unionSorted [x] U) := by
    intro x
    have hxs : StrictlySorted [x] := trivial
    have hlen_x := length_unionSorted_add_inter [x] U hxs hU
    have hcb_x : countBoth (fun z => memNat z [x]) (fun z => memNat z U) (unionSorted [x] U) =
        if memNat x U = true then 1 else 0 := by
      have h1 : ∀ V : List Nat, StrictlySorted V →
          countBoth (fun z => memNat z [x]) (fun z => memNat z U) V =
          if memNat x V = true ∧ memNat x U = true then 1 else 0 := by
        intro V hV; induction V with
        | nil => simp [countBoth, memNat]
        | cons y ys ihy =>
          have hst := strictlySorted_tail hV
          have hnot := strictlySorted_not_mem_tail hV
          dsimp only [countBoth]
          rw [ihy hst]
          by_cases hyx : y = x
          · subst hyx
            have hnot' : memNat y ys = false := hnot
            simp [memNat, hnot']
          · have hne : (y == x) = false := beq_false_of_ne hyx
            have hne2 : (x == y) = false := beq_false_of_ne (fun h => hyx h.symm)
            simp [memNat, hne, hne2]
      have hux : memNat x (unionSorted [x] U) = true := by rw [memNat_unionSorted]; simp [memNat]
      rw [h1 _ (strictlySorted_unionSorted hU)]; simp [hux]
    have hlen_ux : (unionSorted [x] U).length + (if memNat x U = true then 1 else 0) = 1 + U.length := by
      rw [← hcb_x]; exact hlen_x
    have hlen_le5 : (unionSorted [x] U).length ≤ 5 := by omega
    rw [muL3H4_eq_f0 hlen_le5]
    have hg_eq : g1 (x :: U) = 1 + f0 (unionSorted [x] U) := by
      dsimp only [g1]; congr 1
      apply f0_congr_mem; intro z; rw [memNat_unionSorted]; simp [memNat]
    rw [hg_eq]
    have hexp : 1 + (4 - K.card - L.card) +
        (countBoth (fun z => K.mem z) (fun z => L.mem z) U + (if memNat x U = true then 1 else 0)) =
        6 - (unionSorted [x] U).length := by
      rw [hcb_eq]; unfold U unionRow2L3 at hUlen_le hlen_ux hlen_le5 ⊢
      have hKc : K.card ≤ 2 := by cases K <;> simp [Row2L3.card]
      have hLc : L.card ≤ 2 := by cases L <;> simp [Row2L3.card]
      omega
    have hp : 17 * pow17 (4 - K.card - L.card) *
        pow17 (countBoth (fun z => K.mem z) (fun z => L.mem z) U + (if memNat x U = true then 1 else 0)) =
        pow17 (6 - (unionSorted [x] U).length) := by
      rw [← hexp, pow17_add (1 + (4 - K.card - L.card)), pow17_add 1]
      have h17 : pow17 1 = 17 := rfl
      rw [h17]
    have hrew : 8 * 17 * pow17 (4 - K.card - L.card) *
        (pow17 (countBoth (fun z => K.mem z) (fun z => L.mem z) U + (if memNat x U = true then 1 else 0)) * (1 + f0 (unionSorted [x] U))) =
        8 * (17 * pow17 (4 - K.card - L.card) *
          pow17 (countBoth (fun z => K.mem z) (fun z => L.mem z) U + (if memNat x U = true then 1 else 0))) * (1 + f0 (unionSorted [x] U)) := by
      ac_rfl
    rw [hrew, hp]
  dsimp only [loc2H4Mat]
  simp only [Int.mul_sub]
  rw [hterm_main, hterm_x a, hterm_x b, hterm_x c, hterm_x d]

/-- Exact global centered-basis quadratic form identity for `quadLoc2H4 N (muL3H4 N) a b c d v`! -/
theorem quadLoc2H4_muL3H4_eq_centered (N a b c d : Nat) (v : Row2L3 → Int) :
    quadLoc2H4 N (muL3H4 N) a b c d v =
    8 * 17 * sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
      W2 N v I * W2 N v J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) := by
  symm
  have hW : ∀ I J : Row2L3,
      W2 N v I * W2 N v J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J) =
      sumRows2L3 N (fun K => sumRows2L3 N (fun L =>
        (if I.sub K then pow17 (2 - K.card) * v K else 0) *
        (if J.sub L then pow17 (2 - L.card) * v L else 0) *
        (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) := by
    intro I J; unfold W2
    rw [← sumRows2L3_mul_sumRows2L3, ← sumRows2L3_mul_right]
    exact sumRows2L3_congr (fun K _ => (sumRows2L3_mul_right N _ _).symm)
  rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => hW I J))]
  have hswap1 : ∀ I : Row2L3,
      sumRows2L3 N (fun J => sumRows2L3 N (fun K => sumRows2L3 N (fun L =>
        (if I.sub K then pow17 (2 - K.card) * v K else 0) *
        (if J.sub L then pow17 (2 - L.card) * v L else 0) *
        (bernLoc2 a b c d I J + deltaLoc2 a b c d I J)))) =
      sumRows2L3 N (fun K => sumRows2L3 N (fun L => sumRows2L3 N (fun J =>
        (if I.sub K then pow17 (2 - K.card) * v K else 0) *
        (if J.sub L then pow17 (2 - L.card) * v L else 0) *
        (bernLoc2 a b c d I J + deltaLoc2 a b c d I J)))) := by
    intro I; rw [sumRows2L3_swap]
    exact sumRows2L3_congr (fun K _ => sumRows2L3_swap N _)
  rw [sumRows2L3_congr (fun I _ => hswap1 I), sumRows2L3_swap, ← sumRows2L3_mul_left]
  apply sumRows2L3_congr; intro K hK
  rw [sumRows2L3_swap, ← sumRows2L3_mul_left]
  apply sumRows2L3_congr; intro L hL
  have hKcard : K.card ≤ 2 := by cases K <;> simp [Row2L3.card]
  have hLcard : L.card ≤ 2 := by cases L <;> simp [Row2L3.card]
  have hfactor : ∀ I J : Row2L3,
      (if I.sub K then pow17 (2 - K.card) * v K else 0) *
      (if J.sub L then pow17 (2 - L.card) * v L else 0) *
      (bernLoc2 a b c d I J + deltaLoc2 a b c d I J) =
      (v K * v L * pow17 (4 - K.card - L.card)) *
      (if I.sub K then (if J.sub L then bernLoc2 a b c d I J + deltaLoc2 a b c d I J else 0) else 0) := by
    intro I J
    by_cases h1 : I.sub K = true
    · by_cases h2 : J.sub L = true
      · simp only [h1, h2, ite_true]
        have hp : pow17 (2 - K.card) * pow17 (2 - L.card) = pow17 (4 - K.card - L.card) := by
          rw [← pow17_add]; congr 1; omega
        rw [← hp]; ac_rfl
      · simp [h1, h2]
    · simp [h1]
  have hsimp :
      sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
        (if I.sub K then pow17 (2 - K.card) * v K else 0) *
        (if J.sub L then pow17 (2 - L.card) * v L else 0) *
        (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) =
      (v K * v L * pow17 (4 - K.card - L.card)) *
      sumRows2L3 N (fun I => if I.sub K then
        sumRows2L3 N (fun J => if J.sub L then bernLoc2 a b c d I J + deltaLoc2 a b c d I J else 0)
      else 0) := by
    rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => hfactor I J)),
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N _ _), sumRows2L3_mul_left]
    congr 1; apply sumRows2L3_congr; intro I _
    by_cases h1 : I.sub K = true
    · simp [h1]
    · rw [ite_eq_right h1]; dsimp only [sumRows2L3]
      rw [ite_eq_right h1, sumRange_eq_zero (fun _ _ => ite_eq_right h1),
          sumPairs_eq_zero (fun _ _ _ _ => ite_eq_right h1)]; rfl
  rw [hsimp]
  have hrew : 8 * 17 * (v K * v L * pow17 (4 - K.card - L.card) *
      sumRows2L3 N (fun I => if I.sub K then
        sumRows2L3 N (fun J => if J.sub L then bernLoc2 a b c d I J + deltaLoc2 a b c d I J else 0)
      else 0)) =
      v K * v L * (8 * 17 * pow17 (4 - K.card - L.card) *
      sumRows2L3 N (fun I => if I.sub K then
        sumRows2L3 N (fun J => if J.sub L then bernLoc2 a b c d I J + deltaLoc2 a b c d I J else 0)
      else 0)) := by ac_rfl
  rw [hrew, sumRows2L3_sub_centered_eq_loc2H4 hK hL]

/-! ## Section 3: Exact Zero-Fraction Integer SoS for the Bernoulli Localizing Form `bernLoc2` -/

private def pow16 : Nat → Int
  | 0 => 1
  | n + 1 => 16 * pow16 n

private def agreeOn (inI inJ : Nat → Bool) : List Nat → Bool
  | [] => true
  | hd :: xs => (inI hd == inJ hd) && agreeOn inI inJ xs

private theorem agreeOn_iff (inI inJ : Nat → Bool) (U : List Nat) :
    agreeOn inI inJ U = true ↔ ∀ z, memNat z U = true → inI z = inJ z := by
  induction U generalizing inI inJ with
  | nil => simp [agreeOn, memNat]
  | cons hd xs ih =>
    simp only [agreeOn, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ z hz
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with rfl | hz'
      · exact h1
      · exact h2 z hz'
    · intro h; exact ⟨h hd (by simp [memNat]), fun z hz => h z (by simp [memNat, hz])⟩

private def agreeModX (x : Nat) (inI inJ : Nat → Bool) : List Nat → Bool
  | [] => true
  | hd :: xs => ((hd == x) || (inI hd == inJ hd)) && agreeModX x inI inJ xs

private theorem agreeModX_iff (x : Nat) (inI inJ : Nat → Bool) (U : List Nat) :
    agreeModX x inI inJ U = true ↔ ∀ z, memNat z U = true → z ≠ x → inI z = inJ z := by
  induction U generalizing inI inJ with
  | nil => simp [agreeModX, memNat]
  | cons hd xs ih =>
    simp only [agreeModX, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ z hz hzx
      simp only [memNat, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with rfl | hz'
      · rcases h1 with rfl | heq
        · exact False.elim (hzx rfl)
        · exact heq
      · exact h2 z hz' hzx
    · intro h
      refine ⟨?_, fun z hz hzx => h z (by simp [memNat, hz]) hzx⟩
      by_cases hhd : hd = x
      · exact Or.inl hhd
      · exact Or.inr (h hd (by simp [memNat]) hhd)

private theorem chiEval_const1_eq_pow16 (inI inJ : Nat → Bool) :
    ∀ U : List Nat,
    chiEval inI inJ (fun _ => 1) U =
      if agreeOn inI inJ U = true then pow16 (countBoth inI inJ U) else 0
  | [] => by simp [chiEval, countBoth, pow16, agreeOn]
  | hd :: xs => by
    have ih := chiEval_const1_eq_pow16 inI inJ xs
    cases hI : inI hd <;> cases hJ : inJ hd
    · simp only [chiEval, countBoth, agreeOn, hI, hJ, beq_self_eq_true, Bool.true_and,
                 Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_add, ih]
    · simp [chiEval, agreeOn, hI, hJ]
    · simp [chiEval, agreeOn, hI, hJ]
    · simp only [chiEval, countBoth, agreeOn, hI, hJ, beq_self_eq_true, Bool.true_and,
                 Bool.and_self, ite_true, ih]
      cases agreeOn inI inJ xs with
      | false => simp
      | true =>
        simp only [ite_true]
        have heq : 1 + countBoth inI inJ xs = countBoth inI inJ xs + 1 := Nat.add_comm 1 _
        rw [heq]; dsimp only [pow16]; omega

private theorem chiEval_const1_row2 {N : Nat} {I J : Row2L3} (hI : I.valid N) (hJ : J.valid N) :
    chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J) =
    if I = J then pow16 I.card else 0 := by
  rw [chiEval_const1_eq_pow16]
  have hiff : agreeOn (fun z => I.mem z) (fun z => J.mem z) (unionRow2L3 I J) = true ↔ I = J := by
    rw [agreeOn_iff]
    constructor
    · intro hall
      have hlist : I.toList = J.toList := by
        apply strictlySorted_ext (strictlySorted_row2L3_toList hI) (strictlySorted_row2L3_toList hJ)
        intro z; rw [memNat_row2L3_toList, memNat_row2L3_toList]
        by_cases hm : memNat z (unionRow2L3 I J) = true
        · exact hall z hm
        · have h1 : I.mem z = false ∧ J.mem z = false := by
            unfold unionRow2L3 at hm
            rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList] at hm
            cases hi : I.mem z <;> cases hj : J.mem z <;> simp_all
          rw [h1.1, h1.2]
      cases I <;> cases J <;> simp [Row2L3.toList] at hlist <;> simp_all
    · intro h; subst h; intro _ _; rfl
  by_cases heq : I = J
  · subst heq
    rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl]
    congr 1
    have hU : unionRow2L3 I I = I.toList := by
      apply strictlySorted_ext
        (strictlySorted_unionSorted (strictlySorted_row2L3_toList hI))
        (strictlySorted_row2L3_toList hI)
      intro z; rw [memNat_unionSorted]; cases memNat z I.toList <;> rfl
    rw [hU]
    cases I with
    | empty => rfl
    | one a => simp [Row2L3.toList, Row2L3.card, Row2L3.mem, countBoth]
    | two a b =>
      have hab : a < b := hI.1
      have hne : (b == a) = false := beq_false_of_ne (by omega)
      simp [Row2L3.toList, Row2L3.card, Row2L3.mem, countBoth, hne]
  · rw [ite_eq_right (fun h => heq (hiff.mp h)), ite_eq_right heq]

/-- Helper for unordered pair lookup in `W : Row2L3 → Int`. -/
private def pairW (W : Row2L3 → Int) (u v : Nat) : Int :=
  if u < v then W (.two u v) else W (.two v u)

private theorem pairW_symm (W : Row2L3 → Int) {u v : Nat} (hne : u ≠ v) :
    pairW W u v = pairW W v u := by
  unfold pairW
  by_cases h : u < v
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

private theorem chiEvalX_const1_eq {x : Nat} (inI inJ : Nat → Bool) {U : List Nat}
    (hs : StrictlySorted U)
    (hsupp : ∀ z, inI z = true ∨ inJ z = true → memNat z U = true) :
    chiEvalX x inI inJ (fun _ => 1) U =
      if agreeModX x inI inJ U = true then
        (if inI x && inJ x then (256 : Int) else if inI x || inJ x then 16 else 1) *
        pow16 (countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) U)
      else 0 := by
  induction U generalizing inI inJ with
  | nil =>
    have hIf : inI x = false := by
      cases h : inI x with
      | false => rfl
      | true => have := hsupp x (Or.inl h); simp [memNat] at this
    have hJf : inJ x = false := by
      cases h : inJ x with
      | false => rfl
      | true => have := hsupp x (Or.inr h); simp [memNat] at this
    simp [chiEvalX, countBoth, pow16, agreeModX, hIf, hJf]
  | cons hd xs ih =>
    have hst : StrictlySorted xs := strictlySorted_tail hs
    have hnot : memNat hd xs = false := strictlySorted_not_mem_tail hs
    by_cases hxeq : (hd == x) = true
    · have hhd : hd = x := eq_of_beq hxeq
      subst hhd
      simp only [chiEvalX, hxeq, ite_true, countBoth, bne_self_eq_false, Bool.false_and,
                 Bool.and_self, agreeModX, Bool.true_or, Bool.true_and]
      rw [chiEval_const1_eq_pow16]
      have hcb : countBoth (fun z => (z != hd) && inI z) (fun z => (z != hd) && inJ z) xs =
          countBoth inI inJ xs := by
        have h1 : ∀ V : List Nat, memNat hd V = false →
            countBoth (fun z => (z != hd) && inI z) (fun z => (z != hd) && inJ z) V =
            countBoth inI inJ V := by
          intro V hV; induction V with
          | nil => rfl
          | cons y ys ihy =>
            simp only [memNat, Bool.or_eq_false_iff] at hV
            have hne : (y != hd) = true := by
              simp only [bne, Bool.not_eq_true']
              cases h : (y == hd) with
              | false => rfl
              | true => have heq := eq_of_beq h; subst heq; simp at hV
            simp only [countBoth, hne, Bool.true_and, ihy hV.2]
        exact h1 xs hnot
      have hag : agreeModX hd inI inJ xs = agreeOn inI inJ xs := by
        have h1 : ∀ V : List Nat, memNat hd V = false → agreeModX hd inI inJ V = agreeOn inI inJ V := by
          intro V hV; induction V with
          | nil => rfl
          | cons y ys ihy =>
            simp only [memNat, Bool.or_eq_false_iff] at hV
            have hne : (y == hd) = false := by
              cases h : (y == hd) with
              | false => rfl
              | true => have heq := eq_of_beq h; subst heq; simp at hV
            simp only [agreeModX, agreeOn, hne, Bool.false_or, ihy hV.2]
        exact h1 xs hnot
      rw [hcb, hag]
      cases agreeOn inI inJ xs <;> simp
    · have hne_hd : hd ≠ x := fun h => by subst h; simp at hxeq
      have hbne : (hd != x) = true := by simp [bne, beq_false_of_ne hne_hd]
      have hsupp_xs : ∀ z, (if z == hd then false else inI z) = true ∨ (if z == hd then false else inJ z) = true →
          memNat z xs = true := by
        intro z hz
        by_cases hzd : z = hd
        · subst hzd; simp at hz
        · have hne : (z == hd) = false := beq_false_of_ne hzd
          simp only [hne] at hz
          have hm := hsupp z hz
          simp only [memNat, hne, Bool.false_or] at hm; exact hm
      have hupdI : ∀ z, memNat z xs = true → (if z == hd then false else inI z) = inI z := by
        intro z hz
        have hne : (z == hd) = false := by
          cases h : (z == hd) with
          | false => rfl
          | true => have heq := eq_of_beq h; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      have hupdJ : ∀ z, memNat z xs = true → (if z == hd then false else inJ z) = inJ z := by
        intro z hz
        have hne : (z == hd) = false := by
          cases h : (z == hd) with
          | false => rfl
          | true => have heq := eq_of_beq h; subst heq; rw [hnot] at hz; cases hz
        simp [hne]
      have hstep : chiEvalX x inI inJ (fun _ => 1) xs =
          if agreeModX x inI inJ xs = true then
            (if inI x && inJ x then (256 : Int) else if inI x || inJ x then 16 else 1) *
            pow16 (countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) xs)
          else 0 := by
        have h1 := chiEvalX_congr_pred (x := x) (f1 := fun _ => 1) (f2 := fun _ => 1)
          (fun z hz => (hupdI z hz).symm) (fun z hz => (hupdJ z hz).symm) (fun _ => rfl)
        rw [h1, ih _ _ hst hsupp_xs]
        have hne_xhd : (x == hd) = false := beq_false_of_ne (fun h => hne_hd h.symm)
        simp only [hne_xhd, Bool.false_eq_true, ite_false]
        have hcb_eq : countBoth (fun z => (z != x) && (if z == hd then false else inI z))
            (fun z => (z != x) && (if z == hd then false else inJ z)) xs =
            countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) xs := by
          have hl : ∀ V : List Nat, memNat hd V = false →
              countBoth (fun z => (z != x) && (if z == hd then false else inI z))
                (fun z => (z != x) && (if z == hd then false else inJ z)) V =
              countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) V := by
            intro V hV; induction V with
            | nil => rfl
            | cons y ys ihy =>
              simp only [memNat, Bool.or_eq_false_iff] at hV
              have hne : (y == hd) = false := by
                cases h : (y == hd) with | false => rfl | true => have heq := eq_of_beq h; subst heq; simp at hV
              simp only [countBoth, hne, Bool.false_eq_true, ite_false, ihy hV.2]
          exact hl xs hnot
        have hag_eq : agreeModX x (fun z => if z == hd then false else inI z) (fun z => if z == hd then false else inJ z) xs =
            agreeModX x inI inJ xs := by
          have hl : ∀ V : List Nat, memNat hd V = false →
              agreeModX x (fun z => if z == hd then false else inI z) (fun z => if z == hd then false else inJ z) V =
              agreeModX x inI inJ V := by
            intro V hV; induction V with
            | nil => rfl
            | cons y ys ihy =>
              simp only [memNat, Bool.or_eq_false_iff] at hV
              have hne : (y == hd) = false := by
                cases h : (y == hd) with | false => rfl | true => have heq := eq_of_beq h; subst heq; simp at hV
              simp only [agreeModX, hne, Bool.false_eq_true, ite_false, ihy hV.2]
          exact hl xs hnot
        rw [hcb_eq, hag_eq]
      have hxeq_f : (hd == x) = false := Bool.eq_false_iff.mpr hxeq
      cases hI : inI hd <;> cases hJ : inJ hd
      · simp only [chiEvalX, hxeq_f, Bool.false_eq_true, ite_false, countBoth, hbne, Bool.true_and,
                   agreeModX, Bool.false_or, hI, hJ, beq_self_eq_true, Bool.false_and, Nat.zero_add, hstep]
      · simp [chiEvalX, hxeq_f, agreeModX, hI, hJ]
      · simp [chiEvalX, hxeq_f, agreeModX, hI, hJ]
      · simp only [chiEvalX, hxeq_f, Bool.false_eq_true, ite_false, countBoth, hbne, Bool.true_and,
                   agreeModX, Bool.false_or, hI, hJ, beq_self_eq_true, Bool.and_self, ite_true, hstep]
        cases agreeModX x inI inJ xs with
        | false => simp
        | true =>
          simp only [ite_true]
          have heq : 1 + countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) xs =
              countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) xs + 1 := Nat.add_comm 1 _
          rw [heq]; dsimp only [pow16]
          generalize (if inI x && inJ x then (256 : Int) else if inI x || inJ x then 16 else 1) = c
          generalize pow16 (countBoth (fun z => (z != x) && inI z) (fun z => (z != x) && inJ z) xs) = P
          have h16 : c * (16 * P) = 16 * (c * P) := by ac_rfl
          omega

/-- Exact closed-form evaluation of `chiEvalX x` on `(I, J : Row2L3)` for `f = const 1`. -/
private theorem chiEvalX_const1_row2 {N x : Nat} {I J : Row2L3} (hI : I.valid N) (hJ : J.valid N) :
    chiEvalX x (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J) =
    match I, J with
    | .empty, .empty => 1
    | .empty, .one j => if j = x then 16 else 0
    | .empty, .two _ _ => 0
    | .one i, .empty => if i = x then 16 else 0
    | .one i, .one j => if i = j then (if i = x then 256 else 16) else 0
    | .one i, .two u v => if i ≠ x ∧ ((u = i ∧ v = x) ∨ (u = x ∧ v = i)) then 256 else 0
    | .two _ _, .empty => 0
    | .two u v, .one j => if j ≠ x ∧ ((u = j ∧ v = x) ∨ (u = x ∧ v = j)) then 256 else 0
    | .two u v, .two w z =>
        if u = w ∧ v = z then (if u = x ∨ v = x then 4096 else 256) else 0 := by
  have hUs : StrictlySorted (unionRow2L3 I J) :=
    strictlySorted_unionSorted (strictlySorted_row2L3_toList hJ)
  have hsupp : ∀ z, I.mem z = true ∨ J.mem z = true → memNat z (unionRow2L3 I J) = true := by
    intro z hz; unfold unionRow2L3
    rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList]
    rcases hz with h | h <;> simp [h]
  rw [chiEvalX_const1_eq _ _ hUs hsupp]
  have hiff_all : agreeModX x (fun z => I.mem z) (fun z => J.mem z) (unionRow2L3 I J) = true ↔
      (∀ z, z ≠ x → I.mem z = J.mem z) := by
    rw [agreeModX_iff]
    constructor
    · intro h z hzx
      by_cases hm : memNat z (unionRow2L3 I J) = true
      · exact h z hm hzx
      · have h1 : I.mem z = false := by
          cases hi : I.mem z with | false => rfl | true => exfalso; exact hm (hsupp z (Or.inl hi))
        have h2 : J.mem z = false := by
          cases hj : J.mem z with | false => rfl | true => exfalso; exact hm (hsupp z (Or.inr hj))
        rw [h1, h2]
    · intro h z _ hzx; exact h z hzx
  have hcb_eval : ∀ (L : List Nat), StrictlySorted L →
      (∀ z, memNat z L = true → z ≠ x → I.mem z = J.mem z) →
      (∀ z, I.mem z = true ∨ J.mem z = true → memNat z L = true) →
      countBoth (fun z => (z != x) && I.mem z) (fun z => (z != x) && J.mem z) L =
      (if I.mem x then I.card - 1 else I.card) := by
    intro L hLs hall hsp
    have hfilt : filterPred (fun z => (z != x) && I.mem z) L = filterPred (fun z => z != x) I.toList := by
      apply strictlySorted_ext (strictlySorted_filterPred _ hLs)
        (strictlySorted_filterPred _ (strictlySorted_row2L3_toList hI))
      intro z
      rw [memNat_filterPred, memNat_filterPred, memNat_row2L3_toList]
      cases hi : I.mem z with
      | false => simp
      | true =>
        have hm := hsp z (Or.inl hi)
        cases (z != x) <;> simp [hm]
    have hlen : countBoth (fun z => (z != x) && I.mem z) (fun z => (z != x) && J.mem z) L =
        (filterPred (fun z => (z != x) && I.mem z) L).length := by
      clear hfilt hsp
      induction L with
      | nil => rfl
      | cons y ys ihy =>
        have hst := strictlySorted_tail hLs
        have hrec := ihy hst (fun z hz hzx => hall z (by simp [memNat, hz]) hzx)
        by_cases hyx : y = x
        · subst hyx; simp [countBoth, filterPred, hrec]
        · have hb : (y != x) = true := by simp [bne, beq_false_of_ne hyx]
          have hy : I.mem y = J.mem y := hall y (by simp [memNat]) hyx
          cases hIy : I.mem y <;> simp [countBoth, filterPred, hb, ← hy, hIy, hrec] <;> omega
    rw [hlen, hfilt]
    cases I with
    | empty => rfl
    | one a =>
      by_cases hax : a = x
      · subst hax; simp [Row2L3.toList, Row2L3.mem, Row2L3.card, filterPred]
      · simp [Row2L3.toList, Row2L3.mem, Row2L3.card, filterPred, bne, beq_false_of_ne hax, beq_false_of_ne (fun h => hax h.symm)]
    | two a b =>
      have hab : a < b := hI.1
      by_cases hax : a = x
      · subst hax
        have hbx : b ≠ a := by omega
        simp [Row2L3.toList, Row2L3.mem, Row2L3.card, filterPred, bne, beq_false_of_ne hbx]
      · by_cases hbx : b = x
        · subst hbx
          simp [Row2L3.toList, Row2L3.mem, Row2L3.card, filterPred, bne, beq_false_of_ne hax, beq_false_of_ne (fun h => hax h.symm)]
        · simp [Row2L3.toList, Row2L3.mem, Row2L3.card, filterPred, bne,
                beq_false_of_ne hax, beq_false_of_ne hbx, beq_false_of_ne (fun h => hax h.symm), beq_false_of_ne (fun h => hbx h.symm)]
  cases I with
  | empty =>
    cases J with
    | empty =>
      have ha : agreeModX x (fun z => Row2L3.empty.mem z) (fun z => Row2L3.empty.mem z) (unionRow2L3 .empty .empty) = true :=
        hiff_all.mpr (fun _ _ => rfl)
      simp only [ha, ↓reduceIte]
      rw [hcb_eval _ hUs (fun _ _ _ => rfl) hsupp]; simp [Row2L3.mem, Row2L3.card, pow16]
    | one j =>
      by_cases hjx : j = x
      · subst hjx
        have ha_p : ∀ z, z ≠ j → Row2L3.empty.mem z = (Row2L3.one j).mem z :=
          fun z hzj => by simp [Row2L3.mem, beq_false_of_ne hzj]
        have ha := hiff_all.mpr ha_p
        simp only [ha, ↓reduceIte]
        rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]; simp [Row2L3.mem, Row2L3.card, pow16]
      · have hna : agreeModX x (fun z => Row2L3.empty.mem z) (fun z => (Row2L3.one j).mem z) (unionRow2L3 .empty (.one j)) = false :=
          Bool.eq_false_iff.mpr (fun h => by have := hiff_all.mp h j hjx; simp [Row2L3.mem] at this)
        simp [hna, hjx]
    | two u v =>
      have huv : u < v := hJ.1
      have hna : agreeModX x (fun z => Row2L3.empty.mem z) (fun z => (Row2L3.two u v).mem z) (unionRow2L3 .empty (.two u v)) = false :=
        Bool.eq_false_iff.mpr (fun h => by
          have h1 := hiff_all.mp h
          by_cases hux : u = x
          · have := h1 v (by omega); simp [Row2L3.mem] at this
          · have := h1 u hux; simp [Row2L3.mem] at this)
      simp [hna]
  | one i =>
    cases J with
    | empty =>
      by_cases hix : i = x
      · subst hix
        have ha_p : ∀ z, z ≠ i → (Row2L3.one i).mem z = Row2L3.empty.mem z :=
          fun z hzi => by simp [Row2L3.mem, beq_false_of_ne hzi]
        have ha := hiff_all.mpr ha_p
        simp only [ha, ↓reduceIte]
        rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]; simp [Row2L3.mem, Row2L3.card, pow16]
      · have hna : agreeModX x (fun z => (Row2L3.one i).mem z) (fun z => Row2L3.empty.mem z) (unionRow2L3 (.one i) .empty) = false :=
          Bool.eq_false_iff.mpr (fun h => by have := hiff_all.mp h i hix; simp [Row2L3.mem] at this)
        simp [hna, hix]
    | one j =>
      by_cases hij : i = j
      · subst hij
        have ha := hiff_all.mpr (fun _ _ => rfl)
        simp only [ha, ↓reduceIte]
        rw [hcb_eval _ hUs (fun _ _ _ => rfl) hsupp]
        by_cases hix : i = x
        · subst hix; simp [Row2L3.mem, Row2L3.card, pow16]
        · simp [Row2L3.mem, Row2L3.card, pow16, hix, beq_false_of_ne (fun h => hix h.symm)]
      · have hna : agreeModX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.one j).mem z) (unionRow2L3 (.one i) (.one j)) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            have h1 := hiff_all.mp h
            by_cases hix : i = x
            · have := h1 j (by omega); simp [Row2L3.mem, beq_false_of_ne (fun heq => hij heq.symm)] at this
            · have := h1 i hix; simp [Row2L3.mem, beq_false_of_ne hij] at this)
        simp [hna, hij]
    | two u v =>
      have huv : u < v := hJ.1
      by_cases hcond : i ≠ x ∧ ((u = i ∧ v = x) ∨ (u = x ∧ v = i))
      · rcases hcond with ⟨hix, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have ha_p : ∀ z, z ≠ v → (Row2L3.one u).mem z = (Row2L3.two u v).mem z :=
            fun z hzv => by simp [Row2L3.mem, beq_false_of_ne hzv]
          have ha := hiff_all.mpr ha_p
          simp only [ha, ↓reduceIte]
          rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]
          simp [Row2L3.mem, Row2L3.card, pow16, hix, beq_false_of_ne (fun h => hix h.symm)]
        · have ha_p : ∀ z, z ≠ u → (Row2L3.one v).mem z = (Row2L3.two u v).mem z :=
            fun z hzu => by simp [Row2L3.mem, beq_false_of_ne hzu]
          have ha := hiff_all.mpr ha_p
          simp only [ha, ↓reduceIte]
          rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]
          simp [Row2L3.mem, Row2L3.card, pow16, hix, beq_false_of_ne (fun h => hix h.symm)]
      · have hna : agreeModX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) (unionRow2L3 (.one i) (.two u v)) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            have h1 := hiff_all.mp h
            have hu : u = x ∨ u = i := by
              by_cases hux : u = x
              · exact Or.inl hux
              · have := h1 u hux; simp only [Row2L3.mem, beq_self_eq_true, Bool.true_or, beq_iff_eq] at this; exact Or.inr this
            have hv : v = x ∨ v = i := by
              by_cases hvx : v = x
              · exact Or.inl hvx
              · have := h1 v hvx; simp only [Row2L3.mem, beq_self_eq_true, Bool.or_true, beq_iff_eq] at this; exact Or.inr this
            have hi_in : i = x ∨ i = u ∨ i = v := by
              by_cases hix : i = x
              · exact Or.inl hix
              · have := h1 i hix; simp only [Row2L3.mem, beq_self_eq_true] at this
                have h2 : (i == u || i == v) = true := this.symm
                simp only [Bool.or_eq_true, beq_iff_eq] at h2; exact Or.inr h2
            omega)
        simp [hna, hcond]
  | two u v =>
    have huv : u < v := hI.1
    cases J with
    | empty =>
      have hna : agreeModX x (fun z => (Row2L3.two u v).mem z) (fun z => Row2L3.empty.mem z) (unionRow2L3 (.two u v) .empty) = false :=
        Bool.eq_false_iff.mpr (fun h => by
          have h1 := hiff_all.mp h
          by_cases hux : u = x
          · have := h1 v (by omega); simp [Row2L3.mem] at this
          · have := h1 u hux; simp [Row2L3.mem] at this)
      simp [hna]
    | one j =>
      by_cases hcond : j ≠ x ∧ ((u = j ∧ v = x) ∨ (u = x ∧ v = j))
      · rcases hcond with ⟨hjx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have ha_p : ∀ z, z ≠ v → (Row2L3.two u v).mem z = (Row2L3.one u).mem z :=
            fun z hzv => by simp [Row2L3.mem, beq_false_of_ne hzv]
          have ha := hiff_all.mpr ha_p
          simp only [ha, ↓reduceIte]
          rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]
          simp [Row2L3.mem, Row2L3.card, pow16, hjx, beq_false_of_ne (fun h => hjx h.symm)]
        · have ha_p : ∀ z, z ≠ u → (Row2L3.two u v).mem z = (Row2L3.one v).mem z :=
            fun z hzu => by simp [Row2L3.mem, beq_false_of_ne hzu]
          have ha := hiff_all.mpr ha_p
          simp only [ha, ↓reduceIte]
          rw [hcb_eval _ hUs (fun z _ => ha_p z) hsupp]
          simp [Row2L3.mem, Row2L3.card, pow16, hjx, beq_false_of_ne (fun h => hjx h.symm)]
      · have hna : agreeModX x (fun z => (Row2L3.two u v).mem z) (fun z => (Row2L3.one j).mem z) (unionRow2L3 (.two u v) (.one j)) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            have h1 := hiff_all.mp h
            have hu : u = x ∨ u = j := by
              by_cases hux : u = x
              · exact Or.inl hux
              · have := (h1 u hux).symm; simp only [Row2L3.mem, beq_self_eq_true, Bool.true_or, beq_iff_eq] at this; exact Or.inr this
            have hv : v = x ∨ v = j := by
              by_cases hvx : v = x
              · exact Or.inl hvx
              · have := (h1 v hvx).symm; simp only [Row2L3.mem, beq_self_eq_true, Bool.or_true, beq_iff_eq] at this; exact Or.inr this
            have hj_in : j = x ∨ j = u ∨ j = v := by
              by_cases hjx : j = x
              · exact Or.inl hjx
              · have := h1 j hjx; simp only [Row2L3.mem, beq_self_eq_true, Bool.or_eq_true, beq_iff_eq] at this; exact Or.inr this
            omega)
        simp [hna, hcond]
    | two w z =>
      have hwz : w < z := hJ.1
      by_cases heq : u = w ∧ v = z
      · rcases heq with ⟨rfl, rfl⟩
        have ha := hiff_all.mpr (fun _ _ => rfl)
        simp only [ha, ↓reduceIte]
        rw [hcb_eval _ hUs (fun _ _ _ => rfl) hsupp]
        by_cases hmem : u = x ∨ v = x
        · rcases hmem with rfl | rfl <;> simp [Row2L3.mem, Row2L3.card, pow16]
        · have h1 : (x == u) = false := beq_false_of_ne (by omega)
          have h2 : (x == v) = false := beq_false_of_ne (by omega)
          simp [Row2L3.mem, Row2L3.card, pow16, h1, h2, hmem]
      · have hna : agreeModX x (fun t => (Row2L3.two u v).mem t) (fun t => (Row2L3.two w z).mem t) (unionRow2L3 (.two u v) (.two w z)) = false :=
          Bool.eq_false_iff.mpr (fun h => by
            have h1 := hiff_all.mp h
            have hu : u = x ∨ u = w ∨ u = z := by
              by_cases hux : u = x
              · exact Or.inl hux
              · have := (h1 u hux).symm; simp only [Row2L3.mem, beq_self_eq_true, Bool.true_or, Bool.or_eq_true, beq_iff_eq] at this; exact Or.inr this
            have hv : v = x ∨ v = w ∨ v = z := by
              by_cases hvx : v = x
              · exact Or.inl hvx
              · have := (h1 v hvx).symm; simp only [Row2L3.mem, beq_self_eq_true, Bool.or_true, Bool.or_eq_true, beq_iff_eq] at this; exact Or.inr this
            have hw : w = x ∨ w = u ∨ w = v := by
              by_cases hwx : w = x
              · exact Or.inl hwx
              · have := h1 w hwx; simp only [Row2L3.mem, beq_self_eq_true, Bool.true_or, Bool.or_eq_true, beq_iff_eq] at this; exact Or.inr this
            have hz : z = x ∨ z = u ∨ z = v := by
              by_cases hzx : z = x
              · exact Or.inl hzx
              · have := h1 z hzx; simp only [Row2L3.mem, beq_self_eq_true, Bool.or_true, Bool.or_eq_true, beq_iff_eq] at this; exact Or.inr this
            omega)
        simp [hna, heq]

/-- Exact single-vertex rank-1 quadratic form for `chiEvalX x` with `f = 1`! -/
private theorem quadChiEvalX_const1 (N x : Nat) (hx : x < N) (W : Row2L3 → Int) :
    sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
      W I * W J * chiEvalX x (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))) =
    (W .empty + 16 * W (.one x)) * (W .empty + 16 * W (.one x))
    + 16 * sumRange N (fun u => if u = x then 0 else
        (W (.one u) + 16 * pairW W u x) * (W (.one u) + 16 * pairW W u x))
    + 256 * sumPairs N (fun u v => if u = x ∨ v = x then 0 else W (.two u v) * W (.two u v)) := by
  have hvE : Row2L3.empty.valid N := trivial
  have hE : sumRows2L3 N (fun J =>
      W .empty * W J * chiEvalX x (fun z => Row2L3.empty.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 .empty J)) =
      W .empty * W .empty + 16 * (W .empty * W (.one x)) := by
    have hE_rew : sumRows2L3 N (fun J =>
        W .empty * W J * chiEvalX x (fun z => Row2L3.empty.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 .empty J)) =
        sumRows2L3 N (fun J => W .empty * W J * match J with | .empty => 1 | .one j => if j = x then 16 else 0 | .two _ _ => 0) :=
      sumRows2L3_congr (fun J hJ => by rw [chiEvalX_const1_row2 hvE hJ]; cases J <;> rfl)
    rw [hE_rew]
    dsimp only [sumRows2L3]
    have h1 : sumRange N (fun j => W .empty * W (.one j) * (if j = x then 16 else 0)) =
        16 * (W .empty * W (.one x)) := by
      have hc : ∀ j, j < N → W .empty * W (.one j) * (if j = x then 16 else 0) =
          if j = x then 16 * (W .empty * W (.one j)) else 0 := by
        intro j _; by_cases h : j = x <;> simp [h]; ac_rfl
      rw [sumRange_congr hc, sumRange_single hx]
    have h2 : sumPairs N (fun a b => W .empty * W (.two a b) * 0) = 0 :=
      sumPairs_eq_zero (fun _ _ _ _ => Int.mul_zero _)
    rw [h1, h2]; omega
  have h1E : sumRange N (fun i =>
      W (.one i) * W .empty * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => Row2L3.empty.mem z) (fun _ => 1) (unionRow2L3 (.one i) .empty)) =
      16 * (W .empty * W (.one x)) := by
    have hc : ∀ i, i < N →
        W (.one i) * W .empty * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => Row2L3.empty.mem z) (fun _ => 1) (unionRow2L3 (.one i) .empty) =
        if i = x then 16 * (W .empty * W (.one i)) else 0 := by
      intro i hi; rw [chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) hvE]
      by_cases h : i = x <;> simp [h]; ac_rfl
    rw [sumRange_congr hc, sumRange_single hx]
  have h11 : sumRange N (fun i => sumRange N (fun j =>
      W (.one i) * W (.one j) * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.one j).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.one j)))) =
      256 * (W (.one x) * W (.one x))
      + 16 * sumRange N (fun u => if u = x then 0 else W (.one u) * W (.one u)) := by
    have hrow : ∀ i, i < N →
        sumRange N (fun j => W (.one i) * W (.one j) *
          chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.one j).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.one j))) =
        (if i = x then 256 * (W (.one i) * W (.one i)) else 0)
        + (if i = x then 0 else 16 * (W (.one i) * W (.one i))) := by
      intro i hi
      have hc : ∀ j, j < N →
          W (.one i) * W (.one j) * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.one j).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.one j)) =
          if j = i then (if i = x then 256 else 16) * (W (.one i) * W (.one j)) else 0 := by
        intro j hj; rw [chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) (show (Row2L3.one j).valid N from hj)]
        by_cases hji : j = i
        · subst hji; simp [Int.mul_comm]
        · have hij : i ≠ j := fun h => hji h.symm
          simp [hji, hij]
      rw [sumRange_congr hc, sumRange_single hi]
      by_cases hix : i = x <;> simp [hix]
    rw [sumRange_congr hrow, sumRange_add_fn, sumRange_single hx, ← sumRange_mul_left]
    congr 1; apply sumRange_congr; intro u _
    by_cases hux : u = x <;> simp [hux]
  have h12 : sumRange N (fun i => sumPairs N (fun u v =>
      W (.one i) * W (.two u v) * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.two u v)))) =
      256 * sumRange N (fun u => if u = x then 0 else W (.one u) * pairW W u x) := by
    have hrow : ∀ i, i < N →
        sumPairs N (fun u v => W (.one i) * W (.two u v) *
          chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.two u v))) =
        if i = x then 0 else 256 * (W (.one i) * pairW W i x) := by
      intro i hi
      by_cases hix : i = x
      · subst hix; rw [ite_eq_left rfl]
        exact sumPairs_eq_zero (fun u v huv hv => by rw [chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) (show (Row2L3.two u v).valid N from ⟨huv, hv⟩)]; simp)
      · rw [ite_eq_right hix]
        by_cases hlt : i < x
        · have hc : ∀ u v, u < v → v < N →
              W (.one i) * W (.two u v) * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.two u v)) =
              if u = i ∧ v = x then 256 * (W (.one i) * W (.two u v)) else 0 := by
            intro u v huv hv; rw [chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) (show (Row2L3.two u v).valid N from ⟨huv, hv⟩)]
            dsimp only
            by_cases h : u = i ∧ v = x
            · rcases h with ⟨rfl, rfl⟩; simp [hix]; ac_rfl
            · have hf : ¬ (i ≠ x ∧ ((u = i ∧ v = x) ∨ (u = x ∧ v = i))) := by omega
              rw [ite_eq_right hf, Int.mul_zero, ite_eq_right h]
          rw [sumPairs_congr hc, sumPairs_single hlt hx]
          unfold pairW; rw [ite_eq_left hlt]
        · have hgt : x < i := by omega
          have hc : ∀ u v, u < v → v < N →
              W (.one i) * W (.two u v) * chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) (fun _ => 1) (unionRow2L3 (.one i) (.two u v)) =
              if u = x ∧ v = i then 256 * (W (.one i) * W (.two u v)) else 0 := by
            intro u v huv hv; rw [chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) (show (Row2L3.two u v).valid N from ⟨huv, hv⟩)]
            dsimp only
            by_cases h : u = x ∧ v = i
            · rcases h with ⟨rfl, rfl⟩; simp [hix]; ac_rfl
            · have hf : ¬ (i ≠ x ∧ ((u = i ∧ v = x) ∨ (u = x ∧ v = i))) := by omega
              rw [ite_eq_right hf, Int.mul_zero, ite_eq_right h]
          rw [sumPairs_congr hc, sumPairs_single hgt hi]
          unfold pairW; rw [ite_eq_right hlt]
    rw [sumRange_congr hrow, ← sumRange_mul_left]
    apply sumRange_congr; intro u _; by_cases hux : u = x <;> simp [hux]
  have h21 : sumPairs N (fun u v => sumRange N (fun j =>
      W (.two u v) * W (.one j) * chiEvalX x (fun z => (Row2L3.two u v).mem z) (fun z => (Row2L3.one j).mem z) (fun _ => 1) (unionRow2L3 (.two u v) (.one j)))) =
      256 * sumRange N (fun u => if u = x then 0 else W (.one u) * pairW W u x) := by
    rw [sumPairs_swap_sumRange, ← h12]
    apply sumRange_congr; intro i hi
    apply sumPairs_congr; intro u v huv hv
    rw [chiEvalX_const1_row2 (show (Row2L3.two u v).valid N from ⟨huv, hv⟩) (show (Row2L3.one i).valid N from hi),
        chiEvalX_const1_row2 (show (Row2L3.one i).valid N from hi) (show (Row2L3.two u v).valid N from ⟨huv, hv⟩)]
    have hc : W (.two u v) * W (.one i) = W (.one i) * W (.two u v) := Int.mul_comm _ _
    rw [hc]
  have h2E : sumPairs N (fun u v =>
      W (.two u v) * W .empty * chiEvalX x (fun z => (Row2L3.two u v).mem z) (fun z => Row2L3.empty.mem z) (fun _ => 1) (unionRow2L3 (.two u v) .empty)) = 0 :=
    sumPairs_eq_zero (fun u v huv hv => by rw [chiEvalX_const1_row2 (show (Row2L3.two u v).valid N from ⟨huv, hv⟩) hvE, Int.mul_zero])
  have h22 : sumPairs N (fun u v => sumPairs N (fun w z =>
      W (.two u v) * W (.two w z) * chiEvalX x (fun t => (Row2L3.two u v).mem t) (fun t => (Row2L3.two w z).mem t) (fun _ => 1) (unionRow2L3 (.two u v) (.two w z)))) =
      4096 * sumRange N (fun u => if u = x then 0 else pairW W u x * pairW W u x)
      + 256 * sumPairs N (fun u v => if u = x ∨ v = x then 0 else W (.two u v) * W (.two u v)) := by
    have hdiag : ∀ u v, u < v → v < N →
        sumPairs N (fun w z => W (.two u v) * W (.two w z) *
          chiEvalX x (fun t => (Row2L3.two u v).mem t) (fun t => (Row2L3.two w z).mem t) (fun _ => 1) (unionRow2L3 (.two u v) (.two w z))) =
        (if u = x ∨ v = x then 4096 * (W (.two u v) * W (.two u v)) else 0)
        + (if u = x ∨ v = x then 0 else 256 * (W (.two u v) * W (.two u v))) := by
      intro u v huv hv
      have hc : ∀ w z, w < z → z < N →
          W (.two u v) * W (.two w z) * chiEvalX x (fun t => (Row2L3.two u v).mem t) (fun t => (Row2L3.two w z).mem t) (fun _ => 1) (unionRow2L3 (.two u v) (.two w z)) =
          if w = u ∧ z = v then (if u = x ∨ v = x then 4096 else 256) * (W (.two u v) * W (.two w z)) else 0 := by
        intro w z hwz hz; rw [chiEvalX_const1_row2 (show (Row2L3.two u v).valid N from ⟨huv, hv⟩) (show (Row2L3.two w z).valid N from ⟨hwz, hz⟩)]
        by_cases h : w = u ∧ z = v
        · rcases h with ⟨rfl, rfl⟩; simp [Int.mul_comm]
        · have hf : ¬ (u = w ∧ v = z) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
          simp [hf, h]
      rw [sumPairs_congr hc, sumPairs_single huv hv]
      by_cases hm : u = x ∨ v = x <;> simp [hm]
    rw [sumPairs_congr hdiag, sumPairs_add_fn]
    have hpart_x : sumPairs N (fun u v => if u = x ∨ v = x then 4096 * (W (.two u v) * W (.two u v)) else 0) =
        4096 * sumRange N (fun u => if u = x then 0 else pairW W u x * pairW W u x) := by
      have hsplit : ∀ u v, u < v → v < N →
          (if u = x ∨ v = x then 4096 * (W (.two u v) * W (.two u v)) else 0) =
          4096 * (if u = x then W (.two u v) * W (.two u v) else 0)
          + 4096 * (if v = x then W (.two u v) * W (.two u v) else 0) := by
        intro u v huv _; by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp [h1, h2] <;> omega
      rw [sumPairs_congr hsplit, sumPairs_add_fn, sumPairs_mul_left, sumPairs_mul_left]
      have hU_x : sumPairs N (fun u v => if u = x then W (.two u v) * W (.two u v) else 0) =
          sumRange N (fun v => if x < v then pairW W v x * pairW W v x else 0) := by
        dsimp only [sumPairs]
        apply sumRange_congr; intro v _
        by_cases hlt : x < v
        · rw [sumRange_single hlt, ite_eq_left hlt]
          unfold pairW; rw [ite_eq_right (by omega)]
        · rw [ite_eq_right hlt]
          exact sumRange_eq_zero (fun u hu => ite_eq_right (by omega))
      have hV_x : sumPairs N (fun u v => if v = x then W (.two u v) * W (.two u v) else 0) =
          sumRange N (fun u => if u < x then pairW W u x * pairW W u x else 0) := by
        dsimp only [sumPairs]
        have h1 : ∀ v, v < N →
            sumRange v (fun u => if v = x then W (.two u v) * W (.two u v) else 0) =
            if v = x then sumRange x (fun u => W (.two u x) * W (.two u x)) else 0 := by
          intro v _; by_cases hvx : v = x
          · subst hvx; simp
          · rw [ite_eq_right hvx]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hvx)
        rw [sumRange_congr h1, sumRange_single hx]
        have h2 : sumRange N (fun u => if u < x then pairW W u x * pairW W u x else 0) =
            sumRange x (fun u => W (.two u x) * W (.two u x)) := by
          have hsub : ∀ M : Nat, x ≤ M →
              sumRange M (fun u => if u < x then pairW W u x * pairW W u x else 0) =
              sumRange x (fun u => W (.two u x) * W (.two u x)) := by
            intro M hM; induction M with
            | zero =>
              have hx0 : x = 0 := by omega
              subst hx0; rfl
            | succ m ihm =>
              by_cases hxm : x ≤ m
              · simp only [sumRange, ite_eq_right (by omega : ¬ m < x), Int.add_zero]
                exact ihm hxm
              · have hxe : x = m + 1 := by omega
                subst hxe
                apply sumRange_congr; intro u hu
                rw [ite_eq_left hu]; unfold pairW; rw [ite_eq_left hu]
          exact hsub N (by omega)
        exact h2.symm
      rw [hU_x, hV_x, ← Int.mul_add, ← sumRange_add_fn]
      congr 1; apply sumRange_congr; intro u _
      by_cases h1 : x < u <;> by_cases h2 : u < x <;> by_cases h3 : u = x <;> simp [h1, h2, h3] <;> omega
    have hpart_out : sumPairs N (fun u v => if u = x ∨ v = x then 0 else 256 * (W (.two u v) * W (.two u v))) =
        256 * sumPairs N (fun u v => if u = x ∨ v = x then 0 else W (.two u v) * W (.two u v)) := by
      rw [← sumPairs_mul_left]
      apply sumPairs_congr; intro u v _ _
      by_cases hm : u = x ∨ v = x <;> simp [hm]
    rw [hpart_x, hpart_out]
  -- Assemble all 3x3 blocks and match the expanded squares!
  dsimp only [sumRows2L3]
  rw [sumRange_add_fn, sumRange_add_fn, sumPairs_add_fn, sumPairs_add_fn]
  have hE' : W .empty * W .empty * chiEvalX x (fun z => Row2L3.empty.mem z) (fun z => Row2L3.empty.mem z) (fun _ => 1) (unionRow2L3 .empty .empty)
      + sumRange N (fun j => W .empty * W (.one j) * chiEvalX x (fun z => Row2L3.empty.mem z) (fun z => (Row2L3.one j).mem z) (fun _ => 1) (unionRow2L3 .empty (.one j)))
      + sumPairs N (fun a b => W .empty * W (.two a b) * chiEvalX x (fun z => Row2L3.empty.mem z) (fun z => (Row2L3.two a b).mem z) (fun _ => 1) (unionRow2L3 .empty (.two a b))) =
      W .empty * W .empty + 16 * (W .empty * W (.one x)) := hE
  rw [hE', h1E, h11, h12, h2E, h21, h22]
  have hsq0 : (W .empty + 16 * W (.one x)) * (W .empty + 16 * W (.one x)) =
      W .empty * W .empty + 32 * (W .empty * W (.one x)) + 256 * (W (.one x) * W (.one x)) := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : W .empty * (16 * W (.one x)) = 16 * (W .empty * W (.one x)) := by ac_rfl
    have t2 : 16 * W (.one x) * W .empty = 16 * (W .empty * W (.one x)) := by ac_rfl
    have t3 : 16 * W (.one x) * (16 * W (.one x)) = 256 * (W (.one x) * W (.one x)) := by ac_rfl
    omega
  have hsqU : 16 * sumRange N (fun u => if u = x then 0 else (W (.one u) + 16 * pairW W u x) * (W (.one u) + 16 * pairW W u x)) =
      16 * sumRange N (fun u => if u = x then 0 else W (.one u) * W (.one u))
      + 512 * sumRange N (fun u => if u = x then 0 else W (.one u) * pairW W u x)
      + 4096 * sumRange N (fun u => if u = x then 0 else pairW W u x * pairW W u x) := by
    have hpt : ∀ u, u < N →
        (if u = x then (0 : Int) else (W (.one u) + 16 * pairW W u x) * (W (.one u) + 16 * pairW W u x)) =
        (if u = x then 0 else W (.one u) * W (.one u))
        + 32 * (if u = x then 0 else W (.one u) * pairW W u x)
        + 256 * (if u = x then 0 else pairW W u x * pairW W u x) := by
      intro u _; by_cases hux : u = x
      · simp [hux]
      · simp only [hux, ite_false, Int.add_mul, Int.mul_add]
        have t1 : W (.one u) * (16 * pairW W u x) = 16 * (W (.one u) * pairW W u x) := by ac_rfl
        have t2 : 16 * pairW W u x * W (.one u) = 16 * (W (.one u) * pairW W u x) := by ac_rfl
        have t3 : 16 * pairW W u x * (16 * pairW W u x) = 256 * (pairW W u x * pairW W u x) := by
          have h1 : 16 * pairW W u x * (16 * pairW W u x) = (16 * 16) * (pairW W u x * pairW W u x) := by ac_rfl
          rw [h1]; rfl
        omega
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_mul_left, sumRange_mul_left,
        Int.mul_add, Int.mul_add]
    have t1 : 16 * (32 * sumRange N (fun u => if u = x then 0 else W (.one u) * pairW W u x)) =
        512 * sumRange N (fun u => if u = x then 0 else W (.one u) * pairW W u x) := by
      rw [← Int.mul_assoc]; rfl
    have t2 : 16 * (256 * sumRange N (fun u => if u = x then 0 else pairW W u x * pairW W u x)) =
        4096 * sumRange N (fun u => if u = x then 0 else pairW W u x * pairW W u x) := by
      rw [← Int.mul_assoc]; rfl
    omega
  rw [hsq0, hsqU]; omega

/-- Zero-fraction 16-square integer Sum-of-Squares proof of `Q_11 ≥ 0`! -/
private def Q11 (e x0 x1 x2 x3 y01 y02 y03 y12 y13 y23 : Int) : Int :=
  77 * (e * e)
  - 64 * e * (x0 + x1 + x2 + x3)
  + 752 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3)
  - 1024 * ((x0 + x1) * y01 + (x0 + x2) * y02 + (x0 + x3) * y03
          + (x1 + x2) * y12 + (x1 + x3) * y13 + (x2 + x3) * y23)
  + 4352 * (y01 * y01 + y02 * y02 + y03 * y03 + y12 * y12 + y13 * y13 + y23 * y23)

private theorem Q11_nonneg (e x0 x1 x2 x3 y01 y02 y03 y12 y13 y23 : Int) :
    0 ≤ Q11 e x0 x1 x2 x3 y01 y02 y03 y12 y13 y23 := by
  have h1 : ∀ x : Int, (17 * e - 64 * x) * (17 * e - 64 * x) =
      289 * (e * e) - 2176 * (e * x) + 4096 * (x * x) := by
    intro x; simp only [Int.sub_mul, Int.mul_sub]
    have t1 : 17 * e * (17 * e) = 289 * (e * e) := by ac_rfl
    have t2 : 17 * e * (64 * x) = 1088 * (e * x) := by ac_rfl
    have t3 : 64 * x * (17 * e) = 1088 * (e * x) := by ac_rfl
    have t4 : 64 * x * (64 * x) = 4096 * (x * x) := by ac_rfl
    omega
  have h2 : ∀ x y : Int, (272 * y - 64 * x) * (272 * y - 64 * x) =
      73984 * (y * y) - 34816 * (x * y) + 4096 * (x * x) := by
    intro x y; simp only [Int.sub_mul, Int.mul_sub]
    have t1 : 272 * y * (272 * y) = 73984 * (y * y) := by ac_rfl
    have t2 : 272 * y * (64 * x) = 17408 * (x * y) := by ac_rfl
    have t3 : 64 * x * (272 * y) = 17408 * (x * y) := by ac_rfl
    have t4 : 64 * x * (64 * x) = 4096 * (x * x) := by ac_rfl
    omega
  have h34 : 34 * Q11 e x0 x1 x2 x3 y01 y02 y03 y12 y13 y23 =
      1462 * (e * e)
      + (17 * e - 64 * x0) * (17 * e - 64 * x0) + (17 * e - 64 * x1) * (17 * e - 64 * x1)
      + (17 * e - 64 * x2) * (17 * e - 64 * x2) + (17 * e - 64 * x3) * (17 * e - 64 * x3)
      + 9184 * (x0 * x0) + 9184 * (x1 * x1) + 9184 * (x2 * x2) + 9184 * (x3 * x3)
      + (272 * y01 - 64 * x0) * (272 * y01 - 64 * x0) + (272 * y01 - 64 * x1) * (272 * y01 - 64 * x1)
      + (272 * y02 - 64 * x0) * (272 * y02 - 64 * x0) + (272 * y02 - 64 * x2) * (272 * y02 - 64 * x2)
      + (272 * y03 - 64 * x0) * (272 * y03 - 64 * x0) + (272 * y03 - 64 * x3) * (272 * y03 - 64 * x3)
      + (272 * y12 - 64 * x1) * (272 * y12 - 64 * x1) + (272 * y12 - 64 * x2) * (272 * y12 - 64 * x2)
      + (272 * y13 - 64 * x1) * (272 * y13 - 64 * x1) + (272 * y13 - 64 * x3) * (272 * y13 - 64 * x3)
      + (272 * y23 - 64 * x2) * (272 * y23 - 64 * x2) + (272 * y23 - 64 * x3) * (272 * y23 - 64 * x3) := by
    rw [h1 x0, h1 x1, h1 x2, h1 x3,
        h2 x0 y01, h2 x1 y01, h2 x0 y02, h2 x2 y02, h2 x0 y03, h2 x3 y03,
        h2 x1 y12, h2 x2 y12, h2 x1 y13, h2 x3 y13, h2 x2 y23, h2 x3 y23]
    unfold Q11
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul]
    have c1 : 34 * (77 * (e * e)) = 2618 * (e * e) := by ac_rfl
    have c2 : ∀ x : Int, 34 * (64 * e * x) = 2176 * (e * x) := fun x => by ac_rfl
    have c3 : ∀ x : Int, 34 * (752 * (x * x)) = 25568 * (x * x) := fun x => by ac_rfl
    have c4 : ∀ x y : Int, 34 * (1024 * (x * y)) = 34816 * (x * y) := fun x y => by ac_rfl
    have c5 : ∀ y : Int, 34 * (4352 * (y * y)) = 147968 * (y * y) := fun y => by ac_rfl
    rw [c1, c2 x0, c2 x1, c2 x2, c2 x3, c3 x0, c3 x1, c3 x2, c3 x3,
        c4 x0 y01, c4 x1 y01, c4 x0 y02, c4 x2 y02, c4 x0 y03, c4 x3 y03,
        c4 x1 y12, c4 x2 y12, c4 x1 y13, c4 x3 y13, c4 x2 y23, c4 x3 y23,
        c5 y01, c5 y02, c5 y03, c5 y12, c5 y13, c5 y23]
    omega
  have hs0 := sq_nonneg e; have hs1 := sq_nonneg x0; have hs2 := sq_nonneg x1
  have hs3 := sq_nonneg x2; have hs4 := sq_nonneg x3
  have ha0 := sq_nonneg (17 * e - 64 * x0); have ha1 := sq_nonneg (17 * e - 64 * x1)
  have ha2 := sq_nonneg (17 * e - 64 * x2); have ha3 := sq_nonneg (17 * e - 64 * x3)
  have hb01a := sq_nonneg (272 * y01 - 64 * x0); have hb01b := sq_nonneg (272 * y01 - 64 * x1)
  have hb02a := sq_nonneg (272 * y02 - 64 * x0); have hb02b := sq_nonneg (272 * y02 - 64 * x2)
  have hb03a := sq_nonneg (272 * y03 - 64 * x0); have hb03b := sq_nonneg (272 * y03 - 64 * x3)
  have hb12a := sq_nonneg (272 * y12 - 64 * x1); have hb12b := sq_nonneg (272 * y12 - 64 * x2)
  have hb13a := sq_nonneg (272 * y13 - 64 * x1); have hb13b := sq_nonneg (272 * y13 - 64 * x3)
  have hb23a := sq_nonneg (272 * y23 - 64 * x2); have hb23b := sq_nonneg (272 * y23 - 64 * x3)
  omega

private def Q5 (e x0 x1 x2 x3 : Int) : Int :=
  77 * (e * e) - 64 * e * (x0 + x1 + x2 + x3) + 752 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3)

private theorem Q5_nonneg (e x0 x1 x2 x3 : Int) : 0 ≤ Q5 e x0 x1 x2 x3 := by
  have h := Q11_nonneg e x0 x1 x2 x3 0 0 0 0 0 0
  unfold Q11 at h; unfold Q5; omega

/-- Main Bernoulli localizing lower bound: `2 · bernLoc2` dominates `17 · diag(16^{|I|})`! -/
private theorem quadBernLoc2_ge_diag (N a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N) (W : Row2L3 → Int) :
    17 * (W .empty * W .empty)
    + 272 * sumRange N (fun u => W (.one u) * W (.one u))
    + 4352 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) ≤
    sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * (2 * bernLoc2 a b c d I J))) := by
  have hcN : c < N := Nat.lt_trans hcd hd
  have hbN : b < N := Nat.lt_trans hbc hcN
  have haN : a < N := Nat.lt_trans hab hbN
  -- Step 1: evaluate `sumRows2L3 ... (chiEval const 1)` = `W_∅^2 + 16 ∑ W_1^2 + 256 ∑ W_2^2`.
  have hdiag_quad : sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
      W I * W J * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))) =
      W .empty * W .empty
      + 16 * sumRange N (fun u => W (.one u) * W (.one u))
      + 256 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) := by
    have hrow : ∀ I : Row2L3, I.valid N →
        sumRows2L3 N (fun J => W I * W J * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) =
        pow16 I.card * (W I * W I) := by
      intro I hI
      rw [sumRows2L3_congr (fun J hJ => by rw [chiEval_const1_row2 hI hJ])]
      cases I with
      | empty =>
        dsimp only [sumRows2L3]
        rw [sumRange_eq_zero (fun _ _ => by simp), sumPairs_eq_zero (fun _ _ _ _ => by simp)]
        simp [Row2L3.card, pow16]
      | one i =>
        dsimp only [sumRows2L3, Row2L3.card]
        have h2 : sumPairs N (fun a b => W (.one i) * W (.two a b) * (if Row2L3.one i = Row2L3.two a b then pow16 1 else 0)) = 0 :=
          sumPairs_eq_zero (fun _ _ _ _ => by simp)
        have h1 : sumRange N (fun j => W (.one i) * W (.one j) * (if Row2L3.one i = Row2L3.one j then pow16 1 else 0)) =
            16 * (W (.one i) * W (.one i)) := by
          have hc : ∀ j, j < N →
              W (.one i) * W (.one j) * (if Row2L3.one i = Row2L3.one j then pow16 1 else 0) =
              if j = i then 16 * (W (.one i) * W (.one j)) else 0 := by
            intro j _; by_cases h : j = i
            · subst h; simp [pow16, Int.mul_comm]
            · have hij : i ≠ j := fun h' => h h'.symm
              simp [h, hij]
          rw [sumRange_congr hc, sumRange_single hI]
        rw [h1, h2]; simp [pow16]
      | two u v =>
        dsimp only [sumRows2L3, Row2L3.card]
        have h1 : sumRange N (fun j => W (.two u v) * W (.one j) * (if Row2L3.two u v = Row2L3.one j then pow16 2 else 0)) = 0 :=
          sumRange_eq_zero (fun _ _ => by simp)
        have h2 : sumPairs N (fun w z => W (.two u v) * W (.two w z) * (if Row2L3.two u v = Row2L3.two w z then pow16 2 else 0)) =
            256 * (W (.two u v) * W (.two u v)) := by
          have hc : ∀ w z, w < z → z < N →
              W (.two u v) * W (.two w z) * (if Row2L3.two u v = Row2L3.two w z then pow16 2 else 0) =
              if w = u ∧ z = v then 256 * (W (.two u v) * W (.two w z)) else 0 := by
            intro w z _ _; by_cases h : w = u ∧ z = v
            · rcases h with ⟨rfl, rfl⟩; simp [pow16, Int.mul_comm]
            · have hne : Row2L3.two u v ≠ Row2L3.two w z := by intro heq; cases heq; exact h ⟨rfl, rfl⟩
              rw [ite_eq_right hne, ite_eq_right h]; omega
          rw [sumPairs_congr hc, sumPairs_single hI.1 hI.2]
        rw [h1, h2]; simp [pow16]
    rw [sumRows2L3_congr hrow]
    dsimp only [sumRows2L3, Row2L3.card, pow16]
    rw [sumRange_mul_left, sumPairs_mul_left]; omega
  -- Step 2: expand `2 * bernLoc2 = 102 * chiEval(1) - 2 * ∑_{x ∈ P} chiEvalX(x, 1)`!
  have hsplit : sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * (2 * bernLoc2 a b c d I J))) =
      102 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)))
      - 2 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * chiEvalX a (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)))
      - 2 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * chiEvalX b (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)))
      - 2 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * chiEvalX c (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)))
      - 2 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * chiEvalX d (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))) := by
    have hpt : ∀ I J : Row2L3,
        W I * W J * (2 * bernLoc2 a b c d I J) =
        102 * (W I * W J * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))
        - 2 * (W I * W J * chiEvalX a (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))
        - 2 * (W I * W J * chiEvalX b (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))
        - 2 * (W I * W J * chiEvalX c (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))
        - 2 * (W I * W J * chiEvalX d (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) := by
      intro I J; unfold bernLoc2; simp only [Int.mul_sub]
      have t0 : W I * W J * (2 * (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J))) =
          102 * (W I * W J * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) := by
        have h102 : (2 : Int) * (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) =
            102 * chiEval (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J) := by omega
        rw [h102]; ac_rfl
      have tx : ∀ x : Nat, W I * W J * (2 * chiEvalX x (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) =
          2 * (W I * W J * chiEvalX x (fun z => I.mem z) (fun z => J.mem z) (fun _ => 1) (unionRow2L3 I J)) := fun x => by ac_rfl
      rw [t0, tx a, tx b, tx c, tx d]
    rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => hpt I J)),
        sumRows2L3_congr (fun I _ => sumRows2L3_sub N _ _), sumRows2L3_sub,
        sumRows2L3_congr (fun I _ => sumRows2L3_sub N _ _), sumRows2L3_sub,
        sumRows2L3_congr (fun I _ => sumRows2L3_sub N _ _), sumRows2L3_sub,
        sumRows2L3_congr (fun I _ => sumRows2L3_sub N _ _), sumRows2L3_sub,
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 102 _), sumRows2L3_mul_left,
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 2 _), sumRows2L3_mul_left,
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 2 _), sumRows2L3_mul_left,
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 2 _), sumRows2L3_mul_left,
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 2 _), sumRows2L3_mul_left]
  rw [hsplit, hdiag_quad, quadChiEvalX_const1 N a haN W, quadChiEvalX_const1 N b hbN W,
      quadChiEvalX_const1 N c hcN W, quadChiEvalX_const1 N d hd W]
  -- Step 3: Partition sums into `P = {a,b,c,d}` vs `u ∉ P`, matching `Q11 + 16 ∑_{u ∉ P} Q5 + 77·256 ∑_{u,v ∉ P} W_{uv}^2`!
  let inP (u : Nat) : Prop := u = a ∨ u = b ∨ u = c ∨ u = d
  have hsum1_P : ∀ f : Nat → Int,
      sumRange N f = f a + f b + f c + f d + sumRange N (fun u => if inP u then 0 else f u) := by
    intro f
    have hpt : ∀ u, u < N →
        f u = (if u = a then f u else 0) + (if u = b then f u else 0) +
              (if u = c then f u else 0) + (if u = d then f u else 0) +
              (if inP u then 0 else f u) := by
      intro u _; dsimp only [inP]
      by_cases h1 : u = a <;> by_cases h2 : u = b <;> by_cases h3 : u = c <;> by_cases h4 : u = d <;>
        simp [h1, h2, h3, h4] <;> omega
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_single haN, sumRange_single hbN, sumRange_single hcN, sumRange_single hd]
  have hsum2_P : ∀ f : Nat → Nat → Int,
      sumPairs N f =
      f a b + f a c + f a d + f b c + f b d + f c d
      + sumRange N (fun u => if inP u then 0 else
          (if u < a then f u a else f a u) + (if u < b then f u b else f b u)
          + (if u < c then f u c else f c u) + (if u < d then f u d else f d u))
      + sumPairs N (fun u v => if inP u ∨ inP v then 0 else f u v) := by
    intro f
    have hpair_x : ∀ x : Nat, x < N → inP x →
        sumPairs N (fun u v => if (u = x ∧ ¬ inP v) ∨ (v = x ∧ ¬ inP u) then f u v else 0) =
        sumRange N (fun u => if inP u then 0 else if u < x then f u x else f x u) := by
      intro x hx hxP
      have hsp : ∀ u v, u < v → v < N →
          (if (u = x ∧ ¬ inP v) ∨ (v = x ∧ ¬ inP u) then f u v else 0) =
          (if u = x ∧ ¬ inP v then f u v else 0) + (if v = x ∧ ¬ inP u then f u v else 0) := by
        intro u v huv _; by_cases h1 : u = x ∧ ¬ inP v <;> by_cases h2 : v = x ∧ ¬ inP u <;> simp [h1, h2] <;> omega
      rw [sumPairs_congr hsp, sumPairs_add_fn]
      have hU : sumPairs N (fun u v => if u = x ∧ ¬ inP v then f u v else 0) =
          sumRange N (fun v => if x < v ∧ ¬ inP v then f x v else 0) := by
        dsimp only [sumPairs]; apply sumRange_congr; intro v _
        by_cases hcond : x < v ∧ ¬ inP v
        · rw [ite_eq_left hcond]
          have hc : ∀ u, u < v → (if u = x ∧ ¬ inP v then f u v else 0) = if u = x then f u v else 0 :=
            fun u _ => by simp [hcond.2]
          rw [sumRange_congr hc, sumRange_single hcond.1]
        · rw [ite_eq_right hcond]
          exact sumRange_eq_zero (fun u hu => ite_eq_right (fun ⟨hux, hn⟩ => hcond ⟨by omega, hn⟩))
      have hV : sumPairs N (fun u v => if v = x ∧ ¬ inP u then f u v else 0) =
          sumRange N (fun u => if u < x ∧ ¬ inP u then f u x else 0) := by
        dsimp only [sumPairs]
        have h1 : ∀ v, v < N →
            sumRange v (fun u => if v = x ∧ ¬ inP u then f u v else 0) =
            if v = x then sumRange x (fun u => if ¬ inP u then f u x else 0) else 0 := by
          intro v _; by_cases hvx : v = x
          · subst hvx; simp
          · rw [ite_eq_right hvx]; exact sumRange_eq_zero (fun _ _ => ite_eq_right (fun h => hvx h.1))
        rw [sumRange_congr h1, sumRange_single hx]
        have hsub : ∀ M : Nat, x ≤ M →
            sumRange M (fun u => if u < x ∧ ¬ inP u then f u x else 0) =
            sumRange x (fun u => if ¬ inP u then f u x else 0) := by
          intro M hM; induction M with
          | zero =>
            have hx0 : x = 0 := by omega
            subst hx0; rfl
          | succ m ihm =>
            by_cases hxm : x ≤ m
            · simp only [sumRange, ite_eq_right (by omega : ¬ (m < x ∧ ¬ inP m)), Int.add_zero]; exact ihm hxm
            · have hxe : x = m + 1 := by omega
              subst hxe; apply sumRange_congr; intro u hu; simp [hu]
        exact (hsub N (by omega)).symm
      rw [hU, hV, ← sumRange_add_fn]
      apply sumRange_congr; intro u _
      by_cases hpu : inP u
      · simp [hpu]
      · have hux : u ≠ x := fun h => hpu (h ▸ hxP)
        by_cases hlt : u < x
        · simp [hpu, hlt, show ¬ x < u by omega]
        · simp [hpu, hlt, show x < u by omega]
    have hpt : ∀ u v, u < v → v < N →
        f u v =
        (if u = a ∧ v = b then f u v else 0) + (if u = a ∧ v = c then f u v else 0) +
        (if u = a ∧ v = d then f u v else 0) + (if u = b ∧ v = c then f u v else 0) +
        (if u = b ∧ v = d then f u v else 0) + (if u = c ∧ v = d then f u v else 0) +
        (if (u = a ∧ ¬ inP v) ∨ (v = a ∧ ¬ inP u) then f u v else 0) +
        (if (u = b ∧ ¬ inP v) ∨ (v = b ∧ ¬ inP u) then f u v else 0) +
        (if (u = c ∧ ¬ inP v) ∨ (v = c ∧ ¬ inP u) then f u v else 0) +
        (if (u = d ∧ ¬ inP v) ∨ (v = d ∧ ¬ inP u) then f u v else 0) +
        (if inP u ∨ inP v then 0 else f u v) := by
      intro u v huv _
      by_cases hu : inP u <;> by_cases hv : inP v
      · simp only [hu, hv, not_true_eq_false, and_false, or_self, ite_true, ite_false]
        have h6 : (u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = a ∧ v = d) ∨
                  (u = b ∧ v = c) ∨ (u = b ∧ v = d) ∨ (u = c ∧ v = d) := by
          dsimp only [inP] at hu hv; omega
        rcases h6 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h1, h2, show a ≠ b by omega, show a ≠ c by omega,
                show b ≠ a by omega, show b ≠ c by omega, show b ≠ d by omega,
                show c ≠ a by omega, show c ≠ b by omega, show c ≠ d by omega,
                show d ≠ b by omega, show d ≠ c by omega]
      · dsimp only [inP] at hu
        have hnv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by dsimp only [inP] at hv; omega
        rcases hu with h1 | h1 | h1 | h1 <;>
          simp [h1, hv, hnv.1, hnv.2.1, hnv.2.2.1, hnv.2.2.2,
                show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
                show b ≠ a by omega, show b ≠ c by omega, show b ≠ d by omega,
                show c ≠ a by omega, show c ≠ b by omega, show c ≠ d by omega,
                show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega, inP]
      · dsimp only [inP] at hv
        have hnu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by dsimp only [inP] at hu; omega
        rcases hv with h1 | h1 | h1 | h1 <;>
          simp [h1, hu, hnu.1, hnu.2.1, hnu.2.2.1, hnu.2.2.2,
                show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
                show b ≠ a by omega, show b ≠ c by omega, show b ≠ d by omega,
                show c ≠ a by omega, show c ≠ b by omega, show c ≠ d by omega,
                show d ≠ a by omega, show d ≠ b by omega, show d ≠ c by omega, inP]
      · have hnu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by dsimp only [inP] at hu; omega
        have hnv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d := by dsimp only [inP] at hv; omega
        simp [hu, hv, hnu.1, hnu.2.1, hnu.2.2.1, hnu.2.2.2, hnv.1, hnv.2.1, hnv.2.2.1, hnv.2.2.2]
    rw [sumPairs_congr hpt,
        sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
        sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
        sumPairs_single hab hbN, sumPairs_single (Nat.lt_trans hab hbc) hcN,
        sumPairs_single (Nat.lt_trans (Nat.lt_trans hab hbc) hcd) hd,
        sumPairs_single hbc hcN, sumPairs_single (Nat.lt_trans hbc hcd) hd, sumPairs_single hcd hd,
        hpair_x a haN (Or.inl rfl), hpair_x b hbN (Or.inr (Or.inl rfl)),
        hpair_x c hcN (Or.inr (Or.inr (Or.inl rfl))), hpair_x d hd (Or.inr (Or.inr (Or.inr rfl)))]
    have h4sr :
        sumRange N (fun u => if inP u then 0 else if u < a then f u a else f a u)
        + sumRange N (fun u => if inP u then 0 else if u < b then f u b else f b u)
        + sumRange N (fun u => if inP u then 0 else if u < c then f u c else f c u)
        + sumRange N (fun u => if inP u then 0 else if u < d then f u d else f d u) =
        sumRange N (fun u => if inP u then 0 else
          (if u < a then f u a else f a u) + (if u < b then f u b else f b u)
          + (if u < c then f u c else f c u) + (if u < d then f u d else f d u)) := by
      rw [← sumRange_add_fn, ← sumRange_add_fn, ← sumRange_add_fn]
      apply sumRange_congr; intro u _; by_cases hpu : inP u <;> simp [hpu]
    omega
  -- Apply `hsum1_P` and `hsum2_P` to every term in our identity!
  have hS1 := hsum1_P (fun u => W (.one u) * W (.one u))
  have hS2 := hsum2_P (fun u v => W (.two u v) * W (.two u v))
  have hQx : ∀ x : Nat, inP x →
      sumRange N (fun u => if u = x then 0 else (W (.one u) + 16 * pairW W u x) * (W (.one u) + 16 * pairW W u x)) =
      (if a = x then 0 else (W (.one a) + 16 * pairW W a x) * (W (.one a) + 16 * pairW W a x))
      + (if b = x then 0 else (W (.one b) + 16 * pairW W b x) * (W (.one b) + 16 * pairW W b x))
      + (if c = x then 0 else (W (.one c) + 16 * pairW W c x) * (W (.one c) + 16 * pairW W c x))
      + (if d = x then 0 else (W (.one d) + 16 * pairW W d x) * (W (.one d) + 16 * pairW W d x))
      + sumRange N (fun u => if inP u then 0 else (W (.one u) + 16 * pairW W u x) * (W (.one u) + 16 * pairW W u x)) := by
    intro x hx
    rw [hsum1_P]
    congr 1; apply sumRange_congr; intro u _
    by_cases hpu : inP u
    · simp [hpu]
    · have hux : u ≠ x := fun h => hpu (h ▸ hx)
      simp [hpu, hux]
  have hPx : ∀ x : Nat, inP x →
      sumPairs N (fun u v => if u = x ∨ v = x then 0 else W (.two u v) * W (.two u v)) =
      (if a = x ∨ b = x then 0 else W (.two a b) * W (.two a b))
      + (if a = x ∨ c = x then 0 else W (.two a c) * W (.two a c))
      + (if a = x ∨ d = x then 0 else W (.two a d) * W (.two a d))
      + (if b = x ∨ c = x then 0 else W (.two b c) * W (.two b c))
      + (if b = x ∨ d = x then 0 else W (.two b d) * W (.two b d))
      + (if c = x ∨ d = x then 0 else W (.two c d) * W (.two c d))
      + sumRange N (fun u => if inP u then 0 else
          (if a = x then 0 else pairW W u a * pairW W u a)
          + (if b = x then 0 else pairW W u b * pairW W u b)
          + (if c = x then 0 else pairW W u c * pairW W u c)
          + (if d = x then 0 else pairW W u d * pairW W u d))
      + sumPairs N (fun u v => if inP u ∨ inP v then 0 else W (.two u v) * W (.two u v)) := by
    intro x hx
    rw [hsum2_P]
    have hmid : sumRange N (fun u => if inP u then 0 else
        (if u < a then (if u = x ∨ a = x then 0 else W (.two u a) * W (.two u a)) else (if a = x ∨ u = x then 0 else W (.two a u) * W (.two a u)))
        + (if u < b then (if u = x ∨ b = x then 0 else W (.two u b) * W (.two u b)) else (if b = x ∨ u = x then 0 else W (.two b u) * W (.two b u)))
        + (if u < c then (if u = x ∨ c = x then 0 else W (.two u c) * W (.two u c)) else (if c = x ∨ u = x then 0 else W (.two c u) * W (.two c u)))
        + (if u < d then (if u = x ∨ d = x then 0 else W (.two u d) * W (.two u d)) else (if d = x ∨ u = x then 0 else W (.two d u) * W (.two d u)))) =
        sumRange N (fun u => if inP u then 0 else
          (if a = x then 0 else pairW W u a * pairW W u a)
          + (if b = x then 0 else pairW W u b * pairW W u b)
          + (if c = x then 0 else pairW W u c * pairW W u c)
          + (if d = x then 0 else pairW W u d * pairW W u d)) := by
      apply sumRange_congr; intro u _
      by_cases hpu : inP u
      · simp [hpu]
      · have hux : u ≠ x := fun h => hpu (h ▸ hx)
        have hterm : ∀ y : Nat,
            (if u < y then (if u = x ∨ y = x then 0 else W (.two u y) * W (.two u y))
             else (if y = x ∨ u = x then 0 else W (.two y u) * W (.two y u))) =
            (if y = x then 0 else pairW W u y * pairW W u y) := by
          intro y; unfold pairW
          by_cases hyx : y = x <;> by_cases hlt : u < y <;> simp [hyx, hlt, hux]
        simp only [hpu, ite_false, hterm a, hterm b, hterm c, hterm d]
    have htail : sumPairs N (fun u v => if inP u ∨ inP v then 0 else if u = x ∨ v = x then 0 else W (.two u v) * W (.two u v)) =
        sumPairs N (fun u v => if inP u ∨ inP v then 0 else W (.two u v) * W (.two u v)) := by
      apply sumPairs_congr; intro u v _ _
      by_cases hpuv : inP u ∨ inP v
      · simp [hpuv]
      · have hne : ¬ (u = x ∨ v = x) := by rintro (rfl | rfl) <;> exact hpuv (by simp [hx])
        simp [hpuv, hne]
    rw [hmid, htail]
  have hQ5_sum : 0 ≤ 16 * sumRange N (fun u => if inP u then 0 else
      Q5 (W (.one u)) (pairW W u a) (pairW W u b) (pairW W u c) (pairW W u d)) :=
    Int.mul_nonneg (by omega) (sumRange_nonneg (fun u _ => by split; exact Int.le_refl 0; exact Q5_nonneg _ _ _ _ _))
  have hOut_sum : 0 ≤ 19712 * sumPairs N (fun u v => if inP u ∨ inP v then 0 else W (.two u v) * W (.two u v)) :=
    Int.mul_nonneg (by omega) (sumPairs_nonneg (fun u v _ _ => by split; exact Int.le_refl 0; exact sq_nonneg _))
  have hQ11_nn := Q11_nonneg (W .empty) (W (.one a)) (W (.one b)) (W (.one c)) (W (.one d))
      (W (.two a b)) (W (.two a c)) (W (.two a d)) (W (.two b c)) (W (.two b d)) (W (.two c d))
  -- Prove the exact algebraic identity RHS - LHS = Q11 + 16 * ∑_{u ∉ P} Q5 + 19712 * ∑_{u,v ∉ P} W_{uv}^2!
  rw [hQx a (Or.inl rfl), hQx b (Or.inr (Or.inl rfl)),
      hQx c (Or.inr (Or.inr (Or.inl rfl))), hQx d (Or.inr (Or.inr (Or.inr rfl))),
      hPx a (Or.inl rfl), hPx b (Or.inr (Or.inl rfl)),
      hPx c (Or.inr (Or.inr (Or.inl rfl))), hPx d (Or.inr (Or.inr (Or.inr rfl))),
      hS1, hS2]
  -- Simplify all distinctness ifs on `a < b < c < d`
  have hab' : a ≠ b := by omega
  have hac' : a ≠ c := by omega
  have had' : a ≠ d := by omega
  have hbc' : b ≠ c := by omega
  have hbd' : b ≠ d := by omega
  have hcd' : c ≠ d := by omega
  simp only [hab', hac', had', hbc', hbd', hcd', hab'.symm, hac'.symm, had'.symm, hbc'.symm, hbd'.symm, hcd'.symm,
             or_self, or_true, true_or, ite_true, ite_false]
  -- Simplify `pairW` on `a < b < c < d`
  have pab : pairW W a b = W (.two a b) := by unfold pairW; rw [ite_eq_left hab]
  have pba : pairW W b a = W (.two a b) := by unfold pairW; rw [ite_eq_right (by omega)]
  have pac : pairW W a c = W (.two a c) := by unfold pairW; rw [ite_eq_left (by omega)]
  have pca : pairW W c a = W (.two a c) := by unfold pairW; rw [ite_eq_right (by omega)]
  have pad : pairW W a d = W (.two a d) := by unfold pairW; rw [ite_eq_left (by omega)]
  have pda : pairW W d a = W (.two a d) := by unfold pairW; rw [ite_eq_right (by omega)]
  have pbc : pairW W b c = W (.two b c) := by unfold pairW; rw [ite_eq_left hbc]
  have pcb : pairW W c b = W (.two b c) := by unfold pairW; rw [ite_eq_right (by omega)]
  have pbd : pairW W b d = W (.two b d) := by unfold pairW; rw [ite_eq_left (by omega)]
  have pdb : pairW W d b = W (.two b d) := by unfold pairW; rw [ite_eq_right (by omega)]
  have pcd : pairW W c d = W (.two c d) := by unfold pairW; rw [ite_eq_left hcd]
  have pdc : pairW W d c = W (.two c d) := by unfold pairW; rw [ite_eq_right (by omega)]
  rw [pab, pba, pac, pca, pad, pda, pbc, pcb, pbd, pdb, pcd, pdc]
  -- Combine the `u ∉ P` sums into `16 * ∑_{u ∉ P} Q5`!
  have hU_comb :
      1360 * sumRange N (fun u => if inP u then 0 else W (.one u) * W (.one u))
      + 21760 * sumRange N (fun u => if inP u then 0 else
          (if u < a then W (.two u a) * W (.two u a) else W (.two a u) * W (.two a u))
          + (if u < b then W (.two u b) * W (.two u b) else W (.two b u) * W (.two b u))
          + (if u < c then W (.two u c) * W (.two u c) else W (.two c u) * W (.two c u))
          + (if u < d then W (.two u d) * W (.two u d) else W (.two d u) * W (.two d u)))
      - 32 * sumRange N (fun u => if inP u then 0 else (W (.one u) + 16 * pairW W u a) * (W (.one u) + 16 * pairW W u a))
      - 32 * sumRange N (fun u => if inP u then 0 else (W (.one u) + 16 * pairW W u b) * (W (.one u) + 16 * pairW W u b))
      - 32 * sumRange N (fun u => if inP u then 0 else (W (.one u) + 16 * pairW W u c) * (W (.one u) + 16 * pairW W u c))
      - 32 * sumRange N (fun u => if inP u then 0 else (W (.one u) + 16 * pairW W u d) * (W (.one u) + 16 * pairW W u d))
      - 512 * sumRange N (fun u => if inP u then 0 else 0 + pairW W u b * pairW W u b + pairW W u c * pairW W u c + pairW W u d * pairW W u d)
      - 512 * sumRange N (fun u => if inP u then 0 else pairW W u a * pairW W u a + 0 + pairW W u c * pairW W u c + pairW W u d * pairW W u d)
      - 512 * sumRange N (fun u => if inP u then 0 else pairW W u a * pairW W u a + pairW W u b * pairW W u b + 0 + pairW W u d * pairW W u d)
      - 512 * sumRange N (fun u => if inP u then 0 else pairW W u a * pairW W u a + pairW W u b * pairW W u b + pairW W u c * pairW W u c + 0)
      = 16 * sumRange N (fun u => if inP u then 0 else
          Q5 (W (.one u)) (pairW W u a) (pairW W u b) (pairW W u c) (pairW W u d)) := by
    rw [← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left,
        ← sumRange_add_fn, ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn,
        ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn, ← sumRange_sub_fn]
    apply sumRange_congr; intro u _
    by_cases hpu : inP u
    · simp [hpu]
    · simp only [hpu, ite_false]
      have hpw : ∀ y : Nat,
          (if u < y then W (.two u y) * W (.two u y) else W (.two y u) * W (.two y u)) =
          pairW W u y * pairW W u y := by
        intro y; unfold pairW; by_cases h : u < y <;> simp [h]
      rw [hpw a, hpw b, hpw c, hpw d]
      unfold Q5
      generalize W (.one u) = eu
      generalize pairW W u a = xa; generalize pairW W u b = xb
      generalize pairW W u c = xc; generalize pairW W u d = xd
      have hsq : ∀ x : Int, 32 * ((eu + 16 * x) * (eu + 16 * x)) =
          32 * (eu * eu) + 1024 * (eu * x) + 8192 * (x * x) := by
        intro x; simp only [Int.add_mul, Int.mul_add]
        have t1 : 32 * (eu * (16 * x)) = 512 * (eu * x) := by ac_rfl
        have t2 : 32 * (16 * x * eu) = 512 * (eu * x) := by ac_rfl
        have t3 : 32 * (16 * x * (16 * x)) = 8192 * (x * x) := by ac_rfl
        omega
      rw [hsq xa, hsq xb, hsq xc, hsq xd]
      have hq : 16 * (77 * (eu * eu) - 64 * eu * (xa + xb + xc + xd) + 752 * (xa * xa + xb * xb + xc * xc + xd * xd)) =
          1232 * (eu * eu) - 1024 * (eu * xa) - 1024 * (eu * xb) - 1024 * (eu * xc) - 1024 * (eu * xd)
          + 12032 * (xa * xa) + 12032 * (xb * xb) + 12032 * (xc * xc) + 12032 * (xd * xd) := by
        simp only [Int.mul_add, Int.mul_sub]
        have t0 : 16 * (77 * (eu * eu)) = 1232 * (eu * eu) := by ac_rfl
        have t1 : ∀ x : Int, 16 * (64 * eu * x) = 1024 * (eu * x) := fun x => by ac_rfl
        have t2 : ∀ x : Int, 16 * (752 * (x * x)) = 12032 * (x * x) := fun x => by ac_rfl
        rw [t0, t1 xa, t1 xb, t1 xc, t1 xd, t2 xa, t2 xb, t2 xc, t2 xd]; omega
      rw [hq]; simp only [Int.mul_add]; omega
  -- And check the 11-variable `P` terms match `Q11`!
  have hP_sq : ∀ x y : Int, (x + 16 * y) * (x + 16 * y) = x * x + 32 * (x * y) + 256 * (y * y) := by
    intro x y; simp only [Int.add_mul, Int.mul_add]
    have t1 : x * (16 * y) = 16 * (x * y) := by ac_rfl
    have t2 : 16 * y * x = 16 * (x * y) := by ac_rfl
    have t3 : 16 * y * (16 * y) = 256 * (y * y) := by ac_rfl
    omega
  simp only [hP_sq] at hU_comb ⊢
  unfold Q11 at hQ11_nn
  simp only [Int.mul_add, Int.add_mul] at hQ11_nn ⊢
  -- Normalize scalar multiplications on the P-block variables
  have norm64 : ∀ e x : Int, 64 * e * x = 64 * (e * x) := fun _ _ => by ac_rfl
  simp only [norm64] at hQ11_nn
  have m1 : ∀ x : Int, 2 * (32 * x) = 64 * x := fun _ => by ac_rfl
  have m2 : ∀ x : Int, 2 * (256 * x) = 512 * x := fun _ => by ac_rfl
  have m3 : ∀ x : Int, 2 * (16 * (32 * x)) = 1024 * x := fun _ => by ac_rfl
  have m4 : ∀ x : Int, 2 * (16 * (256 * x)) = 8192 * x := fun _ => by ac_rfl
  have m5 : ∀ x : Int, 2 * (16 * x) = 32 * x := fun _ => by ac_rfl
  have m7 : ∀ x : Int, 102 * (16 * x) = 1632 * x := fun _ => by ac_rfl
  have m8 : ∀ x : Int, 102 * (256 * x) = 26112 * x := fun _ => by ac_rfl
  simp only [m1, m2, m3, m4, m5, m7, m8]
  omega

/-! ## Section 4: Universal `N`-Independent Perturbation Row-Sum Bounds (`(1,2)≤24, (2,1)≤16, (2,2)≤1234`) -/

/-- Exact 4-AP unordered check on 4 elements `{p, q, r, s}`. -/
private abbrev is4AP4Unordered (p q r s : Nat) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s ∧ has4APList [p, q, r, s] = true

/-- Helper: given 4 distinct numbers forming a 4-AP, if we fix two of them `(i, x)` (`i ≠ x`),
    there are AT MOST 6 ordered pairs `(u, v)` (`u < v`) completing `{i, x}` to a 4-AP! -/
private theorem sumPairs_complete4AP_le_6 (N i x : Nat) :
    sumPairs N (fun u v => bInt (is4AP4Unordered i x u v)) ≤ 6 := by
  by_cases hix : i = x
  · subst hix
    have hz : sumPairs N (fun u v => bInt (is4AP4Unordered i i u v)) = 0 :=
      sumPairs_eq_zero (fun u v _ _ => bInt_neg (fun h => h.1 rfl))
    omega
  · have hsort2 : ∃ p q : Nat, p < q ∧ ((p = i ∧ q = x) ∨ (p = x ∧ q = i)) := by
      by_cases hlt : i < x
      · exact ⟨i, x, hlt, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨x, i, by omega, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨p, q, hpq, hix_pq⟩ := hsort2
    have hpt : ∀ u v, u < v → v < N →
        bInt (is4AP4Unordered i x u v) ≤
        bInt (u + p = 2 * q ∧ v + 2 * p = 3 * q) +
        bInt (2 * u = p + q ∧ 2 * v + p = 3 * q) +
        bInt (3 * u = 2 * p + q ∧ 3 * v = p + 2 * q) +
        bInt (u + q = 2 * p ∧ v + p = 2 * q) +
        bInt (2 * u + q = 3 * p ∧ 2 * v = p + q) +
        bInt (u + 2 * q = 3 * p ∧ v + q = 2 * p) := by
      intro u v huv _
      by_cases h : is4AP4Unordered i x u v
      · rw [bInt_pos h]
        obtain ⟨h1', h2', h3', h4', h5', h6', h4⟩ := h
        have hdisj : p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v := by
          rcases hix_pq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
        obtain ⟨a0, d0, hd0, m0, m1, m2, m3⟩ := has4APList_sound h4
        simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m0 m1 m2 m3
        have hm0 : a0 = p ∨ a0 = q ∨ a0 = u ∨ a0 = v := by rcases hix_pq with ⟨hpi, hqx⟩ | ⟨hpx, hqi⟩ <;> omega
        have hm1 : a0 + d0 = p ∨ a0 + d0 = q ∨ a0 + d0 = u ∨ a0 + d0 = v := by rcases hix_pq with ⟨hpi, hqx⟩ | ⟨hpx, hqi⟩ <;> omega
        have hm2 : a0 + 2 * d0 = p ∨ a0 + 2 * d0 = q ∨ a0 + 2 * d0 = u ∨ a0 + 2 * d0 = v := by rcases hix_pq with ⟨hpi, hqx⟩ | ⟨hpx, hqi⟩ <;> omega
        have hm3 : a0 + 3 * d0 = p ∨ a0 + 3 * d0 = q ∨ a0 + 3 * d0 = u ∨ a0 + 3 * d0 = v := by rcases hix_pq with ⟨hpi, hqx⟩ | ⟨hpx, hqi⟩ <;> omega
        clear m0 m1 m2 m3 h4 h1' h2' h3' h4' h5' h6' hix_pq
        have hnn1 := bInt_nonneg (u + p = 2 * q ∧ v + 2 * p = 3 * q)
        have hnn2 := bInt_nonneg (2 * u = p + q ∧ 2 * v + p = 3 * q)
        have hnn3 := bInt_nonneg (3 * u = 2 * p + q ∧ 3 * v = p + 2 * q)
        have hnn4 := bInt_nonneg (u + q = 2 * p ∧ v + p = 2 * q)
        have hnn5 := bInt_nonneg (2 * u + q = 3 * p ∧ 2 * v = p + q)
        have hnn6 := bInt_nonneg (u + 2 * q = 3 * p ∧ v + q = 2 * p)
        by_cases c0 : a0 = p
        · by_cases c1 : a0 + d0 = q
          · have hc : u + p = 2 * q ∧ v + 2 * p = 3 * q := by omega
            rw [bInt_pos hc]; omega
          · by_cases c2 : a0 + 2 * d0 = q
            · have hc : 2 * u = p + q ∧ 2 * v + p = 3 * q := by omega
              rw [bInt_pos hc]; omega
            · have hc : 3 * u = 2 * p + q ∧ 3 * v = p + 2 * q := by omega
              rw [bInt_pos hc]; omega
        · by_cases c1 : a0 + d0 = p
          · by_cases c2 : a0 + 2 * d0 = q
            · have hc : u + q = 2 * p ∧ v + p = 2 * q := by omega
              rw [bInt_pos hc]; omega
            · have hc : 2 * u + q = 3 * p ∧ 2 * v = p + q := by omega
              rw [bInt_pos hc]; omega
          · have hc : u + 2 * q = 3 * p ∧ v + q = 2 * p := by omega
            rw [bInt_pos hc]; omega
      · rw [bInt_neg h]
        have h1 := bInt_nonneg (u + p = 2 * q ∧ v + 2 * p = 3 * q)
        have h2 := bInt_nonneg (2 * u = p + q ∧ 2 * v + p = 3 * q)
        have h3 := bInt_nonneg (3 * u = 2 * p + q ∧ 3 * v = p + 2 * q)
        have h4 := bInt_nonneg (u + q = 2 * p ∧ v + p = 2 * q)
        have h5 := bInt_nonneg (2 * u + q = 3 * p ∧ 2 * v = p + q)
        have h6 := bInt_nonneg (u + 2 * q = 3 * p ∧ v + q = 2 * p)
        omega
    have hsum := sumPairs_le hpt
    rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hsum
    have u1 : sumPairs N (fun u v => bInt (u + p = 2 * q ∧ v + 2 * p = 3 * q)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    have u2 : sumPairs N (fun u v => bInt (2 * u = p + q ∧ 2 * v + p = 3 * q)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    have u3 : sumPairs N (fun u v => bInt (3 * u = 2 * p + q ∧ 3 * v = p + 2 * q)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    have u4 : sumPairs N (fun u v => bInt (u + q = 2 * p ∧ v + p = 2 * q)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    have u5 : sumPairs N (fun u v => bInt (2 * u + q = 3 * p ∧ 2 * v = p + q)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    have u6 : sumPairs N (fun u v => bInt (u + 2 * q = 3 * p ∧ v + q = 2 * p)) ≤ 1 :=
      sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => ⟨by omega, by omega⟩)
    omega

/-- Helper: given 3 distinct numbers `{u, v, x}`, at most 4 elements `i < N` complete `{u, v, x}` to a 4-AP! -/
private theorem sumRange_complete4AP_le_4 (N u v x : Nat) :
    sumRange N (fun i => bInt (is4AP4Unordered u v x i)) ≤ 4 := by
  by_cases hdist : u ≠ v ∧ u ≠ x ∧ v ≠ x
  · -- Sort `{u, v, x}` into plain `p < q < r` (no `min`/`max` unfolding overhead!)
    have hsort3 : ∃ p q r : Nat, p < q ∧ q < r ∧
        (p = u ∨ p = v ∨ p = x) ∧ (q = u ∨ q = v ∨ q = x) ∧ (r = u ∨ r = v ∨ r = x) ∧
        (∀ t, (t = u ∨ t = v ∨ t = x) → (t = p ∨ t = q ∨ t = r)) := by
      by_cases c1 : u < v
      · by_cases c2 : v < x
        · exact ⟨u, v, x, c1, c2, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), fun _ h => h⟩
        · by_cases c3 : u < x
          · exact ⟨u, x, v, c3, by omega, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), fun _ h => by omega⟩
          · exact ⟨x, u, v, by omega, c1, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl), fun _ h => by omega⟩
      · by_cases c2 : u < x
        · exact ⟨v, u, x, by omega, c2, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl), fun _ h => by omega⟩
        · by_cases c3 : v < x
          · exact ⟨v, x, u, c3, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl, fun _ h => by omega⟩
          · exact ⟨x, v, u, by omega, by omega, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl, fun _ h => by omega⟩
    obtain ⟨p, q, r, hp_lt_q, hq_lt_r, hp_u, hq_u, hr_u, huvx_pqr⟩ := hsort3
    have hpt : ∀ i, i < N →
        bInt (is4AP4Unordered u v x i) ≤
        bInt (i + q = 2 * p) +
        bInt (2 * i = p + q) +
        bInt (2 * i = q + r) +
        bInt (i + q = 2 * r) := by
      intro i _
      by_cases h : is4AP4Unordered u v x i
      · rw [bInt_pos h]
        obtain ⟨h1', h2', h3', h4', h5', h6', h4⟩ := h
        have hdisj : i ≠ p ∧ i ≠ q ∧ i ≠ r :=
          ⟨by rcases hp_u with h'|h'|h' <;> omega,
           by rcases hq_u with h'|h'|h' <;> omega,
           by rcases hr_u with h'|h'|h' <;> omega⟩
        obtain ⟨a0, d0, hd0, m0, m1, m2, m3⟩ := has4APList_sound h4
        simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at m0 m1 m2 m3
        have hm0 : a0 = p ∨ a0 = q ∨ a0 = r ∨ a0 = i := by
          rcases m0 with h' | h' | h' | h'
          · have := huvx_pqr a0 (Or.inl h'); omega
          · have := huvx_pqr a0 (Or.inr (Or.inl h')); omega
          · have := huvx_pqr a0 (Or.inr (Or.inr h')); omega
          · exact Or.inr (Or.inr (Or.inr h'))
        have hm1 : a0 + d0 = p ∨ a0 + d0 = q ∨ a0 + d0 = r ∨ a0 + d0 = i := by
          rcases m1 with h' | h' | h' | h'
          · have := huvx_pqr _ (Or.inl h'); omega
          · have := huvx_pqr _ (Or.inr (Or.inl h')); omega
          · have := huvx_pqr _ (Or.inr (Or.inr h')); omega
          · exact Or.inr (Or.inr (Or.inr h'))
        have hm2 : a0 + 2 * d0 = p ∨ a0 + 2 * d0 = q ∨ a0 + 2 * d0 = r ∨ a0 + 2 * d0 = i := by
          rcases m2 with h' | h' | h' | h'
          · have := huvx_pqr _ (Or.inl h'); omega
          · have := huvx_pqr _ (Or.inr (Or.inl h')); omega
          · have := huvx_pqr _ (Or.inr (Or.inr h')); omega
          · exact Or.inr (Or.inr (Or.inr h'))
        have hm3 : a0 + 3 * d0 = p ∨ a0 + 3 * d0 = q ∨ a0 + 3 * d0 = r ∨ a0 + 3 * d0 = i := by
          rcases m3 with h' | h' | h' | h'
          · have := huvx_pqr _ (Or.inl h'); omega
          · have := huvx_pqr _ (Or.inr (Or.inl h')); omega
          · have := huvx_pqr _ (Or.inr (Or.inr h')); omega
          · exact Or.inr (Or.inr (Or.inr h'))
        clear m0 m1 m2 m3 huvx_pqr h4 h1' h2' h3' h4' h5' h6' hp_u hq_u hr_u
        have h1 := bInt_nonneg (i + q = 2 * p)
        have h2 := bInt_nonneg (2 * i = p + q)
        have h3 := bInt_nonneg (2 * i = q + r)
        have h4n := bInt_nonneg (i + q = 2 * r)
        by_cases c0 : a0 = i
        · have hc : i + q = 2 * p := by omega
          rw [bInt_pos hc]; omega
        · by_cases c1 : a0 + d0 = i
          · have hc : 2 * i = p + q := by omega
            rw [bInt_pos hc]; omega
          · by_cases c2 : a0 + 2 * d0 = i
            · have hc : 2 * i = q + r := by omega
              rw [bInt_pos hc]; omega
            · have hc : i + q = 2 * r := by omega
              rw [bInt_pos hc]; omega
      · rw [bInt_neg h]
        have h1 := bInt_nonneg (i + q = 2 * p)
        have h2 := bInt_nonneg (2 * i = p + q)
        have h3 := bInt_nonneg (2 * i = q + r)
        have h4n := bInt_nonneg (i + q = 2 * r)
        omega
    have hsum := sumRange_le hpt
    rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn] at hsum
    have u1 : sumRange N (fun i => bInt (i + q = 2 * p)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by omega)
    have u2 : sumRange N (fun i => bInt (2 * i = p + q)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by omega)
    have u3 : sumRange N (fun i => bInt (2 * i = q + r)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by omega)
    have u4 : sumRange N (fun i => bInt (i + q = 2 * r)) ≤ 1 :=
      sumRange_bInt_unique (fun _ _ _ _ h1 h2 => by omega)
    omega
  · have hz : sumRange N (fun i => bInt (is4AP4Unordered u v x i)) = 0 :=
      sumRange_eq_zero (fun i _ => bInt_neg (fun h => hdist ⟨h.1, h.2.1, h.2.2.2.1⟩))
    omega

/-- Computable exact 5-AP unordered check on 5 elements `{u, v, x, w, z}`. -/
private def is5AP5Bool (u v x w z : Nat) : Bool :=
  let mn := min u (min v (min x (min w z)))
  let mx := max u (max v (max x (max w z)))
  let d := (mx - mn) / 4
  let S := [mn, mn + d, mn + 2 * d, mn + 3 * d, mn + 4 * d]
  (u != v) && (u != x) && (u != w) && (u != z) &&
  (v != x) && (v != w) && (v != z) &&
  (x != w) && (x != z) && (w != z) &&
  ((mx - mn) % 4 == 0) &&
  (0 < d) && memNat u S && memNat v S && memNat x S && memNat w S && memNat z S

/-- Exact 5-AP unordered predicate on 5 elements `{u, v, x, w, z}` (computable `Decidable`). -/
private abbrev is5AP5Unordered (u v x w z : Nat) : Prop :=
  is5AP5Bool u v x w z = true

private theorem not_five_distinct_in_four {u v x w z p0 p1 p2 p3 : Nat}
    (hu : u = p0 ∨ u = p1 ∨ u = p2 ∨ u = p3)
    (hv : v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3)
    (hx : x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3)
    (hw : w = p0 ∨ w = p1 ∨ w = p2 ∨ w = p3)
    (hz : z = p0 ∨ z = p1 ∨ z = p2 ∨ z = p3)
    (h1 : u ≠ v) (h2 : u ≠ x) (h3 : u ≠ w) (h4 : u ≠ z)
    (h5 : v ≠ x) (h6 : v ≠ w) (h7 : v ≠ z)
    (h8 : x ≠ w) (h9 : x ≠ z) (h10 : w ≠ z) : False := by
  rcases hu with rfl | rfl | rfl | rfl <;>
  rcases hv with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
  rcases hx with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
  rcases hw with rfl | rfl | rfl | rfl <;> (try contradiction) <;>
  rcases hz with rfl | rfl | rfl | rfl <;> contradiction

private theorem is5AP5Unordered_iff (u v x w z : Nat) :
    is5AP5Unordered u v x w z ↔
    ∃ a0 d0 : Nat, 0 < d0 ∧
      (u = a0 ∨ u = a0 + d0 ∨ u = a0 + 2 * d0 ∨ u = a0 + 3 * d0 ∨ u = a0 + 4 * d0) ∧
      (v = a0 ∨ v = a0 + d0 ∨ v = a0 + 2 * d0 ∨ v = a0 + 3 * d0 ∨ v = a0 + 4 * d0) ∧
      (x = a0 ∨ x = a0 + d0 ∨ x = a0 + 2 * d0 ∨ x = a0 + 3 * d0 ∨ x = a0 + 4 * d0) ∧
      (w = a0 ∨ w = a0 + d0 ∨ w = a0 + 2 * d0 ∨ w = a0 + 3 * d0 ∨ w = a0 + 4 * d0) ∧
      (z = a0 ∨ z = a0 + d0 ∨ z = a0 + 2 * d0 ∨ z = a0 + 3 * d0 ∨ z = a0 + 4 * d0) ∧
      u ≠ v ∧ u ≠ x ∧ u ≠ w ∧ u ≠ z ∧ v ≠ x ∧ v ≠ w ∧ v ≠ z ∧ x ≠ w ∧ x ≠ z ∧ w ≠ z := by
  unfold is5AP5Unordered is5AP5Bool
  constructor
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, memNat, Bool.or_false,
               Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, _⟩, hd⟩, hu⟩, hv⟩, hx⟩, hw⟩, hz⟩
    exact ⟨min u (min v (min x (min w z))), (max u (max v (max x (max w z))) - min u (min v (min x (min w z)))) / 4,
      hd, by omega, by omega, by omega, by omega, by omega, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨a0, d0, hd0, hu, hv, hx, hw, hz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hmn_hit : u = a0 ∨ v = a0 ∨ x = a0 ∨ w = a0 ∨ z = a0 := by
      by_cases hu0 : u = a0
      · exact Or.inl hu0
      · by_cases hv0 : v = a0
        · exact Or.inr (Or.inl hv0)
        · by_cases hx0 : x = a0
          · exact Or.inr (Or.inr (Or.inl hx0))
          · by_cases hw0 : w = a0
            · exact Or.inr (Or.inr (Or.inr (Or.inl hw0)))
            · by_cases hz0 : z = a0
              · exact Or.inr (Or.inr (Or.inr (Or.inr hz0)))
              · exact False.elim (not_five_distinct_in_four
                  (hu.resolve_left hu0) (hv.resolve_left hv0) (hx.resolve_left hx0)
                  (hw.resolve_left hw0) (hz.resolve_left hz0)
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    have hmx_hit : u = a0 + 4 * d0 ∨ v = a0 + 4 * d0 ∨ x = a0 + 4 * d0 ∨ w = a0 + 4 * d0 ∨ z = a0 + 4 * d0 := by
      have rm4 : ∀ t, (t = a0 ∨ t = a0 + d0 ∨ t = a0 + 2 * d0 ∨ t = a0 + 3 * d0 ∨ t = a0 + 4 * d0) →
          t ≠ a0 + 4 * d0 → t = a0 ∨ t = a0 + d0 ∨ t = a0 + 2 * d0 ∨ t = a0 + 3 * d0 := fun t ht hne => by omega
      by_cases hu4 : u = a0 + 4 * d0
      · exact Or.inl hu4
      · by_cases hv4 : v = a0 + 4 * d0
        · exact Or.inr (Or.inl hv4)
        · by_cases hx4 : x = a0 + 4 * d0
          · exact Or.inr (Or.inr (Or.inl hx4))
          · by_cases hw4 : w = a0 + 4 * d0
            · exact Or.inr (Or.inr (Or.inr (Or.inl hw4)))
            · by_cases hz4 : z = a0 + 4 * d0
              · exact Or.inr (Or.inr (Or.inr (Or.inr hz4)))
              · exact False.elim (not_five_distinct_in_four
                  (rm4 u hu hu4) (rm4 v hv hv4) (rm4 x hx hx4) (rm4 w hw hw4) (rm4 z hz hz4)
                  h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    have hge : a0 ≤ u ∧ a0 ≤ v ∧ a0 ≤ x ∧ a0 ≤ w ∧ a0 ≤ z := by
      refine ⟨by rcases hu with h|h|h|h|h <;> omega,
              by rcases hv with h|h|h|h|h <;> omega,
              by rcases hx with h|h|h|h|h <;> omega,
              by rcases hw with h|h|h|h|h <;> omega,
              by rcases hz with h|h|h|h|h <;> omega⟩
    have hle : u ≤ a0 + 4 * d0 ∧ v ≤ a0 + 4 * d0 ∧ x ≤ a0 + 4 * d0 ∧ w ≤ a0 + 4 * d0 ∧ z ≤ a0 + 4 * d0 := by
      refine ⟨by rcases hu with h|h|h|h|h <;> omega,
              by rcases hv with h|h|h|h|h <;> omega,
              by rcases hx with h|h|h|h|h <;> omega,
              by rcases hw with h|h|h|h|h <;> omega,
              by rcases hz with h|h|h|h|h <;> omega⟩
    have hmn : min u (min v (min x (min w z))) = a0 := by clear hu hv hx hw hz hmx_hit hle; omega
    have hmx : max u (max v (max x (max w z))) = a0 + 4 * d0 := by clear hu hv hx hw hz hmn_hit hge; omega
    simp only [hmn, hmx, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, memNat, Bool.or_false,
               Bool.or_eq_true, beq_iff_eq]
    have hmod : (a0 + 4 * d0 - a0) % 4 = 0 := by omega
    have hdiv : (a0 + 4 * d0 - a0) / 4 = d0 := by omega
    rw [hmod, hdiv]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, rfl⟩, hd0⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · clear hv hx hw hz hge hle hmn hmx hmn_hit hmx_hit; omega
    · clear hu hx hw hz hge hle hmn hmx hmn_hit hmx_hit; omega
    · clear hu hv hw hz hge hle hmn hmx hmn_hit hmx_hit; omega
    · clear hu hv hx hz hge hle hmn hmx hmn_hit hmx_hit; omega
    · clear hu hv hx hw hge hle hmn hmx hmn_hit hmx_hit; omega

private theorem five_slots_to_Q {a0 d0 p q r w z : Nat} (hd0 : 0 < d0) (hpq : p < q) (hqr : q < r) (hwz : w < z)
    (hp5 : p = a0 ∨ p = a0 + d0 ∨ p = a0 + 2 * d0 ∨ p = a0 + 3 * d0 ∨ p = a0 + 4 * d0)
    (hq5 : q = a0 ∨ q = a0 + d0 ∨ q = a0 + 2 * d0 ∨ q = a0 + 3 * d0 ∨ q = a0 + 4 * d0)
    (hr5 : r = a0 ∨ r = a0 + d0 ∨ r = a0 + 2 * d0 ∨ r = a0 + 3 * d0 ∨ r = a0 + 4 * d0)
    (hw5 : w = a0 ∨ w = a0 + d0 ∨ w = a0 + 2 * d0 ∨ w = a0 + 3 * d0 ∨ w = a0 + 4 * d0)
    (hz5 : z = a0 ∨ z = a0 + d0 ∨ z = a0 + 2 * d0 ∨ z = a0 + 3 * d0 ∨ z = a0 + 4 * d0)
    (hdisj : p ≠ w ∧ p ≠ z ∧ q ≠ w ∧ q ≠ z ∧ r ≠ w ∧ r ≠ z) :
    (w + 2 * q = 3 * p ∧ z + q = 2 * p) ∨
    (w + r = p + q ∧ z + q = p + r) ∨
    (w + q = 2 * p ∧ z + p = 2 * q) ∨
    (w + q = 2 * p ∧ z + q = 2 * r) ∨
    (w + q = p + r ∧ z + 2 * q = p + 2 * r) ∨
    (2 * w = p + q ∧ 2 * z = q + r) ∨
    (w + q = p + r ∧ z + q = 2 * r) ∨
    (w + p = 2 * q ∧ z + 2 * p = 3 * q) ∨
    (w + p = 2 * q ∧ z + p = q + r) ∨
    (w + q = 2 * r ∧ z + 2 * q = 3 * r) := by
  have hpqr_of : ∀ (s0 s1 s2 : Nat), s0 < s1 → s1 < s2 →
      (p = s0 ∨ p = s1 ∨ p = s2) → (q = s0 ∨ q = s1 ∨ q = s2) → (r = s0 ∨ r = s1 ∨ r = s2) →
      p = s0 ∧ q = s1 ∧ r = s2 := fun _ _ _ _ _ _ _ _ => by clear hp5 hq5 hr5 hw5 hz5; omega
  rcases hw5 with hw0 | hw1 | hw2 | hw3 | hw4 <;>
  rcases hz5 with hz0 | hz1 | hz2 | hz3 | hz4 <;>
  (try (clear hp5 hq5 hr5; omega))
  · have ⟨hp', hq', hr'⟩ := hpqr_of (a0 + 2 * d0) (a0 + 3 * d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩
  · have ⟨hp', hq', hr'⟩ := hpqr_of (a0 + d0) (a0 + 3 * d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩)
  · have ⟨hp', hq', hr'⟩ := hpqr_of (a0 + d0) (a0 + 2 * d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩))
  · have ⟨hp', hq', hr'⟩ := hpqr_of (a0 + d0) (a0 + 2 * d0) (a0 + 3 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩)))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + 3 * d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩))))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + 2 * d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩)))))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + 2 * d0) (a0 + 3 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩))))))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + d0) (a0 + 4 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩)))))))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + d0) (a0 + 3 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩))))))))
  · have ⟨hp', hq', hr'⟩ := hpqr_of a0 (a0 + d0) (a0 + 2 * d0) (by omega) (by omega) (by clear hq5 hr5; omega) (by clear hp5 hr5; omega) (by clear hp5 hq5; omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear hp5 hq5 hr5; omega, by clear hp5 hq5 hr5; omega⟩))))))))

/-- Helper: given 3 distinct numbers `{u, v, x}`, at most 10 ordered pairs `(w, z)` (`w < z`)
    complete `{u, v, x}` to a 5-AP (one for each of `C(5, 3) = 10` slot assignments)! -/
private theorem sumPairs_complete5AP_le_10 (N u v x : Nat) :
    sumPairs N (fun w z => bInt (is5AP5Unordered u v x w z)) ≤ 10 := by
  by_cases hdist : u ≠ v ∧ u ≠ x ∧ v ≠ x
  · have hsort3 : ∃ p q r : Nat, p < q ∧ q < r ∧
        (p = u ∨ p = v ∨ p = x) ∧ (q = u ∨ q = v ∨ q = x) ∧ (r = u ∨ r = v ∨ r = x) := by
      by_cases c1 : u < v
      · by_cases c2 : v < x
        · exact ⟨u, v, x, c1, c2, Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
        · by_cases c3 : u < x
          · exact ⟨u, x, v, c3, by omega, Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
          · exact ⟨x, u, v, by omega, c1, Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · by_cases c2 : u < x
        · exact ⟨v, u, x, by omega, c2, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
        · by_cases c3 : v < x
          · exact ⟨v, x, u, c3, by omega, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
          · exact ⟨x, v, u, by omega, by omega, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩
    obtain ⟨p, q, r, hpq, hqr, hp_u, hq_u, hr_u⟩ := hsort3
    let Q1 (w z : Nat) : Prop := w + 2 * q = 3 * p ∧ z + q = 2 * p
    let Q2 (w z : Nat) : Prop := w + r = p + q ∧ z + q = p + r
    let Q3 (w z : Nat) : Prop := w + q = 2 * p ∧ z + p = 2 * q
    let Q4 (w z : Nat) : Prop := w + q = 2 * p ∧ z + q = 2 * r
    let Q5' (w z : Nat) : Prop := w + q = p + r ∧ z + 2 * q = p + 2 * r
    let Q6 (w z : Nat) : Prop := 2 * w = p + q ∧ 2 * z = q + r
    let Q7 (w z : Nat) : Prop := w + q = p + r ∧ z + q = 2 * r
    let Q8 (w z : Nat) : Prop := w + p = 2 * q ∧ z + 2 * p = 3 * q
    let Q9 (w z : Nat) : Prop := w + p = 2 * q ∧ z + p = q + r
    let Q10 (w z : Nat) : Prop := w + q = 2 * r ∧ z + 2 * q = 3 * r
    have hpt : ∀ w z, w < z → z < N →
        bInt (is5AP5Unordered u v x w z) ≤
        bInt (Q1 w z) + bInt (Q2 w z) + bInt (Q3 w z) + bInt (Q4 w z) + bInt (Q5' w z) +
        bInt (Q6 w z) + bInt (Q7 w z) + bInt (Q8 w z) + bInt (Q9 w z) + bInt (Q10 w z) := by
      intro w z hwz _
      have n1 := bInt_nonneg (Q1 w z); have n2 := bInt_nonneg (Q2 w z)
      have n3 := bInt_nonneg (Q3 w z); have n4 := bInt_nonneg (Q4 w z)
      have n5 := bInt_nonneg (Q5' w z); have n6 := bInt_nonneg (Q6 w z)
      have n7 := bInt_nonneg (Q7 w z); have n8 := bInt_nonneg (Q8 w z)
      have n9 := bInt_nonneg (Q9 w z); have n10 := bInt_nonneg (Q10 w z)
      by_cases h : is5AP5Unordered u v x w z
      · rw [bInt_pos h]
        obtain ⟨a0, d0, hd0, hu5, hv5, hx5, hw5, hz5, hd_all⟩ := (is5AP5Unordered_iff u v x w z).mp h
        have hp5 : p = a0 ∨ p = a0 + d0 ∨ p = a0 + 2 * d0 ∨ p = a0 + 3 * d0 ∨ p = a0 + 4 * d0 := by
          rcases hp_u with h'|h'|h' <;> rw [h']; exact hu5; exact hv5; exact hx5
        have hq5 : q = a0 ∨ q = a0 + d0 ∨ q = a0 + 2 * d0 ∨ q = a0 + 3 * d0 ∨ q = a0 + 4 * d0 := by
          rcases hq_u with h'|h'|h' <;> rw [h']; exact hu5; exact hv5; exact hx5
        have hr5 : r = a0 ∨ r = a0 + d0 ∨ r = a0 + 2 * d0 ∨ r = a0 + 3 * d0 ∨ r = a0 + 4 * d0 := by
          rcases hr_u with h'|h'|h' <;> rw [h']; exact hu5; exact hv5; exact hx5
        have hdisj : p ≠ w ∧ p ≠ z ∧ q ≠ w ∧ q ≠ z ∧ r ≠ w ∧ r ≠ z := by
          obtain ⟨_, _, h_uw, h_uz, _, h_vw, h_vz, h_xw, h_xz, _⟩ := hd_all
          refine ⟨by rcases hp_u with h'|h'|h' <;> omega, by rcases hp_u with h'|h'|h' <;> omega,
                  by rcases hq_u with h'|h'|h' <;> omega, by rcases hq_u with h'|h'|h' <;> omega,
                  by rcases hr_u with h'|h'|h' <;> omega, by rcases hr_u with h'|h'|h' <;> omega⟩
        have hq := five_slots_to_Q hd0 hpq hqr hwz hp5 hq5 hr5 hw5 hz5 hdisj
        rcases hq with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
        · rw [bInt_pos (show Q1 w z from hc)]; omega
        · rw [bInt_pos (show Q2 w z from hc)]; omega
        · rw [bInt_pos (show Q3 w z from hc)]; omega
        · rw [bInt_pos (show Q4 w z from hc)]; omega
        · rw [bInt_pos (show Q5' w z from hc)]; omega
        · rw [bInt_pos (show Q6 w z from hc)]; omega
        · rw [bInt_pos (show Q7 w z from hc)]; omega
        · rw [bInt_pos (show Q8 w z from hc)]; omega
        · rw [bInt_pos (show Q9 w z from hc)]; omega
        · rw [bInt_pos (show Q10 w z from hc)]; omega
      · rw [bInt_neg h]; omega
    have hsum := sumPairs_le hpt
    rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn,
        sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hsum
    have u1 : sumPairs N (fun w z => bInt (Q1 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q1] at h1 h2; omega)
    have u2 : sumPairs N (fun w z => bInt (Q2 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q2] at h1 h2; omega)
    have u3 : sumPairs N (fun w z => bInt (Q3 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q3] at h1 h2; omega)
    have u4 : sumPairs N (fun w z => bInt (Q4 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q4] at h1 h2; omega)
    have u5 : sumPairs N (fun w z => bInt (Q5' w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q5'] at h1 h2; omega)
    have u6 : sumPairs N (fun w z => bInt (Q6 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q6] at h1 h2; omega)
    have u7 : sumPairs N (fun w z => bInt (Q7 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q7] at h1 h2; omega)
    have u8 : sumPairs N (fun w z => bInt (Q8 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q8] at h1 h2; omega)
    have u9 : sumPairs N (fun w z => bInt (Q9 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q9] at h1 h2; omega)
    have u10 : sumPairs N (fun w z => bInt (Q10 w z)) ≤ 1 := sumPairs_bInt_unique (fun _ _ _ _ _ _ _ _ h1 h2 => by dsimp only [Q10] at h1 h2; omega)
    omega
  · have hz : sumPairs N (fun w z => bInt (is5AP5Unordered u v x w z)) = 0 :=
      sumPairs_eq_zero (fun w z _ _ => bInt_neg (fun h => by
        obtain ⟨_, _, _, _, _, _, _, _, hd⟩ := (is5AP5Unordered_iff u v x w z).mp h
        exact hdist ⟨hd.1, hd.2.1, hd.2.2.2.2.1⟩))
    omega

/-- `chiEval inI inJ f0 U = 0` whenever `U.length ≤ 3`! -/
private theorem chiEval_f0_len_le_3 (inI inJ : Nat → Bool) {U : List Nat} (hlen : U.length ≤ 3) :
    chiEval inI inJ f0 U = 0 :=
  chiEval_eq_zero_of_all_zero inI inJ f0 U (fun S hS => by
    unfold f0; rw [has4APList_len_le_3 (Nat.le_trans hS hlen)]; rfl)

/-- `chiEvalX` vanishes whenever `g S = 0` on all lists of length `≤ V.length + 1`. -/
private theorem chiEvalX_eq_zero_of_all_zero (x : Nat) (inI inJ : Nat → Bool) (g : List Nat → Int) :
    ∀ (V : List Nat), (∀ S : List Nat, S.length ≤ V.length + 1 → g S = 0) → chiEvalX x inI inJ g V = 0
  | [], hg => hg [x] (by simp)
  | hd :: xs, hg => by
    simp only [chiEvalX]
    by_cases hxeq : (hd == x) = true
    · rw [ite_eq_left hxeq]
      have hz : chiEval inI inJ (fun S => g (x :: S)) xs = 0 :=
        chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hg (x :: S) (by simp only [List.length_cons] at hS ⊢; omega))
      rw [hz, Int.mul_zero]
    · rw [ite_eq_right hxeq]
      have h1 : chiEvalX x inI inJ (fun S => g (hd :: S)) xs = 0 :=
        chiEvalX_eq_zero_of_all_zero x inI inJ (fun S => g (hd :: S)) xs
          (fun S hS => hg (hd :: S) (by simp only [List.length_cons] at hS ⊢; omega))
      have h2 : chiEvalX x inI inJ g xs = 0 :=
        chiEvalX_eq_zero_of_all_zero x inI inJ g xs
          (fun S hS => hg S (by simp only [List.length_cons]; omega))
      rw [h1, h2]; cases inI hd <;> cases inJ hd <;> simp

private theorem chiEvalX_f0_len_le_2 (x : Nat) (inI inJ : Nat → Bool) {U : List Nat} (hlen : U.length ≤ 2) :
    chiEvalX x inI inJ f0 U = 0 :=
  chiEvalX_eq_zero_of_all_zero x inI inJ f0 U (fun S hS => by
    unfold f0; rw [has4APList_len_le_3 (by omega)]; rfl)

/-- Helper: `chiEval` on a 3-element list when `g S = 0` for `|S| ≤ 2` reduces to `wTake u0 * wTake u1 * wTake u2 * g [u0, u1, u2]`. -/
private theorem chiEval_len3_top (inI inJ : Nat → Bool) (g : List Nat → Int) (u0 u1 u2 : Nat)
    (hg2 : ∀ S : List Nat, S.length ≤ 2 → g S = 0)
    (hcov : ∀ y ∈ [u0, u1, u2], inI y = true ∨ inJ y = true) :
    chiEval inI inJ g [u0, u1, u2] = wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * g [u0, u1, u2] := by
  have step : ∀ (h : Nat) (ts : List Nat) (fn : List Nat → Int),
      (inI h = true ∨ inJ h = true) →
      (∀ S, S.length ≤ ts.length → fn S = 0) →
      chiEval inI inJ fn (h :: ts) = wTake inI inJ h * chiEval inI inJ (fun S => fn (h :: S)) ts := by
    intro h ts fn hc hfn
    have hz : chiEval inI inJ fn ts = 0 := chiEval_eq_zero_of_all_zero _ _ _ _ hfn
    simp only [chiEval, wTake, hz]
    cases hi : inI h <;> cases hj : inJ h
    · rw [hi, hj] at hc; rcases hc with h' | h' <;> cases h'
    · simp
    · simp
    · simp
  rw [step u0 [u1, u2] g (hcov u0 (by simp)) (fun S hS => hg2 S (by simp at hS; omega))]
  rw [step u1 [u2] (fun S => g (u0 :: S)) (hcov u1 (by simp)) (fun S hS => hg2 (u0 :: S) (by simp at hS ⊢; omega))]
  rw [step u2 [] (fun S => g (u0 :: u1 :: S)) (hcov u2 (by simp)) (fun S hS => hg2 (u0 :: u1 :: S) (by simp at hS ⊢; omega))]
  dsimp only [chiEval]; ac_rfl

/-- Exact `chiEvalX x` magnitude bound on 3-element sorted lists `[u0, u1, u2]`! -/
private theorem absInt_chiEvalX_len3 (x : Nat) (inI inJ : Nat → Bool) (u0 u1 u2 : Nat)
    (h01 : u0 < u1) (h12 : u1 < u2)
    (hcov : ∀ y ∈ [u0, u1, u2], inI y = true ∨ inJ y = true) :
    absInt (chiEvalX x inI inJ f0 [u0, u1, u2]) ≤
      absInt (wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2) * bInt (is4AP4Unordered u0 u1 u2 x) := by
  by_cases hmem : memNat x [u0, u1, u2] = true
  · have hz : chiEvalX x inI inJ f0 [u0, u1, u2] = 0 := by
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hmem
      rcases hmem with hx | hx | hx
      · subst x
        simp only [chiEvalX, beq_self_eq_true, ite_true]
        rw [chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => by unfold f0; rw [has4APList_len_le_3 (by simp at hS ⊢; omega)]; rfl), Int.mul_zero]
      · subst x
        have hne0 : (u0 == u1) = false := beq_false_of_ne (by omega)
        simp only [chiEvalX, hne0, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
        have z1 : chiEval inI inJ (fun S => f0 (u0 :: u1 :: S)) [u2] = 0 :=
          chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => by unfold f0; rw [has4APList_len_le_3 (by simp at hS ⊢; omega)]; rfl)
        have z2 : chiEval inI inJ (fun S => f0 (u1 :: S)) [u2] = 0 :=
          chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => by unfold f0; rw [has4APList_len_le_3 (by simp at hS ⊢; omega)]; rfl)
        rw [z1, z2]; cases inI u0 <;> cases inJ u0 <;> simp
      · subst x
        have hne0 : (u0 == u2) = false := beq_false_of_ne (by omega)
        have hne1 : (u1 == u2) = false := beq_false_of_ne (by omega)
        simp only [chiEvalX, hne0, hne1, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, chiEval]
        have f3 : ∀ L : List Nat, L.length ≤ 3 → f0 L = 0 := fun L hL => by unfold f0; rw [has4APList_len_le_3 hL]; rfl
        rw [f3 [u0, u1, u2] (by simp), f3 [u0, u2] (by simp), f3 [u1, u2] (by simp), f3 [u2] (by simp)]
        cases inI u0 <;> cases inJ u0 <;> cases inI u1 <;> cases inJ u1 <;> simp
    rw [hz, absInt_zero]
    exact Int.mul_nonneg (absInt_nonneg _) (bInt_nonneg _)
  · have hnot : memNat x [u0, u1, u2] = false := Bool.eq_false_iff.mpr hmem
    have hdist : x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 := by
      simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot; omega
    rw [chiEvalX_not_mem (fun _ _ h => f0_congr_mem h) hnot,
        chiEval_len3_top inI inJ (fun S => f0 (x :: S)) u0 u1 u2
          (fun S hS => by unfold f0; rw [has4APList_len_le_3 (by simp only [List.length_cons]; omega)]; rfl) hcov]
    have hf_eq : f0 [x, u0, u1, u2] = - bInt (is4AP4Unordered u0 u1 u2 x) := by
      have h4eq : has4APList [x, u0, u1, u2] = has4APList [u0, u1, u2, x] := by
        apply has4APList_congr_mem; intro z; simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> rfl
      unfold f0; rw [h4eq]
      by_cases h4 : has4APList [u0, u1, u2, x] = true
      · have hu : is4AP4Unordered u0 u1 u2 x := ⟨by omega, by omega, by omega, by omega, by omega, by omega, h4⟩
        rw [ite_eq_left h4, bInt_pos hu]
      · have hnu : ¬ is4AP4Unordered u0 u1 u2 x := fun h => h4 h.2.2.2.2.2.2
        rw [ite_eq_right h4, bInt_neg hnu]; rfl
    rw [hf_eq]
    by_cases h4 : is4AP4Unordered u0 u1 u2 x
    · rw [bInt_pos h4]
      have h1 : wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * (-1) =
          -(wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2) := by omega
      rw [h1, absInt_neg]; omega
    · rw [bInt_neg h4]; simp [absInt]

private theorem mobius5_abs_le (b0 b1 b2 b3 b4 : Bool)
    (h1 : b1 = true → b0 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false)
    (h2 : b2 = true → b0 = false ∧ b1 = false ∧ b3 = false ∧ b4 = false)
    (h3 : b3 = true → b0 = false ∧ b1 = false ∧ b2 = false ∧ b4 = false) :
    (absInt ((if (b0 || b1 || b2 || b3 || b4) = true then (-1 : Int) else 0)
      - (if b1 = true then -1 else 0) - (if b2 = true then -1 else 0)
      - (if b3 = true then -1 else 0) - (if b4 = true then -1 else 0)) ≤
      (if b0 = true then 1 else 0)) ∧
    (absInt ((if (b0 || b1 || b2 || b3 || b4) = true then (-1 : Int) else 0)
      - (if b0 = true then -1 else 0) - (if b2 = true then -1 else 0)
      - (if b3 = true then -1 else 0) - (if b4 = true then -1 else 0)) ≤
      (if b1 = true then 1 else 0) + (if (b0 && b4) = true then 1 else 0)) ∧
    (absInt ((if (b0 || b1 || b2 || b3 || b4) = true then (-1 : Int) else 0)
      - (if b0 = true then -1 else 0) - (if b1 = true then -1 else 0)
      - (if b3 = true then -1 else 0) - (if b4 = true then -1 else 0)) ≤
      (if b2 = true then 1 else 0) + (if (b0 && b4) = true then 1 else 0)) ∧
    (absInt ((if (b0 || b1 || b2 || b3 || b4) = true then (-1 : Int) else 0)
      - (if b0 = true then -1 else 0) - (if b1 = true then -1 else 0)
      - (if b2 = true then -1 else 0) - (if b4 = true then -1 else 0)) ≤
      (if b3 = true then 1 else 0) + (if (b0 && b4) = true then 1 else 0)) ∧
    (absInt ((if (b0 || b1 || b2 || b3 || b4) = true then (-1 : Int) else 0)
      - (if b0 = true then -1 else 0) - (if b1 = true then -1 else 0)
      - (if b2 = true then -1 else 0) - (if b3 = true then -1 else 0)) ≤
      (if b4 = true then 1 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
  (try (have := h1 rfl; simp at this)) <;>
  (try (have := h2 rfl; simp at this)) <;>
  (try (have := h3 rfl; simp at this)) <;>
  decide

/-- Exact 5-element Möbius cancellation lemma for `chiEvalX x inI inJ f0 [u0, u1, u2, u3]`
    when `inI, inJ` are disjoint covering `[u0, u1, u2, u3]`! -/
private theorem absInt_chiEvalX_len4_disj (x : Nat) (inI inJ : Nat → Bool) (u0 u1 u2 u3 : Nat)
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3)
    (hsym : ∀ y ∈ [u0, u1, u2, u3], (inI y = true ∧ inJ y = false) ∨ (inI y = false ∧ inJ y = true)) :
    absInt (chiEvalX x inI inJ f0 [u0, u1, u2, u3]) ≤
      (if memNat x [u0, u1, u2, u3] then 16 else 1) * bInt (is4AP4Unordered u0 u1 u2 u3)
      + bInt (is5AP5Unordered u0 u1 u2 u3 x) := by
  have hwt : ∀ y ∈ [u0, u1, u2, u3], wTake inI inJ y = 1 ∧ wSkip inI inJ y = -1 := by
    intro y hy; rcases hsym y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [wTake, wSkip, h1, h2]
  have hcov : ∀ y ∈ [u0, u1, u2, u3], inI y = true ∨ inJ y = true := by
    intro y hy; rcases hsym y hy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hmem_4ap : has4APList [u0, u1, u2, u3] = true ↔ is4AP4Unordered u0 u1 u2 u3 := by
    constructor
    · intro h; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h⟩
    · intro h; exact h.2.2.2.2.2.2
  by_cases hmem : memNat x [u0, u1, u2, u3] = true
  · rw [ite_eq_left hmem]
    have hnn5 := bInt_nonneg (is5AP5Unordered u0 u1 u2 u3 x)
    -- Every element in `[u0, u1, u2, u3]` has `inI && inJ = false` and `inI || inJ = true`, so `c = 16`!
    have hc16 : ∀ y ∈ [u0, u1, u2, u3],
        (if inI y && inJ y then (256 : Int) else if inI y || inJ y then 16 else 1) = 16 := by
      intro y hy; rcases hsym y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hchi3 : ∀ a0 a1 a2 : Nat,
        a0 ∈ [u0, u1, u2, u3] → a1 ∈ [u0, u1, u2, u3] → a2 ∈ [u0, u1, u2, u3] →
        ∀ g : List Nat → Int, (∀ S, S.length ≤ 2 → g S = 0) →
        chiEval inI inJ g [a0, a1, a2] = g [a0, a1, a2] := by
      intro a0 a1 a2 m0 m1 m2 g hg
      rw [chiEval_len3_top inI inJ g a0 a1 a2 hg (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> exact hcov _ (by assumption)),
          (hwt a0 m0).1, (hwt a1 m1).1, (hwt a2 m2).1]; omega
    have hstep_disj : ∀ y : Nat, y ∈ [u0, u1, u2, u3] → ∀ ts : List Nat, ∀ g : List Nat → Int,
        (y == x) = false →
        chiEvalX x inI inJ g (y :: ts) = chiEvalX x inI inJ (fun S => g (y :: S)) ts - chiEvalX x inI inJ g ts := by
      intro y hy ts g hne
      simp only [chiEvalX, hne]
      rcases hsym y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hf3 : ∀ S : List Nat, S.length ≤ 3 → f0 S = 0 := fun S hS => by unfold f0; rw [has4APList_len_le_3 hS]; rfl
    have heval : chiEvalX x inI inJ f0 [u0, u1, u2, u3] = 16 * f0 [u0, u1, u2, u3] := by
      simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hmem
      rcases hmem with hx | hx | hx | hx
      · subst x
        simp only [chiEvalX, beq_self_eq_true, ite_true, hc16 u0 (by simp)]
        rw [hchi3 u1 u2 u3 (by simp) (by simp) (by simp) _ (fun S hS => hf3 (u0 :: S) (by simp; omega))]
      · subst x
        rw [hstep_disj u0 (by simp) _ _ (beq_false_of_ne (by omega))]
        have hz_skip : chiEvalX u1 inI inJ f0 [u1, u2, u3] = 0 := by
          simp only [chiEvalX, beq_self_eq_true, ite_true]
          rw [chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u1 :: S) (by simp at hS ⊢; omega)), Int.mul_zero]
        rw [hz_skip, Int.sub_zero]
        simp only [chiEvalX, beq_self_eq_true, ite_true, hc16 u1 (by simp)]
        have hstep2 : chiEval inI inJ (fun S => f0 (u0 :: u1 :: S)) [u2, u3] = f0 [u0, u1, u2, u3] := by
          have hc2 := hsym u2 (by simp); have hc3 := hsym u3 (by simp)
          simp only [chiEval]
          rw [hf3 [u0, u1, u2] (by simp), hf3 [u0, u1, u3] (by simp), hf3 [u0, u1] (by simp)]
          rcases hc2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hc3 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> simp [a1, a2, b1, b2]
        rw [hstep2]
      · subst x
        have h0 : chiEvalX u2 inI inJ f0 [u1, u2, u3] = 0 := by
          rw [hstep_disj u1 (by simp) _ _ (beq_false_of_ne (by omega))]
          simp only [chiEvalX, beq_self_eq_true, ite_true]
          have z1 : chiEval inI inJ (fun S => f0 (u1 :: u2 :: S)) [u3] = 0 :=
            chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u1 :: u2 :: S) (by simp at hS ⊢; omega))
          have z2 : chiEval inI inJ (fun S => f0 (u2 :: S)) [u3] = 0 :=
            chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u2 :: S) (by simp at hS ⊢; omega))
          rw [z1, z2]; simp
        rw [hstep_disj u0 (by simp) _ _ (beq_false_of_ne (by omega)), h0, Int.sub_zero,
            hstep_disj u1 (by simp) _ _ (beq_false_of_ne (by omega))]
        have h1 : chiEvalX u2 inI inJ (fun S => f0 (u0 :: S)) [u2, u3] = 0 := by
          simp only [chiEvalX, beq_self_eq_true, ite_true]
          rw [chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u2 :: S) (by simp at hS ⊢; omega)), Int.mul_zero]
        rw [h1, Int.sub_zero]
        simp only [chiEvalX, beq_self_eq_true, ite_true, hc16 u2 (by simp), chiEval]
        rw [hf3 [u0, u1, u2] (by simp)]
        rcases hsym u3 (by simp) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> simp [b1, b2]
      · subst x
        rw [hstep_disj u0 (by simp) _ _ (beq_false_of_ne (by omega))]
        have hz0 : chiEvalX u3 inI inJ f0 [u1, u2, u3] = 0 := by
          rw [hstep_disj u1 (by simp) _ _ (beq_false_of_ne (by omega)),
              hstep_disj u2 (by simp) _ _ (beq_false_of_ne (by omega)),
              hstep_disj u2 (by simp) _ _ (beq_false_of_ne (by omega))]
          simp only [chiEvalX, beq_self_eq_true, ite_true, chiEval,
                     hf3 [u1, u2, u3] (by simp), hf3 [u1, u3] (by simp), hf3 [u2, u3] (by simp), hf3 [u3] (by simp)]
          omega
        rw [hz0, Int.sub_zero, hstep_disj u1 (by simp) _ _ (beq_false_of_ne (by omega))]
        have hz1 : chiEvalX u3 inI inJ (fun S => f0 (u0 :: S)) [u2, u3] = 0 := by
          rw [hstep_disj u2 (by simp) _ _ (beq_false_of_ne (by omega))]
          simp only [chiEvalX, beq_self_eq_true, ite_true, chiEval,
                     hf3 [u0, u2, u3] (by simp), hf3 [u0, u3] (by simp)]
          omega
        rw [hz1, Int.sub_zero, hstep_disj u2 (by simp) _ _ (beq_false_of_ne (by omega))]
        simp only [chiEvalX, beq_self_eq_true, ite_true, hc16 u3 (by simp), chiEval,
                   hf3 [u0, u1, u3] (by simp)]
        omega
    rw [heval]
    unfold f0
    by_cases h4 : has4APList [u0, u1, u2, u3] = true
    · rw [ite_eq_left h4, bInt_pos (hmem_4ap.mp h4)]; simp [absInt]; omega
    · rw [ite_eq_right h4, bInt_neg (fun h => h4 (hmem_4ap.mpr h))]; simp [absInt]; omega
  · have hnot : memNat x [u0, u1, u2, u3] = false := Bool.eq_false_iff.mpr hmem
    rw [ite_eq_right hmem, Int.one_mul]
    have hdist : x ≠ u0 ∧ x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 := by
      simp only [memNat, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot; omega
    -- Expand `chiEvalX x` via `chiEvalX_not_mem` into the exact 5-term Möbius alternating sum!
    rw [chiEvalX_not_mem (fun _ _ h => f0_congr_mem h) hnot]
    have hexp : chiEval inI inJ (fun S => f0 (x :: S)) [u0, u1, u2, u3] =
        f0 [x, u0, u1, u2, u3]
        - f0 [x, u1, u2, u3] - f0 [x, u0, u2, u3] - f0 [x, u0, u1, u3] - f0 [x, u0, u1, u2] := by
      have hf2 : ∀ S : List Nat, S.length ≤ 2 → f0 (x :: S) = 0 := fun S hS => by
        unfold f0; rw [has4APList_len_le_3 (by simp only [List.length_cons]; omega)]; rfl
      have hs : ∀ y ∈ [u0, u1, u2, u3], ∀ ts g,
          chiEval inI inJ g (y :: ts) = chiEval inI inJ (fun S => g (y :: S)) ts - chiEval inI inJ g ts := by
        intro y hy ts g; simp only [chiEval]; rcases hsym y hy with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
      have h3 : ∀ a0 a1 a2 : Nat, a0 ∈ [u0, u1, u2, u3] → a1 ∈ [u0, u1, u2, u3] → a2 ∈ [u0, u1, u2, u3] →
          chiEval inI inJ (fun S => f0 (x :: S)) [a0, a1, a2] = f0 [x, a0, a1, a2] := by
        intro a0 a1 a2 m0 m1 m2
        rw [chiEval_len3_top inI inJ (fun S => f0 (x :: S)) a0 a1 a2 hf2
              (fun y hy => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> exact hcov _ (by assumption)),
            (hwt a0 m0).1, (hwt a1 m1).1, (hwt a2 m2).1]; omega
      rw [hs u0 (by simp), h3 u1 u2 u3 (by simp) (by simp) (by simp),
          hs u1 (by simp)]
      have h2_0 : chiEval inI inJ (fun S => f0 (x :: u0 :: S)) [u2, u3] = f0 [x, u0, u2, u3] := by
        rw [hs u2 (by simp), hs u3 (by simp), hs u3 (by simp)]
        dsimp only [chiEval]
        rw [hf2 [u0, u2] (by simp), hf2 [u0, u3] (by simp), hf2 [u0] (by simp)]; omega
      rw [h2_0, hs u2 (by simp)]
      have h1_01 : chiEval inI inJ (fun S => f0 (x :: u0 :: u1 :: S)) [u3] = f0 [x, u0, u1, u3] := by
        rw [hs u3 (by simp)]; dsimp only [chiEval]; rw [hf2 [u0, u1] (by simp)]; omega
      rw [h1_01, hs u3 (by simp)]; dsimp only [chiEval]; omega
    rw [hexp]
    -- Insert `x` into its exact sorted slot among `u0 < u1 < u2 < u3` and apply `five_set_4ap_exclusivity`!
    have hmob : ∀ (v0 v1 v2 v3 v4 : Nat), v0 < v1 → v1 < v2 → v2 < v3 → v3 < v4 →
        (∀ z, memNat z [v0, v1, v2, v3, v4] = memNat z [x, u0, u1, u2, u3]) →
        ((v0 = x ∧ v1 = u0 ∧ v2 = u1 ∧ v3 = u2 ∧ v4 = u3) ∨
         (v0 = u0 ∧ v1 = x ∧ v2 = u1 ∧ v3 = u2 ∧ v4 = u3) ∨
         (v0 = u0 ∧ v1 = u1 ∧ v2 = x ∧ v3 = u2 ∧ v4 = u3) ∨
         (v0 = u0 ∧ v1 = u1 ∧ v2 = u2 ∧ v3 = x ∧ v4 = u3) ∨
         (v0 = u0 ∧ v1 = u1 ∧ v2 = u2 ∧ v3 = u3 ∧ v4 = x)) →
        absInt (f0 [x, u0, u1, u2, u3]
          - f0 [x, u1, u2, u3] - f0 [x, u0, u2, u3] - f0 [x, u0, u1, u3] - f0 [x, u0, u1, u2]) ≤
        bInt (is4AP4Unordered u0 u1 u2 u3) + bInt (is5AP5Unordered u0 u1 u2 u3 x) := by
      intro v0 v1 v2 v3 v4 hv01 hv12 hv23 hv34 hmem5 hpos
      have hexcl := five_set_4ap_exclusivity hv01 hv12 hv23 hv34
      have h5 := has4APList_len5 hv01 hv12 hv23 hv34
      have h5_eq : f0 [x, u0, u1, u2, u3] = f0 [v0, v1, v2, v3, v4] := f0_congr_mem (fun z => (hmem5 z).symm)
      have h5ap_of : is4AP4 v0 v1 v2 v3 = true → is4AP4 v1 v2 v3 v4 = true → is5AP5Unordered u0 u1 u2 u3 x := by
        intro hL hR
        rw [is5AP5Unordered_iff]
        simp only [is4AP4, Bool.and_eq_true, beq_iff_eq] at hL hR
        have hall_in : ∀ y, memNat y [x, u0, u1, u2, u3] = true →
            y = v0 ∨ y = v0 + (v1 - v0) ∨ y = v0 + 2 * (v1 - v0) ∨ y = v0 + 3 * (v1 - v0) ∨ y = v0 + 4 * (v1 - v0) := by
          intro y hy; rw [← hmem5 y] at hy
          simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hy; omega
        exact ⟨v0, v1 - v0, by omega,
          hall_in u0 (by simp [memNat]), hall_in u1 (by simp [memNat]),
          hall_in u2 (by simp [memNat]), hall_in u3 (by simp [memNat]),
          hall_in x (by simp [memNat]),
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      -- Rewrite all five `has4APList` terms using the sorted 5-tuple `[v0,v1,v2,v3,v4]`!
      have hsub_eq : ∀ (a0 a1 a2 a3 : Nat) (L : List Nat),
          a0 < a1 → a1 < a2 → a2 < a3 → (∀ z, memNat z L = memNat z [a0, a1, a2, a3]) →
          has4APList L = is4AP4 a0 a1 a2 a3 := fun a0 a1 a2 a3 L h1 h2 h3 hm => by
        rw [has4APList_congr_mem hm, has4APList_len4 h1 h2 h3]
      have hnn4 := bInt_nonneg (is4AP4Unordered u0 u1 u2 u3)
      have hnn5 := bInt_nonneg (is5AP5Unordered u0 u1 u2 u3 x)
      rw [h5_eq]; unfold f0; rw [h5]
      rcases hpos with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
      · subst v0; subst v1; subst v2; subst v3; subst v4
        rw [hsub_eq x u1 u2 u3 _ (by omega) h12 h23 (fun z => rfl),
            hsub_eq x u0 u2 u3 _ hv01 (by omega) h23 (fun z => rfl),
            hsub_eq x u0 u1 u3 _ hv01 h01 (by omega) (fun z => rfl),
            hsub_eq x u0 u1 u2 _ hv01 h01 h12 (fun z => rfl)]
        dsimp only at hexcl
        have hm := (mobius5_abs_le _ _ _ _ _ hexcl.1 hexcl.2.1 hexcl.2.2).1
        have h4b : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is4AP4Unordered u0 u1 u2 u3) := by
          by_cases hb : is4AP4 u0 u1 u2 u3 = true
          · rw [ite_eq_left hb, bInt_pos (hmem_4ap.mp (by rw [has4APList_len4 h01 h12 h23]; exact hb))]; omega
          · rw [ite_eq_right hb]; exact hnn4
        omega
      · subst v0; subst v1; subst v2; subst v3; subst v4
        rw [hsub_eq x u1 u2 u3 _ hv12 h12 h23 (fun z => rfl),
            hsub_eq u0 x u2 u3 _ hv01 (by omega) h23 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 x u1 u3 _ hv01 hv12 (by omega) (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 x u1 u2 _ hv01 hv12 h12 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> rfl)]
        dsimp only at hexcl
        have hm := (mobius5_abs_le _ _ _ _ _ hexcl.1 hexcl.2.1 hexcl.2.2).2.1
        have h4b : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is4AP4Unordered u0 u1 u2 u3) := by
          by_cases hb : is4AP4 u0 u1 u2 u3 = true
          · rw [ite_eq_left hb, bInt_pos (hmem_4ap.mp (by rw [has4APList_len4 h01 h12 h23]; exact hb))]; omega
          · rw [ite_eq_right hb]; exact hnn4
        have h5b : (if (is4AP4 x u1 u2 u3 && is4AP4 u0 x u1 u2) = true then (1 : Int) else 0) ≤ bInt (is5AP5Unordered u0 u1 u2 u3 x) := by
          by_cases hb : (is4AP4 x u1 u2 u3 && is4AP4 u0 x u1 u2) = true
          · rw [ite_eq_left hb]; simp only [Bool.and_eq_true] at hb; rw [bInt_pos (h5ap_of hb.2 hb.1)]; omega
          · rw [ite_eq_right hb]; exact hnn5
        omega
      · subst v0; subst v1; subst v2; subst v3; subst v4
        rw [hsub_eq u1 x u2 u3 _ hv12 hv23 h23 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 x u2 u3 _ (by omega) hv23 h23 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 x u3 _ h01 hv12 (by omega) (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 x u2 _ h01 hv12 hv23 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> rfl)]
        dsimp only at hexcl
        have hm := (mobius5_abs_le _ _ _ _ _ hexcl.1 hexcl.2.1 hexcl.2.2).2.2.1
        have h4b : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is4AP4Unordered u0 u1 u2 u3) := by
          by_cases hb : is4AP4 u0 u1 u2 u3 = true
          · rw [ite_eq_left hb, bInt_pos (hmem_4ap.mp (by rw [has4APList_len4 h01 h12 h23]; exact hb))]; omega
          · rw [ite_eq_right hb]; exact hnn4
        have h5b : (if (is4AP4 u1 x u2 u3 && is4AP4 u0 u1 x u2) = true then (1 : Int) else 0) ≤ bInt (is5AP5Unordered u0 u1 u2 u3 x) := by
          by_cases hb : (is4AP4 u1 x u2 u3 && is4AP4 u0 u1 x u2) = true
          · rw [ite_eq_left hb]; simp only [Bool.and_eq_true] at hb; rw [bInt_pos (h5ap_of hb.2 hb.1)]; omega
          · rw [ite_eq_right hb]; exact hnn5
        omega
      · subst v0; subst v1; subst v2; subst v3; subst v4
        rw [hsub_eq u1 u2 x u3 _ h12 hv23 hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u2 x u3 _ (by omega) hv23 hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 x u3 _ h01 (by omega) hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 u2 x _ h01 h12 hv23 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> rfl)]
        dsimp only at hexcl
        have hm := (mobius5_abs_le _ _ _ _ _ hexcl.1 hexcl.2.1 hexcl.2.2).2.2.2.1
        have h4b : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is4AP4Unordered u0 u1 u2 u3) := by
          by_cases hb : is4AP4 u0 u1 u2 u3 = true
          · rw [ite_eq_left hb, bInt_pos (hmem_4ap.mp (by rw [has4APList_len4 h01 h12 h23]; exact hb))]; omega
          · rw [ite_eq_right hb]; exact hnn4
        have h5b : (if (is4AP4 u1 u2 x u3 && is4AP4 u0 u1 u2 x) = true then (1 : Int) else 0) ≤ bInt (is5AP5Unordered u0 u1 u2 u3 x) := by
          by_cases hb : (is4AP4 u1 u2 x u3 && is4AP4 u0 u1 u2 x) = true
          · rw [ite_eq_left hb]; simp only [Bool.and_eq_true] at hb; rw [bInt_pos (h5ap_of hb.2 hb.1)]; omega
          · rw [ite_eq_right hb]; exact hnn5
        omega
      · subst v0; subst v1; subst v2; subst v3; subst v4
        rw [hsub_eq u1 u2 u3 x _ h12 h23 hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u2 u3 x _ (by omega) h23 hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u2) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 u3 x _ h01 (by omega) hv34 (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u3) <;> rfl),
            hsub_eq u0 u1 u2 x _ h01 h12 (by omega) (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> rfl)]
        dsimp only at hexcl
        have hm := (mobius5_abs_le _ _ _ _ _ hexcl.1 hexcl.2.1 hexcl.2.2).2.2.2.2
        have h4b : (if is4AP4 u0 u1 u2 u3 = true then (1 : Int) else 0) ≤ bInt (is4AP4Unordered u0 u1 u2 u3) := by
          by_cases hb : is4AP4 u0 u1 u2 u3 = true
          · rw [ite_eq_left hb, bInt_pos (hmem_4ap.mp (by rw [has4APList_len4 h01 h12 h23]; exact hb))]; omega
          · rw [ite_eq_right hb]; exact hnn4
        omega
    by_cases c0 : x < u0
    · exact hmob x u0 u1 u2 u3 c0 h01 h12 h23 (fun _ => rfl) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · by_cases c1 : x < u1
      · exact hmob u0 x u1 u2 u3 (by omega) c1 h12 h23
          (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl)
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
      · by_cases c2 : x < u2
        · exact hmob u0 u1 x u2 u3 h01 (by omega) c2 h23
            (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl)
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))
        · by_cases c3 : x < u3
          · exact hmob u0 u1 u2 x u3 h01 h12 (by omega) c3
              (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl)
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
          · exact hmob u0 u1 u2 u3 x h01 h12 h23 (by omega)
              (fun z => by simp only [memNat, Bool.or_false]; cases (z == x) <;> cases (z == u0) <;> cases (z == u1) <;> cases (z == u2) <;> cases (z == u3) <;> rfl)
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))

/-- Helper: `deltaLoc2` vanishes whenever `|I ∪ J| ≤ 2`! -/
private theorem deltaLoc2_zero_of_len_le_2 {a b c d : Nat} {I J : Row2L3}
    (hlen : (unionRow2L3 I J).length ≤ 2) : deltaLoc2 a b c d I J = 0 := by
  unfold deltaLoc2; dsimp only
  rw [chiEval_f0_len_le_3 _ _ (by omega),
      chiEvalX_f0_len_le_2 a _ _ hlen, chiEvalX_f0_len_le_2 b _ _ hlen,
      chiEvalX_f0_len_le_2 c _ _ hlen, chiEvalX_f0_len_le_2 d _ _ hlen]; rfl

private theorem absInt_deltaLoc2_le_terms (a b c d : Nat) (I J : Row2L3) :
    absInt (deltaLoc2 a b c d I J) ≤
      51 * absInt (chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
      + absInt (chiEvalX a (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
      + absInt (chiEvalX b (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
      + absInt (chiEvalX c (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
      + absInt (chiEvalX d (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)) := by
  unfold deltaLoc2; dsimp only
  have t1 := absInt_sub_le (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX a (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX b (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX c (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
    (chiEvalX d (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
  have t2 := absInt_sub_le (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX a (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX b (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
    (chiEvalX c (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
  have t3 := absInt_sub_le (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J)
    - chiEvalX a (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
    (chiEvalX b (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
  have t4 := absInt_sub_le (51 * chiEval (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
    (chiEvalX a (fun z => I.mem z) (fun z => J.mem z) f0 (unionRow2L3 I J))
  have h51 : ∀ z : Int, absInt (51 * z) = 51 * absInt z := fun z => by unfold absInt; split <;> split <;> omega
  rw [h51] at t4; omega

/-- Pointwise bound on `|deltaLoc2 a b c d (.one i) (.two u v)|`: `≤ ∑_{x ∈ P} bInt (is4AP4Unordered i x u v)`! -/
private theorem absInt_deltaLoc2_12_le {a b c d i u v : Nat} (huv : u < v) :
    absInt (deltaLoc2 a b c d (.one i) (.two u v)) ≤
      bInt (is4AP4Unordered i a u v) + bInt (is4AP4Unordered i b u v)
      + bInt (is4AP4Unordered i c u v) + bInt (is4AP4Unordered i d u v) := by
  have hnn : ∀ x, 0 ≤ bInt (is4AP4Unordered i x u v) := fun x => bInt_nonneg _
  by_cases him : i = u ∨ i = v
  · have hU : unionRow2L3 (.one i) (.two u v) = [u, v] := by
      apply strictlySorted_ext
        (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two u v).toList from ⟨huv, trivial⟩))
        (show StrictlySorted [u, v] from ⟨huv, trivial⟩)
      intro z; rw [memNat_unionSorted]
      simp only [Row2L3.toList, memNat, Bool.or_false]
      rcases him with hi | hi <;> (subst i; cases (z == u) <;> cases (z == v) <;> rfl)
    have hz := deltaLoc2_zero_of_len_le_2 (a := a) (b := b) (c := c) (d := d) (by rw [hU]; simp)
    rw [hz, absInt_zero]
    have := hnn a; have := hnn b; have := hnn c; have := hnn d; omega
  · have h3 : ∀ x : Nat, absInt (chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) f0 (unionRow2L3 (.one i) (.two u v))) ≤
        bInt (is4AP4Unordered i x u v) := by
      intro x
      have hsort : ∀ (p q r : Nat), p < q → q < r → unionRow2L3 (.one i) (.two u v) = [p, q, r] →
          (p = i ∨ p = u ∨ p = v) → (q = i ∨ q = u ∨ q = v) → (r = i ∨ r = u ∨ r = v) →
          absInt (chiEvalX x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) f0 (unionRow2L3 (.one i) (.two u v))) ≤
          bInt (is4AP4Unordered i x u v) := by
        intro p q r hpq hqr hU hp hq hr
        rw [hU]
        have hcov : ∀ y ∈ [p, q, r], (Row2L3.one i).mem y = true ∨ (Row2L3.two u v).mem y = true := by
          intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp only [Row2L3.mem, Bool.or_eq_true, beq_iff_eq] <;> omega
        have hdisj : ∀ y ∈ [p, q, r], wTake (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) y = 1 := by
          intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          unfold wTake
          have hfalse : ((Row2L3.one i).mem y && (Row2L3.two u v).mem y) = false := by
            simp only [Row2L3.mem, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          rw [hfalse]; rfl
        have hb := absInt_chiEvalX_len3 x (fun z => (Row2L3.one i).mem z) (fun z => (Row2L3.two u v).mem z) p q r hpq hqr hcov
        rw [hdisj p (by simp), hdisj q (by simp), hdisj r (by simp)] at hb
        have h4eq : is4AP4Unordered p q r x ↔ is4AP4Unordered i x u v := by
          have hm : has4APList [p, q, r, x] = has4APList [i, x, u, v] := by
            apply has4APList_congr_mem; intro z
            have h1 : memNat z [p, q, r] = memNat z (unionRow2L3 (.one i) (.two u v)) := by rw [hU]
            unfold unionRow2L3 at h1; rw [memNat_unionSorted] at h1
            simp only [Row2L3.toList, memNat, Bool.or_false] at h1 ⊢
            cases hzx : (z == x) <;> simp_all [Bool.or_comm]
          unfold is4AP4Unordered; rw [hm]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩ <;> omega
        have hbi : bInt (is4AP4Unordered p q r x) = bInt (is4AP4Unordered i x u v) := by
          by_cases h : is4AP4Unordered i x u v
          · rw [bInt_pos h, bInt_pos (h4eq.mpr h)]
          · rw [bInt_neg h, bInt_neg (fun h' => h (h4eq.mp h'))]
        rw [hbi] at hb
        have h1 : absInt (1 * 1 * 1) = 1 := rfl
        rw [h1, Int.one_mul] at hb; exact hb
      by_cases h1 : i < u
      · exact hsort i u v h1 huv (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two u v).toList from ⟨huv, trivial⟩)) (show StrictlySorted [i, u, v] from ⟨h1, huv, trivial⟩) (fun z => by unfold unionRow2L3; rw [memNat_unionSorted]; simp [Row2L3.toList, memNat])) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      · by_cases h2 : i < v
        · exact hsort u i v (by omega) h2 (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two u v).toList from ⟨huv, trivial⟩)) (show StrictlySorted [u, i, v] from ⟨by omega, h2, trivial⟩) (fun z => by unfold unionRow2L3; rw [memNat_unionSorted]; simp only [Row2L3.toList, memNat, Bool.or_false]; cases (z == i) <;> cases (z == u) <;> cases (z == v) <;> rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
        · exact hsort u v i huv (by omega) (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two u v).toList from ⟨huv, trivial⟩)) (show StrictlySorted [u, v, i] from ⟨huv, by omega, trivial⟩) (fun z => by unfold unionRow2L3; rw [memNat_unionSorted]; simp only [Row2L3.toList, memNat, Bool.or_false]; cases (z == i) <;> cases (z == u) <;> cases (z == v) <;> rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    have hUlen : (unionRow2L3 (.one i) (.two u v)).length ≤ 3 := by
      have hlen := length_unionSorted_add_inter [i] [u, v] trivial ⟨huv, trivial⟩
      unfold unionRow2L3; simp only [Row2L3.toList, List.length_cons, List.length_nil] at hlen ⊢; omega
    have htri := absInt_deltaLoc2_le_terms a b c d (.one i) (.two u v)
    rw [chiEval_f0_len_le_3 _ _ hUlen, absInt_zero] at htri
    have ha := h3 a; have hb := h3 b; have hc := h3 c; have hd := h3 d; omega

/-- Row sum `(1, 2) ≤ 24` for ALL `N`, ALL `a, b, c, d`, and ALL `i < N`! -/
private theorem rowSum_loc2_12 (N a b c d i : Nat) :
    sumPairs N (fun u v => absInt (deltaLoc2 a b c d (.one i) (.two u v))) ≤ 24 := by
  have hle := sumPairs_le (N := N) (fun u v huv _ => absInt_deltaLoc2_12_le (a := a) (b := b) (c := c) (d := d) (i := i) huv)
  rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at hle
  have ha := sumPairs_complete4AP_le_6 N i a
  have hb := sumPairs_complete4AP_le_6 N i b
  have hc := sumPairs_complete4AP_le_6 N i c
  have hd := sumPairs_complete4AP_le_6 N i d
  omega

/-- Row sum `(2, 1) ≤ 16` for ALL `N`, ALL `a, b, c, d`, and ALL `u < v < N`! -/
private theorem rowSum_loc2_21 (N a b c d u v : Nat) (huv : u < v) :
    sumRange N (fun i => absInt (deltaLoc2 a b c d (.one i) (.two u v))) ≤ 16 := by
  have hle : sumRange N (fun i => absInt (deltaLoc2 a b c d (.one i) (.two u v))) ≤
      sumRange N (fun i => bInt (is4AP4Unordered u v a i) + bInt (is4AP4Unordered u v b i)
        + bInt (is4AP4Unordered u v c i) + bInt (is4AP4Unordered u v d i)) := by
    apply sumRange_le; intro i _
    have h1 := absInt_deltaLoc2_12_le (a := a) (b := b) (c := c) (d := d) (i := i) huv
    have hperm : ∀ x : Nat, bInt (is4AP4Unordered i x u v) = bInt (is4AP4Unordered u v x i) := by
      intro x
      have hiff : is4AP4Unordered i x u v ↔ is4AP4Unordered u v x i := by
        have hm : has4APList [i, x, u, v] = has4APList [u, v, x, i] := by
          apply has4APList_congr_mem; intro z; simp only [memNat, Bool.or_false]
          cases (z == i) <;> cases (z == x) <;> cases (z == u) <;> cases (z == v) <;> rfl
        unfold is4AP4Unordered; rw [hm]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩ <;> omega
      by_cases h : is4AP4Unordered u v x i
      · rw [bInt_pos h, bInt_pos (hiff.mpr h)]
      · rw [bInt_neg h, bInt_neg (fun h' => h (hiff.mp h'))]
    rw [hperm a, hperm b, hperm c, hperm d] at h1; exact h1
  rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn] at hle
  have ha := sumRange_complete4AP_le_4 N u v a
  have hb := sumRange_complete4AP_le_4 N u v b
  have hc := sumRange_complete4AP_le_4 N u v c
  have hd := sumRange_complete4AP_le_4 N u v d
  omega

/-- Row sum `(2, 2) ≤ 1234` for ALL `N`, ALL `a, b, c, d`, and ALL `u < v < N`! -/
private theorem rowSum_loc2_22 (N a b c d u v : Nat) (huv : u < v) :
    sumPairs N (fun w z => absInt (deltaLoc2 a b c d (.two u v) (.two w z))) ≤ 1234 := by
  -- Split `(w, z)` into: (A) `{w, z} = {u, v}` (0), (B) `|{u,v} ∩ {w,z}| = 1` (≤ 480), (C) disjoint (≤ 754)!
  let share1 (w z : Nat) : Prop := (w = u ∧ z ≠ v) ∨ (w = v ∧ z ≠ u) ∨ (z = u ∧ w ≠ v) ∨ (z = v ∧ w ≠ u)
  let disj (w z : Nat) : Prop := w ≠ u ∧ w ≠ v ∧ z ≠ u ∧ z ≠ v
  have hpt_split : ∀ w z, w < z → z < N →
      absInt (deltaLoc2 a b c d (.two u v) (.two w z)) ≤
      (if share1 w z then
        15 * (bInt (is4AP4Unordered u v a (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v b (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v c (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v d (if w = u ∨ w = v then z else w)))
       else 0)
      + (if disj w z then
          115 * bInt (is4AP4Unordered u v w z)
          + bInt (is5AP5Unordered u v a w z) + bInt (is5AP5Unordered u v b w z)
          + bInt (is5AP5Unordered u v c w z) + bInt (is5AP5Unordered u v d w z)
         else 0) := by
    intro w z hwz _
    by_cases hsame : w = u ∧ z = v
    · rcases hsame with ⟨hwu, hzv⟩; subst w; subst z
      have hU : unionRow2L3 (.two u v) (.two u v) = [u, v] := by
        apply strictlySorted_ext
          (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two u v).toList from ⟨huv, trivial⟩))
          (show StrictlySorted [u, v] from ⟨huv, trivial⟩)
        intro t; rw [memNat_unionSorted]; dsimp only [Row2L3.toList]; cases memNat t [u, v] <;> rfl
      rw [deltaLoc2_zero_of_len_le_2 (by rw [hU]; simp), absInt_zero]
      have h1 : ¬ share1 u v := by dsimp only [share1]; omega
      have h2 : ¬ disj u v := by dsimp only [disj]; omega
      rw [ite_eq_right h1, ite_eq_right h2]; omega
    · by_cases hsh : share1 w z
      · have hnd : ¬ disj w z := by dsimp only [share1, disj] at hsh ⊢; omega
        rw [ite_eq_left hsh, ite_eq_right hnd, Int.add_zero]
        let t := if w = u ∨ w = v then z else w
        have ht_ne : t ≠ u ∧ t ≠ v := by dsimp only [t, share1] at hsh ⊢; split <;> omega
        have hU_mem : ∀ y, memNat y (unionRow2L3 (.two u v) (.two w z)) = (y == u || y == v || y == t) := by
          intro y; unfold unionRow2L3; rw [memNat_unionSorted]
          simp only [Row2L3.toList, memNat, Bool.or_false]
          dsimp only [t, share1] at hsh ⊢
          rcases hsh with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩ | ⟨hzu, hwv⟩ | ⟨hzv, hwu⟩
          · subst w; simp only [true_or, ite_true]; cases (y == u) <;> cases (y == v) <;> cases (y == z) <;> rfl
          · subst w; simp only [or_true, ite_true]; cases (y == u) <;> cases (y == v) <;> cases (y == z) <;> rfl
          · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> rfl
          · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> rfl
        have hUlen : (unionRow2L3 (.two u v) (.two w z)).length ≤ 3 := by
          have hlen := length_unionSorted_add_inter [u, v] [w, z] ⟨huv, trivial⟩ ⟨hwz, trivial⟩
          have hcb : 1 ≤ countBoth (fun y => memNat y [u, v]) (fun y => memNat y [w, z]) (unionSorted [u, v] [w, z]) := by
            -- One shared vertex `s ∈ {u, v} ∩ {w, z}` is in `unionSorted`!
            have hs_ex : ∃ s, memNat s [u, v] = true ∧ memNat s [w, z] = true := by
              dsimp only [share1] at hsh
              rcases hsh with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact ⟨w, by simp [memNat], by simp [memNat]⟩
              · exact ⟨w, by simp [memNat], by simp [memNat]⟩
              · exact ⟨z, by simp [memNat], by simp [memNat]⟩
              · exact ⟨z, by simp [memNat], by simp [memNat]⟩
            obtain ⟨s, hs1, hs2⟩ := hs_ex
            have hsm : memNat s (unionSorted [u, v] [w, z]) = true := by rw [memNat_unionSorted, hs1]; rfl
            have hge : ∀ L : List Nat, memNat s L = true →
                1 ≤ countBoth (fun y => memNat y [u, v]) (fun y => memNat y [w, z]) L := by
              intro L hL; induction L with
              | nil => simp [memNat] at hL
              | cons y ys ihy =>
                simp only [countBoth]
                by_cases hys : y = s
                · subst hys; simp [hs1, hs2]
                · have hne : (s == y) = false := beq_false_of_ne (fun h => hys h.symm)
                  simp only [memNat, hne, Bool.false_or] at hL
                  have := ihy hL; omega
            exact hge _ hsm
          unfold unionRow2L3; simp only [Row2L3.toList, List.length_cons, List.length_nil] at hlen ⊢; omega
        have htri := absInt_deltaLoc2_le_terms a b c d (.two u v) (.two w z)
        rw [chiEval_f0_len_le_3 _ _ hUlen, absInt_zero] at htri
        have h3x : ∀ x : Nat,
            absInt (chiEvalX x (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) f0 (unionRow2L3 (.two u v) (.two w z))) ≤
            15 * bInt (is4AP4Unordered u v x t) := by
          intro x
          have hsort3 : ∀ (p q r : Nat), p < q → q < r → unionRow2L3 (.two u v) (.two w z) = [p, q, r] →
              (p = u ∨ p = v ∨ p = t) → (q = u ∨ q = v ∨ q = t) → (r = u ∨ r = v ∨ r = t) →
              absInt (chiEvalX x (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) f0 (unionRow2L3 (.two u v) (.two w z))) ≤
              15 * bInt (is4AP4Unordered u v x t) := by
            intro p q r hpq hqr hU hp hq hr
            rw [hU]
            have hcov : ∀ y ∈ [p, q, r], (Row2L3.two u v).mem y = true ∨ (Row2L3.two w z).mem y = true := by
              intro y hy
              have hm : memNat y (unionRow2L3 (.two u v) (.two w z)) = true := by
                rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl | rfl <;> simp [memNat]
              unfold unionRow2L3 at hm; rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList, Bool.or_eq_true] at hm
              exact hm
            have hb := absInt_chiEvalX_len3 x (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) p q r hpq hqr hcov
            -- Exactly ONE of `{p, q, r}` is in BOTH `{u, v}` and `{w, z}`, so `wTake p * wTake q * wTake r = 15`!
            have hwt_prod : absInt (wTake (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) p
                * wTake (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) q
                * wTake (fun y => (Row2L3.two u v).mem y) (fun y => (Row2L3.two w z).mem y) r) = 15 := by
              have hboth : ∀ y : Nat, ((Row2L3.two u v).mem y && (Row2L3.two w z).mem y) = true ↔
                  y = (if w = u ∨ w = v then w else z) := by
                intro y; simp only [Row2L3.mem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
                dsimp only [share1] at hsh
                rcases hsh with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩ | ⟨hzu, hwv⟩ | ⟨hzv, hwu⟩
                · subst w; simp only [true_or, ite_true]; constructor <;> intro h <;> omega
                · subst w; simp only [or_true, ite_true]; constructor <;> intro h <;> omega
                · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; constructor <;> intro h <;> omega
                · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; constructor <;> intro h <;> omega
              let s := if w = u ∨ w = v then w else z
              have hws : ∀ y : Nat, wTake (fun k => (Row2L3.two u v).mem k) (fun k => (Row2L3.two w z).mem k) y =
                  if y = s then 15 else 1 := by
                intro y; unfold wTake; by_cases hys : y = s
                · rw [ite_eq_left hys, ite_eq_left ((hboth y).mpr hys)]
                · rw [ite_eq_right hys, ite_eq_right (fun h => hys ((hboth y).mp h))]
              rw [hws p, hws q, hws r]
              have hs_in : s = p ∨ s = q ∨ s = r := by
                have hsu : s = u ∨ s = v := by dsimp only [s, share1] at hsh ⊢; split <;> omega
                have hm : memNat s (unionRow2L3 (.two u v) (.two w z)) = true := by
                  rw [hU_mem s]; rcases hsu with hs | hs <;> simp [hs]
                rw [hU] at hm; simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm; omega
              rcases hs_in with hs | hs | hs <;>
                simp [hs, show p ≠ q by omega, show p ≠ r by omega, show q ≠ r by omega,
                      show q ≠ p by omega, show r ≠ p by omega, show r ≠ q by omega, absInt]
            rw [hwt_prod] at hb
            have h4eq : is4AP4Unordered p q r x ↔ is4AP4Unordered u v x t := by
              have hm : has4APList [p, q, r, x] = has4APList [u, v, x, t] := by
                apply has4APList_congr_mem; intro y
                have h1 : memNat y [p, q, r] = memNat y (unionRow2L3 (.two u v) (.two w z)) := by rw [hU]
                rw [hU_mem y] at h1
                simp only [memNat, Bool.or_false] at h1 ⊢
                cases (y == x)
                · simp only [Bool.or_false, h1]; cases (y == u) <;> cases (y == v) <;> cases (y == t) <;> rfl
                · simp only [Bool.or_true, Bool.true_or]
              unfold is4AP4Unordered; rw [hm]; constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩ <;> omega
            have hbi : bInt (is4AP4Unordered p q r x) = bInt (is4AP4Unordered u v x t) := by
              by_cases h : is4AP4Unordered u v x t
              · rw [bInt_pos h, bInt_pos (h4eq.mpr h)]
              · rw [bInt_neg h, bInt_neg (fun h' => h (h4eq.mp h'))]
            rw [hbi] at hb; exact hb
          by_cases c1 : t < u
          · exact hsort3 t u v c1 huv (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two w z).toList from ⟨hwz, trivial⟩)) (show StrictlySorted [t, u, v] from ⟨c1, huv, trivial⟩) (fun y => by change memNat y (unionRow2L3 (.two u v) (.two w z)) = _; rw [hU_mem y]; simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == t) <;> rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          · by_cases c2 : t < v
            · exact hsort3 u t v (by omega) c2 (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two w z).toList from ⟨hwz, trivial⟩)) (show StrictlySorted [u, t, v] from ⟨by omega, c2, trivial⟩) (fun y => by change memNat y (unionRow2L3 (.two u v) (.two w z)) = _; rw [hU_mem y]; simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == t) <;> rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
            · exact hsort3 u v t huv (by omega) (strictlySorted_ext (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two w z).toList from ⟨hwz, trivial⟩)) (show StrictlySorted [u, v, t] from ⟨huv, by omega, trivial⟩) (fun y => by change memNat y (unionRow2L3 (.two u v) (.two w z)) = _; rw [hU_mem y]; simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == t) <;> rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
        have ha := h3x a; have hb := h3x b; have hc := h3x c; have hd := h3x d
        dsimp only [t] at ha hb hc hd
        omega
      · have hdj : disj w z := by dsimp only [share1, disj] at hsh ⊢; omega
        rw [ite_eq_right hsh, ite_eq_left hdj, Int.zero_add]
        have htri := absInt_deltaLoc2_le_terms a b c d (.two u v) (.two w z)
        -- Sort the 4 disjoint elements `{u, v, w, z}` into `[p0, p1, p2, p3]`!
        have h4case : ∀ (p0 p1 p2 p3 : Nat), p0 < p1 → p1 < p2 → p2 < p3 →
            unionRow2L3 (.two u v) (.two w z) = [p0, p1, p2, p3] →
            absInt (deltaLoc2 a b c d (.two u v) (.two w z)) ≤
              115 * bInt (is4AP4Unordered u v w z)
              + bInt (is5AP5Unordered u v a w z) + bInt (is5AP5Unordered u v b w z)
              + bInt (is5AP5Unordered u v c w z) + bInt (is5AP5Unordered u v d w z) := by
          intro p0 p1 p2 p3 h01 h12 h23 hU
          have hsym : ∀ y ∈ [p0, p1, p2, p3],
              ((Row2L3.two u v).mem y = true ∧ (Row2L3.two w z).mem y = false) ∨
              ((Row2L3.two u v).mem y = false ∧ (Row2L3.two w z).mem y = true) := by
            intro y hy
            have hm : memNat y (unionRow2L3 (.two u v) (.two w z)) = true := by
              rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl <;> simp [memNat]
            unfold unionRow2L3 at hm; rw [memNat_unionSorted, memNat_row2L3_toList, memNat_row2L3_toList, Bool.or_eq_true] at hm
            simp only [Row2L3.mem, Bool.or_eq_true, Bool.or_eq_false_iff, beq_iff_eq, beq_eq_false_iff_ne] at hm ⊢
            dsimp only [disj] at hdj; omega
          have hcov : ∀ y ∈ [p0, p1, p2, p3], (Row2L3.two u v).mem y = true ∨ (Row2L3.two w z).mem y = true :=
            fun y hy => by rcases hsym y hy with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
          have hwt1 : ∀ y ∈ [p0, p1, p2, p3], wTake (fun k => (Row2L3.two u v).mem k) (fun k => (Row2L3.two w z).mem k) y = 1 :=
            fun y hy => by unfold wTake; rcases hsym y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          have h4eq : is4AP4Unordered p0 p1 p2 p3 ↔ is4AP4Unordered u v w z := by
            have hm : has4APList [p0, p1, p2, p3] = has4APList [u, v, w, z] := by
              apply has4APList_congr_mem; intro y
              have h1 : memNat y [p0, p1, p2, p3] = memNat y (unionRow2L3 (.two u v) (.two w z)) := by rw [hU]
              unfold unionRow2L3 at h1; rw [memNat_unionSorted] at h1
              simp only [Row2L3.toList, memNat, Bool.or_false] at h1 ⊢
              rw [h1]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl
            unfold is4AP4Unordered; rw [hm]
            dsimp only [disj] at hdj
            constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.2.2.2.2.2.2⟩ <;> omega
          have hbi4 : bInt (is4AP4Unordered p0 p1 p2 p3) = bInt (is4AP4Unordered u v w z) := by
            by_cases h : is4AP4Unordered u v w z
            · rw [bInt_pos h, bInt_pos (h4eq.mpr h)]
            · rw [bInt_neg h, bInt_neg (fun h' => h (h4eq.mp h'))]
          have h5eq : ∀ x : Nat, bInt (is5AP5Unordered p0 p1 p2 p3 x) = bInt (is5AP5Unordered u v x w z) := by
            intro x
            have hmem_p : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3) ↔ (y = u ∨ y = v ∨ y = w ∨ y = z) := by
              intro y
              have h1 : memNat y [p0, p1, p2, p3] = memNat y (unionRow2L3 (.two u v) (.two w z)) := by rw [hU]
              unfold unionRow2L3 at h1; rw [memNat_unionSorted] at h1
              have hiff : memNat y [p0, p1, p2, p3] = true ↔ (memNat y [u, v] || memNat y [w, z]) = true := by rw [h1]; rfl
              simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hiff
              constructor
              · intro h; have := hiff.mp (by omega); omega
              · intro h; have := hiff.mpr (by omega); omega
            have hiff : is5AP5Unordered p0 p1 p2 p3 x ↔ is5AP5Unordered u v x w z := by
              rw [is5AP5Unordered_iff, is5AP5Unordered_iff]
              dsimp only [disj] at hdj
              have mp0 := (hmem_p p0).mp (Or.inl rfl); have mp1 := (hmem_p p1).mp (Or.inr (Or.inl rfl))
              have mp2 := (hmem_p p2).mp (Or.inr (Or.inr (Or.inl rfl))); have mp3 := (hmem_p p3).mp (Or.inr (Or.inr (Or.inr rfl)))
              have mu := (hmem_p u).mpr (Or.inl rfl); have mv := (hmem_p v).mpr (Or.inr (Or.inl rfl))
              have mw := (hmem_p w).mpr (Or.inr (Or.inr (Or.inl rfl))); have mz := (hmem_p z).mpr (Or.inr (Or.inr (Or.inr rfl)))
              constructor
              · rintro ⟨a0, d0, hd0, e0, e1, e2, e3, ex, hdall⟩
                obtain ⟨_, _, _, h0x, _, _, h1x, _, h2x, h3x⟩ := hdall
                have hne_x : ∀ y, (y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3) → y ≠ x := fun _ hy => by
                  rcases hy with rfl | rfl | rfl | rfl <;> assumption
                refine ⟨a0, d0, hd0, ?_, ?_, ex, ?_, ?_,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega, hne_x u mu,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega, hne_x v mv,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega,
                  (hne_x w mw).symm, (hne_x z mz).symm,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz e0 e1 e2 e3 ex; omega⟩
                · rcases mu with h'|h'|h'|h' <;> rw [h']; exact e0; exact e1; exact e2; exact e3
                · rcases mv with h'|h'|h'|h' <;> rw [h']; exact e0; exact e1; exact e2; exact e3
                · rcases mw with h'|h'|h'|h' <;> rw [h']; exact e0; exact e1; exact e2; exact e3
                · rcases mz with h'|h'|h'|h' <;> rw [h']; exact e0; exact e1; exact e2; exact e3
              · rintro ⟨a0, d0, hd0, eu, ev, ex, ew, ez, hdall⟩
                obtain ⟨_, hux, _, _, hvx, _, _, hxw, hxz, _⟩ := hdall
                have hne_x : ∀ y, (y = u ∨ y = v ∨ y = w ∨ y = z) → y ≠ x := fun _ hy => by
                  rcases hy with rfl | rfl | rfl | rfl
                  · exact hux
                  · exact hvx
                  · exact hxw.symm
                  · exact hxz.symm
                refine ⟨a0, d0, hd0, ?_, ?_, ?_, ?_, ex,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega, hne_x p0 mp0,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega, hne_x p1 mp1,
                  by clear mp0 mp1 mp2 mp3 mu mv mw mz eu ev ex ew ez; omega, hne_x p2 mp2, hne_x p3 mp3⟩
                · rcases mp0 with h'|h'|h'|h' <;> rw [h']; exact eu; exact ev; exact ew; exact ez
                · rcases mp1 with h'|h'|h'|h' <;> rw [h']; exact eu; exact ev; exact ew; exact ez
                · rcases mp2 with h'|h'|h'|h' <;> rw [h']; exact eu; exact ev; exact ew; exact ez
                · rcases mp3 with h'|h'|h'|h' <;> rw [h']; exact eu; exact ev; exact ew; exact ez
            by_cases h : is5AP5Unordered u v x w z
            · rw [bInt_pos h, bInt_pos (hiff.mpr h)]
            · rw [bInt_neg h, bInt_neg (fun h' => h (hiff.mp h'))]
          -- Bound main `chiEval` term (`≤ 51 * bInt(4-AP)`) + each `chiEvalX x` term (`≤ 16 * bInt(4-AP) + bInt(5-AP)`)!
          have hmain : absInt (chiEval (fun k => (Row2L3.two u v).mem k) (fun k => (Row2L3.two w z).mem k) f0 (unionRow2L3 (.two u v) (.two w z))) ≤
              bInt (is4AP4Unordered u v w z) := by
            rw [hU, chiEval_len4 _ _ f0 p0 p1 p2 p3 (fun S hS => by unfold f0; rw [has4APList_len_le_3 hS]; rfl) hcov]
            -- In `chiEval_len4`, each factor is `if inI && inJ then 15 else 1`, which is `1` here!
            have hf_one : ∀ y ∈ [p0, p1, p2, p3],
                (if (Row2L3.two u v).mem y && (Row2L3.two w z).mem y then (15 : Int) else 1) = 1 :=
              fun y hy => hwt1 y hy
            rw [hf_one p0 (by simp), hf_one p1 (by simp), hf_one p2 (by simp), hf_one p3 (by simp)]
            unfold f0
            by_cases h4 : has4APList [p0, p1, p2, p3] = true
            · have h4u : is4AP4Unordered p0 p1 p2 p3 := ⟨by omega, by omega, by omega, by omega, by omega, by omega, h4⟩
              rw [ite_eq_left h4, ← hbi4, bInt_pos h4u]; simp [absInt]
            · have h4n : ¬ is4AP4Unordered p0 p1 p2 p3 := fun h => h4 h.2.2.2.2.2.2
              rw [ite_eq_right h4, ← hbi4, bInt_neg h4n]; simp [absInt]
          have hx_bd : ∀ x : Nat,
              absInt (chiEvalX x (fun k => (Row2L3.two u v).mem k) (fun k => (Row2L3.two w z).mem k) f0 (unionRow2L3 (.two u v) (.two w z))) ≤
              16 * bInt (is4AP4Unordered u v w z) + bInt (is5AP5Unordered u v x w z) := by
            intro x; rw [hU]
            have h1 := absInt_chiEvalX_len4_disj x (fun k => (Row2L3.two u v).mem k) (fun k => (Row2L3.two w z).mem k) p0 p1 p2 p3 h01 h12 h23 hsym
            rw [hbi4, h5eq x] at h1
            have hnn := bInt_nonneg (is4AP4Unordered u v w z)
            by_cases hm : memNat x [p0, p1, p2, p3] = true
            · rw [ite_eq_left hm] at h1; omega
            · rw [ite_eq_right hm] at h1; omega
          have ha := hx_bd a; have hb := hx_bd b; have hc := hx_bd c; have hd := hx_bd d
          omega
        -- 6 possible interleavings of `(u < v)` and `(w < z)` when disjoint!
        dsimp only [disj] at hdj
        have hmk : ∀ p0 p1 p2 p3, p0 < p1 → p1 < p2 → p2 < p3 →
            (∀ y, memNat y [p0, p1, p2, p3] = (memNat y [u, v] || memNat y [w, z])) →
            unionRow2L3 (.two u v) (.two w z) = [p0, p1, p2, p3] := by
          intro p0 p1 p2 p3 h1 h2 h3 hm
          apply strictlySorted_ext
            (strictlySorted_unionSorted (show StrictlySorted (Row2L3.two w z).toList from ⟨hwz, trivial⟩))
            (show StrictlySorted [p0, p1, p2, p3] from ⟨h1, h2, h3, trivial⟩)
          intro y; rw [memNat_unionSorted]; exact (hm y).symm
        by_cases c1 : v < w
        · exact h4case u v w z huv c1 hwz (hmk u v w z huv c1 hwz (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
        · by_cases c2 : z < u
          · exact h4case w z u v hwz c2 huv (hmk w z u v hwz c2 huv (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
          · by_cases c3 : u < w
            · by_cases c4 : v < z
              · exact h4case u w v z c3 (by omega) c4 (hmk u w v z c3 (by omega) c4 (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
              · exact h4case u w z v c3 hwz (by omega) (hmk u w z v c3 hwz (by omega) (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
            · by_cases c4 : z < v
              · exact h4case w u z v (by omega) (by omega) c4 (hmk w u z v (by omega) (by omega) c4 (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
              · exact h4case w u v z (by omega) huv (by omega) (hmk w u v z (by omega) huv (by omega) (fun y => by simp only [memNat, Bool.or_false]; cases (y == u) <;> cases (y == v) <;> cases (y == w) <;> cases (y == z) <;> rfl))
  have hsum := sumPairs_le hpt_split
  rw [sumPairs_add_fn] at hsum
  -- Part B: sum over `share1 w z` ≤ 480!
  have hB : sumPairs N (fun w z => if share1 w z then
        15 * (bInt (is4AP4Unordered u v a (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v b (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v c (if w = u ∨ w = v then z else w))
            + bInt (is4AP4Unordered u v d (if w = u ∨ w = v then z else w)))
       else 0) ≤ 480 := by
    let g (t : Nat) : Int := bInt (is4AP4Unordered u v a t) + bInt (is4AP4Unordered u v b t)
        + bInt (is4AP4Unordered u v c t) + bInt (is4AP4Unordered u v d t)
    have hg_nn : ∀ t, 0 ≤ g t := fun t => by
      dsimp only [g]; have := bInt_nonneg (is4AP4Unordered u v a t); have := bInt_nonneg (is4AP4Unordered u v b t)
      have := bInt_nonneg (is4AP4Unordered u v c t); have := bInt_nonneg (is4AP4Unordered u v d t); omega
    have hg_sum : sumRange N g ≤ 16 := by
      dsimp only [g]; rw [sumRange_add_fn, sumRange_add_fn, sumRange_add_fn]
      have := sumRange_complete4AP_le_4 N u v a; have := sumRange_complete4AP_le_4 N u v b
      have := sumRange_complete4AP_le_4 N u v c; have := sumRange_complete4AP_le_4 N u v d; omega
    -- Every `share1 w z` has either `w ∈ {u, v}` (so `t = z`) or `z ∈ {u, v}` (so `t = w`), giving at most `2 * sumRange N g ≤ 32`!
    have hptB : ∀ w z, w < z → z < N →
        (if share1 w z then 15 * g (if w = u ∨ w = v then z else w) else 0) ≤
        15 * ((if w = u then g z else 0) + (if w = v then g z else 0)
            + (if z = u then g w else 0) + (if z = v then g w else 0)) := by
      intro w z hwz _
      have n1 : 0 ≤ if w = u then g z else 0 := by split; exact hg_nn z; omega
      have n2 : 0 ≤ if w = v then g z else 0 := by split; exact hg_nn z; omega
      have n3 : 0 ≤ if z = u then g w else 0 := by split; exact hg_nn w; omega
      have n4 : 0 ≤ if z = v then g w else 0 := by split; exact hg_nn w; omega
      by_cases hsh : share1 w z
      · rw [ite_eq_left hsh]
        dsimp only [share1] at hsh
        rcases hsh with ⟨hwu, hzv⟩ | ⟨hwv, hzu⟩ | ⟨hzu, hwv⟩ | ⟨hzv, hwu⟩
        · subst w; simp only [true_or, ite_true]; omega
        · subst w; simp only [or_true, ite_true]; omega
        · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; simp only [ite_true]; omega
        · subst z; rw [ite_eq_right (by omega : ¬(w = u ∨ w = v))]; simp only [ite_true]; omega
      · rw [ite_eq_right hsh]; omega
    have h1 := sumPairs_le hptB
    rw [sumPairs_mul_left, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn] at h1
    have hpair_comb : ∀ s : Nat,
        sumPairs N (fun w z => if w = s then g z else 0) + sumPairs N (fun w z => if z = s then g w else 0) ≤
        sumRange N g := by
      intro s
      have hU : sumPairs N (fun w z => if w = s then g z else 0) = sumRange N (fun z => if s < z then g z else 0) := by
        dsimp only [sumPairs]; apply sumRange_congr; intro z _
        by_cases hsz : s < z
        · rw [sumRange_single hsz, ite_eq_left hsz]
        · rw [ite_eq_right hsz]; exact sumRange_eq_zero (fun w hw => ite_eq_right (by omega))
      have hV : sumPairs N (fun w z => if z = s then g w else 0) ≤ sumRange N (fun w => if w < s then g w else 0) := by
        dsimp only [sumPairs]
        by_cases hsN : s < N
        · have hrew : ∀ z, z < N → sumRange z (fun w => if z = s then g w else 0) = if z = s then sumRange s g else 0 := by
            intro z _; by_cases hzs : z = s
            · subst hzs; simp
            · rw [ite_eq_right hzs]; exact sumRange_eq_zero (fun _ _ => ite_eq_right hzs)
          rw [sumRange_congr hrew, sumRange_single hsN]
          have hsub : ∀ M : Nat, s ≤ M → sumRange M (fun w => if w < s then g w else 0) = sumRange s g := by
            intro M hM; induction M with
            | zero => rw [show s = 0 by omega]; rfl
            | succ m ihm =>
              by_cases hsm : s ≤ m
              · simp only [sumRange, ite_eq_right (by omega : ¬ m < s), Int.add_zero]; exact ihm hsm
              · rw [show s = m + 1 by omega]; exact sumRange_congr (fun w hw => ite_eq_left hw)
          rw [hsub N (by omega)]; omega
        · rw [sumRange_eq_zero (fun z hz => sumRange_eq_zero (fun _ _ => ite_eq_right (by omega)))]
          exact sumRange_nonneg (fun w _ => by split; exact hg_nn w; omega)
      have htot : sumRange N (fun z => if s < z then g z else 0) + sumRange N (fun w => if w < s then g w else 0) ≤ sumRange N g := by
        rw [← sumRange_add_fn]
        apply sumRange_le; intro t _
        by_cases h1 : s < t <;> by_cases h2 : t < s <;> simp [h1, h2] <;> (try omega) <;> exact hg_nn t
      omega
    have hu_c := hpair_comb u; have hv_c := hpair_comb v
    change sumPairs N (fun w z => if share1 w z then 15 * g (if w = u ∨ w = v then z else w) else 0) ≤ 480
    omega
  -- Part C: sum over `disj w z` ≤ `115 * 6 + 4 * 10 = 730 ≤ 754`!
  have hC : sumPairs N (fun w z => if disj w z then
        115 * bInt (is4AP4Unordered u v w z)
        + bInt (is5AP5Unordered u v a w z) + bInt (is5AP5Unordered u v b w z)
        + bInt (is5AP5Unordered u v c w z) + bInt (is5AP5Unordered u v d w z)
       else 0) ≤ 730 := by
    have hptC : ∀ w z, w < z → z < N →
        (if disj w z then
          115 * bInt (is4AP4Unordered u v w z)
          + bInt (is5AP5Unordered u v a w z) + bInt (is5AP5Unordered u v b w z)
          + bInt (is5AP5Unordered u v c w z) + bInt (is5AP5Unordered u v d w z)
         else 0) ≤
        115 * bInt (is4AP4Unordered u v w z)
        + bInt (is5AP5Unordered u v a w z) + bInt (is5AP5Unordered u v b w z)
        + bInt (is5AP5Unordered u v c w z) + bInt (is5AP5Unordered u v d w z) := by
      intro w z _ _; split
      · omega
      · have := bInt_nonneg (is4AP4Unordered u v w z)
        have := bInt_nonneg (is5AP5Unordered u v a w z); have := bInt_nonneg (is5AP5Unordered u v b w z)
        have := bInt_nonneg (is5AP5Unordered u v c w z); have := bInt_nonneg (is5AP5Unordered u v d w z)
        omega
    have h1 := sumPairs_le hptC
    rw [sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_add_fn, sumPairs_mul_left] at h1
    have h4 := sumPairs_complete4AP_le_6 N u v
    have h5a := sumPairs_complete5AP_le_10 N u v a
    have h5b := sumPairs_complete5AP_le_10 N u v b
    have h5c := sumPairs_complete5AP_le_10 N u v c
    have h5d := sumPairs_complete5AP_le_10 N u v d
    omega
  omega

/-! ## Section 5: Final AM-GM Combination & Main Crown-Jewel Localizing Theorem -/

/-- Unconditional PSDness of EVERY Order-2 hyperedge-localizing matrix
    `M_2((3 - x_a - x_b - x_c - x_d) · muL3H4 N) ⪰ 0` for ALL `N : Nat`! -/
theorem quadLoc2H4_muL3H4_nonneg (N a b c d : Nat)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < N)
    (v : Row2L3 → Int) :
    0 ≤ quadLoc2H4 N (muL3H4 N) a b c d v := by
  rw [quadLoc2H4_muL3H4_eq_centered]
  let W := W2 N v
  -- It suffices to prove `0 ≤ 4 * 2 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * (bernLoc2 + deltaLoc2)))`!
  suffices h8 : 0 ≤ 8 * sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
      W I * W J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) by
    have hpos : (0 : Int) ≤ sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
        W I * W J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) := by omega
    exact Int.mul_nonneg (by omega) hpos
  -- Split into `4 * (2 * bernLoc2)` + `8 * deltaLoc2`!
  have hsplit : 8 * sumRows2L3 N (fun I => sumRows2L3 N (fun J =>
        W I * W J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J))) =
      4 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * (2 * bernLoc2 a b c d I J)))
      + 8 * sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * deltaLoc2 a b c d I J)) := by
    have hpt : ∀ I J : Row2L3,
        W I * W J * (bernLoc2 a b c d I J + deltaLoc2 a b c d I J) =
        W I * W J * bernLoc2 a b c d I J + W I * W J * deltaLoc2 a b c d I J :=
      fun I J => Int.mul_add _ _ _
    rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => hpt I J)),
        sumRows2L3_congr (fun I _ => sumRows2L3_add N _ _), sumRows2L3_add, Int.mul_add]
    congr 1
    have h2 : ∀ I J : Row2L3, W I * W J * (2 * bernLoc2 a b c d I J) = 2 * (W I * W J * bernLoc2 a b c d I J) :=
      fun _ _ => by ac_rfl
    rw [sumRows2L3_congr (fun I _ => sumRows2L3_congr (fun J _ => h2 I J)),
        sumRows2L3_congr (fun I _ => sumRows2L3_mul_left N 2 _), sumRows2L3_mul_left]; ac_rfl
  rw [hsplit]
  have hB := quadBernLoc2_ge_diag N a b c d hab hbc hcd hd W
  -- Expand `sumRows2L3 ... deltaLoc2` into ONLY the 3 nonzero blocks `(1,2) + (2,1) + (2,2)`!
  have hD_exp : sumRows2L3 N (fun I => sumRows2L3 N (fun J => W I * W J * deltaLoc2 a b c d I J)) =
      2 * sumRange N (fun i => sumPairs N (fun u v => W (.one i) * W (.two u v) * deltaLoc2 a b c d (.one i) (.two u v)))
      + sumPairs N (fun u v => sumPairs N (fun w z => W (.two u v) * W (.two w z) * deltaLoc2 a b c d (.two u v) (.two w z))) := by
    have hzE1 : ∀ J : Row2L3, J.valid N → deltaLoc2 a b c d .empty J = 0 := by
      intro J _; apply deltaLoc2_zero_of_len_le_2
      unfold unionRow2L3; cases J <;> simp [Row2L3.toList, unionSorted]
    have hzE2 : ∀ I : Row2L3, I.valid N → deltaLoc2 a b c d I .empty = 0 := by
      intro I hI; rw [deltaLoc2_symm hI (show Row2L3.empty.valid N from trivial)]; exact hzE1 I hI
    have hz11 : ∀ i j : Nat, deltaLoc2 a b c d (.one i) (.one j) = 0 := by
      intro i j; apply deltaLoc2_zero_of_len_le_2
      have hlen := length_unionSorted_add_inter [i] [j] trivial trivial
      unfold unionRow2L3; simp only [Row2L3.toList, List.length_cons, List.length_nil] at hlen ⊢; omega
    dsimp only [sumRows2L3]
    rw [hzE1 .empty trivial, Int.mul_zero,
        sumRange_eq_zero (fun j hj => by rw [hzE1 (.one j) hj, Int.mul_zero]),
        sumPairs_eq_zero (fun u v huv hv => by rw [hzE1 (.two u v) ⟨huv, hv⟩, Int.mul_zero]),
        sumRange_add_fn, sumRange_add_fn,
        sumRange_eq_zero (fun i hi => by rw [hzE2 (.one i) hi, Int.mul_zero]),
        sumRange_eq_zero (fun i _ => sumRange_eq_zero (fun j _ => by rw [hz11 i j, Int.mul_zero])),
        sumPairs_add_fn, sumPairs_add_fn,
        sumPairs_eq_zero (fun u v huv hv => by rw [hzE2 (.two u v) ⟨huv, hv⟩, Int.mul_zero])]
    have h21_eq : sumPairs N (fun u v => sumRange N (fun j => W (.two u v) * W (.one j) * deltaLoc2 a b c d (.two u v) (.one j))) =
        sumRange N (fun i => sumPairs N (fun u v => W (.one i) * W (.two u v) * deltaLoc2 a b c d (.one i) (.two u v))) := by
      rw [sumPairs_swap_sumRange]
      apply sumRange_congr; intro i hi
      apply sumPairs_congr; intro u v huv hv
      rw [deltaLoc2_symm (show (Row2L3.two u v).valid N from ⟨huv, hv⟩) (show (Row2L3.one i).valid N from hi), Int.mul_comm (W (.two u v))]
    rw [h21_eq]; omega
  rw [hD_exp]
  -- AM-GM on `(1, 2)` via `amgm_4`: `16 * S12 ≥ -2 * 24 * ∑ W_1^2 - 2 * 16 * 16 * ∑ W_2^2`!
  -- Wait: `8 * (2 * S12) = 16 * S12 = 2 * (8 * S12) ≥ -2 * (24 ∑ W_1^2 + 16 * 16 ∑ W_2^2)`!
  have hS12 : -48 * sumRange N (fun i => W (.one i) * W (.one i))
      - 512 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) ≤
      16 * sumRange N (fun i => sumPairs N (fun u v => W (.one i) * W (.two u v) * deltaLoc2 a b c d (.one i) (.two u v))) := by
    have hpt : ∀ i, i < N → ∀ u v, u < v → v < N →
        -(2 * (absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.one i) * W (.one i))
          + 16 * absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.two u v) * W (.two u v)))) ≤
        16 * (W (.one i) * W (.two u v) * deltaLoc2 a b c d (.one i) (.two u v)) := by
      intro i _ u v _ _
      have ha := amgm_4 (deltaLoc2 a b c d (.one i) (.two u v)) (W (.one i)) (W (.two u v))
      omega
    have hsum := sumRange_le (N := N) (fun i hi => sumPairs_le (N := N) (fun u v huv hv => hpt i hi u v huv hv))
    rw [sumRange_congr (fun i _ => sumPairs_mul_left N 16 _), sumRange_mul_left] at hsum
    have hL :
        sumRange N (fun i => sumPairs N (fun u v =>
          -(2 * (absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.one i) * W (.one i))
            + 16 * absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.two u v) * W (.two u v)))))) =
        -2 * sumRange N (fun i => (W (.one i) * W (.one i)) *
            sumPairs N (fun u v => absInt (deltaLoc2 a b c d (.one i) (.two u v))))
        - 32 * sumPairs N (fun u v => (W (.two u v) * W (.two u v)) *
            sumRange N (fun i => absInt (deltaLoc2 a b c d (.one i) (.two u v)))) := by
      have hrew : ∀ i u v : Nat,
          -(2 * (absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.one i) * W (.one i))
            + 16 * absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.two u v) * W (.two u v)))) =
          (-2) * ((W (.one i) * W (.one i)) * absInt (deltaLoc2 a b c d (.one i) (.two u v)))
          + (-32) * ((W (.two u v) * W (.two u v)) * absInt (deltaLoc2 a b c d (.one i) (.two u v))) := by
        intro i u v
        have e1 : absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.one i) * W (.one i)) =
            (W (.one i) * W (.one i)) * absInt (deltaLoc2 a b c d (.one i) (.two u v)) := Int.mul_comm _ _
        have e2 : 16 * absInt (deltaLoc2 a b c d (.one i) (.two u v)) * (W (.two u v) * W (.two u v)) =
            16 * ((W (.two u v) * W (.two u v)) * absInt (deltaLoc2 a b c d (.one i) (.two u v))) := by ac_rfl
        omega
      rw [sumRange_congr (fun i _ => sumPairs_congr (fun u v _ _ => hrew i u v)),
          sumRange_congr (fun i _ => sumPairs_add_fn N _ _), sumRange_add_fn,
          sumRange_congr (fun i _ => sumPairs_mul_left N (-2) _), sumRange_mul_left,
          sumRange_congr (fun i _ => sumPairs_mul_left N (-32) _), sumRange_mul_left,
          sumRange_congr (fun i _ => sumPairs_mul_left N _ _),
          ← sumPairs_swap_sumRange,
          sumPairs_congr (fun u v _ _ => sumRange_mul_left N _ _)]
      omega
    rw [hL] at hsum
    have hb1 : sumRange N (fun i => (W (.one i) * W (.one i)) *
          sumPairs N (fun u v => absInt (deltaLoc2 a b c d (.one i) (.two u v)))) ≤
        24 * sumRange N (fun i => W (.one i) * W (.one i)) := by
      rw [← sumRange_mul_left]; apply sumRange_le; intro i _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_loc2_12 N a b c d i) (sq_nonneg (W (.one i)))
      rw [Int.mul_comm _ 24] at hm; exact hm
    have hb2 : sumPairs N (fun u v => (W (.two u v) * W (.two u v)) *
          sumRange N (fun i => absInt (deltaLoc2 a b c d (.one i) (.two u v)))) ≤
        16 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) := by
      rw [← sumPairs_mul_left]; apply sumPairs_le; intro u v huv _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_loc2_21 N a b c d u v huv) (sq_nonneg (W (.two u v)))
      rw [Int.mul_comm _ 16] at hm; exact hm
    omega
  -- AM-GM on `(2, 2)` via `amgm_sym`: `8 * S22 ≥ -8 * 1234 * ∑ W_2^2 = -9872 * ∑ W_2^2`!
  have hS22 : -9872 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) ≤
      8 * sumPairs N (fun u v => sumPairs N (fun w z => W (.two u v) * W (.two w z) * deltaLoc2 a b c d (.two u v) (.two w z))) := by
    have hpt : ∀ u v, u < v → v < N → ∀ w z, w < z → z < N →
        -(4 * (absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two u v) * W (.two u v))
          + absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two w z) * W (.two w z)))) ≤
        8 * (W (.two u v) * W (.two w z) * deltaLoc2 a b c d (.two u v) (.two w z)) := by
      intro u v _ _ w z _ _
      have ha := amgm_sym (deltaLoc2 a b c d (.two u v) (.two w z)) (W (.two u v)) (W (.two w z))
      omega
    have hsum := sumPairs_le (N := N) (fun u v huv hv => sumPairs_le (N := N) (fun w z hwz hz => hpt u v huv hv w z hwz hz))
    rw [sumPairs_congr (fun u v _ _ => sumPairs_mul_left N 8 _), sumPairs_mul_left] at hsum
    have hL :
        sumPairs N (fun u v => sumPairs N (fun w z =>
          -(4 * (absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two u v) * W (.two u v))
            + absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two w z) * W (.two w z)))))) =
        -8 * sumPairs N (fun u v => (W (.two u v) * W (.two u v)) *
            sumPairs N (fun w z => absInt (deltaLoc2 a b c d (.two u v) (.two w z)))) := by
      have hrew : ∀ u v w z : Nat,
          -(4 * (absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two u v) * W (.two u v))
            + absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two w z) * W (.two w z)))) =
          -4 * (absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two u v) * W (.two u v)))
          + -4 * (absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two w z) * W (.two w z))) := by
        intro u v w z; omega
      rw [sumPairs_congr (fun u v _ _ => sumPairs_congr (fun w z _ _ => hrew u v w z)),
          sumPairs_congr (fun u v _ _ => sumPairs_add_fn N _ _), sumPairs_add_fn,
          sumPairs_congr (fun u v _ _ => sumPairs_mul_left N (-4) _), sumPairs_mul_left,
          sumPairs_congr (fun u v _ _ => sumPairs_mul_left N (-4) _), sumPairs_mul_left]
      have hp1 : sumPairs N (fun u v => sumPairs N (fun w z =>
            absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two u v) * W (.two u v)))) =
          sumPairs N (fun u v => (W (.two u v) * W (.two u v)) *
            sumPairs N (fun w z => absInt (deltaLoc2 a b c d (.two u v) (.two w z)))) := by
        apply sumPairs_congr; intro u v _ _
        rw [← sumPairs_mul_left]; exact sumPairs_congr (fun _ _ _ _ => Int.mul_comm _ _)
      have hp2 : sumPairs N (fun u v => sumPairs N (fun w z =>
            absInt (deltaLoc2 a b c d (.two u v) (.two w z)) * (W (.two w z) * W (.two w z)))) =
          sumPairs N (fun w z => (W (.two w z) * W (.two w z)) *
            sumPairs N (fun u v => absInt (deltaLoc2 a b c d (.two w z) (.two u v)))) := by
        rw [sumPairs_swap_sumPairs]
        apply sumPairs_congr; intro w z hwz hz
        rw [← sumPairs_mul_left]
        apply sumPairs_congr; intro u v huv hv
        rw [deltaLoc2_symm (show (Row2L3.two u v).valid N from ⟨huv, hv⟩) (show (Row2L3.two w z).valid N from ⟨hwz, hz⟩),
            Int.mul_comm]
      rw [hp1, hp2]; omega
    rw [hL] at hsum
    have hbd : sumPairs N (fun u v => (W (.two u v) * W (.two u v)) *
          sumPairs N (fun w z => absInt (deltaLoc2 a b c d (.two u v) (.two w z)))) ≤
        1234 * sumPairs N (fun u v => W (.two u v) * W (.two u v)) := by
      rw [← sumPairs_mul_left]; apply sumPairs_le; intro u v huv _
      have hm := Int.mul_le_mul_of_nonneg_left (rowSum_loc2_22 N a b c d u v huv) (sq_nonneg (W (.two u v)))
      rw [Int.mul_comm _ 1234] at hm; exact hm
    omega
  -- Combine all pieces: 68 W_∅^2 + 1040 ∑ W_1^2 + 7024 ∑ W_2^2 ≥ 0!
  have h0 := sq_nonneg (W .empty)
  have h1 := sumRange_nonneg (N := N) (fun i _ => sq_nonneg (W (.one i)))
  have h2 := sumPairs_nonneg (N := N) (fun u v _ _ => sq_nonneg (W (.two u v)))
  omega

/-- Complete full-localizing Order-3 nonnegative Lasserre feasibility of `muL3H4 N` for ALL `N : Nat`! -/
theorem muL3H4_feasibleL3LocH4 (N : Nat) : FeasibleL3LocH4 N D17 (muL3H4 N) :=
  ⟨muL3H4_feasibleL3H4 N, fun a b c d hab hbc hcd hd _ v => quadLoc2H4_muL3H4_nonneg N a b c d hab hbc hcd hd v⟩

/-- **Crown Jewel Theorem (Link 3 — Shattering the `k ≥ 2t` Hypergraph Localizing Wall by 2 Steps):**
    For EVERY `N : Nat`, the full hyperedge-localized Order-3 nonnegative Lasserre / Degree-6
    Sum-of-Squares relaxation on the 4-AP hypergraph `H_4(N)` (`k = 4 < 2t = 6`) has value at
    least `N / 17`, i.e., `L_3^{loc+}(H_4(N)) ≥ N / 17`, unconditionally, with zero `sorry`,
    zero `native_decide`, and zero Mathlib. -/
theorem lasserre3_localizing_H4_all_N (N : Nat) :
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleL3LocH4 N D μ ∧
      17 * sumRange N (fun i => μ [i]) = (N : Int) * D :=
  ⟨D17, muL3H4 N, muL3H4_feasibleL3LocH4 N, muL3H4_objective N⟩

/-- Concrete non-vacuity check at `N = 1000`: `D = 193,100,552`, `∑ μ([i]) = 11,358,856,000`,
    giving exact full-localizing Order-3 value `1000 / 17 > 58.8235`. -/
theorem lasserre3_localizing_H4_nonvacuity :
    FeasibleL3LocH4 1000 193100552 (muL3H4 1000) ∧
    sumRange 1000 (fun i => muL3H4 1000 [i]) = 11358856000 := by
  refine ⟨muL3H4_feasibleL3LocH4 1000, ?_⟩
  have hobj := muL3H4_objective 1000
  have hd : D17 = 193100552 := by decide
  rw [hd] at hobj
  omega

end Lasserre3LocalizingH4


