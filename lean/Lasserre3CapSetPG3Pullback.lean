-- SPDX-License-Identifier: Apache-2.0

import Lasserre3CapSetPG3Greedy

/-!
# Universal Greedy Affine Basis Pullback for `PG(n, 3)` Degree-6 SoS (`∀ n : Nat`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`.

Proves `pg3Closed_eq_muPG3_all_n`: for EVERY dimension `n : Nat` and EVERY line-free
lists `I, J` in `[0, 3^n)` with `|I| ≤ |J| ≤ 3`,
  `pg3Closed n I J = 2 * muPG3 n (I ++ J)`
by constructing an explicit greedy `F_3`-affine basis `Φ : F_3^r ↪ F_3^n` (`r ≤ 5`),
proving exact affine pullback invariance of `muPG3` and `pg3Closed`, and reducing directly
to the 1,617 kernel-checked canonical greedy pairs in `Lasserre3CapSetPG3Greedy`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3CapSetPG3Pullback

open Lasserre2Cert
open Lasserre2CapSetBarrier
open Lasserre3CapSetPG3Data
open Lasserre3CapSetPG3Blocks
open Lasserre3CapSetPG3Greedy

/-! ## Section 1. Base-3 Dimension Stability (`F_3^r ↪ F_3^m` for `r ≤ m`) -/

theorem f3Add_eq_of_lt : ∀ {r m a b : Nat}, r ≤ m → a < 3 ^ r → b < 3 ^ r →
    f3Add r a b = f3Add m a b
  | 0, m, a, b, _, ha, hb => by
    have ha0 : a = 0 := by simp at ha; omega
    have hb0 : b = 0 := by simp at hb; omega
    subst ha0; subst hb0
    simp only [f3Add]
    exact (f3Add_zero m 0 (pow3_pos m)).symm
  | r + 1, 0, _, _, hrm, _, _ => by omega
  | r + 1, m + 1, a, b, hrm, ha, hb => by
    unfold f3Add
    have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 3 < 3 ^ r := by omega
    have hb' : b / 3 < 3 ^ r := by omega
    rw [f3Add_eq_of_lt (r := r) (m := m) (by omega) ha' hb']

theorem f3Neg_eq_of_lt : ∀ {r m a : Nat}, r ≤ m → a < 3 ^ r →
    f3Neg r a = f3Neg m a
  | 0, m, a, _, ha => by
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    simp only [f3Neg]
    exact (f3Neg_zero m).symm
  | r + 1, 0, _, hrm, _ => by omega
  | r + 1, m + 1, a, hrm, ha => by
    unfold f3Neg
    have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    have ha' : a / 3 < 3 ^ r := by omega
    rw [f3Neg_eq_of_lt (r := r) (m := m) (by omega) ha']

theorem f3Sub_eq_of_lt {r m a b : Nat} (hrm : r ≤ m) (ha : a < 3 ^ r) (hb : b < 3 ^ r) :
    f3Sub r a b = f3Sub m a b := by
  unfold f3Sub
  rw [f3Neg_eq_of_lt hrm hb]
  exact f3Add_eq_of_lt hrm ha (by rw [← f3Neg_eq_of_lt hrm hb]; exact f3Neg_lt r b)

theorem f3Third_eq_of_lt {r m a b : Nat} (hrm : r ≤ m) (ha : a < 3 ^ r) (hb : b < 3 ^ r) :
    f3Third r a b = f3Third m a b := by
  unfold f3Third
  rw [f3Add_eq_of_lt hrm ha hb]
  exact f3Neg_eq_of_lt hrm (by rw [← f3Add_eq_of_lt hrm ha hb]; exact f3Add_lt r a b)

theorem f3Para4_eq_of_lt {r m a b c : Nat} (hrm : r ≤ m) (ha : a < 3 ^ r) (hb : b < 3 ^ r) (hc : c < 3 ^ r) :
    f3Para4 r a b c = f3Para4 m a b c := by
  unfold f3Para4
  rw [f3Add_eq_of_lt hrm ha hb]
  exact f3Sub_eq_of_lt hrm (by rw [← f3Add_eq_of_lt hrm ha hb]; exact f3Add_lt r a b) hc

theorem f3Sum3_eq_of_lt {r m a b c : Nat} (hrm : r ≤ m) (ha : a < 3 ^ r) (hb : b < 3 ^ r) (hc : c < 3 ^ r) :
    f3Sum3 r a b c = f3Sum3 m a b c := by
  unfold f3Sum3
  rw [f3Add_eq_of_lt hrm ha hb]
  exact f3Add_eq_of_lt hrm (by rw [← f3Add_eq_of_lt hrm ha hb]; exact f3Add_lt r a b) hc

theorem f3SumList_lt (n : Nat) (S : List Nat) : f3SumList n S < 3 ^ n := by
  cases S with
  | nil => exact pow3_pos n
  | cons x xs => exact f3Add_lt n x (f3SumList n xs)

theorem f3SumList_eq_of_lt {r m : Nat} (hrm : r ≤ m) (S : List Nat) (hS : ∀ x ∈ S, x < 3 ^ r) :
    f3SumList r S = f3SumList m S := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [f3SumList]
    have hx : x < 3 ^ r := hS x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < 3 ^ r := fun y hy => hS y (List.Mem.tail x hy)
    rw [← ih hxs]
    exact f3Add_eq_of_lt hrm hx (f3SumList_lt r xs)

/-! ## Section 2. `F_3`-Linear Combinations, Affine Morphisms & Greedy Basis Construction -/

def f3Scale (n d v : Nat) : Nat :=
  match d % 3 with
  | 0 => 0
  | 1 => v
  | _ => f3Neg n v

theorem f3Scale_lt (n d v : Nat) (hv : v < 3 ^ n) : f3Scale n d v < 3 ^ n := by
  unfold f3Scale
  match d % 3 with
  | 0 => exact pow3_pos n
  | 1 => exact hv
  | _ + 2 => exact f3Neg_lt n v

theorem f3Scale_add (n a b v : Nat) (hv : v < 3 ^ n) :
    f3Scale n ((a + b) % 3) v = f3Add n (f3Scale n a v) (f3Scale n b v) := by
  have h1 : (a + b) % 3 = (a % 3 + b % 3) % 3 := Nat.add_mod a b 3
  unfold f3Scale
  rw [Nat.mod_mod, h1]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  generalize a % 3 = x at ha ⊢
  generalize b % 3 = y at hb ⊢
  match x, y with
  | 0, 0 => simp [f3Add_zero n 0 (pow3_pos n)]
  | 0, 1 => simp [f3Zero_add n v hv]
  | 0, 2 => simp [f3Zero_add n (f3Neg n v) (f3Neg_lt n v)]
  | 1, 0 => simp [f3Add_zero n v hv]
  | 1, 1 => simp [f3Add_self_eq_neg]
  | 1, 2 => simp [f3Add_neg_self]
  | 2, 0 => simp [f3Add_zero n (f3Neg n v) (f3Neg_lt n v)]
  | 2, 1 => simp [f3Add_comm, f3Add_neg_self]
  | 2, 2 => simp [f3Add_self_eq_neg, f3Neg_neg n v hv]
  | _ + 3, _ => omega
  | _, _ + 3 => omega

theorem f3Scale_neg (n a v : Nat) (hv : v < 3 ^ n) :
    f3Scale n ((3 - a % 3) % 3) v = f3Neg n (f3Scale n a v) := by
  unfold f3Scale
  rw [Nat.mod_mod]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  generalize a % 3 = x at ha ⊢
  match x with
  | 0 => simp [f3Neg_zero]
  | 1 => rfl
  | 2 => simp [f3Neg_neg n v hv]
  | _ + 3 => omega

def f3LinComb (n : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | v :: vs, c => f3Add n (f3Scale n (c % 3) v) (f3LinComb n vs (c / 3))

theorem f3LinComb_lt (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (c : Nat) :
    f3LinComb n B c < 3 ^ n := by
  induction B generalizing c with
  | nil => exact pow3_pos n
  | cons v vs ih => exact f3Add_lt n _ _

theorem f3LinComb_zero (n : Nat) (B : List Nat) : f3LinComb n B 0 = 0 := by
  induction B with
  | nil => rfl
  | cons v vs ih =>
    simp only [f3LinComb, Nat.zero_mod, Nat.zero_div, ih, f3Scale]
    exact f3Add_zero n 0 (pow3_pos n)

theorem f3LinComb_add (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (a b : Nat) :
    f3LinComb n B (f3Add B.length a b) = f3Add n (f3LinComb n B a) (f3LinComb n B b) := by
  induction B generalizing a b with
  | nil => exact (f3Add_zero n 0 (pow3_pos n)).symm
  | cons v vs ih =>
    have hv : v < 3 ^ n := hB v (List.Mem.head vs)
    have hvs : ∀ w ∈ vs, w < 3 ^ n := fun w hw => hB w (List.Mem.tail v hw)
    simp only [List.length_cons, f3Add, f3LinComb]
    have hmod : ((a % 3 + b % 3) % 3 + 3 * f3Add vs.length (a / 3) (b / 3)) % 3 = (a % 3 + b % 3) % 3 := by
      have hm : (a % 3 + b % 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
    have hdiv : ((a % 3 + b % 3) % 3 + 3 * f3Add vs.length (a / 3) (b / 3)) / 3 = f3Add vs.length (a / 3) (b / 3) := by
      have hm : (a % 3 + b % 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
    rw [hmod, hdiv, ih hvs (a / 3) (b / 3), f3Scale_add n (a % 3) (b % 3) v hv]
    rw [f3Add_assoc, f3Add_assoc]
    congr 1
    rw [← f3Add_assoc, f3Add_comm n (f3Scale n (b % 3) v), f3Add_assoc]

theorem f3LinComb_neg (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (a : Nat) :
    f3LinComb n B (f3Neg B.length a) = f3Neg n (f3LinComb n B a) := by
  induction B generalizing a with
  | nil => exact (f3Neg_zero n).symm
  | cons v vs ih =>
    have hv : v < 3 ^ n := hB v (List.Mem.head vs)
    have hvs : ∀ w ∈ vs, w < 3 ^ n := fun w hw => hB w (List.Mem.tail v hw)
    simp only [List.length_cons, f3Neg, f3LinComb]
    have hmod : ((3 - a % 3) % 3 + 3 * f3Neg vs.length (a / 3)) % 3 = (3 - a % 3) % 3 := by
      have hm : (3 - a % 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
    have hdiv : ((3 - a % 3) % 3 + 3 * f3Neg vs.length (a / 3)) / 3 = f3Neg vs.length (a / 3) := by
      have hm : (3 - a % 3) % 3 < 3 := Nat.mod_lt _ (by decide); omega
    rw [hmod, hdiv, ih hvs (a / 3), f3Scale_neg n a v hv, f3Neg_add]
    have hsc : f3Scale n a v = f3Scale n (a % 3) v := by unfold f3Scale; rw [Nat.mod_mod]
    rw [hsc]

theorem f3LinComb_sub (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (a b : Nat) :
    f3LinComb n B (f3Sub B.length a b) = f3Sub n (f3LinComb n B a) (f3LinComb n B b) := by
  unfold f3Sub
  rw [f3LinComb_add n B hB, f3LinComb_neg n B hB]

theorem f3LinComb_append (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (w c : Nat) (hw : w < 3 ^ n) :
    f3LinComb n (B ++ [w]) c = f3Add n (f3LinComb n B (c % 3 ^ B.length)) (f3Scale n (c / 3 ^ B.length) w) := by
  induction B generalizing c with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.pow_zero, Nat.div_one, f3LinComb]
    rw [f3Add_zero n _ (f3Scale_lt n _ w hw), f3Zero_add n _ (f3Scale_lt n _ w hw)]
    unfold f3Scale; rw [Nat.mod_mod]
  | cons v vs ih =>
    have hv : v < 3 ^ n := hB v (List.Mem.head vs)
    have hvs : ∀ u ∈ vs, u < 3 ^ n := fun u hu => hB u (List.Mem.tail v hu)
    simp only [List.cons_append, List.length_cons, f3LinComb]
    rw [ih hvs (c / 3)]
    have hp : 3 ^ (vs.length + 1) = 3 * 3 ^ vs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod1 : (c % 3 ^ (vs.length + 1)) % 3 = c % 3 := by
      rw [hp]; have := Nat.mod_mul_left_mod c (3 ^ vs.length) 3
      rw [Nat.mul_comm] at this; exact this
    have hdiv1 : (c % 3 ^ (vs.length + 1)) / 3 = (c / 3) % 3 ^ vs.length := by
      rw [hp, Nat.mod_mul_right_div_self]
    have hdiv2 : c / 3 ^ (vs.length + 1) = (c / 3) / 3 ^ vs.length := by
      rw [hp, Nat.div_div_eq_div_mul]
    rw [hmod1, hdiv1, hdiv2, f3Add_assoc]

theorem f3LinComb_append_lt (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (w c : Nat)
    (hw : w < 3 ^ n) (hc : c < 3 ^ B.length) :
    f3LinComb n (B ++ [w]) c = f3LinComb n B c := by
  rw [f3LinComb_append n B hB w c hw, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]
  simp only [f3Scale, Nat.zero_mod]
  exact f3Add_zero n _ (f3LinComb_lt n B hB c)

theorem f3LinComb_append_pow (n : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (w : Nat) (hw : w < 3 ^ n) :
    f3LinComb n (B ++ [w]) (3 ^ B.length) = w := by
  rw [f3LinComb_append n B hB w (3 ^ B.length) hw, Nat.mod_self,
      Nat.div_self (pow3_pos B.length), f3LinComb_zero]
  simp only [f3Scale]
  exact f3Zero_add n w hw

def F3Indep (n : Nat) (B : List Nat) : Prop :=
  (∀ v ∈ B, v < 3 ^ n) ∧
  ∀ c1 c2, c1 < 3 ^ B.length → c2 < 3 ^ B.length → f3LinComb n B c1 = f3LinComb n B c2 → c1 = c2

theorem f3Indep_nil (n : Nat) : F3Indep n [] :=
  ⟨(fun _ h => nomatch h), (fun c1 c2 h1 h2 _ => by simp at h1 h2; omega)⟩

theorem f3Indep_extend {n : Nat} {B : List Nat} (hI : F3Indep n B) {w : Nat} (hw : w < 3 ^ n)
    (hnot : ∀ c, c < 3 ^ B.length → f3LinComb n B c ≠ w) :
    F3Indep n (B ++ [w]) := by
  refine ⟨fun v hv => ?_, fun c1 c2 hc1 hc2 heq => ?_⟩
  · cases List.mem_append.mp hv with
    | inl h => exact hI.1 v h
    | inr h => simp at h; subst h; exact hw
  · have hlen : (B ++ [w]).length = B.length + 1 := by simp
    rw [hlen] at hc1 hc2
    have hp : 3 ^ (B.length + 1) = 3 ^ B.length * 3 := Nat.pow_succ 3 B.length
    rw [f3LinComb_append n B hI.1 w c1 hw, f3LinComb_append n B hI.1 w c2 hw] at heq
    let r1 := c1 % 3 ^ B.length; let q1 := c1 / 3 ^ B.length
    let r2 := c2 % 3 ^ B.length; let q2 := c2 / 3 ^ B.length
    have hq1 : q1 < 3 := by dsimp only [q1]; rw [hp] at hc1; exact Nat.div_lt_of_lt_mul hc1
    have hq2 : q2 < 3 := by dsimp only [q2]; rw [hp] at hc2; exact Nat.div_lt_of_lt_mul hc2
    have hr1 : r1 < 3 ^ B.length := Nat.mod_lt c1 (pow3_pos B.length)
    have hr2 : r2 < 3 ^ B.length := Nat.mod_lt c2 (pow3_pos B.length)
    change f3Add n (f3LinComb n B r1) (f3Scale n q1 w) = f3Add n (f3LinComb n B r2) (f3Scale n q2 w) at heq
    by_cases hqq : q1 = q2
    · rw [hqq] at heq
      have hlin := f3Add_cancel_right (f3LinComb_lt n B hI.1 r1) (f3LinComb_lt n B hI.1 r2) heq
      have hrr := hI.2 r1 r2 hr1 hr2 hlin
      have hd1 := Nat.div_add_mod c1 (3 ^ B.length)
      have hd2 := Nat.div_add_mod c2 (3 ^ B.length)
      dsimp only [q1, q2, r1, r2] at hqq hrr
      rw [← hd1, ← hd2, hqq, hrr]
    · exfalso
      have hdiff : f3Sub n (f3LinComb n B r1) (f3LinComb n B r2) =
                   f3Sub n (f3Scale n q2 w) (f3Scale n q1 w) :=
        (f3Sub_eq_iff_add (f3LinComb_lt n B hI.1 r2) (f3LinComb_lt n B hI.1 r1)
          (f3Scale_lt n q1 w hw) (f3Scale_lt n q2 w hw)).mpr heq
      rw [← f3LinComb_sub n B hI.1 r1 r2] at hdiff
      have hcase : f3Sub n (f3Scale n q2 w) (f3Scale n q1 w) = w ∨
                   f3Sub n (f3Scale n q2 w) (f3Scale n q1 w) = f3Neg n w := by
        unfold f3Sub f3Scale
        match q1, q2 with
        | 0, 1 => left; simp [f3Neg_zero, f3Add_zero n w hw]
        | 0, 2 => right; simp [f3Neg_zero, f3Add_zero n _ (f3Neg_lt n w)]
        | 1, 0 => right; simp [f3Zero_add n _ (f3Neg_lt n w)]
        | 1, 2 => left; simp [f3Add_self_eq_neg, f3Neg_neg n w hw]
        | 2, 0 => left; simp [f3Neg_neg n w hw, f3Zero_add n w hw]
        | 2, 1 => right; simp [f3Neg_neg n w hw, f3Add_self_eq_neg]
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hqq
        | _ + 3, _ => omega
        | _, _ + 3 => omega
      cases hcase with
      | inl hw1 => rw [hw1] at hdiff; exact hnot (f3Sub B.length r1 r2) (f3Sub_lt B.length r1 r2) hdiff
      | inr hwn =>
        rw [hwn] at hdiff
        have hneg := congrArg (f3Neg n) hdiff
        rw [← f3LinComb_neg n B hI.1, f3Neg_neg n w hw] at hneg
        exact hnot (f3Neg B.length (f3Sub B.length r1 r2)) (f3Neg_lt B.length _) hneg

def f3AffMap (n p0 : Nat) (B : List Nat) (c : Nat) : Nat :=
  f3Add n p0 (f3LinComb n B c)

theorem f3AffMap_lt (n p0 : Nat) (B : List Nat) (c : Nat) : f3AffMap n p0 B c < 3 ^ n :=
  f3Add_lt n _ _

theorem f3AffMap_zero (n p0 : Nat) (B : List Nat) (hp0 : p0 < 3 ^ n) : f3AffMap n p0 B 0 = p0 := by
  unfold f3AffMap; rw [f3LinComb_zero, f3Add_zero n p0 hp0]

theorem f3AffMap_inj {n p0 : Nat} {B : List Nat} (hI : F3Indep n B) {c1 c2 : Nat}
    (h1 : c1 < 3 ^ B.length) (h2 : c2 < 3 ^ B.length)
    (heq : f3AffMap n p0 B c1 = f3AffMap n p0 B c2) : c1 = c2 := by
  unfold f3AffMap at heq
  exact hI.2 c1 c2 h1 h2 (f3Add_cancel_left (f3LinComb_lt n B hI.1 c1) (f3LinComb_lt n B hI.1 c2) heq)

theorem f3AffMap_sub (n p0 : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (a b : Nat) :
    f3Sub n (f3AffMap n p0 B a) (f3AffMap n p0 B b) = f3LinComb n B (f3Sub B.length a b) := by
  unfold f3AffMap f3Sub
  rw [f3Neg_add, f3LinComb_add n B hB, f3LinComb_neg n B hB]
  rw [f3Add_assoc, ← f3Add_assoc n (f3LinComb n B a) (f3Neg n p0),
      f3Add_comm n (f3LinComb n B a) (f3Neg n p0), f3Add_assoc, ← f3Add_assoc n p0 (f3Neg n p0),
      f3Add_neg_self, f3Zero_add n _ (f3Add_lt n _ _)]

theorem f3AffMap_third (n p0 : Nat) (B : List Nat) (hp0 : p0 < 3 ^ n) (hB : ∀ v ∈ B, v < 3 ^ n) (a b : Nat) :
    f3Third n (f3AffMap n p0 B a) (f3AffMap n p0 B b) = f3AffMap n p0 B (f3Third B.length a b) := by
  unfold f3AffMap f3Third
  rw [f3LinComb_neg n B hB, f3LinComb_add n B hB]
  have hre : f3Add n (f3Add n p0 (f3LinComb n B a)) (f3Add n p0 (f3LinComb n B b)) =
             f3Add n (f3Add n p0 p0) (f3Add n (f3LinComb n B a) (f3LinComb n B b)) := by
    rw [f3Add_assoc, f3Add_assoc]; congr 1
    rw [← f3Add_assoc, f3Add_comm n (f3LinComb n B a) p0, f3Add_assoc]
  rw [hre, f3Add_self_eq_neg, f3Neg_add, f3Neg_neg n p0 hp0, f3Neg_add]

theorem f3AffMap_para4 (n p0 : Nat) (B : List Nat) (hp0 : p0 < 3 ^ n) (hB : ∀ v ∈ B, v < 3 ^ n) (a b c : Nat) :
    f3Para4 n (f3AffMap n p0 B a) (f3AffMap n p0 B b) (f3AffMap n p0 B c) =
    f3AffMap n p0 B (f3Para4 B.length a b c) := by
  unfold f3Para4 f3AffMap f3Sub
  rw [f3LinComb_add n B hB, f3LinComb_add n B hB, f3LinComb_neg n B hB, f3Neg_add]
  have s1 : f3Add n (f3Add n p0 (f3LinComb n B a)) (f3Add n p0 (f3LinComb n B b)) =
            f3Add n (f3Add n p0 p0) (f3Add n (f3LinComb n B a) (f3LinComb n B b)) := by
    rw [f3Add_assoc, f3Add_assoc]; congr 1
    rw [← f3Add_assoc, f3Add_comm n (f3LinComb n B a) p0, f3Add_assoc]
  rw [s1, f3Add_assoc,
      ← f3Add_assoc n (f3Add n (f3LinComb n B a) (f3LinComb n B b)) (f3Neg n p0),
      f3Add_comm n (f3Add n (f3LinComb n B a) (f3LinComb n B b)) (f3Neg n p0),
      f3Add_assoc n (f3Neg n p0), ← f3Add_assoc n (f3Add n p0 p0) (f3Neg n p0),
      f3Add_assoc n p0 p0 (f3Neg n p0), f3Add_neg_self, f3Add_zero n p0 hp0]

theorem f3AffMap_sum3 (n p0 : Nat) (B : List Nat) (hB : ∀ v ∈ B, v < 3 ^ n) (a b c : Nat) :
    f3Sum3 n (f3AffMap n p0 B a) (f3AffMap n p0 B b) (f3AffMap n p0 B c) =
    f3LinComb n B (f3Sum3 B.length a b c) := by
  unfold f3Sum3 f3AffMap
  rw [f3LinComb_add n B hB, f3LinComb_add n B hB]
  have s1 : f3Add n (f3Add n p0 (f3LinComb n B a)) (f3Add n p0 (f3LinComb n B b)) =
            f3Add n (f3Add n p0 p0) (f3Add n (f3LinComb n B a) (f3LinComb n B b)) := by
    rw [f3Add_assoc, f3Add_assoc]; congr 1
    rw [← f3Add_assoc, f3Add_comm n (f3LinComb n B a) p0, f3Add_assoc]
  rw [s1, f3Add_assoc, ← f3Add_assoc n (f3Add n (f3LinComb n B a) (f3LinComb n B b)) p0,
      f3Add_comm n (f3Add n (f3LinComb n B a) (f3LinComb n B b)) p0,
      ← f3Add_assoc n (f3Add n p0 p0) (f3Add n p0 _),
      ← f3Add_assoc n (f3Add n p0 p0) p0, f3Add_self_eq_neg,
      f3Add_comm n (f3Neg n p0) p0, f3Add_neg_self, f3Zero_add n _ (f3Add_lt n _ _)]

/-- Master affine sum formula: `∑ (S.map Φ) = (|S| mod 3)*p0 + L(B, ∑ S)`! -/
theorem f3AffMap_sumList (n p0 : Nat) (B : List Nat) (hp0 : p0 < 3 ^ n) (hB : ∀ v ∈ B, v < 3 ^ n) (S : List Nat) :
    f3SumList n (S.map (f3AffMap n p0 B)) =
    f3Add n (f3Scale n S.length p0) (f3LinComb n B (f3SumList B.length S)) := by
  induction S with
  | nil =>
    simp only [List.map_nil, f3SumList, List.length_nil, f3Scale, Nat.zero_mod, f3LinComb_zero]
    exact (f3Add_zero n 0 (pow3_pos n)).symm
  | cons x xs ih =>
    simp only [List.map_cons, f3SumList, List.length_cons]
    rw [ih, f3LinComb_add n B hB]
    have hsc : f3Scale n (xs.length + 1) p0 = f3Add n p0 (f3Scale n xs.length p0) := by
      have h1 : f3Scale n (xs.length + 1) p0 = f3Scale n ((1 + xs.length) % 3) p0 := by
        unfold f3Scale; rw [Nat.mod_mod, Nat.add_comm]
      rw [h1, f3Scale_add n 1 xs.length p0 hp0]; rfl
    rw [hsc]
    unfold f3AffMap
    rw [f3Add_assoc, f3Add_assoc]; congr 1
    rw [← f3Add_assoc, f3Add_comm n (f3LinComb n B x) (f3Scale n xs.length p0), f3Add_assoc]

/-! ## Section 3. Permutation & Affine Pullback Invariance of `muPG3` and `pg3Closed` -/

theorem countEq_perm (z : Nat) {L1 L2 : List Nat} (h : L1.Perm L2) : countEq z L1 = countEq z L2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [countEq, ih]
  | swap x y l => simp only [countEq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem dupPairs_perm {L1 L2 : List Nat} (h : L1.Perm L2) : dupPairs L1 = dupPairs L2 := by
  induction h with
  | nil => rfl
  | cons x h' ih => simp only [dupPairs, countEq_perm x h', ih]
  | swap x y l =>
    simp only [dupPairs, countEq]
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 : (x == y) = false := beq_false_of_ne hxy
      have h2 : (y == x) = false := beq_false_of_ne (fun h => hxy h.symm)
      rw [h1, h2]; simp; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem hasMult3_perm {L1 L2 : List Nat} (h : L1.Perm L2) : hasMult3 L1 = hasMult3 L2 := by
  -- Characterize `hasMult3 L = true ↔ ∃ z, 3 ≤ countEq z L`!
  have hchar : ∀ L, hasMult3 L = true ↔ ∃ z, 3 ≤ countEq z L := by
    intro L
    induction L with
    | nil =>
      constructor
      · intro h0; cases h0
      · rintro ⟨z, hz⟩; simp [countEq] at hz
    | cons x xs ih =>
      simp only [hasMult3, Bool.or_eq_true, decide_eq_true_eq, ih]
      constructor
      · intro h0; cases h0 with
        | inl hge => exact ⟨x, by simp only [countEq, beq_self_eq_true, ↓reduceIte]; omega⟩
        | inr h1 =>
          rcases h1 with ⟨z, hz⟩
          exact ⟨z, by simp only [countEq]; split <;> omega⟩
      · rintro ⟨z, hz⟩
        by_cases hxz : x = z
        · subst hxz; left; simp only [countEq, beq_self_eq_true, ↓reduceIte] at hz; omega
        · right; refine ⟨z, ?_⟩
          have hbf : (x == z) = false := beq_false_of_ne hxz
          simp only [countEq, hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hz
          exact hz
  cases h1 : hasMult3 L1 <;> cases h2 : hasMult3 L2
  · rfl
  · exfalso
    rcases (hchar L2).mp h2 with ⟨z, hz⟩
    rw [← countEq_perm z h] at hz
    have := (hchar L1).mpr ⟨z, hz⟩; rw [h1] at this; cases this
  · exfalso
    rcases (hchar L1).mp h1 with ⟨z, hz⟩
    rw [countEq_perm z h] at hz
    have := (hchar L2).mpr ⟨z, hz⟩; rw [h2] at this; cases this
  · rfl

theorem thirdsOf_perm (n : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) :
    (thirdsOf n S1).Perm (thirdsOf n S2) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x h' ih =>
    simp only [thirdsOf, pairsOf, List.map_append, List.map_map]
    exact List.Perm.append (List.Perm.map _ h') ih
  | swap x y l =>
    simp only [thirdsOf, pairsOf, List.map_append, List.map_cons, List.map_map]
    -- [third y x] ++ (l.map (third y)) ++ (l.map (third x)) ++ thirdsOf l
    -- vs [third x y] ++ (l.map (third x)) ++ (l.map (third y)) ++ thirdsOf l
    rw [f3Third_comm n y x]
    simp only [List.cons_append]
    refine List.Perm.cons _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append (List.perm_append_comm) (List.Perm.refl _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem f3SumList_perm (n : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) :
    f3SumList n S1 = f3SumList n S2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [f3SumList, ih]
  | swap x y l =>
    simp only [f3SumList]
    rw [← f3Add_assoc, f3Add_comm n y x, f3Add_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem elem_eq_true_iff_mem (z : Nat) (L : List Nat) : L.elem z = true ↔ z ∈ L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.elem_cons, List.mem_cons]
    by_cases h : z = x
    · subst h; simp
    · rw [beq_false_of_ne h]; simp [h]

private theorem any_congr {α : Type} {L : List α} {p q : α → Bool} (h : ∀ x ∈ L, p x = q x) :
    L.any p = L.any q := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem elem_perm (z : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) : S1.elem z = S2.elem z := by
  cases h1 : S1.elem z <;> cases h2 : S2.elem z
  · rfl
  · exfalso; have := (elem_eq_true_iff_mem z S2).mp h2; have := h.symm.subset this
    have := (elem_eq_true_iff_mem z S1).mpr this; rw [h1] at this; cases this
  · exfalso; have := (elem_eq_true_iff_mem z S1).mp h1; have := h.subset this
    have := (elem_eq_true_iff_mem z S2).mpr this; rw [h2] at this; cases this
  · rfl

theorem hasF3LineBool_perm (n : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) :
    hasF3LineBool n S1 = hasF3LineBool n S2 := by
  unfold hasF3LineBool
  have hp := thirdsOf_perm n h
  cases h1 : (thirdsOf n S1).any (fun z => S1.elem z) <;>
  cases h2 : (thirdsOf n S2).any (fun z => S2.elem z)
  · rfl
  · exfalso
    rcases List.any_eq_true.mp h2 with ⟨z, hz2, hmem2⟩
    have hz1 := hp.symm.subset hz2
    rw [← elem_perm z h] at hmem2
    have h1' : (thirdsOf n S1).any (fun z => S1.elem z) = true := List.any_eq_true.mpr ⟨z, hz1, hmem2⟩
    rw [h1] at h1'; cases h1'
  · exfalso
    rcases List.any_eq_true.mp h1 with ⟨z, hz1, hmem1⟩
    have hz2 := hp.subset hz1
    rw [elem_perm z h] at hmem1
    have h2' : (thirdsOf n S2).any (fun z => S2.elem z) = true := List.any_eq_true.mpr ⟨z, hz2, hmem1⟩
    rw [h2] at h2'; cases h2'
  · rfl

theorem isRk3Five_perm (n : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) :
    isRk3Five n S1 = isRk3Five n S2 := by
  unfold isRk3Five; rw [f3SumList_perm n h, elem_perm _ h]

theorem hasRk3FiveSub_perm (n : Nat) {S1 S2 : List Nat} (h : S1.Perm S2) :
    hasRk3FiveSub n S1 = hasRk3FiveSub n S2 := by
  unfold hasRk3FiveSub
  rw [f3SumList_perm n h]
  cases h1 : S1.any (fun x0 => (f3Neg n (f3Sub n (f3SumList n S2) x0) != x0) && S1.elem (f3Neg n (f3Sub n (f3SumList n S2) x0))) <;>
  cases h2 : S2.any (fun x0 => (f3Neg n (f3Sub n (f3SumList n S2) x0) != x0) && S2.elem (f3Neg n (f3Sub n (f3SumList n S2) x0)))
  · rfl
  · exfalso
    rcases List.any_eq_true.mp h2 with ⟨x0, hx2, hcond⟩
    rw [← elem_perm _ h] at hcond
    have h1' : S1.any (fun x0 => (f3Neg n (f3Sub n (f3SumList n S2) x0) != x0) && S1.elem (f3Neg n (f3Sub n (f3SumList n S2) x0))) = true :=
      List.any_eq_true.mpr ⟨x0, h.symm.subset hx2, hcond⟩
    rw [h1] at h1'; cases h1'
  · exfalso
    rcases List.any_eq_true.mp h1 with ⟨x0, hx1, hcond⟩
    rw [elem_perm _ h] at hcond
    have h2' : S2.any (fun x0 => (f3Neg n (f3Sub n (f3SumList n S2) x0) != x0) && S2.elem (f3Neg n (f3Sub n (f3SumList n S2) x0))) = true :=
      List.any_eq_true.mpr ⟨x0, h.subset hx1, hcond⟩
    rw [h2] at h2'; cases h2'
  · rfl

/-- Exact permutation-invariant characterization of `isRk4Six n S` on any 6-element list in `[0, 3^n)`! -/
theorem isRk4Six_iff (n : Nat) (S : List Nat) (hS : ∀ x ∈ S, x < 3 ^ n) (hlen : S.length = 6) :
    isRk4Six n S = true ↔
      f3SumList n S = 0 ∨
      ∃ x y z u v w, S.Perm [x, y, z, u, v, w] ∧ f3Sum3 n x y z = f3Sum3 n u v w := by
  -- Helper: on [a,b,c,d,e,f] with sum tot, x+y+z = u+v+w ↔ x+y+z = -tot!
  have hsum6_iff : ∀ a b c d e f, a < 3^n → b < 3^n → c < 3^n → d < 3^n → e < 3^n → f < 3^n →
      let tot := f3Add n (f3Sum3 n a b c) (f3Sum3 n d e f)
      f3Sum3 n a b c = f3Sum3 n d e f ↔ f3Sum3 n a b c = f3Neg n tot := by
    intro a b c d e f _ _ _ _ _ _ tot
    have h1 := f3Sum3_lt n a b c
    have h2 := f3Sum3_lt n d e f
    constructor
    · intro heq
      dsimp only [tot]; rw [← heq, f3Add_self_eq_neg, f3Neg_neg n _ h1]
    · intro hneg
      dsimp only [tot] at hneg
      have h3 := congrArg (f3Neg n) hneg
      rw [f3Neg_neg n _ (f3Add_lt n _ _), ← f3Add_self_eq_neg] at h3
      exact f3Add_cancel_left h1 h2 h3
  -- First unfold S into [a, b, c, d, e, f]
  match S with
  | [a, b, c, d, e, f] =>
    have ha : a < 3^n := hS a (by simp)
    have hb : b < 3^n := hS b (by simp)
    have hc : c < 3^n := hS c (by simp)
    have hd : d < 3^n := hS d (by simp)
    have he : e < 3^n := hS e (by simp)
    have hf : f < 3^n := hS f (by simp)
    have htot_eq : ∀ x y z u v w, ([a,b,c,d,e,f] : List Nat).Perm [x,y,z,u,v,w] →
        f3SumList n [a,b,c,d,e,f] = f3Add n (f3Sum3 n x y z) (f3Sum3 n u v w) := by
      intro x y z u v w hp
      rw [f3SumList_perm n hp]
      have hw : w < 3 ^ n := hS w (hp.symm.subset (by simp))
      simp only [f3SumList, f3Sum3]
      rw [f3Add_zero n w hw]
      repeat rw [f3Add_assoc]
    unfold isRk4Six
    by_cases h0 : f3SumList n [a, b, c, d, e, f] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, true_iff]; exact Or.inl trivial
    · have hbf : (f3SumList n [a, b, c, d, e, f] == 0) = false := beq_false_of_ne h0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro hor; right
        -- Each of the 10 cases gives an explicit permutation!
        have mk : ∀ x y z u v w, ([a,b,c,d,e,f] : List Nat).Perm [x,y,z,u,v,w] →
            f3Sum3 n x y z = f3Neg n (f3SumList n [a,b,c,d,e,f]) →
            ∃ x y z u v w, ([a,b,c,d,e,f] : List Nat).Perm [x,y,z,u,v,w] ∧ f3Sum3 n x y z = f3Sum3 n u v w := by
          intro x y z u v w hp heq
          refine ⟨x, y, z, u, v, w, hp, ?_⟩
          rw [htot_eq x y z u v w hp] at heq
          exact (hsum6_iff x y z u v w
            (hS x (hp.symm.subset (by simp))) (hS y (hp.symm.subset (by simp)))
            (hS z (hp.symm.subset (by simp))) (hS u (hp.symm.subset (by simp)))
            (hS v (hp.symm.subset (by simp))) (hS w (hp.symm.subset (by simp)))).mpr heq
        rcases hor with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
        · exact mk a b c d e f (List.Perm.refl _) h1
        · exact mk a b d c e f (by exact List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c [e, f]))) h2
        · exact mk a b e c d f (by
            refine List.Perm.cons a (List.Perm.cons b ?_)
            exact (List.Perm.cons c (List.Perm.swap e d [f])).trans (List.Perm.swap e c [d, f])) h3
        · exact mk a b f c d e (by
            refine List.Perm.cons a (List.Perm.cons b ?_)
            exact (List.Perm.cons c (List.Perm.cons d (List.Perm.swap f e []))).trans
                  ((List.Perm.cons c (List.Perm.swap f d [e])).trans (List.Perm.swap f c [d, e]))) h4
        · exact mk a c d b e f (by
            refine List.Perm.cons a ?_
            exact (List.Perm.swap c b [d, e, f]).trans (List.Perm.cons c (List.Perm.swap d b [e, f]))) h5
        · exact mk a c e b d f (by
            refine List.Perm.cons a ?_
            exact (List.Perm.swap c b [d, e, f]).trans
                  (List.Perm.cons c ((List.Perm.cons b (List.Perm.swap e d [f])).trans (List.Perm.swap e b [d, f])))) h6
        · exact mk a c f b d e (by
            refine List.Perm.cons a ?_
            exact (List.Perm.swap c b [d, e, f]).trans
                  (List.Perm.cons c ((List.Perm.cons b (List.Perm.cons d (List.Perm.swap f e []))).trans
                    ((List.Perm.cons b (List.Perm.swap f d [e])).trans (List.Perm.swap f b [d, e]))))) h7
        · exact mk a d e b c f (by
            refine List.Perm.cons a ?_
            exact ((List.Perm.cons b (List.Perm.swap d c [e, f])).trans (List.Perm.swap d b [c, e, f])).trans
                  (List.Perm.cons d ((List.Perm.cons b (List.Perm.swap e c [f])).trans (List.Perm.swap e b [c, f])))) h8
        · exact mk a d f b c e (by
            refine List.Perm.cons a ?_
            exact ((List.Perm.cons b (List.Perm.swap d c [e, f])).trans (List.Perm.swap d b [c, e, f])).trans
                  (List.Perm.cons d ((List.Perm.cons b (List.Perm.cons c (List.Perm.swap f e []))).trans
                    ((List.Perm.cons b (List.Perm.swap f c [e])).trans (List.Perm.swap f b [c, e]))))) h9
        · exact mk a e f b c d (by
            refine List.Perm.cons a ?_
            have h1 : ([b, c, d, e, f] : List Nat).Perm [e, b, c, d, f] :=
              (List.Perm.cons b (List.Perm.cons c (List.Perm.swap e d [f]))).trans
              ((List.Perm.cons b (List.Perm.swap e c [d, f])).trans (List.Perm.swap e b [c, d, f]))
            have h2 : ([b, c, d, f] : List Nat).Perm [f, b, c, d] :=
              (List.Perm.cons b (List.Perm.cons c (List.Perm.swap f d []))).trans
              ((List.Perm.cons b (List.Perm.swap f c [d])).trans (List.Perm.swap f b [c, d]))
            exact h1.trans (List.Perm.cons e h2)) h10
      · rintro (hzero | ⟨x, y, z, u, v, w, hp, heq⟩)
        · exact absurd hzero h0
        · -- Both f3Sum3 x y z and f3Sum3 u v w equal f3Neg n tot!
          have htx : f3Sum3 n x y z = f3Neg n (f3SumList n [a,b,c,d,e,f]) := by
            rw [htot_eq x y z u v w hp]
            exact (hsum6_iff x y z u v w
              (hS x (hp.symm.subset (by simp))) (hS y (hp.symm.subset (by simp)))
              (hS z (hp.symm.subset (by simp))) (hS u (hp.symm.subset (by simp)))
              (hS v (hp.symm.subset (by simp))) (hS w (hp.symm.subset (by simp)))).mp heq
          have htu : f3Sum3 n u v w = f3Neg n (f3SumList n [a,b,c,d,e,f]) := by rw [← heq]; exact htx
          -- Since a ∈ [x,y,z,u,v,w], a is in either {x,y,z} or {u,v,w}!
          -- Even cleaner: the triple containing `a` has 2 other elements from `[b,c,d,e,f]` with sum = f3Neg n tot!
          have h3_of_perm : ∀ p q r rest, ([a,b,c,d,e,f] : List Nat).Perm (p :: q :: r :: rest) →
              p = a → f3Sum3 n p q r = f3Neg n (f3SumList n [a,b,c,d,e,f]) →
              (((((((((f3Sum3 n a b c = f3Neg n (f3SumList n [a,b,c,d,e,f]) ∨
                       f3Sum3 n a b d = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a b e = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a b f = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a c d = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a c e = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a c f = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a d e = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a d f = f3Neg n (f3SumList n [a,b,c,d,e,f])) ∨
                       f3Sum3 n a e f = f3Neg n (f3SumList n [a,b,c,d,e,f])) := by
            intro p q r rest hpp hpa hsq
            subst hpa
            have hrem : ([b,c,d,e,f] : List Nat).Perm (q :: r :: rest) := (List.perm_cons p).mp hpp
            -- q is in [b,c,d,e,f], and r is in the remaining 4 elements!
            have hcomm : ∀ s t, f3Sum3 n p s t = f3Sum3 n p t s := by
              intro s t; unfold f3Sum3; rw [f3Add_assoc, f3Add_comm n s t, ← f3Add_assoc]
            have hq_mem : q ∈ ([b,c,d,e,f] : List Nat) := hrem.symm.subset (List.Mem.head _)
            -- Extract r ∈ [b,c,d,e,f].erase q via count / Perm!
            have hsub2 : ∀ l1 q0 r0 l2, (l1 : List Nat).Perm (q0 :: r0 :: l2) →
                ∃ i j, (i, j) ∈ pairsOf l1 ∧ ((q0 = i ∧ r0 = j) ∨ (q0 = j ∧ r0 = i)) := by
              intro l1
              induction l1 with
              | nil => intro q0 r0 l2 h12; cases h12.length_eq
              | cons h0 t0 ih =>
                intro q0 r0 l2 h12
                by_cases hq0 : q0 = h0
                · subst hq0
                  have hr0 : r0 ∈ t0 := ((List.perm_cons q0).mp h12).symm.subset (List.Mem.head _)
                  refine ⟨q0, r0, ?_, Or.inl ⟨rfl, rfl⟩⟩
                  simp only [pairsOf, List.mem_append, List.mem_map]
                  left; exact ⟨r0, hr0, rfl⟩
                · by_cases hr0 : r0 = h0
                  · subst hr0
                    have hswap : (r0 :: t0).Perm (r0 :: q0 :: l2) := h12.trans (List.Perm.swap r0 q0 l2)
                    have hq1 : q0 ∈ t0 := ((List.perm_cons r0).mp hswap).symm.subset (List.Mem.head _)
                    refine ⟨r0, q0, ?_, Or.inr ⟨rfl, rfl⟩⟩
                    simp only [pairsOf, List.mem_append, List.mem_map]
                    left; exact ⟨q0, hq1, rfl⟩
                  · have h0_in : h0 ∈ l2 := by
                      have hm : h0 ∈ q0 :: r0 :: l2 := h12.subset (List.Mem.head _)
                      cases hm with
                      | head => exact absurd rfl (fun hh => hq0 hh.symm)
                      | tail _ hm2 =>
                        cases hm2 with
                        | head => exact absurd rfl (fun hh => hr0 hh.symm)
                        | tail _ hm3 => exact hm3
                    rcases List.append_of_mem h0_in with ⟨l2a, l2b, hl2⟩
                    subst hl2
                    have hmove : (q0 :: r0 :: (l2a ++ h0 :: l2b)).Perm (h0 :: q0 :: r0 :: (l2a ++ l2b)) := by
                      have hmid : (l2a ++ h0 :: l2b).Perm (h0 :: (l2a ++ l2b)) := List.perm_middle
                      exact (List.Perm.cons q0 (List.Perm.cons r0 hmid)).trans
                            ((List.Perm.cons q0 (List.Perm.swap h0 r0 _)).trans (List.Perm.swap h0 q0 _))
                    have ht0 : t0.Perm (q0 :: r0 :: (l2a ++ l2b)) := (List.perm_cons h0).mp (h12.trans hmove)
                    rcases ih q0 r0 (l2a ++ l2b) ht0 with ⟨i, j, hij, hqr⟩
                    exact ⟨i, j, List.mem_append_right _ hij, hqr⟩
            rcases hsub2 [b,c,d,e,f] q r rest hrem with ⟨i, j, hij, hqr⟩
            have hsq' : f3Sum3 n p i j = f3Neg n (f3SumList n [p,b,c,d,e,f]) := by
              cases hqr with
              | inl h => rcases h with ⟨rfl, rfl⟩; exact hsq
              | inr h => rcases h with ⟨rfl, rfl⟩; rw [hcomm]; exact hsq
            simp only [pairsOf, List.map, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
            rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
                            ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hsq'))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsq'))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsq')))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsq'))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsq')))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hsq'))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr hsq')))
            · exact Or.inl (Or.inl (Or.inr hsq'))
            · exact Or.inl (Or.inr hsq')
            · exact Or.inr hsq'
          have ha_in : a ∈ ([x, y, z, u, v, w] : List Nat) := hp.subset (List.Mem.head _)
          have hrot1 : ∀ p q r, f3Sum3 n q p r = f3Sum3 n p q r := fun p q r => by
            unfold f3Sum3; rw [f3Add_comm n q p]
          have hrot2 : ∀ p q r, f3Sum3 n r p q = f3Sum3 n p q r := fun p q r => by
            unfold f3Sum3; rw [f3Add_comm n (f3Add n p q) r, ← f3Add_assoc]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in
          rcases ha_in with rfl | rfl | rfl | rfl | rfl | rfl
          · exact h3_of_perm a y z [u, v, w] hp rfl htx
          · exact h3_of_perm a x z [u, v, w] (hp.trans (List.Perm.swap a x [z, u, v, w])) rfl (by rw [hrot1]; exact htx)
          · exact h3_of_perm a x y [u, v, w]
              (hp.trans ((List.Perm.cons x (List.Perm.swap a y [u, v, w])).trans (List.Perm.swap a x [y, u, v, w])))
              rfl (by rw [hrot2]; exact htx)
          · have hp2 : ([a,b,c,d,e,f] : List Nat).Perm [a, v, w, x, y, z] :=
              hp.trans (List.perm_append_comm (l₁ := [x, y, z]) (l₂ := [a, v, w]))
            exact h3_of_perm a v w [x, y, z] hp2 rfl htu
          · have hp2 : ([a,b,c,d,e,f] : List Nat).Perm [a, u, w, x, y, z] :=
              (hp.trans (List.perm_append_comm (l₁ := [x, y, z]) (l₂ := [u, a, w]))).trans
              (List.Perm.swap a u [w, x, y, z])
            exact h3_of_perm a u w [x, y, z] hp2 rfl (by rw [hrot1]; exact htu)
          · have hp2 : ([a,b,c,d,e,f] : List Nat).Perm [a, u, v, x, y, z] :=
              (hp.trans (List.perm_append_comm (l₁ := [x, y, z]) (l₂ := [u, v, a]))).trans
              ((List.Perm.cons u (List.Perm.swap a v [x, y, z])).trans (List.Perm.swap a u [v, x, y, z]))
            exact h3_of_perm a u v [x, y, z] hp2 rfl (by rw [hrot2]; exact htu)
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => simp at hlen

theorem isRk4Six_perm (n : Nat) {S1 S2 : List Nat} (h1 : ∀ x ∈ S1, x < 3 ^ n) (h : S1.Perm S2) :
    isRk4Six n S1 = isRk4Six n S2 := by
  by_cases h6 : S1.length = 6
  · have h6' : S2.length = 6 := by rw [← h.length_eq]; exact h6
    have h2 : ∀ x ∈ S2, x < 3 ^ n := fun x hx => h1 x (h.symm.subset hx)
    cases b1 : isRk4Six n S1 <;> cases b2 : isRk4Six n S2
    · rfl
    · exfalso
      have hs2 := (isRk4Six_iff n S2 h2 h6').mp b2
      have hs1 : isRk4Six n S1 = true := (isRk4Six_iff n S1 h1 h6).mpr (by
        cases hs2 with
        | inl hz => left; rw [f3SumList_perm n h]; exact hz
        | inr hex => rcases hex with ⟨x,y,z,u,v,w,hp,heq⟩; exact Or.inr ⟨x,y,z,u,v,w, h.trans hp, heq⟩)
      rw [b1] at hs1; cases hs1
    · exfalso
      have hs1 := (isRk4Six_iff n S1 h1 h6).mp b1
      have hs2 : isRk4Six n S2 = true := (isRk4Six_iff n S2 h2 h6').mpr (by
        cases hs1 with
        | inl hz => left; rw [← f3SumList_perm n h]; exact hz
        | inr hex => rcases hex with ⟨x,y,z,u,v,w,hp,heq⟩; exact Or.inr ⟨x,y,z,u,v,w, h.symm.trans hp, heq⟩)
      rw [b2] at hs2; cases hs2
    · rfl
  · have h6' : S2.length ≠ 6 := by rw [← h.length_eq]; exact h6
    have hnot : ∀ S, S.length ≠ 6 → isRk4Six n S = (f3SumList n S == 0) := by
      intro S hn; unfold isRk4Six
      by_cases hz : f3SumList n S = 0
      · simp [hz]
      · have hb : (f3SumList n S == 0) = false := beq_false_of_ne hz
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        match S with
        | [_,_,_,_,_,_] => exact absurd rfl hn
        | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => rfl
    rw [hnot S1 h6, hnot S2 h6', f3SumList_perm n h]

theorem muPG3Core_perm (n : Nat) {S1 S2 : List Nat} (h1 : ∀ x ∈ S1, x < 3 ^ n) (h : S1.Perm S2) :
    muPG3Core n S1 = muPG3Core n S2 := by
  unfold muPG3Core
  simp only [hasF3LineBool_perm n h, h.length_eq,
      dupPairs_perm (thirdsOf_perm n h), hasMult3_perm (thirdsOf_perm n h),
      isRk3Five_perm n h, hasRk3FiveSub_perm n h, isRk4Six_perm n h1 h]

theorem perm_of_nodup_mem_iff {A B : List Nat} (hA : A.Nodup) (hB : B.Nodup)
    (hmem : ∀ x, x ∈ A ↔ x ∈ B) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact List.Perm.nil
    | cons b bs => exfalso; have := (hmem b).mpr (List.Mem.head bs); cases this
  | cons a as ih =>
    have haB : a ∈ B := (hmem a).mp (List.Mem.head as)
    rcases List.append_of_mem haB with ⟨B1, B2, hBeq⟩
    subst hBeq
    have hmove : (B1 ++ a :: B2).Perm (a :: (B1 ++ B2)) := List.perm_middle
    have hB' : (a :: (B1 ++ B2)).Nodup := hmove.nodup_iff.mp hB
    have hAn : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hA
    have hBn : a ∉ (B1 ++ B2) ∧ (B1 ++ B2).Nodup := List.nodup_cons.mp hB'
    have hsub : as.Perm (B1 ++ B2) := ih hAn.2 hBn.2 (fun z => by
      constructor
      · intro hza
        have hza' : z ≠ a := fun heq => hAn.1 (heq ▸ hza)
        have hzB : z ∈ a :: (B1 ++ B2) := hmove.subset ((hmem z).mp (List.Mem.tail a hza))
        cases hzB with
        | head => exact absurd rfl hza'
        | tail _ hz' => exact hz'
      · intro hzB'
        have hza' : z ≠ a := fun heq => hBn.1 (heq ▸ hzB')
        have hzA : z ∈ a :: as := (hmem z).mpr (hmove.symm.subset (List.Mem.tail a hzB'))
        cases hzA with
        | head => exact absurd rfl hza'
        | tail _ hz' => exact hz')
    exact (List.Perm.cons a hsub).trans hmove.symm

theorem muPG3_eq_muPG3Core_of_nodup (n : Nat) {S : List Nat} (hS : ∀ x ∈ S, x < 3 ^ n) (hnd : S.Nodup) :
    muPG3 n S = muPG3Core n S := by
  unfold muPG3
  have hperm : (canonSet S).Perm S :=
    perm_of_nodup_mem_iff (canonSet_nodup S) hnd (fun x => mem_canonSet x S)
  have hcS : ∀ x ∈ canonSet S, x < 3 ^ n := fun x hx => hS x ((mem_canonSet x S).mp hx)
  exact muPG3Core_perm n hcS hperm

/-! ### Affine Pullback Invariance of `muPG3` and `pg3Closed` -/

private theorem pairsOf_map (f : Nat → Nat) (S : List Nat) :
    pairsOf (S.map f) = (pairsOf S).map (fun p => (f p.1, f p.2)) := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, pairsOf, List.map_append, List.map_map, ih]
    rfl

private theorem thirdsOf_affMap (n p0 : Nat) (B : List Nat) (hp0 : p0 < 3 ^ n) (hB : ∀ v ∈ B, v < 3 ^ n) (S : List Nat) :
    thirdsOf n (S.map (f3AffMap n p0 B)) = (thirdsOf B.length S).map (f3AffMap n p0 B) := by
  unfold thirdsOf
  rw [pairsOf_map, List.map_map, List.map_map]
  refine List.map_congr_left (fun p _ => ?_)
  exact f3AffMap_third n p0 B hp0 hB p.1 p.2

private theorem elem_map_inj {f : Nat → Nat} {r : Nat}
    (hinj : ∀ a b, a < r → b < r → f a = f b → a = b)
    {z : Nat} {L : List Nat} (hz : z < r) (hL : ∀ x ∈ L, x < r) :
    (L.map f).elem (f z) = L.elem z := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < r := hL x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < r := fun y hy => hL y (List.Mem.tail x hy)
    simp only [List.map_cons, List.elem_cons]
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : f z ≠ f x := fun heq => hzx (hinj z x hz hx heq)
      rw [beq_false_of_ne hne, beq_false_of_ne hzx]; exact ih hxs

private theorem countEq_map_inj {f : Nat → Nat} {r : Nat}
    (hinj : ∀ a b, a < r → b < r → f a = f b → a = b)
    {z : Nat} {L : List Nat} (hz : z < r) (hL : ∀ x ∈ L, x < r) :
    countEq (f z) (L.map f) = countEq z L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < r := hL x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < r := fun y hy => hL y (List.Mem.tail x hy)
    simp only [List.map_cons, countEq, ih hxs]
    by_cases hxz : x = z
    · subst hxz; simp
    · have hne : f x ≠ f z := fun heq => hxz (hinj x z hx hz heq)
      rw [beq_false_of_ne hne, beq_false_of_ne hxz]

private theorem dupPairs_map_inj {f : Nat → Nat} {r : Nat}
    (hinj : ∀ a b, a < r → b < r → f a = f b → a = b)
    {L : List Nat} (hL : ∀ x ∈ L, x < r) :
    dupPairs (L.map f) = dupPairs L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < r := hL x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < r := fun y hy => hL y (List.Mem.tail x hy)
    simp only [List.map_cons, dupPairs, countEq_map_inj hinj hx hxs, ih hxs]

private theorem hasMult3_map_inj {f : Nat → Nat} {r : Nat}
    (hinj : ∀ a b, a < r → b < r → f a = f b → a = b)
    {L : List Nat} (hL : ∀ x ∈ L, x < r) :
    hasMult3 (L.map f) = hasMult3 L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < r := hL x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < r := fun y hy => hL y (List.Mem.tail x hy)
    simp only [List.map_cons, hasMult3, countEq_map_inj hinj hx hxs, ih hxs]

private theorem nodup_map_inj {f : Nat → Nat} {r : Nat}
    (hinj : ∀ a b, a < r → b < r → f a = f b → a = b)
    {L : List Nat} (hL : ∀ x ∈ L, x < r) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hx : x < r := hL x (List.Mem.head xs)
    have hxs : ∀ y ∈ xs, y < r := fun y hy => hL y (List.Mem.tail x hy)
    have h1 := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs h1.2⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y x (hxs y hy) hx hfy
    exact h1.1 (hxy ▸ hy)

theorem muPG3_pullback {n p0 : Nat} {B : List Nat} (hp0 : p0 < 3 ^ n) (hI : F3Indep n B)
    (U : List Nat) (hU : ∀ x ∈ U, x < 3 ^ B.length) :
    muPG3 n (U.map (f3AffMap n p0 B)) = muPG3 B.length U := by
  let r := B.length
  let Φ := f3AffMap n p0 B
  have hinj : ∀ a b, a < 3 ^ r → b < 3 ^ r → Φ a = Φ b → a = b :=
    fun a b ha hb h => f3AffMap_inj hI ha hb h
  let S := canonSet U
  have hS : ∀ x ∈ S, x < 3 ^ r := fun x hx => hU x ((mem_canonSet x U).mp hx)
  have hSnd : S.Nodup := canonSet_nodup U
  -- U.map Φ has the exact same elements as S.map Φ!
  have hext : ∀ z, z ∈ U.map Φ ↔ z ∈ S.map Φ := fun z => by
    simp only [List.mem_map]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_canonSet x U).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (mem_canonSet x U).mp hx, rfl⟩
  rw [muPG3_ext n hext]
  have hSmap_lt : ∀ z ∈ S.map Φ, z < 3 ^ n := fun z hz => by
    rcases List.mem_map.mp hz with ⟨x, _, rfl⟩; exact f3AffMap_lt n p0 B x
  rw [muPG3_eq_muPG3Core_of_nodup n hSmap_lt (nodup_map_inj hinj hS hSnd)]
  change muPG3Core n (S.map Φ) = muPG3Core r S
  have hts_lt : ∀ z ∈ thirdsOf r S, z < 3 ^ r := fun z hz => by
    rcases List.mem_map.mp hz with ⟨p, _, rfl⟩; exact f3Third_lt r p.1 p.2
  have hline : hasF3LineBool n (S.map Φ) = hasF3LineBool r S := by
    unfold hasF3LineBool
    rw [thirdsOf_affMap n p0 B hp0 hI.1 S, List.any_map]
    exact any_congr (fun z hz => elem_map_inj hinj (hts_lt z hz) hS)
  have hdup : dupPairs (thirdsOf n (S.map Φ)) = dupPairs (thirdsOf r S) := by
    rw [thirdsOf_affMap n p0 B hp0 hI.1 S]; exact dupPairs_map_inj hinj hts_lt
  have hm3 : hasMult3 (thirdsOf n (S.map Φ)) = hasMult3 (thirdsOf r S) := by
    rw [thirdsOf_affMap n p0 B hp0 hI.1 S]; exact hasMult3_map_inj hinj hts_lt
  unfold muPG3Core
  simp only [hline, List.length_map, hdup, hm3]
  by_cases hL : hasF3LineBool r S = true
  · simp [hL]
  · simp only [ite_eq_right hL]
    generalize hlen : S.length = slen
    match slen with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 =>
      have hrk5 : isRk3Five n (S.map Φ) = isRk3Five r S := by
        unfold isRk3Five
        rw [f3AffMap_sumList n p0 B hp0 hI.1 S, hlen]
        have hsc5 : f3Scale n 5 p0 = f3Neg n p0 := rfl
        rw [hsc5, f3Neg_add, f3Neg_neg n p0 hp0, ← f3LinComb_neg n B hI.1]
        exact elem_map_inj hinj (f3Neg_lt r _) hS
      simp only; rw [hrk5]
    | 6 =>
      have hrk5s : hasRk3FiveSub n (S.map Φ) = hasRk3FiveSub r S := by
        unfold hasRk3FiveSub
        rw [f3AffMap_sumList n p0 B hp0 hI.1 S, hlen]
        have hsc6 : f3Scale n 6 p0 = 0 := rfl
        rw [hsc6, f3Zero_add n _ (f3LinComb_lt n B hI.1 _), List.any_map]
        refine any_congr (fun x0 hx0 => ?_)
        have hsub : f3Neg n (f3Sub n (f3LinComb n B (f3SumList r S)) (Φ x0)) =
                    Φ (f3Neg r (f3Sub r (f3SumList r S) x0)) := by
          unfold Φ f3AffMap f3Sub
          rw [f3Neg_add, f3Neg_add, f3Neg_add, f3Neg_neg n p0 hp0, f3Neg_neg n _ (f3LinComb_lt n B hI.1 x0)]
          rw [f3LinComb_neg n B hI.1, f3LinComb_add n B hI.1, f3LinComb_neg n B hI.1]
          rw [f3Neg_add, f3Neg_neg n _ (f3LinComb_lt n B hI.1 x0)]
          rw [← f3Add_assoc, f3Add_comm n _ p0, f3Add_assoc]
        dsimp only [Function.comp_def]
        rw [show f3SumList B.length S = f3SumList r S from rfl, hsub, elem_map_inj hinj (f3Neg_lt r _) hS]
        congr 1
        have htlt : f3Neg r (f3Sub r (f3SumList r S) x0) < 3 ^ r := f3Neg_lt r _
        have hxlt : x0 < 3 ^ r := hS x0 hx0
        by_cases heq : f3Neg r (f3Sub r (f3SumList r S) x0) = x0
        · rw [heq]; simp
        · have hne : Φ (f3Neg r (f3Sub r (f3SumList r S) x0)) ≠ Φ x0 :=
            fun h => heq (hinj _ _ htlt hxlt h)
          simp [bne, beq_false_of_ne heq, beq_false_of_ne hne]
      have hrk6 : isRk4Six n (S.map Φ) = isRk4Six r S := by
        unfold isRk4Six
        rw [f3AffMap_sumList n p0 B hp0 hI.1 S, hlen]
        have hsc6 : f3Scale n 6 p0 = 0 := rfl
        rw [hsc6, f3Zero_add n _ (f3LinComb_lt n B hI.1 _)]
        dsimp only
        have hz0 : (f3LinComb n B (f3SumList r S) == 0) = (f3SumList r S == 0) := by
          by_cases h0 : f3SumList r S = 0
          · rw [h0, f3LinComb_zero]
          · have hne : f3LinComb n B (f3SumList r S) ≠ 0 := by
              intro h; rw [← f3LinComb_zero n B] at h
              exact h0 (hI.2 _ 0 (f3SumList_lt r S) (pow3_pos r) h)
            rw [beq_false_of_ne hne, beq_false_of_ne h0]
        change (if (f3LinComb n B (f3SumList r S) == 0) = true then true else _) =
               (if (f3SumList r S == 0) = true then true else _)
        rw [hz0]
        by_cases h0 : (f3SumList r S == 0) = true
        · simp [h0]
        · simp only [ite_eq_right h0]
          match S with
          | [a, b, c, d, e, f] =>
            simp only [List.map_cons, List.map_nil]
            have hchk : ∀ x y, (f3Sum3 n (Φ a) (Φ x) (Φ y) == f3Neg n (f3LinComb n B (f3SumList r [a,b,c,d,e,f]))) =
                               (f3Sum3 r a x y == f3Neg r (f3SumList r [a,b,c,d,e,f])) := by
              intro x y
              rw [f3AffMap_sum3 n p0 B hI.1, ← f3LinComb_neg n B hI.1]
              by_cases he : f3Sum3 r a x y = f3Neg r (f3SumList r [a,b,c,d,e,f])
              · rw [he, show f3Neg B.length (f3SumList r [a,b,c,d,e,f]) = f3Neg r (f3SumList r [a,b,c,d,e,f]) from rfl,
                    beq_self_eq_true, beq_self_eq_true]
              · have hne : f3LinComb n B (f3Sum3 r a x y) ≠ f3LinComb n B (f3Neg r (f3SumList r [a,b,c,d,e,f])) :=
                  fun h => he (hI.2 _ _ (f3Sum3_lt r a x y) (f3Neg_lt r _) h)
                rw [show f3Neg B.length (f3SumList r [a,b,c,d,e,f]) = f3Neg r (f3SumList r [a,b,c,d,e,f]) from rfl,
                    beq_false_of_ne hne, beq_false_of_ne he]
            rw [show f3SumList B.length [a,b,c,d,e,f] = f3SumList r [a,b,c,d,e,f] from rfl]
            simp only [hchk]
          | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | _::_::_::_::_::_::_::_ => simp at hlen
      simp only; rw [hrk5s, hrk6]
    | _ + 7 => rfl

/-- Exact affine pullback invariance of `pg3Closed`:
    `pg3Closed n (I.map Φ) (J.map Φ) = pg3Closed B.length I J`! -/
theorem pg3Closed_pullback {n p0 : Nat} {B : List Nat} (hp0 : p0 < 3 ^ n) (hI : F3Indep n B)
    (I J : List Nat) (hIlt : ∀ x ∈ I, x < 3 ^ B.length) (hJlt : ∀ x ∈ J, x < 3 ^ B.length) :
    pg3Closed n (I.map (f3AffMap n p0 B)) (J.map (f3AffMap n p0 B)) = pg3Closed B.length I J := by
  let r := B.length
  let Φ := f3AffMap n p0 B
  let L := f3LinComb n B
  have hΦeq : ∀ a b, a < 3^r → b < 3^r → (Φ a == Φ b) = (a == b) := by
    intro a b ha hb
    by_cases h : a = b
    · subst h; simp
    · rw [beq_false_of_ne (fun he => h (f3AffMap_inj hI ha hb he)), beq_false_of_ne h]
  have hLeq : ∀ a b, a < 3^r → b < 3^r → (L a == L b) = (a == b) := by
    intro a b ha hb
    by_cases h : a = b
    · subst h; simp
    · rw [beq_false_of_ne (fun he => h (hI.2 a b ha hb he)), beq_false_of_ne h]
  have hL0 : ∀ a, a < 3^r → (L a == 0) = (a == 0) := by
    intro a ha
    have h0 := hLeq a 0 ha (pow3_pos r)
    dsimp only [L] at h0; rw [f3LinComb_zero] at h0; exact h0
  -- Map RowAff fields cleanly under Φ (points) and L (directions)!
  have hmk : ∀ R, (∀ x ∈ R, x < 3^r) →
      let A := mkRowAff r R
      let A' := mkRowAff n (R.map Φ)
      A'.size = A.size ∧
      (A.size ≥ 1 → A'.p0 = Φ A.p0 ∧ A.p0 < 3^r) ∧
      (A.size ≥ 2 → A'.p1 = Φ A.p1 ∧ A'.t01 = Φ A.t01 ∧ A'.d01 = L A.d01 ∧ A'.d10 = L A.d10 ∧
                    A.p1 < 3^r ∧ A.t01 < 3^r ∧ A.d01 < 3^r ∧ A.d10 < 3^r) ∧
      (A.size ≥ 3 → A'.p2 = Φ A.p2 ∧ A'.t02 = Φ A.t02 ∧ A'.t12 = Φ A.t12 ∧
                    A'.q0 = Φ A.q0 ∧ A'.q1 = Φ A.q1 ∧ A'.q2 = Φ A.q2 ∧
                    A'.d02 = L A.d02 ∧ A'.d20 = L A.d20 ∧ A'.d12 = L A.d12 ∧ A'.d21 = L A.d21 ∧
                    A'.s3 = L A.s3 ∧ A'.ns3 = L A.ns3 ∧
                    A.p2 < 3^r ∧ A.t02 < 3^r ∧ A.t12 < 3^r ∧ A.q0 < 3^r ∧ A.q1 < 3^r ∧ A.q2 < 3^r ∧
                    A.d02 < 3^r ∧ A.d20 < 3^r ∧ A.d12 < 3^r ∧ A.d21 < 3^r ∧ A.s3 < 3^r ∧ A.ns3 < 3^r) := by
    intro R hR
    match R with
    | [] => simp [mkRowAff]
    | [a] =>
      have ha : a < 3^r := hR a (by simp)
      simp [mkRowAff, ha]
    | [a, b] =>
      have ha : a < 3^r := hR a (by simp)
      have hb : b < 3^r := hR b (by simp)
      refine ⟨rfl, fun _ => ⟨rfl, ha⟩, fun _ => ?_, fun h => by simp [mkRowAff] at h⟩
      simp only [mkRowAff, List.map_cons, List.map_nil]
      dsimp only [Φ, L, r]
      exact ⟨trivial, f3AffMap_third n p0 B hp0 hI.1 a b, f3AffMap_sub n p0 B hI.1 a b,
             f3AffMap_sub n p0 B hI.1 b a, hb, f3Third_lt B.length a b, f3Sub_lt B.length a b, f3Sub_lt B.length b a⟩
    | [a, b, c] =>
      have ha : a < 3^r := hR a (by simp)
      have hb : b < 3^r := hR b (by simp)
      have hc : c < 3^r := hR c (by simp)
      refine ⟨rfl, fun _ => ⟨rfl, ha⟩, fun _ => ?_, fun _ => ?_⟩
      · simp only [mkRowAff, List.map_cons, List.map_nil]
        dsimp only [Φ, L, r]
        exact ⟨trivial, f3AffMap_third n p0 B hp0 hI.1 a b, f3AffMap_sub n p0 B hI.1 a b,
               f3AffMap_sub n p0 B hI.1 b a, hb, f3Third_lt B.length a b, f3Sub_lt B.length a b, f3Sub_lt B.length b a⟩
      · simp only [mkRowAff, List.map_cons, List.map_nil]
        dsimp only [Φ, L, r]
        exact ⟨trivial, f3AffMap_third n p0 B hp0 hI.1 a c, f3AffMap_third n p0 B hp0 hI.1 b c,
               f3AffMap_para4 n p0 B hp0 hI.1 a b c, f3AffMap_para4 n p0 B hp0 hI.1 a c b,
               f3AffMap_para4 n p0 B hp0 hI.1 b c a,
               f3AffMap_sub n p0 B hI.1 a c, f3AffMap_sub n p0 B hI.1 c a,
               f3AffMap_sub n p0 B hI.1 b c, f3AffMap_sub n p0 B hI.1 c b,
               f3AffMap_sum3 n p0 B hI.1 a b c,
               by rw [f3AffMap_sum3 n p0 B hI.1 a b c, ← f3LinComb_neg n B hI.1],
               hc, f3Third_lt B.length a c, f3Third_lt B.length b c, f3Para4_lt B.length a b c, f3Para4_lt B.length a c b,
               f3Para4_lt B.length b c a, f3Sub_lt B.length a c, f3Sub_lt B.length c a, f3Sub_lt B.length b c, f3Sub_lt B.length c b,
               f3Sum3_lt B.length a b c, f3Neg_lt B.length _⟩
    | _::_::_::_::_ => simp [mkRowAff]
  have hA := hmk I hIlt
  have hB := hmk J hJlt
  have hcFin : ∀ z, z < 3^r → ∀ R (hR : ∀ x ∈ R, x < 3^r),
      cFinAff (Φ z) (mkRowAff n (R.map Φ)) = cFinAff z (mkRowAff r R) := by
    intro z hz R hR
    have hM := hmk R hR
    unfold cFinAff; rw [hM.1]
    match hs : (mkRowAff r R).size with
    | 0 => rfl
    | 1 =>
      rcases hM.2.1 (by omega) with ⟨hp0', hp0lt⟩
      simp only [hp0', hΦeq z _ hz hp0lt]
    | 2 =>
      rcases hM.2.1 (by omega) with ⟨hp0', hp0lt⟩
      rcases hM.2.2.1 (by omega) with ⟨hp1', ht01', _, _, hp1lt, ht01lt, _, _⟩
      simp only [hp0', hp1', ht01', hΦeq z _ hz hp0lt, hΦeq z _ hz hp1lt, hΦeq z _ hz ht01lt]
    | 3 =>
      rcases hM.2.1 (by omega) with ⟨hp0', hp0lt⟩
      rcases hM.2.2.1 (by omega) with ⟨hp1', ht01', _, _, hp1lt, ht01lt, _, _⟩
      rcases hM.2.2.2 (by omega) with ⟨hp2', ht02', ht12', hq0', hq1', hq2', _, _, _, _, _, _,
                                        hp2lt, ht02lt, ht12lt, hq0lt, hq1lt, hq2lt, _, _, _, _, _, _⟩
      simp only [hp0', hp1', hp2', ht01', ht02', ht12', hq0', hq1', hq2',
          hΦeq z _ hz hp0lt, hΦeq z _ hz hp1lt, hΦeq z _ hz hp2lt,
          hΦeq z _ hz ht01lt, hΦeq z _ hz ht02lt, hΦeq z _ hz ht12lt,
          hΦeq z _ hz hq0lt, hΦeq z _ hz hq1lt, hΦeq z _ hz hq2lt]
    | _ + 4 => rfl
  have hcInf : ∀ d, d < 3^r → ∀ R (hR : ∀ x ∈ R, x < 3^r),
      cInfAff (L d) (mkRowAff n (R.map Φ)) = cInfAff d (mkRowAff r R) := by
    intro d hd R hR
    have hM := hmk R hR
    unfold cInfAff; rw [hL0 d hd, hM.1]
    by_cases h0 : (d == 0) = true
    · simp [h0]
    · simp only [ite_eq_right h0]
      match hs : (mkRowAff r R).size with
      | 0 | 1 => rfl
      | 2 =>
        rcases hM.2.2.1 (by omega) with ⟨_, _, hd01', hd10', _, _, hd01lt, hd10lt⟩
        simp only [hd01', hd10', hLeq d _ hd hd01lt, hLeq d _ hd hd10lt]
      | 3 =>
        rcases hM.2.2.1 (by omega) with ⟨_, _, hd01', hd10', _, _, hd01lt, hd10lt⟩
        rcases hM.2.2.2 (by omega) with ⟨_, _, _, _, _, _, hd02', hd20', hd12', hd21', hs3', hns3',
                                          _, _, _, _, _, _, hd02lt, hd20lt, hd12lt, hd21lt, hs3lt, hns3lt⟩
        simp only [hd01', hd10', hd02', hd20', hd12', hd21', hs3', hns3',
            hLeq d _ hd hd01lt, hLeq d _ hd hd10lt, hLeq d _ hd hd02lt, hLeq d _ hd hd20lt,
            hLeq d _ hd hd12lt, hLeq d _ hd hd21lt, hLeq d _ hd hs3lt, hLeq d _ hd hns3lt]
      | _ + 4 => rfl
  have hlp : ∀ z0 z1 z2 u, z0 < 3^r → z1 < 3^r → z2 < 3^r → u < 3^r →
      ∀ R (hR : ∀ x ∈ R, x < 3^r),
      lineProfAff (Φ z0) (Φ z1) (Φ z2) (L u) (mkRowAff n (R.map Φ)) =
      lineProfAff z0 z1 z2 u (mkRowAff r R) := by
    intro z0 z1 z2 u hz0 hz1 hz2 hu R hR
    have hM := hmk R hR
    unfold lineProfAff; rw [hM.1]
    match hs : (mkRowAff r R).size with
    | 0 | 1 => rfl
    | 2 =>
      rcases hM.2.1 (by omega) with ⟨hp0', hp0lt⟩
      rcases hM.2.2.1 (by omega) with ⟨hp1', ht01', _, _, hp1lt, ht01lt, _, _⟩
      simp only [hp0', hp1', ht01',
        hΦeq z0 _ hz0 hp0lt, hΦeq z0 _ hz0 hp1lt, hΦeq z0 _ hz0 ht01lt,
        hΦeq z1 _ hz1 hp0lt, hΦeq z1 _ hz1 hp1lt, hΦeq z1 _ hz1 ht01lt,
        hΦeq z2 _ hz2 hp0lt, hΦeq z2 _ hz2 hp1lt, hΦeq z2 _ hz2 ht01lt]
    | 3 =>
      rcases hM.2.1 (by omega) with ⟨hp0', hp0lt⟩
      rcases hM.2.2.1 (by omega) with ⟨hp1', ht01', _, _, hp1lt, ht01lt, _, _⟩
      rcases hM.2.2.2 (by omega) with ⟨hp2', ht02', ht12', hq0', hq1', hq2', _, _, _, _, hs3', hns3',
                                        hp2lt, ht02lt, ht12lt, hq0lt, hq1lt, hq2lt, _, _, _, _, hs3lt, hns3lt⟩
      simp only [hp0', hp1', hp2', ht01', ht02', ht12', hq0', hq1', hq2', hs3', hns3',
        hΦeq z0 _ hz0 hp0lt, hΦeq z0 _ hz0 hp1lt, hΦeq z0 _ hz0 hp2lt,
        hΦeq z0 _ hz0 ht01lt, hΦeq z0 _ hz0 ht02lt, hΦeq z0 _ hz0 ht12lt,
        hΦeq z0 _ hz0 hq0lt, hΦeq z0 _ hz0 hq1lt, hΦeq z0 _ hz0 hq2lt,
        hΦeq z1 _ hz1 hp0lt, hΦeq z1 _ hz1 hp1lt, hΦeq z1 _ hz1 hp2lt,
        hΦeq z1 _ hz1 ht01lt, hΦeq z1 _ hz1 ht02lt, hΦeq z1 _ hz1 ht12lt,
        hΦeq z1 _ hz1 hq0lt, hΦeq z1 _ hz1 hq1lt, hΦeq z1 _ hz1 hq2lt,
        hΦeq z2 _ hz2 hp0lt, hΦeq z2 _ hz2 hp1lt, hΦeq z2 _ hz2 hp2lt,
        hΦeq z2 _ hz2 ht01lt, hΦeq z2 _ hz2 ht02lt, hΦeq z2 _ hz2 ht12lt,
        hΦeq z2 _ hz2 hq0lt, hΦeq z2 _ hz2 hq1lt, hΦeq z2 _ hz2 hq2lt,
        hLeq u _ hu hs3lt, hLeq u _ hu hns3lt]
    | _ + 4 => rfl
  -- Now compare all 6 components of pg3Closed!
  change pg3Closed n (I.map Φ) (J.map Φ) = pg3Closed r I J
  unfold pg3Closed
  dsimp only
  -- c0List only depends on length!
  have hc0 : c0List (I.map Φ) = c0List I ∧ c0List (J.map Φ) = c0List J := by
    simp [c0List]
  rw [hc0.1, hc0.2, hA.1, hB.1]
  -- Check each component by cases on A.size!
  generalize hAs : (mkRowAff r I).size = aSz
  match aSz with
  | 0 => rfl
  | 1 =>
    rcases hA.2.1 (by omega) with ⟨hp0', hp0lt⟩
    simp only [hp0', hcFin _ hp0lt I hIlt, hcFin _ hp0lt J hJlt,
               show (1 == 3) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | 2 =>
    rcases hA.2.1 (by omega) with ⟨hp0', hp0lt⟩
    rcases hA.2.2.1 (by omega) with ⟨hp1', ht01', hd01', hd10', hp1lt, ht01lt, hd01lt, hd10lt⟩
    simp only [hp0', hp1', ht01', hd01', hd10',
        hcFin _ hp0lt I hIlt, hcFin _ hp0lt J hJlt,
        hcFin _ hp1lt I hIlt, hcFin _ hp1lt J hJlt,
        hcFin _ ht01lt I hIlt, hcFin _ ht01lt J hJlt,
        hcInf _ hd01lt J hJlt, hcInf _ hd10lt J hJlt,
        hlp _ _ _ _ hp0lt hp1lt ht01lt hd10lt I hIlt,
        hlp _ _ _ _ hp0lt hp1lt ht01lt hd10lt J hJlt,
        show (2 == 3) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | 3 =>
    rcases hA.2.1 (by omega) with ⟨hp0', hp0lt⟩
    rcases hA.2.2.1 (by omega) with ⟨hp1', ht01', hd01', hd10', hp1lt, ht01lt, hd01lt, hd10lt⟩
    rcases hA.2.2.2 (by omega) with ⟨hp2', ht02', ht12', hq0', hq1', hq2', hd02', hd20', hd12', hd21', hs3', hns3',
                                      hp2lt, ht02lt, ht12lt, hq0lt, hq1lt, hq2lt, hd02lt, hd20lt, hd12lt, hd21lt, hs3lt, hns3lt⟩
    rw [hp0', hp1', hp2', ht01', ht02', ht12', hq0', hq1', hq2',
        hd01', hd10', hd02', hd20', hd12', hd21', hs3', hns3',
        hcFin _ hp0lt J hJlt, hcFin _ hp1lt J hJlt, hcFin _ hp2lt J hJlt,
        hcFin _ ht01lt J hJlt, hcFin _ ht02lt J hJlt, hcFin _ ht12lt J hJlt,
        hcFin _ hq0lt J hJlt, hcFin _ hq1lt J hJlt, hcFin _ hq2lt J hJlt,
        hcInf _ hd01lt J hJlt, hcInf _ hd10lt J hJlt, hcInf _ hd02lt J hJlt, hcInf _ hd20lt J hJlt,
        hcInf _ hd12lt J hJlt, hcInf _ hd21lt J hJlt, hcInf _ hs3lt J hJlt, hcInf _ hns3lt J hJlt,
        hlp _ _ _ _ hp0lt hp1lt ht01lt hd10lt I hIlt, hlp _ _ _ _ hp0lt hp1lt ht01lt hd10lt J hJlt,
        hlp _ _ _ _ hp2lt hq2lt hq1lt hd10lt I hIlt, hlp _ _ _ _ hp2lt hq2lt hq1lt hd10lt J hJlt,
        hlp _ _ _ _ ht02lt hq0lt ht12lt hd10lt I hIlt, hlp _ _ _ _ ht02lt hq0lt ht12lt hd10lt J hJlt,
        hlp _ _ _ _ hp0lt hp2lt ht02lt hd20lt I hIlt, hlp _ _ _ _ hp0lt hp2lt ht02lt hd20lt J hJlt,
        hlp _ _ _ _ hp1lt hq2lt hq0lt hd20lt I hIlt, hlp _ _ _ _ hp1lt hq2lt hq0lt hd20lt J hJlt,
        hlp _ _ _ _ ht01lt hq1lt ht12lt hd20lt I hIlt, hlp _ _ _ _ ht01lt hq1lt ht12lt hd20lt J hJlt,
        hlp _ _ _ _ hp1lt hp2lt ht12lt hd21lt I hIlt, hlp _ _ _ _ hp1lt hp2lt ht12lt hd21lt J hJlt,
        hlp _ _ _ _ hp0lt hq1lt hq0lt hd21lt I hIlt, hlp _ _ _ _ hp0lt hq1lt hq0lt hd21lt J hJlt,
        hlp _ _ _ _ ht01lt hq2lt ht02lt hd21lt I hIlt, hlp _ _ _ _ ht01lt hq2lt ht02lt hd21lt J hJlt,
        hlp _ _ _ _ hp0lt hq2lt ht12lt hs3lt I hIlt, hlp _ _ _ _ hp0lt hq2lt ht12lt hs3lt J hJlt,
        hlp _ _ _ _ hp1lt hq1lt ht02lt hs3lt I hIlt, hlp _ _ _ _ hp1lt hq1lt ht02lt hs3lt J hJlt,
        hlp _ _ _ _ hp2lt hq0lt ht01lt hs3lt I hIlt, hlp _ _ _ _ hp2lt hq0lt ht01lt hs3lt J hJlt]
    by_cases hBs3 : (mkRowAff r J).size = 3
    · rcases hB.2.1 (by omega) with ⟨jp0', jp0lt⟩
      rcases hB.2.2.1 (by omega) with ⟨jp1', _, jd01', _, jp1lt, _, jd01lt, _⟩
      rcases hB.2.2.2 (by omega) with ⟨jp2', _, _, _, _, _, jd02', _, _, _, js3', jns3',
                                        jp2lt, _, _, _, _, _, jd02lt, _, _, _, js3lt, jns3lt⟩
      simp only [hBs3, beq_self_eq_true, Bool.and_true, ↓reduceIte,
          jp0', jp1', jp2', jd01', jd02', js3', jns3',
          hLeq _ _ jd01lt hd01lt, hLeq _ _ jd01lt hd10lt, hLeq _ _ jd01lt hd02lt, hLeq _ _ jd01lt hd20lt,
          hLeq _ _ jd01lt hd12lt, hLeq _ _ jd01lt hd21lt, hLeq _ _ jd01lt hs3lt, hLeq _ _ jd01lt hns3lt,
          hLeq _ _ jd02lt hd01lt, hLeq _ _ jd02lt hd10lt, hLeq _ _ jd02lt hd02lt, hLeq _ _ jd02lt hd20lt,
          hLeq _ _ jd02lt hd12lt, hLeq _ _ jd02lt hd21lt, hLeq _ _ jd02lt hs3lt, hLeq _ _ jd02lt hns3lt,
          hLeq _ _ hs3lt js3lt, hLeq _ _ hs3lt jns3lt,
          hΦeq _ _ jp0lt hp0lt, hΦeq _ _ jp0lt hp1lt, hΦeq _ _ jp0lt ht01lt, hΦeq _ _ jp0lt hp2lt,
          hΦeq _ _ jp0lt hq2lt, hΦeq _ _ jp0lt hq1lt, hΦeq _ _ jp0lt ht02lt, hΦeq _ _ jp0lt hq0lt, hΦeq _ _ jp0lt ht12lt,
          hΦeq _ _ jp1lt hp0lt, hΦeq _ _ jp1lt hp1lt, hΦeq _ _ jp1lt ht01lt, hΦeq _ _ jp1lt hp2lt,
          hΦeq _ _ jp1lt hq2lt, hΦeq _ _ jp1lt hq1lt, hΦeq _ _ jp1lt ht02lt, hΦeq _ _ jp1lt hq0lt, hΦeq _ _ jp1lt ht12lt,
          hΦeq _ _ jp2lt hp0lt, hΦeq _ _ jp2lt hp1lt, hΦeq _ _ jp2lt ht01lt, hΦeq _ _ jp2lt hp2lt,
          hΦeq _ _ jp2lt hq2lt, hΦeq _ _ jp2lt hq1lt, hΦeq _ _ jp2lt ht02lt, hΦeq _ _ jp2lt hq0lt, hΦeq _ _ jp2lt ht12lt]
    · have hbf : ((mkRowAff r J).size == 3) = false := beq_false_of_ne hBs3
      simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | _ + 4 => rfl

/-! ## Section 4. Dimension Lift (`r ≤ 5` to `5`) & Universal Greedy Theorem (`∀ n : Nat`) -/

/-- Embedding `F_3^r ↪ F_3^5` (`r ≤ 5`) is literally the identity `f3AffMap 5 0 [1, 3, ..., 3^{r-1}]`! -/
def stdBasis : Nat → List Nat
  | 0 => []
  | k + 1 => stdBasis k ++ [3 ^ k]

theorem stdBasis_len (r : Nat) : (stdBasis r).length = r := by
  induction r with | zero => rfl | succ k ih => simp [stdBasis, ih]

theorem stdBasis_linComb (r m c : Nat) (hrm : r ≤ m) (hc : c < 3 ^ r) :
    f3LinComb m (stdBasis r) c = c := by
  induction r generalizing c with
  | zero => simp at hc; subst hc; rfl
  | succ k ih =>
    have hp : 3 ^ (k + 1) = 3 ^ k * 3 := Nat.pow_succ 3 k
    have hlt_k : ∀ v ∈ stdBasis k, v < 3 ^ m := by
      intro v hv
      -- Every element of stdBasis k is 3^j with j < k < m!
      have hgen : ∀ t u, u ∈ stdBasis t → u < 3 ^ t := by
        intro t
        induction t with
        | zero => intro u hu; cases hu
        | succ t' iht =>
          intro u hu
          cases List.mem_append.mp hu with
          | inl h =>
            have := iht u h
            have : 3 ^ t' < 3 ^ (t' + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t')
            omega
          | inr h =>
            simp at h; subst h
            exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t')
      have h1 := hgen k v hv
      have h2 : 3 ^ k ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpow_lt : 3 ^ k < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
    unfold stdBasis
    rw [f3LinComb_append m (stdBasis k) hlt_k (3 ^ k) c hpow_lt, stdBasis_len]
    rw [ih (c % 3 ^ k) (by omega) (Nat.mod_lt c (pow3_pos k))]
    -- f3Add m (c % 3^k) (f3Scale m (c / 3^k) (3^k)) = c!
    have hq : c / 3 ^ k < 3 := by rw [hp] at hc; exact Nat.div_lt_of_lt_mul hc
    have hr : c % 3 ^ k < 3 ^ k := Nat.mod_lt c (pow3_pos k)
    have hdiv := Nat.div_add_mod c (3 ^ k)
    -- Helper: f3Add m r (d * 3^k) = r + d * 3^k when r < 3^k and d < 3 and k < m!
    have hadd_digit : ∀ (j m' r0 d : Nat), j < m' → r0 < 3 ^ j → d < 3 →
        f3Add m' r0 (d * 3 ^ j) = r0 + d * 3 ^ j := by
      intro j
      induction j with
      | zero =>
        intro m' r0 d hm' hr0 hd
        have hr00 : r0 = 0 := by simp at hr0; omega
        subst hr00; simp only [Nat.pow_zero, Nat.mul_one, Nat.zero_add]
        have hdlt : d < 3 ^ m' := by
          have : 3 ≤ 3 ^ m' := by
            have h1 : 3 ^ 1 ≤ 3 ^ m' := Nat.pow_le_pow_right (by decide) (by omega)
            simpa using h1
          omega
        exact f3Zero_add m' d hdlt
      | succ j' ihj =>
        intro m' r0 d hm' hr0 hd
        cases m' with
        | zero => omega
        | succ m'' =>
          unfold f3Add
          have hpj : 3 ^ (j' + 1) = 3 * 3 ^ j' := by rw [Nat.pow_succ, Nat.mul_comm]
          have hmul : d * 3 ^ (j' + 1) = 3 * (d * 3 ^ j') := by
            rw [hpj, ← Nat.mul_assoc, Nat.mul_comm d 3, Nat.mul_assoc]
          rw [hmul, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.mul_div_right _ (by decide)]
          have hr' : r0 / 3 < 3 ^ j' := by omega
          rw [ihj m'' (r0 / 3) d (by omega) hr' hd]
          have := Nat.div_add_mod r0 3; omega
    have hscale_digit : f3Scale m (c / 3 ^ k) (3 ^ k) = (c / 3 ^ k) * 3 ^ k := by
      -- For d = 0 -> 0; d = 1 -> 3^k; d = 2 -> f3Neg m (3^k) = 2 * 3^k!
      have hneg_pow : ∀ (j m' : Nat), j < m' → f3Neg m' (3 ^ j) = 2 * 3 ^ j := by
        intro j
        induction j with
        | zero =>
          intro m' hm'; cases m' with | zero => omega | succ m'' =>
            simp [f3Neg, f3Neg_zero]
        | succ j' ihj =>
          intro m' hm'; cases m' with | zero => omega | succ m'' =>
            have hpj : 3 ^ (j' + 1) = 3 * 3 ^ j' := by rw [Nat.pow_succ, Nat.mul_comm]
            unfold f3Neg
            rw [hpj, Nat.mul_mod_right, Nat.mul_div_right _ (by decide), ihj m'' (by omega)]
            omega
      unfold f3Scale
      generalize c / 3 ^ k = d at hq ⊢
      match d with
      | 0 => simp
      | 1 => simp
      | 2 => exact hneg_pow k m (by omega)
      | _ + 3 => omega
    rw [hscale_digit, hadd_digit k m (c % 3 ^ k) (c / 3 ^ k) (by omega) hr hq]
    rw [Nat.mul_comm (3 ^ k) (c / 3 ^ k)] at hdiv
    omega

theorem stdBasis_indep (r m : Nat) (hrm : r ≤ m) : F3Indep m (stdBasis r) := by
  refine ⟨fun v hv => ?_, fun c1 c2 h1 h2 heq => ?_⟩
  · have hgen : ∀ t u, u ∈ stdBasis t → u < 3 ^ t := by
      intro t; induction t with
      | zero => intro u hu; cases hu
      | succ t' iht =>
        intro u hu
        cases List.mem_append.mp hu with
        | inl h => have := iht u h; have : 3 ^ t' < 3 ^ (t' + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t'); omega
        | inr h => simp at h; subst h; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t')
    have h1 := hgen r v hv
    have h2 : 3 ^ r ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hrm
    omega
  · rw [stdBasis_len] at h1 h2
    rw [stdBasis_linComb r m c1 hrm h1, stdBasis_linComb r m c2 hrm h2] at heq
    exact heq

private theorem map_eq_self {α : Type} {f : α → α} {L : List α} (h : ∀ x ∈ L, f x = x) :
    L.map f = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, h x (List.Mem.head xs), ih (fun y hy => h y (List.Mem.tail x hy))]

theorem muPG3_lift5 {r : Nat} (hr : r ≤ 5) (U : List Nat) (hU : ∀ x ∈ U, x < 3 ^ r) :
    muPG3 r U = muPG3 5 U := by
  have hmap : U.map (f3AffMap 5 0 (stdBasis r)) = U :=
    map_eq_self (fun x hx => by
      unfold f3AffMap
      rw [stdBasis_linComb r 5 x hr (hU x hx)]
      exact f3Zero_add 5 x (Nat.lt_of_lt_of_le (hU x hx) (Nat.pow_le_pow_right (by decide) hr)))
  have hp := muPG3_pullback (n := 5) (p0 := 0) (B := stdBasis r) (pow3_pos 5) (stdBasis_indep r 5 hr) U
    (by rw [stdBasis_len]; exact hU)
  rw [hmap, stdBasis_len] at hp
  exact hp.symm

theorem pg3Closed_lift5 {r : Nat} (hr : r ≤ 5) (I J : List Nat)
    (hI : ∀ x ∈ I, x < 3 ^ r) (hJ : ∀ x ∈ J, x < 3 ^ r) :
    pg3Closed r I J = pg3Closed 5 I J := by
  have hmapI : I.map (f3AffMap 5 0 (stdBasis r)) = I :=
    map_eq_self (fun x hx => by
      unfold f3AffMap; rw [stdBasis_linComb r 5 x hr (hI x hx)]
      exact f3Zero_add 5 x (Nat.lt_of_lt_of_le (hI x hx) (Nat.pow_le_pow_right (by decide) hr)))
  have hmapJ : J.map (f3AffMap 5 0 (stdBasis r)) = J :=
    map_eq_self (fun x hx => by
      unfold f3AffMap; rw [stdBasis_linComb r 5 x hr (hJ x hx)]
      exact f3Zero_add 5 x (Nat.lt_of_lt_of_le (hJ x hx) (Nat.pow_le_pow_right (by decide) hr)))
  have hp := pg3Closed_pullback (n := 5) (p0 := 0) (B := stdBasis r) (pow3_pos 5) (stdBasis_indep r 5 hr) I J
    (by rw [stdBasis_len]; exact hI) (by rw [stdBasis_len]; exact hJ)
  rw [hmapI, hmapJ, stdBasis_len] at hp
  exact hp.symm

/-! ### Greedy Basis Step Lemma & Master All-Dimension Entry Theorem -/

/-- Decidable search for `c < m` with `f3LinComb n B c = w`. -/
def findCoord (n : Nat) (B : List Nat) (w : Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 => if f3LinComb n B m == w then some m else findCoord n B w m

theorem findCoord_some {n : Nat} {B : List Nat} {w m c : Nat} (h : findCoord n B w m = some c) :
    c < m ∧ f3LinComb n B c = w := by
  induction m with
  | zero => simp [findCoord] at h
  | succ k ih =>
    unfold findCoord at h
    by_cases he : f3LinComb n B k = w
    · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.lt_succ_self k, he⟩
    · have hbf : (f3LinComb n B k == w) = false := beq_false_of_ne he
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hlt, hval⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hval⟩

theorem findCoord_none {n : Nat} {B : List Nat} {w m : Nat} (h : findCoord n B w m = none) :
    ∀ c, c < m → f3LinComb n B c ≠ w := by
  induction m with
  | zero => intro c hc; omega
  | succ k ih =>
    unfold findCoord at h
    by_cases he : f3LinComb n B k = w
    · simp only [he, beq_self_eq_true, ↓reduceIte] at h; cases h
    · have hbf : (f3LinComb n B k == w) = false := beq_false_of_ne he
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      intro c hc
      by_cases hck : c = k
      · subst hck; exact he
      · exact ih h c (by omega)

/-- One constructive greedy basis step: for ANY point `x < 3^n` and ANY independent basis `B`,
    either `x = Φ(c)` for some `c < 3^|B|`, or extending `B' = B ++ [x - p0]` gives `x = Φ'(3^|B|)`! -/
theorem greedy_step {n p0 : Nat} {B : List Nat} (_hp0 : p0 < 3 ^ n) (hI : F3Indep n B)
    {x : Nat} (hx : x < 3 ^ n) :
    ∃ (B' : List Nat) (c : Nat),
      F3Indep n B' ∧
      (B' = B ∧ c < 3 ^ B.length ∨ B' = B ++ [f3Sub n x p0] ∧ c = 3 ^ B.length) ∧
      f3AffMap n p0 B' c = x ∧
      (∀ c0, c0 < 3 ^ B.length → f3AffMap n p0 B' c0 = f3AffMap n p0 B c0) := by
  let w := f3Sub n x p0
  have hw : w < 3 ^ n := f3Sub_lt n x p0
  have hadd_w : f3Add n p0 w = x := by
    dsimp only [w]; unfold f3Sub
    rw [f3Add_comm n x (f3Neg n p0), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n x hx]
  cases hf : findCoord n B w (3 ^ B.length) with
  | some c =>
    rcases findCoord_some hf with ⟨hlt, hval⟩
    refine ⟨B, c, hI, Or.inl ⟨rfl, hlt⟩, ?_, fun _ _ => rfl⟩
    unfold f3AffMap; rw [hval]; exact hadd_w
  | none =>
    have hnot := findCoord_none hf
    refine ⟨B ++ [w], 3 ^ B.length, f3Indep_extend hI hw hnot, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · unfold f3AffMap; rw [f3LinComb_append_pow n B hI.1 w hw]; exact hadd_w
    · intro c0 hc0; unfold f3AffMap; rw [f3LinComb_append_lt n B hI.1 w c0 hw hc0]

/-- Line-free well-formedness predicate for a list of size `≤ 3` in `[0, 3^n)`. -/
def isLineFreeSmall (n : Nat) : List Nat → Prop
  | [] => True
  | [a] => a < 3 ^ n
  | [a, b] => a < 3 ^ n ∧ b < 3 ^ n ∧ a ≠ b
  | [a, b, c] => a < 3 ^ n ∧ b < 3 ^ n ∧ c < 3 ^ n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f3Third n a b ≠ c
  | _ => False

private theorem mem_greedyCands_iff (r c r' : Nat) :
    (c, r') ∈ greedyCands r ↔ (c < 3 ^ r ∧ r' = r) ∨ (c = 3 ^ r ∧ r' = r + 1) := by
  unfold greedyCands
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨hlt, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨c, hlt, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Extract `pg3Closed 5 I' J' = 2 * muPG3 5 (I' ++ J')` for ANY greedy `(I', J')` from the 14 kernel theorems! -/
private theorem greedy_small_spec :
    (∀ I' J', (I' = [] ∧ (J' = [] ∨ J' = [0] ∨ J' = [0, 1] ∨ J' = [0, 1, 3])) →
      pg3Closed 5 I' J' = 2 * muPG3 5 (I' ++ J')) ∧
    (∀ a r1, (a, r1) ∈ greedyCands 0 →
      pg3Closed 5 [0] [a] = 2 * muPG3 5 ([0] ++ [a]) ∧
      ∀ b r2, (b, r2) ∈ greedyCands r1 → b ≠ a →
        pg3Closed 5 [0] [a, b] = 2 * muPG3 5 ([0] ++ [a, b]) ∧
        ∀ c r3, (c, r3) ∈ greedyCands r2 → c ≠ a → c ≠ b → c ≠ f3Third 5 a b →
          pg3Closed 5 [0] [a, b, c] = 2 * muPG3 5 ([0] ++ [a, b, c])) ∧
    (∀ a r1, (a, r1) ∈ greedyCands 1 →
      ∀ b r2, (b, r2) ∈ greedyCands r1 → b ≠ a →
        pg3Closed 5 [0, 1] [a, b] = 2 * muPG3 5 ([0, 1] ++ [a, b]) ∧
        ∀ c r3, (c, r3) ∈ greedyCands r2 → c ≠ a → c ≠ b → c ≠ f3Third 5 a b →
          pg3Closed 5 [0, 1] [a, b, c] = 2 * muPG3 5 ([0, 1] ++ [a, b, c])) := by
  have h := greedyCheckSmall_true
  unfold greedyCheckSmall at h
  simp only [Bool.and_eq_true, List.all_eq_true, checkPair5, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h1⟩, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro I' J' ⟨rfl, rfl | rfl | rfl | rfl⟩ <;> assumption
  · intro a r1 ha
    have ha' := h1 (a, r1) ha
    refine ⟨ha'.1, fun b r2 hb hba => ?_⟩
    have hb' := ha'.2 (b, r2) hb
    simp only [hba, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb'
    refine ⟨hb'.1, fun c r3 hc hca hcb hct => ?_⟩
    have hc' := hb'.2 (c, r3) hc
    rw [beq_false_of_ne hca, beq_false_of_ne hcb, beq_false_of_ne hct] at hc'
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc'
    exact hc'
  · intro a r1 ha b r2 hb hba
    have hb' := h2 (a, r1) ha (b, r2) hb
    simp only [hba, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb'
    refine ⟨hb'.1, fun c r3 hc hca hcb hct => ?_⟩
    have hc' := hb'.2 (c, r3) hc
    rw [beq_false_of_ne hca, beq_false_of_ne hcb, beq_false_of_ne hct] at hc'
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc'
    exact hc'

private theorem greedy_tri_spec (a r1 : Nat) (ha : (a, r1) ∈ greedyCands 2)
    (b r2 : Nat) (hb : (b, r2) ∈ greedyCands r1) (hba : b ≠ a)
    (c r3 : Nat) (hc : (c, r3) ∈ greedyCands r2) (hca : c ≠ a) (hcb : c ≠ b) (hct : c ≠ f3Third 5 a b) :
    pg3Closed 5 [0, 1, 3] [a, b, c] = 2 * muPG3 5 ([0, 1, 3] ++ [a, b, c]) := by
  have ha' := (mem_greedyCands_iff 2 a r1).mp ha
  have hfrom : ∀ h : greedyCheckTriForA a = true, r1 = (if a == 9 then 3 else 2) →
      pg3Closed 5 [0, 1, 3] [a, b, c] = 2 * muPG3 5 ([0, 1, 3] ++ [a, b, c]) := by
    intro h hr1
    unfold greedyCheckTriForA at h
    rw [← hr1] at h
    simp only [List.all_eq_true] at h
    have hb' := h (b, r2) hb
    rw [beq_false_of_ne hba] at hb'; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hb'
    have hc' := hb' (c, r3) hc
    rw [beq_false_of_ne hca, beq_false_of_ne hcb, beq_false_of_ne hct] at hc'
    simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, checkPair5, decide_eq_true_eq, beq_iff_eq] at hc'
    exact hc'
  cases ha' with
  | inl hlt =>
    rcases hlt with ⟨ha9, rfl⟩
    match a with
    | 0 => exact hfrom greedyCheckTriA0_true rfl
    | 1 => exact hfrom greedyCheckTriA1_true rfl
    | 2 => exact hfrom greedyCheckTriA2_true rfl
    | 3 => exact hfrom greedyCheckTriA3_true rfl
    | 4 => exact hfrom greedyCheckTriA4_true rfl
    | 5 => exact hfrom greedyCheckTriA5_true rfl
    | 6 => exact hfrom greedyCheckTriA6_true rfl
    | 7 => exact hfrom greedyCheckTriA7_true rfl
    | 8 => exact hfrom greedyCheckTriA8_true rfl
    | _ + 9 => omega
  | inr heq =>
    rcases heq with ⟨rfl, rfl⟩
    have hb' := (mem_greedyCands_iff 3 b r2).mp hb
    have hchunk : ∀ (bs : List (Nat × Nat)), greedyCheckTriA9Chunk bs = true → (b, r2) ∈ bs →
        pg3Closed 5 [0, 1, 3] [9, b, c] = 2 * muPG3 5 ([0, 1, 3] ++ [9, b, c]) := by
      intro bs hck hmem
      unfold greedyCheckTriA9Chunk at hck
      simp only [List.all_eq_true] at hck
      have h1 := hck (b, r2) hmem
      rw [beq_false_of_ne hba] at h1; simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 (c, r3) hc
      rw [beq_false_of_ne hca, beq_false_of_ne hcb, beq_false_of_ne hct] at h2
      simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, checkPair5, decide_eq_true_eq, beq_iff_eq] at h2
      exact h2
    cases hb' with
    | inl hb27 =>
      rcases hb27 with ⟨hlt27, rfl⟩
      by_cases hb9 : b < 9
      · exact hchunk _ greedyCheckTriA9_0_true (List.mem_map.mpr ⟨b, List.mem_range.mpr hb9, rfl⟩)
      · by_cases hb18 : b < 18
        · exact hchunk _ greedyCheckTriA9_1_true (List.mem_map.mpr ⟨b - 9, List.mem_range.mpr (by omega), by ext <;> omega⟩)
        · exact hchunk _ greedyCheckTriA9_2_true (List.mem_map.mpr ⟨b - 18, List.mem_range.mpr (by omega), by ext <;> omega⟩)
    | inr hb27 =>
      rcases hb27 with ⟨rfl, rfl⟩
      exact hchunk _ greedyCheckTriA9_3_true (List.Mem.head _)

/-- **MASTER ALL-DIMENSION ENTRY THEOREM (`∀ n : Nat`)**:
    For EVERY dimension `n : Nat` and EVERY line-free `I, J` in `[0, 3^n)` with `|I| ≤ |J| ≤ 3`,
      `pg3Closed n I J = 2 * muPG3 n (I ++ J)`! -/
theorem pg3Closed_eq_muPG3_all_n (n : Nat) (I J : List Nat)
    (hI : isLineFreeSmall n I) (hJ : isLineFreeSmall n J) (hle : I.length ≤ J.length) :
    pg3Closed n I J = 2 * muPG3 n (I ++ J) := by
  -- Helper: pull back J (length 1, 2, or 3) starting from an already-built basis `(p0, B0)` for `I`!
  have hStepJ : ∀ (p0 : Nat) (B0 : List Nat) (I' : List Nat),
      p0 < 3 ^ n → F3Indep n B0 → B0.length ≤ 2 →
      (∀ x ∈ I', x < 3 ^ B0.length) → I'.map (f3AffMap n p0 B0) = I →
      (∀ (B : List Nat) (J' : List Nat),
        F3Indep n B → B.length ≤ 5 →
        (∀ x ∈ I', x < 3 ^ B.length) → (∀ x ∈ J', x < 3 ^ B.length) →
        I'.map (f3AffMap n p0 B) = I → J'.map (f3AffMap n p0 B) = J →
        pg3Closed 5 I' J' = 2 * muPG3 5 (I' ++ J') →
        pg3Closed n I J = 2 * muPG3 n (I ++ J)) := by
    intro p0 B0 I' hp0 _ _ _ _ B J' hIB hB5 hI'lt hJ'lt hImap hJmap h5eq
    rw [← hImap, ← hJmap, pg3Closed_pullback hp0 hIB I' J' hI'lt hJ'lt,
        ← List.map_append, muPG3_pullback hp0 hIB (I' ++ J') (fun x hx => by
          cases List.mem_append.mp hx with
          | inl h => exact hI'lt x h
          | inr h => exact hJ'lt x h)]
    rw [pg3Closed_lift5 hB5 I' J' hI'lt hJ'lt, muPG3_lift5 hB5 (I' ++ J') (fun x hx => by
          cases List.mem_append.mp hx with
          | inl h => exact hI'lt x h
          | inr h => exact hJ'lt x h)]
    exact h5eq
  -- Helper: feed J (1, 2, or 3 pts) into greedy_step starting from (p0, B0)!
  have hFeedJ : ∀ (p0 : Nat) (B0 : List Nat) (I' : List Nat),
      p0 < 3 ^ n → F3Indep n B0 → B0.length ≤ 2 →
      (∀ x ∈ I', x < 3 ^ B0.length) → I'.map (f3AffMap n p0 B0) = I →
      (∀ a r1, (a, r1) ∈ greedyCands B0.length →
        (J.length = 1 → pg3Closed 5 I' [a] = 2 * muPG3 5 (I' ++ [a])) ∧
        ∀ b r2, (b, r2) ∈ greedyCands r1 → b ≠ a →
          (J.length = 2 → pg3Closed 5 I' [a, b] = 2 * muPG3 5 (I' ++ [a, b])) ∧
          ∀ c r3, (c, r3) ∈ greedyCands r2 → c ≠ a → c ≠ b → c ≠ f3Third 5 a b →
            (J.length = 3 → pg3Closed 5 I' [a, b, c] = 2 * muPG3 5 (I' ++ [a, b, c]))) →
      J.length ≥ 1 →
      pg3Closed n I J = 2 * muPG3 n (I ++ J) := by
    intro p0 B0 I' hp0 hI0 hB0 hI'lt hImap hSpec hJge1
    have hpow_le : ∀ {a b : Nat}, a ≤ b → 3 ^ a ≤ 3 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
    have hstep_len : ∀ {B B' : List Nat} {w c : Nat},
        (B' = B ∧ c < 3 ^ B.length ∨ B' = B ++ [w] ∧ c = 3 ^ B.length) →
        (c, B'.length) ∈ greedyCands B.length ∧ B.length ≤ B'.length ∧ B'.length ≤ B.length + 1 ∧ c < 3 ^ B'.length := by
      intro B B' w c hor
      cases hor with
      | inl h =>
        rcases h with ⟨hBeq, hlt⟩
        rw [hBeq]
        exact ⟨(mem_greedyCands_iff B.length c B.length).mpr (Or.inl ⟨hlt, rfl⟩), Nat.le_refl _, Nat.le_succ _, hlt⟩
      | inr h =>
        rcases h with ⟨hBeq, hceq⟩
        rw [hBeq, hceq]
        have hl : (B ++ [w]).length = B.length + 1 := by simp
        rw [hl]
        exact ⟨(mem_greedyCands_iff B.length (3 ^ B.length) (B.length + 1)).mpr (Or.inr ⟨rfl, rfl⟩),
               Nat.le_succ _, Nat.le_refl _, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)⟩
    match J with
    | [] => simp at hJge1
    | [x0] =>
      rcases greedy_step hp0 hI0 hJ with ⟨B1, c0, hI1, hdisj1, hfx0, hpres1⟩
      rcases hstep_len hdisj1 with ⟨hgc1, hle1, hup1, hc0lt⟩
      have hImap1 : I'.map (f3AffMap n p0 B1) = I := by
        rw [← hImap]; exact List.map_congr_left (fun x hx => hpres1 x (hI'lt x hx))
      exact hStepJ p0 B0 I' hp0 hI0 hB0 hI'lt hImap B1 [c0] hI1 (by omega)
        (fun x hx => Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le hle1))
        (fun x hx => by simp at hx; subst hx; exact hc0lt)
        hImap1 (by simp [hfx0]) ((hSpec c0 B1.length hgc1).1 rfl)
    | [x0, x1] =>
      rcases hJ with ⟨hx0, hx1, hne01⟩
      rcases greedy_step hp0 hI0 hx0 with ⟨B1, c0, hI1, hdisj1, hfx0, hpres1⟩
      rcases hstep_len hdisj1 with ⟨hgc1, hle1, hup1, hc0lt⟩
      rcases greedy_step hp0 hI1 hx1 with ⟨B2, c1, hI2, hdisj2, hfx1, hpres2⟩
      rcases hstep_len hdisj2 with ⟨hgc2, hle2, hup2, hc1lt⟩
      have hfx0' : f3AffMap n p0 B2 c0 = x0 := by rw [hpres2 c0 hc0lt, hfx0]
      have hc10 : c1 ≠ c0 := fun heq => hne01 (by rw [← hfx0', ← hfx1, heq])
      have hImap2 : I'.map (f3AffMap n p0 B2) = I := by
        rw [← hImap]
        refine List.map_congr_left (fun x hx => ?_)
        rw [hpres2 x (Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le hle1)), hpres1 x (hI'lt x hx)]
      exact hStepJ p0 B0 I' hp0 hI0 hB0 hI'lt hImap B2 [c0, c1] hI2 (by omega)
        (fun x hx => Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le (Nat.le_trans hle1 hle2)))
        (fun x hx => by simp at hx; cases hx with | inl h => subst h; exact Nat.lt_of_lt_of_le hc0lt (hpow_le hle2) | inr h => subst h; exact hc1lt)
        hImap2 (by simp [hfx0', hfx1]) (((hSpec c0 B1.length hgc1).2 c1 B2.length hgc2 hc10).1 rfl)
    | [x0, x1, x2] =>
      rcases hJ with ⟨hx0, hx1, hx2, hne01, hne02, hne12, hnl⟩
      rcases greedy_step hp0 hI0 hx0 with ⟨B1, c0, hI1, hdisj1, hfx0, hpres1⟩
      rcases hstep_len hdisj1 with ⟨hgc1, hle1, hup1, hc0lt⟩
      rcases greedy_step hp0 hI1 hx1 with ⟨B2, c1, hI2, hdisj2, hfx1, hpres2⟩
      rcases hstep_len hdisj2 with ⟨hgc2, hle2, hup2, hc1lt⟩
      rcases greedy_step hp0 hI2 hx2 with ⟨B3, c2, hI3, hdisj3, hfx2, hpres3⟩
      rcases hstep_len hdisj3 with ⟨hgc3, hle3, hup3, hc2lt⟩
      have hc0lt2 : c0 < 3 ^ B2.length := Nat.lt_of_lt_of_le hc0lt (hpow_le hle2)
      have hc0lt3 : c0 < 3 ^ B3.length := Nat.lt_of_lt_of_le hc0lt2 (hpow_le hle3)
      have hc1lt3 : c1 < 3 ^ B3.length := Nat.lt_of_lt_of_le hc1lt (hpow_le hle3)
      have hfx0' : f3AffMap n p0 B3 c0 = x0 := by rw [hpres3 c0 hc0lt2, hpres2 c0 hc0lt, hfx0]
      have hfx1' : f3AffMap n p0 B3 c1 = x1 := by rw [hpres3 c1 hc1lt, hfx1]
      have hc10 : c1 ≠ c0 := fun heq => hne01 (by rw [← hfx0', ← hfx1', heq])
      have hc20 : c2 ≠ c0 := fun heq => hne02 (by rw [← hfx0', ← hfx2, heq])
      have hc21 : c2 ≠ c1 := fun heq => hne12 (by rw [← hfx1', ← hfx2, heq])
      have hc2t : c2 ≠ f3Third 5 c0 c1 := by
        intro heq
        have ht : f3Third 5 c0 c1 = f3Third B3.length c0 c1 :=
          (f3Third_eq_of_lt (by omega) hc0lt3 hc1lt3).symm
        rw [ht] at heq
        have h3 := f3AffMap_third n p0 B3 hp0 hI3.1 c0 c1
        rw [hfx0', hfx1', ← heq, hfx2] at h3
        exact hnl h3
      have hImap3 : I'.map (f3AffMap n p0 B3) = I := by
        rw [← hImap]
        refine List.map_congr_left (fun x hx => ?_)
        rw [hpres3 x (Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le (Nat.le_trans hle1 hle2))),
            hpres2 x (Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le hle1)), hpres1 x (hI'lt x hx)]
      exact hStepJ p0 B0 I' hp0 hI0 hB0 hI'lt hImap B3 [c0, c1, c2] hI3 (by omega)
        (fun x hx => Nat.lt_of_lt_of_le (hI'lt x hx) (hpow_le (Nat.le_trans hle1 (Nat.le_trans hle2 hle3))))
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> assumption)
        hImap3 (by simp [hfx0', hfx1', hfx2])
        ((((hSpec c0 B1.length hgc1).2 c1 B2.length hgc2 hc10).2 c2 B3.length hgc3 hc20 hc21 hc2t) rfl)
    | _::_::_::_::_ => exact False.elim hJ
  -- Now dispatch on the 4 cases of `I` (`|I| = 0, 1, 2, 3`)!
  match I with
  | [] =>
    match J with
    | [] => rfl
    | [x0] =>
      have hp := hStepJ x0 [] [] hJ (f3Indep_nil n) (by decide) (fun _ h => by cases h) rfl
        [] [0] (f3Indep_nil n) (by decide) (fun _ h => by cases h) (fun x hx => by simp at hx; subst hx; decide)
        rfl (by simp [f3AffMap_zero n x0 [] hJ]) (greedy_small_spec.1 [] [0] ⟨rfl, Or.inr (Or.inl rfl)⟩)
      exact hp
    | [x0, x1] =>
      rcases hJ with ⟨hx0, hx1, hne01⟩
      have hI1 : F3Indep n [f3Sub n x1 x0] :=
        f3Indep_extend (f3Indep_nil n) (f3Sub_lt n x1 x0) (fun c hc => by
          simp at hc; subst hc; simp only [f3LinComb]
          intro h; exact hne01 ((f3Sub_eq_zero_iff hx1 hx0).mp h.symm).symm)
      have hfx1 : f3AffMap n x0 [f3Sub n x1 x0] 1 = x1 := by
        unfold f3AffMap
        have hlc : f3LinComb n [f3Sub n x1 x0] 1 = f3Sub n x1 x0 :=
          f3LinComb_append_pow n [] (fun _ h => by cases h) (f3Sub n x1 x0) (f3Sub_lt n x1 x0)
        rw [hlc]
        unfold f3Sub; rw [f3Add_comm n x1 (f3Neg n x0), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n x1 hx1]
      exact hStepJ x0 [] [] hx0 (f3Indep_nil n) (by simp) (fun _ h => by cases h) rfl
        [f3Sub n x1 x0] [0, 1] hI1 (by simp) (fun _ h => by cases h)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp)
        rfl (by simp [f3AffMap_zero n x0 _ hx0, hfx1])
        (greedy_small_spec.1 [] [0, 1] ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)
    | [x0, x1, x2] =>
      rcases hJ with ⟨hx0, hx1, hx2, hne01, hne02, hne12, hnl⟩
      let w1 := f3Sub n x1 x0; let w2 := f3Sub n x2 x0
      have hI1 : F3Indep n [w1] :=
        f3Indep_extend (f3Indep_nil n) (f3Sub_lt n x1 x0) (fun c hc => by
          simp at hc; subst hc; simp only [f3LinComb]
          intro h; exact hne01 ((f3Sub_eq_zero_iff hx1 hx0).mp h.symm).symm)
      have hnot2 : ∀ c, c < 3 ^ [w1].length → f3LinComb n [w1] c ≠ w2 := by
        intro c hc heq
        simp at hc
        match c with
        | 0 =>
          rw [f3LinComb_zero] at heq
          exact hne02 ((f3Sub_eq_zero_iff hx2 hx0).mp heq.symm).symm
        | 1 =>
          have hl1 : f3LinComb n [w1] 1 = w1 :=
            f3LinComb_append_pow n [] (fun _ h => by cases h) w1 (f3Sub_lt n x1 x0)
          rw [hl1] at heq
          have hsub := (f3Sub_eq_iff_add hx0 hx1 hx0 hx2).mp heq
          rw [f3Add_comm n x0 x2] at hsub
          exact hne12 (f3Add_cancel_right hx1 hx2 hsub)
        | 2 =>
          have hl2 : f3LinComb n [w1] 2 = f3Neg n w1 := by
            simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n w1)]
          rw [hl2] at heq
          have hnw1 : f3Neg n w1 = f3Sub n x0 x1 := f3Neg_sub n x1 x0 hx0
          rw [hnw1] at heq
          have hadd := (f3Sub_eq_iff_add hx1 hx0 hx0 hx2).mp heq
          rw [f3Add_self_eq_neg] at hadd
          have hsum0 : f3Add n (f3Add n x0 x1) x2 = 0 := by
            rw [f3Add_assoc, ← hadd, f3Add_neg_self]
          exact hnl ((f3Third_eq_iff hx0 hx1 hx2).mpr hsum0)
        | _ + 3 => omega
      have hI2 : F3Indep n [w1, w2] := f3Indep_extend hI1 (f3Sub_lt n x2 x0) hnot2
      have hfx1 : f3AffMap n x0 [w1, w2] 1 = x1 := by
        unfold f3AffMap
        have hlc : f3LinComb n [w1, w2] 1 = f3LinComb n [w1] 1 :=
          f3LinComb_append_lt n [w1] hI1.1 w2 1 (f3Sub_lt n x2 x0) (by simp)
        have hl1 : f3LinComb n [w1] 1 = w1 :=
          f3LinComb_append_pow n [] (fun _ h => by cases h) w1 (f3Sub_lt n x1 x0)
        rw [hlc, hl1]
        dsimp only [w1]; unfold f3Sub
        rw [f3Add_comm n x1 (f3Neg n x0), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n x1 hx1]
      have hfx2 : f3AffMap n x0 [w1, w2] 3 = x2 := by
        unfold f3AffMap
        have hlc : f3LinComb n [w1, w2] 3 = w2 :=
          f3LinComb_append_pow n [w1] hI1.1 w2 (f3Sub_lt n x2 x0)
        rw [hlc]
        dsimp only [w2]; unfold f3Sub
        rw [f3Add_comm n x2 (f3Neg n x0), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n x2 hx2]
      exact hStepJ x0 [] [] hx0 (f3Indep_nil n) (by simp) (fun _ h => by cases h) rfl
        [w1, w2] [0, 1, 3] hI2 (by simp) (fun _ h => by cases h)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
        rfl (by simp [f3AffMap_zero n x0 _ hx0, hfx1, hfx2])
        (greedy_small_spec.1 [] [0, 1, 3] ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
    | _::_::_::_::_ => exact False.elim hJ
  | [a] =>
    refine hFeedJ a [] [0] hI (f3Indep_nil n) (by simp)
      (fun x hx => by simp at hx; subst hx; simp)
      (by simp [f3AffMap_zero n a [] hI]) ?_ (by simp at hle; omega)
    intro x r1 hx
    have hs := greedy_small_spec.2.1 x r1 hx
    exact ⟨fun _ => hs.1, fun y r2 hy hyx =>
      ⟨fun _ => (hs.2 y r2 hy hyx).1, fun z r3 hz hzx hzy hzt _ => (hs.2 y r2 hy hyx).2 z r3 hz hzx hzy hzt⟩⟩
  | [a, b] =>
    rcases hI with ⟨ha, hb, hab⟩
    let w1 := f3Sub n b a
    have hI1 : F3Indep n [w1] :=
      f3Indep_extend (f3Indep_nil n) (f3Sub_lt n b a) (fun c hc => by
        simp at hc; subst hc; simp only [f3LinComb]
        intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h.symm).symm)
    have hfb : f3AffMap n a [w1] 1 = b := by
      unfold f3AffMap
      have hlc : f3LinComb n [w1] 1 = w1 :=
        f3LinComb_append_pow n [] (fun _ h => by cases h) w1 (f3Sub_lt n b a)
      rw [hlc]
      dsimp only [w1]; unfold f3Sub
      rw [f3Add_comm n b (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n b hb]
    refine hFeedJ a [w1] [0, 1] ha hI1 (by simp)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp)
      (by simp [f3AffMap_zero n a [w1] ha, hfb]) ?_ (by simp at hle; omega)
    intro x r1 hx
    exact ⟨fun h1 => by simp at hle; omega, fun y r2 hy hyx =>
      let hs := greedy_small_spec.2.2 x r1 hx y r2 hy hyx
      ⟨fun _ => hs.1, fun z r3 hz hzx hzy hzt _ => hs.2 z r3 hz hzx hzy hzt⟩⟩
  | [a, b, c] =>
    rcases hI with ⟨ha, hb, hc, hab, hac, hbc, hnl⟩
    let w1 := f3Sub n b a; let w2 := f3Sub n c a
    have hI1 : F3Indep n [w1] :=
      f3Indep_extend (f3Indep_nil n) (f3Sub_lt n b a) (fun k hk => by
        simp at hk; subst hk; simp only [f3LinComb]
        intro h; exact hab ((f3Sub_eq_zero_iff hb ha).mp h.symm).symm)
    have hnot2 : ∀ k, k < 3 ^ [w1].length → f3LinComb n [w1] k ≠ w2 := by
      intro k hk heq
      simp at hk
      match k with
      | 0 => rw [f3LinComb_zero] at heq; exact hac ((f3Sub_eq_zero_iff hc ha).mp heq.symm).symm
      | 1 =>
        have hl1 : f3LinComb n [w1] 1 = w1 := f3LinComb_append_pow n [] (fun _ h => by cases h) w1 (f3Sub_lt n b a)
        rw [hl1] at heq
        have hsub := (f3Sub_eq_iff_add ha hb ha hc).mp heq
        rw [f3Add_comm n a c] at hsub
        exact hbc (f3Add_cancel_right hb hc hsub)
      | 2 =>
        have hl2 : f3LinComb n [w1] 2 = f3Neg n w1 := by simp [f3LinComb, f3Scale, f3Add_zero n _ (f3Neg_lt n w1)]
        rw [hl2, f3Neg_sub n b a ha] at heq
        have hadd := (f3Sub_eq_iff_add hb ha ha hc).mp heq
        rw [f3Add_self_eq_neg] at hadd
        have hsum0 : f3Add n (f3Add n a b) c = 0 := by rw [f3Add_assoc, ← hadd, f3Add_neg_self]
        exact hnl ((f3Third_eq_iff ha hb hc).mpr hsum0)
      | _ + 3 => omega
    have hI2 : F3Indep n [w1, w2] := f3Indep_extend hI1 (f3Sub_lt n c a) hnot2
    have hfb : f3AffMap n a [w1, w2] 1 = b := by
      unfold f3AffMap
      have hlc : f3LinComb n [w1, w2] 1 = f3LinComb n [w1] 1 :=
        f3LinComb_append_lt n [w1] hI1.1 w2 1 (f3Sub_lt n c a) (by simp)
      have hl1 : f3LinComb n [w1] 1 = w1 :=
        f3LinComb_append_pow n [] (fun _ h => by cases h) w1 (f3Sub_lt n b a)
      rw [hlc, hl1]
      dsimp only [w1]; unfold f3Sub
      rw [f3Add_comm n b (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n b hb]
    have hfc : f3AffMap n a [w1, w2] 3 = c := by
      unfold f3AffMap
      have hlc : f3LinComb n [w1, w2] 3 = w2 :=
        f3LinComb_append_pow n [w1] hI1.1 w2 (f3Sub_lt n c a)
      rw [hlc]
      dsimp only [w2]; unfold f3Sub
      rw [f3Add_comm n c (f3Neg n a), ← f3Add_assoc, f3Add_neg_self, f3Zero_add n c hc]
    refine hFeedJ a [w1, w2] [0, 1, 3] ha hI2 (by simp)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> simp)
      (by simp [f3AffMap_zero n a [w1, w2] ha, hfb, hfc]) ?_ (by simp at hle; omega)
    intro x r1 hx
    exact ⟨fun h1 => by simp at hle; omega, fun y r2 hy hyx =>
      ⟨fun h2 => by simp at hle; omega, fun z r3 hz hzx hzy hzt _ =>
        greedy_tri_spec x r1 hx y r2 hy hyx z r3 hz hzx hzy hzt⟩⟩
  | _::_::_::_::_ => exact False.elim hI

end Lasserre3CapSetPG3Pullback
