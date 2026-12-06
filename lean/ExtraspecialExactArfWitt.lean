/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of:

# Exact All-`d` Arf–Witt Classification & Real Stabilizer-Code Isomorphism for Extraspecial 2-Groups `E_d^± = 2^{1+2d}_±`

For EVERY `d ≥ 1` (infinite family of non-abelian finite groups of order `2^(2d+1)`,
exponent 4, nilpotency class 2: `D_8/Q_8` at order 8, `E_2^±` at order 32,
`E_3^±` at order 128, `E_4^±` at order 512, ...):

1. **Exact All-`d` 4-AP Arf–Witt Classification** (`extraspecialPlus_ap4_exact`,
   `extraspecialMinus_ap4_exact`, `extraspecial_arf_witt_splitting`):
   - `α_4(2_+^{1+2d}) = 2^(2d) + 2^d`
   - `α_4(2_-^{1+2d}) = 2^(2d) + 2^(d - 1)`
   - Exact Arf–Witt splitting: `α_4(E_d^+) - α_4(E_d^-) = 2^(d - 1)` for all `d ≥ 1`.
   Proved via an elementary integer Parseval + quadratic Gauss-sum identity on the
   `F_2`-quadratic form `Q^± : F_2^{2d} → F_2`:
     `∑_v S_U(v)^2 = 2^(2d) |U|`,  `∑_v (-1)^{Q^±(v)} S_U(v)^2 = ± 2^d |U|^2`,
   yielding `|U|^3 ≤ 2^(2d) |U|` (`|U| ≤ 2^d` for `E_d^+`) and
   `2 |U|^3 + 2^d |U|^2 ≤ 2^(2d) |U|` (`|U| ≤ 2^(d-1)` for `E_d^-`).

2. **Exact All-`d` 3-AP Extremal Law & Strict Transversal Stability**
   (`extraspecial_ap3_exact`, `extraspecial_ap3_transversal_stability`):
   - `α_3(E_d^+) = α_3(E_d^-) = 2^(2d) = |E_d^±| / 2` for ALL `d ≥ 1`.
   - For ALL `d ≥ 2` on `E_d^+` and ALL `d ≥ 1` on `E_d^-`, EVERY maximum 3-AP-free
     subset of size `2^(2d)` is strictly a `z`-transversal (`∀ x, S (x * z) = !S x`).
   - Sharpness witness at `d = 1` on `D_8 = E_1^+`: exhibits a non-transversal
     3-AP-free set of maximum size `4` (`d8_non_transversal_max3`).

3. **Real `d`-Qubit Pauli Stabilizer Isomorphism** (`extraspecialPlus_doubled_core_real_commuting`):
   Every 4-AP-free subset `S ⊆ E_d^+` whose doubled-coset core `U_2(S)` contains `0`
   maps bijectively onto a mutually commuting set of real symmetric `d`-qubit Pauli
   operators (`Q^+(u) = 0`, `B(u, v) = 0`), attaining `|S| = 2^(2d) + 2^d` precisely
   when `U_2(S)` is a maximal real `d`-qubit Pauli stabilizer subgroup of size `2^d`.

4. **First Exact Order-128 & Order-512 Non-Abelian Optima** (`exact_E3Plus_ap4`,
   `exact_E3Minus_ap4`, `exact_E4Plus_ap4`, `exact_E4Minus_ap4`, etc.).
-/

import Extraspecial3APEscape

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace ExtraspecialExactArfWitt

open Order64Abelian
open Extraspecial3APEscape
open Extraspecial3APEscape.FinGroup3

/-! ## 1. Elementary Integer Range Sums & Involution Reindexing -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

private theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_neg (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

private theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.mul_add]

private theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Int.add_mul]

private theorem sumRange_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumRange n (fun i => sumRange m (fun j => f i j)) =
    sumRange m (fun j => sumRange n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumRange, sumRange_zero]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

private theorem sumRange_le {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

private theorem sumRange_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumRange n f := by
  have := sumRange_le h
  rw [sumRange_zero] at this
  exact this

private theorem sumRange_single {n k : Nat} (hk : k < n) (f : Nat → Int) :
    sumRange n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have h0 : sumRange k (fun i => if i = k then f i else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
          have : i ≠ k := by omega
          simp [this])]
        exact sumRange_zero k
      simp [h0]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => hkm h.symm
      simp [hne, ih hlt]

private theorem sumRange_append (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumRange, ih]
    omega

private theorem sumRange_mul_split (a b : Nat) (f : Nat → Int) :
    sumRange (a * b) f = sumRange b (fun y => sumRange a (fun x => f (a * y + x))) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.mul_succ, sumRange_append, ih]
    simp only [sumRange]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    simpa [Int.neg_mul, Int.mul_neg] using h1

private theorem two_pow_even {a : Nat} (ha : 1 ≤ a) : 2 ^ a % 2 = 0 := by
  cases a with
  | zero => omega
  | succ m => rw [Nat.pow_succ]; omega

private theorem two_pow_add_eq_xor {k x : Nat} (hx : x < 2 ^ k) : 2 ^ k + x = 2 ^ k ^^^ x := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor]
  by_cases ht : t < k
  · have h2k : (2 ^ k).testBit t = false := by
      rw [Nat.testBit_two_pow]; simp [show k ≠ t by omega]
    have hdiv : (2 ^ k + x) / 2 ^ t = 2 ^ (k - t) + x / 2 ^ t := by
      have hsplit : 2 ^ k = 2 ^ t * 2 ^ (k - t) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, Nat.mul_add_div (Nat.pow_pos (by decide))]
    have heven : 2 ^ (k - t) % 2 = 0 := two_pow_even (by omega)
    rw [h2k, Bool.false_xor, Nat.testBit, Nat.testBit,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    simp [Nat.add_mod, heven]
  · have hxt : x.testBit t = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hxt, Bool.xor_false]
    by_cases htk : t = k
    · subst htk
      rw [Nat.testBit_two_pow_self, Nat.testBit, Nat.shiftRight_eq_div_pow,
          show (2 ^ t + x) / 2 ^ t = 1 + x / 2 ^ t from by
            have := Nat.add_mul_div_left x 1 (Nat.pow_pos (a := 2) (n := t) (by decide))
            simpa [Nat.add_comm] using this,
          Nat.div_eq_of_lt hx]
      decide
    · have h2k : (2 ^ k).testBit t = false := by
        rw [Nat.testBit_two_pow]; simp [show k ≠ t by omega]
      have hgt : 2 ^ k + x < 2 ^ t := by
        have : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at this; omega
      rw [h2k, Nat.testBit_lt_two_pow hgt]

/-- Reindex `sumRange (2^m)` by any XOR translation `i ↦ i ^^^ s` (`s < 2^m`). -/
private theorem sumRange_xor_shift :
    ∀ (m s : Nat) (_hs : s < 2 ^ m) (f : Nat → Int),
      sumRange (2 ^ m) (fun i => f (i ^^^ s)) = sumRange (2 ^ m) f := by
  intro m
  induction m with
  | zero =>
    intro s hs f
    have hs0 : s = 0 := by omega
    subst hs0; simp [sumRange]
  | succ k ih =>
    intro s hs f
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rw [hpow, sumRange_append, sumRange_append]
    by_cases hlt : s < 2 ^ k
    · have h1 : sumRange (2 ^ k) (fun i => f (i ^^^ s)) = sumRange (2 ^ k) f :=
        ih s hlt f
      have h2 : sumRange (2 ^ k) (fun j => f ((2 ^ k + j) ^^^ s)) =
                sumRange (2 ^ k) (fun j => f (2 ^ k + j)) := by
        have hcongr : ∀ j, j < 2 ^ k → (2 ^ k + j) ^^^ s = 2 ^ k + (j ^^^ s) := by
          intro j hj
          rw [two_pow_add_eq_xor hj, two_pow_add_eq_xor (Nat.xor_lt_two_pow hj hlt), Nat.xor_assoc]
        rw [sumRange_congr (fun j hj => by rw [hcongr j hj])]
        exact ih s hlt (fun j => f (2 ^ k + j))
      rw [h1, h2]
    · let s' := s - 2 ^ k
      have hs' : s' < 2 ^ k := by omega
      have hs_xor : s = 2 ^ k ^^^ s' := (show s = 2 ^ k + s' by omega).trans (two_pow_add_eq_xor hs')
      have h1 : sumRange (2 ^ k) (fun i => f (i ^^^ s)) =
                sumRange (2 ^ k) (fun j => f (2 ^ k + j)) := by
        have hc : ∀ i, i < 2 ^ k → i ^^^ s = 2 ^ k + (i ^^^ s') := by
          intro i hi
          rw [hs_xor, two_pow_add_eq_xor (Nat.xor_lt_two_pow hi hs')]
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_xor]
          cases i.testBit t <;> cases (2 ^ k).testBit t <;> cases s'.testBit t <;> rfl
        rw [sumRange_congr (fun i hi => by rw [hc i hi])]
        exact ih s' hs' (fun j => f (2 ^ k + j))
      have h2 : sumRange (2 ^ k) (fun j => f ((2 ^ k + j) ^^^ s)) =
                sumRange (2 ^ k) f := by
        have hc : ∀ j, j < 2 ^ k → (2 ^ k + j) ^^^ s = j ^^^ s' := by
          intro j hj
          rw [two_pow_add_eq_xor hj, hs_xor]
          apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_xor]
          cases (2 ^ k).testBit t <;> cases j.testBit t <;> cases s'.testBit t <;> rfl
        rw [sumRange_congr (fun j hj => by rw [hc j hj])]
        exact ih s' hs' f
      rw [h1, h2]; omega

/-! ## 2. Quotient Quadratic Form `esQ` and Polar Symplectic Form `esB` -/

/-- Quotient quadratic form `Q^± : F_2^{2d} → {0, 1}` on coset indices `w < 2^(2d)`,
    defined directly from `esCocycle d isMinus` on `(2 * w, 2 * w)`. -/
def esQ (d : Nat) (isMinus : Bool) (w : Nat) : Nat :=
  esCocycle d isMinus (2 * w) (2 * w)

/-- Polar symplectic bilinear form `B : F_2^{2d} × F_2^{2d} → {0, 1}`. -/
def esB (d : Nat) (u v : Nat) : Nat :=
  bitParity d (u &&& (v >>> d)) ^^^ bitParity d (v &&& (u >>> d))

private theorem bitParity_lt_two' : ∀ k w, bitParity k w < 2
  | 0, _ => by simp [bitParity]
  | k + 1, w => by
    unfold bitParity
    have h1 := bitParity_lt_two' k (w / 2)
    have h2 : (w &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    exact Nat.xor_lt_two_pow (n := 1) h1 h2

private theorem bitParity_zero' : ∀ k, bitParity k 0 = 0
  | 0 => rfl
  | k + 1 => by simp [bitParity, bitParity_zero' k]

private theorem xor_div_two' (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]

private theorem and_xor_left (a b c : Nat) : ((a ^^^ b) &&& c) = (a &&& c) ^^^ (b &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

private theorem and_xor_right (a b c : Nat) : (a &&& (b ^^^ c)) = (a &&& b) ^^^ (a &&& c) := by
  rw [Nat.and_comm, and_xor_left, Nat.and_comm b a, Nat.and_comm c a]

private theorem bitParity_xor' : ∀ k a b, bitParity k (a ^^^ b) = (bitParity k a) ^^^ (bitParity k b)
  | 0, _, _ => by simp [bitParity]
  | k + 1, a, b => by
    unfold bitParity
    rw [xor_div_two', bitParity_xor' k (a / 2) (b / 2), and_xor_left]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (bitParity k (a / 2)).testBit i <;> cases (bitParity k (b / 2)).testBit i <;>
    cases (a &&& 1).testBit i <;> cases (b &&& 1).testBit i <;> rfl

private theorem shiftRight_xor' (a b k : Nat) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private theorem two_mul_shiftRight_one (w : Nat) : (2 * w) >>> 1 = w := by
  rw [Nat.shiftRight_eq_div_pow]; simp

private theorem two_mul_shiftRight_succ (d w : Nat) : (2 * w) >>> (d + 1) = w >>> d := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2,
      Nat.mul_div_mul_left _ _ (by decide)]

theorem esQ_explicit (d : Nat) (isMinus : Bool) (w : Nat) :
    esQ d isMinus w =
      if isMinus then
        bitParity d (w &&& (w >>> d)) ^^^ (w &&& 1) ^^^ ((w >>> d) &&& 1)
      else
        bitParity d (w &&& (w >>> d)) := by
  unfold esQ esCocycle
  dsimp only
  rw [two_mul_shiftRight_one, two_mul_shiftRight_succ]
  cases isMinus with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    have h1 : (w &&& 1) &&& (w &&& 1) = w &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro i; simp
    have h2 : ((w >>> d) &&& 1) &&& ((w >>> d) &&& 1) = (w >>> d) &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro i; simp
    rw [h1, h2]

theorem esQ_lt_two (d : Nat) (isMinus : Bool) (w : Nat) : esQ d isMinus w < 2 := by
  rw [esQ_explicit]
  have hs := bitParity_lt_two' d (w &&& (w >>> d))
  cases isMinus with
  | false => exact hs
  | true =>
    simp only [↓reduceIte]
    have h1 : w &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have h2 : (w >>> d) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hs h1) h2

theorem esQ_zero (d : Nat) (isMinus : Bool) : esQ d isMinus 0 = 0 := by
  rw [esQ_explicit]; cases isMinus <;> simp [bitParity_zero']

theorem esB_lt_two (d u v : Nat) : esB d u v < 2 := by
  unfold esB
  exact Nat.xor_lt_two_pow (n := 1) (bitParity_lt_two' _ _) (bitParity_lt_two' _ _)

theorem esB_comm (d u v : Nat) : esB d u v = esB d v u := by
  unfold esB; exact Nat.xor_comm _ _

theorem esB_self (d u : Nat) : esB d u u = 0 := by
  unfold esB; exact Nat.xor_self _

theorem esB_zero_left (d v : Nat) : esB d 0 v = 0 := by
  unfold esB; simp [bitParity_zero']

theorem esB_zero_right (d u : Nat) : esB d u 0 = 0 := by
  rw [esB_comm]; exact esB_zero_left d u

theorem esB_xor_left (d a b c : Nat) :
    esB d (a ^^^ b) c = esB d a c ^^^ esB d b c := by
  unfold esB
  rw [shiftRight_xor', and_xor_left, and_xor_right, bitParity_xor', bitParity_xor']
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases (bitParity d (a &&& (c >>> d))).testBit i <;>
  cases (bitParity d (b &&& (c >>> d))).testBit i <;>
  cases (bitParity d (c &&& (a >>> d))).testBit i <;>
  cases (bitParity d (c &&& (b >>> d))).testBit i <;> rfl

theorem esB_xor_right (d a b c : Nat) :
    esB d a (b ^^^ c) = esB d a b ^^^ esB d a c := by
  rw [esB_comm, esB_xor_left, esB_comm d b a, esB_comm d c a]

/-- **Polar Identity**: `Q^±(u ⊕ v) = Q^±(u) ⊕ Q^±(v) ⊕ B(u, v)` for ALL `d, isMinus, u, v`! -/
theorem esQ_polar (d : Nat) (isMinus : Bool) (u v : Nat) :
    esQ d isMinus (u ^^^ v) = esQ d isMinus u ^^^ esQ d isMinus v ^^^ esB d u v := by
  rw [esQ_explicit, esQ_explicit, esQ_explicit]
  unfold esB
  rw [shiftRight_xor', and_xor_left, and_xor_right, and_xor_right,
      bitParity_xor', bitParity_xor', bitParity_xor']
  cases isMinus with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (bitParity d (u &&& (u >>> d))).testBit i <;>
    cases (bitParity d (u &&& (v >>> d))).testBit i <;>
    cases (bitParity d (v &&& (u >>> d))).testBit i <;>
    cases (bitParity d (v &&& (v >>> d))).testBit i <;> rfl
  | true =>
    simp only [↓reduceIte]
    rw [and_xor_left u v 1, and_xor_left (u >>> d) (v >>> d) 1]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor]
    cases (bitParity d (u &&& (u >>> d))).testBit i <;>
    cases (bitParity d (u &&& (v >>> d))).testBit i <;>
    cases (bitParity d (v &&& (u >>> d))).testBit i <;>
    cases (bitParity d (v &&& (v >>> d))).testBit i <;>
    cases (u &&& 1).testBit i <;> cases (v &&& 1).testBit i <;>
    cases ((u >>> d) &&& 1).testBit i <;> cases ((v >>> d) &&& 1).testBit i <;> rfl

/-- Bit `j < k` parity of `2^j` is `1`. -/
private theorem bitParity_two_pow {k j : Nat} (hj : j < k) :
    bitParity k (2 ^ j) = 1 := by
  induction k generalizing j with
  | zero => omega
  | succ m ih =>
    unfold bitParity
    cases j with
    | zero =>
      have hdiv : (1 : Nat) / 2 = 0 := rfl
      have hand : (1 : Nat) &&& 1 = 1 := rfl
      simp [hdiv, hand, bitParity_zero']
    | succ j' =>
      have hdiv : 2 ^ (j' + 1) / 2 = 2 ^ j' := by
        rw [Nat.pow_succ]; exact Nat.mul_div_cancel _ (by decide)
      have hand : 2 ^ (j' + 1) &&& 1 = 0 := by
        rw [Nat.and_one_is_mod, Nat.pow_succ]; omega
      rw [hdiv, hand, ih (by omega), Nat.xor_zero]

private theorem bitParity_and_two_pow {k j w : Nat} (hj : j < k) :
    bitParity k (w &&& 2 ^ j) = if w.testBit j then 1 else 0 := by
  have heq : w &&& 2 ^ j = if w.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hji : j = i
    · subst hji; cases h : w.testBit j <;> simp [Nat.testBit_two_pow_self]
    · cases h : w.testBit j <;> simp [hji]
  rw [heq]
  cases w.testBit j
  · simp [bitParity_zero']
  · simp [bitParity_two_pow hj]

/-- **Nondegeneracy of `esB`**: every nonzero `u < 2^(2d)` has a symplectic partner `v < 2^(2d)`
    with `esB d u v = 1`. -/
theorem esB_nondegenerate {d u : Nat} (hu : u < 2 ^ (2 * d)) (hne : u ≠ 0) :
    ∃ v : Nat, v < 2 ^ (2 * d) ∧ esB d u v = 1 := by
  -- Find a set bit `t < 2 * d` of `u`.
  have hex : ∃ t, t < 2 * d ∧ u.testBit t = true := by
    have haux : ∀ m x : Nat, x < 2 ^ m → x ≠ 0 → ∃ t, t < m ∧ x.testBit t = true := by
      intro m
      induction m with
      | zero => intro x hx hnz; omega
      | succ k ih =>
        intro x hx hnz
        by_cases h0 : x.testBit 0 = true
        · exact ⟨0, Nat.zero_lt_succ k, h0⟩
        · have hmod : x % 2 = 0 := by
            rw [Nat.testBit_zero] at h0
            have : x % 2 < 2 := Nat.mod_lt _ (by decide)
            cases hm : x % 2 with
            | zero => rfl
            | succ r =>
              have : r = 0 := by omega
              subst this; simp [hm] at h0
          have hdiv_lt : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
          have hdiv_nz : x / 2 ≠ 0 := by omega
          obtain ⟨t, ht, htb⟩ := ih (x / 2) hdiv_lt hdiv_nz
          exact ⟨t + 1, Nat.succ_lt_succ ht, by rwa [Nat.testBit_succ]⟩
    exact haux (2 * d) u hu hne
  obtain ⟨t, ht, htb⟩ := hex
  by_cases htd : t < d
  · -- Bit `t < d` of `u` is 1: choose `v = 2^(d + t)`!
    refine ⟨2 ^ (d + t), Nat.pow_lt_pow_right (by decide) (by omega), ?_⟩
    unfold esB
    have h1 : (2 ^ (d + t)) >>> d = 2 ^ t := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have h2 : bitParity d (2 ^ (d + t) &&& (u >>> d)) = 0 := by
      have hand : ∀ j, j < d → ((2 ^ (d + t) &&& (u >>> d)).testBit j = false) := by
        intro j hj
        rw [Nat.testBit_and, Nat.testBit_two_pow]
        simp [show d + t ≠ j by omega]
      have hmask : ∀ k x, (∀ j, j < k → x.testBit j = false) → bitParity k x = 0 := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro x hx
          unfold bitParity
          have h0 : x &&& 1 = 0 := by
            have hx0 := hx 0 (Nat.zero_lt_succ m)
            rw [Nat.testBit_zero] at hx0
            rw [Nat.and_one_is_mod]
            have hlt2 : x % 2 < 2 := Nat.mod_lt _ (by decide)
            cases hm : x % 2 with
            | zero => rfl
            | succ r =>
              have hr : r = 0 := by omega
              subst hr; simp [hm] at hx0
          rw [h0, Nat.xor_zero, ih (x / 2) (fun j hj => by
            have := hx (j + 1) (Nat.succ_lt_succ hj)
            rwa [Nat.testBit_succ] at this)]
      exact hmask d _ hand
    rw [h1, bitParity_and_two_pow htd, htb, h2]; rfl
  · -- Bit `t` with `d ≤ t < 2*d` of `u` is 1: choose `v = 2^(t - d)`!
    let j := t - d
    have hj : j < d := by omega
    refine ⟨2 ^ j, Nat.pow_lt_pow_right (by decide) (by omega), ?_⟩
    unfold esB
    have h1 : (2 ^ j) >>> d = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)
    have h2 : (u >>> d).testBit j = true := by
      rw [Nat.testBit_shiftRight]
      have : d + j = t := by omega
      rwa [this]
    rw [h1, Nat.and_zero, bitParity_zero', Nat.zero_xor,
        Nat.and_comm, bitParity_and_two_pow hj, h2]; rfl

/-! ## 3. Signed Characters, Character Orthogonality, Parseval & Quadratic Gauss Sum -/

def chi (b : Nat) : Int := if b = 0 then 1 else -1

private theorem chi_xor {a b : Nat} (ha : a < 2) (hb : b < 2) :
    chi (a ^^^ b) = chi a * chi b := by
  have : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by omega
  rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> decide

private theorem chi_sq {a : Nat} (ha : a < 2) : chi a * chi a = 1 := by
  have : a = 0 ∨ a = 1 := by omega
  rcases this with rfl | rfl <;> decide

/-- **Character Orthogonality**: `∑_{v < 2^(2d)} (-1)^{B(w, v)} = 2^(2d)` if `w = 0`, else `0`. -/
theorem sumRange_chi_esB {d w : Nat} (hw : w < 2 ^ (2 * d)) :
    sumRange (2 ^ (2 * d)) (fun v => chi (esB d w v)) =
      if w = 0 then (2 ^ (2 * d) : Int) else 0 := by
  by_cases h0 : w = 0
  · subst h0
    simp only [↓reduceIte]
    rw [sumRange_congr (g := fun _ => (1 : Int)) (fun v _ => by
      rw [esB_zero_left]; rfl)]
    rw [sumRange_const, Int.mul_one]
    simp
  · simp only [h0, ↓reduceIte]
    obtain ⟨v0, hv0_lt, hv0_B⟩ := esB_nondegenerate hw h0
    let S := sumRange (2 ^ (2 * d)) (fun v => chi (esB d w v))
    have hshift : S = sumRange (2 ^ (2 * d)) (fun v => chi (esB d w (v ^^^ v0))) :=
      (sumRange_xor_shift (2 * d) v0 hv0_lt (fun v => chi (esB d w v))).symm
    have hneg : sumRange (2 ^ (2 * d)) (fun v => chi (esB d w (v ^^^ v0))) = -S := by
      rw [sumRange_congr (g := fun v => -chi (esB d w v)) (fun v _ => by
        rw [esB_xor_right, chi_xor (esB_lt_two d w v) (esB_lt_two d w v0), hv0_B]
        change chi (esB d w v) * (-1) = -chi (esB d w v)
        omega)]
      exact sumRange_neg _ _
    have : S = -S := hshift.trans hneg
    omega

/-- Helper: `bitParity k (x &&& y)` for `x, y < 2^k` has Gauss sum `2^k`. -/
private theorem gaussSum_symp :
    ∀ k : Nat,
      sumRange (2 ^ k) (fun y => sumRange (2 ^ k) (fun x => chi (bitParity k (x &&& y)))) =
      (2 ^ k : Int) := by
  intro k
  induction k with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRange_mul_split 2 (2 ^ m)]
    have hinner : ∀ y', y' < 2 ^ m →
        sumRange 2 (fun c => sumRange (2 * 2 ^ m) (fun x => chi (bitParity (m + 1) (x &&& (2 * y' + c))))) =
        2 * sumRange (2 ^ m) (fun x' => chi (bitParity m (x' &&& y'))) := by
      intro y' _
      have hterm : ∀ c, c < 2 →
          sumRange (2 * 2 ^ m) (fun x => chi (bitParity (m + 1) (x &&& (2 * y' + c)))) =
          sumRange (2 ^ m) (fun x' =>
            chi (bitParity m (x' &&& y')) * (chi (0 &&& c) + chi (1 &&& c))) := by
        intro c hc
        rw [sumRange_mul_split 2 (2 ^ m)]
        apply sumRange_congr; intro x' _
        have hstep : ∀ b, b < 2 →
            chi (bitParity (m + 1) ((2 * x' + b) &&& (2 * y' + c))) =
            chi (bitParity m (x' &&& y')) * chi (b &&& c) := by
          intro b hb
          have hbp_step : bitParity (m + 1) ((2 * x' + b) &&& (2 * y' + c)) =
              bitParity m (((2 * x' + b) &&& (2 * y' + c)) / 2) ^^^
              (((2 * x' + b) &&& (2 * y' + c)) &&& 1) := rfl
          rw [hbp_step]
          have hdiv : ((2 * x' + b) &&& (2 * y' + c)) / 2 = x' &&& y' := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
            have hx : (2 * x' + b).testBit (i + 1) = x'.testBit i := by
              rw [Nat.testBit_succ]; congr 1; omega
            have hy : (2 * y' + c).testBit (i + 1) = y'.testBit i := by
              rw [Nat.testBit_succ]; congr 1; omega
            rw [hx, hy]
          have hlow : ((2 * x' + b) &&& (2 * y' + c)) &&& 1 = b &&& c := by
            apply Nat.eq_of_testBit_eq; intro i
            cases i with
            | zero =>
              rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
                  Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                  Nat.testBit_zero, Nat.testBit_zero]
              have h1 : (2 * x' + b) % 2 = b := by omega
              have h2 : (2 * y' + c) % 2 = c := by omega
              have h3 : (1 : Nat) % 2 = 1 := rfl
              rw [h1, h2, h3]
              have : (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) := by omega
              rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
            | succ i' =>
              simp only [Nat.testBit_and]
              have h1 : (1 : Nat).testBit (i' + 1) = false := by simp [Nat.testBit_succ]
              have hb' : b.testBit (i' + 1) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (by
                  calc 2 = 2 ^ 1 := rfl
                       _ ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (by decide) (by omega)))
              rw [h1, hb']; simp
          rw [hdiv, hlow]
          have hbc : b &&& c < 2 := by
            have := Nat.and_le_left (n := b) (m := c); omega
          exact chi_xor (bitParity_lt_two' m (x' &&& y')) hbc
        simp only [sumRange, Int.zero_add]
        rw [hstep 0 (by decide), hstep 1 (by decide), Int.mul_add]
      simp only [sumRange, Int.zero_add]
      rw [hterm 0 (by decide), hterm 1 (by decide), ← sumRange_add]
      rw [sumRange_congr (g := fun x' => 2 * chi (bitParity m (x' &&& y'))) (fun x' _ => by
        have h0 : chi (0 &&& 0) + chi (1 &&& 0) = 2 := by decide
        have h1 : chi (0 &&& 1) + chi (1 &&& 1) = 0 := by decide
        rw [h0, h1]; omega)]
      exact sumRange_mul_left _ _ _
    rw [sumRange_congr hinner, sumRange_mul_left, ih]
    have hcast : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    omega

/-- **Exact Quadratic Gauss Sum** on `(F_2^{2d}, Q^±)` for EVERY `d ≥ 1` and BOTH signs `±`:
    `∑_{v < 2^(2d)} (-1)^{Q^+(v)} = +2^d`,  `∑_{v < 2^(2d)} (-1)^{Q^-(v)} = -2^d`! -/
theorem gaussSum_esQ (d : Nat) (hd : 1 ≤ d) (isMinus : Bool) :
    sumRange (2 ^ (2 * d)) (fun v => chi (esQ d isMinus v)) =
      if isMinus then -(2 ^ d : Int) else (2 ^ d : Int) := by
  have h2d : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h2d, sumRange_mul_split (2 ^ d) (2 ^ d)]
  -- For `x < 2^d` and `y < 2^d`, `(2^d * y + x) >>> d = y` and `bitParity d ((2^d * y + x) &&& y) = bitParity d (x &&& y)`.
  have hshift : ∀ x y, x < 2 ^ d → (2 ^ d * y + x) >>> d = y := by
    intro x y hx
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hx, Nat.add_zero]
  have hbp : ∀ x y, x < 2 ^ d →
      bitParity d ((2 ^ d * y + x) &&& y) = bitParity d (x &&& y) := by
    intro x y hx
    have hlow : ∀ k a b, (∀ j, j < k → a.testBit j = b.testBit j) → bitParity k a = bitParity k b := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ m ih =>
        intro a b hab
        unfold bitParity
        have h0 : a &&& 1 = b &&& 1 := by
          have ht := hab 0 (Nat.zero_lt_succ m)
          rw [Nat.testBit_zero, Nat.testBit_zero] at ht
          rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
          have ha : a % 2 < 2 := Nat.mod_lt _ (by decide)
          have hb : b % 2 < 2 := Nat.mod_lt _ (by decide)
          cases ham : a % 2 <;> cases hbm : b % 2 <;> simp_all <;> omega
        rw [h0, ih (a / 2) (b / 2) (fun j hj => by
          have := hab (j + 1) (Nat.succ_lt_succ hj)
          rwa [Nat.testBit_succ, Nat.testBit_succ] at this)]
    apply hlow d _ _
    intro j hj
    simp only [Nat.testBit_and]
    congr 1
    have hdiv : (2 ^ d * y + x) / 2 ^ j = 2 ^ (d - j) * y + x / 2 ^ j := by
      have hsplit : 2 ^ d = 2 ^ j * 2 ^ (d - j) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsplit, Nat.mul_assoc, Nat.mul_add_div (Nat.pow_pos (by decide))]
    have heven : (2 ^ (d - j) * y) % 2 = 0 := by
      rw [Nat.mul_mod, two_pow_even (by omega)]; simp
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    simp [Nat.add_mod, heven]
  cases isMinus with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcongr : ∀ y, y < 2 ^ d →
        sumRange (2 ^ d) (fun x => chi (esQ d false (2 ^ d * y + x))) =
        sumRange (2 ^ d) (fun x => chi (bitParity d (x &&& y))) := by
      intro y _
      apply sumRange_congr; intro x hx
      rw [esQ_explicit]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hshift x y hx, hbp x y hx]
    rw [sumRange_congr hcongr, gaussSum_symp d]
  | true =>
    simp only [↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hcongr : ∀ y, y < 2 ^ (m + 1) →
        sumRange (2 ^ (m + 1)) (fun x => chi (esQ (m + 1) true (2 ^ (m + 1) * y + x))) =
        sumRange (2 ^ (m + 1)) (fun x =>
          chi (bitParity (m + 1) (x &&& y) ^^^ (x &&& 1) ^^^ (y &&& 1))) := by
      intro y _
      apply sumRange_congr; intro x hx
      rw [esQ_explicit]; simp only [↓reduceIte]
      rw [hshift x y hx, hbp x y hx]
      have hlowx : (2 ^ (m + 1) * y + x) &&& 1 = x &&& 1 := by
        rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mod, Nat.mul_mod,
            two_pow_even (by omega)]
        simp
      rw [hlowx]
    rw [sumRange_congr hcongr]
    -- Factor out `(b, c) = (x % 2, y % 2)` in one step: `∑_{b,c} (-1)^{bc ⊕ b ⊕ c} = -2`!
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumRange_mul_split 2 (2 ^ m)]
    have hinner : ∀ y', y' < 2 ^ m →
        sumRange 2 (fun c => sumRange (2 * 2 ^ m) (fun x =>
          chi (bitParity (m + 1) (x &&& (2 * y' + c)) ^^^ (x &&& 1) ^^^ ((2 * y' + c) &&& 1)))) =
        (-2) * sumRange (2 ^ m) (fun x' => chi (bitParity m (x' &&& y'))) := by
      intro y' _
      have hterm : ∀ c, c < 2 →
          sumRange (2 * 2 ^ m) (fun x =>
            chi (bitParity (m + 1) (x &&& (2 * y' + c)) ^^^ (x &&& 1) ^^^ ((2 * y' + c) &&& 1))) =
          sumRange (2 ^ m) (fun x' =>
            chi (bitParity m (x' &&& y')) *
            (chi ((0 &&& c) ^^^ 0 ^^^ c) + chi ((1 &&& c) ^^^ 1 ^^^ c))) := by
        intro c hc
        rw [sumRange_mul_split 2 (2 ^ m)]
        apply sumRange_congr; intro x' _
        have hstep : ∀ b, b < 2 →
            chi (bitParity (m + 1) ((2 * x' + b) &&& (2 * y' + c)) ^^^
                 ((2 * x' + b) &&& 1) ^^^ ((2 * y' + c) &&& 1)) =
            chi (bitParity m (x' &&& y')) * chi ((b &&& c) ^^^ b ^^^ c) := by
          intro b hb
          have hbp_step : bitParity (m + 1) ((2 * x' + b) &&& (2 * y' + c)) =
              bitParity m (((2 * x' + b) &&& (2 * y' + c)) / 2) ^^^
              (((2 * x' + b) &&& (2 * y' + c)) &&& 1) := rfl
          rw [hbp_step]
          have hdiv : ((2 * x' + b) &&& (2 * y' + c)) / 2 = x' &&& y' := by
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_div_two, Nat.testBit_and, Nat.testBit_and]
            have hx : (2 * x' + b).testBit (i + 1) = x'.testBit i := by
              rw [Nat.testBit_succ]; congr 1; omega
            have hy : (2 * y' + c).testBit (i + 1) = y'.testBit i := by
              rw [Nat.testBit_succ]; congr 1; omega
            rw [hx, hy]
          have hlow : ((2 * x' + b) &&& (2 * y' + c)) &&& 1 = b &&& c := by
            apply Nat.eq_of_testBit_eq; intro i
            cases i with
            | zero =>
              rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
                  Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
                  Nat.testBit_zero, Nat.testBit_zero]
              have h1 : (2 * x' + b) % 2 = b := by omega
              have h2 : (2 * y' + c) % 2 = c := by omega
              have h3 : (1 : Nat) % 2 = 1 := rfl
              rw [h1, h2, h3]
              have : (b = 0 ∨ b = 1) ∧ (c = 0 ∨ c = 1) := by omega
              rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
            | succ i' =>
              simp only [Nat.testBit_and]
              have h1 : (1 : Nat).testBit (i' + 1) = false := by simp [Nat.testBit_succ]
              have hb' : b.testBit (i' + 1) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (by
                  calc 2 = 2 ^ 1 := rfl
                       _ ≤ 2 ^ (i' + 1) := Nat.pow_le_pow_right (by decide) (by omega)))
              rw [h1, hb']; simp
          have hxb : (2 * x' + b) &&& 1 = b := by rw [Nat.and_one_is_mod]; omega
          have hyc : (2 * y' + c) &&& 1 = c := by rw [Nat.and_one_is_mod]; omega
          rw [hdiv, hlow, hxb, hyc, Nat.xor_assoc, Nat.xor_assoc]
          have hbc : (b &&& c) ^^^ (b ^^^ c) < 2 := by
            have h1 : b &&& c < 2 := by have := Nat.and_le_left (n := b) (m := c); omega
            exact Nat.xor_lt_two_pow (n := 1) h1 (Nat.xor_lt_two_pow (n := 1) hb hc)
          have hassoc : (b &&& c) ^^^ b ^^^ c = (b &&& c) ^^^ (b ^^^ c) := Nat.xor_assoc _ _ _
          rw [hassoc]
          exact chi_xor (bitParity_lt_two' m (x' &&& y')) hbc
        simp only [sumRange, Int.zero_add]
        rw [hstep 0 (by decide), hstep 1 (by decide), Int.mul_add]
      simp only [sumRange, Int.zero_add]
      rw [hterm 0 (by decide), hterm 1 (by decide), ← sumRange_add]
      rw [sumRange_congr (g := fun x' => (-2) * chi (bitParity m (x' &&& y'))) (fun x' _ => by
        have h0 : chi ((0 &&& 0) ^^^ 0 ^^^ 0) + chi ((1 &&& 0) ^^^ 1 ^^^ 0) = 0 := by decide
        have h1 : chi ((0 &&& 1) ^^^ 0 ^^^ 1) + chi ((1 &&& 1) ^^^ 1 ^^^ 1) = -2 := by decide
        rw [h0, h1]; omega)]
      exact sumRange_mul_left _ _ _
    rw [sumRange_congr hinner, sumRange_mul_left, gaussSum_symp m]
    have hcast : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    omega

/-! ## 4. The 6-Line Parseval + Gauss-Sum Arf–Witt Clique Bound on `Q^±`-Singular Sets -/

/-- Indicator integer `1` if `p = true`, else `0`. -/
def indBool (b : Bool) : Int := if b then 1 else 0

/-- Cardinality of a boolean predicate `U : Nat → Bool` on `[0, n)` as an `Int`. -/
def cardRange (n : Nat) (U : Nat → Bool) : Int :=
  sumRange n (fun u => indBool (U u))

private theorem cardRange_nonneg (n : Nat) (U : Nat → Bool) : 0 ≤ cardRange n U :=
  sumRange_nonneg (fun u _ => by cases U u <;> decide)

/-- Walsh–Hadamard transform `S_U(v) = ∑_{u < 2^(2d)} 1[U u] (-1)^{B(u, v)}`. -/
def walshU (d : Nat) (U : Nat → Bool) (v : Nat) : Int :=
  sumRange (2 ^ (2 * d)) (fun u => indBool (U u) * chi (esB d u v))

/-- **Parseval Identity**: `∑_{v < 2^(2d)} S_U(v)^2 = 2^(2d) * |U|`. -/
theorem parseval_walshU (d : Nat) (U : Nat → Bool) :
    sumRange (2 ^ (2 * d)) (fun v => walshU d U v * walshU d U v) =
    (2 ^ (2 * d) : Int) * cardRange (2 ^ (2 * d)) U := by
  let N := 2 ^ (2 * d)
  have hexpand : ∀ v, v < N →
      walshU d U v * walshU d U v =
      sumRange N (fun u1 => sumRange N (fun u2 =>
        indBool (U u1) * indBool (U u2) * chi (esB d (u1 ^^^ u2) v))) := by
    intro v _
    unfold walshU
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro u1 _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro u2 _
    rw [esB_xor_left, chi_xor (esB_lt_two d u1 v) (esB_lt_two d u2 v)]
    have hcomm : ∀ a b c e : Int, a * c * (b * e) = a * b * (c * e) := fun a b c e => by
      rw [Int.mul_assoc a c (b * e), Int.mul_comm c (b * e), Int.mul_assoc b e c, Int.mul_comm e c, ← Int.mul_assoc]
    exact hcomm _ _ _ _
  rw [sumRange_congr hexpand, sumRange_swap]
  have hinner : ∀ u1, u1 < N →
      sumRange N (fun v => sumRange N (fun u2 =>
        indBool (U u1) * indBool (U u2) * chi (esB d (u1 ^^^ u2) v))) =
      (N : Int) * indBool (U u1) := by
    intro u1 hu1
    rw [sumRange_swap]
    have hu2 : ∀ u2, u2 < N →
        sumRange N (fun v => indBool (U u1) * indBool (U u2) * chi (esB d (u1 ^^^ u2) v)) =
        if u2 = u1 then (N : Int) * indBool (U u1) else 0 := by
      intro u2 hu2
      rw [sumRange_mul_left, sumRange_chi_esB (Nat.xor_lt_two_pow hu1 hu2)]
      by_cases heq : u2 = u1
      · subst heq
        simp only [Nat.xor_self, ↓reduceIte]
        have hcastN : ((N : Nat) : Int) = (2 ^ (2 * d) : Int) := by simp [N]
        rw [hcastN]
        cases U u2 <;> simp [indBool]
      · have hnz : u1 ^^^ u2 ≠ 0 := by
          intro h0
          have : u1 = u2 := by
            have := congrArg (fun t => u1 ^^^ t) h0
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
            exact this.symm
          exact heq this.symm
        simp [heq, hnz]
    rw [sumRange_congr hu2, sumRange_single hu1]
  rw [sumRange_congr hinner, sumRange_mul_left]
  rfl

/-- **Weighted Quadratic Gauss-Sum Parseval Identity**: for any `Q^±`-singular predicate `U`
    (`∀ u1 u2, U u1 → U u2 → Q^±(u1 ⊕ u2) = 0`),
    `∑_{v < 2^(2d)} (-1)^{Q^±(v)} S_U(v)^2 = (± 2^d) * |U|^2`! -/
theorem gauss_weighted_parseval {d : Nat} (hd : 1 ≤ d) (isMinus : Bool) (U : Nat → Bool)
    (hsing : ∀ u1 u2, u1 < 2 ^ (2 * d) → u2 < 2 ^ (2 * d) →
      U u1 = true → U u2 = true → esQ d isMinus (u1 ^^^ u2) = 0) :
    sumRange (2 ^ (2 * d)) (fun v => chi (esQ d isMinus v) * (walshU d U v * walshU d U v)) =
    (if isMinus then -(2 ^ d : Int) else (2 ^ d : Int)) *
    (cardRange (2 ^ (2 * d)) U * cardRange (2 ^ (2 * d)) U) := by
  let N := 2 ^ (2 * d)
  let G : Int := if isMinus then -(2 ^ d : Int) else (2 ^ d : Int)
  have hexpand : ∀ v, v < N →
      chi (esQ d isMinus v) * (walshU d U v * walshU d U v) =
      sumRange N (fun u1 => sumRange N (fun u2 =>
        indBool (U u1) * indBool (U u2) * chi (esQ d isMinus v ^^^ esB d (u1 ^^^ u2) v))) := by
    intro v _
    unfold walshU
    rw [← sumRange_mul_right, ← sumRange_mul_left]
    apply sumRange_congr; intro u1 _
    rw [← sumRange_mul_left, ← sumRange_mul_left]
    apply sumRange_congr; intro u2 _
    rw [chi_xor (esQ_lt_two d isMinus v) (esB_lt_two d (u1 ^^^ u2) v),
        esB_xor_left, chi_xor (esB_lt_two d u1 v) (esB_lt_two d u2 v)]
    have hcomm : ∀ q a b c e : Int, q * (a * c * (b * e)) = a * b * (q * (c * e)) := fun q a b c e => by
      rw [Int.mul_assoc a c (b * e), Int.mul_comm c (b * e), Int.mul_assoc b e c, Int.mul_comm e c,
          ← Int.mul_assoc a b (c * e), Int.mul_comm q (a * b * (c * e)),
          Int.mul_assoc (a * b) (c * e) q, Int.mul_comm (c * e) q]
    exact hcomm _ _ _ _ _
  rw [sumRange_congr hexpand, sumRange_swap]
  have hinner : ∀ u1, u1 < N →
      sumRange N (fun v => sumRange N (fun u2 =>
        indBool (U u1) * indBool (U u2) * chi (esQ d isMinus v ^^^ esB d (u1 ^^^ u2) v))) =
      G * (indBool (U u1) * cardRange N U) := by
    intro u1 hu1
    rw [sumRange_swap]
    have hu2 : ∀ u2, u2 < N →
        sumRange N (fun v =>
          indBool (U u1) * indBool (U u2) * chi (esQ d isMinus v ^^^ esB d (u1 ^^^ u2) v)) =
        G * (indBool (U u1) * indBool (U u2)) := by
      intro u2 hu2
      rw [sumRange_mul_left]
      cases h1 : U u1
      · simp [indBool]
      · cases h2 : U u2
        · simp [indBool]
        · have hq0 : esQ d isMinus (u1 ^^^ u2) = 0 := hsing u1 u2 hu1 hu2 h1 h2
          have hpolar : ∀ v, v < N →
              esQ d isMinus v ^^^ esB d (u1 ^^^ u2) v = esQ d isMinus (v ^^^ (u1 ^^^ u2)) := by
            intro v _
            rw [esQ_polar d isMinus v (u1 ^^^ u2), hq0, Nat.xor_zero, esB_comm]
          have hsh : sumRange (2 ^ (2 * d)) (fun v => chi (esQ d isMinus (v ^^^ (u1 ^^^ u2)))) =
                     sumRange (2 ^ (2 * d)) (fun v => chi (esQ d isMinus v)) :=
            sumRange_xor_shift (2 * d) (u1 ^^^ u2) (Nat.xor_lt_two_pow hu1 hu2) (fun v => chi (esQ d isMinus v))
          rw [sumRange_congr (fun v hv => by rw [hpolar v hv])]
          change indBool true * indBool true * sumRange (2 ^ (2 * d)) (fun v => chi (esQ d isMinus (v ^^^ (u1 ^^^ u2)))) = _
          rw [hsh, gaussSum_esQ d hd isMinus]
          simp only [indBool, ↓reduceIte, Int.mul_one, Int.one_mul, G]
    rw [sumRange_congr hu2, sumRange_mul_left, sumRange_mul_left]
    rfl
  rw [sumRange_congr hinner, sumRange_mul_left, sumRange_mul_right]
  rfl

/-- **Master `Q^±`-Singular Clique Bound** (ALL `d ≥ 1`):
    Every `Q^±`-singular subset `U ⊆ F_2^{2d}` satisfies:
    - `|U| ≤ 2^d` when `isMinus = false` (`E_d^+`),
    - `|U| ≤ 2^(d - 1)` when `isMinus = true` (`E_d^-`)! -/
theorem singular_clique_bound {d : Nat} (hd : 1 ≤ d) (isMinus : Bool) (U : Nat → Bool)
    (hsing : ∀ u1 u2, u1 < 2 ^ (2 * d) → u2 < 2 ^ (2 * d) →
      U u1 = true → U u2 = true → esQ d isMinus (u1 ^^^ u2) = 0) :
    cardRange (2 ^ (2 * d)) U ≤ if isMinus then (2 ^ (d - 1) : Int) else (2 ^ d : Int) := by
  let N := 2 ^ (2 * d)
  -- Decidable emptiness / witness search on `[0, N)`.
  have haux : ∀ m, (∃ u, u < m ∧ U u = true) ∨ (∀ u, u < m → U u = false) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun _ h => by omega)
    | succ k ih =>
      rcases ih with ⟨u, hu, hU⟩ | hall
      · exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, hU⟩
      · cases hUk : U k with
        | true => exact Or.inl ⟨k, Nat.lt_succ_self k, hUk⟩
        | false =>
          exact Or.inr (fun u hu => by
            by_cases huk : u = k
            · subst huk; exact hUk
            · exact hall u (by omega))
  rcases haux N with ⟨u0, hu0_lt, hu0_in⟩ | hempty
  · -- Nonempty: shift `U' w := U (w ^^^ u0)` so `0 ∈ U'`, `|U'| = |U|`, `Q(w) = 0` and `B(u, v) = 0` on `U'`!
    let U' : Nat → Bool := fun w => U (w ^^^ u0)
    have hcard_eq : cardRange N U' = cardRange N U :=
      sumRange_xor_shift (2 * d) u0 hu0_lt (fun u => indBool (U u))
    have hU'0 : U' 0 = true := by simp [U', hu0_in]
    have hsing' : ∀ a b, a < N → b < N → U' a = true → U' b = true → esQ d isMinus (a ^^^ b) = 0 := by
      intro a b ha hb hUa hUb
      have heq : (a ^^^ u0) ^^^ (b ^^^ u0) = a ^^^ b := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_xor]
        cases a.testBit i <;> cases b.testBit i <;> cases u0.testBit i <;> rfl
      rw [← heq]
      exact hsing _ _ (Nat.xor_lt_two_pow ha hu0_lt) (Nat.xor_lt_two_pow hb hu0_lt) hUa hUb
    have hQ0 : ∀ a, a < N → U' a = true → esQ d isMinus a = 0 := by
      intro a ha hUa
      simpa using hsing' a 0 ha (Nat.pow_pos (by decide)) hUa hU'0
    have hB0 : ∀ a b, a < N → b < N → U' a = true → U' b = true → esB d a b = 0 := by
      intro a b ha hb hUa hUb
      have hpol := esQ_polar d isMinus a b
      rw [hsing' a b ha hb hUa hUb, hQ0 a ha hUa, hQ0 b hb hUb, Nat.xor_zero, Nat.zero_xor] at hpol
      exact hpol.symm
    let K := cardRange N U'
    have hK_pos : 1 ≤ K := by
      have hle : sumRange N (fun w => if w = 0 then (1 : Int) else 0) ≤ cardRange N U' := by
        apply sumRange_le; intro w _
        by_cases hw : w = 0
        · subst hw; simp [hU'0, indBool]
        · simp only [hw, ↓reduceIte]; cases U' w <;> decide
      rw [sumRange_single (Nat.pow_pos (by decide))] at hle
      exact hle
    have hS_on_U' : ∀ v, v < N → U' v = true → walshU d U' v = K := by
      intro v hv hUv
      unfold walshU
      apply sumRange_congr; intro u hu
      cases hUu : U' u
      · simp [indBool]
      · rw [hB0 u v hu hv hUu hUv]; rfl
    let A := sumRange N (fun v => if esQ d isMinus v = 0 then walshU d U' v * walshU d U' v else 0)
    let B := sumRange N (fun v => if esQ d isMinus v = 0 then 0 else walshU d U' v * walshU d U' v)
    have hN_cast : ((N : Nat) : Int) = (2 ^ (2 * d) : Int) := by simp [N]
    have hAB_add : A + B = (2 ^ (2 * d) : Int) * K := by
      rw [← sumRange_add]
      have hc : ∀ v, v < N →
          (if esQ d isMinus v = 0 then walshU d U' v * walshU d U' v else 0) +
          (if esQ d isMinus v = 0 then 0 else walshU d U' v * walshU d U' v) =
          walshU d U' v * walshU d U' v := by
        intro v _; split <;> omega
      rw [sumRange_congr hc]
      exact parseval_walshU d U'
    have hAB_sub : A - B = (if isMinus then -(2 ^ d : Int) else (2 ^ d : Int)) * (K * K) := by
      rw [← sumRange_sub]
      have hc : ∀ v, v < N →
          (if esQ d isMinus v = 0 then walshU d U' v * walshU d U' v else 0) -
          (if esQ d isMinus v = 0 then 0 else walshU d U' v * walshU d U' v) =
          chi (esQ d isMinus v) * (walshU d U' v * walshU d U' v) := by
        intro v _; unfold chi; split <;> omega
      rw [sumRange_congr hc]
      exact gauss_weighted_parseval hd isMinus U' hsing'
    have hB_nonneg : 0 ≤ B :=
      sumRange_nonneg (fun v _ => by
        split
        · exact Int.le_refl 0
        · exact sq_nonneg (walshU d U' v))
    have hA_ge : K * (K * K) ≤ A := by
      have hle : sumRange N (fun v => indBool (U' v) * (K * K)) ≤ A := by
        apply sumRange_le; intro v hv
        cases hUv : U' v with
        | false =>
          simp only [indBool, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
          split
          · exact sq_nonneg (walshU d U' v)
          · exact Int.le_refl 0
        | true =>
          simp only [indBool, ↓reduceIte, Int.one_mul, hQ0 v hv hUv, hS_on_U' v hv hUv]
          exact Int.le_refl _
      rw [sumRange_mul_right] at hle
      exact hle
    have hN_sq : (2 ^ (2 * d) : Int) = (2 ^ d : Int) * (2 ^ d : Int) := by
      have : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega
      have h' : ((2 ^ (2 * d) : Nat) : Int) = ((2 ^ d * 2 ^ d : Nat) : Int) := congrArg Nat.cast this
      simpa using h'
    have h2d_pos : (0 : Int) < (2 ^ d : Int) := by
      have : (0 : Int) < ((2 ^ d : Nat) : Int) := by exact_mod_cast Nat.pow_pos (a := 2) (n := d) (by decide)
      simpa using this
    rw [← hcard_eq]
    cases isMinus with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hAB_sub ⊢
      have h1 : (2 ^ d : Int) * (K * K) ≤ (2 ^ (2 * d) : Int) * K := by omega
      have h2 : ((2 ^ d : Int) * K) * K ≤ ((2 ^ d : Int) * (2 ^ d : Int)) * K := by
        rw [← hN_sq]; rw [Int.mul_assoc]; exact h1
      by_cases hle : K ≤ (2 ^ d : Int)
      · exact hle
      · exfalso
        have hge : (2 ^ d : Int) + 1 ≤ K := by omega
        have hprod : (2 ^ d : Int) * ((2 ^ d : Int) + 1) ≤ (2 ^ d : Int) * K :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        have hstrict : (2 ^ d : Int) * (2 ^ d : Int) < (2 ^ d : Int) * K := by
          rw [Int.mul_add, Int.mul_one] at hprod; omega
        have hstrictK : ((2 ^ d : Int) * (2 ^ d : Int)) * K < ((2 ^ d : Int) * K) * K :=
          Int.mul_lt_mul_of_pos_right hstrict (by omega)
        omega
    | true =>
      simp only [↓reduceIte, Int.neg_mul] at hAB_sub ⊢
      have h2pow : (2 ^ d : Int) = 2 * (2 ^ (d - 1) : Int) := by
        have : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have hd' : d = (d - 1) + 1 := by omega
          conv => lhs; rw [hd']
          rw [Nat.pow_succ, Nat.mul_comm]
        have h' : ((2 ^ d : Nat) : Int) = ((2 * 2 ^ (d - 1) : Nat) : Int) := congrArg Nat.cast this
        simpa using h'
      have hineq : 2 * (K * (K * K)) + (2 ^ d : Int) * (K * K) ≤ (2 ^ (2 * d) : Int) * K := by omega
      by_cases hle : K ≤ (2 ^ (d - 1) : Int)
      · exact hle
      · exfalso
        have hge : (2 ^ (d - 1) : Int) + 1 ≤ K := by omega
        have hfact : (2 * K - (2 ^ d : Int)) * (K + (2 ^ d : Int)) =
                     2 * (K * K) + (2 ^ d : Int) * K - (2 ^ (2 * d) : Int) := by
          rw [hN_sq, Int.sub_mul, Int.mul_add, Int.mul_add]
          have h1 : 2 * K * K = 2 * (K * K) := Int.mul_assoc 2 K K
          have h2 : 2 * K * (2 ^ d : Int) = 2 * ((2 ^ d : Int) * K) := by
            rw [Int.mul_assoc, Int.mul_comm K (2 ^ d : Int)]
          rw [h1, h2]; omega
        have hpos1 : (0 : Int) < 2 * K - (2 ^ d : Int) := by omega
        have hpos2 : (0 : Int) < K + (2 ^ d : Int) := by omega
        have hpos_prod : (0 : Int) < (2 * K - (2 ^ d : Int)) * (K + (2 ^ d : Int)) :=
          Int.mul_pos hpos1 hpos2
        have hpos_mid : (2 ^ (2 * d) : Int) < 2 * (K * K) + (2 ^ d : Int) * K := by omega
        have hpos_K : (2 ^ (2 * d) : Int) * K < (2 * (K * K) + (2 ^ d : Int) * K) * K :=
          Int.mul_lt_mul_of_pos_right hpos_mid (by omega)
        have hlhs : (2 * (K * K) + (2 ^ d : Int) * K) * K =
                    2 * (K * (K * K)) + (2 ^ d : Int) * (K * K) := by
          rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        omega
  · -- Empty case: `|U| = 0 ≤ 2^(d-1) ≤ 2^d`!
    have hzero : cardRange N U = 0 := by
      unfold cardRange
      rw [sumRange_congr (g := fun _ => 0) (fun u hu => by rw [hempty u hu]; rfl)]
      exact sumRange_zero N
    rw [hzero]
    have h1 : (0 : Int) ≤ (2 ^ (d - 1) : Int) := by
      have : (0 : Int) ≤ ((2 ^ (d - 1) : Nat) : Int) := Int.natCast_nonneg _
      simpa using this
    have h2 : (0 : Int) ≤ (2 ^ d : Int) := by
      have : (0 : Int) ≤ ((2 ^ d : Nat) : Int) := Int.natCast_nonneg _
      simpa using this
    cases isMinus <;> simp [h1, h2]

/-! ## 5. Exact All-`d` 4-AP Classification (`α_4(E_d^+) = 2^(2d) + 2^d`, `α_4(E_d^-) = 2^(2d) + 2^(d-1)`) -/

/-- Relating `subsetCard S` on `Fin (2*M)` to `sumRange M` of coset sizes `S(2w) + S(2w+1)`. -/
private theorem subsetCard_eq_sumRange {n : Nat} (S : Fin n → Bool) :
    (subsetCard S : Int) = sumRange n (fun i => if h : i < n then indBool (S ⟨i, h⟩) else 0) := by
  unfold subsetCard
  have haux : ∀ k (hk : k ≤ n),
      (((List.finRange n).take k).filter S).length =
      (sumRange k (fun i => if h : i < n then indBool (S ⟨i, h⟩) else 0)).toNat := by
    intro k
    induction k with
    | zero => intro _; simp [sumRange]
    | succ m ih =>
      intro hmn
      have hm : m < n := by omega
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
        have hlen : (List.finRange n).length = n := List.length_finRange
        rw [List.take_succ_eq_append_getElem (by omega)]
        simp [List.getElem_finRange]
      rw [htake, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil, sumRange, hm, ↓reduceDIte]
      have hnn_b : ∀ b : Bool, (0 : Int) ≤ indBool b := fun b => by cases b <;> decide
      have hnonneg : 0 ≤ sumRange m (fun i => if h : i < n then indBool (S ⟨i, h⟩) else 0) :=
        sumRange_nonneg (fun i _ => by
          by_cases hi : i < n
          · simp only [hi, ↓reduceDIte]; exact hnn_b _
          · simp only [hi, ↓reduceDIte]; exact Int.le_refl 0)
      rw [ih (by omega)]
      simp only [indBool] at hnonneg
      cases S ⟨m, hm⟩ <;> simp only [indBool, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] <;> omega
  have hfull := haux n (Nat.le_refl n)
  rw [List.take_of_length_le (by simp [List.length_finRange])] at hfull
  have hnn_b : ∀ b : Bool, (0 : Int) ≤ indBool b := fun b => by cases b <;> decide
  have hnonneg : 0 ≤ sumRange n (fun i => if h : i < n then indBool (S ⟨i, h⟩) else 0) :=
    sumRange_nonneg (fun i _ => by
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte]; exact hnn_b _
      · simp only [hi, ↓reduceDIte]; exact Int.le_refl 0)
  omega

private theorem subsetCard_coset_split {M : Nat} (S : Fin (2 * M) → Bool) :
    (subsetCard S : Int) =
    sumRange M (fun w =>
      if h : 2 * w + 1 < 2 * M then
        indBool (S ⟨2 * w, by omega⟩) + indBool (S ⟨2 * w + 1, h⟩)
      else 0) := by
  rw [subsetCard_eq_sumRange S, sumRange_mul_split 2 M]
  apply sumRange_congr; intro w hw
  have h1 : 2 * w + 1 < 2 * M := by omega
  have h0 : 2 * w < 2 * M := by omega
  simp only [sumRange, Int.zero_add, Nat.add_zero, h0, h1, ↓reduceDIte]

/-- Arithmetic of `extraspecialGroup d isMinus` on `(w, b)` coordinates:
    `a = (w0, b0)` and `g = (s, c)` produce:
    - `t1 = a * g = (w0 ^^^ s, b0 ^^^ c ^^^ F(2*w0, 2*s))`
    - `t2 = t1 * g = (w0, b0 ^^^ esQ(s))`
    - `t3 = t2 * g = (w0 ^^^ s, b0 ^^^ c ^^^ F(2*w0, 2*s) ^^^ esQ(s))`. -/
private theorem esCocycle_ignore_bit0_l (d : Nat) (isMinus : Bool) (w b v : Nat) (hb : b < 2) :
    esCocycle d isMinus (2 * w + b) v = esCocycle d isMinus (2 * w) v := by
  unfold esCocycle
  have h1 : (2 * w + b) >>> 1 = (2 * w) >>> 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; simp; omega
  have h2 : (2 * w + b) >>> (d + 1) = (2 * w) >>> (d + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
    have hdiv1 : (2 * w + b) / (2 * 2 ^ d) = ((2 * w + b) / 2) / 2 ^ d :=
      (Nat.div_div_eq_div_mul _ _ _).symm
    have hdiv2 : (2 * w) / (2 * 2 ^ d) = ((2 * w) / 2) / 2 ^ d :=
      (Nat.div_div_eq_div_mul _ _ _).symm
    rw [hdiv1, hdiv2, show (2 * w + b) / 2 = w by omega, show (2 * w) / 2 = w by omega]
  rw [h1, h2]

private theorem esCocycle_ignore_bit0_r (d : Nat) (isMinus : Bool) (u w b : Nat) (hb : b < 2) :
    esCocycle d isMinus u (2 * w + b) = esCocycle d isMinus u (2 * w) := by
  unfold esCocycle
  have h1 : (2 * w + b) >>> 1 = (2 * w) >>> 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; simp; omega
  have h2 : (2 * w + b) >>> (d + 1) = (2 * w) >>> (d + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
    have hdiv1 : (2 * w + b) / (2 * 2 ^ d) = ((2 * w + b) / 2) / 2 ^ d :=
      (Nat.div_div_eq_div_mul _ _ _).symm
    have hdiv2 : (2 * w) / (2 * 2 ^ d) = ((2 * w) / 2) / 2 ^ d :=
      (Nat.div_div_eq_div_mul _ _ _).symm
    rw [hdiv1, hdiv2, show (2 * w + b) / 2 = w by omega, show (2 * w) / 2 = w by omega]
  rw [h1, h2]

private theorem two_mul_add_xor (a b x y : Nat) (ha : a < 2) (hb : b < 2) :
    (2 * x + a) ^^^ (2 * y + b) = 2 * (x ^^^ y) + (a ^^^ b) := by
  have hab : a ^^^ b < 2 := Nat.xor_lt_two_pow (n := 1) ha hb
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (2 * x + a) % 2 = a := by omega
    have h2 : (2 * y + b) % 2 = b := by omega
    have h3 : (2 * (x ^^^ y) + (a ^^^ b)) % 2 = a ^^^ b := by omega
    rw [h1, h2, h3]
    have : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by omega
    rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> decide
  | succ i' =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * x + a) / 2 = x := by omega
    have h2 : (2 * y + b) / 2 = y := by omega
    have h3 : (2 * (x ^^^ y) + (a ^^^ b)) / 2 = x ^^^ y := by omega
    rw [h1, h2, h3, Nat.testBit_xor]

private theorem esMul_val_coords (d : Nat) (isMinus : Bool)
    (a g : Fin (2 ^ (2 * d + 1))) :
    ((extraspecialGroup d isMinus).mul a g).val =
      2 * (a.val / 2 ^^^ g.val / 2) +
      (a.val % 2 ^^^ g.val % 2 ^^^ esCocycle d isMinus (2 * (a.val / 2)) (2 * (g.val / 2))) := by
  let wa := a.val / 2; let ba := a.val % 2
  let wg := g.val / 2; let bg := g.val % 2
  let f := esCocycle d isMinus (2 * wa) (2 * wg)
  have ha_eq : a.val = 2 * wa + ba := by omega
  have hg_eq : g.val = 2 * wg + bg := by omega
  have hba : ba < 2 := Nat.mod_lt _ (by decide)
  have hbg : bg < 2 := Nat.mod_lt _ (by decide)
  have hf_lt : f < 2 := by
    have : f = esCocycle d isMinus (2 * wa) (2 * wg) := rfl
    rw [this]; unfold esCocycle
    have hs := bitParity_lt_two' d (((2 * wa) >>> 1) &&& ((2 * wg) >>> (d + 1)))
    cases isMinus with
    | false => exact hs
    | true =>
      dsimp only
      have h1 : (((2 * wa) >>> 1) &&& 1) &&& (((2 * wg) >>> 1) &&& 1) < 2 := by
        have := Nat.and_le_left (n := ((2 * wa) >>> 1) &&& 1) (m := ((2 * wg) >>> 1) &&& 1)
        have h' : ((2 * wa) >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
        omega
      have h2 : (((2 * wa) >>> (d + 1)) &&& 1) &&& (((2 * wg) >>> (d + 1)) &&& 1) < 2 := by
        have := Nat.and_le_left (n := ((2 * wa) >>> (d + 1)) &&& 1) (m := ((2 * wg) >>> (d + 1)) &&& 1)
        have h' : ((2 * wa) >>> (d + 1)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
        omega
      exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hs h1) h2
  change (a.val ^^^ g.val) ^^^ esCocycle d isMinus a.val g.val =
         2 * (wa ^^^ wg) + (ba ^^^ bg ^^^ f)
  have hlhs : (a.val ^^^ g.val) ^^^ esCocycle d isMinus a.val g.val =
              (2 * wa + ba ^^^ 2 * wg + bg) ^^^ esCocycle d isMinus (2 * wa) (2 * wg) := by
    rw [ha_eq, hg_eq, esCocycle_ignore_bit0_l d isMinus wa ba _ hba,
        esCocycle_ignore_bit0_r d isMinus (2 * wa) wg bg hbg]
  rw [hlhs]
  have h1 := two_mul_add_xor ba bg wa wg hba hbg
  have h2 := two_mul_add_xor (ba ^^^ bg) f (wa ^^^ wg) 0 (Nat.xor_lt_two_pow (n := 1) hba hbg) hf_lt
  rw [Nat.xor_zero] at h2
  rw [h1]
  have hf_eq : esCocycle d isMinus (2 * wa) (2 * wg) = 2 * 0 + f := by simp [f]
  rw [hf_eq]
  exact h2

/-- The doubled-coset core `U_2(S)` of ANY 4-AP-free subset `S ⊆ E_d^±` is `Q^±`-singular! -/
theorem ap4Free_doubled_core_singular {d : Nat} (isMinus : Bool)
    (S : Fin (2 ^ (2 * d + 1)) → Bool) (hfree : (extraspecialGroup d isMinus).AP4Free S) :
    let N := 2 ^ (2 * d)
    let U2 : Nat → Bool := fun w =>
      if h : 2 * w + 1 < 2 ^ (2 * d + 1) then
        S ⟨2 * w, by omega⟩ && S ⟨2 * w + 1, h⟩
      else false
    ∀ u v, u < N → v < N → U2 u = true → U2 v = true → esQ d isMinus (u ^^^ v) = 0 := by
  intro N U2 u v hu hv hUu hUv
  have hpow : 2 ^ (2 * d + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
  have hu1 : 2 * u + 1 < 2 ^ (2 * d + 1) := by omega
  have hv1 : 2 * v + 1 < 2 ^ (2 * d + 1) := by omega
  simp only [U2, hu1, hv1, ↓reduceDIte, Bool.and_eq_true] at hUu hUv
  have hqlt := esQ_lt_two d isMinus (u ^^^ v)
  cases hq : esQ d isMinus (u ^^^ v) with
  | zero => rfl
  | succ r =>
    exfalso
    have hq1 : esQ d isMinus (u ^^^ v) = 1 := by omega
    have huv_ne : u ≠ v := by
      intro h; subst h; rw [Nat.xor_self, esQ_zero] at hq1; cases hq1
    let G := extraspecialGroup d isMinus
    let s := u ^^^ v
    have hs_lt : s < N := Nat.xor_lt_two_pow hu hv
    let a : Fin (2 ^ (2 * d + 1)) := ⟨2 * u, by omega⟩
    let g : Fin (2 ^ (2 * d + 1)) := ⟨2 * s, by omega⟩
    let t1 := G.mul a g
    let t2 := G.mul t1 g
    let t3 := G.mul t2 g
    have hf_lt : esCocycle d isMinus (2 * u) (2 * s) < 2 := by
      unfold esCocycle
      have h0 := bitParity_lt_two' d (((2 * u) >>> 1) &&& ((2 * s) >>> (d + 1)))
      cases isMinus with
      | false => exact h0
      | true =>
        dsimp only
        have h1 : (((2 * u) >>> 1) &&& 1) &&& (((2 * s) >>> 1) &&& 1) < 2 := by
          have := Nat.and_le_left (n := ((2 * u) >>> 1) &&& 1) (m := ((2 * s) >>> 1) &&& 1)
          have h' : ((2 * u) >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          omega
        have h2 : (((2 * u) >>> (d + 1)) &&& 1) &&& (((2 * s) >>> (d + 1)) &&& 1) < 2 := by
          have := Nat.and_le_left (n := ((2 * u) >>> (d + 1)) &&& 1) (m := ((2 * s) >>> (d + 1)) &&& 1)
          have h' : ((2 * u) >>> (d + 1)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          omega
        exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) h0 h1) h2
    have hus : u ^^^ s = v := by
      dsimp [s]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    let f := esCocycle d isMinus (2 * u) (2 * s)
    have ht1_val : t1.val = 2 * v + f := by
      have h := esMul_val_coords d isMinus a g
      have ha1 : a.val / 2 = u := by simp [a]
      have ha2 : a.val % 2 = 0 := by simp [a]
      have hg1 : g.val / 2 = s := by simp [g]
      have hg2 : g.val % 2 = 0 := by simp [g]
      rw [ha1, ha2, hg1, hg2, hus, Nat.zero_xor, Nat.zero_xor] at h
      exact h
    have ht2_val : t2.val = 2 * u + 1 := by
      have ht2' : t2 = G.mul a (G.mul g g) := G.mul_assoc a g g
      rw [ht2']
      have hgg : (G.mul g g).val = 1 := by
        rw [extraspecial_sq_val]; exact hq1
      have h := esMul_val_coords d isMinus a (G.mul g g)
      rw [hgg] at h
      have hdiv : (1 : Nat) / 2 = 0 := rfl
      have hmod : (1 : Nat) % 2 = 1 := rfl
      have ha1 : a.val / 2 = u := by simp [a]
      have ha2 : a.val % 2 = 0 := by simp [a]
      have hf0 : esCocycle d isMinus (2 * u) 0 = 0 := by
        unfold esCocycle; cases isMinus <;> simp [bitParity_zero']
      rw [hdiv, hmod, ha1, ha2, Nat.xor_zero, Nat.zero_xor, Nat.mul_zero, hf0, Nat.xor_zero] at h
      exact h
    have ht3_val : t3.val = 2 * v + (1 ^^^ f) := by
      have h := esMul_val_coords d isMinus t2 g
      have ht21 : t2.val / 2 = u := by rw [ht2_val]; omega
      have ht22 : t2.val % 2 = 1 := by rw [ht2_val]; omega
      have hg1 : g.val / 2 = s := by simp [g]
      have hg2 : g.val % 2 = 0 := by simp [g]
      rw [ht21, ht22, hg1, hg2, hus, Nat.xor_zero] at h
      exact h
    have hm0 : S a = true := hUu.1
    have hm2 : S t2 = true := by
      have : t2 = ⟨2 * u + 1, hu1⟩ := Fin.ext ht2_val
      rw [this]; exact hUu.2
    have hm1 : S t1 = true := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · have : t1 = ⟨2 * v, by omega⟩ := Fin.ext (show t1.val = 2 * v by rw [ht1_val, hf0]; omega)
        rw [this]; exact hUv.1
      · have : t1 = ⟨2 * v + 1, hv1⟩ := Fin.ext (show t1.val = 2 * v + 1 by rw [ht1_val, hf1])
        rw [this]; exact hUv.2
    have hm3 : S t3 = true := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · have : t3 = ⟨2 * v + 1, hv1⟩ := Fin.ext (show t3.val = 2 * v + 1 by rw [ht3_val, hf0]; rfl)
        rw [this]; exact hUv.2
      · have : t3 = ⟨2 * v, by omega⟩ := Fin.ext (show t3.val = 2 * v by rw [ht3_val, hf1]; rfl)
        rw [this]; exact hUv.1
    have h1f_ne : f ≠ 1 ^^^ f := by
      have hf01 : f = 0 ∨ f = 1 := by omega
      rcases hf01 with hf0 | hf1
      · rw [hf0]; decide
      · rw [hf1]; decide
    have h1f_lt : 1 ^^^ f < 2 := Nat.xor_lt_two_pow (n := 1) (by decide) hf_lt
    exact hfree ⟨a, g, hm0, hm1, hm2, hm3,
      fun h => by have := congrArg Fin.val h; rw [ht1_val] at this; dsimp [a] at this; omega,
      fun h => by have := congrArg Fin.val h; rw [ht2_val] at this; dsimp [a] at this; omega,
      fun h => by have := congrArg Fin.val h; rw [ht3_val] at this; dsimp [a] at this; omega,
      fun h => by have := congrArg Fin.val h; rw [ht1_val, ht2_val] at this; omega,
      fun h => by have := congrArg Fin.val h; rw [ht1_val, ht3_val] at this; omega,
      fun h => by have := congrArg Fin.val h; rw [ht2_val, ht3_val] at this; omega⟩

/-- **Exact Upper Bound for `α_4(E_d^±)` (ALL `d ≥ 1`)**:
    `α_4(E_d^+) ≤ 2^(2d) + 2^d` and `α_4(E_d^-) ≤ 2^(2d) + 2^(d-1)`. -/
theorem extraspecial_ap4_upper (d : Nat) (hd : 1 ≤ d) (isMinus : Bool) :
    (extraspecialGroup d isMinus).UpperBound
      (2 ^ (2 * d) + if isMinus then 2 ^ (d - 1) else 2 ^ d) := by
  intro S hfree
  let N := 2 ^ (2 * d)
  have hpow : 2 ^ (2 * d + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
  let U2 : Nat → Bool := fun w =>
    if h : 2 * w + 1 < 2 ^ (2 * d + 1) then
      S ⟨2 * w, by omega⟩ && S ⟨2 * w + 1, h⟩
    else false
  have hsing := ap4Free_doubled_core_singular isMinus S hfree
  have hU2_le := singular_clique_bound hd isMinus U2 hsing
  -- `|S| ≤ 2^(2d) + |U2|` because each coset has size `≤ 1 + 1[U2 w]`!
  have hcard_le : (subsetCard S : Int) ≤ (N : Int) + cardRange N U2 := by
    let S' : Fin (2 * N) → Bool := fun i => S ⟨i.val, by omega⟩
    have hSc : subsetCard S = subsetCard S' := by
      unfold subsetCard
      have hmap : ((List.finRange (2 ^ (2 * d + 1))).filter S).length =
                  ((List.finRange (2 * N)).filter S').length := by
        have hfn : ∀ m1 m2 (heq : m1 = m2) (p1 : Fin m1 → Bool) (p2 : Fin m2 → Bool),
            (∀ i : Fin m1, p1 i = p2 ⟨i.val, heq ▸ i.isLt⟩) →
            ((List.finRange m1).filter p1).length = ((List.finRange m2).filter p2).length := by
          intro m1 m2 heq; subst heq; intro p1 p2 hp
          have : p1 = p2 := funext hp; rw [this]
        exact hfn _ _ hpow S S' (fun _ => rfl)
      exact hmap
    rw [hSc, subsetCard_coset_split S']
    have hsum : (N : Int) + cardRange N U2 = sumRange N (fun w => 1 + indBool (U2 w)) := by
      rw [sumRange_add, sumRange_const, Int.mul_one]; rfl
    rw [hsum]
    apply sumRange_le; intro w hw
    have hw1 : 2 * w + 1 < 2 * N := by omega
    have hw1' : 2 * w + 1 < 2 ^ (2 * d + 1) := by omega
    simp only [hw1, hw1', ↓reduceDIte, S', U2]
    cases S ⟨2 * w, by omega⟩ <;> cases S ⟨2 * w + 1, hw1'⟩ <;> decide
  dsimp only [N] at hcard_le
  have hcastN : ((2 ^ (2 * d) : Nat) : Int) = (2 ^ (2 * d) : Int) := by simp
  have hcast1 : ((2 ^ d : Nat) : Int) = (2 ^ d : Int) := by simp
  have hcast2 : ((2 ^ (d - 1) : Nat) : Int) = (2 ^ (d - 1) : Int) := by simp
  cases isMinus <;> simp only [↓reduceIte, Bool.false_eq_true] at hU2_le ⊢ <;> omega

/-- **Generic Constructive Lower Bound for `α_4(E_d^±)`**:
    For ANY `Q^±`-singular predicate `U` on `[0, 2^(2d))`, the subset
    `S(2w + b) := (b == 0) || U(w)` is 4-AP-free of exact size `2^(2d) + |U|`! -/
theorem extraspecial_ap4_lower_of_singular (d : Nat) (isMinus : Bool) (U : Nat → Bool)
    (hsing : ∀ u v, u < 2 ^ (2 * d) → v < 2 ^ (2 * d) →
      U u = true → U v = true → esQ d isMinus (u ^^^ v) = 0) :
    let S : Fin (2 ^ (2 * d + 1)) → Bool := fun x =>
      decide (x.val % 2 = 0) || U (x.val / 2)
    (extraspecialGroup d isMinus).AP4Free S ∧
    (subsetCard S : Int) = (2 ^ (2 * d) : Int) + cardRange (2 ^ (2 * d)) U := by
  let N := 2 ^ (2 * d)
  let G := extraspecialGroup d isMinus
  let S : Fin (2 ^ (2 * d + 1)) → Bool := fun x =>
    decide (x.val % 2 = 0) || U (x.val / 2)
  have hpow : 2 ^ (2 * d + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
  constructor
  · intro ⟨a, g, m0, m1, m2, m3, _, d02, _, _, _, _⟩
    let wa := a.val / 2; let ba := a.val % 2
    let wg := g.val / 2; let bg := g.val % 2
    have hwa : wa < N := by omega
    have hwg : wg < N := by omega
    have hgg_nz : esQ d isMinus wg ≠ 0 := by
      intro h0
      apply d02
      apply Fin.ext
      have ht2 : G.mul (G.mul a g) g = G.mul a (G.mul g g) := G.mul_assoc a g g
      rw [ht2]
      have hsq : G.mul g g = G.one := by
        apply Fin.ext
        rw [extraspecial_sq_val]
        have hg_eq : g.val = 2 * wg + bg := by omega
        have hbg : bg < 2 := Nat.mod_lt _ (by decide)
        rw [hg_eq, esCocycle_ignore_bit0_l d isMinus wg bg _ hbg,
            esCocycle_ignore_bit0_r d isMinus (2 * wg) wg bg hbg]
        exact h0
      rw [hsq, G.mul_one]
    have hq1 : esQ d isMinus wg = 1 := by have := esQ_lt_two d isMinus wg; omega
    -- Compute `t2 = a * g^2 = (wa, ba ^^^ 1)` and `t3 = t1 * g^2 = (wa ^^^ wg, t1_b ^^^ 1)`!
    have hsq1 : (G.mul g g).val = 1 := by
      rw [extraspecial_sq_val]
      have hg_eq : g.val = 2 * wg + bg := by omega
      have hbg : bg < 2 := Nat.mod_lt _ (by decide)
      rw [hg_eq, esCocycle_ignore_bit0_l d isMinus wg bg _ hbg,
          esCocycle_ignore_bit0_r d isMinus (2 * wg) wg bg hbg]
      exact hq1
    have hmul1 : ∀ x : Fin (2 ^ (2 * d + 1)),
        (G.mul x (G.mul g g)).val = 2 * (x.val / 2) + ((x.val % 2) ^^^ 1) := by
      intro x
      have h := esMul_val_coords d isMinus x (G.mul g g)
      rw [hsq1] at h
      have hdiv : (1 : Nat) / 2 = 0 := rfl
      have hmod : (1 : Nat) % 2 = 1 := rfl
      have hf0 : esCocycle d isMinus (2 * (x.val / 2)) 0 = 0 := by
        unfold esCocycle; cases isMinus <;> simp [bitParity_zero']
      rw [hdiv, hmod, Nat.xor_zero, Nat.mul_zero, hf0, Nat.xor_zero] at h
      exact h
    -- Since both `x` and `x * g^2` are in `S` and have opposite parity in the same coset `x.val/2`,
    -- the odd one forces `U (x.val / 2) = true`!
    have hforceU : ∀ x : Fin (2 ^ (2 * d + 1)),
        S x = true → S (G.mul x (G.mul g g)) = true → U (x.val / 2) = true := by
      intro x hx1 hx2
      have hmv := hmul1 x
      have hlt : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hpar : x.val % 2 with
      | zero =>
        have hpar2 : (G.mul x (G.mul g g)).val % 2 = 1 := by rw [hmv, hpar, Nat.zero_xor]; omega
        have hdiv2 : (G.mul x (G.mul g g)).val / 2 = x.val / 2 := by rw [hmv, hpar, Nat.zero_xor]; omega
        dsimp [S] at hx2
        rw [hpar2, hdiv2] at hx2
        simpa using hx2
      | succ r =>
        have hr : r = 0 := by omega
        subst hr
        dsimp [S] at hx1
        rw [hpar] at hx1
        simpa using hx1
    have hUwa : U wa = true := by
      have ht2 : G.mul (G.mul a g) g = G.mul a (G.mul g g) := G.mul_assoc a g g
      rw [ht2] at m2
      exact hforceU a m0 m2
    have hUw1 : U (wa ^^^ wg) = true := by
      have ht3 : G.mul (G.mul (G.mul a g) g) g = G.mul (G.mul a g) (G.mul g g) := G.mul_assoc _ g g
      rw [ht3] at m3
      have hu := hforceU (G.mul a g) m1 m3
      have hm := esMul_val_coords d isMinus a g
      have hbit_lt : (ba ^^^ bg ^^^ esCocycle d isMinus (2 * wa) (2 * wg)) < 2 := by
        have hba : ba < 2 := Nat.mod_lt _ (by decide)
        have hbg : bg < 2 := Nat.mod_lt _ (by decide)
        have hf : esCocycle d isMinus (2 * wa) (2 * wg) < 2 := by
          unfold esCocycle
          have h0 := bitParity_lt_two' d (((2 * wa) >>> 1) &&& ((2 * wg) >>> (d + 1)))
          cases isMinus with
          | false => exact h0
          | true =>
            dsimp only
            have h1 : (((2 * wa) >>> 1) &&& 1) &&& (((2 * wg) >>> 1) &&& 1) < 2 := by
              have := Nat.and_le_left (n := ((2 * wa) >>> 1) &&& 1) (m := ((2 * wg) >>> 1) &&& 1)
              have h' : ((2 * wa) >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
              omega
            have h2 : (((2 * wa) >>> (d + 1)) &&& 1) &&& (((2 * wg) >>> (d + 1)) &&& 1) < 2 := by
              have := Nat.and_le_left (n := ((2 * wa) >>> (d + 1)) &&& 1) (m := ((2 * wg) >>> (d + 1)) &&& 1)
              have h' : ((2 * wa) >>> (d + 1)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
              omega
            exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) h0 h1) h2
        exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) hba hbg) hf
      have hdiv : (G.mul a g).val / 2 = wa ^^^ wg := by
        dsimp only [wa, ba, wg, bg] at hbit_lt ⊢
        rw [hm]; omega
      rwa [hdiv] at hu
    have hxor_eq : wa ^^^ (wa ^^^ wg) = wg := by
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hq0 := hsing wa (wa ^^^ wg) hwa (Nat.xor_lt_two_pow hwa hwg) hUwa hUw1
    rw [hxor_eq] at hq0
    exact hgg_nz hq0
  · -- Cardinality: `|S| = 2^(2d) + |U|`!
    let S' : Fin (2 * N) → Bool := fun i => S ⟨i.val, by omega⟩
    have hSc : subsetCard S = subsetCard S' := by
      unfold subsetCard
      have hfn : ∀ m1 m2 (heq : m1 = m2) (p1 : Fin m1 → Bool) (p2 : Fin m2 → Bool),
          (∀ i : Fin m1, p1 i = p2 ⟨i.val, heq ▸ i.isLt⟩) →
          ((List.finRange m1).filter p1).length = ((List.finRange m2).filter p2).length := by
        intro m1 m2 heq; subst heq; intro p1 p2 hp
        have : p1 = p2 := funext hp; rw [this]
      exact hfn _ _ hpow S S' (fun _ => rfl)
    rw [hSc, subsetCard_coset_split S']
    have hsum : (2 ^ (2 * d) : Int) + cardRange N U = sumRange N (fun w => 1 + indBool (U w)) := by
      rw [sumRange_add, sumRange_const, Int.mul_one]; simp [N, cardRange]
    rw [hsum]
    apply sumRange_congr; intro w hw
    have hw1 : 2 * w + 1 < 2 * N := by omega
    simp only [hw1, ↓reduceDIte, S', S]
    have h0 : (2 * w) % 2 = 0 := by omega
    have h1 : (2 * w + 1) % 2 = 1 := by omega
    have hd1 : (2 * w + 1) / 2 = w := by omega
    rw [h0, h1, hd1]
    simp only [decide_true, Bool.true_or, indBool]
    cases U w <;> decide

/-- **EXACT ALL-`d` THEOREM 1 (`E_d^+`)**:
    For EVERY `d ≥ 1`, `α_4(2_+^{1+2d}) = 2^(2d) + 2^d`! -/
theorem extraspecialPlus_ap4_exact (d : Nat) (hd : 1 ≤ d) :
    (extraspecialPlus d).ExactMax (2 ^ (2 * d) + 2 ^ d) := by
  refine ⟨?_, ?_⟩
  · -- Witness: `U w := decide (w < 2^d)` (`y = 0` Lagrangian subspace, size `2^d`)!
    let U : Nat → Bool := fun w => decide (w < 2 ^ d)
    have hsing : ∀ u v, u < 2 ^ (2 * d) → v < 2 ^ (2 * d) →
        U u = true → U v = true → esQ d false (u ^^^ v) = 0 := by
      intro u v _ _ hu hv
      simp only [U, decide_eq_true_eq] at hu hv
      rw [esQ_explicit]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hlt : u ^^^ v < 2 ^ d := Nat.xor_lt_two_pow hu hv
      have hsh : (u ^^^ v) >>> d = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
      rw [hsh, Nat.and_zero, bitParity_zero']
    obtain ⟨hfree, hcard⟩ := extraspecial_ap4_lower_of_singular d false U hsing
    have hUcard : cardRange (2 ^ (2 * d)) U = (2 ^ d : Int) := by
      have hle : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsplit : 2 ^ (2 * d) = 2 ^ d + (2 ^ (2 * d) - 2 ^ d) := by omega
      unfold cardRange
      rw [hsplit, sumRange_append]
      have h1 : sumRange (2 ^ d) (fun u => indBool (U u)) = (2 ^ d : Int) := by
        rw [sumRange_congr (g := fun _ => 1) (fun u hu => by simp [U, hu, indBool]),
            sumRange_const, Int.mul_one]; simp
      have h2 : sumRange (2 ^ (2 * d) - 2 ^ d) (fun j => indBool (U (2 ^ d + j))) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by
          have : ¬ (2 ^ d + j < 2 ^ d) := by omega
          simp [U, this, indBool]), sumRange_zero]
      rw [h1, h2, Int.add_zero]
    rw [hUcard] at hcard
    have hcastA : ((2 ^ (2 * d) : Nat) : Int) = (2 ^ (2 * d) : Int) := by simp
    have hcastB : ((2 ^ d : Nat) : Int) = (2 ^ d : Int) := by simp
    exact ⟨_, hfree, by omega⟩
  · simpa using extraspecial_ap4_upper d hd false

/-- **EXACT ALL-`d` THEOREM 2 (`E_d^-`)**:
    For EVERY `d ≥ 1`, `α_4(2_-^{1+2d}) = 2^(2d) + 2^(d - 1)`! -/
theorem extraspecialMinus_ap4_exact (d : Nat) (hd : 1 ≤ d) :
    (extraspecialMinus d).ExactMax (2 ^ (2 * d) + 2 ^ (d - 1)) := by
  refine ⟨?_, ?_⟩
  · -- Witness: `U w := decide (w < 2^d ∧ w % 2 = 0)` (`y = 0, x_0 = 0`, size `2^(d-1)`)!
    let U : Nat → Bool := fun w => decide (w < 2 ^ d ∧ w % 2 = 0)
    have hsing : ∀ u v, u < 2 ^ (2 * d) → v < 2 ^ (2 * d) →
        U u = true → U v = true → esQ d true (u ^^^ v) = 0 := by
      intro u v _ _ hu hv
      simp only [U, decide_eq_true_eq] at hu hv
      rw [esQ_explicit]; simp only [↓reduceIte]
      have hlt : u ^^^ v < 2 ^ d := Nat.xor_lt_two_pow hu.1 hv.1
      have hsh : (u ^^^ v) >>> d = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
      have heven : (u ^^^ v) &&& 1 = 0 := by
        rw [and_xor_left, Nat.and_one_is_mod, Nat.and_one_is_mod, hu.2, hv.2]; rfl
      rw [hsh, Nat.and_zero, bitParity_zero', heven]; rfl
    obtain ⟨hfree, hcard⟩ := extraspecial_ap4_lower_of_singular d true U hsing
    have hUcard : cardRange (2 ^ (2 * d)) U = (2 ^ (d - 1) : Int) := by
      have hle : 2 ^ d ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsplit : 2 ^ (2 * d) = 2 ^ d + (2 ^ (2 * d) - 2 ^ d) := by omega
      have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        have hd' : d = (d - 1) + 1 := by omega
        conv => lhs; rw [hd']
        rw [Nat.pow_succ, Nat.mul_comm]
      unfold cardRange
      rw [hsplit, sumRange_append]
      have h1 : sumRange (2 ^ d) (fun u => indBool (U u)) = (2 ^ (d - 1) : Int) := by
        rw [h2d, sumRange_mul_split 2 (2 ^ (d - 1))]
        rw [sumRange_congr (g := fun _ => 1) (fun j hj => by
          simp only [sumRange, Int.zero_add, Nat.add_zero]
          have h0 : 2 * j < 2 ^ d ∧ (2 * j) % 2 = 0 := by omega
          have h1' : ¬ (2 * j + 1 < 2 ^ d ∧ (2 * j + 1) % 2 = 0) := by omega
          simp [U, h0, indBool]), sumRange_const, Int.mul_one]; simp
      have h2 : sumRange (2 ^ (2 * d) - 2 ^ d) (fun j => indBool (U (2 ^ d + j))) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by
          have : ¬ (2 ^ d + j < 2 ^ d ∧ (2 ^ d + j) % 2 = 0) := by omega
          simp [U, this, indBool]), sumRange_zero]
      rw [h1, h2, Int.add_zero]
    rw [hUcard] at hcard
    have hcastA : ((2 ^ (2 * d) : Nat) : Int) = (2 ^ (2 * d) : Int) := by simp
    have hcastB : ((2 ^ (d - 1) : Nat) : Int) = (2 ^ (d - 1) : Int) := by simp
    exact ⟨_, hfree, by omega⟩
  · simpa using extraspecial_ap4_upper d hd true

/-- **Arf–Witt Exact Splitting Theorem (`∀ d ≥ 1`)**:
    `E_d^+` and `E_d^-` have identical order `2^(2d+1)`, exponent 4, center `Z_2`,
    and abelianization `F_2^{2d}`, yet their exact 4-AP extremal numbers split by
    precisely `2^(d - 1)` for every `d ≥ 1`! -/
theorem extraspecial_arf_witt_splitting (d : Nat) (hd : 1 ≤ d) :
    (extraspecialPlus d).ExactMax (2 ^ (2 * d) + 2 ^ d) ∧
    (extraspecialMinus d).ExactMax (2 ^ (2 * d) + 2 ^ (d - 1)) ∧
    (2 ^ (2 * d) + 2 ^ d) - (2 ^ (2 * d) + 2 ^ (d - 1)) = 2 ^ (d - 1) := by
  refine ⟨extraspecialPlus_ap4_exact d hd, extraspecialMinus_ap4_exact d hd, ?_⟩
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have hd' : d = (d - 1) + 1 := by omega
    conv => lhs; rw [hd']
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-! ## 6. Exact All-`d` 3-AP Extremal Law & Strict Transversal Stability -/

/-- In any 3-AP-free subset `S ⊆ E_d^±`, if coset `u` is doubled (`U2 u = true`) and
    `esQ d isMinus s = 1`, then the neighboring coset `u ^^^ s` MUST BE COMPLETELY EMPTY (`U0`)! -/
private theorem ap3Free_doubled_forces_empty_neighbor {d : Nat} (isMinus : Bool)
    (S : Fin (2 ^ (2 * d + 1)) → Bool) (hfree : AP3Free (extraspecialGroup d isMinus) S)
    {u s : Nat} (hu : u < 2 ^ (2 * d)) (hs : s < 2 ^ (2 * d)) (hq1 : esQ d isMinus s = 1)
    (h2_0 : S ⟨2 * u, by rw [Nat.pow_succ]; omega⟩ = true)
    (h2_1 : S ⟨2 * u + 1, by rw [Nat.pow_succ]; omega⟩ = true) :
    S ⟨2 * (u ^^^ s), by
      have := Nat.xor_lt_two_pow hu hs; rw [Nat.pow_succ]; omega⟩ = false ∧
    S ⟨2 * (u ^^^ s) + 1, by
      have := Nat.xor_lt_two_pow hu hs; rw [Nat.pow_succ]; omega⟩ = false := by
  let G := extraspecialGroup d isMinus
  have hpow : 2 ^ (2 * d + 1) = 2 * 2 ^ (2 * d) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hs_nz : s ≠ 0 := by intro h; subst h; rw [esQ_zero] at hq1; cases hq1
  have hu_ne : u ≠ u ^^^ s := by
    intro h
    have := congrArg (fun t => u ^^^ t) h
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
    exact hs_nz this.symm
  have hkill : ∀ b : Nat, (hb : b < 2) →
      S ⟨2 * (u ^^^ s) + b, by have := Nat.xor_lt_two_pow hu hs; omega⟩ = false := by
    intro b hb
    cases hSb : S ⟨2 * (u ^^^ s) + b, by have := Nat.xor_lt_two_pow hu hs; omega⟩ with
    | false => rfl
    | true =>
      let f := esCocycle d isMinus (2 * u) (2 * s)
      have hf_lt : f < 2 := by
        unfold f esCocycle
        have h0 := bitParity_lt_two' d (((2 * u) >>> 1) &&& ((2 * s) >>> (d + 1)))
        cases isMinus with
        | false => exact h0
        | true =>
          dsimp only
          have h1 : (((2 * u) >>> 1) &&& 1) &&& (((2 * s) >>> 1) &&& 1) < 2 := by
            have := Nat.and_le_left (n := ((2 * u) >>> 1) &&& 1) (m := ((2 * s) >>> 1) &&& 1)
            have h' : ((2 * u) >>> 1) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
            omega
          have h2 : (((2 * u) >>> (d + 1)) &&& 1) &&& (((2 * s) >>> (d + 1)) &&& 1) < 2 := by
            have := Nat.and_le_left (n := ((2 * u) >>> (d + 1)) &&& 1) (m := ((2 * s) >>> (d + 1)) &&& 1)
            have h' : ((2 * u) >>> (d + 1)) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
            omega
          exact Nat.xor_lt_two_pow (n := 1) (Nat.xor_lt_two_pow (n := 1) h0 h1) h2
      let c := b ^^^ f
      have hc_lt : c < 2 := Nat.xor_lt_two_pow (n := 1) hb hf_lt
      let a : Fin (2 ^ (2 * d + 1)) := ⟨2 * u, by omega⟩
      let g : Fin (2 ^ (2 * d + 1)) := ⟨2 * s + c, by omega⟩
      have ht1_val : (G.mul a g).val = 2 * (u ^^^ s) + b := by
        have h := esMul_val_coords d isMinus a g
        have ha1 : a.val / 2 = u := by simp [a]
        have ha2 : a.val % 2 = 0 := by simp [a]
        have hg1 : g.val / 2 = s := by dsimp [g]; omega
        have hg2 : g.val % 2 = c := by dsimp [g]; omega
        rw [ha1, ha2, hg1, hg2, Nat.zero_xor] at h
        have hcf : c ^^^ f = b := by
          dsimp [c]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        simpa [f, hcf] using h
      have ht2_val : (G.mul (G.mul a g) g).val = 2 * u + 1 := by
        rw [G.mul_assoc]
        have hgg : (G.mul g g).val = 1 := by
          rw [extraspecial_sq_val]
          dsimp [g]
          rw [esCocycle_ignore_bit0_l d isMinus s c _ hc_lt,
              esCocycle_ignore_bit0_r d isMinus (2 * s) s c hc_lt]
          exact hq1
        have h := esMul_val_coords d isMinus a (G.mul g g)
        rw [hgg] at h
        have hdiv : (1 : Nat) / 2 = 0 := rfl
        have hmod : (1 : Nat) % 2 = 1 := rfl
        have ha1 : a.val / 2 = u := by simp [a]
        have ha2 : a.val % 2 = 0 := by simp [a]
        have hf0 : esCocycle d isMinus (2 * u) 0 = 0 := by
          unfold esCocycle; cases isMinus <;> simp [bitParity_zero']
        rw [hdiv, hmod, ha1, ha2, Nat.xor_zero, Nat.zero_xor, Nat.mul_zero, hf0, Nat.xor_zero] at h
        exact h
      have hm1 : S (G.mul a g) = true := by
        have : G.mul a g = ⟨2 * (u ^^^ s) + b, by have := Nat.xor_lt_two_pow hu hs; omega⟩ := Fin.ext ht1_val
        rw [this]; exact hSb
      have hm2 : S (G.mul (G.mul a g) g) = true := by
        have : G.mul (G.mul a g) g = ⟨2 * u + 1, by omega⟩ := Fin.ext ht2_val
        rw [this]; exact h2_1
      exfalso
      exact hfree ⟨a, g, h2_0, hm1, hm2,
        fun h => by have := congrArg Fin.val h; rw [ht1_val] at this; dsimp [a] at this; omega,
        fun h => by have := congrArg Fin.val h; rw [ht2_val] at this; dsimp [a] at this; omega,
        fun h => by have := congrArg Fin.val h; rw [ht1_val, ht2_val] at this; omega⟩
  exact ⟨by simpa using hkill 0 (by decide), hkill 1 (by decide)⟩

/-- Number of non-singular elements `r(d, ±) = |{s < 2^(2d) | esQ d isMinus s = 1}|` is strictly positive
    for every `d ≥ 1` (proved in 2 lines from the exact Gauss sum!). -/
private theorem count_esQ_one_pos (d : Nat) (hd : 1 ≤ d) (isMinus : Bool) :
    0 < sumRange (2 ^ (2 * d)) (fun s => if esQ d isMinus s = 1 then 1 else 0) := by
  let N := 2 ^ (2 * d)
  have hrel : sumRange N (fun s => chi (esQ d isMinus s)) =
              (N : Int) - 2 * sumRange N (fun s => if esQ d isMinus s = 1 then 1 else 0) := by
    have hcongr : ∀ s, s < N →
        chi (esQ d isMinus s) = 1 - 2 * (if esQ d isMinus s = 1 then 1 else 0) := by
      intro s _
      have hlt := esQ_lt_two d isMinus s
      have : esQ d isMinus s = 0 ∨ esQ d isMinus s = 1 := by omega
      rcases this with h | h <;> simp [chi, h]
    rw [sumRange_congr hcongr, sumRange_sub, sumRange_const, Int.mul_one, sumRange_mul_left]
  rw [gaussSum_esQ d hd isMinus] at hrel
  dsimp only [N] at hrel
  have hlt : 2 ^ d < 2 ^ (2 * d) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hltI : (2 ^ d : Int) < ((2 ^ (2 * d) : Nat) : Int) := by
    have : ((2 ^ d : Nat) : Int) < ((2 ^ (2 * d) : Nat) : Int) := Int.ofNat_lt.mpr hlt
    simpa using this
  have h2d_pos : (0 : Int) < (2 ^ d : Int) := by
    have : (0 : Int) < ((2 ^ d : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
    simpa using this
  cases isMinus <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrel <;> omega

/-- **EXACT ALL-`d` THEOREM 3 (`α_3(E_d^±) = 2^(2d)`)**:
    For EVERY `d ≥ 1` and BOTH signs `isMinus ∈ {false, true}`,
    `α_3(2_±^{1+2d}) = 2^(2d) = |E_d^±| / 2`! -/
theorem extraspecial_ap3_exact (d : Nat) (hd : 1 ≤ d) (isMinus : Bool) :
    ExactMax3 (extraspecialGroup d isMinus) (2 ^ (2 * d)) := by
  refine ⟨extraspecial_lower3 d isMinus, ?_⟩
  intro S hfree
  let N := 2 ^ (2 * d)
  have hpow : 2 ^ (2 * d + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
  let U2 : Nat → Bool := fun w =>
    if h : 2 * w + 1 < 2 ^ (2 * d + 1) then S ⟨2 * w, by omega⟩ && S ⟨2 * w + 1, h⟩ else false
  let U0 : Nat → Bool := fun w =>
    if h : 2 * w + 1 < 2 ^ (2 * d + 1) then !(S ⟨2 * w, by omega⟩) && !(S ⟨2 * w + 1, h⟩) else false
  -- Double-count edges `(u, s)` with `U2 u = true` and `Q(s) = 1`: every target `u ^^^ s` is in `U0`!
  let r := sumRange N (fun s => if esQ d isMinus s = 1 then 1 else 0)
  have hr_pos : 0 < r := count_esQ_one_pos d hd isMinus
  have hdouble : r * cardRange N U2 ≤ r * cardRange N U0 := by
    -- LHS = ∑_{s : Q(s)=1} ∑_u 1[U2 u] ≤ ∑_{s : Q(s)=1} ∑_u 1[U0 (u ^^^ s)] = ∑_{s : Q(s)=1} |U0| = RHS!
    have hL : r * cardRange N U2 =
        sumRange N (fun s => (if esQ d isMinus s = 1 then 1 else 0) * sumRange N (fun u => indBool (U2 u))) := by
      rw [sumRange_mul_right]; rfl
    have hR : r * cardRange N U0 =
        sumRange N (fun s => (if esQ d isMinus s = 1 then 1 else 0) * sumRange N (fun u => indBool (U0 (u ^^^ s)))) := by
      rw [← sumRange_mul_right]
      apply sumRange_congr; intro s hs
      rw [sumRange_xor_shift (2 * d) s hs (fun v => indBool (U0 v))]
      rfl
    rw [hL, hR]
    apply sumRange_le; intro s hs
    by_cases hq1 : esQ d isMinus s = 1
    · simp only [hq1, ↓reduceIte, Int.one_mul]
      apply sumRange_le; intro u hu
      cases hUu : U2 u with
      | false => simp only [indBool]; cases U0 (u ^^^ s) <;> decide
      | true =>
        have hu1 : 2 * u + 1 < 2 ^ (2 * d + 1) := by omega
        simp only [U2, hu1, ↓reduceDIte, Bool.and_eq_true] at hUu
        have ⟨hf0, hf1⟩ := ap3Free_doubled_forces_empty_neighbor isMinus S hfree hu hs hq1 hUu.1 hUu.2
        have hne1 : 2 * (u ^^^ s) + 1 < 2 ^ (2 * d + 1) := by
          have := Nat.xor_lt_two_pow hu hs; omega
        have hU0_true : U0 (u ^^^ s) = true := by
          simp only [U0, hne1, ↓reduceDIte, hf0, hf1]; decide
        simp [hU0_true, indBool]
    · simp [hq1]
  have hU2_le_U0 : cardRange N U2 ≤ cardRange N U0 := by
    by_cases hle : cardRange N U2 ≤ cardRange N U0
    · exact hle
    · exfalso
      have hlt : cardRange N U0 < cardRange N U2 := by omega
      have := Int.mul_lt_mul_of_pos_left hlt hr_pos
      omega
  -- `|S| = N + |U2| - |U0| ≤ N`!
  have hcard_eq : (subsetCard S : Int) = (N : Int) + cardRange N U2 - cardRange N U0 := by
    let S' : Fin (2 * N) → Bool := fun i => S ⟨i.val, by omega⟩
    have hSc : subsetCard S = subsetCard S' := by
      unfold subsetCard
      have hfn : ∀ m1 m2 (heq : m1 = m2) (p1 : Fin m1 → Bool) (p2 : Fin m2 → Bool),
          (∀ i : Fin m1, p1 i = p2 ⟨i.val, heq ▸ i.isLt⟩) →
          ((List.finRange m1).filter p1).length = ((List.finRange m2).filter p2).length := by
        intro m1 m2 heq; subst heq; intro p1 p2 hp
        have : p1 = p2 := funext hp; rw [this]
      exact hfn _ _ hpow S S' (fun _ => rfl)
    rw [hSc, subsetCard_coset_split S']
    have hsum : (N : Int) + cardRange N U2 - cardRange N U0 =
                sumRange N (fun w => 1 + indBool (U2 w) - indBool (U0 w)) := by
      rw [sumRange_sub, sumRange_add, sumRange_const, Int.mul_one]; rfl
    rw [hsum]
    apply sumRange_congr; intro w hw
    have hw1 : 2 * w + 1 < 2 * N := by omega
    have hw1' : 2 * w + 1 < 2 ^ (2 * d + 1) := by omega
    simp only [hw1, hw1', ↓reduceDIte, S', U2, U0]
    cases S ⟨2 * w, by omega⟩ <;> cases S ⟨2 * w + 1, hw1'⟩ <;> decide
  omega

/-- Existence of a `Q^±`-triangle `(s1, s2)` (`Q(s1) = Q(s2) = Q(s1 ^^^ s2) = 1`)
    for ALL `d ≥ 1` on `E_d^-` and ALL `d ≥ 2` on `E_d^+`! -/
private theorem exists_esQ_triangle (d : Nat) (isMinus : Bool)
    (hcond : (isMinus = true ∧ 1 ≤ d) ∨ (isMinus = false ∧ 2 ≤ d)) :
    ∃ s1 s2 : Nat, s1 < 2 ^ (2 * d) ∧ s2 < 2 ^ (2 * d) ∧
      esQ d isMinus s1 = 1 ∧ esQ d isMinus s2 = 1 ∧ esQ d isMinus (s1 ^^^ s2) = 1 := by
  rcases hcond with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · -- `E_d^-`, `d ≥ 1`: `s1 = 1` (`x_0 = 1`), `s2 = 2^d` (`y_0 = 1`), `s1 ^^^ s2 = 1 + 2^d`!
    refine ⟨1, 2 ^ d,
      Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.pow_lt_pow_right (by decide) (by omega), ?_, ?_, ?_⟩
    · rw [esQ_explicit]; simp only [↓reduceIte]
      have hsh : (1 : Nat) >>> d = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd))
      rw [hsh, Nat.and_zero, bitParity_zero']; decide
    · rw [esQ_explicit]; simp only [↓reduceIte]
      have hsh : (2 ^ d) >>> d = 1 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.pow_pos (by decide))]
      have hlow : (2 ^ d) &&& 1 = 0 := by
        rw [Nat.and_one_is_mod]
        have : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [hsh, hlow, bitParity_zero']; decide
    · rw [esQ_explicit]; simp only [↓reduceIte]
      have h1_lt : 1 < 2 ^ d := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
      have hxor : 1 ^^^ 2 ^ d = 2 ^ d + 1 := by
        rw [Nat.xor_comm, ← two_pow_add_eq_xor h1_lt]
      rw [hxor]
      have hsh : (2 ^ d + 1) >>> d = 1 := by
        rw [Nat.shiftRight_eq_div_pow]
        have := Nat.add_mul_div_left 1 1 (Nat.pow_pos (a := 2) (n := d) (by decide))
        rw [Nat.div_eq_of_lt h1_lt] at this
        simpa [Nat.add_comm] using this
      have hlow : (2 ^ d + 1) &&& 1 = 1 := by
        rw [Nat.and_one_is_mod]
        have : 2 ^ d = 2 * 2 ^ (d - 1) := by
          have : d = (d - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hbp1 : bitParity d 1 = 1 := by simpa using bitParity_two_pow (k := d) (j := 0) (by omega)
      rw [hsh, hlow, hbp1]; decide
  · -- `E_d^+`, `d ≥ 2`: `s1 = 1 + 2^d` (`x_0=y_0=1`), `s2 = 3 + 2^(d+1)` (`x_0=x_1=y_1=1`),
    -- `s1 ^^^ s2 = 2 + 2^d + 2^(d+1)` (`x_1=y_0=y_1=1`) — all three have `⟨x, y⟩ = 1`!
    let s1 := 1 ||| (2 ^ d)
    let s2 := 3 ||| (2 ^ (d + 1))
    have h4 : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := rfl
           _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have h4_2d : 4 ≤ 2 ^ (2 * d) :=
      Nat.le_trans h4 (Nat.pow_le_pow_right (by decide) (by omega))
    have hs1_lt : s1 < 2 ^ (2 * d) :=
      Nat.or_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))
    have hs2_lt : s2 < 2 ^ (2 * d) :=
      Nat.or_lt_two_pow (by omega) (Nat.pow_lt_pow_right (by decide) (by omega))
    -- Helper: evaluate `bitParity d (w &&& (w >>> d))` by reducing `w &&& (w >>> d)` to a single power of 2!
    have hshift_or : ∀ a b : Nat, (a ||| b) >>> d = (a >>> d) ||| (b >>> d) := by
      intro a b; apply Nat.eq_of_testBit_eq; intro i
      simp [Nat.testBit_shiftRight, Nat.testBit_or]
    have hshift_pow : ∀ j : Nat, (2 ^ (d + j)) >>> d = 2 ^ j := by
      intro j; rw [Nat.shiftRight_eq_div_pow, Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have hshift_lt : ∀ a : Nat, a < 2 ^ d → a >>> d = 0 := by
      intro a ha; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt ha
    refine ⟨s1, s2, hs1_lt, hs2_lt, ?_, ?_, ?_⟩
    · rw [esQ_explicit]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh : s1 >>> d = 1 := by
        dsimp [s1]; rw [hshift_or, hshift_lt 1 (by omega), Nat.zero_or]
        simpa using hshift_pow 0
      have hand : s1 &&& 1 = 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          dsimp [s1]; rw [Nat.testBit_and, Nat.testBit_or]
          have h1 : (1 : Nat).testBit 0 = true := rfl; rw [h1]; rfl
        | succ i' =>
          rw [Nat.testBit_and]; have h1 : (1 : Nat).testBit (i' + 1) = false := by simp [Nat.testBit_succ]
          rw [h1]; simp
      rw [hsh, hand]; simpa using bitParity_two_pow (k := d) (j := 0) (by omega)
    · rw [esQ_explicit]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh : s2 >>> d = 2 := by
        dsimp [s2]; rw [hshift_or, hshift_lt 3 (by omega), Nat.zero_or]
        simpa using hshift_pow 1
      have hand : s2 &&& 2 = 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and]
        by_cases hi : i = 1
        · subst hi; dsimp [s2]; rw [Nat.testBit_or]
          have h3 : (3 : Nat).testBit 1 = true := rfl
          rw [h3]; rfl
        · have h2 : (2 : Nat).testBit i = false := by
            rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow]; simp [show 1 ≠ i by omega]
          rw [h2]; simp
      rw [hsh, hand]; simpa using bitParity_two_pow (k := d) (j := 1) (by omega)
    · rw [esQ_explicit]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsh : (s1 ^^^ s2) >>> d = 3 := by
        rw [shiftRight_xor']
        have h1 : s1 >>> d = 1 := by
          dsimp [s1]; rw [hshift_or, hshift_lt 1 (by omega), Nat.zero_or]; simpa using hshift_pow 0
        have h2 : s2 >>> d = 2 := by
          dsimp [s2]; rw [hshift_or, hshift_lt 3 (by omega), Nat.zero_or]; simpa using hshift_pow 1
        rw [h1, h2]; decide
      have hand : (s1 ^^^ s2) &&& 3 = 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_xor]
        cases i with
        | zero =>
          dsimp [s1, s2]; rw [Nat.testBit_or, Nat.testBit_or]
          have hd0 : (2 ^ d).testBit 0 = false := by rw [Nat.testBit_two_pow]; simp [show d ≠ 0 by omega]
          have hd1 : (2 ^ (d + 1)).testBit 0 = false := by rw [Nat.testBit_two_pow]; simp
          rw [hd0, hd1]; decide
        | succ i' =>
          cases i' with
          | zero =>
            dsimp [s1, s2]; rw [Nat.testBit_or, Nat.testBit_or]
            have hd0 : (2 ^ d).testBit 1 = false := by rw [Nat.testBit_two_pow]; simp [show d ≠ 1 by omega]
            have hd1 : (2 ^ (d + 1)).testBit 1 = false := by rw [Nat.testBit_two_pow]; simp [show d ≠ 0 by omega]
            rw [hd0, hd1]; decide
          | succ i'' =>
            have h3 : (3 : Nat).testBit (i'' + 2) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            have h2 : (2 : Nat).testBit (i'' + 2) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
                (Nat.pow_le_pow_right (by decide) (by omega)))
            rw [h3, h2]; simp
      rw [hsh, hand]; simpa using bitParity_two_pow (k := d) (j := 1) (by omega)

/-- **STRICT TRANSVERSAL STABILITY THEOREM**:
    For EVERY `d ≥ 1` on `E_d^-` and EVERY `d ≥ 2` on `E_d^+`, EVERY maximum 3-AP-free subset
    `S` of cardinality `2^(2d)` is strictly a `z`-transversal (`∀ x, S (x * z) = !(S x)`)! -/
theorem extraspecial_ap3_transversal_stability (d : Nat) (isMinus : Bool)
    (hcond : (isMinus = true ∧ 1 ≤ d) ∨ (isMinus = false ∧ 2 ≤ d))
    (S : Fin (2 ^ (2 * d + 1)) → Bool)
    (hfree : AP3Free (extraspecialGroup d isMinus) S)
    (hmax : subsetCard S = 2 ^ (2 * d)) :
    let G := extraspecialGroup d isMinus
    let z : Fin (2 ^ (2 * d + 1)) := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
    ∀ x : Fin (2 ^ (2 * d + 1)), S (G.mul x z) = !(S x) := by
  intro G z
  let N := 2 ^ (2 * d)
  have hd : 1 ≤ d := by rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hpow : 2 ^ (2 * d + 1) = 2 * N := by rw [Nat.pow_succ, Nat.mul_comm]
  let U2 : Nat → Bool := fun w =>
    if h : 2 * w + 1 < 2 ^ (2 * d + 1) then S ⟨2 * w, by omega⟩ && S ⟨2 * w + 1, h⟩ else false
  let U0 : Nat → Bool := fun w =>
    if h : 2 * w + 1 < 2 ^ (2 * d + 1) then !(S ⟨2 * w, by omega⟩) && !(S ⟨2 * w + 1, h⟩) else false
  -- First, `|S| = N + |U2| - |U0| = N` forces `|U2| = |U0|`.
  have hcard_eq : (subsetCard S : Int) = (N : Int) + cardRange N U2 - cardRange N U0 := by
    let S' : Fin (2 * N) → Bool := fun i => S ⟨i.val, by omega⟩
    have hSc : subsetCard S = subsetCard S' := by
      unfold subsetCard
      have hfn : ∀ m1 m2 (heq : m1 = m2) (p1 : Fin m1 → Bool) (p2 : Fin m2 → Bool),
          (∀ i : Fin m1, p1 i = p2 ⟨i.val, heq ▸ i.isLt⟩) →
          ((List.finRange m1).filter p1).length = ((List.finRange m2).filter p2).length := by
        intro m1 m2 heq; subst heq; intro p1 p2 hp
        have : p1 = p2 := funext hp; rw [this]
      exact hfn _ _ hpow S S' (fun _ => rfl)
    rw [hSc, subsetCard_coset_split S']
    have hsum : (N : Int) + cardRange N U2 - cardRange N U0 =
                sumRange N (fun w => 1 + indBool (U2 w) - indBool (U0 w)) := by
      rw [sumRange_sub, sumRange_add, sumRange_const, Int.mul_one]; rfl
    rw [hsum]
    apply sumRange_congr; intro w hw
    have hw1 : 2 * w + 1 < 2 * N := by omega
    have hw1' : 2 * w + 1 < 2 ^ (2 * d + 1) := by omega
    simp only [hw1, hw1', ↓reduceDIte, S', U2, U0]
    cases S ⟨2 * w, by omega⟩ <;> cases S ⟨2 * w + 1, hw1'⟩ <;> decide
  have hU_eq : cardRange N U2 = cardRange N U0 := by omega
  -- For EVERY `s < N` with `Q(s) = 1`, `U2 u = true → U0 (u ^^^ s) = true`,
  -- AND since `|U2| = |U0|`, the converse ALSO holds: `U0 v = true → U2 (v ^^^ s) = true`!
  have hstep_fwd : ∀ u s, u < N → s < N → esQ d isMinus s = 1 → U2 u = true → U0 (u ^^^ s) = true := by
    intro u s hu hs hq1 hUu
    have hu1 : 2 * u + 1 < 2 ^ (2 * d + 1) := by omega
    simp only [U2, hu1, ↓reduceDIte, Bool.and_eq_true] at hUu
    have ⟨hf0, hf1⟩ := ap3Free_doubled_forces_empty_neighbor isMinus S hfree hu hs hq1 hUu.1 hUu.2
    have hne1 : 2 * (u ^^^ s) + 1 < 2 ^ (2 * d + 1) := by have := Nat.xor_lt_two_pow hu hs; omega
    simp only [U0, hne1, ↓reduceDIte, hf0, hf1]; decide
  have hstep_bwd : ∀ v s, v < N → s < N → esQ d isMinus s = 1 → U0 v = true → U2 (v ^^^ s) = true := by
    intro v s hv hs hq1 hUv
    -- `∑_u (1[U0 (u ^^^ s)] - 1[U2 u]) = |U0| - |U2| = 0`, and every summand is `≥ 0`, so EVERY summand is `0`!
    have hsum0 : sumRange N (fun u => indBool (U0 (u ^^^ s)) - indBool (U2 u)) = 0 := by
      rw [sumRange_sub, sumRange_xor_shift (2 * d) s hs (fun w => indBool (U0 w))]
      change cardRange N U0 - cardRange N U2 = 0
      omega
    have hnonneg : ∀ u, u < N → 0 ≤ indBool (U0 (u ^^^ s)) - indBool (U2 u) := by
      intro u hu
      cases hUu : U2 u
      · simp only [indBool]; cases U0 (u ^^^ s) <;> decide
      · rw [hstep_fwd u s hu hs hq1 hUu]; decide
    -- If `U2 (v ^^^ s) = false`, then at `u0 = v ^^^ s` the summand is `1`, contradicting `hsum0 = 0`!
    cases hvs : U2 (v ^^^ s) with
    | true => rfl
    | false =>
      have hu0_lt : v ^^^ s < N := Nat.xor_lt_two_pow hv hs
      have hge1 : 1 ≤ sumRange N (fun u => indBool (U0 (u ^^^ s)) - indBool (U2 u)) := by
        have hle : sumRange N (fun u => if u = v ^^^ s then (1 : Int) else 0) ≤
                   sumRange N (fun u => indBool (U0 (u ^^^ s)) - indBool (U2 u)) := by
          apply sumRange_le; intro u hu
          by_cases heq : u = v ^^^ s
          · subst heq
            have hxor : (v ^^^ s) ^^^ s = v := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
            simp only [↓reduceIte, hxor, hUv, hvs, indBool]; decide
          · simp only [heq, ↓reduceIte]; exact hnonneg u hu
        rw [sumRange_single hu0_lt] at hle
        exact hle
      omega
  -- Now use our `Q^±`-triangle `(s1, s2)` to prove `U2` is COMPLETELY EMPTY!
  obtain ⟨s1, s2, hs1_lt, hs2_lt, hq1, hq2, hq12⟩ := exists_esQ_triangle d isMinus hcond
  have hU2_empty : ∀ u, u < N → U2 u = false := by
    intro u hu
    cases hUu : U2 u with
    | false => rfl
    | true =>
      have hv : U0 (u ^^^ s1) = true := hstep_fwd u s1 hu hs1_lt hq1 hUu
      have hw : U2 ((u ^^^ s1) ^^^ s2) = true :=
        hstep_bwd (u ^^^ s1) s2 (Nat.xor_lt_two_pow hu hs1_lt) hs2_lt hq2 hv
      have hcontra : U0 (u ^^^ (s1 ^^^ s2)) = true :=
        hstep_fwd u (s1 ^^^ s2) hu (Nat.xor_lt_two_pow hs1_lt hs2_lt) hq12 hUu
      rw [← Nat.xor_assoc] at hcontra
      have hlt : 2 * ((u ^^^ s1) ^^^ s2) + 1 < 2 ^ (2 * d + 1) := by
        have := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hu hs1_lt) hs2_lt; omega
      simp only [U2, U0, hlt, ↓reduceDIte] at hw hcontra
      cases hS0 : S ⟨2 * ((u ^^^ s1) ^^^ s2), by omega⟩ <;>
      cases hS1 : S ⟨2 * ((u ^^^ s1) ^^^ s2) + 1, hlt⟩ <;> simp [hS0, hS1] at hw hcontra
  -- Hence `|U0| = |U2| = 0`, so `U0` is ALSO completely empty!
  have hU0_zero : cardRange N U0 = 0 := by
    have h2 : cardRange N U2 = 0 := by
      unfold cardRange
      rw [sumRange_congr (g := fun _ => 0) (fun u hu => by rw [hU2_empty u hu]; rfl), sumRange_zero]
    omega
  have hU0_empty : ∀ u, u < N → U0 u = false := by
    intro u hu
    cases hUu : U0 u with
    | false => rfl
    | true =>
      have hge1 : 1 ≤ cardRange N U0 := by
        have hle : sumRange N (fun w => if w = u then (1 : Int) else 0) ≤ cardRange N U0 := by
          apply sumRange_le; intro w _
          by_cases heq : w = u
          · subst heq; simp [hUu, indBool]
          · simp only [heq, ↓reduceIte]; cases U0 w <;> decide
        rw [sumRange_single hu] at hle; exact hle
      omega
  -- Conclude `S (G.mul x z) = !(S x)` for every `x`!
  intro x
  let w := x.val / 2
  have hw : w < N := by omega
  have hw1 : 2 * w + 1 < 2 ^ (2 * d + 1) := by omega
  have hU2w := hU2_empty w hw
  have hU0w := hU0_empty w hw
  simp only [U2, U0, hw1, ↓reduceDIte] at hU2w hU0w
  have hmulz : (G.mul x z).val = 2 * w + ((x.val % 2) ^^^ 1) := by
    have h := esMul_val_coords d isMinus x z
    have hz1 : z.val / 2 = 0 := by simp [z]
    have hz2 : z.val % 2 = 1 := by simp [z]
    have hf0 : esCocycle d isMinus (2 * w) 0 = 0 := by
      unfold esCocycle; cases isMinus <;> simp [bitParity_zero']
    rw [hz1, hz2, Nat.xor_zero, Nat.mul_zero, hf0, Nat.xor_zero] at h
    exact h
  have hxpar : x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hpar : x.val % 2 with
  | zero =>
    have hx_eq : x = ⟨2 * w, by omega⟩ := Fin.ext (show x.val = 2 * w by omega)
    have hxz_eq : G.mul x z = ⟨2 * w + 1, hw1⟩ := Fin.ext (by rw [hmulz, hpar]; rfl)
    have hS1 : S (G.mul x z) = S ⟨2 * w + 1, hw1⟩ := congrArg S hxz_eq
    have hS0 : S x = S ⟨2 * w, by omega⟩ := congrArg S hx_eq
    rw [hS1, hS0]
    cases h0 : S ⟨2 * w, by omega⟩ <;> cases h1 : S ⟨2 * w + 1, hw1⟩ <;>
      simp [h0, h1] at hU2w hU0w ⊢
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    have hx_eq : x = ⟨2 * w + 1, hw1⟩ := Fin.ext (show x.val = 2 * w + 1 by omega)
    have hxz_eq : G.mul x z = ⟨2 * w, by omega⟩ := Fin.ext (by rw [hmulz, hpar]; rfl)
    have hS1 : S (G.mul x z) = S ⟨2 * w, by omega⟩ := congrArg S hxz_eq
    have hS0 : S x = S ⟨2 * w + 1, hw1⟩ := congrArg S hx_eq
    rw [hS1, hS0]
    cases h0 : S ⟨2 * w, by omega⟩ <;> cases h1 : S ⟨2 * w + 1, hw1⟩ <;>
      simp [h0, h1] at hU2w hU0w ⊢

/-- **Sharpness of `d ≥ 2` in Transversal Stability**:
    On `D_8 = E_1^+`, there exists a maximum 3-AP-free subset of size `4` (`{(0,0),(0,1),(1,0),(2,0)}`,
    mask `0x17`) that is NOT a `z`-transversal! -/
theorem d8_non_transversal_max3 :
    let G := extraspecialPlus 1
    let z : Fin 8 := ⟨1, by decide⟩
    ∃ S : Fin 8 → Bool,
      AP3Free G S ∧ subsetCard S = 4 ∧ ¬ (∀ x : Fin 8, S (G.mul x z) = !(S x)) := by
  let S : Fin 8 → Bool := fun i => (0x17 : Nat).testBit i.val
  have hchk : checkMaskAP3 (extraspecialPlus 1) 0x17 = true := by decide
  have hfree : AP3Free (extraspecialPlus 1) S := by
    intro ⟨a, g, m0, m1, m2, d01, d02, d12⟩
    unfold checkMaskAP3 at hchk
    have h1 := List.all_eq_true.mp hchk a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 g (List.mem_finRange g)
    dsimp only at h2
    dsimp only [S] at m0 m1 m2
    have hb01 : (a != (extraspecialPlus 1).mul a g) = true := bne_iff_ne.mpr d01
    have hb02 : (a != (extraspecialPlus 1).mul ((extraspecialPlus 1).mul a g) g) = true := bne_iff_ne.mpr d02
    have hb12 : ((extraspecialPlus 1).mul a g != (extraspecialPlus 1).mul ((extraspecialPlus 1).mul a g) g) = true := bne_iff_ne.mpr d12
    simp only [hb01, hb02, hb12, Bool.and_self, ↓reduceIte, m0, m1, m2] at h2
    cases h2
  refine ⟨S, hfree, by decide, ?_⟩
  intro htrans
  have h0 := htrans ⟨0, by decide⟩
  revert h0; decide

/-! ## 7. Real `d`-Qubit Pauli Stabilizer Isomorphism & Concrete Order-8, 32, 128, 512 Optima -/

/-- **Real `d`-Qubit Pauli Stabilizer Isomorphism (`E_d^+`)**:
    In the `d`-qubit real Pauli group `E_d^+ = 2_+^{1+2d}`, an element `g = (w, b)` corresponds
    to the Pauli operator `(-1)^b · X^{x_w} Z^{y_w}` (`x_w = w % 2^d`, `y_w = w >>> d`).
    - `esQ d false w = 0` iff `⟨x_w, y_w⟩ = 0 (mod 2)` (even number of `Y = i X Z` factors,
      i.e., the Pauli matrix is **real symmetric** and has square `+I`).
    - `esB d u v = 0` iff the Pauli operators `X^{x_u} Z^{y_u}` and `X^{x_v} Z^{y_v}` **commute**!
    Therefore, for EVERY 4-AP-free subset `S ⊆ E_d^+` containing the central pair `{(0,0),(0,1)}`,
    its doubled-coset core `U_2(S)` consists purely of **mutually commuting real symmetric `d`-qubit
    Pauli operators**, of size `≤ 2^d` (attaining `2^d` iff it is a maximal real stabilizer group)! -/
theorem extraspecialPlus_doubled_core_real_commuting {d : Nat} (hd : 1 ≤ d)
    (S : Fin (2 ^ (2 * d + 1)) → Bool) (hfree : (extraspecialPlus d).AP4Free S)
    (h0_0 : S ⟨0, Nat.pow_pos (by decide)⟩ = true)
    (h0_1 : S ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))⟩ = true) :
    let N := 2 ^ (2 * d)
    let U2 : Nat → Bool := fun w =>
      if h : 2 * w + 1 < 2 ^ (2 * d + 1) then S ⟨2 * w, by omega⟩ && S ⟨2 * w + 1, h⟩ else false
    (∀ u, u < N → U2 u = true → esQ d false u = 0) ∧
    (∀ u v, u < N → v < N → U2 u = true → U2 v = true → esB d u v = 0) ∧
    cardRange N U2 ≤ (2 ^ d : Int) := by
  intro N U2
  have hsing := ap4Free_doubled_core_singular false S hfree
  have hU2_0 : U2 0 = true := by
    have h1 : 2 * 0 + 1 < 2 ^ (2 * d + 1) :=
      Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [U2, h1, ↓reduceDIte, h0_0, h0_1]; rfl
  have hreal : ∀ u, u < N → U2 u = true → esQ d false u = 0 := fun u hu hUu => by
    simpa using hsing u 0 hu (Nat.pow_pos (by decide)) hUu hU2_0
  refine ⟨hreal, ?_, ?_⟩
  · intro u v hu hv hUu hUv
    have hpol := esQ_polar d false u v
    rw [hsing u v hu hv hUu hUv, hreal u hu hUu, hreal v hv hUv, Nat.xor_zero, Nat.zero_xor] at hpol
    exact hpol.symm
  · simpa using singular_clique_bound hd false U2 hsing

-- Concrete named corollaries for Orders 8, 32, 128, and 512:

theorem exact_D8_ap3 : ExactMax3 (extraspecialPlus 1) 4 := extraspecial_ap3_exact 1 (by decide) false
theorem exact_D8_ap4 : (extraspecialPlus 1).ExactMax 6 := extraspecialPlus_ap4_exact 1 (by decide)
theorem exact_Q8_ap3_allD : ExactMax3 (extraspecialMinus 1) 4 := extraspecial_ap3_exact 1 (by decide) true
theorem exact_Q8_ap4_allD : (extraspecialMinus 1).ExactMax 5 := extraspecialMinus_ap4_exact 1 (by decide)

theorem exact_E2Plus_order32_ap3 : ExactMax3 (extraspecialPlus 2) 16 := extraspecial_ap3_exact 2 (by decide) false
theorem exact_E2Minus_order32_ap3 : ExactMax3 (extraspecialMinus 2) 16 := extraspecial_ap3_exact 2 (by decide) true
theorem exact_E2Plus_order32_ap4 : (extraspecialPlus 2).ExactMax 20 := extraspecialPlus_ap4_exact 2 (by decide)
theorem exact_E2Minus_order32_ap4 : (extraspecialMinus 2).ExactMax 18 := extraspecialMinus_ap4_exact 2 (by decide)

/-- Kernel-proved exact Order-128 non-abelian AP-free optima (`priority: unverified`):
    `α_3(E_3^±) = 64`, `α_4(E_3^+) = 72`, `α_4(E_3^-) = 68`. -/
theorem exact_E3Plus_order128_ap3 : ExactMax3 (extraspecialPlus 3) 64 := extraspecial_ap3_exact 3 (by decide) false
theorem exact_E3Minus_order128_ap3 : ExactMax3 (extraspecialMinus 3) 64 := extraspecial_ap3_exact 3 (by decide) true
theorem exact_E3Plus_order128_ap4 : (extraspecialPlus 3).ExactMax 72 := extraspecialPlus_ap4_exact 3 (by decide)
theorem exact_E3Minus_order128_ap4 : (extraspecialMinus 3).ExactMax 68 := extraspecialMinus_ap4_exact 3 (by decide)

/-- Kernel-proved exact Order-512 non-abelian AP-free optima (`priority: unverified`):
    `α_3(E_4^±) = 256`, `α_4(E_4^+) = 272`, `α_4(E_4^-) = 264`. -/
theorem exact_E4Plus_order512_ap3 : ExactMax3 (extraspecialPlus 4) 256 := extraspecial_ap3_exact 4 (by decide) false
theorem exact_E4Minus_order512_ap3 : ExactMax3 (extraspecialMinus 4) 256 := extraspecial_ap3_exact 4 (by decide) true
theorem exact_E4Plus_order512_ap4 : (extraspecialPlus 4).ExactMax 272 := extraspecialPlus_ap4_exact 4 (by decide)
theorem exact_E4Minus_order512_ap4 : (extraspecialMinus 4).ExactMax 264 := extraspecialMinus_ap4_exact 4 (by decide)

end ExtraspecialExactArfWitt
