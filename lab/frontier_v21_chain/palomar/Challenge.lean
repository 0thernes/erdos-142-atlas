-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Zero-Import Challenge Specification — 4-Track Erdős #142 Frontier Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal problem specifications for the Palomar Registry contract,
packaging four unconditional frontier theorems under strictly standard Lean 4.35.0 axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`):

1. **Challenge 1 (`Challenge_Lasserre3_H4_LinearBarrier`):**
   Order-3 Lasserre / degree-6 SoS linear blindness on `H_4(N)` for ALL `N : Nat`:
   `L_3^+(H_4(N)) ≥ N / 65`.
2. **Challenge 2 (`Challenge_Lasserre2_CapSet_ExponentialBarrier`):**
   Order-2 Lasserre / degree-4 SoS exponential cap-set barrier on `H_3(F_3^n)` for ALL `n : Nat`:
   `L_2^+(H_3(F_3^n)) ≥ 3^(n-1)` and exact integer gap `2756^n < 1000^n * 3^(n-1)` (`∀ n ≥ 14`).
3. **Challenge 3 (`Challenge_Extraspecial_ArfWitt_Exact`):**
   Exact all-`d` Arf–Witt classification of extraspecial 2-groups `E_d^± = 2_±^{1+2d}` (`∀ d ≥ 1`):
   `α_4(E_d^+) = 2^(2d) + 2^d`, `α_4(E_d^-) = 2^(2d) + 2^(d-1)`, `α_3(E_d^±) = 2^(2d)`.
4. **Challenge 4 (`Challenge_Sat3_Cyclic_And_Interval_ThetaSqrt`):**
   Universal all-`m` cyclic `s_3(Z/mZ) < 2√m`, all-`N` interval `s_3([0, N)) < √(6N)`,
   universal lower bound `2N ≤ 3|A|^2`, and infinite sharp Cantor sequence `2|A|^2 < 3 N_n`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierV22

/-! ## Common Constructive Helpers -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange N (fun b => sumRange b (fun a => f a b))

def sumTriples (N : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c)))

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

def unionList : List Nat → List Nat → List Nat
  | [], L => L
  | x :: xs, L => insertSorted x (unionList xs L)

/-! ## Challenge 1. Order-3 Lasserre / Degree-6 SoS Barrier on `H_4(N)` -/

inductive Row3 where
  | empty : Row3
  | s1 (a : Nat) : Row3
  | s2 (a b : Nat) : Row3
  | s3 (a b c : Nat) : Row3
  deriving DecidableEq

def row3Elems : Row3 → List Nat
  | .empty => []
  | .s1 a => [a]
  | .s2 a b => [a, b]
  | .s3 a b c => [a, b, c]

def unionRow3 (u w : Row3) : List Nat := unionList (row3Elems u) (row3Elems w)

def sumRows3 (N : Nat) (f : Row3 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.s1 i)) +
  sumPairs N (fun a b => f (.s2 a b)) +
  sumTriples N (fun a b c => f (.s3 a b c))

def Has4APList (L : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a ∈ L ∧ (a + d) ∈ L ∧ (a + 2 * d) ∈ L ∧ (a + 3 * d) ∈ L

def quadL3 (N : Nat) (μ : List Nat → Int) (v : Row3 → Int) : Int :=
  sumRows3 N (fun u => sumRows3 N (fun w => v u * v w * μ (unionRow3 u w)))

structure FeasibleL3H4 (N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  posD : 0 < D
  norm : μ [] = D
  vanish4AP : ∀ L : List Nat, Has4APList L → μ L = 0
  psd : ∀ v : Row3 → Int, 0 ≤ quadL3 N μ v

def Challenge_Lasserre3_H4_LinearBarrier : Prop :=
  ∀ N : Nat, ∃ (D : Int) (μ : List Nat → Int),
    FeasibleL3H4 N D μ ∧
    (∀ L : List Nat, 0 ≤ μ L) ∧
    65 * sumRange N (fun i => μ [i]) = (N : Int) * D

/-! ## Challenge 2. Order-2 Lasserre / Degree-4 SoS Exponential Cap-Set Barrier on `F_3^n` -/

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % 3 + b % 3) % 3) + 3 * f3Add n (a / 3) (b / 3)

def IsAffineLineF3 (n a b c : Nat) : Prop :=
  a < 3 ^ n ∧ b < 3 ^ n ∧ c < 3 ^ n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f3Add n (f3Add n a b) c = 0

inductive Row2 where
  | empty : Row2
  | one (i : Nat) : Row2
  | two (a b : Nat) : Row2
  deriving DecidableEq

def row2Elems : Row2 → List Nat
  | .empty => []
  | .one i => [i]
  | .two a b => [a, b]

def unionRow2 (u w : Row2) : List Nat := unionList (row2Elems u) (row2Elems w)

def sumRows2 (N : Nat) (f : Row2 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.one i)) + sumPairs N (fun a b => f (.two a b))

def HasLineF3List (n : Nat) (L : List Nat) : Prop :=
  ∃ a b c : Nat, a ∈ L ∧ b ∈ L ∧ c ∈ L ∧ IsAffineLineF3 n a b c

def quadL2 (N : Nat) (μ : List Nat → Int) (v : Row2 → Int) : Int :=
  sumRows2 N (fun u => sumRows2 N (fun w => v u * v w * μ (unionRow2 u w)))

structure FeasibleL2F3 (n : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  posD : 0 < D
  norm : μ [] = D
  vanishLine : ∀ L : List Nat, HasLineF3List n L → μ L = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 (3 ^ n) μ v

def Challenge_Lasserre2_CapSet_ExponentialBarrier : Prop :=
  (∀ n : Nat, ∃ (D : Int) (μ : List Nat → Int),
    FeasibleL2F3 n D μ ∧
    (∀ L : List Nat, 0 ≤ μ L) ∧
    3 * sumRange (3 ^ n) (fun x => μ [x]) = ((3 ^ n : Nat) : Int) * D) ∧
  (∀ n : Nat, 14 ≤ n → (2756 : Nat) ^ n < (1000 : Nat) ^ n * 3 ^ (n - 1))

/-! ## Challenge 3. Exact All-`d` Arf–Witt Classification of Extraspecial 2-Groups `E_d^±` -/

def bitParity : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x &&& 1) ^^^ bitParity k (x / 2)

def esCocycle (d : Nat) (isMinus : Bool) (u v : Nat) : Nat :=
  let xu := u >>> 1
  let xv := v >>> 1
  let yu := u >>> (d + 1)
  let yv := v >>> (d + 1)
  let symp := bitParity d (xu &&& yv)
  if isMinus then
    symp ^^^ ((xu &&& 1) &&& (xv &&& 1)) ^^^ ((yu &&& 1) &&& (yv &&& 1))
  else
    symp

def esMul (d : Nat) (isMinus : Bool) (u v : Nat) : Nat :=
  (u ^^^ v) ^^^ esCocycle d isMinus u v

def subsetCard {N : Nat} (S : Fin N → Bool) : Nat :=
  ((List.finRange N).filter S).length

def ES_AP4Free (d : Nat) (isMinus : Bool) (S : Fin (2 ^ (2 * d + 1)) → Bool) : Prop :=
  ¬ ∃ a g : Fin (2 ^ (2 * d + 1)),
    let x0 := a.val
    let x1 := esMul d isMinus x0 g.val
    let x2 := esMul d isMinus x1 g.val
    let x3 := esMul d isMinus x2 g.val
    ∃ h1 : x1 < 2 ^ (2 * d + 1), ∃ h2 : x2 < 2 ^ (2 * d + 1), ∃ h3 : x3 < 2 ^ (2 * d + 1),
      S a = true ∧ S ⟨x1, h1⟩ = true ∧ S ⟨x2, h2⟩ = true ∧ S ⟨x3, h3⟩ = true ∧
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3

def ES_AP3Free (d : Nat) (isMinus : Bool) (S : Fin (2 ^ (2 * d + 1)) → Bool) : Prop :=
  ¬ ∃ a g : Fin (2 ^ (2 * d + 1)),
    let x0 := a.val
    let x1 := esMul d isMinus x0 g.val
    let x2 := esMul d isMinus x1 g.val
    ∃ h1 : x1 < 2 ^ (2 * d + 1), ∃ h2 : x2 < 2 ^ (2 * d + 1),
      S a = true ∧ S ⟨x1, h1⟩ = true ∧ S ⟨x2, h2⟩ = true ∧
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2

def Challenge_Extraspecial_ArfWitt_Exact : Prop :=
  ∀ d : Nat, 1 ≤ d →
    ((∃ S, ES_AP4Free d false S ∧ subsetCard S = 2 ^ (2 * d) + 2 ^ d) ∧
     (∀ S, ES_AP4Free d false S → subsetCard S ≤ 2 ^ (2 * d) + 2 ^ d)) ∧
    ((∃ S, ES_AP4Free d true S ∧ subsetCard S = 2 ^ (2 * d) + 2 ^ (d - 1)) ∧
     (∀ S, ES_AP4Free d true S → subsetCard S ≤ 2 ^ (2 * d) + 2 ^ (d - 1))) ∧
    (∀ isMinus : Bool,
      (∃ S, ES_AP3Free d isMinus S ∧ subsetCard S = 2 ^ (2 * d)) ∧
      (∀ S, ES_AP3Free d isMinus S → subsetCard S ≤ 2 ^ (2 * d)))

/-! ## Challenge 4. Universal All-`m` Cyclic & All-`N` Interval `Θ(√N)` 3-AP Saturation -/

def Complete3APFreeMod (m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, x < m) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → b ≠ c → a ≠ c → (a + c) % m ≠ (2 * b) % m) ∧
  (∀ x, x < m → x ∉ A →
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ((a + b) % m = (2 * x) % m ∨ (a + x) % m = (2 * b) % m))

def Maximal3APFreeInterval (N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x ∈ A, x < N) ∧
  (¬ ∃ a d : Nat, 0 < d ∧ a ∈ A ∧ (a + d) ∈ A ∧ (a + 2 * d) ∈ A) ∧
  (∀ x, x < N → x ∉ A →
    ∃ a d : Nat, 0 < d ∧ a ∈ (x :: A) ∧ (a + d) ∈ (x :: A) ∧ (a + 2 * d) ∈ (x :: A))

def Challenge_Sat3_Cyclic_And_Interval_ThetaSqrt : Prop :=
  (∀ m : Nat, 1 ≤ m → ∃ A : List Nat, Complete3APFreeMod m A ∧ A.length * A.length < 4 * m) ∧
  (∀ N : Nat, 1 ≤ N → ∃ A : List Nat, Maximal3APFreeInterval N A ∧ A.length * A.length < 6 * N) ∧
  (∀ N : Nat, ∀ A : List Nat, Maximal3APFreeInterval N A → 2 * N ≤ 3 * (A.length * A.length)) ∧
  (∀ n : Nat, 1 ≤ n →
    let Nn := (2 * 4 ^ n + 1) / 3
    ∃ A : List Nat, Maximal3APFreeInterval Nn A ∧ A.length = 2 ^ n ∧ 2 * (A.length * A.length) < 3 * Nn)

end PalomarFrontierV22
