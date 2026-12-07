-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Challenge Specification — All-`n` Degree-6 Sum-of-Squares (Order-3 Lasserre) Cap-Set Barrier (`Ω(N^{3/4})`, Strictly Beating `N^{2/3}`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal problem specification for the Palomar Registry contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetL3

def sumList {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

def IsCanonSet (N : Nat) (S : List Nat) : Prop :=
  S.Pairwise (· < ·) ∧ ∀ x ∈ S, x < N

def unionSorted : List Nat → List Nat → List Nat
  | [], T => T
  | S, [] => S
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

def powerList : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => powerList xs ++ (powerList xs).map (x :: ·)

def rangeList (N : Nat) : List Nat := List.range N

def allSubsetsUpTo (N r : Nat) : List (List Nat) :=
  (powerList (rangeList N)).filter (fun S => S.length ≤ r)

def quadLasserre (N r : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (allSubsetsUpTo N r) (fun I =>
    sumList (allSubsetsUpTo N r) (fun J =>
      v I * v J * μ (unionSorted I J)))

def sumObjLasserre (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (rangeList N) (fun i => μ [i])

structure FeasibleLasserre (bad : List Nat → Prop) (N r : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos    : 0 < D
  norm     : μ [] = D
  bad_zero : ∀ S : List Nat, IsCanonSet N S → S.length ≤ 2 * r → bad S → μ S = 0
  psd      : ∀ v : List Nat → Int, 0 ≤ quadLasserre N r μ v

def f3Add : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b => ((a % 3 + b % 3) % 3) + 3 * f3Add n (a / 3) (b / 3)

def f3Neg : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, a => ((3 - a % 3) % 3) + 3 * f3Neg n (a / 3)

def f3Third (n a b : Nat) : Nat := f3Neg n (f3Add n a b)

/-- Literal affine-line hyperedge predicate in `F_3^n` (`a + b + c = 0`, 3 distinct points). -/
def HasLineF3 (n : Nat) (S : List Nat) : Prop :=
  ∃ a b c : Nat, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧ f3Third n a b = c

def mCap3Coeff : Nat → Nat
  | 0 => 12
  | 1 => 16
  | 2 => 21
  | _ => 26

def mCap3 (n : Nat) : Nat :=
  mCap3Coeff (n % 4) * 3 ^ (n / 4) + 672

/-- Challenge 1: Literal integral soundness (`L_3^+(H_3(F_3^n)) ≥ r_3(F_3^n)`). -/
def Challenge_IntegralSoundness : Prop :=
  ∀ (n : Nat) (A : List Nat),
    A.Nodup → (∀ x ∈ A, x < 3 ^ n) →
    (∀ a b c : Nat, a ∈ A → b ∈ A → c ∈ A → a < b → b < c → f3Third n a b ≠ c) →
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 1 μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      sumObjLasserre (3 ^ n) μ = (A.length : Int)

/-- Challenge 2: Unconditional all-`n` `Ω(3^{3n/4}) = Ω(N^{3/4})` Degree-6 SoS cap-set barrier. -/
def Challenge_ThreeFourthsAllN : Prop :=
  ∀ n : Nat,
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      ((mCap3 n : Int)) * sumObjLasserre (3 ^ n) μ = (3 ^ n : Int) * D ∧
      (3 ^ n : Int) ^ 3 * D ^ 4 ≤ 698 ^ 4 * (sumObjLasserre (3 ^ n) μ) ^ 4 ∧
      (28 ≤ n → (3 ^ n : Int) ^ 3 * D ^ 4 ≤ 13 ^ 4 * (sumObjLasserre (3 ^ n) μ) ^ 4)

/-- Challenge 3: Strict super-`N^{2/3}` Degree-6 SoS separation for EVERY `n ≥ 28`. -/
def Challenge_StrictlyBeatsTwoThirds : Prop :=
  ∀ n : Nat, 28 ≤ n →
    ∃ (D : Int) (μ : List Nat → Int),
      FeasibleLasserre (HasLineF3 n) (3 ^ n) 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (3 ^ n : Int) ^ 2 * D ^ 3 < (sumObjLasserre (3 ^ n) μ) ^ 3

end PalomarCapSetL3
