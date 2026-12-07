/-!
# Palomar Challenge Specification — Critical-Boundary (`k = r + 1`) Lasserre / Degree-`2r` SoS Linear Blindness

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal problem specification for the Palomar Registry contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalLasserre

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

def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ S

def maxDeltaCritDegree (r Δ₂ Δ_twin : Nat) : Nat :=
  let P := r + r * r * Δ₂ * (r + 1)
  (P + 1) ^ r + r * r * Δ_twin + r * P * Δ₂

def maxBoostResDegree (r Δ₂ Δ_twin : Nat) : Nat :=
  let P := r + r * r * Δ₂ * (r + 1)
  P * P * Δ₂ + P * r * Δ_twin + r * r * Δ₂ * (r + 1) * r * Δ₂

def criticalDenom (r Δ₂ Δ_twin : Nat) : Int :=
  let M₁ : Int := (maxDeltaCritDegree r Δ₂ Δ_twin : Int)
  let M₂ : Int := (maxBoostResDegree r Δ₂ Δ_twin : Int)
  let P  : Int := ((r + r * r * Δ₂ * (r + 1) : Nat) : Int)
  2 + 2 * (8 : Int) ^ r * M₁ + 4 * M₂ * (2 : Int) ^ (2 * r) * P

def diagDenom (r : Nat) : Int := criticalDenom r ((r + 1) * r / 2) 1

/-- Challenge 1: Universal critical-diagonal (`k = r + 1`) Lasserre linear barrier for ALL `r ≥ 3` and ALL `N`. -/
def Challenge_CriticalDiagonalAllRGe3 : Prop :=
  ∀ r N : Nat, 3 ≤ r →
    let q : Int := diagDenom r
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP (r + 1)) N r D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D

/-- Challenge 2: Concrete Degree-6 SoS on 4-APs (`L_3^+(H_4(N)) ≥ N / diagDenom 3`) for ALL `N`. -/
def Challenge_Lasserre3H4 : Prop :=
  ∀ N : Nat,
    let q : Int := diagDenom 3
    let D : Int := 2 * (q - 1) * q ^ 6
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 4) N 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D

/-- Challenge 3: Concrete Degree-8 SoS on 5-APs (`L_4^+(H_5(N)) ≥ N / diagDenom 4`) for ALL `N`. -/
def Challenge_Lasserre4H5 : Prop :=
  ∀ N : Nat,
    let q : Int := diagDenom 4
    let D : Int := 2 * (q - 1) * q ^ 8
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 5) N 4 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D

/-- Challenge 4: Sharp sub-diagonal (`r = k = 3`) unbounded pair-level `(2, 3)` degree obstruction. -/
def Challenge_SubdiagonalPairObstruction : Prop :=
  ∀ m : Nat,
    let A : List Nat := [0, 1]
    let Bs : List (List Nat) := (List.range m).map (fun j => [j + 3, 2 * (j + 3) - 1, 2 * (j + 3)])
    Bs.length = m ∧ Bs.Nodup ∧
    (∀ B ∈ Bs, B.Pairwise (· < ·) ∧ B.length = 3 ∧
      (∀ x ∈ A, x ∉ B) ∧
      (∀ x ∈ unionSorted A B, ∃ a d : Nat, 0 < d ∧
        (∀ t < 3, a + t * d ∈ unionSorted A B) ∧
        (∃ t < 3, a + t * d = x)))

end PalomarCriticalLasserre
