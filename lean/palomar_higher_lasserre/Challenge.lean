/-!
# Palomar Challenge Specification — Universal Higher-Order Lasserre / Degree-2r SoS Linear Blindness

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-import, zero-Mathlib literal problem specification for the Palomar Registry contract.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarHigherLasserre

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

structure BoundedCodegreeHypergraph (k Δ₂ : Nat) (badB : List Nat → Bool) where
  isEdge : List Nat → Prop
  edge_len : ∀ E, isEdge E → E.length = k
  edge_nodup : ∀ E, isEdge E → E.Nodup
  bad_iff_exists_edge : ∀ S, S.Pairwise (· < ·) →
    (badB S = true ↔ ∃ E, isEdge E ∧ ∀ x ∈ E, x ∈ S)
  edgesThrough : Nat → Nat → List (List Nat)
  edgesThrough_len : ∀ u v, u < v → (edgesThrough u v).length ≤ Δ₂
  edgesThrough_elem_len : ∀ u v, u < v → ∀ E ∈ edgesThrough u v, E.length ≤ k
  edgesThrough_complete : ∀ u v E, u < v → isEdge E → u ∈ E → v ∈ E → E ∈ edgesThrough u v

def maxDeltaDegree (r k Δ₂ : Nat) : Nat :=
  (r + r * r * (Δ₂ * k) + 1) ^ r

def universalDenom (r k Δ₂ : Nat) : Int :=
  2 + (8 : Int) ^ r * (maxDeltaDegree r k Δ₂ : Int)

/-- Challenge 1: Universal critical-threshold linear blindness L_r^+(H_k(N)) >= (2/7) N for all r >= 2, k >= 2r, N. -/
def Challenge_CriticalTwoSevenths : Prop :=
  ∀ r k N : Nat, 2 ≤ r → 2 * r ≤ k →
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP k) N r ((7 : Int) ^ (2 * r)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObjLasserre N μ = 2 * (N : Int) * (7 : Int) ^ (2 * r)

/-- Challenge 2: Abstract bounded-pair-codegree hypergraph Lasserre linear blindness for all r >= 1, k >= r + 2, N. -/
def Challenge_BoundedCodegreeLinear : Prop :=
  ∀ (k Δ₂ : Nat) (badB : List Nat → Bool),
    BoundedCodegreeHypergraph k Δ₂ badB →
    ∀ r N : Nat, 1 ≤ r → r + 2 ≤ k →
      let q : Int := universalDenom r k Δ₂
      ∃ μ : List Nat → Int,
        FeasibleLasserre (fun S => badB S = true) N r (q ^ (2 * r)) μ ∧
        (∀ S : List Nat, 0 ≤ μ S) ∧
        q * sumObjLasserre N μ = (N : Int) * q ^ (2 * r)

/-- Challenge 3: Universal H_k(N) Lasserre linear blindness for all r >= 1, k >= r + 2, N. -/
def Challenge_AllKGeRPlus2 : Prop :=
  ∀ r k N : Nat, 1 ≤ r → r + 2 ≤ k →
    let q : Int := universalDenom r k (k * (k - 1) / 2)
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP k) N r (q ^ (2 * r)) μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * q ^ (2 * r)

/-- Challenge 4: Exact tightness witness of unbounded Theta(N) row degree at k = r + 1. -/
def Challenge_TightnessAtKeqRPlus1 : Prop :=
  ∀ r m : Nat, 1 ≤ r →
    let N := r * m + 1
    ∀ d : Nat, 1 ≤ d → d ≤ m →
      let B := (List.range r).map (fun j => (j + 1) * d)
      B ∈ allSubsetsUpTo N r ∧
      HasKAP (r + 1) (unionSorted [0] B) ∧
      ¬ HasKAP (r + 1) B

end PalomarHigherLasserre
