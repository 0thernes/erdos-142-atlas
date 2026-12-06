/-!
# Palomar Challenge Specification — Order-3 Lasserre (Degree-6 SoS) Barrier on `H_3(N)` & Universal `(k - 2)`-Order Linear Blindness (`v0.21.0`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
Email: 0_0@0thernes.art
License: Apache-2.0

Zero-import, zero-Mathlib literal problem specification for the Palomar Registry contract.
All definitions (`sumList`, `subsetsLe`, `unionSorted`, `hasKAP`, `quadLasserre`,
`sumObjLasserre`, `FeasibleLasserre`, `FeasibleLasserrePos`, `ceilCubeRoot`) are stated
verbatim with zero external dependencies.

**Epistemic Boundary:** This package proves unconditional lower-bound barriers against
finite-order Lasserre / Sum-of-Squares relaxations of `r_k(N)`. Erdős Problem #142 on the
asymptotic formula for `r_k(N)` remains OPEN.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV021

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

def subsetsOfSize : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, m + 1 => subsetsOfSize n (m + 1) ++ (subsetsOfSize n m).map (fun s => s ++ [n])

def subsetsLe (N r : Nat) : List (List Nat) :=
  (List.range (r + 1)).flatMap (fun m => subsetsOfSize N m)

def unionSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: unionSorted xs (y :: ys)
    else if y < x then y :: unionSorted (x :: xs) ys
    else x :: unionSorted xs ys

def hasAPFrom (k a d : Nat) (U : List Nat) : Bool :=
  (List.range k).all (fun t => U.contains (a + t * d))

def hasKAP (k : Nat) (U : List Nat) : Bool :=
  U.any (fun a => U.any (fun b => (a < b) && hasAPFrom k a (b - a) U))

/-- Literal Order-`r` (Degree-`2r` SoS) Lasserre quadratic form on `H_k(N)`. -/
def quadLasserre (r N : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (subsetsLe N r) (fun I =>
    sumList (subsetsLe N r) (fun J =>
      v I * v J * μ (unionSorted I J)))

/-- Objective sum `∑_{i < N} μ({i})`. -/
def sumObjLasserre (N : Nat) (μ : List Nat → Int) : Int :=
  sumList (List.range N) (fun i => μ [i])

/-- Literal Order-`r` Lasserre feasibility on the `k`-AP hypergraph `H_k(N)` at integer scale `D > 0`. -/
structure FeasibleLasserre (r k N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  kap_zero : ∀ U, U.Pairwise (· < ·) → (∀ x ∈ U, x < N) → U.length ≤ 2 * r →
    hasKAP k U = true → μ U = 0
  psd : ∀ v : List Nat → Int, 0 ≤ quadLasserre r N μ v

/-- Nonnegative Order-`r` Lasserre feasibility `L_r^+(H_k(N))`. -/
structure FeasibleLasserrePos (r k N D : Nat) (μ : List Nat → Int) : Prop
    extends FeasibleLasserre r k N D μ where
  nonneg : ∀ U, 0 ≤ μ U

/-- Constructive ceiling cube root `t = ⌈N^{1/3}⌉` (`t ≥ 1`, `N ≤ t^3`, `(t-1)^3 < N` for `N ≥ 1`). -/
def ceilCubeRootAux (N : Nat) : Nat → Nat
  | 0 => 1
  | f + 1 =>
    let t := ceilCubeRootAux N f
    if N ≤ t ^ 3 then t else t + 1

def ceilCubeRoot (N : Nat) : Nat := ceilCubeRootAux N N

/-- Explicit `N`-independent denominator for the Universal `(k - 2)`-Order Linear Blindness Theorem. -/
def QUniv (k r : Nat) : Nat :=
  (r + r * r * k * k * k + 1) ^ r * 8 ^ r

/-- **Challenge 1 (World-First Order-3 Lasserre / Degree-6 SoS Barrier on `H_3(N)`):**
    For EVERY `N : Nat`, letting `t = ceilCubeRoot N`, `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1500000 * t) = Ω(N^{2/3})`. -/
def Challenge_L3_H3_Omega_N_TwoThirds : Prop :=
  ∀ N : Nat,
    let t := ceilCubeRoot N
    1 ≤ t ∧ N ≤ t ^ 3 ∧ (1 ≤ N → (t - 1) ^ 3 < N) ∧
    ∃ μ : List Nat → Int,
      FeasibleLasserrePos 3 3 N ((1 + 1500000 * t) ^ 6) μ ∧
      ((1 : Int) + ((1500000 * t : Nat) : Int)) * sumObjLasserre N μ =
        (N : Int) * (((1 + 1500000 * t) ^ 6 : Nat) : Int)

/-- **Challenge 2 (Universal `(k - 2)`-Order / Degree-`(2k - 4)` Linear Blindness on `H_k(N)`):**
    For EVERY `k ≥ 4`, EVERY `1 ≤ r ≤ k - 2`, and EVERY `N : Nat`,
    `L_r(H_k(N)) ≥ L_r^+(H_k(N)) ≥ N / (1 + QUniv k r)`. -/
def Challenge_Universal_KMinus2_Linear : Prop :=
  ∀ k r N : Nat, 4 ≤ k → 1 ≤ r → r ≤ k - 2 →
    ∃ μ : List Nat → Int,
      FeasibleLasserrePos r k N ((1 + QUniv k r) ^ (2 * r)) μ ∧
      ((1 : Int) + (QUniv k r : Int)) * sumObjLasserre N μ =
        (N : Int) * (((1 + QUniv k r) ^ (2 * r) : Nat) : Int)

/-- **Challenge 3 (Sharp Degree-6 SoS Linear Barrier on `H_6(N)`):**
    `L_3^+(H_6(N)) ≥ (11 / 31) * N` for EVERY `N : Nat` (within `0.00014` of `1 / (1 + 6^{1/3})`). -/
def Challenge_L3_H6_ElevenThirtyFirsts : Prop :=
  ∀ N : Nat,
    ∃ μ : List Nat → Int,
      FeasibleLasserrePos 3 6 N (31 ^ 6) μ ∧
      31 * sumObjLasserre N μ = 11 * (N : Int) * ((31 ^ 6 : Nat) : Int)

/-- **Challenge 4 (Sharp Odd Degree-6 SoS Linear Barrier on `H_5(N)`):**
    `L_3^+(H_5(N)) ≥ (1 / 5) * N` for EVERY `N : Nat`. -/
def Challenge_L3_H5_OneFifth : Prop :=
  ∀ N : Nat,
    ∃ μ : List Nat → Int,
      FeasibleLasserrePos 3 5 N (5 ^ 6) μ ∧
      5 * sumObjLasserre N μ = (N : Int) * ((5 ^ 6 : Nat) : Int)

/-- **Challenge 5 (Integral Soundness):**
    Every `k`-AP-free subset `A ⊆ [0, N)` yields a feasible rank-1 Order-`r` Lasserre point. -/
def Challenge_Integral_Soundness : Prop :=
  ∀ r k N : Nat, ∀ A : List Nat, hasKAP k A = false →
    ∃ μ : List Nat → Int, FeasibleLasserrePos r k N 1 μ ∧
      (∀ U, μ U = if U.all (fun x => A.contains x) then 1 else 0)

end PalomarV021
