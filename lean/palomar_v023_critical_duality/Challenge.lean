/-!
# Palomar Zero-Import Challenge Specification (`lean/palomar_v023_critical_duality/Challenge.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
Imports: NONE (100% zero-import Lean 4.35.0 Core prelude only)

Contains literal self-contained definitions and 4 target theorem propositions for the
v0.23.0 Universal Critical-Diagonal Lasserre, Full-Plane Rook-Duality, and Prime-Resonance Chain:
  1. `Target_Universal_Rook_2D_Plane`:
     Full 2D-plane (`∀ r ≥ 0, ∀ k ≥ 2`) algebraic Rook-Duality ring identity (covering
     sub-diagonal `r ≤ k - 2`, critical diagonal `r = k - 1`, and super-critical `r ≥ k`),
     plus exact Round-2/4/5 Rook ratios `R(7,2)=186/229`, `R(16,2)=3165/3406`,
     `R(5,4)=292/501`, `R(6,4)=1045/1546`, `R(3,5)=12/43`.
  2. `Target_Twin_Completion_Rigidity`:
     Exact `T₂ = 1` twin-completion rigidity for `(r + 1)`-APs for EVERY `r ≥ 3`
     (key geometric lemma powering `UniversalCriticalLasserre.lean`).
  3. `Target_Equianharmonic_Mod7_Obstruction`:
     Exact primitive mod-7 equianharmonic (`j = 0`) obstruction `yEqui7Prim` achieving
     `212/261 > 186/229`, passing all `SA_2` boolean atoms across all `N` and all `d = 1`
     7-AP constraints on `[0, 20]`, breaking at `M = 21` (`-2`) and `d = 7` (`-8`).
  4. `Target_Critical_Diagonal_Exponent_Gap`:
     Exact critical-diagonal (`k = r + 1`) square-dominance exponent gap `2(s - (r+1)) + 2 ≤ s`
     for all `r + 1 ≤ s ≤ 2r` and `∀ r ≥ 3`, plus exact positivity of `Q_AP(r)` for `r = 3..6`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV023CriticalDuality

/-! ## Part 1. Full 2D-Plane Algebraic Rook-Duality Definitions -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

def rookBoard : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | m + 1, n + 1 => rookBoard (m + 1) n + (m + 1) * rookBoard m n

def fallingFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, m + 1 => fallingFact n m * (n - m)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def rookZ (a b : Int) : Int :=
  if a < 0 ∨ b < 0 then 0 else (rookBoard a.toNat b.toNat : Int)

def fwdDiff : Nat → (Nat → Int) → Nat → Int
  | 0, y, t => y t
  | j + 1, y, t => fwdDiff j y t - fwdDiff j y (t + 1)

def symAPConstraint (r k i : Nat) (y : Nat → Int) : Int :=
  ((k - 1 - i : Int)) * fwdDiff (r - i) y i - ((k - i : Int)) * fwdDiff (r - i) y (i + 1)

def rookDualWeight (r k i : Nat) : Int :=
  sumR (i + 1) (fun m =>
    (fallingFact r m : Int) * rookZ ((r : Int) - m) ((k : Int) - 2 - m) * (binom (r - m) (i - m) : Int))

def Target_Universal_Rook_2D_Plane : Prop :=
  (∀ (r k : Nat) (y : Nat → Int), 2 ≤ k → (∀ t, k ≤ t → y t = 0) →
    sumR (r + 1) (fun i => rookDualWeight r k i * symAPConstraint r k i y) =
      ((k - 1 : Nat) : Int) * (rookBoard (k - 2) r : Int) * y 0
      - (rookBoard (k - 1) (r + 1) : Int) * y 1) ∧
  (∀ r k i : Nat, 2 ≤ k → i ≤ r → 0 < rookDualWeight r k i) ∧
  ((7 - 1) * rookBoard (7 - 2) 2 = 186 ∧ rookBoard (7 - 1) 3 = 229) ∧
  ((16 - 1) * rookBoard (16 - 2) 2 = 3165 ∧ rookBoard (16 - 1) 3 = 3406) ∧
  ((5 - 1) * rookBoard (5 - 2) 4 = 292 ∧ rookBoard (5 - 1) 5 = 501) ∧
  ((6 - 1) * rookBoard (6 - 2) 4 = 1045 ∧ rookBoard (6 - 1) 5 = 1546) ∧
  ((3 - 1) * rookBoard (3 - 2) 5 = 12 ∧ rookBoard (3 - 1) 6 = 43)

/-! ## Part 2. Exact `T₂ = 1` Twin-Completion Rigidity for `(r + 1)`-APs (`∀ r ≥ 3`) -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x = y then y :: ys
      else y :: insertSorted x ys

def HasKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ S

def Target_Twin_Completion_Rigidity : Prop :=
  ∀ (r u v : Nat) (J : List Nat),
    3 ≤ r → u < v → J.Pairwise (· < ·) → J.length = r →
    u ∉ J → v ∉ J →
    HasKAP (r + 1) (insertSorted u J) →
    HasKAP (r + 1) (insertSorted v J) →
    (v - u) % (r + 1) = 0 ∧
    J = (List.range r).map (fun t => u + (t + 1) * ((v - u) / (r + 1)))

/-! ## Part 3. Equianharmonic Mod-7 Cross-Ratio Obstruction (`yEqui7Prim`) -/

def sort3 (x0 x1 x2 : Nat) : Nat × Nat × Nat :=
  let (a, b) := if x0 ≤ x1 then (x0, x1) else (x1, x0)
  if x2 < a then (x2, a, b)
  else if x2 < b then (a, x2, b)
  else (a, b, x2)

def equiOrb7Prim (x0 x1 x2 : Nat) : Int :=
  let (s0, s1, s2) := sort3 x0 x1 x2
  let d1 := s1 - s0
  let d2 := s2 - s0
  let g := Nat.gcd d1 d2
  let a := (if g = 0 then d1 else d1 / g) % 7
  let b := (if g = 0 then d2 else d2 / g) % 7
  let c := (b + 7 - a) % 7
  if a = 0 ∨ b = 0 ∨ c = 0 then 137
  else if (a * a + b * b + 6 * a * b) % 7 = 0 then 138
  else 136

def yEqui7Prim : List Nat → Int
  | [] => 261
  | [_] => 212
  | [_, _] => 171
  | [x0, x1, x2] => equiOrb7Prim x0 x1 x2
  | _ => 0

def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

def saAtomMulX (y : List Nat → Int) (I J : List Nat) (x : Nat) : Int :=
  if x ∈ I then saAtom y I J
  else if x ∈ J then 0
  else saAtom y (x :: I) J

def Target_Equianharmonic_Mod7_Obstruction : Prop :=
  yEqui7Prim [] = 261 ∧
  (∀ N : Nat, sumR N (fun i => yEqui7Prim [i]) = 212 * (N : Int)) ∧
  (212 : Int) * 229 > 186 * 261 ∧
  (∀ I J : List Nat, I.length + J.length ≤ 3 → 0 ≤ saAtom yEqui7Prim I J) ∧
  (∀ u v : Nat, u ≤ 20 → v ≤ 20 → u ≠ v →
    sumR 7 (fun t => saAtomMulX yEqui7Prim [u, v] [] t) ≤ 6 * saAtom yEqui7Prim [u, v] [] ∧
    sumR 7 (fun t => saAtomMulX yEqui7Prim [u] [v] t) ≤ 6 * saAtom yEqui7Prim [u] [v] ∧
    sumR 7 (fun t => saAtomMulX yEqui7Prim [] [u, v] t) ≤ 6 * saAtom yEqui7Prim [] [u, v]) ∧
  (6 : Int) * saAtom yEqui7Prim [] [7, 21] - sumR 7 (fun t => saAtomMulX yEqui7Prim [] [7, 21] t) = -2 ∧
  (6 : Int) * saAtom yEqui7Prim [] [1, 3] - sumR 7 (fun t => saAtomMulX yEqui7Prim [] [1, 3] (7 * t)) = -8

/-! ## Part 4. Critical-Diagonal Exponent Gap & Sharp Window Separations -/

def Target_Critical_Diagonal_Exponent_Gap : Prop :=
  (∀ r s : Nat, 3 ≤ r → r + 1 ≤ s → s ≤ 2 * r → 2 * (s - (r + 1)) + 2 ≤ s) ∧
  (426956 * 20 < 7 * 1221073 ∧ 426956 * 600631 < 220840 * 1221073 ∧ 12 * 1221073 < 426956 * 43)

end PalomarV023CriticalDuality
