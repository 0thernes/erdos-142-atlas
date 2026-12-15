-- SPDX-License-Identifier: Apache-2.0
/-!
# Shared Core Definitions for `erdos-142-uniform-doubling-k`

Character-for-character identical to the definitions in `PalomarChallenge.lean`,
separated so `PalomarSolution.lean` never imports `PalomarChallenge.lean` (zero `sorry`
anywhere in the transitive dependency closure of `PalomarSolution`).
-/

namespace UniformDoublingK.Palomar

/-- A list of natural numbers is `k`-AP-free if it contains no nonconstant `k`-term
arithmetic progression `a, a + d, ..., a + (k - 1) * d` with `d > 0`. -/
def IsKAPFree (k : Nat) (A : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i * d ∈ A) → False

/-- A valid `k`-AP-free subset of `{0, 1, ..., N - 1}` represented as a duplicate-free list. -/
def ValidSet (k N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x : Nat, x ∈ A → x < N) ∧ IsKAPFree k A

/-- Largest integer `m ≤ bound` satisfying `P m`, or `0` if none exists. -/
noncomputable def maxUpTo (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    open Classical in
    if P (m + 1) then m + 1 else maxUpTo P m

/-- The Erdős–Turán extremal function `r_k(N)`: the maximum cardinality of a
`k`-term arithmetic-progression-free subset of `{0, 1, ..., N - 1}`. -/
noncomputable def r (k N : Nat) : Nat :=
  maxUpTo (fun m => ∃ A : List Nat, ValidSet k N A ∧ A.length = m) N

/-- Binary logarithm upper bound `bitLen n = ⌈log₂(n + 1)⌉` (number of binary digits). -/
def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitLen ((n + 1) / 2)

end UniformDoublingK.Palomar
