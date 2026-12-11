-- SPDX-License-Identifier: Apache-2.0
import UniversalBattleCertificate

/-!
# UniversalBattle.NumberTheory — a cross-area instance: the taxicab number 1729

A third cross-area instance of the Finitary Battle Principle, this time in
elementary number theory rather than extremal combinatorics or Ramsey theory.

  * `cubePairs` enumerates every candidate pair `(a, b)` with
    `1 ≤ a ≤ b ≤ 12` (78 pairs);
  * `taxicab_unique` proves that the only pairs of positive cubes summing to
    1729 are `(1, 12)` and `(9, 10)` — the classical taxicab number,
    checked exhaustively;
  * `taxicabTest` packages the same question as a `Test`, so that the
    generic witness scan of `UniversalBattle.Certificate` locates the first
    solution by the same machinery that certifies the Ramsey range.

The point of the instance is the *transfer*: the same battery, the same
certificate, the same cross-validation — a different area of mathematics.

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`,
strictly standard Lean 4.35.0 axioms (kernel core only).

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UniversalBattle

/-- Every candidate pair `(a, b)` with `1 ≤ a ≤ b ≤ 12`. -/
def cubePairs : List (Nat × Nat) :=
  List.flatMap
    (fun a =>
      List.map (fun b => (a, b))
        (List.filter (fun b => decide (a ≤ b)) (List.range 13)))
    (List.filter (fun a => decide (1 ≤ a)) (List.range 13))

/-- The pair at index `i` of the candidate list. -/
def pairAt : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | p :: _, 0 => p
  | _ :: ps, n + 1 => pairAt ps n

/-- The number of candidate pairs inspected by the exhaustive search. -/
theorem cubePairs_length : cubePairs.length = 78 := by decide

/-- **1729 is a sum of two positive cubes in two ways.** -/
theorem taxicab_1729 : 1 ^ 3 + 12 ^ 3 = 1729 ∧ 9 ^ 3 + 10 ^ 3 = 1729 := by decide

/-- **1729 is a sum of two positive cubes in exactly two ways**, among the
    candidates `1 ≤ a ≤ b ≤ 12` (machine-checked). -/
theorem taxicab_unique :
    ∀ p ∈ cubePairs, p.1 ^ 3 + p.2 ^ 3 = 1729 → p = (1, 12) ∨ p = (9, 10) := by
  decide

/-- The taxicab test: does the pair at index `i` sum to 1729 as two cubes? -/
def taxicabTest : Test where
  run := fun i =>
    if (pairAt cubePairs i).1 ^ 3 + (pairAt cubePairs i).2 ^ 3 = 1729 then true else false
  holds := fun i => (pairAt cubePairs i).1 ^ 3 + (pairAt cubePairs i).2 ^ 3 = 1729
  sound := by
    intro i h
    by_cases hc : (pairAt cubePairs i).1 ^ 3 + (pairAt cubePairs i).2 ^ 3 = 1729
    · exact hc
    · simp [hc] at h
  complete := by
    intro i h
    by_cases hc : (pairAt cubePairs i).1 ^ 3 + (pairAt cubePairs i).2 ^ 3 = 1729
    · simp [hc] at h
    · exact hc

/-- **The witness scan locates the first solution.**  The generic witness scan
    of `UniversalBattle.Certificate` finds `(1, 12)` at index 11 of the
    candidate list (machine-checked). -/
theorem taxicab_witness : firstCounterexample taxicabTest id 77 = some 11 := by rfl

/-- The candidate at index 11 is `(1, 12)`. -/
theorem taxicab_witness_pair : pairAt cubePairs 11 = (1, 12) := by rfl

/-- The pair `(9, 10)` is the second solution (machine-checked). -/
theorem taxicab_second_pair : pairAt cubePairs 69 = (9, 10) := by rfl

/-- The two solutions are genuine. -/
theorem taxicab_solutions :
    (pairAt cubePairs 11).1 ^ 3 + (pairAt cubePairs 11).2 ^ 3 = 1729 ∧
      (pairAt cubePairs 69).1 ^ 3 + (pairAt cubePairs 69).2 ^ 3 = 1729 := by
  decide

end UniversalBattle
