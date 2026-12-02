/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

Periodic lower-bound constructions for two certified β₃ plateaus:
* period 27, eight occupied residues {5,7,8,10,14,19,25,26}, density 8/27,
  with no 3-AP of positive step at most 26 (and a first failure at step 27);
* period 52, twelve occupied residues {0,1,3,7,8,10,18,32,37,38,41,43}, density 3/13,
  with no 3-AP of positive step at most 51 (and a first failure at step 52).

These are kernel-checked finite facts about the words. They supply the matching
lower bounds on the plateaus 19 ≤ D ≤ 26 (8/27) and 39 ≤ D ≤ 51 (3/13), once
combined with the standard monotonicity β₃(D+1) ≤ β₃(D) and the matching upper
certificates, which remain computer-assisted (lab/neon_plateau_replay and
lab/astra_prefix_crosscheck). Not an unrestricted r₃ bound. No `sorry`.
-/
import Init

namespace GrokBeta3

/-- Occupied residues of the period-27 word `000001011010001000010000011`. -/
def word27 : List Bool :=
  [false, false, false, false, false, true, false, true, true, false, true,
    false, false, false, true, false, false, false, false, true, false, false,
    false, false, false, true, true]

/-- Occupied residues 0,1,3,7,8,10,18,32,37,38,41,43 modulo 52. -/
def word52 : List Bool :=
  [true, true, false, true, false, false, false, true, true, false, true,
    false, false, false, false, false, false, false, true, false, false, false,
    false, false, false, false, false, false, false, false, false, false, true,
    false, false, false, false, true, true, false, false, true, false, true,
    false, false, false, false, false, false, false, false]

/-- Whether a cyclic word avoids 3-term progressions of every positive step ≤ D. -/
def cyclicFreeUpTo (D : Nat) (w : List Bool) : Bool :=
  let P := w.length
  (List.range P).all fun i =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      let occ (k : Nat) := w.getD (k % P) false
      !(occ i && occ (i + d) && occ (i + 2 * d))

theorem word27_length : word27.length = 27 := by decide
theorem word27_ones : word27.count true = 8 := by decide
theorem word27_free_26 : cyclicFreeUpTo 26 word27 = true := by decide
theorem word27_fails_27 : cyclicFreeUpTo 27 word27 = false := by decide

theorem word52_length : word52.length = 52 := by decide
theorem word52_ones : word52.count true = 12 := by decide
theorem word52_density : 12 * 13 = 3 * 52 := by decide
theorem word52_free_51 : cyclicFreeUpTo 51 word52 = true := by decide
theorem word52_fails_52 : cyclicFreeUpTo 52 word52 = false := by decide

#print axioms word27_free_26
#print axioms word27_fails_27
#print axioms word52_free_51
#print axioms word52_fails_52

end GrokBeta3
