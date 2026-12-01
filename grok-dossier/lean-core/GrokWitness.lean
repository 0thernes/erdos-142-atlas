/-
SPDX-License-Identifier: Apache-2.0
Grok seat, round 6, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

A small Lean verifier for finite witness sets and periodic words: a list is
k-AP-free (unrestricted d) or free of k-term progressions with difference at
most D. Every theorem is closed by `decide +kernel`. No `sorry`, no
`native_decide`, no axioms. This is an independent core-Lean check of two
published periodic lower witnesses; the Mathlib versions live in
lab/cutoff22-lower/Period78.lean and lean/Cutoff23Plateau.lean.
-/
import GrokFinite

namespace GrokWitness

open GrokFinite

/-- The finite set S ⊆ ℕ contains a k-term arithmetic progression. -/
def setHasAP (k : Nat) (S : List Nat) : Bool :=
  S.any fun a =>
    (List.range (S.max?.getD a + 1)).any fun d =>
      d ≥ 1 && (List.range k).all fun i => S.contains (a + i * d)

def setFree (k : Nat) (S : List Nat) : Bool := !setHasAP k S

/-- Published period-27 word 111011011100000101010000000 (11 ones), Neon. -/
def word27 : List Nat :=
  [1,1,1,0,1,1,0,1,1,1,0,0,0,0,0,1,0,1,0,1,0,0,0,0,0,0,0]

/-- Occupied residues of the published period-78 word (32 sites). -/
def residues78 : List Nat :=
  [0,1,4,6,7,9,12,14,16,17,20,26,27,29,30,33,35,38,39,41,42,48,
   51,52,54,56,59,61,62,64,67,68]

def word78 : List Nat := residues (78) residues78

theorem word27_shape : word27.length = 27 ∧ ones word27 = 11 := by decide +kernel

theorem word78_shape : word78.length = 78 ∧ ones word78 = 32 := by decide +kernel

/-- The period-27 word is 4-AP-free for every difference 1 ≤ d ≤ 26. -/
theorem word27_admissible : periodicFree 4 26 word27 = true := by decide +kernel

/-- The period-78 word is 4-AP-free for every difference 1 ≤ d ≤ 22. -/
theorem word78_admissible : periodicFree 4 22 word78 = true := by decide +kernel


/-- The 20 occupied sites (1-based) from row 34 of grok-dossier/lab/g2_k4.jsonl,
    translated to {0,…,33}. In an interval of length 34 every 4-AP has difference
    at most 11, so an unrestricted 4-AP-free check matches the cutoff-22 condition. -/
def sites20 : List Nat :=
  [0,1,2,4,5,7,8,13,14,15,17,18,24,25,26,28,29,31,32,33]

theorem sites20_shape : sites20.length = 20 ∧ sites20.max? = some 33 := by decide +kernel

theorem sites20_free : setFree 4 sites20 = true := by decide +kernel

end GrokWitness
