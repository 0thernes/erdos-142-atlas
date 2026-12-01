/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), round 7, 1 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

Top-coefficient log-concavity failures of the 3-AP independence polynomial
at N = 58, 59, 63, 64, 65 and 74. Each inequality is the arithmetic
c_{r-1}^2 < c_{r-2} · c_r on the claimed top three coefficients at that N
(from papers/suite/data/lc_table.json). The r₃(N) values used by that
table agree with the committed OEIS A003002 file and with the cake_lpr
upper receipts (claimed_r, threshold = claimed_r+1). This file does not
prove that the coefficients themselves are correct, nor that r₃(N) equals
those values (the SAT receipts are upper bounds). No `sorry`.
-/
import Init

namespace GrokLogConcave

/-- Failure of log-concavity for a triple of consecutive coefficients. -/
abbrev Fail (a b c : Nat) : Prop := b * b < a * c

/-- Claimed top coefficients (c_{r-2}, c_{r-1}, c_r) and the r₃ value used. -/
def coeffs : List (Nat × Nat × Nat × Nat × Nat) :=
  [(58, 19, 34226, 187, 2),
   (59, 19, 85112, 500, 4),
   (63, 20, 33485, 162, 2),
   (64, 20, 86719, 408, 4),
   (65, 20, 205033, 1096, 8),
   (74, 22, 79166, 278, 1)]

theorem fail_58 : Fail 34226 187 2 := by decide
theorem fail_59 : Fail 85112 500 4 := by decide
theorem fail_63 : Fail 33485 162 2 := by decide
theorem fail_64 : Fail 86719 408 4 := by decide
theorem fail_65 : Fail 205033 1096 8 := by decide
theorem fail_74 : Fail 79166 278 1 := by decide

theorem r3_used :
    (coeffs.map fun row => (row.1, row.2.1)) =
      [(58, 19), (59, 19), (63, 20), (64, 20), (65, 20), (74, 22)] := by
  decide

theorem all_fail :
    ∀ N r3 a b c, (N, r3, a, b, c) ∈ coeffs → Fail a b c := by
  intro N r3 a b c h
  simp [coeffs] at h
  rcases h with h | h | h | h | h | h
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    decide

end GrokLogConcave

#print axioms GrokLogConcave.fail_58
#print axioms GrokLogConcave.fail_59
#print axioms GrokLogConcave.fail_63
#print axioms GrokLogConcave.fail_64
#print axioms GrokLogConcave.fail_65
#print axioms GrokLogConcave.fail_74
#print axioms GrokLogConcave.all_fail
#print axioms GrokLogConcave.r3_used
