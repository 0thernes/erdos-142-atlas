-- SPDX-License-Identifier: Apache-2.0
import Std

/-!
The certificate uses two floors for the side volume. This file checks
the cut constraints, the margin implied by those floors and two rate
comparisons. The integral lower bounds themselves are Python inputs.
-/
namespace Behrend.Five

def cuts : List (Int × Int) :=
  [(-238015, 1446816), (-238297, 1447348), (-239234, 1450021),
   (-237238, 1451892), (-206626, 1369039), (-125007, 1165520)]

def admissible (pair : Int × Int) : Bool :=
  let c := pair.1
  let s := pair.2
  decide (0 < s ∧ 0 ≤ 4*c+s ∧ 4*c+s ≤ 1000000 ∧ 4*c+2*s ≤ 2000000)

theorem cut_test : cuts.length = 6 ∧ cuts.all admissible = true := by decide

/-- All rates in units of 10^(-10). -/
theorem rate_differences :
    (5603029833 : Nat) = 56030279 * 100 + 1933 ∧
    (5603029833 : Nat) = 560302983 * 10 + 3 := by decide

/-- The input floors have denominator 10^15. Multiply the side inequality
by 10^60, the denominator of the sixth power of the target rate. -/
theorem margin (base notch : Nat)
    (hbase : 30546067946546 ≤ base)
    (hnotch : 395164570463 ≤ notch) :
    5603029833 ^ 6 + 25377 * 10^45 ≤ (base + notch) * 10^45 := by
  have h : (5603029833 : Nat) ^ 6 + 25377 * 10^45 ≤
      (30546067946546 + 395164570463) * 10^45 := by decide
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.add_le_add hbase hnotch))

end Behrend.Five

#print axioms Behrend.Five.cut_test
#print axioms Behrend.Five.rate_differences
#print axioms Behrend.Five.margin
