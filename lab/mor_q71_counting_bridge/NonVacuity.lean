import Solution

namespace MORQ71NonVacuity

open MORQ71

/-- Non-vacuity witness 1: Concrete multi-extremizer excess at `k = 3, N = 3` (`{0,1}` and `{1,2}`). -/
theorem witness_two_extremizers_k3_N3 :
    3 ∈ freeMasks 3 3 ∧ 6 ∈ freeMasks 3 3 ∧
    popcount 3 3 = 2 ∧ popcount 3 6 = 2 ∧
    popcount 3 (3 &&& 6) = 1 ∧ 3 * 2 ^ 1 ≤ countKAPFree 3 3 := by
  decide

/-- Non-vacuity witness 2: Concrete nontrivial container cover for `k = 3, N = 5` using 3 containers
    of size 4 (`{0,1,3,4}`=27, `{0,2,3}`=13, `{1,2,4}`=22 — wait: verify concrete 4-element cover!). -/
theorem witness_container_cover_k3_N4 :
    let C : List Nat := [11, 13, 14]
    (∀ c ∈ C, popcount 4 c ≤ 3) ∧
    (∀ s ∈ freeMasks 3 4, ∃ c ∈ C, isSubmask 4 s c = true) ∧
    countKAPFree 3 4 ≤ C.length * 2 ^ 3 := by
  decide

/-- Non-vacuity witness 3: Concrete bad-scale count on `rothNum 3` over `[0, 2)` (`N = 1, 2, 4`). -/
theorem witness_bad_scales_roth3 :
    rothNum 3 1 = 1 ∧ rothNum 3 2 = 2 ∧ rothNum 3 4 = 3 ∧
    dyadicDefect (rothNum 3) 0 = 0 ∧
    dyadicDefect (rothNum 3) 1 = 1 ∧
    weightedDefectSum (rothNum 3) 0 2 = 1 := by
  decide

end MORQ71NonVacuity
