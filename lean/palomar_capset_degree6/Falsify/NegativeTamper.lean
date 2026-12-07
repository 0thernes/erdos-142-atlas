-- SPDX-License-Identifier: Apache-2.0
import Challenge

/-!
# Negative Tamper Control (`lean/palomar_capset_degree6/Falsify/NegativeTamper.lean`)

Intentionally FALSE claim: asserts `27 * (-t2Dual) ≤ 80 * t1Dual + (-t2Dual)` (denying the strict
n = 4 cap-set phase transition margin `14,425,398`). Lean MUST reject this file with exit ≠ 0!
-/

namespace PalomarCapSetDegree6

theorem false_tamper_claim : 27 * (-t2Dual) ≤ 80 * t1Dual + (-t2Dual) := by decide

end PalomarCapSetDegree6
