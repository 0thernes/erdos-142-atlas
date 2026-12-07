-- SPDX-License-Identifier: Apache-2.0
import Challenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetL3.Falsify

/-- Semantic negative control: a moment vector assigning 1 to the affine line `[0, 1, 2]` in `F_3^2`
    is strictly REJECTED by `FeasibleLasserre (HasLineF3 2) 9 3 1`! -/
theorem tampered_line_zero_rejected :
    ¬ FeasibleLasserre (HasLineF3 2) 9 3 1 (fun _ => 1) := by
  intro hf
  have hcanon : IsCanonSet 9 [0, 1, 2] := ⟨by decide, by decide⟩
  have hlen : [0, 1, 2].length ≤ 2 * 3 := by decide
  have hline : HasLineF3 2 [0, 1, 2] := ⟨0, 1, 2, by simp, by simp, by simp, by decide, by decide, by decide⟩
  have hz := hf.bad_zero [0, 1, 2] hcanon hlen hline
  exact absurd hz (by decide)

end PalomarCapSetL3.Falsify
