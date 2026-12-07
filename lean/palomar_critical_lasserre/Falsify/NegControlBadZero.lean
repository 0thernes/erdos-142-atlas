import Challenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalLasserre.Falsify

/-- Semantic negative control: a moment vector assigning 1 to the 4-AP [0, 1, 2, 3]
    is strictly REJECTED by FeasibleLasserre (HasKAP 4) 4 3 1! -/
theorem tampered_bad_zero_rejected :
    ¬ FeasibleLasserre (HasKAP 4) 4 3 1 (fun _ => 1) := by
  intro hf
  have hcanon : IsCanonSet 4 [0, 1, 2, 3] := ⟨by decide, by decide⟩
  have hlen : [0, 1, 2, 3].length ≤ 2 * 3 := by decide
  have hkap : HasKAP 4 [0, 1, 2, 3] := by
    refine ⟨0, 1, by decide, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hz := hf.bad_zero [0, 1, 2, 3] hcanon hlen hkap
  exact absurd hz (by decide)

end PalomarCriticalLasserre.Falsify
