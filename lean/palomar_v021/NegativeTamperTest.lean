import Challenge

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Deliberately false claim: constant-1 moment functional satisfies FeasibleLasserre 3 3 3 1.
-- Every sound kernel MUST reject this file with a non-zero exit code!
theorem live_tamper_must_fail :
    PalomarV021.FeasibleLasserre 3 3 3 1 (fun _ => 1) := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · intro U _ _ _ _; rfl
  · intro _; exact Int.le_refl 0
