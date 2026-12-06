import Challenge
import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarErdos142V22

/-- Adversarial negative controls ensuring no vacuous/degenerate definitions:
    1. `IsPrime 4` is provably false (`gcd 2 4 = 2 ≠ 1`);
    2. `IsDensity k D a 0` is provably false (`0 < 0` impossible);
    3. `[true, true, true]` is provably NOT `Admissible 3 1`;
    4. Flipping bit 5 of `mask49_k7` destroys 7-AP-freeness at `D = 7`. -/
theorem adversarial_checks :
    (¬ IsPrime 4) ∧
    (∀ k D a : Nat, ¬ IsDensity k D a 0) ∧
    (¬ Admissible 3 1 [true, true, true]) ∧
    (¬ checkMaskFree7 7 7 49 (mask49_k7_val + 32) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := h.2 2 (by decide) (by decide)
    exact absurd h2 (by decide)
  · intro k D a h
    exact Nat.lt_irrefl 0 h.1
  · intro h
    exact h 0 1 (by decide) (by decide) (by decide)
  · decide

end PalomarErdos142V22
