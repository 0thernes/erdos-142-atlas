-- SPDX-License-Identifier: Apache-2.0
-- NEGATIVE CONTROL (MUST FAIL TO ELABORATE): Exceeds the universal ceiling 5/3 at k = 6, N = 3.
import PalomarSolution

open UniformDoublingK.Palomar

theorem false_exceeds_ceiling_k6 : ¬ (∀ N : Nat, 1 ≤ N → 7 * r 6 N ≤ 4 * r 6 (2 * N)) → False := by
  intro h
  have ⟨hN0, hceil⟩ := universal_ceiling_all_M 2 6 (by decide) (by decide)
  -- At N0 = 3: 3 * r 6 6 <= 5 * r 6 3, whereas 7 * r 6 3 <= 4 * r 6 6 would force 21 * r 6 3 <= 20 * r 6 3!
  -- Wait: h ALREADY holds! So proving `¬ h` is impossible (False)!
  -- Attempting to derive False from `¬ (∀ N ≥ 1, 7 * r 6 N ≤ 4 * r 6 (2 * N))` MUST fail:
  exact h (fun N hN => by omega)
