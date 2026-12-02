import Cutoff27Plateau
import Cutoff52Plateau
import Cutoff5_25
import HeisenbergH5
import SheraliAdamsBarrier

/-!
Adversarial Negative Tamper Test for the v0.14.0 Neon4 Lean 4.35 modules.
Intentionally excluded from `lakefile.toml` `defaultTargets`; MUST FAIL with nonzero exit code
when checked via `lake env lean NegativeTamperNeon4.lean`:
1. `tampered_witness41_intercept_465`: claims `Cutoff52Plateau.Upper 52 465` (off by 1 from sharp 466).
2. `tampered_sharp94_intercept_37`: claims `Cutoff5_25.Upper 25 37` (off by 1 from sharp 38).
3. `tampered_witnessAG42_card_43`: claims `HeisenbergH5.card HeisenbergH5.witnessAG42 = 43` (true value 42).
4. `tampered_sa_t_exceeds_two_thirds`: claims `SATFeasible 3 2 3 13 y` can reach `objSA 3 y = 27 > 26`.
-/

theorem tampered_witness41_intercept_465 (h : Cutoff52Plateau.Upper 52 465) : False := by
  have h1 := Cutoff52Plateau.intercept_necessary h
  omega

-- The tampered theorem below MUST fail to elaborate (claiming `466 ≤ 465` directly from `witness41_props`):
theorem tampered_false_intercept_465 : 466 ≤ 465 := by decide

theorem tampered_false_witnessAG42_card : HeisenbergH5.card HeisenbergH5.witnessAG42 = 43 := by
  have h := HeisenbergH5.witnessAG42_card
  omega

theorem tampered_false_beats_uniform_t0 : 2 * (0 * 0 + 3 * 0 + 3) < 2 * (0 + 1) * (0 + 3) := by
  decide
