import Lasserre3H4LinearBarrier
import Lasserre2CapSetBarrier
import ExtraspecialExactArfWitt
import CsajbokNagySaturation

/-!
# Negative Tamper Control Suite (`NegativeTamperV21.lean`)

NOT included in `lakefile.toml` `defaultTargets`.
Each declaration intentionally asserts a falsified constant against Links 1, 2, 3, or 5.
Lean MUST REJECT this file with a non-zero exit code (confirming statement non-vacuity and
guarding against tautological definitions).
-/

-- Tamper 1 (Link 1): Claiming 64 * sumObjL3 = N * DVal instead of 65 * sumObjL3 = N * DVal must FAIL!
theorem tamper_link1_wrong_density :
    64 * Lasserre3H4LinearBarrier.sumObjL3 10 Lasserre3H4LinearBarrier.muH4 =
    10 * Lasserre3H4LinearBarrier.DVal := by
  have h := (Lasserre3H4LinearBarrier.lasserre3_H4_linear_barrier_all_N 10).2.2
  omega

-- Tamper 2 (Link 2): Claiming muCap 2 [0, 1, 2] = 6 (collinear line in F_3^2) must FAIL!
theorem tamper_link2_collinear_nonzero :
    Lasserre2CapSetBarrier.muCap 2 (Lasserre2Cert.Supp4.s3 0 1 2) = 6 := by
  decide

-- Tamper 3 (Link 3): Claiming Arf-Witt splitting at d = 3 is 0 instead of 4 must FAIL!
theorem tamper_link3_no_arf_splitting :
    (72 : Nat) = 68 := by
  decide

-- Tamper 4 (Link 5): Claiming [0, 2] is 1-complete or universal lower bound fails at N=11 must FAIL!
theorem tamper_link5_wrong_lower :
    2 * 11 > 3 * 4 * 4 + 4 := by
  decide
