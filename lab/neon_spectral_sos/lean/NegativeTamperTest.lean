/-
  NegativeTamperTest.lean — Live negative control test.
  Deliberately asserts a FALSE cyclic bound (cap_3(Z_19) <= 5, refuted by cap_3(Z_19) = 6).
  The Lean 4.35.0 kernel MUST REJECT this file with non-zero exit code.
-/

import NeonSpectralSos

theorem tampered_false_cap3_p19 {S : Fin 19 → Bool} (hfree : NeonSpectralSos.Cyclic3APFree 19 S) :
    NeonSpectralSos.cyclicCard 19 S ≤ 5 :=
  NeonSpectralSos.cap3_cyclic_ub_p19 hfree
