/-
Live Negative Tamper Test (0thernes-research-publishing §3.1).
This file MUST FAIL to typecheck with non-zero exit code!
`satWitness16 = [5, 6, 9, 10]` saturates `[0, 16)`, NOT `[0, 17)` (since `16` is unblocked:
`2*10 - 5 = 15 < 16`).
-/

import Neon4Erdos142.ExactWitnesses

theorem tampered_false_saturation_17 :
    Neon4Erdos142.checkSatCertBool 17 Neon4Erdos142.satWitness16 Neon4Erdos142.cert16 = true := by
  decide
