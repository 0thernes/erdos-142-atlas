# Statement Fidelity Audit

Every Lean 4.35.0 target in `lean/PalomarChallenge.lean` and `lean/PalomarSolution.lean` matches the exact mathematical quantities used by both `verify.py` and `verify_independent.py`:

- **Exact Parameter Parity:** `n = 49152`, `j0 = 18116`, `j1 = 20702`, `pieces = 21`, `step = 21`, `q = 441`, `kappa = 17/2500`, `d0 = 21/10000`, `lam = 145129603/250000000`, `aux = 36282401/62500000`, `b0 = 2533/2000`, `b1 = 381/500`, `eps_pos = eps_neg = 7/200000`, `delta_H_max = 1/25000`.
- **Zero-Trust Derived Rationals:** `Behrend4cSigned.CertParams.derived_identities_exact` proves every reduced rational (`qA`, `qB`, `qG`, `qT`, `qR`, all 5 reciprocals, `qBt0`, `qBtT`, `qG0Pos`, `qG0Neg`, `qG1Pos`, `qQPosR`, `qQNegR`, `qBPrimeAbs`, `qBetaM`, `qWeightedBeta2`, `qCoeffBdry`, `qNegCurvLB`, `qTermVUB`, `qPosCurvUB`) equals its definitional expression by exact cross-multiplication (`[]` axioms).
- **Zero-Trust `atanh` Chain:** `zInvLam_exact`, `lamA_chain_exact`, `lam_tail_and_ub_exact`, and `twoA_chain_exact` verify every power and partial sum of the 10-term positive-term `atanh` series and exact geometric remainder term (`[]` axioms).
- **Non-Vacuity & Sharpness:** `NonVacuity.lean` exhibits concrete witnesses satisfying every conditional hypothesis; `AdversarialTests.lean` refutes over-tightening to `2.505332345` and refutes dropping `4*δ < D`, `h ≤ κ`, or `0 ≤ δ`.
