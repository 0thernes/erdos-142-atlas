# Group 23 - Carry energy, matrix factorization, torus height and finite amplification gates

Five independently replayed scoped mathematical packets. No new global 4c coefficient, exact constant, solution to Erdős #142, outside priority, or independent registration claim.

| Packet | Result and boundary |
|---|---|
| Carry Energy | Conditional transfer using rational Markov product-state affine/bilinear score and potential. Five exact sparse nonnegative rational Farkas duals refute positive carry margin in five indicated fixed graphs only. |
| Factorized Matrix Carry | Gaussian factorization exact, stripe example volume 1/8, torsion improvement budget, two specific unchanged EHPS polygon instances ruled out by exact 977/1024 sumset cell coverage. Six Lean finite algebra helpers, not full Haar/geometric proof. |
| Torus Box Height | Analytic fixed-d transfer and absolute volume ≤1/2 under explicit nonnegative height/sublevel hypotheses; affine-circle bound for piecewise strongly convex heights and at most one q=3 grid category for trim <1/8. Three Lean arithmetic helpers; no universal geometric theorem in Lean. |
| Gu Half-Shift Amplification | Conditional subgroup residual exclusion gate; exact 238 strict rational witnesses refute unmodified gate for every nonzero binary half-target in ten pinned Gu finite blocks only, d=2..6 at two initial states. Strip repair remains unachieved. |

| Actual C07 Marked Chamber | A single exact rational Bernstein chamber of width 1/1024 of marked bin 7: source-defined residual >1/100000000. 78 axiom-free Lean integer declarations, not full C07. Nine linear and one quadratic guard-crossing checks. Source reconstruction receipt is original; independent arithmetic and fresh kernel replay repeated here. |

Original manifest and member SHA-256 pins in source-provenance.json; all original listed members verified prior to selecting public-safe author-created text, data and checkers. No raw logs, compiled binaries, third-party papers, private source paths or exploratory scripts included. Original paper TeX/notes retain mathematical scope; no claim that finite checks prove the analytic results.

## Isolated replay instructions

Use Python 3.14 UTF-8 mode in a disposable copy, one packet directory at a time:

- Carry Energy: python -X utf8 -B dual-check.py
- Factorized Matrix Carry: python -X utf8 -B verify.py; python -X utf8 -B ehps-cover.py
- Torus Box Height: python -X utf8 -B verify.py
- Gu Half-Shift Amplification: python -X utf8 -B verify.py
- Actual C07 Marked Chamber: python -X utf8 -B independent_check.py; python -X utf8 -B verify-crossings.py; optional exact source reconstruction with python verify_chamber.py path/to/base_profile.json (see immutable public source and profile pins in its own README).

For Lean 4.36.0, run lean +leanprover/lean4:v4.36.0 -o Gaussian.olean Gaussian.lean (or TorusBox.olean/TorusBox.lean in its own folder). Put that disposable directory on LEAN_PATH and run elan run leanprover/lean4:v4.36.0 leanchecker --fresh Gaussian (or TorusBox). C07 similarly uses BernsteinCheck.lean / BernsteinCheck. Same-kernel fresh replay is not an independent kernel implementation. Receipts record isolated exit codes and exact semantic reproduction of the supplied JSON outputs.

Primary-source pins: Gu proof 313f0c257094b1c48ebd01b0a9d8598ae73de5a9, EHPS arXiv:2406.12290v1. See individual papers for links and precise scope.
