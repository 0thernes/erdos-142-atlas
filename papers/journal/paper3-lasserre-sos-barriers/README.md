# Paper 3 — Universal Higher-Order Lasserre Blindness, Order-2 Linear Barriers, and Degree-6 Sum-of-Squares Separation on Progression-Free Hypergraphs

- **Target Venue:** *SIAM Journal on Optimization* / *Experimental Mathematics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Headline Result:** Unconditional zero-Mathlib Lean 4.35.0 proofs of (i) **`L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 16` for all `N : Nat`** (`lean/Lasserre2LinearBarrier.lean`, sharpened to **`N / 10`** via 52-point exact rational line-intersection census in `lab/q7_linear_l2/verify_q7_linear.py`), and (ii) **Universal Higher-Order Lasserre Barriers** (`lean/HigherOrderLasserreBarrier.lean`, 6 independent Lean kernels + standalone Palomar package `lean/palomar_higher_lasserre/`): `L_r^+(H_k(N)) ≥ (2/7) N` for all `r ≥ 2, k ≥ 2r, N`, abstract bounded-pair-codegree linear blindness `L_r^+(H) ≥ N / (2 + 8^r(r + r^2 Δ_2 k + 1)^r)` for all `r ≥ 1, k ≥ r + 2, N` (including Degree-6 SoS on `H_5` and Degree-8 SoS on `H_6`), and exact `k = r + 1` sharpness, alongside finite interval upper bounds (`0.384367` at `N=29`), the cyclic prime frontier `p = 5..41` (exact first prime gap at `p = 41`), and pure-kernel strict `L_3^+(Z_13) < L_2^+(Z_13)` (`lean/Lasserre3CyclicSOS.lean`). Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_lasserre_sos_barriers.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper3-lasserre-sos-barriers Donahue_2026_lasserre_sos_barriers
python -B lab/q7_linear_l2/verify_q7_linear.py
cd lean
lake build Lasserre2LinearBarrier Lasserre2Cert Lasserre3CyclicSOS
lake env lean VerifyLinearL2Axioms.lean
lake env leanchecker Lasserre2LinearBarrier
```
