# Paper 3 — Linear Blindness of Order-2 Lasserre and Degree-6 Sum-of-Squares Separation on Progression-Free Hypergraphs

- **Target Venue:** *SIAM Journal on Optimization* / *Experimental Mathematics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Headline Result:** Unconditional zero-Mathlib Lean 4.35.0 proof of **`L_2(H_3(N)) ≥ L_2^+(H_3(N)) ≥ N / 16` for all `N : Nat`** (`lean/Lasserre2LinearBarrier.lean`, closing Erdős #142 Atlas Tier-A Open Problem `Q7` Order-2 SDP half!), sharpened to **`N / 10`** via exact 52-point rational line-intersection census (`lab/q7_linear_l2/verify_q7_linear.py`), alongside finite interval upper bounds (`0.384367` at `N=29`), the cyclic prime frontier `p = 5..41` (exact first prime gap at `p = 41`), and pure-kernel strict `L_3^+(Z_13) < L_2^+(Z_13)` (`lean/Lasserre3CyclicSOS.lean`). Erdős Problem #142 remains open.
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
