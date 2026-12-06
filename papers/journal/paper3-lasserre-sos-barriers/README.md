# Paper 3 — Universal Higher-Order Lasserre Blindness, Order-2 Linear Barriers, and Degree-6 Sum-of-Squares Separation on Progression-Free Hypergraphs

- **Target Venue:** *SIAM Journal on Optimization* / *Experimental Mathematics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Headline Result:** Unconditional zero-Mathlib Lean 4.35.0 proofs (audited across 6 independent Lean kernels + standalone Palomar packages `lean/palomar_v021/` and `lean/palomar_higher_lasserre/`) of: (i) the **first unconditional all-$N$ Order-3 Lasserre (Degree-6 SoS) barrier on Roth's 3-AP hypergraph** `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1,500,000 * ceil(N^(1/3))) = Omega(N^(2/3))` (`lean/Lasserre3BarrierH3.lean`); (ii) **sharp Degree-6 SoS and all-order Walsh barriers** `L_3^+(H_6(N)) ≥ (11/31) N` (within `1.34e-4` of `1/(1 + 6^(1/3))`), `L_3^+(H_5(N)) ≥ (1/5) N`, `L_r^+(H_{2r}(N)) ≥ (1/3) N` (`∀ r ≥ 3`), `liminf_{r→∞} inf_N L_r^+(H_{2r}(N))/N ≥ 1/2`, and bounded-pair-codegree blindness `∀ r ≥ 1, k ≥ r + 2` (`lean/LasserreUniversalBarrier.lean`, `lean/LasserreKMinus2Barrier.lean`, `lean/HigherOrderLasserreBarrier.lean`, `lean/LasserreAllLevelBarrier.lean`); (iii) **sharp Order-2 Lasserre linear barrier `L_2^+(H_3(N)) ≥ N / 10` for all `N : Nat`** (`lean/Lasserre2LinearBarrier10.lean` and `lean/Lasserre2Sharp10.lean`, sharpening `N / 16` in `lean/Lasserre2LinearBarrier.lean`); (iv) **Q8 interval Order-2 Lasserre floor-gap resolution** certifying zero-float floor-tightness `floor(L_2(H_3(N))) = r_3(N)` for every `1 ≤ N ≤ 48` (`L_2(H_3(48)) ≤ 16.802545 < 17`) and the **first certified strict interval floor gap at `N = 50`** via exact integer Sylvester–Gershgorin congruence (`16 = r_3(50) < 17 < 17.095879565 ≤ L_2(H_3(50)) ≤ 17.302324`, corridor tightened to `[0.1000, 0.3461]`, `N_0 ∈ {49, 50}`); and (v) the cyclic prime frontier `p = 5..41` (first prime gap at `p = 41`) and pure-kernel strict `L_3^+(Z_13) < L_2^+(Z_13)` (`lean/Lasserre3CyclicSOS.lean`). Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_lasserre_sos_barriers.pdf` (`10 pp`, `201,005 B`, SHA-256 prefix `7e9e835daff37f60`)
  - `dist/arxiv_submission.tar.gz` (SHA-256 prefix `4435f4cdea181948`)
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper3-lasserre-sos-barriers Donahue_2026_lasserre_sos_barriers
python -B -m unittest lab/tests/test_lasserre3_h3_sa_frontier.py lab/tests/test_journal_papers.py -v
cd lean
lake build LasserreUniversalBarrier LasserreKMinus2Barrier Lasserre3BarrierH3 Lasserre2LinearBarrier10 VerifyL3H3SAFrontierAxioms Lasserre2LinearBarrier Lasserre2Cert Lasserre3CyclicSOS
lake env lean VerifyL3H3SAFrontierAxioms.lean
lake env leanchecker Lasserre3BarrierH3
```
