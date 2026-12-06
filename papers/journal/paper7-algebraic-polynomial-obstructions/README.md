# Paper 7 — An Algebraic and Polynomial Obstruction Chain in Progression-Free Combinatorics: Multi-Kernel Lean 4 Certification Across Six Frontier Tracks

- **Target Venue:** *Journal of Combinatorial Theory, Series A* / *Combinatorica* / *Journal of Automated Reasoning*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Headline Result:** Unifies six structurally linked, zero-Mathlib Lean 4.35.0 formalizations (48 headline theorems across 7 modules, certified by 5 independent Lean kernels — `lean 4.35.0`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin` — plus standalone Palomar package `lean/palomar_obstruction_chain/` and clean-room Zig / Safe Rust / C++20+ASM verifiers):
  1. Sharp Order-2 Lasserre `L_2^+(H_3(N)) ≥ N/10` (`lean/Lasserre2SharpN10.lean`) & All-Order `L_r^+(H_{2r}(N)) ≥ (2/7) N` (`lean/LasserreHigherKBarrier.lean`);
  2. All-Group, All-Field Karingula–Lovett Maximal Slice Rank `≥ |G|` for `k ≥ 4` (`lean/SliceRankObstruction.lean`);
  3. Exponential-to-Linear Excess Collapse `α_4((Z/4Z)^n) ≤ 2^(2n-1) + n + 3` for all `n ≥ 4` (`lean/Z4ExponentialDrop.lean`);
  4. Even- & Odd-Order Class-2 Nilpotent Sabatini Baer Transfer (`lean/SabatiniEvenBaerTransfer.lean`);
  5. All-Modulus Csajbók–Nagy Cyclic 3-AP Saturation `s_3(Z/mZ) < 2√m` (`lean/CsajbokNagyAllMSat.lean`);
  6. Unconditional All-`N` Strict 4-AP Avoider–Enforcer Closure (`lean/AvoiderEnforcerK4N16Uncond.lean`, 50,357-step zero-`native_decide` DAG).
  Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_algebraic_polynomial_obstructions.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
py -3.12 scripts/build_journal_paper.py papers/journal/paper7-algebraic-polynomial-obstructions Donahue_2026_algebraic_polynomial_obstructions
py -3.12 lab/obstruction_chain_engine/verify_five_kernels_chain.py
py -3.12 lean/palomar_obstruction_chain/run_palomar_5kernel_audit.py
py -3.12 lab/obstruction_chain_engine/run_all_native_engines.py
```
