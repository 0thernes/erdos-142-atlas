# Paper 2a — The Exact 3-Cap Number of AG(3,5) and the Modulus-Five Heisenberg Group: m_3(AG(3,5)) = alpha_4(H_5) = 42

- **Target Venue:** *Designs, Codes and Cryptography* (short note — exact venue of Edel–Landjev 2010 and Elsholtz–Pach 2020)
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Hybrid `proof-checked` (Lean 4.35.0 bijection, 42-point witness, 155-plane reduction, implication bridge) + `computer-assisted` (dual C++20 + Safe Rust `u128` exhaustive 14-orbit planar-pencil refutation). Erdős Problem #142 remains open.
- **Lean Modules & Verifiers:** `lean/HeisenbergH5.lean`, `lean/H5AffineCap.lean`, `lab/neon_frontier_chain/h5_pencil_solver_v2.cpp`, `lab/neon_frontier_chain/h5_verify_rust.rs`
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_ag35_cap42.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper2a-ag35-cap42 Donahue_2026_ag35_cap42
cd lean
lake build HeisenbergH5 H5AffineCap
```
