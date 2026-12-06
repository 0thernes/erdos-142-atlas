# Paper 4 — Super-Square-Root Saturation, Prime-Base Lifting, and Exact 4-AP Censuses for Progression-Free Sets

- **Target Venue:** *The Electronic Journal of Combinatorics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Zero-Mathlib Lean 4.35.0 (`SaturationK4Theory.lean`, `SaturationEnergyGap.lean`, `PrimeBaseSaturation.lean`, `HigherKSaturation.lean` — 6-kernel verified `s_p(p^t) ≤ (p-1)^t` for all prime `p ≥ 3`, composite obstructions `b ∈ {8,9,10}`, and endpoint witnesses `s_5(42) ≤ 18, s_6(35) ≤ 20` — plus `SaturationK4Exact.lean`) + Zig 0.17.0 native LRAT verification for `s_4(4..33)` and exact CaDiCaL SAT censuses `s_4(1..46)`, `s_5(1..42)`, and `s_6(1..35)`. Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_ap_saturation.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper4-ap-saturation Donahue_2026_ap_saturation
cd lean
lake build SaturationEnergyGap PrimeBaseSaturation SaturationK4Exact
```
