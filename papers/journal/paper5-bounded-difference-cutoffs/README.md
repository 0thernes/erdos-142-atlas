# Paper 5 — Bounded-Difference Progression-Free Densities Beyond Raff–Zeilberger

- **Target Venue:** *Experimental Mathematics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Hybrid `proof-checked` (Lean 4.35.0 lossless compression `GeneralCompression.lean`, periodic witnesses, sharp intercepts, `RothEscapeCascade.lean`, `HigherCutoffsFrontier.lean`) + `computer-assisted` (multi-language Zig/Rust/C++20/ASM potential verifiers closing 117 additional exact entries beyond Raff–Zeilberger 2009). Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_bounded_difference_cutoffs.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper5-bounded-difference-cutoffs Donahue_2026_bounded_difference_cutoffs
cd lean
lake build GeneralCompression Cutoff52Plateau Cutoff65Plateau Cutoff69Plateau Cutoff23Plateau Cutoff27Plateau Cutoff5_25 HigherCutoffsFrontier RothEscapeCascade
```
