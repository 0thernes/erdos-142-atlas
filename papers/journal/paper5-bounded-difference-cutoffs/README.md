# Paper 5 — Bounded-Difference Progression-Free Densities Beyond Raff–Zeilberger

- **Target Venue:** *Experimental Mathematics*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Hybrid `proof-checked` (Lean 4.35.0 lossless compression `GeneralCompression.lean`, `CutoffFrontierV021.lean` 6-kernel verified `strict_prefix_upper_sound` + `W91`/`W55`/`W27` periodic witnesses, `CutoffK7ExactLadder.lean` 6-kernel + `palomar-package/` universal prime-step exactness $\beta_p(1\text{--}(p-1))=(p-1)/p$, two-digit Cantor lifting $\beta_p(D)\ge (p-1)^2/p^2$, and $k=7$ lower/transfer theorems, sharp intercepts, `RothEscapeCascade.lean`, `HigherCutoffsFrontier.lean`) + `computer-assisted` (multi-language Zig/Rust/C++20/ASM potential verifiers closing 164 additional exact entries beyond Raff–Zeilberger 2009 — including the first exact $k=7$ ladder across $47$ of the first $48$ cutoffs — plus strict plateau breaks $17/91 \le \beta_3(85\text{--}90) \le 5/26 < 1/5$, $21/55 \le \beta_4(35\text{--}54) \le 5/13 < 2/5$, $5/9 \le \beta_5(25\text{--}26) \le 11/19 < 3/5$, and $36/49 \le \beta_7(8) \le 31/42$). Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_bounded_difference_cutoffs.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper5-bounded-difference-cutoffs Donahue_2026_bounded_difference_cutoffs
cd lean
lake build GeneralCompression Cutoff52Plateau Cutoff65Plateau Cutoff69Plateau Cutoff23Plateau Cutoff27Plateau Cutoff5_25 HigherCutoffsFrontier RothEscapeCascade CutoffFrontierV021 CutoffK7ExactLadder
```
