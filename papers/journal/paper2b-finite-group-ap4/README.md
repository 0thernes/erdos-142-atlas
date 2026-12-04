# Paper 2b — Rank Obstruction in (Z/4Z)^n, Commutator Rigidity at Order 64, and Progression-Free Caps in Finite Groups

- **Target Venue:** *Designs, Codes and Cryptography* / *Journal of Combinatorial Theory, Series A*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** Pure-kernel Lean 4.35.0 (`Exponent4GroupBound`, `Z4RankObstruction`, `Order64AbelianComplete`, `Order64_Z8xZ8_LRAT`, `Order64CommutatorStaircase`, `NonAbelianInfiniteAP4`, `Extraspecial3APEscape`, `NonAbelianOrder16Atlas`, `NonAbelianOrder32Splitting`), plus triple-verified `Q_8 × Q_8 = 28` control. Erdős Problem #142 remains open.
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_finite_group_ap4.pdf`
  - `dist/arxiv_submission.tar.gz`
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper2b-finite-group-ap4 Donahue_2026_finite_group_ap4
cd lean
lake build Exponent4GroupBound Z4RankObstruction Order64AbelianComplete Order64_Z8xZ8_LRAT Order64CommutatorStaircase NonAbelianInfiniteAP4 NonAbelianOrder16Atlas NonAbelianOrder32Splitting
```
