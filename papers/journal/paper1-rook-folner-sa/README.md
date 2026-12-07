# Paper 1 — Exact Sherali–Adams Limits and Rook-Placement Følner Duality on Arithmetic-Progression Hypergraphs

- **Target Venue:** *SIAM Journal on Discrete Mathematics (SIDMA)* / *Mathematical Programming*
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Epistemic Scope:** 100% pure-kernel Lean 4.35.0 Category A formal theorems (zero `sorry`, zero `native_decide`, zero external compute dependencies). Erdős Problem #142 remains open.
- **Lean Modules:** `SheraliAdamsUniversal.lean`, `SAHierarchyExact.lean`, `SA2ExactLimit.lean`, `SA2ExactSixThirteenths.lean`, `RookFolnerSA.lean`, `RookFolnerSAExt.lean`, `RookFolnerSA4Tower.lean`, `RookFolnerTower.lean`, `SAFrontierExact.lean`, `SA2ExactH8.lean`, `SA2UniversalAndK11Exact.lean`, `SA2FullCerts.lean`
- **Artifacts:**
  - `main.tex`, `refs.bib`
  - `dist/Donahue_2026_rook_folner_sa.pdf`
  - `dist/arxiv_submission.tar.gz` (clean-room `main.tex`, `main.bbl`, `refs.bib`)
  - `dist/SHA256SUMS`

## Build & Replay

```powershell
python scripts/build_journal_paper.py papers/journal/paper1-rook-folner-sa Donahue_2026_rook_folner_sa
cd lean
lake build SheraliAdamsUniversal SAHierarchyExact SA2ExactLimit SA2ExactSixThirteenths RookFolnerSA RookFolnerSAExt RookFolnerSA4Tower RookFolnerTower SAFrontierExact SA2ExactH8 SA2UniversalAndK11Exact SA2FullCerts
```
