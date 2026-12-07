# Paper 13 — Universal Critical-Diagonal Sum-of-Squares Blindness, Full-Plane Rook Duality, Mod-7 Equianharmonic Closure, and `M_BF(5) <= 34`

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA (`0_0@0thernes.art`)
- **Target Venues:** *SIAM Journal on Optimization* / *Mathematical Programming* / *Journal of Combinatorial Theory, Series A*
- **Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 remains open.**
- **License:** Apache-2.0 (referenced OEIS sequences remain CC BY-SA 4.0)
- **Scope:** Strictly pure mathematics & zero-Mathlib Lean 4.35.0 formal verification (zero exploratory quantum/QRNG mentions).

## Contents

- `main.tex` — AMS-LaTeX manuscript (`amsart`, 11pt, 0 warnings, 0 overfulls)
- `refs.bib` — Complete, verified BibTeX bibliography
- `dist/Donahue_2026_critical_lasserre_and_universal_rook_duality.pdf` — Frozen compiled PDF (< 5 MiB, A24 compliant)
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv bundle (`main.tex`, `main.bbl`, `refs.bib`)
- `dist/SHA256SUMS` — Cryptographic SHA-256 manifest

## Primary Formal & Computational Artifacts

- `lean/UniversalCriticalLasserre.lean` (6/6 Lean kernels)
- `lean/UniversalRookDuality.lean` (6/6 Lean kernels; 8/9 choice-free `[propext, Quot.sound]`)
- `lean/SA2PrimeResonanceClosure.lean` (6/6 on equianharmonic obstruction; 5/6 on `RookFolnerSA.checkCert` duals + Safe Rust `i128` verification)
- `lean/VerifyV023CriticalDualityAxioms.lean` (27/27 standard axioms)
- `lean/palomar_v023_critical_duality/` (standalone 0-import Palomar package, 6/6 kernels + live tamper)
- `lab/v023_critical_duality/` (independent Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM ASM, C++20/OpenMP/BMI2, compiled Eshkol AD verifiers & `M_BF(5) <= 34` receipt)
