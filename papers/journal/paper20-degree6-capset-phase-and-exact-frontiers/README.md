# Paper 20 — Unconditional Degree-6 Sum-of-Squares Cap-Set Phase Transitions, Exact Maker–Breaker Threshold $M_{\mathrm{BF}}(5) = 32$, and Exact Bounded-Difference Cutoff Closures

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. Erdős Problem #142 on $r_k(N)$ remains open.
- **Pure-Math Scope:** Pure-mathematics manuscript completely isolated from exploratory quantum/QRNG diagnostics.

## Artifacts

- `main.tex` / `refs.bib`: Playbook v1.3 Gold Standard AMS-LaTeX source
- `dist/Donahue_2026_degree6_capset_phase_and_exact_frontiers.pdf`: Compiled PDF (`0` warnings, `0` overfull boxes)
- `dist/arxiv_submission.tar.gz`: Clean-room arXiv bundle (`main.tex`, `main.bbl`, `refs.bib`)
- `dist/SHA256SUMS`: Cryptographic SHA-256 manifest

## Primary Machine-Checked & Dual-Verified Artifacts

- `lean/Lasserre2LocSubBoundary.lean`, `lean/Lasserre3LocH4.lean`
- `lean/Lasserre3CapSetData.lean`, `lean/Lasserre3CapSetPhase.lean`
- `lean/CompositeCutoffLaws.lean`, `lean/VerifyCapSetPhaseAxioms.lean`
- `lean/palomar_capset_degree6/` (zero-import standalone Palomar package, 6/6 Lean 4.35.0 kernels)
- `lab/v023_frontier_chain/` (independent C++20, Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM, and Eshkol AD verifiers & sealed receipts)
