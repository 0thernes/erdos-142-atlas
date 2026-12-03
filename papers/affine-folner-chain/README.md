# The Affine–Følner Chain for Progression-Free Hypergraphs

- **Author:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, WA, USA (Research Brand: `0thernes`)
- **Date:** December 2, 2026
- **Scope Note:** This monograph does **not** solve Erdős Problem #142 (`$10,000`, open) or improve asymptotic bounds on `r_k(N)`. It establishes a five-link chain of machine-checked structural theorems across five concrete open subproblems on progression hypergraphs `H_k(N)` and finite-group 4-AP hypergraphs `H_4(G)`.

## Deliverables (`dist/`)

- `dist/Donahue_2026_erdos142_affine_folner_chain.pdf` — 10-page AMS-LaTeX preprint compiled with Tectonic 0.17.0 (`0` warnings, `0` overfull/underfull boxes, all 10 pages visually audited).
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv source bundle containing `main.tex`, `refs.bib`, and `main.bbl` (verified via clean-room unpack + recompile).
- `dist/SHA256SUMS` — Cryptographic SHA-256 digests of the frozen PDF and arXiv bundle.

## Reproducible Build

```bash
tectonic -X compile main.tex --outdir build
```

## Machine-Checked Proof & Verification Chain

- **Lean 4.35.0 proofs (15 modules, zero Mathlib, zero `sorry`/`admit`/`native_decide`, standard axioms only, `leanchecker` EXIT 0):** `lean/SA2ExactLimit.lean`, `lean/SAHierarchyExact.lean`, `lean/RookFolnerSA.lean`, `lean/ErdosSelfridgeKAP.lean`, `lean/MakerBreaker4AP_{MF,BF17,BF16_Data,BF16_A,BF16_B,BF16}.lean`, `lean/MakerBreakerKAPMaster.lean`, `lean/NonAbelianInfiniteAP4.lean`, `lean/Order64_Z8xZ8_LRAT_{Data,Certs,}.lean`.
- **Six-language independent verification & tamper suite:** `lab/affine_folner_suite/` (Safe Rust `#![forbid(unsafe_code)]`, Zig 0.17.0 `ReleaseSafe`, C++20/OpenMP/BMI2, Compiled Eshkol v1.3.6-evolve, WSL `lrat-check`, Python 3.12).
- **3-Cycle Hardening Audit:** `docs/HARDENING_AUDIT_3CYCLES.md`.
