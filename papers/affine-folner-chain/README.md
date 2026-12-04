# The Affine–Følner Chain for Progression-Free Hypergraphs (Edition 2.0)

- **Author:** Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Affiliation:** Independent Researcher, Spokane, WA, USA (Research Brand: `0thernes`)
- **Edition & Date:** Edition 2.0 (aligned with Erdős #142 Atlas `v0.20.0`, Edition 8.0, December 3, 2026)
- **Scope Note:** This monograph does **not** solve Erdős Problem #142 (`$10,000`, open) or improve asymptotic bounds on `r_k(N)`. It establishes a five-link chain of machine-checked structural theorems across five open subproblems on progression hypergraphs `H_k(N)` and finite-group 4-AP hypergraphs `H_4(G)`.

## Deliverables (`dist/`)

- `dist/Donahue_2026_erdos142_affine_folner_chain.pdf` — 13-page AMS-LaTeX preprint (Edition 2.0) with TikZ architecture diagram, standing notation & constants table, three algorithmic specifications, Playbook v1.3 Statement-Fidelity & Non-Vacuity Audit table, six-language verification matrix, and `v0.18.0+` frontier context (`Tectonic 0.17.0` EXIT 0, `0` warnings, `0` overfull/underfull boxes, `0` `lint_math_prose.py` hits, all 13/13 pages visually audited).
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv source bundle containing `main.tex`, `refs.bib`, and `main.bbl` (verified via clean-room unpack and Tectonic recompile, EXIT 0, `0` warnings).
- `dist/SHA256SUMS` — Cryptographic SHA-256 digests of the frozen PDF and arXiv bundle.

## Reproducible Build

```bash
tectonic -X compile main.tex --outdir build
```

## Machine-Checked Proof & Verification Chain

- **Lean 4.35.0 proofs (`15` modules, zero Mathlib, zero `sorry`/`admit`/`native_decide`, standard axioms only, `leanchecker` EXIT 0, `3/3` live kernel tamper tests rejected):** `lean/SA2ExactLimit.lean`, `lean/SAHierarchyExact.lean`, `lean/RookFolnerSA.lean`, `lean/ErdosSelfridgeKAP.lean`, `lean/MakerBreaker4AP_{MF,BF17,BF16_Data,BF16_A,BF16_B,BF16}.lean`, `lean/MakerBreakerKAPMaster.lean`, `lean/NonAbelianInfiniteAP4.lean`, `lean/Order64_Z8xZ8_LRAT_{Data,Certs,}.lean`.
- **Six-language independent verification & tamper suite (`< 5 MiB` Build Standard A24 compliant):** `lab/affine_folner_suite/` (Safe Rust `#![forbid(unsafe_code)]`, Zig 0.17.0 `ReleaseSafe`, C++20/OpenMP/BMI2, Compiled Eshkol v1.3.6-evolve, WSL Linux `lrat-check`, Python 3.12 `60`-file SHA-256 manifest).
- **Three-cycle hardening audit:** `docs/HARDENING_AUDIT_3CYCLES.md` and `seats/affine-folner-chain-ledger.tsv`.
