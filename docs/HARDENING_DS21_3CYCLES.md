# Three-Cycle Hardening Audit — DS21 Degree-6 Cap-Set Sandwich & Universal Prime-Resonance 4-Link Chain (Paper 21)

- **Date:** 2026-12-07
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Scope:** Zero-Mathlib Lean 4.35.0 modules (`Lasserre3CapSetCert`, `Lasserre3CapSetPairs`, `Lasserre3CapSetBarrier`, `Lasserre3CapSetUpper`, `Lasserre3CapSetF33Exact`, `SA2PrimeResonanceAllOddP`, `VerifyCapSetDeg6SandwichAxioms`), live negative tamper control (`NegativeTamperCapSetDeg6.lean`), standalone zero-import Palomar package (`lean/palomar_capset_deg6_sandwich/`), 6-toolchain polyglot native & exotic suite (`lab/capset_deg6_sandwich_chain/`), permanent test suite (`lab/tests/test_capset_deg6_sandwich_chain.py`), pure-math journal Paper 21 (`papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance/`), and canonical atlas registers/front doors/site/manifests.

---

## Cycle 1 — Proof Engineering, Multi-Kernel Certification, Polyglot Suite & 10-Class Defect Sweep

| Finding Class | Observed Defect / Risk | Concrete Fix & Verification Evidence |
|---|---|---|
| `bug` | `Lasserre3CapSetF33Exact.lean` initially stalled on `addF33_subF33_cancel` / `addF33_injective` because `omega` scraped 12+ outer div/mod hypotheses; Links 3–4 emitted Lean 4.35.0 deprecation warnings on `if_pos`/`if_neg`/`ite_cond_eq_true`/`ite_cond_eq_false`. | Extracted small `decide` base-3 lemmas + `clear` before `omega` (compile dropped to `48.39s`) and replaced all deprecated rewrites with `ite_eq_left_of_eq_true`/`ite_eq_right_of_eq_false`; all 7 modules compile cleanly under `-DwarningAsError=true` with `0` warnings. |
| `error` | Three docstrings in `SA2PrimeResonanceAllOddP.lean` claimed `(choice-free)` on theorems using `grind` (which depends on `Classical.choice`); initial Palomar check wrote `267/100` for the sandwich width ratio instead of exact `765/287 ≈ 2.6655`. | Audited `#print axioms` verbatim across all 26 flagship theorems, removed inaccurate `(choice-free)` docstrings while accurately reporting the 7 choice-free `[propext, Quot.sound]` and 2 zero-axiom theorems, and locked exact `765/287 > 266/100` across Lean, Zig, and Paper 21. |
| `issue` | `nanoda_bin` hit Windows' fixed 1 MiB PE main-thread stack limit (`3221225725`) on Link 4B's 290-pattern `RookFolnerFast` WHNF reduction for `H_17`. | Isolated Section 1–2 (`9` universal coprime-step & odd unit-det theorems) clearing **6/6 kernels** (`nanoda_bin` `3,832` decls, `2.03s`) alongside Links 1, 2, 3, Master Synthesis, and zero-import Palomar (`22/26` flagship + `6/6` Palomar at 6/6 kernels), while certifying Link 4B `H_17` across **5/6 Lean kernels** (`2,759` decls) + Safe Rust `i128` bit-exact verification and transparently documenting the OS stack ceiling in Paper 21 §8. |
| `problem` | Safe Rust and ISO C11+ASM initially computed `s * Ms - U^T U` instead of `s * s * Ms - U^T U`, and Zig 0.17.1 removed `std.fs.File.stdout()`. | Repaired `s * s` scaling matching `Lasserre3CapSetCert.verifyCholeskyDD` verbatim and upgraded Zig to `std.Io.File.stdout().writer(init.io, &out_buf)`; all 6/6 polyglot verifiers passed with zero warnings and zero leftover binaries. |
| `concern` | Strict pure-math isolation of Paper 21 from exploratory Moonlab/QGTL/QRNG diagnostics. | Quarantined `moonlab_qgtl_capset_bridge.c` and its receipt strictly inside `lab/capset_deg6_sandwich_chain/quantum_quarantine/` (reporting an honest null `200v200` RCT on $\mathbb{F}_3^4$: QRNG `17.230 ± 0.581` vs PRNG `17.285 ± 0.635`); guarded permanently by `test_journal_papers.py::test_08` (0 hits). |
| `dilemma` | Concurrent sibling commits landed Papers 19 & 20 on `main` and left untracked sibling working files (`lab/pg3_sos_rook_chain/`, `lean/Lasserre3CapSetPG3*.lean`, `SOURCES.md`). | Verified `papers/journal/` live before authoring to take unused slot **Paper 21**, preserved every sibling file untouched (`AGENTS.md` Hard Rule 7), and staged strictly our own files. |
| `conflict` | `AGENTS.md` sits at `32,755 B` (`13 B` below Build Standard `A32` 32 KiB limit). | Kept `AGENTS.md` untouched within `A32`, recording all DS21 / Paper 21 results cleanly in `README.md`, `CHANGELOG.md`, `HARDENING_LOG.md`, `papers/journal/INDEX.md`, `CLAIMS.md`, `LEAN_WILLS.md`, and `site/*.html`. |
| `gap` | Ensuring zero-symmetry concrete confirmation of Link 1 (`M_3` on $\mathbb{F}_3^2$) and Link 3 (`M_2` on $\mathbb{F}_3^3$) independently of algebraic orbit/Fourier reductions. | Added a C++20/OpenMP dense Jacobi eigensolver (`verify_chain_cpp20.cpp`) directly constructing the raw $118\times 118$ $M_3(\mu_{\mathrm{Cap},3})$ ($\lambda_{\min} = 5.727\times 10^{-4}$, obj $1.5$) and raw $379\times 379$ $M_2(\mu_{L_2})$ ($\lambda_{\min} = 9.473\times 10^{-6}$, obj $10.4$) with zero symmetry reduction. |
| `hole` / `blindspot` | Paper 21 initial draft contained 1 hype word (`Breakthrough`), `$|\code{...}|$` math-mode conflict, `F3^3` PDF bookmark warning, 6 overfull/underfull hboxes, 4 literal `\_` backslash escapes inside `\code`/`\codesm` caught on visual inspection, and `.lake/` build cache inside `lean/palomar_capset_deg6_sandwich/`. | Fixed all TeX and visual defects (`0` warnings, `0` overfulls, `0` underfulls), re-audited rendered PNG pages via `pypdfium2` + `read_file`, and deleted `lean/palomar_capset_deg6_sandwich/.lake/`. |

---

## Cycle 2 — Paper 21 Visual Audit, Clean-Room Bundle & Regression Guard Verification

- **Manuscript:** `papers/journal/paper21-capset-deg6-sandwich-and-prime-resonance/dist/Donahue_2026_capset_deg6_sandwich_and_prime_resonance.pdf`
  - `11 pp`, `190,420 B` (`< 5 MiB` A24), `0` TeX warnings, `0` overfull hboxes, `0` underfull hboxes, `0` `lint_math_prose.py` findings (Cycle 3 caught and fixed 1 ASCII `>=` inside `\texorpdfstring` on line 118 of `main.tex`).
  - PDF SHA-256: `bcc40fabb36c034d` (full hash sealed in `dist/SHA256SUMS`).
  - Clean-room `arxiv_submission.tar.gz`: `19,630 B`, members `["main.bbl", "main.tex", "refs.bib"]`, SHA-256 prefix `a06b3537f49ab768`.
  - Visual page-by-page audit (all 11 rendered PNG pages via `pypdfium2`, plus re-verification of Pages 3, 5, 9, 10 after polish): zero clipping, zero literal backslash escapes, crisp balanced tables and display equations.
- **Automated regression guards:**
  - `lab/tests/test_journal_papers.py`: `10/10 OK` across all 22 registered manuscripts (including all 26 Paper 21 verbatim Lean symbols).
  - `lab/tests/test_capset_deg6_sandwich_chain.py`: `5/5 OK` (all 7 Lean files, `26/26` axiom audit, zero-import Palomar 6/6 kernels + live tamper, full chain multi-kernel receipt + live tamper, all 6 polyglot receipts, zero leftover binaries).

---

## Cycle 3 — Canonical Register Sync, Full Repository Gates & Clean Commit to `main`

- Regenerated `BOUND_ZOO.csv`, `FINDINGS.tsv`, `grok-dossier/OPEN_ISSUES_REGISTER.md`, `CLAIMS.md`, `LEAN_WILLS.md`, `lab/out/coverage.csv`, `lab/out/dedupe.json`, `site/*.html`, and sealed SHA-256 manifests (`MANIFEST.sha256`, `RELEASE_MANIFEST.sha256`, `data/MANIFEST.sha256`).
- Verified every repository gate fresh (`Audit-Repo.ps1` `73/73 = 100.0%`, `novelty_gate.py`, `check_front_door.py`, `lean_sorry_fence_audit.py`, `repo_map.py --check`, `lint_math_prose.py`, `citation_integrity.py --offline`, `make_manifest.py --check`, all unit tests, zero leftover binaries) before committing strictly our files to `main`.
