# 3-Cycle Hardening Audit Report — AG26 Four-Link Universal Frontier Chain (Paper 18)

- **Date:** 2026-12-07
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Release Scope:** Erdős #142 Atlas `v0.23.0` (`AG26B1`–`AG26B5`, `AG26F1`–`AG26F5`, Paper 18, `HARDENING_LOG.md` H41)
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**

## Index & Table of Contents
1. Scope Inventory (Lean 4 Modules, Standalone Zero-Import Palomar Bundle, 8-Language Native Suite, Paper 18, Tests)
2. Cycle 1 — Comprehensive Audit & 10-Class Defect Classification (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`)
3. Cycle 2 — Targeted Repairs, Clean Rebuilds, Visual PDF Re-Audit & Register Synchronization
4. Cycle 3 — Fresh End-to-End Verification Gate, Clean Multi-Agent Index Plumbing & Direct Commit to `main`

---

## 1. Scope Inventory

- **Main Zero-Mathlib Lean 4.35.0 Modules (`lean/`):**
  - Link 1: `AllKReducibleTowers.lean` (universal all-$m$ Dirichlet circle peeling $[0, m/(m+1))$, exact 1D sharpness obstruction, 2-fold half-mod lifting, exact all-$m$ wrap rigidity + $m = 2$ partial-wrap bifurcation `[0, 1/2, 0, 1/2, 0]`, universal all-$m$ tilted block induction at height $3/4$, and $(\mathbb{Z}/M\mathbb{Z})^n$ transfer; **6/6 kernels**, `con-leche`/`con-ron` `4,758` decls, `nanoda_bin` `5,091` decls in `4.36s`).
  - Link 2: `Lasserre2AllOddAbelian.lean` ($3.9\times$ record Degree-4 Lasserre barrier $L_2^+(H_3(G)) \ge \lvert G\rvert/10$ for $\gcd(\lvert G\rvert, 30) = 1$ or exponent $5$, unified across every odd prime $p \ge 3$ and every $n$, slashing the uniform Ellenberg–Gijswijt exponential separation threshold from $n \ge 33$ to $n \ge 14$ with zero-axiom `eg_uniform_gap_base14`; **6/6 kernels**, `con-leche`/`con-ron` `3,318` decls, `nanoda_bin` `3,628` decls in `6.16s`).
  - Link 3: `RookFolnerFastAnyR.lean` (general-round 16-bit bitmask depth-8 4-way radix-trie `PatTrie` Følner engine with optional 3-AP pruning; **6/6 kernels**, `con-leche`/`con-ron` `2,743` decls, `nanoda_bin` `3,045` decls in `2.24s`) & `SAFrontierH16AndRound3.lean` (14-rung exact $\lim \mathrm{SA}_2(H_{16})/N = 3{,}165/3{,}406$, first Lean Round-3 separations $\mathrm{SA}_3(H_7) < 186/229$ and $\mathrm{SA}_3(H_8) < 301/358$, first sub-$7/20$ Round-5 $\mathrm{SA}_5(H_3) \le 426{,}956/1{,}221{,}073 < 7/20 < 9/25$ + 3 negative tamper controls; **5/6 kernels** `lean`, `leanchecker`, `paranoid`, `con-leche`/`con-ron` `3,235` decls; `nanoda_bin` Windows 1 MiB stack limit on 253-cons `patterns_H16` honestly recorded).
  - Link 4: `CutoffUniversalCompositeLaws.lean` (universal $\mathrm{lpf}(k)$ & even-$k$ prime-plateau laws closing $\beta_{12}(2\text{--}10) = 10/11$, $\beta_{14}(2\text{--}12) = 12/13$, plus balanced BST `CertTree` complete $k = 10$ ladder $9/10, 8/9, 20/23, 13/15$ forced double-period $30$ with exhaustive impossibility of period $15$, and $6/7$ at $D = 5\text{--}6$ + 2 negative tampers; **6/6 kernels**, `con-leche`/`con-ron` `2,467` decls, `nanoda_bin` `2,725` decls in `24.08s`).
  - Axiom Audit: `VerifyAG26UnifiedAxioms.lean` (`40/40` flagship theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Standalone Zero-Import Palomar Bundle (`lean/palomar_ag26_universal/`):**
  - `Challenge.lean` (**0 imports**), `Solution.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`, `six_kernel_receipt.txt`: **6/6 independent Lean kernels PASS** (`AdversarialTests` `6,217`/`6,649` decls, `NonVacuity` `2,811`/`3,110` decls) + live negative tamper `false_claim_k10_D3_7_8` rejected cleanly (`exit=1`), `.lake/` removed.
- **Eight-Language Independent Verification Suite (`lab/ag26_universal_chain/`):**
  - Safe Rust `#![forbid(unsafe_code)]` (`verify_ag26_rust.rs`), Zig `-OReleaseSafe` (`verify_ag26_zig.zig`), ISO C11 (`-Werror`) + hand-written x86-64 Win64 NASM Assembly (`verify_ag26_c11_asm.c`, `ag26_asm_kernel.asm`), C++20/OpenMP/BMI2 (`k10_frontier_cpp20.cpp`, discovering new frontier witness $\beta_{10}(7\text{--}10) \ge 9/11$ via period-22 `0x3fe7fc`), compiled Eshkol v1.3.6-evolve AD (`eshkol_ag26_universal_ad.esk`), and strictly quarantined Moonlab `libquantumsim.dll` + QGTL + `tsotchke/quantum_rng` (`moonlab_qgtl_qrng_ag26_rct.c`, `max_diag_err ≤ 1.388e-17` + honest null 80v80 RCT on $\mathbb{Z}/23\mathbb{Z}$, excluded from Paper 18). All compiled inside transient temporary directories, leaving zero binaries on disk.
- **Pure-Math AMS-LaTeX Manuscript (`papers/journal/paper18-allk-towers-abelian-sos-sa-cutoffs/`):**
  - `main.tex`, `refs.bib`, `README.md`, `dist/Donahue_2026_allk_towers_abelian_sos_sa_cutoffs.pdf` (`11 pp`, `188,626 B`, `0` warnings, `0` overfulls, SHA-256 `2b1878c1d2d9eae8`), `dist/arxiv_submission.tar.gz` (`19,824 B`, `1085886e59b0d839`, clean-room compile `exit=0` matching `188,626 B` bit-for-bit), `dist/SHA256SUMS`.

---

## 2. Cycle 1 — Comprehensive 10-Class Defect Sweep

| Finding Class | Observed Defect / Risk | Resolution Applied in Cycle 2 |
|---|---|---|
| `bug` | Dead `i128` `checked_mul(8415)` overflow in `verify_ag26_rust.rs`; `quantum_state_partial_trace` passed kept qubits instead of removed qubits causing segfault in `moonlab_qgtl_qrng_ag26_rct.c`; Palomar `Solution.lean`/`NonVacuity.lean`/`AdversarialTests.lean` namespace mismatches (`FeasibleL2Fp`, `IsCenterReducible`) and `Rat` `decide` vs. `grind`. | Removed dead `checked_mul`, switched to `quantum_state_from_amplitudes` + removed-qubit mask, repaired Palomar signatures and `grind` proof (`6/6` kernels PASS + `6/6` native receipts PASS). |
| `error` | `CutoffUniversalCompositeLaws.lean` docstring line 8 overclaimed `"choice-free"` despite `[propext, Classical.choice, Quot.sound]`; `SAFrontierH16AndRound3.lean` docstring line 13 overclaimed `"clearing ALL 6 independent Lean kernels including nanoda_bin"`; `run_six_kernels_ag26.py` summary footer echoed 6/6 for all 5 modules. | Corrected both docstrings and `run_six_kernels_ag26.py` `format_rec`/footer to report exact axioms and honest `5/6` (`nanoda_bin` Windows 1 MiB stack limit on 253-cons `patterns_H16`) vs. `6/6` on the other 4 modules and Palomar; rebuilt `SAFrontierH16AndRound3` cleanly. |
| `issue` | Adding a verbose `AG26` bullet to `AGENTS.md` pushed `AGENTS.md` from `32,627 B` to `34,155 B`, crossing the hard `32 KiB` (`32,768 B`) Codex Build Standard `A32` cap (`72/73`). | Condensed our `AG26` bullet in `AGENTS.md` to a crisp `129 B` pointer (`32,756 B < 32,768 B`) without altering a single character of any prior bullet, immediately restoring Build Standard **`73/73 = 100.0%`**. |
| `problem` | Kernel reduction of `Array.getD` (linear list indexing) stalled on the `1,950`-state `k = 10, D = 5` certificate; quadratic `normalizeTerms` stalled on `5,376`-term `SA_5(H_3)`; Windows `1 MiB` PE stack ceiling in `nanoda_bin` overflowed on the 253-cons literal `patterns_H16`. | Engineered balanced BST `CertTree` (`2,140×` speedup, `nanoda_bin` `24.08s`) and 16-bit bitmask depth-8 `PatTrie` (`RookFolnerFastAnyR`, `6/6` kernels); recorded `SAFrontierH16AndRound3` `5/6` stack limit honestly across receipts, `test_ag26_universal_chain.py`, and Paper 18 Table 4. |
| `concern` | Pure-mathematics isolation of Paper 18 from exploratory Moonlab/QGTL/QRNG diagnostics and crisp separation of `proof-checked` Lean theorems vs. C++20 `computer-assisted` frontier witness `beta_10(7..10) ≥ 9/11`. | Quarantined Moonlab/QGTL/QRNG strictly inside `lab/ag26_universal_chain/` (zero occurrences in Paper 18, guarded by `test_journal_papers.py::test_08`) and separated epistemic labels in Paper 18 Table 5 (Claims Ledger). |
| `dilemma` | Choosing between omitting `SAFrontierH16AndRound3` from the commit vs. shipping it with transparent `5/6` kernel disclosure while `4/5` modules + Palomar clear `6/6`. | Shipped all 4 records with full `5/6` Lean certification (`lean`, `leanchecker`, `paranoid`, `con-leche`, `con-ron`), bit-exact Safe Rust `i128` verification from Lean source, and explicit Table 4 footnote & Section 7.3 limitation. |
| `conflict` | Working tree contained concurrent sibling agent edits in `lean/lakefile.toml`, `SOURCES.md`, and untracked sibling `.lean` / `lab/` directories (including sibling `lean/_tmp_bench.lean` flagging `lean_sorry_fence_audit.py`). | Left every sibling file strictly untouched on disk; used clean multi-agent index-plumbing (`HEAD:lean/lakefile.toml` + our exact 6 `AG26` `[[lean_lib]]` blocks only) so `HEAD` references zero untracked sibling modules. |
| `gap` | Initial Paper 18 draft lacked `lab/ag26_universal_chain/README.md`, `lab/tests/test_ag26_universal_chain.py`, `papers/journal/INDEX.md` registration, `AG26B1`–`AG26B5` / `AG26F1`–`AG26F5` register rows, and 39 verbatim Lean symbol guards in `test_journal_papers.py`. | Authored `README.md`, `test_ag26_universal_chain.py` (`5/5`), registered Paper 18 + 39 Lean symbols in `INDEX.md` & `test_journal_papers.py` (`10/10`), appended `AG26*` rows to `scripts/gen_tables.py`, and refreshed `CLAIMS.md`, `LEAN_WILLS.md`, `data/MANIFEST.sha256`, and `site/*.html`. |
| `hole` | Paper 18 initial TeX pass flagged fragile `\code` inside moving `\subsection`/`\caption` arguments, backtick literals, `\footnote` inside `tabular`, escaped `\_` inside `\DeclareUrlCommand`, 7 table/margin overfulls, and 4 casual exclamation marks caught during visual inspection of all 11 rendered PNG pages. | Replaced moving `\code` with `\texttt`, converted backticks and `\codesm` underscores, replaced table footnote with `\parbox` `†` note, tuned `\tabcolsep`/column widths, replaced `!` with periods (`warnings=0`, `overfull_hbox=0`), visually verified all 11 pages, and verified clean-room `arxiv_submission.tar.gz` compile (`188,626 B` exact match). |
| `blindspot` | Leftover `lean/palomar_ag26_universal/.lake/` cache and potential corporate-entity affiliation string or `> 5 MiB` A24 leaks across all owned files. | Deleted `lean/palomar_ag26_universal/.lake/` automatically in `run_six_kernels_ag26.py`, verified `0` binaries, `0` `> 5 MiB` files, `0` corporate-entity string leaks, and `0` `lint_math_prose.py` hits across every owned file. |

---

## 3. Cycle 2 — Targeted Repairs, Clean Rebuilds & Register Sync

- Rebuilt `SAFrontierH16AndRound3` and `VerifyAG26UnifiedAxioms` via `lake build` (`14/14` jobs, `40/40` standard axioms, `0` warnings, `0` `sorry`).
- Completed `run_six_kernels_ag26.py` (`6/6` kernels on `AllKReducibleTowers`, `Lasserre2AllOddAbelian`, `RookFolnerFastAnyR`, `CutoffUniversalCompositeLaws`, and `palomar_ag26_universal`; `5/6` on `SAFrontierH16AndRound3`; live negative tamper rejected `exit=1`; `.lake/` removed).
- Rebuilt Paper 18 (`Donahue_2026_allk_towers_abelian_sos_sa_cutoffs.pdf`, `11 pp`, `188,626 B`, `warnings=0`, `overfull_hbox=0`, SHA-256 `2b1878c1d2d9eae8`), verified clean-room `arxiv_submission.tar.gz` compile (`1085886e59b0d839`, `188,626 B`), and visually inspected all 11 rendered PNG pages via `pypdfium2`.
- Synchronized `scripts/gen_tables.py` (`264` bounds, `749` findings, `0` novelty-gate hits), `LEAN_WILLS.md` (`4,307` rows), `CLAIMS.md`, `data/MANIFEST.sha256`, `site/*.html`, `papers/journal/INDEX.md` (19 manuscripts), `CHANGELOG.md`, `README.md`, and `AGENTS.md` (`32,756 B < 32 KiB`), restoring `audit_build_standard.py` to **`73/73 = 100.0%`**.

---

## 4. Cycle 3 — Fresh End-to-End Verification Gate & Commit to `main`

- Re-verified fresh after all final edits:
  - `lab/tests/test_ag26_universal_chain.py` (`5/5 OK`), `lab/tests/test_journal_papers.py` (`10/10 OK`), `lab/tests/test_registry_schema.py` (OK), `lab/tests/test_lean_wills.py` (OK), `lab/tests/test_lab.py` (OK).
  - `scripts/novelty_gate.py`: `0` hits in registers.
  - `scripts/check_front_door.py`: `10/10` front doors agree (`749` findings, `264` bounds).
  - `papers/suite/tools/lint_text.py`, `check_numbers.py`, `check_constants.py`, `check_cyclic_scope.py`, `evals/citation_integrity.py --offline`, `scripts/repo_map.py --check`: ALL PASS.
  - `scripts/lint_math_prose.py`: `0` findings on every owned file (`CLAIMS.md`, `LEAN_WILLS.md`, `docs/ERRATA.md`, `OPEN_ISSUES_REGISTER.md` exact baseline match).
  - `scripts/audit_build_standard.py`: **`90 checks: 73 pass, 0 partial, 0 fail, 17 na` (`73/73 = 100.0%`)**.
  - Direct commit to `main` with clean multi-agent index-plumbing for `lean/lakefile.toml` and sealed `MANIFEST.sha256` / `RELEASE_MANIFEST.sha256`.
