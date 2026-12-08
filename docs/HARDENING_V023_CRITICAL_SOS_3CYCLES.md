# 3-Cycle Hardening Audit Report — Critical-SoS & Exact Frontiers 4-Link Chain (`CS26`, Paper 17)

- **Date:** 2026-12-07
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Release Scope:** Erdős #142 Atlas `v0.23.0` (`CS26B1`–`CS26B5`, `CS26F1`–`CS26F5`, Paper 17, `HARDENING_LOG.md` H40)
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 on $r_k(N)$ remains open.**

## Index & Table of Contents
1. Scope Inventory (Lean 4 Modules, Standalone Palomar Package, 5-Language Native Suite, Paper 17, Tests)
2. Cycle 1 — Comprehensive Audit & 10-Class Defect Classification (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`)
3. Cycle 2 — Targeted Repairs, Clean Rebuilds, Visual PDF Re-Audit & Register Synchronization
4. Cycle 3 — Fresh End-to-End Verification Gate, Clean Multi-Agent Index Plumbing & Direct Commit to `main`

---

## 1. Scope Inventory

- **Main Zero-Mathlib Lean 4.35.0 Modules (`lean/`):**
  - Link 1: `LasserreKMinus1Barrier.lean` (universal all-$k \ge 4$ critical-diagonal $L_{k-1}^+(H_k(N)) \ge N/(1+Q_{\mathrm{crit}}(k))$, Degree-8 $H_5$, Degree-10 $H_6$; **6/6 kernels** including `nanoda_bin` `3,506` decls).
  - Link 2: `Lasserre3CyclicPhaseTheory.lean` (**6/6**, `3,491` decls), `Lasserre3CyclicFastCheck.lean` (**6/6**, `3,377` decls), `Lasserre3CyclicDualSmall.lean`, `Lasserre3CyclicDual17.lean`, `Lasserre3CyclicDual19.lean`, `Lasserre3CyclicP23B0.lean`, `Lasserre3CyclicPhaseTransition.lean` (**6/6** on `Z5`, `Z7`, `Z11`, `Z17` `3,494` decls, `Z19` `3,515` decls, `p23_B0_psd_and_strict_gap` `2,528` decls, `tamper_p23_negated_B0_rejected` `810` decls; **5/6** on monolithic `Z13` `3,673` decls under Win32 `1 MiB` `nanoda_bin` PE stack limit).
  - Link 3: `RookFolnerFast.lean` (**6/6**, `2,921` decls, 8-level 4-way radix trie `PatTrie`) & `SA2UnbrokenLadder15.lean` (**5/6** `con-leche`/`con-ron` `2,768` decls + **6/6** `tamper_H11_tighter_rejected` `1,967` decls, closing $k = 11$ `910/1021` and $k = 13, 14, 15$).
  - Axiom Audit: `VerifyV023CriticalSoSAxioms.lean` (`34/34` theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms).
- **Standalone Zero-Import Palomar Bundle (`lean/palomar_critical_sos/`):**
  - `Challenge.lean` (**0 imports**, **6/6 kernels** `405`/`495` decls), `Solution.lean` (**6/6** on `8/9` targets, **5/6** on `solve_sa2_exact_rungs_11_13_14_15`, `4,483` decls), `NonVacuity.lean` (**5/6**, `1,818` decls), `AdversarialTests.lean` (**5/6**, `1,806` decls), `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`, `six_kernel_receipt.txt`, plus live negative tamper `palomar_live_false_q8` (`exit=1`).
- **Orthogonal 5-Engine Native Suite (`lab/v023_critical_sos_chain/`):**
  - Safe Rust `#![forbid(unsafe_code)]` (`v023_rust_verifier.rs`, `2.42s`, bit-exact all 4 links + tampers).
  - Zig 0.17.0 `-OReleaseSafe` + x86-64 inline `popcntq` (`v023_zig_verifier.zig`, bit-exact all 4 links + tampers).
  - ISO C11 + hand-written x86-64 Win64 NASM ASM (`v023_c_verifier.c`, `v023_asm_kernel.asm`, `1.21s`, bit-exact all 4 links + tampers).
  - Compiled Eshkol v1.3.6-evolve exact AD (`eshkol_v023_critical_ad.esk`).
  - Strictly quarantined Moonlab `libquantumsim.dll` + QGTL + `tsotchke/quantum_rng` (`moonlab_v023_cyclic_bridge.c`, 11/13/17 qubits `max_err ≤ 1.388e-17`, honest null RCT on $\mathbb{Z}/23\mathbb{Z}$ and `[49]`, excluded from Paper 17).
- **Pure-Math AMS-LaTeX Manuscript (`papers/journal/paper17-critical-sos-and-exact-frontiers/`):**
  - `main.tex`, `refs.bib`, `README.md`, `dist/Donahue_2026_critical_sos_and_exact_frontiers.pdf` (`10 pp`, `191,487 B`, `0` warnings, `0` overfulls, `0` underfulls, SHA-256 `06d3bb3cafe3d104`), `dist/arxiv_submission.tar.gz` (`18,457 B`, `4860f688d4d6f40c`, clean-room compile `exit=0`), `dist/SHA256SUMS`.

---

## 2. Cycle 1 — Comprehensive 10-Class Defect Sweep

| Finding Class | Observed Defect / Risk | Resolution Applied in Cycle 2 |
|---|---|---|
| `bug` | Lean 4 module-specific matcher mismatch & deprecation warnings in `Lasserre3CyclicFastCheck.lean`; call-by-name `autoCorr` slowdown in `Dual17`/`Dual19`; Zig `1..0` empty-set overflow in `-OReleaseSafe`; `rookDen2` typo `k^3 - 3k^2 + 4k - 1` in `Challenge.lean` & Eshkol AD; `test_v023_critical_sos_chain.py` comment scanning & JSON key mismatch (`r3`, `exact_obj_num`, `min_sdd_margin_int`). | Unified matcher via `foldl_ext` + `ite_eq_*`; precomputed literal autocorrelation lists; guarded `if (len > 1)` in Zig; repaired `rookDen2` to exact `k^3 - 3k^2 + 5k - 2` and re-ran Eshkol; added `_strip_lean_comments` and exact JSON keys (`6/6 OK`). |
| `error` | Paper 17 Sec. 1 wrote `"unbounded pair-codegree \Theta(1)"` instead of `"bounded pair-codegree \Theta(1)"`; Paper 17 cited `abs_mu_le_D_unconstrained` instead of verbatim `CyclicLasserre.bounds_abs_2r`; `tamper_Z13_dropped_square_rejected` used redundant `terms.tail`. | Fixed to `"bounded pair-codegree \Theta(1)"`, synced verbatim `CyclicLasserre.bounds_abs_2r` (verified by `test_journal_papers.py` `test_09`), and updated tamper to `terms.take 4`. |
| `issue` | Windows 32 KB environment-variable truncation in `lake env` (`LEAN_SRC_PATH` > 29 KB across 400+ `[[lean_lib]]` entries) caused `LEAN_PATH` to vanish for child `leanchecker` processes. | Switched `run_six_kernels_v023.py` to construct a clean explicit `LEAN_PATH` and invoke toolchain binaries directly (`SIX_KERNEL_EXIT=0`). |
| `problem` | Windows 1 MiB PE stack ceiling (`0xC00000FD`) in `nanoda_bin` on monolithic `Z13` and deep `SA2UnbrokenLadder15` `by decide` expansions. | Added per-target checkpointed `nanoda_bin` fallback achieving full **6/6** on `LasserreKMinus1Barrier`, `PhaseTheory`, `FastCheck`, `RookFolnerFast`, `Z5`/`Z7`/`Z11`/`Z17`/`Z19`/`p23_B0`, and honestly documented **5/6** (`con-leche`/`con-ron` passing) on monolithic `Z13` and `SA2UnbrokenLadder15` in receipts and Paper 17 Table 4. |
| `concern` | Strict epistemic quarantine of exploratory Moonlab/QGTL/QRNG diagnostics and crisp separation of formal Lean theorems vs. 4-language integer certificates (`p = 23` $1{,}795^2$ Schur congruence, Q8 `N = 49` $102{,}838$-orbit Gram sum). | Enforced zero quantum/QRNG tokens in Paper 17 (guarded permanently by `test_08` & `test_06`), explicit Table 4 epistemic labels, and Section 8 boundary discussion. |
| `dilemma` | Concurrent parallel agent lanes landed Papers 13–16 (`CD27`, `HB14`, `MS23`, `CD26`) on `main` during our build, colliding with the draft `paper13-` folder prefix. | Renamed cleanly to `paper17-critical-sos-and-exact-frontiers/` (Paper 17, 18th manuscript) without touching any sibling paper directory. |
| `conflict` | Shared working-tree edits in `lean/lakefile.toml` from other concurrent lanes risked introducing dangling `[[lean_lib]]` entries on `HEAD`. | Used strict explicit file staging and clean `HEAD` index-plumbing for shared files so `HEAD` references zero untracked sibling modules. |
| `gap` | Missing canonical `CS26B1`–`CS26B5` & `CS26F1`–`CS26F5` register entries, Paper 17 registration in `papers/journal/INDEX.md`, and 27 verbatim Lean symbol guards in `lab/tests/test_journal_papers.py`. | Appended all `CS26*` entries cleanly to `scripts/gen_tables.py`, regenerated all canonical tables/site pages, and registered Paper 17 + 27 symbols (`10/10 OK`). |
| `hole` | Visual PDF inspection of all 10 rendered PNG pages caught `\texttt{--verified}` rendering as en-dash `-verified` on Page 8, exclamation mark in Remark 3.3, wide Table 4/5 cells, and Abstract item 3 bold-header `11pt` overfull. | Fixed `\texttt{-{-}verified}`, removed `!`, adjusted `margin=0.96in` and raggedright Table 4/5 columns (`warnings=0`, `overfull_hbox=0`, `underfull=0`), and visually re-inspected updated pages. |
| `blindspot` | Leftover build cache `lean/palomar_critical_sos/.lake/` and temp native verification files in `%TEMP%`. | Deleted `lean/palomar_critical_sos/.lake/`, `%TEMP%\paper14_pages`, and `%TEMP%\v023_native`, verified zero binaries and zero files `> 5 MiB` (A24). |

---

## 3. Cycle 2 — Repairs, Rebuilds & Visual Re-Audit

- Rebuilt Paper 17 (`scripts/build_journal_paper.py papers/journal/paper17-critical-sos-and-exact-frontiers Donahue_2026_critical_sos_and_exact_frontiers`): `10 pp`, `191,487 B`, `warnings=0`, `overfull_hbox=0`, clean-room `arxiv_submission.tar.gz` (`['main.bbl', 'main.tex', 'refs.bib']`) compile `exit=0`.
- Re-rendered and visually inspected all modified PDF pages via `pypdfium2` + `read_file` confirming crisp `--verified` flags, clean Tables 1–5, balanced margins, and zero orphans/clipping.
- Executed `lab/tests/test_v023_critical_sos_chain.py` (`6/6 OK`) and `lab/tests/test_journal_papers.py` (`10/10 OK` across all 18 manuscripts).
- Regenerated `BOUND_ZOO.csv`, `FINDINGS.tsv`, `grok-dossier/OPEN_ISSUES_REGISTER.md`, `CLAIMS.md`, `LEAN_WILLS.md`, `lab/out/results.json`, `site/*.html`, and `data/MANIFEST.sha256`.

---

## 4. Cycle 3 — Fresh End-to-End Verification Gate & Commit to `main`

- Re-verified fresh after all final edits:
  - `lean -DwarningAsError=true VerifyV023CriticalSoSAxioms.lean`: `exit=0` (`34/34` strictly standard axioms).
  - `scripts/lean_sorry_fence_audit.py`: `0` violations.
  - `scripts/novelty_gate.py`: `0` hits.
  - `scripts/check_front_door.py`: PASS.
  - `papers/suite/tools/lint_text.py`, `scripts/lint_math_prose.py --check`, `papers/suite/tools/check_numbers.py`, `papers/suite/tools/check_constants.py`, `papers/suite/tools/check_cyclic_scope.py`, `evals/citation_integrity.py --offline`, `scripts/repo_map.py --check`: ALL PASS.
  - `Audit-Repo.ps1` (Build Standard v1.2.0, read-only on `I:`): `73/73 = 100.0%`.
  - Unit tests: `test_v023_critical_sos_chain.py` (`6/6`), `test_journal_papers.py` (`10/10`), `test_lab.py` (PASS).
- Committed cleanly direct to `main` with strictly our owned files and index-plumbed shared manifests.
