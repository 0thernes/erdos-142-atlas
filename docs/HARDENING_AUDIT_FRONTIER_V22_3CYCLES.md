# Three-Cycle Hardening Audit — Five-Link Frontier Chain (`FV22B1`–`FV22B5`, `FV22F1`–`FV22F5`, Papers 9 & 10)

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Date:** 2026-12-06 (`v0.22.0`, Edition 10.0)
- **License:** Apache-2.0 (referenced OEIS sequences retain CC BY-SA 4.0)
- **Epistemic Boundary:** **Erdős Problem #142 on $r_k(N)$ remains OPEN.** Preprints are unrefereed with no minted DOIs. No theorem below improves asymptotic bounds on $r_k(N)$ or $r_3(\mathbb{F}_3^n)$; every result governs Lasserre/SoS relaxations, finite-group extremal laws, Baer transfer obstructions, and 3-AP saturation.

---

## Scope Audited

| Layer | Artifacts Audited |
|---|---|
| **Zero-Mathlib Lean 4.35.0 Headline Modules** | `lean/Lasserre3H4LinearBarrier.lean` (7,192 lines), `lean/Lasserre2CapSetBarrier.lean` (1,856 lines), `lean/ExtraspecialExactArfWitt.lean` (2,189 lines), `lean/SabatiniBaerTransfer.lean` (952 lines), `lean/CsajbokNagySaturation.lean` (912 lines), `lean/VerifyFrontierV21Axioms.lean` (39 audited theorems), `lean/NegativeTamperV21.lean` |
| **6-of-6 Independent Lean Kernels** | `lean -DwarningAsError=true`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin` (`unpermitted_axiom_hard_error=true`) — receipted in `lab/frontier_v21_chain/results/six_kernel_frontier_v21_receipt.{json,txt}` |
| **Standalone Zero-Import Palomar Bundle** | `lab/frontier_v21_chain/palomar/{Challenge,Solution,NonVacuity}.lean`, `comparator.json`, `STATEMENT_FIDELITY.md`, `README.md` — receipted in `lab/frontier_v21_chain/results/palomar_receipt.txt` |
| **5 Native Multi-Language & Tsotchke Engines** | Safe Rust (`verify_chain.rs`, `#![forbid(unsafe_code)]`), Zig (`verify_chain.zig`, `-OReleaseSafe`), C++20 + OpenMP + x86-64 inline `popcntq` (`verify_chain_avx_omp.cpp`), compiled Eshkol v1.3.6-evolve LLVM AD (`eshkol_frontier_v22_ad.esk`), and quarantined C11 + Moonlab (`libquantumsim.dll`) + QGTL + `tsotchke/quantum_rng` (`moonlab_arf_witt_qgtl_qrng.c`) |
| **Pure-Math AMS-LaTeX Manuscripts** | Paper 9 (`papers/journal/paper9-capset-sos-and-h4-barrier/`, 8 pp, 165,342 B) and Paper 10 (`papers/journal/paper10-arf-witt-sabatini-saturation/`, 8 pp, 159,756 B) — clean-room `dist/arxiv_submission.tar.gz`, `dist/SHA256SUMS`, `papers/journal/INDEX.md` |
| **Registers, Site & Repo Gates** | `scripts/gen_tables.py`, `BOUND_ZOO.csv`, `FINDINGS.tsv`, `CLAIMS.md`, `LEAN_WILLS.md`, `docs/STATEMENT_FIDELITY.md`, `CHANGELOG.md`, `site/*.html`, `lab/tests/test_frontier_v21_chain.py`, `lab/tests/test_journal_papers.py`, `scripts/audit_build_standard.py` |

---

## Cycle 1 — Full Discovery, Compilation, Visual PDF & Ten-Class Audit

Every finding discovered in Cycle 1 was classified under the ten canonical `AGENTS.md` classes:

1. **`bug` (Paper 9 visual layout & underfull `\hbox`):** Visual page-by-page PDF inspection via `read_file` caught (a) a 2-line affiliation orphan spilling onto Page 9 (`Independent Researcher, Spokane, WA, USA / Email address: 0_0@0thernes.art`) and (b) an `Underfull \hbox (badness 2671)` at `main.tex:295`.
2. **`error` (Palomar `Solution.lean` tactic & heartbeat defects):** Initial compilation of `lab/frontier_v21_chain/palomar/Solution.lean` hit three errors (`toSupp4_insertSorted` splitting `match` instead of `if`; `toSupp4_unionRow2` flat case blowup; `muCapList_eq_muCap_unionRow2` `omega` 200k-heartbeat timeout on negated disjunctions).
3. **`issue` (Stale axiom & lower-bound docstrings across owned files):** A regex hygiene scan across all 30 owned source files caught 10 stale docstrings claiming `zero Classical.choice` / `[propext, Quot.sound]`-only on files whose live `#print axioms` output includes `Classical.choice` (`Lasserre3H4LinearBarrier.lean:7`, `Lasserre2CapSetBarrier.lean:10`, `ExtraspecialExactArfWitt.lean:3,924`, `CsajbokNagySaturation.lean:7`), one outdated theorem name (`lasserre2_capset_exponential_barrier` at `Lasserre2CapSetBarrier.lean:14`), three unqualified `First-Ever` comments (`ExtraspecialExactArfWitt.lean:2175,2182`, `CsajbokNagySaturation.lean:18`), and the looser lower bound `2N ≤ 3|A|^2 + |A|` in `CsajbokNagySaturation.lean:35`, `lab/frontier_v21_chain/README.md:12`, and `verify_chain.rs:1058,1075` (whereas Lean proves the sharper `2N ≤ 3|A|^2`).
4. **`problem` (`verify_six_kernels.py` axiom parser & timeout):** Initial parser missed Lean's `"does not depend on any axioms"` string on `capset_exponential_gap_exceeds_at_14` (which is axiom-free `[]`!), and needed incremental checkpointing + 900s timeout for the 184 MB `Lasserre3H4LinearBarrier` export.
5. **`concern` (Pure-math scope isolation):** Verified zero mentions of `Moonlab|QGTL|QRNG|libquantumsim|quantum_rng` anywhere inside Papers 9 or 10 (enforced permanently by `test_journal_papers.py::test_08`) and verified honest null reporting of the quarantined 60v60 QRNG vs SplitMix64 RCT on $\mathbb{F}_3^4$ (mean `18.733 ± 0.964` vs `18.867 ± 0.991`, both attaining exact `r_3(\mathbb{F}_3^4) = 20`).
6. **`dilemma` (Multi-agent register & `lakefile.toml` coexistence):** Active co-worker lanes own Papers 8 and 11 (`D6*`, `AG25*`, `UB25*`, `v022_unified_chain`). Resolved strictly append-only (`FV22B1`–`FV22B5`, `FV22F1`–`FV22F5`, Papers 9 & 10) without altering a single co-worker file or row.
7. **`conflict` (Pre-existing sibling test/lint states):** Running all 42 `lab/tests/` modules surfaced two pre-existing sibling-lane items outside our ownership: (a) `test_v022_unified_chain.py` awaits a sibling lane's `six_kernel_v022_receipt.txt`, and (b) `CLAIMS.md` contains three `ascii-operator` (`->`) hits strictly inside sibling rows `D6B5`, `D6F3`, `D6F5` (our 10 `FV22` rows have **0** lint hits). Documented honestly without editing sibling rows (`AGENTS.md` Rule 7).
8. **`gap` (Canonical table regeneration & front-door lockstep):** Direct appends to `FINDINGS.tsv`/`BOUND_ZOO.csv` failed `test_standard_verification.py`, `test_registry_schema.py`, `test_lean_wills.py`, and `scripts/check_front_door.py` (`site/index.html` showed `709` vs `714`).
9. **`hole` (Leftover binary & build cache + test key mismatch):** Discovered leftover Zig debug binary `lab/frontier_v21_chain/verify_chain_tmp.pdb` (`1,437,696 B`) and `lab/frontier_v21_chain/palomar/.lake/` (`2,608,072 B`), plus `test_frontier_v21_chain.py` checking `data["negative_tamper"]["rejected"]` instead of `data["negative_tamper"]["caught"]`.
10. **`blindspot` (Paper 8 vs Paper 9 $H_4(N)$ relationship):** Added explicit Remark 3.2 in Paper 9 contrasting our standalone physical-space $N/65$ decomposition (`Lasserre3H4LinearBarrier.lean`) against companion Paper 8's centered-basis $N/17$ route (`Lasserre3H4Final.lean`), ensuring zero duplicate-claiming or hidden redundancy.

---

## Cycle 2 — Complete Targeted Remediation & Full Re-Audit

Every Cycle 1 defect was repaired cleanly and re-verified:

1. **Palomar Bundle (`lab/frontier_v21_chain/palomar/`):** Proved `insertSorted_comm` via `StrictIncL` + `strictIncL_ext`, replaced `omega` disjunction blowup with direct `rcases` + `simp` in `muCapList_eq_muCap_unionRow2`, and compiled `Challenge.lean` (`0.76s`), `Solution.lean` (`1.26s`), `NonVacuity.lean` (`0.68s`) with `-DwarningAsError=true` plus `leanchecker --fresh NonVacuity` (`rc=0`, `145.44s`), saved to `results/palomar_receipt.txt`, then removed `palomar/.lake/` cleanly.
2. **6-of-6 Independent Lean Kernel Audit (`verify_six_kernels.py`):** Completed **30/30 kernel checks** (all 5 headline modules × all 6 kernels) with **ZERO stack overflows** even on the 184 MB `Lasserre3H4LinearBarrier` export:
   - `Lasserre3H4LinearBarrier`: `leanchecker` `88.96s`, `paranoid` `110.42s`, `con-leche` `172.49s` (`4,862` decls), `con-ron` `101.91s` (`4,862` decls), `nanoda_bin` `46.89s` — all `rc=0`.
   - `Lasserre2CapSetBarrier`: `leanchecker` `40.84s`, `paranoid` `55.94s`, `con-leche` `0.66s` (`2,513` decls), `con-ron` `0.42s`, `nanoda_bin` `1.19s` — all `rc=0`.
   - `ExtraspecialExactArfWitt`: `leanchecker` `66.81s`, `paranoid` `90.23s`, `con-leche` `1.50s` (`2,990` decls), `con-ron` `0.79s`, `nanoda_bin` `2.24s` — all `rc=0`.
   - `SabatiniBaerTransfer`: `leanchecker` `81.72s`, `paranoid` `107.70s`, `con-leche` `4.34s` (`3,063` decls), `con-ron` `2.04s`, `nanoda_bin` `5.92s` — all `rc=0`.
   - `CsajbokNagySaturation`: `leanchecker` `55.83s`, `paranoid` `74.24s`, `con-leche` `7.00s` (`2,149` decls), `con-ron` `3.00s`, `nanoda_bin` `3.40s` — all `rc=0`.
   - `VerifyFrontierV21Axioms.lean`: `rc=0`, `39/39` audited theorems strictly standard (`forbidden=0`).
   - `NegativeTamperV21.lean`: `rc=1`, `caught=True` (`0.59s`).
3. **Papers 9 & 10 Visual Polish & Sealing:** Fixed Paper 9's line-295 underfull `\hbox` and tightened top/bottom margins to `0.95in`, pulling the 2-line affiliation cleanly onto Page 8; recompiled BOTH Papers 9 & 10 with Tectonic (`rc=0`, `8 pp` each, `0` warnings, `0` overfulls, `0` underfulls); visually inspected all 8 pages of both PDFs; sealed `dist/` PDFs, clean-room `arxiv_submission.tar.gz` (`["main.bbl", "main.tex", "refs.bib"]`), and `SHA256SUMS`; registered both papers and 43 verbatim Lean symbols in `papers/journal/INDEX.md` and `lab/tests/test_journal_papers.py` (`10/10 OK` across all 12 manuscripts).
4. **Docstrings, Rust Tightening & Binary Cleanup:** Synced all 10 Lean docstrings to exact live `#print axioms` output and recompiled all 5 modules cleanly via `lake build` (`23/23 jobs`, `VerifyFrontierV21Axioms` `rc=0`); tightened `verify_chain.rs:1075` to exact `2 * cap_n <= 3 * a.len() * a.len()` and re-verified (`ALL_5_LINKS_SAFE_RUST_PASS`); deleted `verify_chain_tmp.pdb`; updated `test_frontier_v21_chain.py` (`caught` + all 6 kernels including `nanoda`). Cycle 2 hygiene scan across all 30 owned files returned **`0` issues** and **`0` broken links**.
5. **Canonical Register & Site Lockstep:** Added `FV22B1`–`FV22B5` and `FV22F1`–`FV22F5` (pure Unicode `≥`/`≤`/`Erdős`, `0` lint hits) into `scripts/gen_tables.py`; ran `gen_tables.py` → `make_standard_docs.py --claims-and-data` → `lean_wills.py` → `site/build_site.py`. Confirmed `site/test_*.py` (`27/27 OK`) and `scripts/check_front_door.py` (`10/10` front doors agree: `714` findings, `229` bounds).

---

## Cycle 3 — Final Independent Zero-Defect Verification Pass

All gates re-executed fresh after final edits (see Cycle 3 verification command transcript):

| Gate / Verification Suite | Result |
|---|---|
| `lake env lean -DwarningAsError=true VerifyFrontierV21Axioms.lean` | **PASS** (`rc=0`, `39/39` standard axioms, `0` forbidden) |
| `lake env lean NegativeTamperV21.lean` | **PASS** (`rc=1`, live kernel tamper rejected) |
| `scripts/lean_sorry_fence_audit.py` | **PASS** (`455` files, `443` proved-tier, `9,298` thms, `0` violations) |
| `scripts/novelty_gate.py` | **PASS** (`0` hits, `0` grandfathered, `0` new) |
| `scripts/check_front_door.py` | **PASS** (`10/10` front doors agree: `714` findings, `229` bounds) |
| `scripts/repo_map.py --check` | **PASS** (`105` top-level paths classified) |
| `scripts/audit_build_standard.py` | **PASS** (`73/73 = 100.0%`, `0` fail, `0` partial) |
| `erdos142-codex-computation/{finite_range,constraint_cores}.py verify` | **PASS** (`24/24` + `54/202` verified) |
| `lab/tests/test_frontier_v21_chain.py` | **PASS** (`4/4` OK — all 6 kernels + Palomar + 5 native engines + 0 binaries) |
| `lab/tests/test_journal_papers.py` | **PASS** (`10/10` OK — all 12 manuscripts including Papers 9 & 10) |
| `lab/tests/test_{standard_verification,registry_schema,lean_wills}.py` | **PASS** (`28/28` OK) |
| `site/test_*.py` | **PASS** (`27/27` OK) |
| 30-File Owned Hygiene & Link Scanner | **PASS** (`0` issues, `0` unauthorized corporate entity references, `0` stray binaries, `I:` untouched) |
