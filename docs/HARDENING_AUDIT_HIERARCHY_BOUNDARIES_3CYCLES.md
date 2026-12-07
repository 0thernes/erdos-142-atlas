# Three-Cycle Hardening Audit Report — Exact Hierarchy Boundaries 4-Link Chain: Universal All-Order Rook-Duality, Sub-Critical Localizing Lasserre Barriers Beyond $k = 2t$, and Exact Zero-Float Q8 Closure $N_0 = 50$ (`HB14` / Paper 14)

- **Date:** 2026-12-07
- **Author / Governance:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **License:** Apache-2.0 (referenced OEIS sequences remain CC BY-SA 4.0)
- **Scope:** Six zero-Mathlib Lean 4.35.0 modules (`UniversalRookDualityAllR.lean`, `Lasserre2LocalizingCapSet.lean`, `Lasserre2LocalizingH3.lean`, `Lasserre3LocalizingH4.lean`, `Q8ExactThresholdCert.lean`, `VerifyHierarchyBoundariesAxioms.lean`), 6-language native & quarantined verification suite + 11 lossless `.bin.xz` exact-integer Q8 certificates (`lab/hierarchy_boundaries/`), permanent regression suite (`lab/tests/test_hierarchy_boundaries.py`), pure-math AMS-LaTeX Paper 14 (`papers/journal/paper14-exact-hierarchy-boundaries/`), and canonical Atlas registers (`HB14B1`–`HB14B5`, `HB14F1`–`HB14F5`).

---

## Cycle 1 — Full-Surface Audit & 10-Class Defect Discovery

Every finding caught during Cycle 1 across all ten required classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`):

| Class | Component | Finding Diagnosed in Cycle 1 |
|---|---|---|
| `bug` | `lean/Q8ExactThresholdCert.lean` | Initial Lean 4.35.0 compilation hit `Int.lt_or_ge` naming mismatch, `Fin 50` `omega` discharge needing `(show 1 ≤ N by omega)`, and deprecated `if_pos`/`if_neg` `simp` recursion inside `Q8` piecewise indicator lemmas. |
| `bug` | `verify_hierarchy_asm_c11.c`, `verify_hierarchy_chain.rs`, `verify_hierarchy_chain.zig`, `verify_localizing_and_q8.cpp`, `certify_q8_plateaus.py` | Clean-room C11 `-Werror` compilation caught unused variable `np` and uninitialized `u`/`w`; exact cyclic $\mathrm{SA}_1$ primal test (`exit=105`) caught all four lifted complementary-slackness counts (`c_in_pos = 0`, `c_out_neg = 0`, `c_in_neg = k - 1`, `c_out_pos = k - 1`); binary `.bin.xz` reader caught header field ordering `(N, r, m, scale)` across Python/C11/Rust/C++20; Zig 0.17.0 rejected `.{0} ** 12` whitespace syntax. |
| `error` | `lab/hierarchy_boundaries/eshkol_hierarchy_ad.esk` | Human-readable comment string printed `105/178` for $R_4(6)$ while the evaluated rational expression computed exact $5 \cdot 209 / (5 \cdot 209 + 501) = 1045/1546 \approx 0.6759379042690815$. |
| `problem` | `lab/hierarchy_boundaries/run_6kernel_audit.py` | Running `--fresh` on `Q8ExactThresholdCert` re-checked upstream `GrokMaxCardBitFast49` beyond 8 minutes; switching the 6-kernel audit pipeline to direct `leanchecker` + `leanchecker-paranoid` + `leanexport` (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`) verified all 5 headline modules cleanly (`30/30` kernel checks PASS, ZERO Windows stack overflows, including `nanoda_bin` `68.89s` on the 116.27 MB `Lasserre3LocalizingH4` export and `291.22s` on `Q8ExactThresholdCert`). |
| `bug` | `papers/journal/paper14-exact-hierarchy-boundaries/main.tex` | First Tectonic compile and `pypdfium2` visual audit across all 11 rendered pages caught 4 overfull hboxes, bare map colons (` : ` vs. `\colon` flagged by `test_04_ams_latex_and_tone_hygiene`), ASCII comparison operators in `\texorpdfstring` and Table 4, orphaned Section 2 and Section 8 headings, and wide Tables 2 and 4. |
| `conflict` | Paper folder numbering (`paper13-*` vs. `paper14-*`) | Concurrent sibling lane `CD27` claimed Paper 13 (`paper13-critical-lasserre-and-universal-rook-duality/`); cleanly renumbering our manuscript and folder to Paper 14 (`paper14-exact-hierarchy-boundaries/`) eliminated all namespace collision on `main`. |
| `concern` | Pure-math isolation & legal hygiene | Cycle 2 hygiene scan caught two subtle leaks: a literal corporate-entity substring inside the negative-check assertion of `lab/tests/test_hierarchy_boundaries.py`, and the acronym `QRNG` in line 6 of `papers/journal/paper14-exact-hierarchy-boundaries/README.md` (while `main.tex` and `refs.bib` already had `0` hits). |
| `dilemma` | Multi-agent working tree (`lean/lakefile.toml`) | Concurrent sibling sessions had 40+ untracked `[[lean_lib]]` stanzas in working-tree `lean/lakefile.toml` referencing uncommitted sibling `.lean` files, plus an untracked sibling scratch file `lean/_tmp_bench.lean` (`12` sorries). Staging working-tree `lakefile.toml` verbatim would break clean-checkout `lake build`. |
| `gap` / `hole` | Epistemic boundary on Q8 matrix certificates | Explicitly separated kernel-checked `proof-checked` Lean theorems (including unconditional small-interval closure for $N \in \{1,\dots,10,13\}$ and all 40 audited theorems in `VerifyHierarchyBoundariesAxioms.lean`) from the 11 compressed exact-integer `.bin.xz` Q8 dual/primal matrix certificates (`12 \le N \le 50`, `computer-assisted` bit-exact across Python, Safe Rust, C11+ASM, and C++20) and OEIS `A003002` (`r_3(50) \le 16`). |
| `blindspot` | PowerShell bracket-safety in `Audit-Repo.ps1` | Running `powershell.exe -File scripts/Audit-Repo.ps1 -Path .` directly on a bracketed workspace path `[Vibe Coded (AI)]` causes PowerShell wildcard resolution to misread files (`2/49`); canonical `python -B scripts/audit_build_standard.py` resolves paths safely and confirms **`73/73 = 100.0%`**. |

---

## Cycle 2 — Targeted Repairs, Clean Rebuilds & Register Synchronization

1. **Lean 4.35.0 6-Kernel Certification (`30/30` PASS + Live Tamper Rejection):**
   - Repaired `Q8ExactThresholdCert.lean` (`by_cases`, `(show 1 ≤ N by omega)`, `split`) so all 6 modules compile cleanly under `lake env lean -DwarningAsError=true` with `0` warnings, `0` sorries, `0` admits, `0` `native_decide`, and `0` custom axioms.
   - Audited all `40/40` headline theorems in `VerifyHierarchyBoundariesAxioms.lean` strictly within `[propext, Classical.choice, Quot.sound]`, confirmed **ALL 6/6 independent Lean 4.35.0 kernels** pass on all 5 headline modules (`2,256` / `2,657` / `4,197` / `4,826` / `3,589` exported decls; `nanoda_bin` `3.13s` / `3.18s` / `35.55s` / `68.89s` / `291.22s`), and verified live negative tamper rejection (`rc=1`, `caught=True`, `1.23s`).
2. **All 6 Multi-Language Native & Quarantined Verifiers (`lab/hierarchy_boundaries/run_all_verifiers.py`):**
   - Fixed C11 `-Werror` initialization, 4-lift cyclic $\mathrm{SA}_1$ slackness checks, `(N, r, m, scale)` binary header unpacking across all languages, Zig 0.17.0 array literal syntax, and Eshkol `1045/1546` comment.
   - Achieved **6/6 PASS** with zero binaries retained on disk: ISO C11 + x86-64 inline ASM (`4.45s`), Safe Rust `#![forbid(unsafe_code)]` verifying all 11 Q8 `.bin.xz` certificates bit-for-bit in checked `i128` (`23.19s`), Zig 0.17.0 `-OReleaseSafe` (`0.09s`), ISO C++20 Jacobi eigenvalues across 444 $H_3$ ($\lambda_{\min} = 0.06816988 > 0$) and 39 $H_4$ ($\lambda_{\min} = 0.0025432344 > 0$) matrices (`7.46s`), compiled Eshkol v1.3.6-evolve LLVM AD (`0.25s`), and strictly quarantined Moonlab + QGTL + `quantum_rng` (9–13 qubit entanglement + pre-registered 50v50 honest null RCT: $\mathbb{F}_3^3$ Welch $z = -1.902$, $H_3(50)$ Welch $z = 0.330$; `0.39s`).
3. **Pure-Math AMS-LaTeX Paper 14 (`papers/journal/paper14-exact-hierarchy-boundaries/`):**
   - Repaired all 4 overfulls, replaced bare map colons with `\colon`, fixed `\texorpdfstring` and Table 4 symbols, added `\clearpage` before Sections 2 and 8, tightened Tables 2 and 4, and removed the `QRNG` acronym from `README.md`.
   - Sealed clean-room build: **`11 pp`, `198,584 B`, `0` warnings, `0` overfulls**, PDF SHA-256 `7e64ecc5f7e0c7ea`, `arxiv_submission.tar.gz` (`19,216 B`, SHA-256 `58f1cada3580473f`); visually inspected all 11 rendered PDF pages; registered Paper 14 + 34 verbatim Lean symbols in `papers/journal/INDEX.md` and `lab/tests/test_journal_papers.py` (`10/10 OK`).
   - Replaced literal corporate string in `lab/tests/test_hierarchy_boundaries.py` with regex `r"0thernes\s+LLC"` (`6/6 OK`, `0` hygiene hits across all 46 owned files, `0` prose-lint hits across all owned prose).
4. **Canonical Registers & Documentation Sync:**
   - Synchronized `HB14B1`–`HB14B5`, `HB14F1`–`HB14F5`, `BOUND_ZOO.csv` (`244`), `FINDINGS.tsv` (`729`), `CLAIMS.md`, `LEAN_WILLS.md`, `README.md`, `AGENTS.md`, `CHANGELOG.md`, `formalization.yaml`, `docs/STATEMENT_FIDELITY.md`, `HARDENING_LOG.md` (`H37`), and `site/*.html`.

---

## Cycle 3 — Fresh End-to-End Verification Gate & Clean Multi-Agent Git Seal

- Re-ran every verification gate fresh after all Cycle 2 edits: `test_hierarchy_boundaries.py` (`6/6`), `test_journal_papers.py` (`10/10`), `novelty_gate.py` (`0` hits), `check_front_door.py` (`0` disagreements), `audit_build_standard.py` (`73/73 = 100.0%`), `lint_math_prose.py` (`0` hits across every owned file), `test_standard_verification.py`, `test_lean_wills.py`, `test_registry_schema.py`, `site/` tests, `erdos142-codex-computation`, and `0` leftover binaries or `sorry`/`admit`/`native_decide` across all 46 owned files.
- Staged **exclusively** our verified `HB14` files with clean index-plumbing for `lean/lakefile.toml` (`HEAD` + our 6 `[[lean_lib]]` stanzas only, zero references to untracked sibling `.lean` files while leaving every sibling working-tree file untouched), sealed `MANIFEST.sha256` and `RELEASE_MANIFEST.sha256` via `scripts/make_manifest.py --staged`, committed directly to `main`, and verified `scripts/make_manifest.py --check` on `HEAD`.
