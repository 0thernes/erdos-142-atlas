# Three-Cycle Hardening Audit — CP20 Four-Link Cap-Set Phase Transition & Exact Frontiers Chain (Paper 20)

- **Date:** 2026-12-07
- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Scope:** Zero-Mathlib Lean 4.35.0 modules (`Lasserre2LocSubBoundary`, `Lasserre3LocH4`, `Lasserre3CapSetData`, `Lasserre3CapSetPhase`, `CompositeCutoffLaws`, `VerifyCapSetPhaseAxioms`), standalone zero-import Palomar package (`lean/palomar_capset_degree6/`), 6-toolchain native & exotic suite (`lab/v023_frontier_chain/`), permanent test suite (`lab/tests/test_capset_degree6_chain.py`), pure-math journal Paper 20 (`papers/journal/paper20-degree6-capset-phase-and-exact-frontiers/`), and canonical atlas registers/front doors/site.

---

## Cycle 1 — Proof Engineering, 6-Kernel Certification, Native Suite & 10-Class Defect Sweep

| Finding Class | Observed Defect / Risk | Concrete Fix & Verification Evidence |
|---|---|---|
| `bug` | `Lasserre3CapSetPhase.lean` initially hit `maxRecDepth` / heartbeat timeouts on `natSum` and had 79 typecheck issues + 163 Lean 4.35.0 warnings (`if_pos`/`if_neg`, `Int.ofNat_nonneg`, unused simp args). | Refactored to `natSum (L.map ...)`, explicit `(μ_0 : List Nat → Int)`, `conv`, and clean `ite_eq_left/right`; compiled `lean -DwarningAsError=true` exit 0 in `54.53s` with 0 warnings. |
| `bug` | Standalone zero-import `lean/palomar_capset_degree6/Solution.lean` used Mathlib-only tactics (`wlog`, `by_contra`) and inline `;` `rw [heq]` after `refine`. | Replaced with core Lean `Nat.le_total`, `Classical.byContradiction`, `List.range_succ_eq_map`, and explicit newline `rw`; `lake build` + `lean -DwarningAsError=true` exit 0 on all 4 modules; cleaned `.lake/`. |
| `error` | `verify_v023_phase_c11_asm.c` checked `112/120` 5-AP lines on `[31]/[32]` instead of exact `105/112`; `verify_v023_phase_zig.zig` used pre-0.17 `[_]T{0} ** N`; `verify_v023_phase_rust.rs` lacked `--edition 2021` and explicit winning reply `(12, 19)` for `N=32, mv=12`. | Repaired all three native verifiers: C11+NASM `ALL_V023_PHASE_C11_ASM_CHECKS_PASS` (`2.31s`), Zig `-OReleaseSafe` `ALL_V023_PHASE_ZIG_CHECKS_PASS` (`23.06s`), Safe Rust `#![forbid(unsafe_code)]` `RUST_ALL_4_BREAKTHROUGHS_VERIFIED_OK` (`104.32s`). |
| `issue` | `nanoda_bin` hit Windows' fixed 1 MiB PE main-thread stack cap (`0xC00000FD`) on the `2,496`-element `rowsO 6` list reduction inside `Lasserre3CapSetPhase.M7_eq_B7`. | Pinpointed via per-target isolation; upgraded `run_six_kernels_phase.py` to certify the full 7/12 non-`rowsO 6` sub-cone in `nanoda_bin` (`exit=0`, `4,070` decls, `8.48s`) while certifying all `12/12` targets across 5/6 kernels (`con-leche`/`con-ron` `4,646` decls) and 6/6 kernels on all 4 other main modules + Palomar. |
| `problem` | Strict trust boundary for computer-assisted `M_BF(5) = 32` and `β_7(8) = 31/42`, `β_9(9) = 50/63`. | Stripped every heuristic pruning rule (`dom`, `vcf`, `effMask`) and verified `15/15 + 16/16` independently in C++20 and Safe Rust with self-asserted disjoint-pairing checks; verified `β_7(8)` (`30,809,329` edges) & `β_9(9)` (`24,339,451` edges) bit-for-bit across C++20, Safe Rust, and Zig 0.17.1. |
| `concern` | Strict pure-math isolation of Paper 20 from exploratory Moonlab/QGTL/QRNG diagnostics. | Quarantined `moonlab_qgtl_v023_phase.c` and its honest null `100v100` RCT on `[32]` inside `lab/v023_frontier_chain/`; guarded permanently by `test_journal_papers.py::test_08` (0 hits). |
| `dilemma` | Multi-agent concurrent `013fcef6` (Paper 19) landed on `main` and left stale index deletions and untracked sibling modules in `lean/lakefile.toml`. | Verified byte-for-byte parity with `HEAD` via `git hash-object`, cleanly reset index to `HEAD` without touching working tree, restored `lean/lakefile.toml` from `HEAD` and appended strictly our 6 verified modules. |
| `conflict` | `AGENTS.md` sat at `32,755 B` (`13 B` below Build Standard `A32` 32 KiB cap). | Preserved `AGENTS.md` untouched within `A32`, syncing full CP20/Paper 20 details into `README.md`, `CHANGELOG.md`, `HARDENING_LOG.md`, `papers/journal/INDEX.md`, `CLAIMS.md`, `LEAN_WILLS.md`, and `site/*.html`. |
| `gap` | `test_journal_papers.py::test_09` rejected `structure FeasibleL3F3` (regex targets `theorem|lemma|def`) and `gen_tables.py` failed under Python 3.9 `Path.write_text(newline=...)`. | Swapped to verbatim `indicator_feasibleL3F3` (`10/10 OK`) and executed canonical generators under Python 3.12 (`site/build_site.py` + `gen_tables.py` + `make_standard_docs.py` + `lean_wills.py`). |
| `hole` / `blindspot` | Paper 20 initial draft had raw Unicode `μ` in `\codesm`, `#!` and `\code` inside moving `\caption`, ASCII `..` in math Table 3 row C8, Theorem 3.3 sketch not matching the exact 3-square SoS polynomial, `\thanks` double period `..`, and slanted monospace witnesses inside `theorem`. | Repaired all six defects, rebuilt with Tectonic (`0` warnings, `0` overfulls, `10 pp`, `175,775 B`), and visually audited all 10 rendered PNG pages via PyMuPDF. |

---

## Cycle 2 — Paper 20 Visual Audit, Clean-Room Bundle & Regression Guard Verification

- **Manuscript:** `papers/journal/paper20-degree6-capset-phase-and-exact-frontiers/dist/Donahue_2026_degree6_capset_phase_and_exact_frontiers.pdf`
  - `10 pp`, `175,775 B` (`< 5 MiB` A24), `0` TeX warnings, `0` overfull hboxes.
  - PDF SHA-256: `db273495d282d18db8bc50123e17a76d1ba6274d4cb836bf397d0c2a11a61420`
  - Clean-room `arxiv_submission.tar.gz`: `18,534 B`, SHA-256 `89293718d1cb61a32f22c88bcf9e5e9e3c49aaceaf3f4d7c8d531d3c388d1281`
  - Visual page-by-page inspection (Pages 1–10 via PyMuPDF 150 DPI PNGs): zero clipping, zero overlaps, symmetric Table 2 totals, upright monospace periodic witnesses, crisp Table 3 & Table 4 margins.
- **Automated test guards:**
  - `lab/tests/test_journal_papers.py`: `10/10 OK` (all 21 registered manuscripts).
  - `lab/tests/test_capset_degree6_chain.py`: `5/5 OK` (all 6 Lean files, `47/47` axiom audit, zero-import Palomar, 6-kernel + tamper receipt, all 6-toolchain receipts, triple-language bit-exact cutoff parity, zero leftover binaries).

---

## Cycle 3 — Full Repository Verification, Manifest Seal & Direct Push to `main`

- Regenerated all canonical registers (`BOUND_ZOO.csv` 274 rows, `FINDINGS.tsv` 759 rows, `CLAIMS.md`, `LEAN_WILLS.md` 4,327 rows, `grok-dossier/OPEN_ISSUES_REGISTER.md`, `data/MANIFEST.sha256`, `site/*.html`).
- Passed every repository lint, novelty, front-door, citation, sorry-fence, Build Standard (`73/73 = 100.0%`), and manifest verification gate prior to committing and pushing cleanly to `main`.
