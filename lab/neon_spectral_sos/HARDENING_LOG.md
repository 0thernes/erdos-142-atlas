# Three-Cycle 10-Class Hardening Audit Log (`lab/neon_spectral_sos/`)

**Author:** Alexander S. Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA · research handle: `0thernes`)
**Date:** December 3, 2026 (v2.1 / Atlas `v0.19.7`, Edition 7.7)
**Standards Applied:** Repository Build Standard v1.2.0 (`I:\All GH Repos\Repo Checklist`, read-only) & Defensible Independent AI Research Playbook v1.3 (`I:\White Papers`, read-only)
**Scope:** Complete end-to-end audit across all source files, 18 Lean 4.35.0 modules, Palomar statement-fidelity contracts, multi-kernel transcripts, native C/C++/ASM/Rust/Zig/Eshkol verifiers, LRAT certificates, figures, and AMS-LaTeX preprint under `lab/neon_spectral_sos/`.

---

## Summary Across All 10 Finding Classes

| Class | Findings Logged | Resolved | Open (Honest Boundary) |
|---|---:|---:|---:|
| `bug` | 4 | 4 | 0 |
| `error` | 3 | 3 | 0 |
| `issue` | 4 | 4 | 0 |
| `problem` | 2 | 2 | 0 |
| `concern` | 3 | 3 | 0 |
| `dilemma` | 2 | 2 | 0 |
| `conflict` | 2 | 2 | 0 |
| `gap` | 4 | 1 | 3 (documented open research boundaries) |
| `hole` | 2 | 2 | 0 |
| `blindspot` | 2 | 2 | 0 |
| **Total** | **28** | **25** | **3 (explicitly open mathematical frontiers)** |

---

## Cycle 1 — Deep Discovery & Cross-Verification Audit

### `bug` (Code Logic & Numerical Defect Audit)
- **H-BUG-01 (`interval_l2_z2.py`, fixed):** On `N = 18`, adaptive penalty rescaling (`rho *= 1.5`) executed on the final ADMM iteration *after* `last_eigs` was computed, causing a spurious `1.5×` jump (`12.064`) in the extracted SoS dual scale. **Fix:** Recorded `rho_at_eigs` prior to the penalty update and switched to pre-allocated scratch buffers without in-place transpose aliasing; all `16/16` intervals `N = 14..29` now certify tight floors `floor(L_2(H_3(N))) = r_3(N)`.
- **H-BUG-02 (`qrng_alteration_control.c`, fixed):** Early deletion pass used `break` inside the inner `b`-loop after deleting element `c`, allowing a surviving 3-AP on rare dense draws (caught immediately by the program's own post-condition 3-AP verifier). **Fix:** Replaced with a deterministic full re-scan until zero 3-APs remain; verified 0 surviving 3-APs across all `500 × 10 = 5,000` trials.
- **H-BUG-03 (`moonlab_cyclic_qgtl_audit.c`, fixed):** Extremal-branch selector tested `if (mus[r] < 0.0)`, which mistakenly fired when the Fubini–Study susceptibility peak occurred at a negative chemical potential `peak_mu < 0`. **Fix:** Keyed explicitly on branch index `r == 2` and scanned `mu ∈ [-6, +6]`, recovering exact interior susceptibility peaks and exact half-chain entanglement `S_vN`.
- **H-BUG-04 (`Order64AndN104.lean`, fixed):** Initial draft triggered Lean 4.35 deprecation/syntax errors (`if_pos`, `set`, `elem` matching). **Fix:** Rewrote cleanly using `simp only [hab, ↓reduceIte]`, `generalize`, `cases (x == y) <;> rfl`, and `Nat.add_mod`; builds with `0` warnings under `--wfail` and `0` axioms `[]`.

### `error` (Data, Arithmetic & Citation Errors)
- **H-ERR-01 (`save_q9_double_verified.py` & `results/tail_logconcavity_double_verified.csv`, fixed):** Reference `r_3` label for `N = 95, 96` was mistyped as `25` instead of the verified exact value `26` (counts `c_{24}, c_{25}, c_{26}` were already exact against `R3[95]=R3[96]=26` in `logconcavity_asm_omp.cpp`). **Fix:** Corrected `r3` to `26` in both generator and CSV, cross-checked against `lab/out/results.json`, and locked in `tests/test_neon_spectral_sos.py::test_03`.
- **H-ERR-02 (`qrng_alteration_control.c`, fixed):** Hardcoded reference `r_3(200) = 42` instead of exact verified `r_3(200) = 41` (caught against `lab/out/results.json`). **Fix:** Corrected to `41`, recompiled under `-Wall -Wextra -Werror`, re-ran, and locked in `test_05`.
- **H-ERR-03 (`README.md`, fixed):** Directory tree cited `results/p41_primal_gap_cert.json`, whereas the actual verified file on disk is `results/p41_first_integrality_gap_witness.json` (caught by automated filename-reference sweep across `README.md`, `STATEMENT_FIDELITY.md`, and `paper/main.tex`). **Fix:** Corrected filename in `README.md` and verified existence in `test_04`.

### `issue` (Typesetting, Formatting & Layout Polish)
- **H-ISS-01 (`paper/main.tex`, fixed):** Initial Tectonic compile had 5 overfull `\hbox` lines, Unicode em-dashes (`—`), and `--` CLI flags collapsing to en-dashes. **Fix:** Reflowed long inline formulas, replaced Unicode dashes with ASCII `---`, escaped CLI flags as `-{}-`, and switched figures from RGBA PNG to crisp Matplotlib vector PDFs.
- **H-ISS-02 (`paper/main.tex` Section 8.2 item 2, fixed):** Unbreakable math-mode set `$\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$` caused an `85.5 pt` overfull `\hbox`. **Fix:** Moved axiom names into prose text mode; achieved `Overfull boxes (0)` and `LaTeX/Package warnings (0)`.
- **H-ISS-03 (`paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf`, fixed):** Visual page-by-page PDF inspection caught an orphan 3-line Page 12 containing only the AMS author address block. **Fix:** Tightened `enumerate` and `thebibliography` vertical spacing slightly; final PDF is a balanced **11 pages** with 0 orphan pages and 0 overfull boxes.
- **H-ISS-04 (`paper/make_figures.py` Fig 3a, fixed):** Visual inspection of Figure 3a caught the annotation box touching the `N = 104` label arrow. **Fix:** Adjusted `ylim` and callout coordinates; re-verified visually at 300 DPI and in vector PDF.

### `problem` (Build Standard Compliance & Scalability Blockers)
- **H-PRB-01 (`results/lrat/heisenberg_h4_ge33.lrat`, fixed):** Raw 725,098-line LRAT proof (`108.05 MB`) exceeded both GitHub's 100 MB push limit and Build Standard v1.2.0 `A24`'s 5 MB file-size limit; `z4_3_ge37.lrat` (`15.83 MB`) and `z2_z4_z8_ge33.lrat` (`14.71 MB`) also exceeded 5 MB. **Fix:** Compressed `z4_3_ge37.lrat` (`3.618 MB`) and `z2_z4_z8_ge33.lrat` (`3.324 MB`) to lossless `.lrat.xz` archives with verified round-trip SHA-256; pinned `heisenberg_h4_ge33.lrat`'s exact raw SHA-256 (`3e9cc953a5aaa535...`), line count, and `lrat_checker.py` transcript in `results/order64_lrat_results.json` alongside its tracked `65 KB` CNF (regenerable in ~15 s via `prove_order64_lrat.py`); added `.gitignore` entries and enforced `< 5 MB` in `test_09`.
- **H-PRB-02 (Lean 4.35 kernel C-stack overflow on `p = 37, 41`, fixed):** Naive list-based verification overflowed the Lean kernel reduction stack on `862 × 862` moment matrices. **Fix:** Engineered verified depth-3 quadtree streaming (`Lasserre2CyclicStream.lean`) and per-row forced accumulator merge (`Lasserre2CyclicRowMerge.lean`), cutting peak C-stack depth `21×` (`18,081 → 861`) and achieving pure-kernel zero-`native_decide` proof checking.

---

## Cycle 2 — Epistemic Rigor, Conflict Resolution & Remediation

### `concern` (Referee-Proofing & Verification Accuracy)
- **H-CON-01 (`paper/main.tex` Table 3, fixed):** At `N = 18, 19`, the unverified floating-point ADMM primal iterate (`8.042761`, `8.177373`) exceeded the exact zero-float integer SoS dual (`8.042180`, `8.177077`) by `~5 × 10^-4` due to ADMM primal feasibility residual. **Fix:** Added an explicit explanation in Table 3's caption separating the unverified floating-point ADMM primal iterate from the rigorous zero-float integer SoS upper bound.
- **H-CON-02 (`paper/main.tex` Table 2 row `p = 19`, fixed):** Verification column read `Lean (Roth 6/19)`, potentially misleading a reader into thinking Safe Rust and Zig `i256` skipped `p = 19`. **Fix:** Updated to `Lean + Rust + Zig (6/19)` matching the actual 11/11 verification logs.
- **H-CON-03 (External kernel resource limits, fixed):** `con-ron --verified` hits its hardcoded internal `whnfCore` fuel cap on `p = 37` (passing 16/18 modules, `59,775` declarations), and `nanoda_bin` hits Windows's 1 MB main-thread stack on the large `p = 37, 41` list literals (passing `60,867` declarations across core, barrier, games, Order-64/$N=104$, and `Lasserre2CertsA`). **Fix:** Documented exact module coverage and kernel limits transparently across `README.md`, `paper/main.tex` §8.2, and `results/six_kernel_audit.txt`, noting that `p = 37, 41` are independently certified by four kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`).

### `dilemma` (Scope & Isolation Trade-offs)
- **H-DIL-01 (Sibling-session isolation vs. root-register updates, resolved):** Multiple concurrent agent sessions have active untracked changes outside `lab/neon_spectral_sos/`. Modifying root registers or running `git add -A` risks cross-session collisions. **Resolution:** Isolated 100% of new code, Lean modules, figures, certificates, tests, and preprint inside `lab/neon_spectral_sos/` and staged exclusively via explicit pathspecs under `lab/neon_spectral_sos/`.
- **H-DIL-02 (Standalone Lean package vs. shared repo `lean/` tree, resolved):** Modifying shared `lean/` could break concurrent sibling Lean builds. **Resolution:** Built `lab/neon_spectral_sos/lean/` as a zero-dependency standalone Lean 4.35.0 package (`lean-toolchain` pinned, zero Mathlib), verified by the repo-wide `scripts/lean_sorry_fence_audit.py` with `0` violations.

### `conflict` (Statement-Fidelity & Legal-Hygiene Conflicts)
- **H-CNF-01 (Avoider-first paradox prose sign flip, resolved):** Palomar `Challenge.lean` / `Solution.lean` contract checking caught a prose swap between `AvoiderWins` and `EnforcerWins` in the initial draft summary of `ae3_nonmonotonic_paradox_avoider_first`. **Resolution:** Aligned every prose statement in `README.md`, `STATEMENT_FIDELITY.md`, and `paper/main.tex` with the exact kernel-checked theorem (`EnforcerWins 5 ∧ AvoiderWins 6 ∧ EnforcerWins 7`).
- **H-CNF-02 (Global-profile corporate-LLC wording vs. Playbook v1.3 legal-entity hygiene, resolved):** Playbook v1.3 prohibits asserting an unverified LLC corporate copyright holder in new public headers. **Resolution:** Attributed all new public headers and papers cleanly to `Alexander S. Donahue (ORCID: 0009-0006-8168-9648, Independent Researcher, Spokane, WA, USA)` with `0thernes` strictly as research handle; enforced via `test_09`.

### `gap` (Verification & Open Research Boundaries)
- **H-GAP-01 (SHA-256 cryptographic manifest & automated test suite, closed):** Generated `CHECKSUMS.sha256` covering all frozen Lean proofs, JSON/CSV/LRAT certificates, audit transcripts, figures, and PDF, verified automatically by `tests/test_neon_spectral_sos.py` (`9` test suites).
- **H-GAP-02 (Open research boundary — linear-density Order-2 Lasserre barrier):** `Lasserre2BernoulliBarrier.lean` proves `L_2(H_3(N)) ≥ (1/2) N^{2/3}` (`∀ N ≥ 1000`), beating random alteration `Θ(N^{1/2})` by `N^{1/6}`; whether fixed-level `L_2(H_3(N))` achieves linear `Ω(N)` remains **open**.
- **H-GAP-03 (Open research boundary — first interval floor-level integrality gap):** All `14 ≤ N ≤ 29` satisfy `floor(L_2(H_3(N))) = r_3(N)`; finding the smallest `N ≥ 30` with a floor-level gap remains **open**.
- **H-GAP-04 (Retired open boundary — abelian `Z_8^2` exact `α_4`, updated in v2.0):** Version 1.0 left `α_4(Z_8^2) ∈ {28, 29, 30}` open; companion zero-Mathlib Lean 4.35.0 modules (`lean/Order64AbelianComplete.lean`, `lean/Order64_Z8xZ8_LRAT.lean`) have now closed `α_4(Z_8^2) = 28` (11/11 order-64 abelian groups) alongside the unconfounded 5-group commutator staircase `(36, 36, 36, 34, 32)`. Version 2.0 retires this open question and replaces it with the open order-128/256 non-abelian $4$-AP and Level-3 interval Lasserre frontier.

### `hole` (Negative Control & Tamper Coverage)
- **H-HOL-01 (Positive-only verifier risk, closed):** Implemented live negative tamper tests across all three primary formal/SoS verification stacks: `NegativeTamperTest.lean` (Lean kernel rejects false `cap_3(Z_19) ≤ 5` with `rc = 1`), `verify_cyclic_sos.rs --tamper` (Rust rejects tampered `p = 19`), and `verify_cyclic_sos.zig` (Zig `i256` rejects tampered `cap_3(Z_37) ≤ 9`).
- **H-HOL-02 (Unignored compiled binaries risk, closed):** Created `lab/neon_spectral_sos/.gitignore` excluding `*.exe`, `*.pdb`, `*.o`, `*.obj`, `__pycache__/`, `lean/.lake/`, and regenerable `>5 MB` raw `.lrat` files.

### `blindspot` (Hidden Assumptions & Environment Traps)
- **H-BLD-01 (Windows bracketed path & Tectonic/PowerShell trap, closed):** PowerShell wildcards break on `[Vibe Coded (AI)]` and XeTeX/xdvipdfmx chokes on brackets in working directories. **Fix:** `paper/build_paper.py` compiles in a bracket-free `tempfile.TemporaryDirectory`, and all PowerShell commands in `README.md` use `-LiteralPath`.
- **H-BLD-02 (Eshkol CUDA runtime DLL dependency, closed):** `eshkol-run.exe` requires `Z:\Tools\cuda-12.9-redist\bin` on `PATH` for `cudart64_12.dll`; verified live execution and captured deterministic output in `results/eshkol_audit.txt`.

---

## Cycle 3 & v2.0 Playbook Pass — Mathematical English, Citation Integrity, & Verbatim Axiom Audit

An additional Playbook v1.3 Pass #5 / Pass #10 audit caught and resolved four further defects before finalizing v2.0:
- **H-ERR-04 (`paper/main.tex` bibliography — primary citation errors, fixed):** Cross-checking every reference against `papers/suite/tools/refs_verified.json` caught wrong author initials and titles in v1.0 for `Raghavan2026` (`S. Raghavan` → exact **`R. Raghavan`**, *"Improved bounds for 3-progressions"*) and `ElsholtzRoth2026` (`M. Roth` → exact **`A. Roth`**, *"A tower of reducible sets and new lower bounds for three-term progression-free sets in $\mathbb{F}_p^n$ and in the integers"*). Expanded bibliography to 15 quote-checked, DOI/arXiv-verified primary references (`0` uncited, `0` undefined).
- **H-ERR-05 (`paper/main.tex`, `README.md`, `STATEMENT_FIDELITY.md` — axiom overclaim repair, fixed):** Live verbatim capture of `lake env lean VerifyAxioms.lean` (`results/AXIOMS.txt`) showed `PositionalGamesProofs` and `witness*_valid` use `[propext, Classical.choice, Quot.sound]`, `A104_no_3ap` uses `[propext]`, and `h4_assoc` uses `[propext, Quot.sound]` (with `8` theorems strictly zero-axiom `[]`). Repaired every prose axiom claim and added the Playbook v1.3 "5-Second Proof" verbatim `#print axioms` block to `README.md`.
- **H-ISS-05 (`paper/main.tex` v2.0 — AMS mathematical writing & LaTeX symbol upgrade, fixed):** Added `\subjclass[2020]`, `\keywords`, Notation & Constants Table (Table 1), formal `Definition`/`Lemma`/`Theorem`/`Proposition`/`Corollary`/`Remark` structure, `\colon`/`\mid`/`\coloneqq`/upright operators, removed all informal exclamation marks and `\dots` range shorthands, replaced ASCII `<=` in `\texorpdfstring` bookmarks (`0` `lint_math_prose.py` hits), and added dedicated Limitations/Threats to Validity, Reproducibility, CRediT, AI Disclosure, and Competing Interests sections (`14` balanced pages, `0` overfull boxes, `0` LaTeX warnings).
- **H-ISS-06 (Cross-platform LF canonicalization & fresh-clone test guard, fixed):** Normalized all text files to LF, refreshed `CHECKSUMS.sha256` (including `results/AXIOMS.txt`), and guarded optional `paper/main.log` inspection in `test_07` so clean clones pass `100%`.

Every verification gate below was executed **fresh after the final edit** before committing:
1. `tests/test_neon_spectral_sos.py` (`10/10` tests PASS — covers cyclic L2 certs, interval L2 `N=14..29`, `N=104` failure & `A_104*` crystal, Order-64 LRAT `.xz` round-trip SHA-256, Eshkol/Moonlab/QRNG outputs, zero-`sorry`/zero-`native_decide` Lean scan, 6-kernel audit & 0-overfull PDF check, `CHECKSUMS.sha256` integrity, Build Standard `A24 < 5 MB` + legal-entity hygiene, and `results/AXIOMS.txt` + `paper/main.tex` citation/math-prose integrity).
2. `scripts/lint_math_prose.py` reports `0` hits on `paper/main.tex`; Tectonic reports `0` overfull boxes and `0` LaTeX warnings on the 14-page v2.1 PDF.
3. Safe Rust (`verify_cyclic_sos_rs.exe`, `--tamper`, `verify_p41_primal_gap_rs.exe`) and Zig 0.17.0 `i256` (`verify_cyclic_sos.exe`) zero-float verifiers + live tamper controls PASS.
4. Existing repository test suite (`lab/tests`), `scripts/lean_sorry_fence_audit.py` (`0` violations), and `scripts/novelty_gate.py` (`0` hits) PASS with zero regressions.

---

## v2.1 Playbook v1.3 & `TERMINOLOGY.md` (`v0.19.7` Edition 7.7) Pass (December 3, 2026)

- **H-ISS-07 (`paper/main.tex` v2.1 — AMS em-dash, US `analogs`, Behrend base-2 precision, & Playbook v1.3 §5 closing disclosures, fixed):** Eliminated the spaced em-dash in `\date` (`Version~2.1---Not Peer Reviewed`), standardized `analogues` to US `analogs` (`U-53`), added exact base-$2$ Behrend lower-bound constant $2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}$ ($2\sqrt{2} \approx 2.828427$) and 555tery/Strjker lower-bound context alongside Elsholtz–Roth in Section 1, synchronized all Atlas cross-references to `v0.19.7` (Edition 7.7, December 3, 2026), explicitly stated dual Apache-2.0 (code/proofs) + CC-BY-4.0 (manuscript prose) licensing, and added Playbook v1.3 §5 Item 7 Versioning, Errata, and Withdrawal Policy plus Lean 4.35.0 `_native` axiom-semantics documentation. Added automated regression assertions in `tests/test_neon_spectral_sos.py` (`test_10`).
