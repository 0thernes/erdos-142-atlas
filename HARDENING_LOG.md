# Hardening log — Erdős #142

Dated record of verification runs, failures, and fixes. Every entry has a command and a result.

## 2026-11-29 — initial hardening

### H25 — 2026-12-03 (v0.19.7 / Edition 7.7: Standalone Monograph Playbook §5.6 Zero-Hype Rebuilds, Exact `201 lean_lib` / `667` Count Sync & Fine-Grained AMS LaTeX Polish)
- **Standalone monographs & Neon 4 dossier (`U-51`):** Eliminated Playbook v1.3 §5.6 hype terms (`Breakthroughs`, `breakthrough`, `stunning`, `world-record`, `Nuclear Breakthroughs`) and math-mode `..` across `papers/chained_frontier/`, `papers/affine-folner-chain/`, `papers/nonabelian_staircase/`, `papers/exact-barriers-order64-saturation/`, `papers/four-pillar-frontier/`, and `neon4-dossier/`; recompiled all 5 standalone AMS-LaTeX PDFs cleanly with Tectonic (`0` Overfull `\hbox`), refreshed `arxiv_submission.tar.gz`, `dist/SHA256SUMS`, `MANIFEST.sha256`, and re-rendered `NEON4_ERDOS142_WHITE_PAPER.{html,pdf}` (`3.41 MiB`, `0` raw LaTeX leaks).
- **Exact count sync & fine-grained AMS polish (`U-52`–`U-53`):** Updated `docs/verification.md` (`v0.19.7` / Edition 7.7, `667` findings, `201` `lean_lib`, `37` cert rows, `282+` tests), synced `201` `lean_lib` in `README.md` & `AGENTS.md`, fixed math-mode `..` in `INDEX.md`, `LIMITATIONS.md`, and `docs/NOTATION.md`, braced all 11 `\sqrt{N}` and 25 `\lvert\cdot\rvert` delimiters across `papers/suite/`, standardized `analog`/`analogs` & `i.e.,`/`e.g.,`, expanded `docs/TERMINOLOGY.md` §5, and rebuilt Edition 7.7 P1–P5 PDFs (`0` overfull boxes), 10-format A24 pack, live site, social preview, Build Standard `73/73 = 100.0%`, and sealed SHA-256 manifests.

### H01 — Prior half-extension verification
**Command:** `python -B verify_halves.py`
**Result:** `Verified all 50 interval optima, extension histograms, and witnesses.`
**Status:** pass. **Artifact:** `half_extension.json`, `verify_halves.py`.

### H02 — Prior finite-range certificates
**Command:** `cd erdos142-codex-computation && python -B finite_range.py verify`
**Result:** `Verified all 24 certificates.`
**Status:** pass. **Artifact:** `certificates.json`.

### H03 — Prior constraint lattice
**Command:** `cd erdos142-codex-computation && python -B constraint_cores.py verify`
**Result:** `Verified 54 target-density families and 202 higher-density families.`
**Status:** pass. **Artifact:** `constraint_cores.json`; 13 minimal sufficient, 19 maximal insufficient.

### H04 — Canonical tables
**Command:** `python scripts/gen_tables.py`
**Result:** `BOUND_ZOO.csv: 42 rows; ZONES.csv: 80 rows; PORTALS.csv: 60 rows; FINDINGS.tsv: 154 rows.`
**Status:** pass.

### H05 — Canonical lab
**Command:** `python lab/analysis.py`
**Result:** exact values 211/43, 142/58, 115/67, 147/95; plateau 174..193/40; dyadic identity J=1..7; β_3(D) table D=1..13; dedupe 13/19.
**Status:** pass. **Artifact:** `lab/out/results.json`, `lab/out/beta3.csv`, `lab/out/summary.md`.

### H06 — Regression tests
**Command:** `python -m unittest discover -s lab/tests -v`
**Result:** `Ran 12 tests ... OK`.
**Status:** pass.

### H07 — Plateau off-by-one fix
**Issue:** the first lab run printed the k=3 plateau as 175..194 because the b-file starts at n=0 and the code used the list index.
**Fix:** `plateaus` and `records` now use the actual `n` values.
**Result:** 174..193/40; tests assert it.
**Status:** fixed.

### H08 — D-flow timing
**Observation:** D=13 takes ~31 s CPU; D=1..13 takes ~1–2 min. The 204,380-vertex graph is the bottleneck.
**Status:** accepted; P1 needs a faster max-plus implementation for D≥14.

### H09 — Manifest fix (fresh-clone verifiability)
**Issue:** the first manifest hashed the working tree (CRLF) and included untracked `*.log` files; a fresh clone failed with 57 bad and 23 missing.
**Fix:** `scripts/make_manifest.py` now hashes `git cat-file blob :0:<path>` (git-indexed, LF) over `git ls-files` (tracked only).
**Result:** fresh-clone verification: 272/272 ok, 0 bad, 0 missing.
**Status:** fixed.

### H10 — β table extension (new exact values)
**Command:** `finite_range.py case --k 3 --cutoff {14,15,16}` (cached to `lab/out/beta3_D{14,15,16}.json`)
**Result:** β₃(14) = β₃(15) = β₃(16) = **6/19**; period-19 word `0000000101001100101`; first newly-allowed step 19; states 425,859 / 880,288 / 1,794,256.
**Status:** pass — the 6/19 plateau extends to D=16 with full upper+lower certificates (previously only monotonicity from D=13).

### H11 — Entropy DFS with double cross-check
**Command:** `python lab/entropy_count.py --max-n 32`
**Result:** I₃(N) exact for N=1..32; `neon4_match: true` (N≤24 vs Neon4's independent partition table); `state_identity_match: true` (I₃(2D) = automaton states for D=1..16).
**Status:** pass — two independent methods agree on 16 overlapping values.

### H12 — State-space identity discovered by dedupe
**Finding:** `|states(β₃(D))| = I₃(2D)` for D=1..16 (proved in `ATLAS.md` §3.5; consequence: the D-flow cost is governed by the counting function; the D-flow decay is locked to the N-flow up to an additive constant).
**Status:** recorded; `CROSS_MODEL.md` R5.

### H13 — Lean P10 patch green (2026-11-30)
**Artifact:** `lean/` — standalone zero-Mathlib Lean 4.35.0 project; `lake build` exits clean.
**Kernel-checked:** `r_three_one : r 3 1 = 1`; `relOne_refl`; `zero_answer_fails : ¬ RelOne (fun _ => 1) (fun _ => 0)`; `class_nonempty` (no axioms).
**Statement:** `erdos_142_patched (k) (hk : 3 ≤ k) : ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N)` — `sorry` on purpose (the open problem).
**Axioms** (`lab/out/lean_axioms.log`): `r_three_one` = [propext, Classical.choice, Quot.sound]; `relOne_refl`, `zero_answer_fails` = [propext, Quot.sound]; `class_nonempty` = none.
**Dedupe:** Astra's `seats/astra-formula-audit.md` (Mathlib) supersedes the grammar motivation and refutes the T2 formula shape for k=3; this artifact contributes the `3 ≤ k` hypothesis and zero-Mathlib portability. See `FORMALIZATION.md` §8.

### H15 — β table to D=18 + the Neon 8/27 plateau absorbed (2026-11-30)
**New exact certificates (canonical Python):** `β₃(17) = β₃(18) = 6/19` (3,623,774 and 7,207,773 states = I₃(34), I₃(36)); the 6/19 plateau now spans D=13..18.
**Absorbed (cross-model):** `β₃(D) = 8/27` exactly for D=19..26 — Neon4 Rust solver, independent Rust verifier, and a C++ replay (`lab/neon_plateau_replay/`, 14,273,328 vertices, 19,925,242 edges, 129 rounds; period-27 word `000001011010001000010000011`). This settles the D=19 question (`8/27 ≤ α ≤ 875/2774` → exactly 8/27).
**Pending:** the canonical pure-Python D=19/20 runs die with `MemoryError` under concurrent agent load (~7.2M states is the pure-Python ceiling); a compiled max-plus implementation (P1) is the path to D=27+.
**Status:** pass; `ATLAS.md` §3.2, `BOUND_ZOO.csv` B043/B052.

### H14 — Frontier updates absorbed from the seats (2026-11-30)
- **555tery/Astra:** k=3 lower-bound constant improved to `2√ln(250/73) ≈ 2.219010` (kernel-checked replay; EHPS was `2√ln(24/7) ≈ 2.220039`). `BOUND_ZOO.csv` B050.
- **Astra:** T2 (fixed log-power) refuted as a ratio-1 formula for k=3. `BOUND_ZOO.csv` B049; `HYPOTHESES.md` T2.
- **MiniMax 3.1 Pro** joined the roster (`seats/PROVENANCE.md`); mcode-lab white paper pending canonical merge (P14).


### H16 — Hardening Cycles 1–3: Five Linked Closures, 5-Kernel Lean Audit, CI Regression Fixes (2026-12-02, v0.14.0)
- **Breakthroughs verified (zero-Mathlib Lean 4.35.0 across 5 independent kernels in 6 runs + independent dual-language Rust & Go raw-coordinate verifiers):**
  1. `Triple52` exact closure: $\beta_3(52\text{--}64) = 14/65$, sharp bound $65 f_{3,D}(n) \le 14n + 466$ (`lab/cutoff52-64/`, `lean/Cutoff52Plateau.lean`; Rust + Go `236,797` checkpoints, `208,813,335` raw 104-bit visits, `288,414` leaves, `max=466`).
  2. `Four27` exact closure: $\beta_4(27\text{--}34) = 2/5$, sharp bound $5 f_{4,D}(n) \le 2n + 32$ (`lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`, `ReplayBlocks27.lean`; Rust + Go `12,892` checkpoints, `2,364,977,034` raw 81-bit visits, `22,498` leaves, `max=32`).
  3. `Five25` zero-checkpoint tightening: $5/9 \le \beta_5(25\text{--}26) \le 3/5$, sharp bound $5 f_{5,D}(n) \le 3n + 38$, `cp=0` (`lab/cutoff5-25/`, `lean/Cutoff5_25.lean`; Rust + Go exact visit-for-visit `179,812,211` visits, `0` survivors).
  4. Self-contained `H_5 / AG(3,5)` exact closure: $\alpha_4(H_5) = m_3(\mathrm{AG}(3,5)) = 42$ (`lab/heisenberg_h5/`, `lean/HeisenbergH5.lean` 155-plane $+606>0$ double counting + 128,978,013,388-node Rust 10-plane exhaustion + dual Rust/Go 11-plane exact node match `5,862,973,174` at 44 and `15,170,311,634` at 43 + SAT control at 42).
  5. All-round linear Sherali–Adams barrier: $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3} N$ for all $t \ge 1$ (`UFull(N) \ge 6N/13`), $\mathrm{SA}_1(H_k(N)) \ge \frac{(k-1)^2}{k^2-k+1} N$ for all $k \ge 3$ (`lean/SheraliAdamsBarrier.lean`; Lasserre/SDP fixed-level Q7 remains open).
- **5-Kernel / 6-Run Lean 4.35.0 receipt (`docs/results/six_kernel_audit_v014.txt`):** All 5 new modules (`33` audited theorems, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) passed `lake build`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` (strict `permitted_axioms`), plus live negative tamper rejection (`NegativeTamperTest.lean` exit 1, `NegativeTamperNeon4.lean` exit 1).
- **Concrete defects found and repaired across Hardening Cycles 1–3 (`NW11F6`):**
  - Fixed `grok-dossier/certs/inventory.py` missing `LRAT_NEON` (which caused `just certs` / `inventory.py --check` to exit 1) and added `BETA3_14_65`, `B4_27_34`, `B5_25_3_5`, `H5_CAP42` (`CERTS_OK: 21 inventory rows`).
  - Fixed `lab/cutoff27-34/ReplayBlocks27.lean:67` Lean 4.35 termination check via structural `Nat` recursion (`lake build replay_blocks_27` exit 0).
  - Fixed stale `v0.12.0` front-door drift in `README.md`, `INDEX.md`, `docs/index.md` and hardcoded `D = 51` status strings in `site/build_site.py` / `site/dossier.py` (`check_front_door` 10/10 agree, `k=3` exact through `D = 64`).
  - Fixed ASCII operator lint regressions in new `scripts/gen_tables.py` rows (`lint_math_prose.py --check` exit 0, `lab/tests` 143/143 OK, `site` 26/26 OK, `lab/sat` 54/54 OK, `neon4-dossier/sat` 10/10 OK, `Audit-Repo.ps1` 70/70 100%).

### H17 — Independent Lean 4.35.0 Kernel Audit & Zero-Stale Synchronization (2026-12-02, v0.17.2 / Edition 5.3)
- **Independent Lean 4.35.0 build, `leanchecker`, and `#print axioms` audit (15 new `v0.17` modules):**
  - Sequentially built all 15 `v0.17` Lean modules inside an isolated release worktree (`SA2ExactLimit`, `SAHierarchyExact`, `SaturationEnergyGap`, `Extraspecial3APEscape`, `ErdosSelfridgeKAP`, `MakerBreaker4AP_MF`, `MakerBreaker4AP_BF16_Data`, `MakerBreaker4AP_BF16_A`, `MakerBreaker4AP_BF16_B`, `MakerBreaker4AP_BF16`, `MakerBreaker4AP_BF17`, `MakerBreakerKAPMaster`, `NonAbelianOrder16Defs`, `NonAbelianOrder16PartA`, `NonAbelianOrder16Atlas`; `rc = 0`).
  - Independent kernel checker `lake env leanchecker` exited `0` on all 10 headline targets (`SA2ExactLimit` 8.1 s, `SAHierarchyExact` 7.3 s, `ErdosSelfridgeKAP` 5.6 s, `MakerBreaker4AP_MF` 8.5 s, `MakerBreaker4AP_BF16` 5.4 s, `MakerBreaker4AP_BF17` 27.9 s, `MakerBreakerKAPMaster` 5.2 s, `SaturationEnergyGap` 6.7 s, `Extraspecial3APEscape` 36.5 s, `NonAbelianOrder16Atlas` 54.9 s).
  - Live `lake env lean -DwarningAsError=true` `#print axioms` audit on 17 headline theorems confirmed strictly `[propext, Quot.sound]` for `ErdosSelfridgeKAP.erdos_selfridge_breaker_wins` and `MakerBreakerKAPMaster.breakerWins_6_14_mf`, and strictly `[propext, Classical.choice, Quot.sound]` for the remaining 15 theorems (`SA2ExactLimit.sa2Full_exact_limit_6_over_13`, `SAHierarchyExact.sa1_exact_limit_all_k`, `SAHierarchyExact.sa_round_r_sharp_lower_all_k`, `MakerBreakerKAPMaster.{makerFirst_4AP_iff,breakerFirst_4AP_iff,breakerWins_5_mf_le_10}`, `SaturationEnergyGap.{saturation_triple_coverage,saturation_forces_dense_energy,super_sqrt_saturation_all_k_ge_4}`, `Extraspecial3APEscape.{central_unique_square_escape,nonabelian_sign_flip_k3_vs_k4}`, `NonAbelianOrder16Atlas.{pauli_isospectral_4ap_drop,opposite_sign_3ap_isospectral_lift,modular_two_sided_4ap_splitting,tamper_pauli_alpha4_9_impossible}`); `lean_sorry_fence_audit.py` confirmed `212` proved-tier files, `4,027` theorems, `0` sorries, `0` custom axioms, `0` `native_decide`, `0` violations.
- **Zero-stale completion repairs (`U-31`):** Caught and eliminated 13 remaining pre-`v0.17.0` `[6/13, 1137/2423]` corridor references and stale version strings missed in `v0.17.1` across `README.md`, `AGENTS.md`, `ATLAS.md`, `scripts/build_white_paper.py` (`white-paper/INDEX.md`), `INDEX.md:102`, `ROADMAP.md`, `papers/suite/FRONTIER-ADDENDUM.md`, P1 (`00_front.md`, `05_thm.md`, `07_novelty.md`, `09_repro.md`, `10_attr.md`), and P2 (`04_certificates.md`, `06_falsify.md`). Rebuilt P1–P5 Edition 5.3 PDFs, A24-compliant `≤ 5 MiB` 10-format `white-paper/` pack, live GitHub Pages site, static indexes, and SHA-256 manifests (`73/73 = 100.0%` Build Standard v1.2.0).

### H18 — Unified Edition 6.0 Release, 116 Default Lean Targets & 21-Gate Audit (2026-12-02, v0.18.0 / Edition 6.0)
- **Live Lean 4.35.0 kernel & axiom verification (`lean/VerifyFiniteAxioms.lean`):** Added 11 CI-safe default targets (`105 → 116`) plus 16 non-default heavy data-shard libraries (`Order64AbelianComplete` + 8 shards, `NonAbelianOrder32Splitting` + 6 shards) and standalone 18-module 5-kernel `lab/neon_spectral_sos/`. Live `lake env lean -DwarningAsError=true VerifyFiniteAxioms.lean` exited `0` confirming strictly `[propext, Classical.choice, Quot.sound]` across all 16 new `#print axioms` checks (`6` purely constructive `[propext, Quot.sound]`); `lean_sorry_fence_audit.py` confirmed `274` `.lean` files across 4 Lake projects, `262` proved-tier files, `5,112` theorems, `0` sorries, `0` custom axioms, `0` admits, `0` `native_decide`, `0` violations.
- **Full 21-gate publication & integrity sweep (`U-32`–`U-36`):** Caught and fixed unescaped `|A|` pipe in `papers/suite/FRONTIER-ADDENDUM.md:67` and unescaped `<` in `site/pages_extra.py:155`; verified `check_front_door` (`10/10`, `658` findings, `175` bounds), `novelty_gate` (`0`), `repo_map`, `inventory.py` (`33` verified rows), `lean_coverage` (`41` rows), `site` (`26/26`), `lint_text --repo` (`0/94`), `check_numbers` (`41/41`), `verify_appendices --pdf` (`61/61`), `verify_glyphs` (`0` misplaced), `verify_academic_pack --strict-current --require-zip` (`18/18` pass, `ERDOS_142_ATLAS.pdf` `1.65 MiB ≤ 5 MiB`), `make_manifest --check`, `lab/sat` (`54/54`), and `lab/tests` (`150/150`).

### H24 — 2026-12-03 (v0.19.6 / Edition 7.6: Permanent Table-Pipe Linter, Complete AMS-LaTeX & US Mathematical English Sweep, Zero-Stale P1–P5 / Checklists / Site Sync)
- **Automated typography & prose enforcement (`U-49`):** Added permanent `raw-pipe-in-table-math` check to `papers/suite/tools/lint_text.py` (`0/94` findings across repository); eliminated every residual UK spelling, prose `"iff"` abbreviation, Halmos bare-symbol sentence start (`03_defs.md`), backticked Unicode math span (`05_thm.md`, `08_errata.md`), and `"128-cube"` phrasing; restored explicit "$k+1$ prime" hypotheses on `PrimeBaseSaturation.prime_k_plus_one_saturation`; expanded `docs/TERMINOLOGY.md` (Rook-Placement $B(m,n)/R(k,r)$, Strjker `STR01`/`STR02`, $H_k(N)$/$H_m$ and $\alpha_k(G)$/$r_k(N)$ collisions, repaired negative `\mathbb Z` example, table-pipe and prose rules).
- **Zero-stale publication & checklist closure (`U-50`):** Synchronized `papers/suite/tools/suite_data.py` (`fig_beta3` Edition 7.6), P1–P5 (`272` unit tests across 7 suites, `313` proved files / `5,619` thms / `411 + 43` audited axioms, `37` verified cert rows including `Order64_Z8xZ8_LRAT`, triple-verified `N = 87–100` + `N = 104` & `D ≤ 84`, `28` fixed / `5` handed off / `1` not recoverable errata, `P-1`–`P-7`, `U-1`–`U-50`, Lean-proved Thm 5.10/5.13), `grok-dossier/WHITE_PAPER.md`, `docs/PLAYBOOK_V13_COMPLIANCE.md` (`VERSION 0.19.6`, `667` findings, all 7 monographs, 20-theorem verbatim `README.md` axiom block), `docs/CHECKLIST_AUDIT.md` (`A01–A05` `4/4 applicable PASS`, `A05 n/a`), `repo-checklist/README.md`, `llms.txt`, and `site/` (`Heisenberg H_4 = 32` `proof-checked`, D=65–84 ladder links); rebuilt zero-overfull Edition 7.6 P1–P5 PDFs (`0` Overfull `\hbox`, `61/61` digests, `0` misplaced glyphs), A24 10-format pack (`18/18`), 8-page live site (`26/26`), Build Standard (`73/73 = 100.0%`), all `272/272` unit tests across 7 suites, and sealed SHA-256 manifests.

### H23 — 2026-12-03 (v0.19.5 / Edition 7.5: Behrend Base-2 Formula Repair & CI Guard, Thm 5.13 Bound Fix, `Order64_Z8xZ8_LRAT` Registration & Live Lean 4.35.0 Verification, Cyclic `NW18B` Fix & Release/About Sync)
- **Live Lean 4.35.0 full kernel & axiom verification:** Built from scratch and verified with `lake env leanchecker` all five Edition 7.0–7.5 headline modules (`AvoiderEnforcerOscillation`, `NonAbelianOrder32Splitting`, `Order64AbelianComplete`, newly registered `Order64_Z8xZ8_LRAT` [4,786 RUP/LRAT steps], `SaturationK4Exact`), built `VerifyFiniteAxioms` (156 jobs, 0 errors), audited all `411/411` theorems (`lake env lean -DwarningAsError=true VerifyFiniteAxioms.lean`: strictly within `[propext, Classical.choice, Quot.sound]`, `0` bad axioms) + `43/43` `VerifyStaircaseAxioms` + `leanchecker Order64CommutatorStaircase` + `VerifyAxioms.lean` (`diff=0`) + `CutoffDoubling.lean` + `neon4-dossier/lean` (`--wfail` + `leanchecker`) + all negative tamper controls rejected.
- **Mathematical, register & front-door repairs (`U-48`, `AG19F1`):** Corrected Behrend 1946 base-2 exponent in `README.md:26` ($2^{-(2\sqrt{2}+o(1))\sqrt{\log_2 N}}$) and added permanent `BASE2_MISSING_SQRT2` guard over `README.md` in `papers/suite/tools/check_constants.py`; fixed `README.md:3` prize badge (`$10,000 open`); repaired unproved strict inequality $1137/2423 < U(26)/26$ in P1 Theorem 5.13 (`05_thm.md:101`) with a zero-overfull `aligned` block; registered `Order64_Z8xZ8_LRAT{_Data,_Certs,}` in `lean/lakefile.toml`, `grok-dossier/certs/inventory.py` (`37` verified rows), and `coverage.tsv` (`P5.21`); corrected cyclically permuted `NW18B2/B3/B4` IDs in `08_errata.md`, `site/build_site.py`, and `site/dossier.py`; escaped table math `\lvert A\rvert`/`\lvert S\rvert` in P1 `11_open.md` and P5 `01_agenda.md`; refreshed `ROADMAP.md` (`667`/`181`); rebuilt Edition 7.5 P1–P5 PDFs (`0` overfull boxes, `61/61` digests, `0` misplaced glyphs), A24 10-format pack, 8-page live site, social preview, Build Standard `73/73` (`100%`), sealed SHA-256 manifests, GitHub Release `v0.19.5`, and Repo About.

### H22 — 2026-12-03 (v0.19.4 / Edition 7.4: Unclipped `D = 84` SVG, Flagship Monograph v1.1, Uniform Constant-16 Saturation & Final Zero-Stale Closure)
- **Visual, bibliographic & zero-stale repairs (`U-47`):** Replaced hardcoded `dmax = 64` in `site/dossier.py` (`svg_ladder`) with dynamic `dmax = max(84, ...)` (`max x = 704.0 ≤ 720.0`, ticks through `84`); shipped visually verified 0-warning `papers/exact-barriers-order64-saturation/erdos142_barriers_sat_order64.pdf` v1.1 (`11` pp., `16/16` references cited); fixed stale `INDEX.md` (`0.18.0`/`0.19.2` and ASCII hyphen) and synced P1 abstract, `FRONTIER-ADDENDUM.md`, `docs/CHECKLIST_AUDIT.md`, `fig_taxonomy`/`fig_theorem_deps` (`papers/suite/tools/suite_data.py`), and `site/` to all seven standalone AMS-LaTeX monographs and Edition 7.4; added the uniform $k$-independent constant-16 saturation incidence/energy bounds (`PrimeBaseSaturation.lean`) to P1 Thm 5.17 & `docs/TERMINOLOGY.md`, and fixed Prop. 5.19 `\colon` & Prop. 5.21 math formatting. Rebuilt zero-overfull Edition 7.4 P1–P5 PDFs (`61/61` digests, `0` misplaced glyphs), A24 `≤ 5 MiB` 10-format pack (`18/18`), live Pages site (`26/26`), refreshed Build Standard (`73/73 = 100.0%`, `audit_build_standard.py --check` exit `0`), and sealed SHA-256 manifests.

### H21 — 2026-12-03 (v0.19.3 / Edition 7.3: Affine-Følner `.lrat.xz` Verifier Repair, Verbatim `#print axioms`, All-7 Site Monographs & Complete AMS LaTeX Polish)
- **Live bug fix:** Repaired `lab/affine_folner_suite/` (`certs/order64/manifest.json`, `verification_manifest.json`, `test_suite.py`, `rust_verifier/src/main.rs`) after `.lrat.xz` compression (`6/6` Python tests + `5/5` Safe Rust tracks + `5/5` negative tamper controls passing across 76,090 LRAT steps).
- **Playbook v1.3 §8.4 + site + AMS polish:** Embedded verbatim Lean 4.35.0 `#print axioms` output for 20 headline theorems in `README.md`; linked all 7 standalone AMS-LaTeX monographs on `site/papers.html`; braced all 129 unbraced `\mathbb X` tokens, standardized all 33 remaining UK spellings to US academic English, fixed the Halmos sentence start in `papers/suite/p1/src/05_thm.md`, expanded `docs/TERMINOLOGY.md` §5, and rebuilt Edition 7.3 P1–P5 PDFs (`0` overfull boxes), 10-format A24 pack, live site, social preview, Build Standard `73/73 = 100.0%`, and sealed SHA-256 manifests.

### H20 — 2026-12-02 — v0.19.2 (Edition 7.2) Live P4 Charts (D ≤ 84, N ≤ 104), Zero-Stale Site & Suite Sources, Tab/Pipe/LaTeX Hygiene & B42 Closure
- **Live Paper IV chart & data closure:** Expanded `papers/suite/data/lc_table.json` from `N ≤ 92` to all 44 triple-verified rows (`58 ≤ N ≤ 100` + `N = 104 FAIL_TOP`, ρ = 0.937430), updated `papers/suite/p4/src/04_charts.md` captions (`D ≤ 84`, `N ≤ 104`), and refreshed `papers/suite/tools/suite_data.py` plot titles.
- **Zero-stale site, suite & checklist polish:** Repaired leftover `116 / 5,112` counts and `E<sub>1,2</sub>` typo in `site/{build_site,dossier,synthesis}.py`; fixed literal `<TAB>`-corrupted `$\to$` in `docs/CHECKLIST_AUDIT.md:40`; fixed 3 wrong `.tsv` filenames in `papers/suite/p3/src/04_glossary.md`; synced `p1/src/{03_defs,05_thm,08_errata,09_repro,12_statements}.md`, `p3/src/01_summary.md`, `llms.txt`, `docs/verification.md`, and `REPLICATION.md` (removed from `scripts/lint_baseline.json`); removed Playbook §5 hype words in `00_front.md` and `docs/index.md`; eliminated remaining `..` math ranges & unescaped table `|` pipes; upgraded `repo.yaml` `B42` → `done`; rebuilt Edition 7.2 five-paper PDFs (`0` Overfull `\hbox` across P1–P5), 10-format white-paper pack (`≤ 5 MiB`), HTML site, social preview, and sealed SHA-256 manifests (`23/23` gates pass).

### H19 — Build Standard v1.2.0 Synchronization, Zero-Overfull-Hbox AMS-LaTeX Suite & Edition 7.1 Polish (2026-12-02, v0.19.1 / Edition 7.1)
- **Build Standard v1.2.0 full refresh & live Lean 4.35.0 `#print axioms` audit:** Refreshed `docs/BUILD_STANDARD_AUDIT.json`, `docs/BUILD_STANDARD_COMPLIANCE.md`, and `repo-checklist/CHECKLIST.tsv` from stale `VERSION 0.15.0` to live `VERSION 0.19.1` on `main` (`scripts/audit_build_standard.py --check` exit `0`, including upgraded `A05` demo-media pass), and independently executed live `lake env lean --stdin` `#print axioms` on headline Edition 6.0–7.0 modules (`SA2ExactLimit`, `SA2ExactSixThirteenths`, `RookFolnerSA`, `Lasserre3CyclicSOS`, `PrimeBaseSaturation`, `ErdosSelfridgeKAP`, `Order64AbelianComplete`: strictly `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]`, `0` forbidden axioms, `0` sorry across `313` proved files / `5,619` proved theorems).
- **Zero-overfull-hbox AMS-LaTeX polish, unique register IDs & zero-stale front doors (`U-40`):** Eliminated all Tectonic `Overfull \hbox` warnings across `E142-P1`–`E142-P5` (`0` overfull boxes across all pages via P1 Prop 5.14 spacing and `papers/suite/common/widths.lua` `blindspot` + narrow-ID rules), resolved the duplicate `U-36` update ID (`U-37`–`U-40`), expanded `papers/suite/common/notation.md` & `docs/NOTATION.md` with every Edition 6.0–7.0 object, repaired stale `README.md:157`, `README.md:207`, `docs/research/SCIENTIFIC_REVIEW.md:86`, `INDEX.md:49`, `LIMITATIONS.md`, `scripts/make_standard_docs.py` (`STAMP=2026-12-02`, proper `Erdős` titles), `scripts/make_social_preview.py` (`Erdős #142`, `$r_k(N)$`), and `Csajbók–Nagy`/`Kıral` diacritics.

## Known issues (initial 2026-11-29 snapshot — see `FINDINGS.tsv` and `grok-dossier/OPEN_ISSUES_REGISTER.md` for live status)

| ID | Issue | Severity | Next |
|---|---|---|---|
| I01 | β_3(D) only to D=13 | high | P1: faster code; D=14..20 |
| I02 | small-D fit cannot discriminate | high | P2: local slopes, larger D |
| I03 | Kıral claim unverified | medium | P9 audit |
| I04 | Raghavan constant not explicit | medium | P9 audit |
| I05 | formula-class fix not accepted | medium | P10 submit |
| I06 | 44-set at N=212 not excluded | low (asymptotic) | P5 replicate |
| I07 | all-N entropy ratio open | high | P4 compute |
| I08 | no-limit theorem open | high | P3/P8 |
| I09 | k≥4 1/6 transfer open | high | P1/P11 |
| I10 | `Unusual` zone under-sourced | medium | P15 |

### H26 — 2026-12-03 — v0.19.9 (Edition 7.9) Canonical Notation Expansion, Prose-Lint Baseline Closure & Zero-Stale Sync
- **Prose-lint debt shrink & US academic English (`U-55`):** Eliminated all 9 prose-lint findings in `CHANGELOG.md`, `PREREGISTRATION.md`, and `THIRD_PARTY_NOTICES.md` (removing all three from `scripts/lint_baseline.json`); expanded prose `iff` in `FORMALIZATION.md` and `docs/research/ATLAS_ABSTRACT.md`; standardized residual UK spellings across 11 active docs (`ATLAS.md`, `CONTRIBUTING.md`, `PROGRAMS.md`, `SELF_MODEL.md`, `SOURCES.md`, `docs/{ai,ERGONOMICS,GROK_COMPLIANCE_REPORT,methods,operations,PRINCIPLES,threat-model}.md`).
- **Canonical notation & zero-stale sync:** Expanded `papers/suite/common/notation.md` and `docs/NOTATION.md` with $E_{1,1}(A), E_{2,1}(A)$, $R(k,r), B(m,n)$, $\rho(N)$, $\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)$, $m_3(\mathrm{AG}(3,5))$, `D ≤ 84`, and `Q1–Q15`; synced `REPLICATION.md`, `docs/run-log.md`, `docs/GROK_COMPLIANCE_REPORT.md`, `papers/suite/tools/suite_data.py`, and `repo-checklist/README.md` to live `v0.19.9` (`667` findings, `181` bounds, `37` cert rows, `201` `lean_lib`); rebuilt Edition 7.9 P1–P5 (`0` Overfull `\hbox`), 10-format A24 pack, HTML site, social preview, Build Standard (`73/73`), and sealed SHA-256 manifests (`24/24` gates pass).

### H27 — 2026-12-03 — v0.19.10 (Edition 7.10) Live CI `lab` Date-Drift Repair, Permanent Monograph Citation Guard, Zero Raw-Math 8-Page GitHub Pages Dossier & 17-Asset Release
- **Live CI `lab` fixed-point & permanent bibliography guard (`AG19F2`, `U-56`):** Updated `STAMP = "2026-12-03"` in `scripts/make_standard_docs.py` (`CLAIMS.md` / `data/MANIFEST.sha256` 0-diff fixed point); added permanent `check_monograph_citations()` in `evals/citation_integrity.py` (`0` hits across all 7 Playbook v1.3 Gold Standard monographs alongside `lab/tests/test_monograph_integrity.py` `6/6` OK).
- **Zero raw-math 8-page GitHub Pages dossier & 17-asset Release `v0.19.10`:** Escaped raw `<` in `site/build_site.py:595` and upgraded `site/{notation,build_site,dossier,synthesis}.py` (`0` raw ASCII-math leaks, `0` stale strings across all 8 HTML pages, `26/26` site tests); updated Neon's Editions 6.0–7.10 summary in `grok-dossier/pages/contributors.json`, expanded `docs/glossary.md`, synced `REPLICATION.md` (`668`/`37`), rebuilt Edition 7.10 P1–P5 PDFs (`0` Overfull `\hbox`, `61/61` digests, `0` misplaced glyphs), A24 10-format pack (`18/18`, `≤ 5 MiB`), Build Standard `73/73` (`100.0%`), sealed SHA-256 manifests, published 17-asset GitHub Release `v0.19.10`, and updated Repo About.

### H28 — 2026-12-03 (v0.19.11 / Edition 7.11: Register `A381964` Removal, `four-pillar-frontier/README.md` SHA-256 Sync, Zero-Warning 7/7 Monographs, AMS/US Polish & 12-Test Monograph CI Guard)
- **Standalone monographs & README SHA-256 lock (`77abd2ca`, `U-57`):** Synchronized `papers/four-pillar-frontier/README.md` to exact live PDF size (`240,846 B`) and SHA-256 (`61afebd14bd80d323235fc7fdf8edb621ba2ffc043c3f06fe52482202fe4bca2`); eliminated remaining hyperref PDF-string warnings (`\texorpdfstring`), fragile `[h!]` floats, deprecated `inputenc`, and 4 UK `analogue` spellings across `chained_frontier`, `frontier_chain`, and `affine-folner-chain` (`0` Overfull `\hbox`, `0` LaTeX/package warnings) and refreshed `papers/affine-folner-chain/dist/{arxiv_submission.tar.gz,SHA256SUMS}`.
- **Register `A381964` removal, AMS/US polish & 12-test CI lock:** Removed residual unverified `OEIS A381964` from `scripts/gen_tables.py` (`FPB4`), regenerated `BOUND_ZOO.csv` and `CLAIMS.md` (with `\lvert S\rvert` and `$s_4(1\text{--}22)$`/`$s_4(1\text{--}46)$`), braced all 6 `\mathcal{P}` tokens in `papers/suite/p1/src/05_thm.md`, fixed `renormalization` in `ATLAS.md`, expanded `lab/tests/test_monograph_integrity.py` to `12/12` permanent CI checks (`test_11`–`test_12`), and rebuilt Edition 7.11 P1–P5 PDFs (`0` overfull boxes, `61/61` digests, `0` misplaced glyphs), 10-format A24 pack (`18/18`), live 8-page site, Build Standard `73/73 = 100.0%`, and sealed SHA-256 manifests.

### H29 — 2026-12-03 — v0.20.0 (Edition 8.0) Exact `411 + 39 = 450` Audited Axiom Fix, Permanent `R6`/`check_numbers` Regression Guards, Monograph Refresh, US/AMS & Diacritic Sweep, Release & `I:` Drive Sync
- **Exact Lean audit counts & permanent regression guards (`U-58`, `AG20F1`):** Repaired the wrapped-stdout `411 + 43 = 454` miscount of `lean/VerifyStaircaseAxioms.lean` to its exact **`39` `#print axioms` declarations across `11` imports (`411 + 39 = 450` audited headline theorems)** across every front door, `formalization.yaml`, `docs/STATEMENT_FIDELITY.md`, `grok-dossier/pages/contributors.json`, paper volumes, checklists, builder, and site pages; fixed residual `198` `lean_lib` in `AGENTS.md`, broken table blank line in `docs/run-log.md`, stale `s_4(1..44)` in `ROADMAP.md`, stale `U-1 to U-56` in `p5/src/03_errata.md`, and `Kelley-Meka` in `suite_data.py`; added permanent live-parsed regression guards in `scripts/check_front_door.py` (Rule `R6`) and `papers/suite/tools/check_numbers.py` plus `test_audited_axiom_count_regression_guard` in `lab/tests/test_paper_numbers.py`.
- **Monographs, US/AMS/diacritic polish & full 27-gate release:** Recompiled `four_pillar_frontier.pdf` (syncing `README.md` SHA-256 & byte size) and `erdos142_barriers_sat_order64.pdf` (fixing `December 3 / v0.20.0` header & re-sealing `MANIFEST.sha256`) via Tectonic (`0` Overfull `\hbox`); standardized all residual UK spellings (`renormalization`, `license`) and co-author/diacritic typography (`Kelley–Meka`, `Sherali–Adams`, `Følner`, `Edel–Landjev`, `Raff–Zeilberger`, `Erdős–Selfridge`, `Avoider–Enforcer`, `Maker–Breaker`), shrinking `LEAN_WILLS.md` prose-lint debt deliberately in `scripts/lint_baseline.json`; rebuilt Edition 8.0 P1–P5 PDFs (`0` Overfull `\hbox`, `61/61` digests, `0` misplaced glyphs), A24 `≤ 5 MiB` 10-format pack (`18/18`), 8-page live site (`26/26`), social preview, Build Standard (`73/73 = 100.0%`), sealed SHA-256 manifests, 17-asset GitHub Release `v0.20.0`, Repo About, and `I:` drive archive mirrors.

### H30 — 2026-12-03 — v0.20.0 (Edition 8.0) Zero-Raw-HTML Site, 6-Row Order-64 Staircase, Zero-Warning Monographs, 5 Monograph READMEs & Permanent AMS Guards (`U-59`)
- **Zero-raw-HTML live GitHub Pages (`site/`):** Eliminated all 428 remaining raw HTML/backtick leaks across all 8 Pages files (`site/build_site.py`, `site/notation.py`), upgraded `site/pages_extra.py` to the full 6-row Order-64 Commutator Rigidity Staircase (`36 = 36 = 36 > 34 > 32` plus decoupling control `Q₈ × Q₈ = 28`), and added permanent `test_rendered_pages_have_no_raw_latex_or_stray_backticks` (`27/27` site tests pass).
- **Zero-warning standalone monographs & 5 missing `README.md`s:** Eliminated the final two `T1/lmr/bx/sc` warnings in `four_pillar_frontier.tex` (updating `four-pillar-frontier/README.md` SHA-256 and byte size), unified Apache-2.0 notices (preserving `lab/neon_spectral_sos` v2.1 dual licensing and `10/10` tests), removed residual `vs.`/`i.e.`/`e.g.` holdovers, added all 5 missing monograph `README.md` files, recompiled all 6 edited PDFs (`0` Overfull `\hbox`, `0` LaTeX warnings), refreshed local manifests and `arxiv_submission.tar.gz`, and appended `test_15_all_seven_monographs_have_apache2_and_readme` (`15/15` monograph tests pass).
- **Permanent AMS suite guards & complete Edition 8.0 rebuild:** Expanded `papers/suite/tools/lint_text.py` with four permanent AMS rules (`0` findings across `94` files), completed `notation.md` parity, repaired all remaining P1–P5/root/docs AMS notation, dates, en-dashes, and `LEAN_WILLS.md`, and rebuilt Edition 8.0 P1–P5 PDFs, 10-format A24 pack, 8-page site, Build Standard (`73/73`), and sealed SHA-256 manifests.
