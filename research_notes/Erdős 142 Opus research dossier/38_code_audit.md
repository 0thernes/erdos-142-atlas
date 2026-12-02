AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, code auditor), 2026-12-01 PT.

# 38. Code audit: inventory, static checks, correctness, speed, consolidation

Scope: every program in the repository except Lean (Python, C, C++, Rust, shell, PowerShell; the only JavaScript is 1.6 kB inline in `site/index.html` and 174 bytes in `grok-dossier/pages/build.py`, both pass `node --check`). Nothing here solves or proves Erdős #142. Findings use one class each: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot. The defect list is `reconciled/CODE_defects.csv` (42 rows, ids CD-01 to CD-42); the per-file inventory is `reconciled/CODE_inventory.csv` (389 rows).

## 0. How this was done

- Source: exported snapshot of commit `c2aa10bf7735549c4288f9a298005f264be1a764` (git archive, extracted under the campaign scratch folder; no file of the repository was changed). The remote head moved to `d7aab8a2df7c9054a09db87624bcaaa3a8ccfcb7` while I worked; two facts below were also checked against that head and are marked. Untracked work-tree files (for example `erdos142-opus-computation/delta_d2lo/`) are not in the snapshot.
- Tools: Python 3.12.10 (numpy 2.5.4, scipy 1.18.1, no linters installed), gcc/g++ 16.1.0 (WinLibs), rustc 1.94.1 with clippy 0.1.94, Node (syntax check only), `bash -n`, PowerShell parser. No package was downloaded.
- Run: byte-compile of all 325 Python files (also with warnings as errors), a custom AST lint (`assert`, encodings, unused imports, swallowed exceptions, recursion limits), `-fsyntax-only -Wall -Wextra` on all 48 C/C++ files, rustc and clippy on the 5 Rust files, all unit test suites (8 files, 146 tests), the exact solver, three bounded-difference solvers, and profiles/benchmarks reported in section 4.
- Not run: Lean, SAT/DRAT toolchains, Moonlab-linked programs, the PDF/paper builders, and most of the roughly 70 verification steps of the CI `lab` job (only their dependencies named here). CPU used was about 20 minutes of single-core time, mostly the 91 s `layers39` run, the 115 s and 215 s `apfree_count` runs and the 230 s repository-checklist test. Conclusions about files I only read are marked "read only".
- Team attribution in the inventory is a heuristic (folder, then words in the first 3,000 bytes); treat it as a guide.

## 1. Inventory

### 1.1 Totals

| Language | Files | Lines | Where the lines are |
|---|---:|---:|---|
| Python | 325 | 50,370 | `lab` 9,838; `erdos142-opus-computation` 10,253; `research_notes` tools 8,412; `scripts` 6,339; `neon4-dossier` 4,606; `mcode-lab` 3,332; `grok-dossier` 3,136; `papers` 2,367 |
| C++ | 34 | 4,835 | `neon4-dossier` 2,253; `lab` 1,981 |
| Rust | 5 | 2,527 | all in `neon4-dossier/rust`, no `Cargo.toml` |
| C | 14 | 2,040 | `erdos142-opus-computation` 1,346 |
| Shell | 10 | 393 | `grok-dossier` 178, `scripts` 215 |
| PowerShell | 1 | 281 | `scripts/Audit-Repo.ps1` (twin of `scripts/audit-repo.sh`) |
| Total (non-Lean) | 389 | 60,446 | |
| Lean (out of scope) | 73 | 11,666 | |

Lines by seat (heuristic attribution, duplicates included): Claude 20,735; Neon 11,292; GLM atlas about 10,300; Astra about 7,100 (including Codex); Grok 5,116; MCode 3,461; papers 2,367; Tsotchke 81.

Coverage by the project's own gates (`reconciled/CODE_inventory.csv`, column `coverage`): 84 files are named in a workflow, 21 in `justfile`, 28 are test files, 21 more are referenced by a test. Seventy-nine files (6,579 lines) have no CI step, no `justfile` entry, no test and no reference from other code (CD-25). The CI is informational by design (`continue-on-error: true` on the lab job), so "in CI" means "run and displayed", not "gated".

### 1.2 Program families, entry points, what they produce

| Family | Programs (entry points) | Lines | Tests / replay | Produces |
|---|---|---:|---|---|
| Exact r_k(N) | `erdos142-opus-computation/src/rk_exact.c` (`dec`/`count`), `verify_rerun/src/brute_indep.c`, `mcode-lab/probe/mcode_rk.py` (HiGHS MILP), `grok-dossier/lab/g2_sat_cert.py` + `r3_212/gen_cnf.py` + `verified_sat/lrat_replay.py` (SAT with DRAT/LRAT), `grok-dossier/tsotchke-lab/c/apfree_count.c`, `lab/r3_212_milp.py`, `lab/entropy_count.py`, `opus-dossier/lab/erdos142_lab.py` | about 1,700 | `src/verify_exact.py` (OEIS compare), no unit test, no CI step for `rk_exact` | CSV tables of r_k(n) with witnesses, counts of maximum sets |
| Bounded-difference density, graph/potential type | `erdos142-codex-computation/finite_range.py` (6 copies + `mcode-lab` copy), `mcode-lab/probe/mcode_alpha.py`, `.../cross_model_audit/independent_density.py`, `erdos142-opus-computation/plateau_d19/plateau_gen.c` + `plateau_check.py`, `neon4-dossier/rust/beta_exact.rs` + `verify_beta_independent.rs`, `lab/astra_phase_breaks/phase.cpp`, `lab/astra_step27/*` | about 3,500 | `lab/tests`, `mcode-lab/probe/test_mcode_alpha.py`, CI `finite_range.py verify`; Rust and plateau pipelines not in CI | `certificates.json`, `beta3.csv`, periodic words |
| Bounded-difference density, prefix/label-closure type | `lab/astra_prefix_crosscheck/check.cpp` + `layers39.cpp`, `erdos142-opus-computation/delta_d2rb/prefix_check.cpp`, `grok-dossier/lab/prefix_cert/*.cpp`, `grok-dossier/beta_ladder/strict_prefix*.c` + `verify.py`, `neon4-dossier/tsotchke-bridge/prefix_k4_exact.cpp`, `prefix_k4_ladder.cpp`, `prefix_k5_and_k4d22.cpp`, `cyclic_and_prefix_d52.cpp`, `lab/astra_cyclic27/*` | about 3,200 | CI runs `layers39`, `prefix_k5_and_k4d22`, `verify_k5_cutoff25.cpp`; four-term generators are orphans | upper certificates (surplus bounds), ladder values D=28..52 |
| Periodic lower-bound searchers | `grok-dossier/beta_ladder/periodic_search*.c`, `lab/cutoff22-lower/period_search.cpp`, `lab/astra_step27_lower/search.py`, `grok-dossier/lab/prefix_cert/cyclic_lower.py` (SAT), `delta_d2rb/run_checks.py:cyclic_kap_free_search` | about 400 | `lab/cutoff22-lower/verify.py` in CI | witness words |
| AP-freeness checkers (at least 14 separate definitions) | `finite_range.py:first_progression/word_avoids`, `half_extension_independent.py:has_ap`, `v_verify.py:apfree/has_kap`, `lasserre2_cvxpy.py:has_ap`, `lab/experiments_2026_11_30.py:aps`, `google-ai-verify/v1.py:max_3ap_free`, `neon4-dossier/lab/*:is_3ap_free`, `lab/comb042_replay/verify.py`, `lab/astra_heisenberg/five_term.py`, `lab/astra_packing/check.py`, `mcode_roth_escape.py`, `rk_exact.c:is_kfree`, `check.cpp:permits`, `run_checks.py:finite_word_has_ap/periodic_hits` | | none shares code | boolean |
| Certificate checkers | `neon4-dossier/lab/verify_sa_round2_certs.py`, `lab/astra_sa_blocks/check.py`, `lab/astra_lasserre2/check.py`, `lab/cutoff22-future/replay.py` + `verify.cpp`, `lab/cutoff23-26/verify.py`, `lab/atlas_review_20261130/verify_*`, `grok-dossier/tsotchke-lab/eshkol/check_grok_cert.py`, `plateau_check.py` | about 2,500 | most in CI; `eshkol` has negative controls | PASS/FAIL, hashes |
| Dedupe / merge | `lab/dedupe.py` (claim graph, 959), `research_notes/.../reconciled/tools/merge_claims.py` (1,739) and `merge_gaps.py` (1,696), `finalize_*.py`, `scripts/gen_tables.py` (internal row merging), `papers/suite/tools/suite_data.py` | about 7,500 | `lab/tests/test_dedupe.py` (241 lines), `test_audit_dedupe.py`, `test_registry_schema.py` | `lab/out/dedupe.json`, claim graph, `coverage.csv` |
| Build and publication | `scripts/build_white_paper.py`, `verify_academic_pack.py`, `make_manifest.py`, `make_standard_docs.py`, `papers/suite/*`, `site/build_site.py`, `grok-dossier/pages/build.py`, `papers/local-density/_source/gen_erdos142.py` | about 6,000 | `scripts/test_academic_pack.py`, `test_source_inventory.py`, `lab/tests/test_paper_*.py` | PDF, HTML, XLSX, ZIP, manifests |
| One-shot migration scripts | 41 files (`scripts/register_*`, `update_*`, `fix_*`, `apply_*`, `repair_*`; `mcode-lab/probe/_patch_*`, `_fix_*`; notes tools `finalize_*`, `merge_*`, `privacy_scrub_w1.py`) | about 9,000 | none | register edits |
| Visualisation and quantum probes | `neon4-dossier/lab/plot_*`, `probe_*` (about 2,900), `neon4-dossier/tsotchke-bridge/moonlab_*`, `spinnn_3ap_rbm.c`, `lab/astra_moonlab`, `grok-dossier/tsotchke-lab/moonlab` | about 4,500 | `verify_all_probes.py` (asserts only) | figures, logs |

### 1.3 Duplicates and "best of kind"

Exact byte-for-byte duplicates: 21 groups, 5,794 redundant lines (CD-06, CD-36): `finite_range.py` x6, `half_extension.py` x6, `verify_halves.py` x4, `constraint_cores.py` x4, `period19.py` x3, `critical_orbit.py` x3, nine pairs under `erdos142-opus-computation/cross_model_audit/verify_rerun/c2_copy/`, six pairs under `erdos142-opus-computation/verify_rerun/src/`. Same basename, different content: `check.py` (6), `replay.py` (6), `verify.py` (9), `build.py` (3), `check.cpp` (2) and others, which is a naming collision, not duplication.

Which to keep, measured where I could:

| Task | Keep as reference | Why | Keep as independent cross-check | Retire |
|---|---|---|---|---|
| Exact r_k(N) | `erdos142-opus-computation/src/rk_exact.c` | General k; bitset search with sound bounds (section 3); self-checks every witness; resumable; values equal OEIS for k=3 to n=100, k=4 to n=60, k=5 to n=50 (run); k=3, n<=100: 12.3 s on one thread, 4.4 s on four threads | SAT with DRAT proof (`g2_sat_cert.py` + `lrat_replay.py`) because it carries a proof object; `brute_indep.c` as the tiny oracle | `apfree_count.c` (34x slower), `lab/r3_212_milp.py`, MILP as main route (n=40 takes 2.1 s; use only to n<=40) |
| Bounded-difference density, definition and small D | `finite_range.py` (clear semantics, exact `Fraction`, independent `check()`), accelerated by the numpy path of section 4 | One audited implementation of the window graph, potential and tight cycle | `mcode_alpha.py`, `independent_density.py` (different code, same answers) | five exact copies; `half_extension*` copies |
| Bounded-difference upper certificates, large D | `erdos142-opus-computation/delta_d2rb/prefix_check.cpp` (dominance mode) | D=39, p/q=3/13: 16.5 s, same result as `layers39` (max surplus 85, first empty level 243, 91 s); D=28 and 36 certificates in 0.17 s and 0.14 s | `lab/astra_prefix_crosscheck/check.cpp` (D=28: 0.25 s, D=36: 0.16 s, max surplus 136 and 182, the same numbers as `prefix_check.cpp`) | `layers39.cpp` as a CI step; the four-term generators once replayed |
| AP check | none exists | write one (section 5) | brute force in tests | the 14 local definitions |
| Dedupe | `lab/dedupe.py` | typed, standard library, 16 tests, idempotence check, conflict retention | | `merge_claims.py`/`merge_gaps.py` after their output is frozen |

## 2. Static checks

| Check | Result |
|---|---|
| Byte-compile, 325 Python files, `-W error` for SyntaxWarning | 0 failures, 0 warnings |
| Unit tests | `lab/tests`: 105 tests, 59 s, 1 failure (CD-01). `scripts/test_*.py`: 26 tests pass (the checklist suite takes 229.6 s, CD-35). `lab/astra_sparse`: 5 pass. `mcode-lab/probe`: 4 pass. `grok-dossier/tsotchke-lab/eshkol`: 6 pass, 1 skipped. Total 146 tests, 1 failure |
| Configured linters | none exist (no `pyproject.toml`, ruff, mypy, clang-tidy, clippy step) (CD-28) |
| Custom AST lint | 36 unused imports in 27 files; 3 `except Exception: pass` (`erdos142-opus-computation/src/inductive.py:160`, its `verify_rerun` copy, `lab/analysis.py:183`); 93 `open()` without `encoding` in 35 files and 74 `read_text`/`write_text` in 32 files (CD-16); 442 `assert` in 77 files, 208 of them in verifier-named files (CD-18); 0 bare `except`, 0 mutable defaults, 0 `eval`/`exec`, 0 `shell=True` |
| C/C++ (48 files, `-fsyntax-only -Wall -Wextra`, C++20/gnu11, OpenMP) | 44 compile; 4 need external headers (`state.h` x2, `quantum_annealing.h`, `graph.hpp` supplied at run time); 9 files warn, all unused variables or parameters (CD-40) |
| Rust (5 files, `rustc -O -W warnings`, clippy) | 0 errors; 2 rustc warnings (dead field `h_iters`); 27 clippy style lints, no correctness lints; no `Cargo.toml`, no CI build (CD-26) |
| Shell (10 files) | `bash -n` clean; 4 without `set -e/-u` and 7 not executable (CD-33); `lean-core/run.sh:9` false "stale" outside git (CD-32) |
| PowerShell | `scripts/Audit-Repo.ps1` parses with 0 errors; no `Set-StrictMode`; twin of `audit-repo.sh` (two copies of the 90-check audit) |
| JavaScript | inline only; `node --check` passes; CDN scripts without integrity hashes, mermaid at floating `@11` (CD-31) |
| Workflow files | every path named in the five workflows exists in the snapshot (108 references); actions are pinned by mutable tag, `actions/checkout@v7` exists; workflow-wide write permissions (CD-30); first red step hides the later ones (CD-29) |
| Snapshot hazard | `git archive | tar` on Windows turned the folder `Erdős 142 Opus research dossier` into mojibake; a stray untracked tree `research_notes/Erdős 142 ...` with a literal backslash-u exists in the work tree (CD-38) |

## 3. Correctness review (read in full unless stated)

### 3.1 `rk_exact.c` (exact solver)

Checked and sound: (a) the decision for n uses T = r(n-1)+1 and forces positions 0 and n-1, which is valid because a set avoiding one endpoint lies in an interval of length n-1; (b) the subadditivity shortcut r(a)+r(n-a) < T is correct; (c) the suffix bound `ymax = n-1-lmin[E]` and the free-scan bound (`i + rr[n-z] < need`) are upper bounds on what fits after y; (d) reflection symmetry |A cap L| >= |A cap R| is applied as "the first needL chosen elements lie in L" and the extra cap `hl-1-lmin[needL-c-1]` is valid; (e) for k=3 the forbidden positions 2y-s come from a reversed bitset shifted by 2y-255 (verified index algebra), and the forced end n-1 is covered by forbidding (s+n-1)/2 at the time s is chosen; for k>3 a progression ending at n-1 is detected when its second-to-last term is chosen, and every other progression is blocked when its (k-1)-th term is chosen; (f) every SAT witness is rechecked by `is_kfree` (all pairs, positive difference). Differential evidence: no mismatch against OEIS A003002/3/4 over the ranges in section 1.3. Defects: threads=0 crash, no input validation, silent truncation (CD-03, CD-04), a weaker-than-necessary symmetry bound for k=3 (CD-05, speed only), shared mutable `volatile int` flags instead of atomics (benign in practice, not strictly defined behaviour).

### 3.2 `finite_range.py` and its certificate check

`build_graph` encodes the last (k-1)·max(steps) bits with the newest bit as bit 0; the forbidden mask for step d sets bits jd-1 (j=1..k-1), which is exactly "k-1 earlier terms at distances d..(k-1)d"; every reachable state is read from the zero state, and the graph is strongly connected (appending zeros returns to state 0), which is what makes the normalised-vector repeat in `find_density` terminate and equal the maximum cycle mean. `best_incoming` assumes at most two predecessors, true for this shift structure. `get_potential` is a longest-path relaxation with the empty walk as floor and converges within |V|+1 rounds when the ratio equals the maximum cycle mean. `tight_cycle` strips vertices without tight successor and walks until repeat, giving a zero-weight cycle. `first_progression` is complete because a nonempty periodic word has a progression of step equal to its period. `check()` is a genuine second implementation: it rebuilds the graph from strings, recomputes the potential and verifies every edge inequality h[v] >= h[u] + q·b - p (which alone proves the upper bound), plus the witness. It does not trust the generator. Defects: the `steps`/`cutoff` mismatch (CD-13, failing input given), unbounded memory in `find_density` (CD-15), speed (CD-14).

### 3.3 Prefix certificates (`check.cpp`, `layers39.cpp`, `prefix_check.cpp`, `beta_ladder/verify.py`)

The permission test (`permits`) is correct: for a new site at gap g from the newest site, an occupied midpoint of age a gives step a+g, and its earlier endpoint has age 2a+g; ages above d-g cannot matter, and a 128-bit history of 2d bits suffices (d up to 52 uses 104 bits; shifts stay below 128). `check_transition_coordinates` validates `permits` against the coordinate formula for every pair of sites, which covers every rejection. The positive-prefix argument in `beta_ladder/verify.py` is sound (take the last minimum prefix; the suffix is a positive word, and AP-freeness is hereditary). Independent agreement: `check.cpp` and `prefix_check.cpp` give the same maximum surplus for D=28 (136) and D=36 (182). Defects: LIMIT exits 0 (CD-21), the witness is not tied to p/q (CD-22), "independent" sweep reuses `permits` (CD-23), single-instance `layers39` (CD-24), CRLF on Windows.

### 3.4 `verify_sa_round2_certs.py` (Sherali-Adams dual checker)

Sound and does not trust the generator: it expands every tagged inequality from scratch with exact integers (multilinear product, x²=x), requires positive integer weights, bounds the residual with 0 <= y_S <= 1 and y_T = 0 only on genuine 3-APs, and compares the recomputed numerators with the recorded ones. The computed quantity is a valid upper bound for every 3-AP-free set because each used inequality is valid for 0/1 indicators. No defect found.

### 3.5 Other readings

`lab/dedupe.py`: text normalisation bug (CD-07), recursion (CD-08), provenance loss (CD-09); fingerprints correctly include status, proof label, witness identity and conflict identity, so equal numbers with different constraint families do not merge (verified with four small cases). `lab/analysis.py`: cache trust and fixed dates (CD-19, CD-20). `lab/experiments_2026_11_30.py`: time-limited MILP reported as exact (CD-10). `apfree_count.c`: crash and undefined behaviour (CD-11). `delta_d2rb/run_checks.py` (this lane): `cyclic_kap_free_search` correctly treats repeated residues as integer progressions; import-time execution and finite-range comparison (CD-39). `plateau_gen.c`: window W=2D <= 62 bits so the EMPTY marker cannot collide with a window; predecessor lists are re-counted against the BFS edge count; no defect found.

Conventions checked across checkers: all use a positive step; cyclic checks use the periodic extension and include steps equal to or above the period; OEIS A304884 and our cyclic count differ at n=2 (documented in `run_checks.py`); intervals are 1-based in OEIS-facing code and 0-based in solvers, with the shift handled locally (`rk_exact.c` prints i+1).

## 4. Performance (measured, this machine, single run each)

| Program and instance | Measured | Where the time goes | Change and effect |
|---|---|---|---|
| `rk_exact dec 3 100`, one thread | 12.3 s, 125.7M nodes (10M nodes/s); 4 threads 4.4 s (2.8-3.4x) | bound-2 free scan, 256-bit shifts | odd-n symmetry fix (CD-05): 100.3M nodes, 9.4 s (-24%), values unchanged. `-O3`, `-march=native`: 11.4 s (-7%), not worth it. Next steps (not tried): stop the scan once i+rr cannot prune, incremental popcount of free sets, transposition table on (forbidden-set hash, position) for interval r-values |
| `apfree_count 90` | 114.8 s at `-O2`, 214.5 s at `-O0` | repeated suffix bound without symmetry or memo | 34x slower than `rk_exact` at the same n; retire |
| `mcode_rk.rk_milp` | n=40, k=3: 2.1 s; n=120 does not finish in 0.5 s | HiGHS branching | keep as oracle for n<=40 |
| `finite_range.py`, k=3 | D=8: 4,151 states 0.06 s; D=10: 20,944 states 0.7 s; D=11: 45,589 states 3.6 s; k=4 D=5: 12,903 states 0.7 s; k=5 D=4: 45,132 states 0.7 s; `check()` at D=11 2.4 s | 60% `find_density`, 37% `get_potential`, 12.1M Python calls | numpy predecessor arrays: D=11 density+potential 3.40 s to 0.28 s (12x), identical densities, potentials and iteration counts; D=12 (96,847 states) 2.1 s and D=13 (204,380 states, 6/19) 3.0 s in total |
| Prefix certificates | `check.cpp` D=28: 0.25 s, D=36: 0.16 s; `prefix_check.cpp` D=28: 0.17 s, D=36: 0.14 s; D=39: 16.5 s (90.8M states) against `layers39` 91.2 s | hash map of 128-bit histories | dominance pruning is the 5.5x; per-level bit-parallel stepping and a flat open-addressing table (the Neon `cyclic_and_prefix_d52.cpp` approach) would cut memory; `check.cpp` at D=39 with default limits stops at LIMIT after 3.3 s |
| Test suites | `lab/tests` 59 s; checklist tests 229.6 s | repository-wide scans in tests | fixture trees (CD-35) |

What would reach larger instances without weakening exactness: (1) k=3 D up to about 15 with numpy in seconds, beyond that only prefix/label closure, which already reaches D=52; (2) r_k beyond n=100 needs the same recursive interval bound plus a table of forced-end subproblems; the 254-bit limit becomes a template parameter (`W` words); (3) parallelism: `rk_exact` already splits the tree at depth D with dynamic scheduling; the prefix solvers would parallelise by level (frontier partition by hash), which is what `tail_logconcavity_*_omp.cpp` does for counting; (4) a compiled core with a Python wrapper: build `libe142` (C++17, extern "C") and call it through `ctypes`/`cffi`, so the Python layer holds certificates and checkers and the C++ layer holds only search.

## 5. Consolidation plan

### 5.1 Target: one small tested library

```
e142/                       (one package, standard library plus optional numpy)
  ap.py                     has_kap(S, k, steps=None), first_kap(...), cyclic_has_kap(word, k, steps), one oracle
  exact.py                  r_k(n) front end: compiled core (rk_exact) or SAT route; verified witnesses
  density/graph.py          window graph + potential + tight cycle (numpy; pure-Python oracle kept)
  density/prefix.py         front end for the compiled prefix/dominance core
  cert.py                   certificate schema, readers for every existing format, independent checkers
  dedupe.py                 current lab/dedupe.py (iterative Tarjan, fixed normaliser)
  cli.py                    e142 rk | beta | prefix | verify | dedupe | bench
core/                       C++17: rk_exact.cpp, prefix.cpp (shared bitset header), built by one CMake file
tests/                      unit, differential, metamorphic, negative controls, duplicate-hash test
bench/                      budgets from section 4 (fail the benchmark job on a 2x regression)
archive/                    receipts and the copies that were removed
```

### 5.2 Common certificate format (schema v1)

One JSON object per claim: `kind` (`rk_exact`, `beta_lower`, `beta_upper_potential`, `beta_upper_prefix`, `sa_dual`, `drat`), `k`, `D` or `N`, `claim` (exact rational or integer), `label` (the nine project labels), `witness` (set, periodic word or proof file), `proof` (the data a checker needs: potential array hash, label-closure counts and maximum surplus, dual weights, proof hash), `input_sha256`, `tool` (name, version, commit), `checker` (name, version), `created_by_seat`. A loader adapts the present formats (`certificates.json`, `ladder.json`, `sa_round2_cert_*.json`, prefix TSV receipts) read-only, so nothing has to be regenerated to be included.

### 5.3 Migration order (no seat's result is lost)

1. Freeze: write `archive/RECEIPTS.csv` (path, SHA-256, replay command, expected output hash) for every file that will move; the run produces the replay command table from `reconciled/CODE_inventory.csv`. Nothing is deleted before its receipt replays.
2. Remove the 21 exact-duplicate groups (keep canonical paths, receipts for the copies). Add the duplicate-hash test.
3. Add `e142/ap.py` and the differential tests (brute force against the 14 local definitions on all subsets of [n] for n<=14, k=3..5; dilation, translation and reflection invariance; step 0 rejected).
4. Land the numpy density path behind the pure-Python oracle (CD-14, CD-13); keep `certificates.json` byte-identical.
5. Land the prefix core (`prefix_check.cpp` semantics, fixed exit codes, witness tied to p/q); replay D=28..52, k=4 D=11..25 and k=5 certificates; retire `layers39` once the CI replay matches.
6. Land `rk_exact` as `core/` with validated arguments; add a SAT/DRAT route as second solver for the full range; replay OEIS tables k=3..6.
7. Convert verifiers from `assert` to explicit failure (CD-18) and run them under `python -O` with a corrupted input.
8. Restructure CI: one job per certificate family, `if: always()`, least-privilege permissions, Rust job, lint job in report-only mode (CD-28, CD-29, CD-30, CD-26).
9. Archive the 41 one-shot scripts and the 54 triaged orphans, wiring each result to a replay row (CD-25, CD-27, CD-37).
10. Fix the manifest policy (CD-01) and the encoding issues (CD-16).

Seat-specific keeps: Neon's Rust solver stays as an independent implementation but gets a Cargo workspace and a differential test; Grok's SAT/DRAT replay stays as the proof-carrying route; Astra's `check.cpp` stays as the independent prefix check; the Claude-lane `plateau_d19` pipeline moves into the nightly job.

### 5.4 Acceptance tests for the plan

All current certificate files load; every number in `AGENTS.md` "Current frontier" has a replay row; `python -O` run of each verifier on a corrupted input exits non-zero; exact-duplicate test passes; benchmark budgets: `rk_exact` k=3 n<=100 under 6 s on four threads, `finite_range` numpy D=13 under 5 s, D=39 prefix certificate under 30 s.

## 6. Limits of this audit

- The lab verification steps not listed in section 0, all Lean files, the paper builders and the Moonlab-linked programs were not run. Points marked "read only" (CD-09, the last two points of CD-11, CD-41) rest on reading, not execution.
- Measurements are single runs on a shared machine; relative numbers (12x, 5.5x, 34x, -24%) are more trustworthy than absolute seconds.
- `d7aab8a` (later head) was consulted only for the manifest digests in CD-01.

## 7. Top findings for the planner

1. The whole-tree manifest is stale by construction under push-to-main (CD-01); the only failing test in 146 comes from it.
2. Four-term and cutoff-52 generators, the Rust plateau solver and the independent D=19..26 replay are not replayed by any workflow (CD-25, CD-26, CD-27); the CI lab job stops at its first red step (CD-29).
3. Verifiers rely on `assert` (CD-18) and a LIMIT result exits 0 (CD-21): a checker that can be disabled or that reports success on a non-proof is the main trust risk.
4. Large measured gains are cheap: numpy density (12x), dominance prefix solver (5.5x over `layers39`), symmetry fix in `rk_exact` (-24%).
5. About 5,800 duplicated lines and 79 orphans can go to an archive with receipts, which is the safest first migration step.
