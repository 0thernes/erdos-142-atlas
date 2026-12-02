AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, Lean auditor of the Mathlib-free projects), 2026-12-01 11:37 PT.

# 30. Audit of the Mathlib-free Lean in the repository (core of the Lean lane)

**Commit audited:** `c2aa10bf7735549c4288f9a298005f264be1a764` (HEAD when this pass started; exported with `git archive` into a private snapshot, nothing was built in the working tree). The repository head moved to `fb4c61df10fec974eada50f6298da4b9dd494da7` while the pass ran. Between the two commits only three Lean files changed or appeared (`grok-dossier/lean-core/GrokWitness.lean`, `grok-dossier/lean-ci/proofs/GrokChallenges.lean`, `grok-dossier/lean-ci/proofs/GrokU.lean`) plus two shell scripts; nothing under `lean/`, `neon4-dossier/lean/` or `lab/` changed. `GrokWitness.lean` is Mathlib-free and was compiled separately from the newer commit (section 3); the other two import Mathlib and are out of scope.

**Toolchain:** Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, x86_64-w64-windows-gnu), Lake 5.0.0, the pinned `leanprover/lean4:v4.35.0` from `lean/lean-toolchain` and `neon4-dossier/lean/lean-toolchain`. Offline, no Mathlib, no package downloads. The Mathlib environment and the receipts in the replay folder were **not used**: every file below is core-only (imports `Std`, `Lean` or nothing).

## 0. Headline

1. **`lean/Erdos142Patched.lean` is vacuous in the sense that matters.** Its grammar `Formula` is exactly the substitution basis {x+y, x∸y, x·y, ⌊x/y⌋, x^y} with constants and one variable, with the same junk-value conventions as Lean's `Nat`. By Mazzanti's theorem (2002, restated in arXiv:2505.23787v5) that closure is the set of Kalmár elementary functions, and `N ↦ r_k(N)` is elementary for each fixed `k`. So for every `k` there is a `g : Formula` with `g.eval N = r k N` for all `N`, and `erdos_142_patched` (the file's only `sorry`, line 158) is a true statement waiting for a large formalisation, not an open problem. The hypothesis `3 ≤ k` is unused. This confirms note 97 independently (section 4). The Neon file `PatchedGrammarRefutation.lean` does **not** address this point; it refutes a sentence ("truncation is harmless") that was already removed from the Lean file at commit `dbbdb35`.
2. **Everything else builds and the axiom reports match.** `lake build` in `lean/` (29 jobs, cold, 70.8 s) and `lake build --wfail` in `neon4-dossier/lean/` (13 jobs, 11.9 s) succeed; the only warning is the `sorry` above; `leanchecker` accepts 13 `lean/` modules and the Neon root; the CI axiom diff (`lean/VerifyAxioms.lean` against `lab/out/lean_axioms.log`) is empty; the Neon negative tamper test fails as required. No file uses `native_decide`, `Lean.ofReduceBool`, `axiom` or `unsafe` in code. 
3. **The cutoff headlines are conditional in Lean.** `Period78.exact_of_closed`, `Cutoff22Induction.density_of_closed`, `Cutoff23Plateau.exact_of_upper`, `CyclicDensity.sharp_over_all_periods`, `FiveTermCutoffs.cutoff7_interval` and `Cutoff28.cutoff28_interval` all take the finite upper certificate as a hypothesis, and no Lean term discharges it. The discharge is by the native executables `replay_blocks` / `cutoff22_replay` (Lean-compiled code, trusted like `native_decide`, not kernel-checked). I rebuilt and ran them: `replay_blocks` printed `VERIFIED` for cutoffs 22 (p/q = 16/39, max 236) and 23, 24, 25, 26 (11/27, max 166), with the same counts as the deposited JSON (section 3.4).
4. **Two Neon claims are stronger than their Lean statements** (`SoSBarrier.lean`, `TranscriptUnstudiedAudits.lean`) and eleven Neon theorems use `Classical.choice` although file headers say "zero Classical.choice" (section 6, L-09 to L-11).
5. **Reuse:** about a third of the core-only Lean is duplicated across lanes (three definitions of `r`, five definitions of the bounded-step admissibility predicate, four of cyclic freeness, three of ratio-one, three copies of the periodic-witness proof). A unified library of roughly ten modules would replace them (section 8).

## 1. Method and limits

* Every `*.lean` file tracked at the commit was listed (76). Imports were read; a file was in scope if neither it nor anything it imports needs Mathlib (see 1.1).
* Every in-scope file was read. The exact text of every `def`, `abbrev`, `structure`, `inductive`, `instance`, `theorem` and `lemma` header (definitions with their body, theorems up to `:=`, private ones included) was extracted by a script and is in **Appendix B**, with line numbers. 722 declarations. Proof bodies are not reproduced.
* Builds and checks were run in `…/campaign/snap_lean` (the exported snapshot). Raw output is in **Appendix A**; absolute paths were replaced by snapshot-relative ones.
* Resource use: about 28 minutes of mostly single-threaded wall time, at most a few hundred MB; the native replays are the bulk (five runs of 148 to 194 s). About 10.5 GB of physical memory was free at the start; no Mathlib process was started.
* Labels: `verified` = I ran it; `derived` = my argument from cited material; `paper-only` = depends on a published theorem I did not machine-check; `unverified` = not checked.

### 1.1 Files in and out of scope

In scope (core-only, 48 files and 7,261 lines at the snapshot commit, plus `GrokWitness.lean` from the newer commit; counted by script, comments included): all 12 files in `lean/`; `lab/CutoffDoubling.lean`; `lab/atlas_review_20261130/{CutoffDensity,CyclicDensity,FiveTermCutoffs,StrictPrefix28}.lean`; `lab/astra_heisenberg/{FiveTerm,FiveTermIncrements,CosetRelaxation,CosetCounterexample}.lean`; `lab/comb042_replay/{ReturnCone,WalkRankings}.lean`; `lab/sparse_formal/{LocalWindows,OneThreeDensity}.lean`; `lab/witness211/Witness211.lean`; `lab/cutoff22-future/{BlockInduction,Compression,ReplayBlocks}.lean`; `lab/cutoff22-23-55/Cutoff22Replay.lean`; `lab/cutoff22-lower/Period78.lean`; `grok-dossier/lean-core/{GrokFinite,TamperMustFail}.lean` (and `GrokWitness.lean`, newer commit); `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean`; the 14 files of `neon4-dossier/lean/`; and `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean` (whose whole body is a block comment, see L-13).

Out of scope because they import Mathlib directly or through a local import: `docs/research/HistoricalFindings.lean`, `erdos142-opus-computation/lean_drafts/**` (6 files), `grok-dossier/lean-ci/proofs/*.lean` (7 files), `lab/astra_heisenberg/OddCoordinates.lean`, `lab/sparse_formal/FormulaAudit.lean`, `opus-dossier/lean/*.lean` (4), `opus-dossier/sources/*.lean` (5, vendored upstream text). Not elaborated by me.

## 2. Findings register (Lean audit)

Class vocabulary as in the repository rules. "Fix" is what the improvement wave should do.

| ID | Class | Where | What is wrong | Fix | Label |
|---|---|---|---|---|---|
| L-01 | error | `lean/Erdos142Patched.lean:158` `erdos_142_patched`, `:163` `erdos_142_patched_three`; `lean/README.md` table row; header lines 14-15 ("The single `sorry` is the open problem itself") and docstring lines 154-157 | The statement is satisfiable by a term in its own grammar (Mazzanti basis). The `sorry` is not "the general open formula conjecture". The file's stated purpose F02 (block `answer := r`) fails. | Rename the module and the claim ("grammar-formula statement, true but unformalised"); stop calling it open; replace the open-problem statement by a form that has no universal grammar (defect-limit existence, section 4.5). Keep the file as the vacuity exhibit. | derived (from paper-only Mazzanti) |
| L-02 | issue | `Erdos142Patched.lean:158` hypothesis `hk : 3 ≤ k`; unused declarations `candLogPow` (146), `class_nonempty` (149), `r_three_one` (58) | The statement is provable for every `k` (for `k ≤ 2`, `r k N` is `0` or `1` eventually, a constant term), so F01 "missing `3 ≤ k`" changes nothing here. Three declarations are referenced nowhere. | State the hypothesis only where it does work; delete or use the three. | derived |
| L-03 | issue | `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean` | Targets a sentence that no longer exists. `git show 0bdf2c9:lean/Erdos142Patched.lean` line 101 says "truncation is harmless for asymptotics"; commit `dbbdb35` replaced it by the current docstring (lines 133-134, "Rounding inside an exponent can affect a ratio-one assertion"). The header's line references (65-67, 101) point at the old file (current `RelOne` is at 77-79). `PatchedRelOne` is a hand copy of `RelOne`. The theorem proves `¬ RelOne id (2^Nat.log2)`, which says nothing about whether the grammar is universal. Title says "FORMAL RED-TEAM REFUTATION". | Re-title as "historical correction", cite commit `0bdf2c9`, import `Erdos142Patched.RelOne` instead of copying it, or move to the unified library as a worked example of rounding sensitivity. | verified |
| L-04 | gap | `Period78.exact_of_closed` / `exact_of_upper`, `Cutoff22Induction.density_of_closed`, `Cutoff23Plateau.exact_of_upper`, `CyclicDensity.sharp_over_all_periods`, `FiveTermCutoffs.cutoff7_interval`/`cutoff25_interval`, `Cutoff28.cutoff28_interval(_from_finite)` | The upper halves of the cutoff 22, 23-26, 12/13, 7, 25, 28 values are implications from finite certificates that are never instantiated in Lean. The bridge from the executable's output to the `Block`/`Closed` hypotheses is left explicit by the authors (BlockInduction docstring). Prose in AGENTS.md ("give β₄(22) = 16/39") reads as unconditional. | Label these rows `computer-assisted`, never `proof-checked`; add a Lean-verified checker (`checkBlock = true → Block …`) so the only trusted piece is the compiler; or reduce the state space (cutoff 26: 291 checkpoints, 687 million visits) and test a kernel reflection run. | verified (replays ran) |
| L-05 | concern | `lean/FiniteFrontier.lean` `period28_fails_28`, `period52_fails_52`, `period28_density`, `period52_density` | `cyclicFreeUpTo p w = false` at step `p` holds for **every** word with a one: at `d = p` all three indices coincide. The theorems carry no information beyond "the period is `p`". `period28_density : 8*7 = 2*28` is arithmetic. Nothing connects `cyclicFreeUpTo` to `CutoffDensity.Admissible`/`IsDensity`, so "density 2/7 through cutoff 27" and "3/13 through 51" are not stated in the density language. | Replace by `Admissible 3 27 (periodicWord S 28 n)` for all `n` (the `Cutoff23Plateau.admissible` pattern) and `IsDensity` lower-bound lemmas; delete the two trivial `fails` theorems or label them as "period bound". | verified |
| L-06 | gap | `Erdos142Patched.r` (classical), `Erdos142Finite.r` (`FiniteFrontier.lean:65`), `GrokFinite.rk` (`GrokFinite.lean:30`) | Three definitions of the same function, no equality theorem. The 70 small-value theorems of `GrokFinite` and the four of `FiniteFrontier` are about bit-mask functions, not about the `r` whose maximum property is proved in `IntervalMaximum`. | Prove `Erdos142Finite.r k N = Erdos142Patched.r k N` once (bit-mask list ↔ `IntervalAdmissible`), then restate the tables on the canonical `r`. | verified |
| L-07 | concern | `.github/workflows/ci.yml` job `lean-neon4` (line 208) | `lake build` in `lean/` has no `--wfail`, so a stray `sorry` in any module other than `Erdos142Patched` only prints a warning; the axiom diff covers 23 declarations; the job is `continue-on-error: true`; `leanchecker` accepts `sorryAx`. The job name says "neon4-dossier" but it checks all of `lean/` and many `lab/` files. | Move the `sorry` into its own module, build the rest with `--wfail`, parse every `#print axioms` line in the build log against an allow-list (as `scripts/verify_frontier_lean.py` does for nine files), rename the job. | verified (read) |
| L-08 | issue | `lean/lakefile.toml`, `lean/README.md` | `lean/` is not self-contained: five libraries (`CutoffDensity`, `BlockInduction`, `Compression`, `Witness211`, `Period78`) use `srcDir = "../lab/…"`, and `CutoffWindow`, `GapHistory` import `CutoffDensity` from `lab/`. The README lists 4 of the 12 files, omits `CutoffWindow`, `SaturationEndpoints`, `CertificateGap`, `Cutoff22Induction`, `Cutoff23Plateau`, `GapHistory`, `Debug`, repeats "one sorry marks the general open formula conjecture" (L-01), and does not mention the `lab/` dependency. `defaultTargets` omits `CutoffDensity` and `Erdos142Patched` (built as dependencies). | Move the five `lab/` sources into `lean/`, regenerate the README table from `lakefile.toml`, add a warning-as-error option. | verified |
| L-09 | concern | `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean` `sos2_sa2_blindness_barrier`, `sa2_full_four_sevenths_barrier` | The prose (file header, docstrings) claims a degree-2 SoS + Sherali-Adams relaxation for the 3-AP hypergraph on N points has value ≥ N/2 (resp. 4N/7) against `r_3(N) = o(N)`. The Lean statements say: nine integer inequalities in `(e1, ex, ey)` hold at (4,2,1) (resp. (7,4,2)); the quadratic form `4v0² + 4v0·Σv + (Σv)² + Σv²` is non-negative for all `v0 : Int`, `vs : List Int`; a list sum equals `2N`. `N`, the hypergraph, the relaxation, `r_3` and the objective do not appear. "Strict three-tier separation" needs upper bounds on the relaxation values, not feasible points. The arithmetic is correct (I checked the Schur-complement reading), but it is a sanity check of numbers, not the barrier. | Define the relaxation (moment matrix indexed by `Fin N`, constraints from all triples) and prove feasibility of the uniform point for every `N`, or rename to `uniform_point_inequalities`. | derived |
| L-10 | concern | `TranscriptUnstudiedAudits.lean` header, Objects #15, #18, #20, #21, #25 | The header says the theorems "refute" conjectures or prove `= o(N)` bounds. The Lean proves only the elementary steps: no odd-popcount triple satisfies `a ^^^ c = 2*b`; parity projections of a step-≥2-free set are 3-AP-free; constant-Ω fibres are 3-AP-free; a bounded-gap list satisfies `N ≤ prev + τ(|L|+1)`. The `o(N)`, "refuting Behrend" and "refuting τ = O(log N)" parts rest on Roth-type bounds that are not in Lean. Object #20 (a permutation of `[0,N)` with no monotone 3-term AP) is the classical parity-splitting construction; prior art for this fact is expected in the literature on permutations avoiding monotone arithmetic progressions (priority and citation `unverified`). | Split each docstring into "Lean proves" and "prose adds"; add prior-art rows per the novelty rule; do not use "refute" for implications that need Roth. | derived / unverified |
| L-11 | error | `neon4-dossier/lean/VerifyAxioms.lean` header; headers of `Core.lean`, `Saturation.lean`, `ExactWitnesses.lean`, `FormalAudit.lean` | Headers say "zero `Classical.choice`" / "target ZERO Classical.choice". The log shows 11 of the 39 audited theorems list `Classical.choice`: `validSubset_lipschitz_one`, `saturation_quadratic_bound`, `saturation_16_ge_4`, `exact_s3_16_eq_4`, `base4SatAt_isMaximal`, `base4Bridge_isMaximal`, `opposite_erdos_142_pow4_exact`, `opposite_erdos_142_theta_sqrt_all_N`, `saturation4_quadratic_lower_bound`, `base5Sat4_isMaximal`, `opposite_erdos_142_k4_pow5_sandwich`. (`Base4Saturation.lean` states the standard three axioms correctly.) The standard three axioms are harmless; the headers are wrong. | Correct the headers; make the audit script fail on anything outside an explicit allow-list instead of printing. | verified |
| L-12 | issue | see section 8.2 | Duplicate definitions with no bridging lemma (admissibility, cyclic freeness, ratio-one, maximal-AP-free, valid subset, history/advance/legal). | Unified library. | verified |
| L-13 | issue | `lean/Debug.lean`; `neon4-dossier/upstream-proposal/FormalConjectures142Patch.lean`; `Erdos142Patched.lean:162` | `Debug.lean` is a scratch file with `#eval`s outside the lakefile. The upstream patch file is one block comment (from line 18 to the last line): nothing in it is elaborated, its four `sorry`s and `@[category research open]` attributes are text, and it needs `FormalConjecturesUtil` (not available offline). The `erdos_142_patched_three` docstring cites "SciNet's acceptance rule", defined nowhere; `CertificateGap` docstrings use unexplained labels `GR210`, `GR205`, `NW6B2`. | Delete `Debug.lean`; compile the patch in the Mathlib lane or label it a text proposal; replace internal labels by register IDs. | verified |
| L-14 | gap | AGENTS.md "Current frontier" rows | No Lean exists for: `β₃(D)` for D = 1..16; `β₃(D) = 8/27` for 19 ≤ D ≤ 26 (the period-27 word); `β₃(D) = 56/177` (D = 12) and its period-177 word; the `13 f_39(n) ≤ 3n + 85` bound and the density statements for the period-28 and period-52 words (L-05); `r_3(212) ∈ {43,44}`, `r_4(142) = 58`, `r_5(115) = 67`, `r_6(147) = 95` (`GrokFinite` stops at N = 12; `Witness211` gives only `43 ≤ r_3(211)`); `β₄(7) = β₄(8) = 6/11`, `β₅(6) = 11/17`. | One `ModularWitness` lemma (section 8.1) discharges every lower bound in the list from a residue list; upper bounds need the checker of L-04. | verified |
| L-15 | blindspot | whole core-only Lean | The asymptotic problem itself has no core-Lean content: there is no formal Behrend/Elkin/EHPS-type lower bound `r_3(N) ≥ N exp(-C√log N)` and no Roth-type upper bound. All core-only theorems are finite, cutoff-model, or opposite-regime (saturation). | Formalise Behrend's sphere construction for 3-APs in core Lean (pigeonhole on norms, digit embedding with carry-free base `2d+1`; `Neon4Erdos142.Core.carryFree_product_valid` and `carryFreeList` are close to the needed lemma) with an explicit constant. | derived |
| L-16 | hole | `lean/` | No negative tamper test (the Neon, Grok and Opus lanes have one). I ran an ad-hoc one: `decide` rejects `r 4 7 = 6`, `cyclicFreeUpTo 28 period28 = true` and `cyclicFreeUpTo 52 period52 = true` (Appendix A.7). | Add `lean/NegativeTamper.lean` (must fail) and a CI step that asserts the failure text, as `grok-dossier/lean-core/run.sh` does. | verified |
| L-17 | issue | `grok-dossier/lean-core/GrokFinite.lean` (180 s), `lab/astra_heisenberg/FiveTermIncrements.lean` (98 s), `lab/comb042_replay/WalkRankings.lean` (88 s), `lab/astra_heisenberg/FiveTerm.lean` (54 s) | Slow `decide +kernel` runs: `rk k N` enumerates `2^N` masks with nested `List.range` scans; 62 of them in one file. CI works around it by sharding. | Replace by the recurrence-with-witness style of `IntervalMaximum` plus one verified DP (`r k (N+1) ∈ {r k N, r k N + 1}`), or by a bit-parallel check; keep the shards only as a fallback. | verified |
| L-18 | concern | `Period78.period78_capacity`, `Period78.maximizing_period_multiple`, `Period78.bracket` | `period78_capacity` takes `IsDensity 4 22 16 39` as a **hypothesis**, so its content is conditional on the unproved density; `maximizing_period_multiple : 39*w = 16*p → 39 ∣ p` is pure arithmetic whatever "maximizing" means; `bracket` uses the superseded 23/55 certificate. | Rename (`period_divisible_of_density_16_39`), state the hypotheses in the name, drop `bracket` or mark it historical. | verified |
| L-19 | error | `grok-dossier/lean-core/GrokFinite.lean`, docstring of `beta4_22_bracket` | Says "current interval [11/27, 23/55]"; the repository's current claim is 16/39 (conditional, L-04). The file is generated (`gen_finite.py`), so the fix belongs in the generator. | Regenerate from the register. | verified |
| L-20 | concern | `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean` `OAI_HasAP`, `FC_HasNontrivialAP` | Described as "exact faithful mirror" of `OAI.Erdos3.HasAP` and `FormalConjectures.Set.IsAPOfLengthFree`; both upstream definitions are hand-copied. `OAI.Combinatorics.Progressions.Model` (where `HasAP` lives) is not vendored in `opus-dossier/sources/`, so the mirror cannot be compared from the repository. | Vendor the two upstream definitions (as text) and compare by script; or prove the equivalence in the Mathlib lane. | unverified |
| L-21 | issue | `Cutoff22Induction.lean` (22, 66), `Compression.lean` (44, 22, 16, 39, 236), `GapHistory.lean` (D general), `CertificateGap.lean` (22) | Parameters are hard-coded in four modules while `GapHistory` is general in `D`. `Cutoff22Induction.Legal h g` and `GapHistory.permits D g h` are the same predicate at `D = 22`; `advance` differs only by the age-66 truncation. | Parametrise `Cutoff22Induction` by `(k, D)` and derive the 66 = 3D bound from `GapHistory.one_less_age_insufficient` (it proves 3D−1 ages are not enough). | verified |
| L-22 | concern | `lean-neon4` CI job naming and policy | Repository rule 5 makes CI informational; combined with L-07 a red Lean job is invisible. | Publish the job result as a status page entry (or a failing issue-opener) instead of blocking merges. | verified (read) |

## 3. What I built and ran

### 3.1 `lean/` (Lean 4.35.0, cold snapshot)

`lake build` from `lean/` in the snapshot: **29 jobs, 70.8 s wall time, exit 0**, one warning (`Erdos142Patched.lean:158:8: declaration uses sorry`). Full output: Appendix A.1. The log contains 107 `#print axioms` result lines from the modules themselves; none lists `sorryAx`, `Lean.ofReduceBool` or any non-standard axiom (the `sorry` is only in the last two theorems of `Erdos142Patched`, see A.2).

CI-equivalent checks (A.2 to A.4):

* `lake env lean -DwarningAsError=true VerifyAxioms.lean` exit 0 in 3.1 s; output diffed against `lab/out/lean_axioms.log`: `FC: no differences encountered`. The two `erdos_142_patched*` theorems list `sorryAx` exactly as the log records.
* `lake env lean -DwarningAsError=true Erdos142Patched.lean`: exit 1, `error: declaration uses sorry` (as intended; CI does not run this command on that file).
* `lake env lean VerifyFiniteAxioms.lean`: ten theorems, all `[propext]` or no axioms.
* `lake env leanchecker <module>` (the kernel replays): `IntervalMaximum` 10.6 s, `CutoffWindow` 10.9 s, `SaturationEndpoints` 9.8 s, `CertificateGap` 19.9 s, `Cutoff22Induction` 10.6 s, `Witness211` 16.9 s, `Compression` 11.6 s, `Cutoff23Plateau` 12.6 s, `BlockInduction` 10.8 s, `Period78` 21.5 s, `GapHistory` 11.6 s, `FiniteFrontier` 16.4 s, `Erdos142Patched` 10.0 s. All exit 0, no output.

### 3.2 `neon4-dossier/lean/`

* `lake build --wfail`: 13 jobs, **11.9 s**, exit 0, no warnings (A.5). The CI command is the same.
* `lake env lean VerifyAxioms.lean`: 39 `#print axioms` lines, 2.0 s (A.5): 28 list `[propext, Quot.sound]` or fewer; 11 list `Classical.choice` (L-11). None lists `sorryAx`, `ofReduceBool` or a custom axiom.
* `lake env lean NegativeTamperTest.lean`: exit 1 with `Tactic decide proved that the proposition … checkSatCertBool 17 satWitness16 cert16 = true is false` (A.5). The tamper test fails for the intended reason.
* `lake env leanchecker Neon4Erdos142`: exit 0, 12.9 s, no output.

### 3.3 `lab/`, `grok-dossier/` single files (core-only, each compiled with `lean -DwarningAsError=true -o`, dependencies in dependency order)

| File | exit | wall s | axioms printed |
|---|---|---|---|
| `lab/CutoffDoubling.lean` | 0 | 1.6 | propext, Quot.sound |
| `lab/atlas_review_20261130/StrictPrefix28.lean` | 0 | 4.3 | standard three |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` | 0 | 11.4 | standard three |
| `lab/atlas_review_20261130/CyclicDensity.lean` | 0 | 2.2 | propext, Quot.sound |
| `lab/astra_heisenberg/FiveTerm.lean` | 0 | 54.4 | propext; `heisenberg_upper`, `heisenberg_maximum` add Classical.choice, Quot.sound |
| `lab/astra_heisenberg/CosetCounterexample.lean` | 0 | 33.2 | propext; `heisenberg_counterexample`, `order_four_cosets`, `heisenberg_four_counterexample` add Classical.choice, Quot.sound |
| `lab/astra_heisenberg/CosetRelaxation.lean` | 0 | 3.6 | propext, Quot.sound |
| `lab/astra_heisenberg/FiveTermIncrements.lean` | 0 | 98.5 | propext or none; `mem_supports`, `support_count`, `supports_nodup`, `support_multiplicity`, `commutator_range` add Classical.choice, Quot.sound |
| `lab/comb042_replay/ReturnCone.lean` | 0 | 2.1 | standard three |
| `lab/comb042_replay/WalkRankings.lean` | 0 | 88.0 | standard three |
| `lab/sparse_formal/LocalWindows.lean` | 0 | 3.5 | propext |
| `lab/sparse_formal/OneThreeDensity.lean` | 0 | 4.8 | standard three |
| `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` | 0 | 2.7 | propext, Quot.sound |
| `grok-dossier/lean-core/GrokFinite.lean` (monolithic) | 0 | 179.5 | none printed (no `#print axioms`; every theorem is `decide +kernel`) |
| `grok-dossier/lean-core/TamperMustFail.lean` | 1 (required) | 3.0 | `error: (kernel) application type mismatch … decide (GrokFinite.rk 3 9 = 6) = true` |
| `lean/Debug.lean` | 0 | 1.7 | prints `5, 5, false, false, 5, 56` (#eval) |
| `grok-dossier/lean-core/GrokWitness.lean` (newer commit `fb4c61d`, imports `GrokFinite`) | 0 | 5.5 | none printed |

Per-file logs are in Appendix A.6. The `lean/` modules are in 3.1; the `lab/` libraries that `lean/` builds (`CutoffDensity`, `Witness211`, `BlockInduction`, `Compression`, `Period78`) were compiled by that `lake build`.

### 3.4 Native certificate replays (trusted-code part of the cutoff results)

Built `cutoff22_replay` and `replay_blocks` with `lake build cutoff22_replay replay_blocks` (7 jobs, 8.1 s). Decompressed the deposited `.ap4.xz` files in Python (`-I`), checked their SHA-256 against `lab/cutoff22-future/replay.py` / `lab/cutoff23-26/certificates.json` (all matched), and ran:

| certificate | output of `replay_blocks` | wall s |
|---|---|---|
| `cutoff22.ap4` | `VERIFIED D=22 p=16 q=39 max=236 checkpoints=1130075 checked=811806470 leaves=1654840` | 157.6 |
| `cutoff23.ap4` | `VERIFIED D=23 p=11 q=27 max=166 checkpoints=154591 checked=1072566147 leaves=187904` | 194.5 |
| `cutoff24.ap4` | `VERIFIED D=24 p=11 q=27 max=166 checkpoints=12079 checked=783566363 leaves=14428` | 155.9 |
| `cutoff25.ap4` | `VERIFIED D=25 p=11 q=27 max=166 checkpoints=1986 checked=702973950 leaves=2123` | 154.4 |
| `cutoff26.ap4` | `VERIFIED D=26 p=11 q=27 max=166 checkpoints=291 checked=687207046 leaves=384` | 148.1 |

The counts equal the strings in `lab/cutoff22-future/LEAN-REPLAY.md` and `lab/cutoff23-26/certificates.json`. The controls pass: `check_lean_replay.py` ("Passed 18 native Lean controls.") for `cutoff22_replay`, and the eight malformed-certificate rejections of `replay.py` for `replay_blocks`. I did **not** run `cutoff22_replay` on the 1.9 GB 23/55 dump (not in the repository; only its JSON receipt `lab/cutoff22-23-55/lean-replay.json` is), nor the C++ verifiers (`verify.cpp`, `checkpoint.cpp`); the Python wrappers were not run end to end. Note: `Cutoff23Plateau.exact_of_upper` needs only the cutoff-23 certificate (`affine` derives 24-26); the three other certificates are redundant cross-checks for the Lean theorem.

## 4. Settling the vacuity of `lean/Erdos142Patched.lean`

### 4.1 The statement

Lines 123-143 define `Formula` with constructors `var`, `const : Nat → _`, `add`, `sub`, `mul`, `div`, `pow`, `log`, evaluated in `Nat`: `sub` is truncated, `div` is floor division with `x/0 = 0`, `pow` is `Nat.pow` (`0^0 = 1`), `log` is `Nat.log2`. Line 158: `∀ k ≥ 3, ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N)`, where `RelOne f g` says that for every `m ≥ 2`, eventually `(m-1) g ≤ m f ≤ (m+1) g`.

### 4.2 The argument (derived; two cited theorems are paper-only)

1. Mazzanti (Math. Logic Quarterly 48 (2002) 93-104), as restated in the introduction of arXiv:2505.23787v5 (Prunescu, Sauras-Altuzarra, Shunia): the closure under substitution of ⟨x+y, x∸y, xy, ⌊x/y⌋, x^y⟩ is the class ℰ of Kalmár elementary functions; the paper defines the closure to include constants and projections and fixes ⌊x/0⌋ := 0, 0^0 := 1, x∸y := max(x−y, 0). I fetched that page and read these conventions; I did **not** read Mazzanti's own paper (no access), so the theorem is `paper-only`. These are the conventions of Lean's `Nat`, and the constructors `var`, `const`, `add`, `sub`, `mul`, `div`, `pow` realise exactly that closure for unary functions (the `log` constructor is extra).
2. For fixed `k`, `N ↦ r k N` is in ℰ: code a subset of `[0,N)` as `m < 2^N`; "`m` has no `k`-term progression" is a bounded-quantifier predicate of `(k, N, m)`; ℰ is closed under bounded quantification, popcount and bounded maximisation; `2^N ∈ ℰ`. This is the standard argument and I did not formalise it (`derived`). IntervalMaximum's `r_is_interval_maximum` gives the semantic match between `Erdos142Patched.r` and this maximum.
3. Hence for every `k` there is `g : Formula` with `∀ N, g.eval N = r k N`; `relOne_refl`'s proof applies verbatim, so `erdos_142_patched k hk` holds, for every `k` (so `hk` is idle) and for the Θ-variant.

### 4.3 What the Neon refutation file does and does not show

`PatchedGrammarRefutation.lean` proves `¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)` (a factor-2 sawtooth at `N = 2^(k+1)−1`, `m = 4`). That is a correct 40-line Lean proof of a true statement, and it refutes the old docstring "truncation is harmless for asymptotics" (commit `0bdf2c9`, line 101). It does not bear on whether some other `g` realises `r k`. The two arguments are independent and both stand. Its docstring cites "lines 65-67" and "line 101" of a file that has since been rewritten (L-03).

### 4.4 Consequences for the repository

* `lean/README.md` and the header of `Erdos142Patched.lean` say the single `sorry` marks the open formula conjecture. It does not; delete that sentence.
* Note 25's worry that the grammar "may be too weak so the statement may be false" is moot: the grammar is complete for ℰ.
* The failure is generic: **any** grammar closed under the Mazzanti operations has this problem, and so does any "∃ answer" over ℕ → ℕ (Neon's `tautology_exploit_unconstrained_asymptotic` is the same fact one level up). A grammar that cannot express `r_k` has to be non-recursive in an essential way: Hardy's logarithmico-exponential functions over ℝ (no floor, no truncated subtraction, no natural division) are such a class because their members are eventually monotone and eventually of one sign, which `r_k` is not known to respect to ratio one.

### 4.5 Statements that are not vacuous (recommended replacements)

* **Defect-exponent limit** (in the Neon patch file, text only): `∃ β ∈ [1/6, 1/2], log log (N / r_3 N) / log log N → β`. A claim about a limit existing is not satisfied by a free choice of formula. Can be stated in core Lean with rational approximations: `∀ ε>0, eventually |log₂log₂(N/r) / log₂log₂ N − β| < ε` needs real logarithms, so it belongs in the Mathlib lane; a core-only version can use integer parts of nested logarithms and a dyadic sandwich as in `Neon4Erdos142.Reductions.monotone_grid_squeeze`.
* **Hardy-class asymptotic** (also in the patch file): the `HardyLETerm` grammar there has `const : ℝ`, `add`, `sub`, `mul`, `div`, `exp`, `log`, `rpow e α` (α a fixed real). Eventually, junk values (`log` of a negative number, division by zero) cannot make the tree oscillate because every subterm is eventually defined and monotone; I did not prove it. Needs elaboration in the Mathlib lane before it is relied on (L-13).
* **Kolmogorov-style budget**: "there is a term of size ≤ s(k)" is again satisfiable for any computable `s` large enough; not recommended.


## 5. Per-file table

Columns: imports; contents in plain mathematics; status (Proved = no `sorry`, standard axioms only; Conditional = proved from an explicit hypothesis that nothing in Lean discharges); trusted-code escapes; size of the `decide` work. Exact statements are in Appendix B under the same path. "Standard three" = `propext`, `Classical.choice`, `Quot.sound`. Counts of theorems/defs come from the script (code only, comments stripped). No in-scope file contains `native_decide`, `Lean.ofReduceBool`, `unsafe`, `implemented_by`, `extern`, `axiom` or `admit` in code; `sorry` occurs once (below).

### 5.1 `lean/` (project `erdos142-patched`)

| File | Imports | What it says in mathematics | Status | `decide` size / time |
|---|---|---|---|---|
| `Erdos142Patched.lean` (168 lines; 11 thm, 6 def) | none | `APFreeList k S`: no nonconstant `k`-term progression `a, a+d, …, a+(k−1)d` (`d>0`) inside the list. `r k N`: recursive, classical: `r k (N+1) = r k N + 1` if some admissible list of size `r k N + 1` exists in `[0,N+1)`, else `r k N`. `RelOne f g`: ratio → 1 by integer inequalities. `Formula` grammar and `eval` (8 constructors). `r_one` (`2 ≤ k → r k 1 = 1`), `r_le_succ`, `r_pos` (`2≤k`, `0<n` → `0<r k n`), `relOne_refl`, `zero_answer_fails`, `relOne_zero_iff`, `candidate_eventually_pos` (any `g` with `RelOne (r k) g` is eventually positive, `k≥2`), `class_nonempty`; `erdos_142_patched`, `erdos_142_patched_three`. | Proved except `erdos_142_patched` (`sorry`, line 160) and its corollary; vacuous, see section 4. `r` is `noncomputable` via `open Classical`; `r_three_one` etc. list Classical.choice | trivial |
| `IntervalMaximum.lean` (89; 6 thm) | `Erdos142Patched` | The recurrence equals the true maximum for all `k ≥ 1`: any admissible list in `[0,N)` has length `≤ r k N` and one of length `r k N` exists; `r 1 N = 0`; `k = 0` has no admissible list (degenerate). | Proved, standard three | none |
| `CutoffWindow.lean` (242; 17 thm) | `IntervalMaximum`, `CutoffDensity` (in `lab/`) | `sites w`, `periodicWord S p n`. `short_window`: for words of length `≤ (k−1)(D+1)` the bounded-step test equals the unrestricted progression test. `window_threshold` (iff `n ≤ (k−1)(D+1)`): sharp. `padded_admissible`: an `L`-interval extremiser repeated with period `L+D` is bounded-step admissible. `density_lower`/`density_upper`/`density_sandwich`: if `a/b` satisfies `IsDensity k D a b` then `b·r_k(L) ≤ a(L+D)` and `a·m ≤ b·r_k(m)` for `m ≤ (k−1)(D+1)`. | Proved (hypothesis: the density exists). Axioms as README says | `by decide` on a singleton only; counting lemmas |
| `SaturationEndpoints.lean` (195; 12 thm) | `IntervalMaximum` | `MaximalFree k N S` = admissible and every missing point completes a progression. For `k ≥ 4` every missing point is an endpoint of a 3-term progression with two selected sites (`missing_endpoint`), so `N ≤ |S|²` (`square_bound`), parity refinement (`parity_bound`), `N ≤ s(s−1)+1` for odd size (`odd_size_bound`), and `minimum_six`: `N ≥ 22 → |S| ≥ 6`. `three_term_boundary`: at `k=3`, `{0,2} ⊂ [0,3)` is maximal and its gap is not a midpoint pair. | Proved, standard three | none |
| `CertificateGap.lean` (311; 23 thm) | `CutoffWindow` | `r_subadditive` (`k≥1`); `floor_gain`, `row_gap` (conditional on `r 3 211 ≤ 43` and a floor-affine certificate); the integer comparisons between the cutoff-22 lines 7/16, 13/31, 18/43, 23/55 (pure `ℕ` inequalities, `omega`); `density_upper_of_affine` (an all-word affine certificate bounds any density); `four22_period_admissible` (the 11 residues mod 27 are cutoff-22 admissible at every prefix length); `four22_density_bracket` (11/27 ≤ density, and ≤ 23/55 **if** the 23/55 certificate holds); `four22_bracket_arithmetic` (`Rat`, `decide +kernel`); `cutoff22Witness34` and `cutoff22_witness34` (a 34-site word with 20 ones, cutoff-22 admissible); `Cutoff22LineHolds` and the necessity/sharpness of each intercept (82, 178, 248, 318). | Proved; the four "sharp intercept" results are implications from a hypothetical certificate. Uses `decide +kernel` | `four22_modular`: 27 × 22 × 4 residue tests, `maxRecDepth 20000`; witness34: 34 × 23 × 4 |
| `Cutoff22Induction.lean` (188; 8 thm, 15 def) | `CertificateGap` | A `History` is a set of ages (distance back from the latest one). `Closed label p q M`: a label function with initial value, bound `M`, and a transition inequality for each legal gap `t+1`. `all_words`: a `Closed` certificate gives `q·count ≤ p·length + M` for **every** cutoff-22 four-term-admissible word (no length bound). `checkRows`/`closed_of_check`: a list-based reference checker is sound. `calibrated_upper`: a 3-row kernel instance (`4c ≤ 3n + 3`). `density_of_closed`: the 23/55 line. | Proved; the interesting certificates are external (L-04) | `calibrated_*` use `decide +kernel` on 3 rows |
| `Cutoff23Plateau.lean` (117; 10 thm) | `CertificateGap` | The 11 residues mod 27 are admissible through cutoff 26 (`modular`, 27×26 `decide +kernel`); every prefix has `27·count ≥ 11·length` (`prefix_lower`); `Upper D c` (affine all-word bound); `affine` (cutoff 23 bound ⇒ cutoffs ≥ 23); `exact_of_upper`: **given** `Upper 23 166`, `IsDensity 4 D 11 27` for `23 ≤ D ≤ 26`; `intercept_necessary` (any slope-11/27 line has `c ≥ 166`: unconditional) and `intercept_sharp`; `cutoff27_prefix_iff` (in this rotation the first forbidden progression 0, 27, 54, 81 appears at length 82); `drop_from_cutoff22`. | Proved; upper half conditional (L-04) | 27×26×4, 27 prefixes |
| `GapHistory.lean` (230; 10 thm) | `CutoffDensity` | A word read backwards is a history `Nat → Prop`; `history_iff`: `avoidsFour D (history w) ↔ Admissible 4 D w`. Appending an occupied site after `g−1` empty ones is admissible iff the old word is and `permits D g (history w)`; `permits_candidates` (reindexing used by the native scan); `permits_congr` (only ages `< 3D` matter); `successor_trim`; `one_less_age_insufficient`: for every `D ≥ 1`, two admissible histories of length `3D` agreeing at ages `< 3D−1` differ on whether gap one is legal, so `3D` ages are necessary. | Proved, standard two/three | none |
| `FiniteFrontier.lean` (78; 12 thm) | none | The 28-residue word `{0,1,3,4,9,10,12,13}` and the 52-residue word with 12 ones are free of cyclic 3-term progressions for steps `1..27` / `1..51` (`cyclicFreeUpTo`); counts 8 and 12; `r 4 6 = 5`, `r 4 7 = 5`, `r 4 8 = 6`, `r 5 9 = 8` by exhaustive bit masks. | Proved, `propext` only; see L-05, L-06 | 52²×3 lookups; `r 5 9`: 512 masks × 81 pairs; `maxRecDepth 100000`; 16 s as printed by `lake` |
| `VerifyAxioms.lean`, `VerifyFiniteAxioms.lean` | `CutoffWindow`; `FiniteFrontier` | `#print axioms` for 23 resp. 10 theorems. | Output compared in CI (first only) | none |
| `Debug.lean` (8) | `FiniteFrontier` | Six `#eval`s. | scratch (L-13) | none |

### 5.2 `lab/` and `grok-dossier/` core-only files

| File | Imports | What it says | Status | Size |
|---|---|---|---|---|
| `lab/atlas_review_20261130/CutoffDensity.lean` (98; 5 thm) | `Std` | `Admissible k D w`: no `k`-term progression with step `1 ≤ d ≤ D` inside the Boolean word (sites past the end are empty). `IsDensity k D a b`: `0<b` and for every precision `1/t` and all large `n`, every admissible word has `count ≤ (a/b)n + n/t` and some admissible word has `count ≥ (a/b)n − n/t`. `of_finite_bounds` (uniform additive errors give a density); `density_unique`; `zero_denominator_excluded`; `Triple52`, `Four22`, `Five25` (open targets, never used). | Proved | none |
| `lab/witness211/Witness211.lean` (35; 4 thm) | `IntervalMaximum` | Ergezer's 43-site set in `[1,211]` shifted to `[0,211)` is 3-AP-free: `43 ≤ r 3 211`. Lower bound only. | Proved; `decide +kernel` ×4 | 43×43 pairs against a 43-list |
| `lab/cutoff22-future/BlockInduction.lean` (53; 2 thm) | `Cutoff22Induction` | `Block row p q M n h s`: a depth-`n` check tree that at every depth bounds the score by `M` and at leaves reaches a labelled checkpoint; `all_words_of_blocks`, `cutoff22_affine_of_blocks`: blocks with `(p,q,M) = (16,39,236)` imply `39 count ≤ 16 length + 236` for every admissible word. | Proved, conditional on `root`/`repeatBlock` | none |
| `lab/cutoff22-future/Compression.lean` (206; 12 thm) | `BlockInduction` | The compressed state (44 recent bits and 22 pending forbidden endpoints) determines legality and its own successor: `legal_iff`, `step_compress`, `reader_at_checkpoint`, `reader_step`, `compress_eq_of_bits`, `identical_continuations`, `block_iff`, `affine_of_compressed_blocks`. | Proved, conditional as above | none |
| `lab/cutoff22-future/ReplayBlocks.lean` (147) | `Std` | Executable `replay_blocks`: reads the `AP4BLOCK` binary, builds a hash index of checkpoints, walks every positive-prefix branch with two 64-bit limbs, prints `VERIFIED …`. `partial def`s, `UInt64` arithmetic. | **Not a proof**; trusted compiler | 0.8–1.1 billion visits, 148–194 s |
| `lab/cutoff22-23-55/Cutoff22Replay.lean` (109) | `Std` | Executable `cutoff22_replay` for the older 23/55 dump (`histories=94724059`); only controls run in CI. | **Not a proof** | dump not in the repository |
| `lab/cutoff22-lower/Period78.lean` (130; 15 thm) | `Cutoff22Induction` | The 32 residues mod 78 are admissible at cutoff 22 (`modular` 78×22, `decide +kernel`, `maxRecDepth 100000`); `lower`: any `IsDensity 4 22 a b` has `16b ≤ 39a` (unconditional); `prefix_lower`; `exact_of_upper`/`exact_of_closed` (conditional); `period78_capacity`, `maximizing_period_multiple`, `intercept_necessary` (unconditional, `c ≥ 236`), `intercept_sharp`, `integer_band`. | Proved; see L-04, L-18 | 78×22, 78 prefixes |
| `lab/CutoffDoubling.lean` (31; 2 thm) | none | Dyadic chain for denominators: `p^h b(D) ≤ q^h b(2^h D)` from the one-step inequalities; `withinWindow` for non-increasing `b`. | Proved | none |
| `lab/atlas_review_20261130/StrictPrefix28.lean` (136; 9 thm) | `Std` | Generic: if a score is additive and legality is suffix-closed, a bound on all strictly-positive-prefix words bounds all words (`strictBound_to_all`). For three terms at cutoff 28 with score `29c − 8n`: `cutoff28_interval` (given the finite enumeration, `29c ≤ 8n + 136`), `…_from_finite` (enumeration up to length 68, none at 69), `periodic_upper_from_finite` (`29c ≤ 8n` for words whose 137th power is legal). | Proved, conditional on the enumeration | none |
| `lab/atlas_review_20261130/FiveTermCutoffs.lean` (189; 14 thm) | `StrictPrefix28` | Five-term version: `Potential` (finite label table); `cutoff7_interval` (`25c ≤ 16n + 96` for every `D ≥ 7`, given a `Potential`), `cutoff25_interval` (`8c ≤ 5n + 42`, given the finite enumeration); the words `word25` (length 25, 16 ones, cyclic-free for steps ≤ 24), `word27` (27, 15 ones, ≤ 26), `sharp19`, `sharp94` attain the intercepts. | Proved, conditional upper halves | `decide`, `maxRecDepth 20000`, 11 s |
| `lab/atlas_review_20261130/CyclicDensity.lean` (91; 8 thm) | `Std` | `count`, `Periodic`, `CyclicFree` (every nonzero residue step, half-turn included), `Legal`, `IntervalBound D P Q C`. `periodic_upper`: a cutoff bound with additive error `C` gives `Q·count(period) ≤ P·p` for any periodic cyclic-free word with `D < p`. `word19` (residues 8,10,11,15,16,18 mod 19) is cyclic-free with 6 ones. `sharp_over_all_periods`: given the cutoff-12 bound 56/177 and the cutoff-13 bound 6/19, every cyclic-free periodic word with period `p ≥ 13` has density `≤ 6/19`, attained at 19. | Proved, conditional on the two bounds | 19×19 |
| `lab/astra_heisenberg/FiveTerm.lean` (122; 12 thm) | `Std` | In the Heisenberg group over ℤ/4 (64 sites) the largest set with no five-distinct-term right progression has 48 elements (`heisenberg_maximum`); in (ℤ/4)³ every set qualifies (64) because `4g = 0` repeats. | Proved; `decide` over 4096 pairs; `maxHeartbeats 8000000` | 54 s |
| `lab/astra_heisenberg/FiveTermIncrements.lean` (243; 26 thm) | `FiveTerm` | Structure of the same model: 16 order-8 increments, commutator formula, 4 central sites, 1024 five-distinct words, 512 supports each hit twice. | Proved | 98 s, `maxHeartbeats 8000000` |
| `lab/astra_heisenberg/CosetRelaxation.lean` (98; 8 thm) | `Std` | On a 5-cycle, "at most 3 occupied" ⇔ no 4 consecutive and "at most 4" ⇔ no 5 consecutive; lifts to families of lines and to affine lines in ℤ/5³. | Proved | 32 bit patterns |
| `lab/astra_heisenberg/CosetCounterexample.lean` (149; 11 thm) | `FiveTerm` | A coset-count cap (capacity of each cyclic coset) does not forbid five-term progressions in the Heisenberg model (a 5-set meets every coset within capacity yet contains a progression; also for four terms). | Proved | 33 s |
| `lab/comb042_replay/ReturnCone.lean` (74; 5 thm) | `Std` | A discrete-time quantum walk with integer amplitudes: light-cone `outside_reach`, locality of the return numerator at time `2r`, `return_at_40`, `boundary_defect_at_four` (4 vs 20). Not about `r_k`. | Proved | small |
| `lab/comb042_replay/WalkRankings.lean` (145; 7 thm) | `Lean` | `elab "readWalkTable"` reads `extremal_supports.tsv` at compile time (`include_str`) into 20 rows (15-element 3-AP-free supports in `[1,40]`); theorems check the table, the unique maximum of return probability (Cantor-type support), ranks of two observables, and `checkedWalk` (recomputes all five observables for 40 steps). The metaprogram is **trusted** only for building the data term; the kernel checks everything stated. | Proved; `decide +kernel`, `maxRecDepth 10000`, `maxHeartbeats 1000000` | 88 s |
| `lab/sparse_formal/LocalWindows.lean` (41; 4 thm) | `Std` | Windows and period-7/9 words for steps {1,3}; every 7-site window free for steps {1,3} has ≤ 4 sites; mod-9 word free for all steps 1..8 has 4. | Proved | 128 masks |
| `lab/sparse_formal/OneThreeDensity.lean` (313; 24 thm) | `LocalWindows` | Exact maximum `maximum n = 4 if n = 5 else ⌊(4n+6)/7⌋` of 0/1 words of length `n` with no 3-term progression of step 1 or 3 (`maximum_formula`), density 4/7, sharp constant 8 (`boundary_constant_iff`). Fully unconditional. | Proved, standard three | `pack_spec` over 2⁷ |
| `grok-dossier/lean-core/GrokFinite.lean` (157; 70 thm) | none (generated) | `rk k N` by bit-mask enumeration, the OEIS tables for `N ≤ 12` (k = 3, 4, 5), the two periodic witnesses (3-term cutoff 52: 14 residues mod 65; 4-term cutoff 22: 11 of 27), "not free at 27", rational comparisons, errata arithmetic (`27^11`, rounding checks). | Proved by `decide +kernel`; docstring claims no `sorry`/axioms: confirmed (no axiom lines printed because none requested; no `sorry` in code). L-19 stale text | 2^12 masks × nested `List.range`; 180 s monolithic |
| `grok-dossier/lean-core/TamperMustFail.lean` | `GrokFinite` | `rk 3 9 = 6` must fail (true value 5). | Fails as required | trivial |
| `grok-dossier/lean-core/GrokWitness.lean` (58; newer commit) | `GrokFinite` | `setHasAP`, `setFree`; the period-27 word, the period-27 word admissible at cutoff 26 and the 32 residues mod 78 admissible at cutoff 22 (`periodicFree`); the 20-site 34-interval word is 4-AP-free. Independent core-Lean check of the two periodic witnesses and of `cutoff22_witness34`. | Proved, `decide +kernel`, 5.5 s | small |
| `grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean` (79; 5 thm) | `Std` | Rosenberg penalty gadget for three vertices of an AP: `penalty ≤ term` with equality iff consistent; sums over a list; `deleting_hit_lowers` for a reduced energy. QUBO bookkeeping, not `r_k`. | Proved | none |

### 5.3 `neon4-dossier/lean/` (project `neon4-erdos142`, 13 jobs)

| File | Imports | What it says | Status | Size |
|---|---|---|---|---|
| `Neon4Erdos142/Core.lean` (431; 19 thm) | none | Own `HasAP`/`APFree` over `Nat → Prop`; `ValidSubset k N S`; monotonicity in `N` and `k`; constructive `eraseNat`, `nodup_subset_length_le`; `validSubset_split_subadditive` (`r(M+N) ≤ r(M) + r(N)` in set form), `validSubset_lipschitz_one`; carry-free product: `carryFreeList m A B` of a `k`-free set in `[0,m)` and one in `[0,v)` is `k`-free in `[0,2mv)` of size `|A||B|` for `k ≥ 3`. | Proved; header "zero Classical.choice" wrong for `validSubset_lipschitz_one` (L-11) | none |
| `Saturation.lean` (203; 8 thm) | `Core` | `IsMaximal3APFree`; every missing point is among ≤ 3 blockers of a pair; `saturation_quadratic_bound`: `2N ≤ 2|A| + 3|A|(|A|−1)`; `saturation_16_ge_4`. | Proved, uses choice | none |
| `Base4Saturation.lean` (365; 16 thm) | `Core`, `Saturation` | Digits {0,1} in base 4: a 3-AP-free maximal set of size `2^t` in `[0,N)` for `4^t ≥ N > (4^t−1)/3`, bridge sets of size `2^(t+1)`; `opposite_erdos_142_pow4_exact`, `opposite_erdos_142_theta_sqrt_all_N`: minimum maximal size is `Θ(√N)` for every `N ≥ 1` (`|A|² ≤ 4N` attained, lower bound from `saturation_quadratic_bound`). | Proved, uses choice | none |
| `Base5Saturation4.lean` (532; 19 thm) | `Core` | Four-term analogue: `N ≤ |A|²` for maximal 4-AP-free (`saturation4_quadratic_lower_bound`); digit set {0,1,2} in base 5 gives size `3^t` in `[0,5^t)` (`opposite_erdos_142_k4_pow5_sandwich`, exponents 1/2 vs log₅3). | Proved | none |
| `ExactWitnesses.lean` (177; 7 thm) | `Saturation` | Boolean certificate checker `checkSatCertBool` is sound (`maximal_of_satCert`); `{5,6,9,10}` is maximal in `[0,16)` and `exact_s3_16_eq_4` (min is 4); `cantorCrystal14` (8 sites) valid in `[0,14)` and maximal in `[0,27)`; its carry-free square has 64 sites in `[0,392)`. | Proved; `decide` ×14 | `[0,27)` certificate |
| `FormalAudit.lean` (110; 6 thm) | `Core` | The unconstrained "∃ answer, r_k ~ answer" is trivial (`tautology_exploit_unconstrained_asymptotic`); mirrors of OpenAI's and FormalConjectures' AP-free definitions agree for `k ≥ 2` and differ at `k = 0, 1`; two cyclic 3-AP definitions differ on ℤ/2. | Proved; mirrors unchecked (L-20) | none |
| `PatchedGrammarRefutation.lean` (67; 3 thm) | none | `¬ RelOne id (2^log2)` | Proved; stale target (L-03) | none |
| `Reductions.lean` (139; 5 thm) | `Core` | Telescoping identity for `r(2^J)`, pigeonhole on adjacent ratios, `monotone_grid_squeeze` (sandwich between grid points for monotone functions), and two toy checks. Tools for the ratio-one problem. | Proved | none |
| `SoSBarrier.lean` (125; 5 thm) | none | See L-09. | Proved; weaker than prose | `decide` ×18 on tiny integers |
| `TranscriptUnstudiedAudits.lean` (635; 28 thm) | `Core` | Nine small objects from an external transcript: boundary-membrane sets, midpoint erosion, XOR-carryless equation, parity-split permutation, mod-4 parity-locked sets, Klein-bottle reflection, braid words, Ω-fibres, bounded-gap lists (L-10). | Proved; prose stronger | none |
| `Neon4Erdos142.lean` (10) | all of the above | Root import. | — | — |
| `VerifyAxioms.lean` (48), `NegativeTamperTest.lean` (12) | root; `ExactWitnesses` | Axiom audit of 39 theorems; deliberately false claim. | Works as specified (3.2) | — |
| `upstream-proposal/FormalConjectures142Patch.lean` (93) | none (comment) | Text of a proposed upstream patch (Hardy-term grammar, three `sorry`ed statements). | Not elaborated | — |

## 6. Statement fidelity: prose claim against Lean statement

"Match" means the Lean statement says what the nearest prose says; "conditional" means correct but only given a hypothesis that Lean does not supply.

| # | Prose (source) | Lean | Verdict |
|---|---|---|---|
| 1 | "one `sorry` marks the general open formula conjecture"; F02: trivial fill `answer := r` blocked (`lean/README.md`, file header) | `erdos_142_patched` | **Mismatch** (vacuous; section 4) |
| 2 | F01 "missing `3 ≤ k`" is a defect fixed | hypothesis `hk` unused | **Idle** (L-02) |
| 3 | F03: positivity of every candidate for `k ≥ 2` (header) | `candidate_eventually_pos` (`2 ≤ k`) | Match |
| 4 | Interval sandwich `r_k(n)/(n+D) ≤ a/b ≤ r_k(m)/m`, `k ≥ 2`, `D ≥ 0`, `1 ≤ m ≤ (k−1)(D+1)` (`lean/CutoffWindow.md`) | `density_sandwich` | Match (hypothesis: a rational density `a/b` exists) |
| 5 | The recurrence is the interval maximum for every positive `k` | `r_is_interval_maximum (hk : 1 ≤ k)` | Match |
| 6 | "five sites cannot saturate any interval of length ≥ 22", `k ≥ 4` | `minimum_six` | Match |
| 7 | β₄(22) = 16/39, constant 236 sharp (AGENTS.md, Dec 1 row) | `Period78.lower` (≥, unconditional), `exact_of_closed` (needs `Closed 16 39 236`), `intercept_necessary` (unconditional), `intercept_sharp` (conditional) | **Conditional** (L-04); native replay `VERIFIED` (3.4) |
| 8 | Four terms, cutoffs 23-26: density 11/27, sharp bound `27 f ≤ 11n + 166` (AGENTS.md) | `Cutoff23Plateau.exact_of_upper` (needs `Upper 23 166`), `intercept_necessary` (unconditional), `intercept_sharp` | **Conditional**; replay `VERIFIED` for 23-26 |
| 9 | "Roth escape (MC03)": at D = 12 the period-177 word has 56/177 and contains a triple of step 13; among periods `p ≥ 13` the cyclic maximum is 6/19, gap 2/3363 | `CyclicDensity.sharp_over_all_periods` | Conditional on two interval bounds; the period-177 word and `2/3363` margin appear only in `GrokFinite.roth_escape_margin` as arithmetic (`56·19 − 6·177 = 2`) |
| 10 | Period-28 and period-52 words give 2/7 through 27 and 3/13 through 51 | `FiniteFrontier.period28_free_27`, `period52_free_51` | Cyclic freeness only; no density statement (L-05) |
| 11 | β₃(D) plateau 8/27 for 19 ≤ D ≤ 26; β₃(D), D = 1..16; ladder `13 f_39 ≤ 3n + 85` | none | **Gap** (L-14) |
| 12 | `r_3(211) = 43`, `r_4(142) = 58`, `r_5(115) = 67`, `r_6(147) = 95` | `Witness211.lower211 : 43 ≤ r 3 211` only | **Gap** (lower bound only; others none) |
| 13 | `β₃` bounded-difference exactness via interval cutoff 28 (`29c ≤ 8n + 136`) | `Cutoff28.cutoff28_interval` | Conditional on the finite enumeration |
| 14 | "decide proofs depend on `propext`; the two count theorems depend on no axiom" (`lean/README.md`) | `VerifyFiniteAxioms` output | Match |
| 15 | Minimum size of an inclusion-maximal 3-AP-free set is Θ(√N) (Neon "opposite regime") | `opposite_erdos_142_theta_sqrt_all_N` | Match; the name is misleading (this is not Erdős #142) |
| 16 | SoS₂/SA₂ barrier with unbounded integrality gap | `sos2_sa2_blindness_barrier` | **Weaker** (L-09) |
| 17 | "refuting the Behrend conjecture", "= o(N)" etc. for transcript objects | `TranscriptUnstudiedAudits` | **Weaker** (L-10) |
| 18 | Unconstrained `∃ answer` is trivially satisfiable | `tautology_exploit_unconstrained_asymptotic` | Match |
| 19 | Neon "zero Classical.choice" | `VerifyAxioms` output | **Wrong** for 11 theorems (L-11) |
| 20 | `OAI` and `FC` definitions agree for `k ≥ 2` and diverge at `k = 0, 1` | `oai_eq_fc_of_ge_two`, `oai_vs_fc_diverge_k0/k1` | Correct for the hand-copied definitions; fidelity of the copies `unverified` (L-20) |
| 21 | "Heisenberg: largest five-distinct-term-free set has 48 sites" | `heisenberg_maximum` | Match for the stated group law (`c = 1`, `z ↦ z + z' + x·y'`); no link to `r_k(N)` |

Naming problems found while reading: `Period78.maximizing_period_multiple` (arithmetic only); `FiniteFrontier.period*_density` (arithmetic only); `Neon4Erdos142.nonvacuity_pigeonhole` and `adversarial_pigeonhole_equality_fails` (instances `j<2` of a numeric inequality); `Neon4Erdos142.opposite_erdos_142_*` (minimum maximal size, not the #142 extremal function); `CutoffDensity.Triple52`, `Four22`, `Five25` ("open targets" never inhabited, unused). Unused hypothesis: `erdos_142_patched.hk`. The build is otherwise warning-free, so Lean's unused-variable linter reports no other idle hypothesis.

## 7. Trusted code and escapes, summarised

* **Kernel only:** everything in `lean/`, `neon4-dossier/lean/` (except the one `sorry`), the `lab/` theorems and `GrokFinite`. `decide +kernel` (used in `CertificateGap`, `Cutoff22Induction`, `Cutoff23Plateau`, `Period78`, `Witness211`, `WalkRankings`, `GrokFinite`, `GrokWitness`) evaluates with the kernel and adds no axiom beyond what the proof uses.
* **Trusted compiler/evaluator (same class as `native_decide`, though the tactic is not used):** `ReplayBlocks.lean`, `Cutoff22Replay.lean`; the executables run with `partial def`, unchecked `UInt64` shifts and `b[i]!` indexing. Their output is what discharges the certificate hypotheses (3.4). I spot-checked `Cutoff22Replay` against the Lean definitions: the gap loop `for k in [:1+(s-1)/p]` matches `Closed.transition` (`p*t < s`), `legal` matches `Legal` (`g ≤ d ≤ 22`), `successor` keeps ages `< 66`; no mismatch. I did not audit the hash index or the `walk`/`children` recursion of `ReplayBlocks.lean`; its correctness rests on the controls and on agreement with the independent C++ counts recorded in the JSON receipts.
* **Trusted metaprogram:** `WalkRankings.lean` `elab "readWalkTable"` builds the data term from a TSV; its output is checked by the kernel, and a wrong table would be caught by `checkedWalk`.
* **No** `sorryAx` outside `erdos_142_patched*`; **no** `Lean.ofReduceBool`; **no** `axiom` declarations in any in-scope file.
* **Executable, not Lean:** `lab/cutoff22-future/{verify.cpp,checkpoint.cpp,replay.py}`, `lab/cutoff23-26/verify.py`, `lab/cutoff22-23-55/gap_history_check.cpp` (out of scope here).


## 8. Reuse value and a unified library

### 8.1 Move as they are (renaming only)

| Source | Why |
|---|---|
| `Erdos142Patched.{APFreeList, r, r_one, r_le_succ, r_pos}` and all of `IntervalMaximum` | The one canonical `r` with a proved maximum property; small, sound. Drop `Formula`, `RelOne` consequences into a separate `Spec` module (8.4). |
| `CutoffDensity` (`Admissible`, `IsDensity`, `of_finite_bounds`, `density_unique`, `admissible_smaller_cutoff`) | The cleanest statement of the bounded-difference limit; every cutoff theorem is phrased in it. `Triple52`, `Four22`, `Five25`: delete (unused). |
| `CutoffWindow` (all) | Window threshold and padding sandwich; correct and general in `k ≥ 2`, `D ≥ 0`. |
| `GapHistory` (all) | General in `D`; its sharpness theorem (`one_less_age_insufficient`) justifies the 3D-age state of every certificate checker. |
| `SaturationEndpoints` (all) | General `k ≥ 4` argument; subsumes Neon's `saturation4_quadratic_lower_bound`. |
| `CertificateGap.{r_subadditive, floor_gain, density_upper_of_affine}` | Generic lemmas used by several lanes. |
| `StrictPrefix28.strictBound_to_all`, `CutoffDoubling` | Generic reductions (additive score, suffix-closed legality); stated for any alphabet and legality predicate. |
| `OneThreeDensity` + `LocalWindows` | A complete, unconditional, exact-formula theorem (`maximum_formula`); useful as a template and test of the infrastructure. |
| `Neon4Erdos142.Core` carry-free product and `Reductions` (`monotone_grid_squeeze`, `pigeonhole_adjacent_ratio`) | Needed for the Behrend-type work (L-15) and for ratio-one arguments. |
| `Witness211`, `Period78.{admissible, prefix_lower, lower}`, `Cutoff23Plateau.{admissible, prefix_lower}`, `CertificateGap.four22_period_admissible` | Keep the statements, replace the three copies of the proof (8.2). |
| `Neon4Erdos142.{Saturation, Base4Saturation, Base5Saturation4, ExactWitnesses}` | After the bridge `IsMaximal3APFree N A ↔ Saturation.MaximalFree 3 N A`, keep the constructions (digit sets) and certificate checker. |
| `CyclicDensity`, `FiveTermCutoffs`, `Compression`, `BlockInduction`, `Cutoff22Induction` | Keep, after parametrising by `(k, D)` (L-21) and unifying `Legal` with `Admissible`. |
| Native replay executables | Keep as executables; add the verified-checker plan of L-04. |

### 8.2 Duplicates with no bridge

| Concept | Definitions found | Canonical choice and bridge to prove |
|---|---|---|
| Interval extremal function | `Erdos142Patched.r`; `Erdos142Finite.r` (`FiniteFrontier.lean:65`); `GrokFinite.rk` (`GrokFinite.lean:30`) | `Erdos142Patched.r`; prove the two bit-mask functions equal it (L-06). |
| `k`-AP-free predicate | `APFreeList` (list, `d>0`); `Neon.HasAP/APFree` (`Nat → Prop`); `FiniteFrontier.apFreeMask`; `GrokFinite.hasAP`; `GrokWitness.setHasAP` | `APFreeList` plus lemmas to `Nat → Prop` and to masks. |
| Bounded-step admissible word | `CutoffDensity.Admissible k D`; `Cutoff28.Legal D` (k = 3); `FiveTermCutoffs.Legal D` (k = 5); `CyclicDensity.Legal D` (`Nat → Bool`, k = 3); `OneThree.Legal` (steps {1,3}); `GapHistory.avoidsFour` | `Admissible k D`; prove each `Legal` equals it (two-line `Fin k` unfoldings). |
| Cyclic freeness | `FiniteFrontier.cyclicFreeUpTo`; `CyclicDensity.CyclicFree`; `FiveTermCutoffs.cyclicFree`; `CosetCounterexample.cyclicFree`; `LocalWindows.cyclicFree`; three `modular` lemmas | One `CyclicFree k p D S` with `periodicWord_admissible` giving `Admissible k D (periodicWord S p n)` for all `n` iff the modular check passes. |
| Ratio one | `RelOne`; `Neon.PatchedRelOne` (copy); `Neon.AsympEquiv` (symmetric form) | `RelOne`; prove `AsympEquiv ↔ RelOne` (shift `m = q−1`) and, in the Mathlib lane, `RelOne ↔ IsEquivalent`. |
| Maximal AP-free set | `SaturationEndpoints.MaximalFree`; `Neon.IsMaximal3APFree`, `IsMaximal4APFree` | `MaximalFree`. |
| Valid subset / subadditivity | `IntervalAdmissible`, `r_subadditive`; `Neon.ValidSubset`, `validSubset_split_subadditive` | `IntervalAdmissible`. |
| History, advance, legal | `Cutoff22Induction.{History, advance, Legal}` (truncated at 66); `GapHistory.{history, advance, permits}` (untruncated); `Compression.{Pending, State}` | `GapHistory` + a `trim` layer (`successor_trim` already proves the commutation). |
| Periodic-witness proof | `CertificateGap.four22_period_admissible`, `Cutoff23Plateau.admissible`, `Period78.admissible` (same 8 lines); `Cutoff23Plateau.prefix_lower`, `Period78.prefix_lower` (same ~22 lines); three `intercept_necessary/sharp` | One `ModularWitness` lemma (below). |
| List utilities | `Neon.Core.{eraseNat, nodup_subset_length_le, nodup_filter, nodup_map_on}` | Use `List.Nodup.length_le_of_subset`, `List.Nodup.filter`, `List.Nodup.map_on` from core as `SaturationEndpoints` and `CertificateGap` already do. |

**`ModularWitness` (the missing generic lemma).** Statement: for `S : List Nat`, `p > 0`, `D < p`, if `∀ a < p, ∀ e < D, ¬ ∀ i < k, (a + i(e+1)) % p ∈ S` then `Admissible k D (periodicWord S p n)` for every `n`; and if `∀ r < p, a·r ≤ b·count (periodicWord S p r)` (finite rotation check) then `∀ n, a·n ≤ b·count (periodicWord S p n)` and, with `count_periods`, `IsDensity`'s lower half with error 0. Instantiated by `decide +kernel` it discharges every lower bound in L-14 (2/7 through 27, 3/13 through 51, 8/27 for 19 ≤ D ≤ 26, 11/27, 16/39, 56/177 at D = 12, 14/65 at cutoff 52) with the same proof, and `intercept_necessary/sharp` become one lemma parametrised by a witness word. I did not write or test this lemma; it is a design from the three copies I compared.

### 8.3 Needs rewriting, not moving

`FiniteFrontier` (L-05, L-06); `SoSBarrier` (L-09); `TranscriptUnstudiedAudits` docstrings (L-10); `FormalAudit` mirrors (L-20); `PatchedGrammarRefutation` (L-03); `Erdos142Patched.Formula` section (L-01); `Debug.lean` (delete); `lakefile.toml` and README (L-08); the `GrokFinite` generator and docstring (L-17, L-19); the `Closed`/`Block` certificate pipeline (L-04: add a Lean-defined checker with a soundness theorem).

### 8.4 Proposed layout (about ten modules)

1. `Erdos142/Basic` — `APFreeList`, `IntervalAdmissible`, `r`, interval maximum, subadditivity, `r_one`, monotonicity.
2. `Erdos142/Cutoff` — `Admissible`, `IsDensity`, windows, padding sandwich, `ModularWitness`, affine-certificate lemma (`density_upper_of_affine`).
3. `Erdos142/History` — `GapHistory` with `trim`, `Closed`, `Block`, `Compression`, and the Lean-defined `checkBlock` with its soundness theorem.
4. `Erdos142/Saturation` — SaturationEndpoints + Neon constructions and certificate checker.
5. `Erdos142/Finite` — bit-mask `r` with the equality theorem; generated tables (`GrokFinite`) restated on `r`; periodic witnesses table.
6. `Erdos142/Spec` — `RelOne`, `AsympEquiv`, the `Formula` grammar and the **vacuity theorem** (once someone formalises elementary closure; until then a documented `sorry`-free statement of the lemma chain), and the non-vacuous limit statements of 4.5.
7. `Erdos142/Behrend` — carry-free product, sphere construction (new, L-15).
8. `Erdos142/Examples` — `OneThreeDensity`, `CyclicDensity`, `FiveTermCutoffs`, `Cutoff28`.
9. `Erdos142/Groups` — Heisenberg files (separate library; no link to `r_k(N)` yet).
10. `Erdos142/Exploratory` — Comb042, Rosenberg QUBO, transcript objects, SoS numerics.

Order of work by value per effort: (a) bridge the three `r`s and the `Legal` predicates (one afternoon, no new mathematics, makes every table theorem about the same `r`); (b) `ModularWitness` (removes 3 copies and closes much of L-14); (c) `--wfail` plus axiom allow-list and a tamper file in CI (L-07, L-16); (d) verified `checkBlock` (L-04); (e) Behrend (L-15).

## 9. What I did not do

* No file importing Mathlib was elaborated (listed in 1.1); the replay folder's receipts were not consulted.
* I did not read Mazzanti's 2002 paper or Marchenkov's 2007 paper; the universality theorem is taken from the restatement in arXiv:2505.23787v5 (read through a fetch tool; I quote only its conventions). I did not formalise "r_k is elementary".
* I did not run the C++ verifiers, `lab/cutoff23-26/verify.py`, `lab/cutoff22-future/replay.py` end to end (they need `g++`), nor `cutoff22_replay` on the 23/55 dump (absent).
* I did not audit `ReplayBlocks.lean`'s hash index and recursion line by line, and I did not check the OpenAI/FormalConjectures mirrors against upstream (L-20) or the prior art for Neon's Object #20 (L-10).
* Wall times are single runs on a machine shared with other agents; lake's per-job times in A.1 are as printed by lake and include scheduling, so they are not per-file CPU costs. Only the total (70.8 s) and the per-file lab times in 3.3 were measured by me with a stopwatch.
* `FormalConjectures142Patch.lean` was not elaborated (it is a comment).

## Appendix A. Raw output
Paths are relative to the snapshot root (`git archive` of `c2aa10bf7735549c4288f9a298005f264be1a764`). The two scratch-folder prefixes were removed.

### A.1 `lake build` in `lean/` (cold; 29 jobs; 70.8 s wall; exit 0)
```text
✔ [2/29] Built FiniteFrontier (16s)
ℹ [4/29] Built VerifyFiniteAxioms (1.6s)
info: VerifyFiniteAxioms.lean:4:0: 'Erdos142Finite.period28_free_27' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:5:0: 'Erdos142Finite.period28_fails_28' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:6:0: 'Erdos142Finite.period28_ones' does not depend on any axioms
info: VerifyFiniteAxioms.lean:7:0: 'Erdos142Finite.period52_free_51' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:8:0: 'Erdos142Finite.period52_fails_52' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:9:0: 'Erdos142Finite.period52_ones' does not depend on any axioms
info: VerifyFiniteAxioms.lean:10:0: 'Erdos142Finite.r_4_7' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:11:0: 'Erdos142Finite.r_4_8' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:12:0: 'Erdos142Finite.r_4_6' depends on axioms: [propext]
info: VerifyFiniteAxioms.lean:13:0: 'Erdos142Finite.r_5_9' depends on axioms: [propext]
⚠ [6/29] Built Erdos142Patched (33s)
warning: Erdos142Patched.lean:158:8: declaration uses `sorry`
ℹ [7/29] Built CutoffDensity (33s)
info: ../lab/atlas_review_20261130/CutoffDensity.lean:94:0: 'CutoffDensity.admissible_smaller_cutoff' depends on axioms: [propext]
info: ../lab/atlas_review_20261130/CutoffDensity.lean:95:0: 'CutoffDensity.of_finite_bounds' depends on axioms: [propext, Quot.sound]
info: ../lab/atlas_review_20261130/CutoffDensity.lean:96:0: 'CutoffDensity.density_unique' depends on axioms: [propext, Quot.sound]
info: ../lab/atlas_review_20261130/CutoffDensity.lean:97:0: 'CutoffDensity.zero_denominator_excluded' depends on axioms: [propext]
ℹ [8/29] Built IntervalMaximum (1.5s)
info: IntervalMaximum.lean:83:0: 'Erdos142Patched.interval_length_le_r' depends on axioms: [propext, Classical.choice, Quot.sound]
info: IntervalMaximum.lean:84:0: 'Erdos142Patched.interval_r_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
info: IntervalMaximum.lean:85:0: 'Erdos142Patched.r_is_interval_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
info: IntervalMaximum.lean:86:0: 'Erdos142Patched.zero_length_no_admissible' does not depend on any axioms
info: IntervalMaximum.lean:87:0: 'Erdos142Patched.r_one_term' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [10/29] Built GapHistory (4.2s)
info: GapHistory.lean:222:0: 'GapHistory.permits_candidates' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:223:0: 'GapHistory.successor_trim' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:224:0: 'GapHistory.one_less_age_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GapHistory.lean:225:0: 'GapHistory.history_iff' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:226:0: 'GapHistory.advance_iff' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:227:0: 'GapHistory.admissible_appendGap' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:228:0: 'GapHistory.history_appendGap' depends on axioms: [propext, Quot.sound]
info: GapHistory.lean:229:0: 'GapHistory.permits_congr' depends on axioms: [propext, Quot.sound]
ℹ [12/29] Built CutoffWindow (6.3s)
info: CutoffWindow.lean:231:0: 'Erdos142Patched.CutoffWindow.short_window' depends on axioms: [propext, Quot.sound]
info: CutoffWindow.lean:232:0: 'Erdos142Patched.CutoffWindow.window_threshold' depends on axioms: [propext, Quot.sound]
info: CutoffWindow.lean:233:0: 'Erdos142Patched.CutoffWindow.padded_admissible' depends on axioms: [propext, Quot.sound]
info: CutoffWindow.lean:234:0: 'Erdos142Patched.CutoffWindow.count_periods' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CutoffWindow.lean:235:0: 'Erdos142Patched.CutoffWindow.count_padded_periods' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CutoffWindow.lean:236:0: 'Erdos142Patched.CutoffWindow.density_lower_of_period' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CutoffWindow.lean:237:0: 'Erdos142Patched.CutoffWindow.density_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CutoffWindow.lean:238:0: 'Erdos142Patched.CutoffWindow.density_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CutoffWindow.lean:239:0: 'Erdos142Patched.CutoffWindow.density_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [14/29] Built SaturationEndpoints (6.3s)
info: SaturationEndpoints.lean:187:0: 'Erdos142Patched.Saturation.missing_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:188:0: 'Erdos142Patched.Saturation.interval_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:189:0: 'Erdos142Patched.Saturation.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:190:0: 'Erdos142Patched.Saturation.parity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:191:0: 'Erdos142Patched.Saturation.odd_size_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:192:0: 'Erdos142Patched.Saturation.minimum_six' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SaturationEndpoints.lean:193:0: 'Erdos142Patched.Saturation.three_term_boundary' depends on axioms: [propext, Quot.sound]
ℹ [16/29] Built Witness211 (6.4s)
info: ../lab/witness211/Witness211.lean:32:0: 'ErgezerWitness211.cardinality' does not depend on any axioms
info: ../lab/witness211/Witness211.lean:33:0: 'ErgezerWitness211.admissible' depends on axioms: [propext, Quot.sound]
info: ../lab/witness211/Witness211.lean:34:0: 'ErgezerWitness211.lower211' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [18/29] Built CertificateGap (8.4s)
info: CertificateGap.lean:130:0: 'Erdos142Patched.CertificateGap.cutoff22_round5_affine' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:131:0: 'Erdos142Patched.CertificateGap.cutoff22_round5_dominates' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:132:0: 'Erdos142Patched.CertificateGap.cutoff22_round5_first_strict' does not depend on any axioms
info: CertificateGap.lean:133:0: 'Erdos142Patched.CertificateGap.cutoff22_round5_strict_tail' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:204:0: 'Erdos142Patched.CertificateGap.density_upper_of_affine' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:205:0: 'Erdos142Patched.CertificateGap.four22_period_admissible' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:206:0: 'Erdos142Patched.CertificateGap.four22_density_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:207:0: 'Erdos142Patched.CertificateGap.four22_bracket_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:209:0: 'Erdos142Patched.CertificateGap.cutoff22_affine_crossover' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:210:0: 'Erdos142Patched.CertificateGap.cutoff22_strict_tail' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:211:0: 'Erdos142Patched.CertificateGap.r_subadditive' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:212:0: 'Erdos142Patched.CertificateGap.floor_gain' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:213:0: 'Erdos142Patched.CertificateGap.row_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:302:0: 'Erdos142Patched.CertificateGap.cutoff22_witness34' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:303:0: 'Erdos142Patched.CertificateGap.cutoff22_intercept_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CertificateGap.lean:304:0: 'Erdos142Patched.CertificateGap.cutoff22_four_sharp_intercepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: CertificateGap.lean:305:0: 'Erdos142Patched.CertificateGap.cutoff22_23_55_affine' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:306:0: 'Erdos142Patched.CertificateGap.cutoff22_23_55_first_strict' does not depend on any axioms
info: CertificateGap.lean:307:0: 'Erdos142Patched.CertificateGap.cutoff22_23_55_dominates' depends on axioms: [propext, Quot.sound]
info: CertificateGap.lean:308:0: 'Erdos142Patched.CertificateGap.cutoff22_23_55_strict_tail' depends on axioms: [propext, Quot.sound]
ℹ [20/29] Built Cutoff22Induction (3.5s)
info: Cutoff22Induction.lean:111:0: 'Cutoff22Induction.all_words' depends on axioms: [propext, Quot.sound]
info: Cutoff22Induction.lean:184:0: 'Cutoff22Induction.closed_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff22Induction.lean:185:0: 'Cutoff22Induction.calibrated_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff22Induction.lean:186:0: 'Cutoff22Induction.calibrated_reject' does not depend on any axioms
info: Cutoff22Induction.lean:187:0: 'Cutoff22Induction.density_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [22/29] Built Cutoff23Plateau (3.6s)
info: Cutoff23Plateau.lean:107:0: 'Cutoff23Plateau.modular' depends on axioms: [propext, Quot.sound]
info: Cutoff23Plateau.lean:108:0: 'Cutoff23Plateau.admissible' depends on axioms: [propext, Quot.sound]
info: Cutoff23Plateau.lean:109:0: 'Cutoff23Plateau.prefix_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff23Plateau.lean:110:0: 'Cutoff23Plateau.affine' depends on axioms: [propext]
info: Cutoff23Plateau.lean:111:0: 'Cutoff23Plateau.exact_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff23Plateau.lean:112:0: 'Cutoff23Plateau.witness34_all_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff23Plateau.lean:113:0: 'Cutoff23Plateau.intercept_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff23Plateau.lean:114:0: 'Cutoff23Plateau.intercept_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Cutoff23Plateau.lean:115:0: 'Cutoff23Plateau.cutoff27_prefix_iff' depends on axioms: [propext, Quot.sound]
info: Cutoff23Plateau.lean:116:0: 'Cutoff23Plateau.drop_from_cutoff22' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [24/29] Built BlockInduction (13s)
info: ../lab/cutoff22-future/BlockInduction.lean:50:0: 'Cutoff22Block.all_words_of_blocks' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-future/BlockInduction.lean:51:0: 'Cutoff22Block.cutoff22_affine_of_blocks' depends on axioms: [propext, Quot.sound]
ℹ [26/29] Built Period78 (14s)
info: ../lab/cutoff22-lower/Period78.lean:115:0: 'Period78.modular' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:116:0: 'Period78.admissible' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:117:0: 'Period78.contains_step23' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:118:0: 'Period78.full_period' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:119:0: 'Period78.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:120:0: 'Period78.bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:121:0: 'Period78.endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:122:0: 'Period78.prefix_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:123:0: 'Period78.exact_of_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:124:0: 'Period78.exact_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:125:0: 'Period78.period78_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:126:0: 'Period78.maximizing_period_multiple' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:127:0: 'Period78.intercept_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:128:0: 'Period78.intercept_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-lower/Period78.lean:129:0: 'Period78.integer_band' depends on axioms: [propext, Quot.sound]
ℹ [28/29] Built Compression (2.9s)
info: ../lab/cutoff22-future/Compression.lean:196:0: 'Cutoff22Compression.pending_range' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:197:0: 'Cutoff22Compression.legal_iff' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:198:0: 'Cutoff22Compression.step_compress' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:199:0: 'Cutoff22Compression.reader_at_checkpoint' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:200:0: 'Cutoff22Compression.reader_step' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:201:0: 'Cutoff22Compression.compress_eq_of_bits' depends on axioms: [propext, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:202:0: 'Cutoff22Compression.identical_continuations' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:203:0: 'Cutoff22Compression.block_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: ../lab/cutoff22-future/Compression.lean:204:0: 'Cutoff22Compression.affine_of_compressed_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (29 jobs).
```

### A.2 `lake env lean -DwarningAsError=true VerifyAxioms.lean` (exit 0, 3.1 s). `fc /N` against `lab/out/lean_axioms.log`: `FC: no differences encountered`
```text
'Erdos142Patched.r_three_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.r_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.r_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.r_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.interval_length_le_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.interval_r_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.r_is_interval_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.zero_length_no_admissible' does not depend on any axioms
'Erdos142Patched.r_one_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.CutoffWindow.short_window' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.CutoffWindow.window_threshold' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.CutoffWindow.padded_admissible' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.CutoffWindow.count_padded_periods' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.CutoffWindow.density_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.CutoffWindow.density_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.CutoffWindow.density_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.relOne_refl' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.zero_answer_fails' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.relOne_zero_iff' depends on axioms: [propext, Quot.sound]
'Erdos142Patched.candidate_eventually_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos142Patched.class_nonempty' does not depend on any axioms
'Erdos142Patched.erdos_142_patched' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Erdos142Patched.erdos_142_patched_three' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

### A.3 `lake env lean VerifyFiniteAxioms.lean`
```text
'Erdos142Finite.period28_free_27' depends on axioms: [propext]
'Erdos142Finite.period28_fails_28' depends on axioms: [propext]
'Erdos142Finite.period28_ones' does not depend on any axioms
'Erdos142Finite.period52_free_51' depends on axioms: [propext]
'Erdos142Finite.period52_fails_52' depends on axioms: [propext]
'Erdos142Finite.period52_ones' does not depend on any axioms
'Erdos142Finite.r_4_7' depends on axioms: [propext]
'Erdos142Finite.r_4_8' depends on axioms: [propext]
'Erdos142Finite.r_4_6' depends on axioms: [propext]
'Erdos142Finite.r_5_9' depends on axioms: [propext]
```

### A.4 `lake env leanchecker <module>` in `lean/` (all exit 0, no output)
```text
IntervalMaximum 10.6 s | CutoffWindow 10.9 s | SaturationEndpoints 9.8 s | CertificateGap 19.9 s
Cutoff22Induction 10.6 s | Witness211 16.9 s | Compression 11.6 s | Cutoff23Plateau 12.6 s
BlockInduction 10.8 s | Period78 21.5 s | GapHistory 11.6 s | FiniteFrontier 16.4 s | Erdos142Patched 10.0 s
neon4-dossier/lean: Neon4Erdos142 12.9 s
```

### A.5 `neon4-dossier/lean/`

`lake build --wfail` (13 jobs, 11.9 s, exit 0):
```text
✔ [2/13] Built Neon4Erdos142.SoSBarrier (2.5s)
✔ [3/13] Built Neon4Erdos142.PatchedGrammarRefutation (2.5s)
✔ [4/13] Built Neon4Erdos142.Core (2.6s)
✔ [5/13] Built Neon4Erdos142.FormalAudit (3.5s)
✔ [6/13] Built Neon4Erdos142.Reductions (3.5s)
✔ [7/13] Built Neon4Erdos142.TranscriptUnstudiedAudits (3.5s)
✔ [8/13] Built Neon4Erdos142.Base5Saturation4 (3.5s)
✔ [9/13] Built Neon4Erdos142.Saturation (1.5s)
✔ [10/13] Built Neon4Erdos142.ExactWitnesses (2.5s)
✔ [11/13] Built Neon4Erdos142.Base4Saturation (2.6s)
✔ [12/13] Built Neon4Erdos142 (1.1s)
Build completed successfully (13 jobs).
```

`lake env lean VerifyAxioms.lean` (exit 0, 2.0 s):
```text
'Neon4Erdos142.validSubset_split_subadditive' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.validSubset_lipschitz_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.carryFree_product_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.saturation_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.saturation_16_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.tautology_exploit_unconstrained_asymptotic' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_eq_fc_of_ge_two' does not depend on any axioms
'Neon4Erdos142.oai_vs_fc_diverge_k0' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.oai_vs_fc_diverge_k1' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cyclic_defA_vs_defB_diverge_mod2' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.dyadic_telescoping_identity' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.pigeonhole_adjacent_ratio' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.monotone_grid_squeeze' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.exact_s3_16_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.cantorCrystal14_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.cantorCrystal14_blocks_all_27' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.carryFree_cantor_squared' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.base4SatAt_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.base4Bridge_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_pow4_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_theta_sqrt_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.sos2_moment_matrix_psd' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.sos2_sa2_blindness_barrier' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.sa2_full_four_sevenths_barrier' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.saturation4_quadratic_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.base5Sat4_isMaximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.opposite_erdos_142_k4_pow5_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Neon4Erdos142.nat_log2_truncation_not_harmless_for_relOne' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_no_interior_ge4' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_only_boundary_four' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.holographic_membrane_four_achievable' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.midpoint_erosion_one_step_collapse' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.xor_shift_odd_popcount_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.odd_popcount_count_even' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.parity_split_perm_monotone_3ap_free' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.parity_locked_mod4_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.klein_bottle_half_interval_valid' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.braid_step_ge2_parity_split' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.omega_dual_fiber_3ap_free' depends on axioms: [propext, Quot.sound]
'Neon4Erdos142.syndetic_gap_size_lb' depends on axioms: [propext, Quot.sound]
```

`lake env lean NegativeTamperTest.lean` (exit 1, required):
```text
NegativeTamperTest.lean:12:2: error: Tactic `decide` proved that the proposition
  Neon4Erdos142.checkSatCertBool 17 Neon4Erdos142.satWitness16 Neon4Erdos142.cert16 = true
is false
```

### A.6 Single-file compiles of `lab/` and `grok-dossier/` files (`lean -DwarningAsError=true -o`)

`CosetCounterexample`:
```text
'CosetCounterexample.cyclic_capacities' depends on axioms: [propext]
'CosetCounterexample.all_seven_cosets' depends on axioms: [propext]
'CosetCounterexample.seven_bad_and_good' depends on axioms: [propext]
'CosetCounterexample.exact_order' depends on axioms: [propext]
'CosetCounterexample.heisenberg_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CosetCounterexample.four_capacities' depends on axioms: [propext]
'CosetCounterexample.order_four_cosets' depends on axioms: [propext, Classical.choice, Quot.sound]
'CosetCounterexample.heisenberg_four_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`CosetRelaxation`:
```text
'CosetRelaxation.five_cycle' depends on axioms: [propext, Quot.sound]
'CosetRelaxation.family_of_five_cycles' depends on axioms: [propext, Quot.sound]
'CosetRelaxation.affine_injective' depends on axioms: [propext]
'CosetRelaxation.affine_four_and_five' depends on axioms: [propext, Quot.sound]
```

`CutoffDoubling`:
```text
'CutoffDoubling.dyadicChain' depends on axioms: [propext, Quot.sound]
'CutoffDoubling.withinWindow' depends on axioms: [propext, Quot.sound]
```

`CyclicDensity`:
```text
'CyclicDensity.periodic_upper' depends on axioms: [propext, Quot.sound]
'CyclicDensity.word19_free' depends on axioms: [propext, Quot.sound]
'CyclicDensity.sharp_over_all_periods' depends on axioms: [propext, Quot.sound]
```

`Debug`:
```text
5
5
false
false
5
56
```

`FiveTerm`:
```text
'HeisenbergFive.decode_encode' depends on axioms: [propext]
'HeisenbergFive.heisenberg_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.heisenberg_witness_free' depends on axioms: [propext]
'HeisenbergFive.heisenberg_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.abelian_maximum' depends on axioms: [propext]
```

`FiveTermCutoffs`:
```text
'FiveTermCutoffs.sharp19_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.sharp94_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.cutoff7_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.cutoff25_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.word25_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.word27_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'FiveTermCutoffs.repetition_free' depends on axioms: [propext, Quot.sound]
```

`FiveTermIncrements`:
```text
'HeisenbergFive.supportMask_eq_iff' depends on axioms: [propext, Quot.sound]
'HeisenbergFive.testBit_supportMask' depends on axioms: [propext, Quot.sound]
'HeisenbergFive.mem_supports' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.support_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.supports_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.support_multiplicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.fourth_power' depends on axioms: [propext]
'HeisenbergFive.eighth_power' depends on axioms: [propext]
'HeisenbergFive.order_eight_iff' depends on axioms: [propext]
'HeisenbergFive.mem_increments' depends on axioms: [propext]
'HeisenbergFive.increment_count' does not depend on any axioms
'HeisenbergFive.inverse_both_sides' depends on axioms: [propext]
'HeisenbergFive.commutator_formula' depends on axioms: [propext]
'HeisenbergFive.commutator_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'HeisenbergFive.central_count' does not depend on any axioms
'HeisenbergFive.central_products' depends on axioms: [propext]
'HeisenbergFive.central_inverses' depends on axioms: [propext]
'HeisenbergFive.five_distinct_iff' depends on axioms: [propext]
'HeisenbergFive.mem_orderedParameters' depends on axioms: [propext, Quot.sound]
'HeisenbergFive.ordered_count' does not depend on any axioms
'HeisenbergFive.orderedParameters_nodup' depends on axioms: [propext, Quot.sound]
'HeisenbergFive.orderedWords_exact' depends on axioms: [propext, Quot.sound]
'HeisenbergFive.word_injective' depends on axioms: [propext]
```

`GrokFinite`:
```text
(no output)
```

`GrokWitness`:
```text
(no output)
```

`LocalWindows`:
```text
'SparseSteps.sevenWindow' depends on axioms: [propext]
'SparseSteps.sevenPeriodic' depends on axioms: [propext]
'SparseSteps.rejectedMask' depends on axioms: [propext]
'SparseSteps.ninePeriodic' depends on axioms: [propext]
```

`OneThreeDensity`:
```text
'SparseSteps.OneThree.finite_upper' depends on axioms: [propext, Quot.sound]
'SparseSteps.OneThree.witness_legal' depends on axioms: [propext, Quot.sound]
'SparseSteps.OneThree.maximum_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.boundary_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.maximum_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.rejected_word_fails' depends on axioms: [propext]
'SparseSteps.OneThree.maximum_at_multiples' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.density_four_sevenths' depends on axioms: [propext, Classical.choice, Quot.sound]
'SparseSteps.OneThree.sharp_boundary' depends on axioms: [propext, Quot.sound]
```

`ReturnCone`:
```text
'Comb042.outside_reach' depends on axioms: [propext, Quot.sound]
'Comb042.agree_in_return_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.return_locality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.return_at_40' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.boundary_defect_at_four' does not depend on any axioms
```

`RosenbergAP3`:
```text
'RosenbergAP3.term_lower' does not depend on any axioms
'RosenbergAP3.term_eq_iff' does not depend on any axioms
'RosenbergAP3.total_lower' depends on axioms: [propext]
'RosenbergAP3.total_eq_iff' depends on axioms: [propext, Quot.sound]
'RosenbergAP3.deleting_hit_lowers' depends on axioms: [propext, Quot.sound]
```

`StrictPrefix28`:
```text
'Cutoff28.strictBound_to_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.legal_suffix' depends on axioms: [propext, Quot.sound]
'Cutoff28.score_append' depends on axioms: [propext, Quot.sound]
'Cutoff28.cutoff28_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.cutoff28_interval_from_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cutoff28.periodic_upper_from_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`TamperMustFail`:
```text
grok-dossier/lean-core/TamperMustFail.lean:4:45: error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (GrokFinite.rk 3 9 = 6) = true → decide (GrokFinite.rk 3 9 = 6) = true
```

`WalkRankings`:
```text
'Comb042.supportRows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.cantorObservables' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.uniqueMaxReturn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.participationRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.secondMomentRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.uniqueMinima' depends on axioms: [propext, Classical.choice, Quot.sound]
'Comb042.checkedWalk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### A.7 Ad-hoc tamper test for `lean/` (my own file, outside the repository; exit 1 as required)
Source: `import FiniteFrontier`, `open Erdos142Finite`, `set_option maxRecDepth 100000`, then `theorem tamper_r47 : r 4 7 = 6 := by decide`, `theorem tamper_free28 : cyclicFreeUpTo 28 period28 = true := by decide`, `theorem tamper_free52 : cyclicFreeUpTo 52 period52 = true := by decide`.
```text
<scratch>/TamperFinite.lean:4:37: error: Tactic `decide` proved that the proposition
  r 4 7 = 6
is false
<scratch>/TamperFinite.lean:5:64: error: Tactic `decide` proved that the proposition
  cyclicFreeUpTo 28 period28 = true
is false
<scratch>/TamperFinite.lean:6:64: error: Tactic `decide` proved that the proposition
  cyclicFreeUpTo 52 period52 = true
is false
```

### A.8 Native replays

`lake build cutoff22_replay replay_blocks` (exit 0, 8.1 s):
```text
✔ [2/7] Built Cutoff22Replay (2.1s)
✔ [3/7] Built ReplayBlocks (2.1s)
✔ [4/7] Built Cutoff22Replay:c.o (2.8s)
✔ [5/7] Built ReplayBlocks:c.o (2.8s)
✔ [6/7] Built replay_blocks:exe (2.5s)
✔ [7/7] Built cutoff22_replay:exe (2.6s)
Build completed successfully (7 jobs).
```

`replay_blocks` on the decompressed certificates (cutoff 22 took 157.6 s and printed the first line; the file below was written by the background run that continued with 26, 25, 24; cutoff 23 was a separate run):
```text
exit=0  secs=157.6161839
VERIFIED D=22 p=16 q=39 max=236 checkpoints=1130075 checked=811806470 leaves=1654840
c26 exit=0 secs=148.1342 :: VERIFIED D=26 p=11 q=27 max=166 checkpoints=291 checked=687207046 leaves=384
c25 exit=0 secs=154.3810101 :: VERIFIED D=25 p=11 q=27 max=166 checkpoints=1986 checked=702973950 leaves=2123
c24 exit=0 secs=155.9170841 :: VERIFIED D=24 p=11 q=27 max=166 checkpoints=12079 checked=783566363 leaves=14428

[exited with code 0]
c23 exit=0 secs=194.450259 :: VERIFIED D=23 p=11 q=27 max=166 checkpoints=154591 checked=1072566147 leaves=187904
```

Controls:
```text
Passed 18 native Lean controls.
VERIFIED D=1 p=3 q=4 max=3 checkpoints=1 checked=4 leaves=1
8 malformed or false certificates rejected
```

## Appendix B. Every definition and theorem header (exact text, with line numbers)
Generated by a script from the snapshot. Definitions (`def`, `abbrev`, `structure`, `inductive`, `instance`) are shown with their body up to the first blank line or 14 lines (`...` marks a cut); theorems and lemmas are shown up to `:=`. Private declarations are included. Docstrings and proofs are not.
```lean
#### lean/Erdos142Patched.lean
L24: def APFreeList (k : Nat) (S : List Nat) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i < k, a + i * d ∈ S) → False
L30: noncomputable def r : Nat → Nat → Nat
  | _, 0 => 0
  | k, N + 1 =>
      if ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x < N + 1) ∧ APFreeList k S ∧ S.length = r k N + 1
        then r k N + 1
        else r k N
L38: theorem r_one {k : Nat} (hk : 2 ≤ k) : r k 1 = 1
L58: theorem r_three_one : r 3 1 = 1
L60: theorem r_le_succ (k n : Nat) : r k n ≤ r k (n + 1)
L64: theorem r_pos {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) : 0 < r k n
L77: def RelOne (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 2 ≤ m → ∃ N₀ : Nat, ∀ N ≥ N₀,
    (m - 1) * g N ≤ m * f N ∧ m * f N ≤ (m + 1) * g N
L81: theorem relOne_refl (f : Nat → Nat) : RelOne f f
L89: theorem zero_answer_fails : ¬ RelOne (fun _ => 1) (fun _ => 0)
L97: theorem relOne_zero_iff (f : Nat → Nat) :
    RelOne f (fun _ => 0) ↔ ∃ n₀, ∀ n ≥ n₀, f n = 0
L110: theorem candidate_eventually_pos {k : Nat} {g : Nat → Nat} (hk : 2 ≤ k)
    (h : RelOne (r k) g) : ∃ n₀, ∀ n ≥ n₀, 0 < g n
L123: inductive Formula where
  | var : Formula
  | const : Nat → Formula
  | add : Formula → Formula → Formula
  | sub : Formula → Formula → Formula
  | mul : Formula → Formula → Formula
  | div : Formula → Formula → Formula
  | pow : Formula → Formula → Formula
  | log : Formula → Formula
L135: def Formula.eval : Formula → Nat → Nat
  | .var, N => N
  | .const c, _ => c
  | .add f g, N => f.eval N + g.eval N
  | .sub f g, N => f.eval N - g.eval N
  | .mul f g, N => f.eval N * g.eval N
  | .div f g, N => f.eval N / g.eval N
  | .pow f g, N => f.eval N ^ g.eval N
  | .log f, N => Nat.log2 (f.eval N)
L146: def candLogPow (c : Nat) : Formula := .div .var (.pow (.log .var) (.const c))
L149: theorem class_nonempty : ∃ g : Formula, ∀ N, g.eval N = N
L158: theorem erdos_142_patched (k : Nat) (hk : 3 ≤ k) :
    ∃ g : Formula, RelOne (fun N => r k N) (fun N => g.eval N)
L163: theorem erdos_142_patched_three :
    ∃ g : Formula, RelOne (fun N => r 3 N) (fun N => g.eval N)

#### lean/IntervalMaximum.lean
L8: def IntervalAdmissible (k N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < N) ∧ APFreeList k S
L12: private theorem erase_endpoint {k N : Nat} {S : List Nat}
    (h : IntervalAdmissible k (N + 1) S) : IntervalAdmissible k N (S.erase N)
L23: theorem interval_length_le_r (k N : Nat) (S : List Nat)
    (h : IntervalAdmissible k N S) : S.length ≤ r k N
L43: theorem interval_r_attained {k : Nat} (hk : 1 ≤ k) (N : Nat) :
    ∃ S : List Nat, IntervalAdmissible k N S ∧ S.length = r k N
L61: theorem r_is_interval_maximum {k : Nat} (hk : 1 ≤ k) (N : Nat) :
    (∃ S : List Nat, IntervalAdmissible k N S ∧ S.length = r k N) ∧
    (∀ S : List Nat, IntervalAdmissible k N S → S.length ≤ r k N)
L67: theorem zero_length_no_admissible (N : Nat) (S : List Nat) :
    ¬ IntervalAdmissible 0 N S
L72: theorem r_one_term (N : Nat) : r 1 N = 0

#### lean/CutoffWindow.lean
L9: def sites (w : List Bool) : List Nat :=
  (List.range w.length).filter fun i => w[i]? == some true
L12: theorem mem_sites {w : List Bool} {i : Nat} : i ∈ sites w ↔ w[i]? = some true
L19: private theorem get_occupied_lt {w : List Bool} {x : Nat} (h : w[x]? = some true) :
    x < w.length
L23: theorem short_window {k D : Nat} {w : List Bool} (hk : 2 ≤ k)
    (short : w.length ≤ (k-1)*(D+1)) :
    CutoffDensity.Admissible k D w ↔ APFreeList k (sites w)
L39: def periodicWord (S : List Nat) (period n : Nat) : List Bool :=
  (List.range n).map fun i => S.contains (i % period)
L42: theorem periodic_at {S : List Nat} {p n i : Nat} :
    (periodicWord S p n)[i]? = some true ↔ i < n ∧ i % p ∈ S
L47: theorem padded_admissible {k D L : Nat} {S : List Nat} (h : IntervalAdmissible k L S)
    (n : Nat) : CutoffDensity.Admissible k D (periodicWord S (L+D) n)
L63: theorem window_threshold {k D n : Nat} (hk : 2 ≤ k) :
    (∀ w : List Bool, w.length = n → CutoffDensity.Admissible k D w →
      APFreeList k (sites w)) ↔ n ≤ (k-1)*(D+1)
L90: private theorem period_count {S : List Nat} {p : Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) : (periodicWord S p p).count true = S.length
L108: theorem count_periods {p : Nat} {S : List Nat} (distinct : S.Nodup)
    (bound : ∀ x ∈ S, x < p) (q : Nat) :
    (periodicWord S p (q*p)).count true = q*S.length
L121: theorem count_padded_periods {k D L : Nat} {S : List Nat} (h : IntervalAdmissible k L S)
    (q : Nat) : (periodicWord S (L+D) (q*(L+D))).count true = q*S.length
L125: private theorem sites_nodup (w : List Bool) : (sites w).Nodup
L128: private theorem sites_count (w : List Bool) : w.count true = (sites w).length
L138: private theorem block_bound {k D L q : Nat} (hk : 2 ≤ k) (short : L ≤ (k-1)*(D+1))
    {w : List Bool} (len : w.length = q*L) (legal : CutoffDensity.Admissible k D w) :
    w.count true ≤ q*r k L
L167: private theorem cancel_error {u v e q : Nat} (hq : 0 < q)
    (bound : ((e+1)*u)*q ≤ ((e+1)*v+e)*q) : u ≤ v
L178: theorem density_lower_of_period {k D p a b : Nat} {S : List Nat} (hp : 0 < p)
    (distinct : S.Nodup) (bound : ∀ x ∈ S, x < p)
    (legal : ∀ n, CutoffDensity.Admissible k D (periodicWord S p n))
    (density : CutoffDensity.IsDensity k D a b) : b*S.length ≤ a*p
L198: theorem density_lower {k D L a b : Nat} (hk : 1 ≤ k) (hp : 0 < L+D)
    (density : CutoffDensity.IsDensity k D a b) : b*r k L ≤ a*(L+D)
L205: theorem density_upper {k D L a b : Nat} (hk : 2 ≤ k) (hL : 0 < L)
    (short : L ≤ (k-1)*(D+1)) (density : CutoffDensity.IsDensity k D a b) :
    a*L ≤ b*r k L
L225: theorem density_sandwich {k D n m a b : Nat} (hk : 2 ≤ k)
    (hp : 0 < n+D) (hm : 0 < m) (short : m ≤ (k-1)*(D+1))
    (density : CutoffDensity.IsDensity k D a b) :
    b*r k n ≤ a*(n+D) ∧ a*m ≤ b*r k m

#### lean/SaturationEndpoints.lean
L8: def MaximalFree (k N : Nat) (S : List Nat) : Prop :=
  IntervalAdmissible k N S ∧ ∀ x < N, x ∉ S → ¬ APFreeList k (x :: S)
L12: private theorem completed {k : Nat} {S : List Nat} {x : Nat}
    (free : APFreeList k S) (blocked : ¬ APFreeList k (x :: S)) :
    ∃ a d i : Nat, 0 < d ∧ i < k ∧ x = a+i*d ∧ ∀ j < k, a+j*d ∈ x :: S
L30: theorem missing_endpoint {k N : Nat} (hk : 4 ≤ k) {S : List Nat}
    (h : MaximalFree k N S) {x : Nat} (hx : x < N) (absent : x ∉ S) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ x+v = 2*u
L57: theorem interval_covered {k N : Nat} (hk : 4 ≤ k) {S : List Nat}
    (h : MaximalFree k N S) {x : Nat} (hx : x < N) :
    ∃ u ∈ S, ∃ v ∈ S, x+v = 2*u
L65: private def candidates (centres ends : List Nat) : List Nat :=
  centres.flatMap (fun u => ends.map (fun v => 2*u-v))
L68: private theorem candidate_length (centres ends : List Nat) :
    (candidates centres ends).length = centres.length * ends.length
L76: private theorem mem_candidates {centres ends : List Nat} {u v x : Nat}
    (hu : u ∈ centres) (hv : v ∈ ends) (eq : x+v = 2*u) :
    x ∈ candidates centres ends
L82: theorem square_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S) :
    N ≤ S.length * S.length
L92: theorem parity_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S)
    (b : Nat) :
    ((List.range N).filter (fun x => x%2 == b)).length ≤
      S.length * (S.filter (fun v => v%2 == b)).length
L108: private theorem parity_partition (S : List Nat) :
    (S.filter (fun x => x%2 == 0)).length + (S.filter (fun x => x%2 == 1)).length =
    S.length
L117: private theorem range_parity_lower (N b : Nat) (hb : b < 2) :
    N/2 ≤ ((List.range N).filter (fun x => x%2 == b)).length
L137: theorem odd_size_bound {k N : Nat} (hk : 4 ≤ k) {S : List Nat} (h : MaximalFree k N S)
    (odd : S.length%2 = 1) : N ≤ S.length * (S.length-1) + 1
L153: theorem minimum_six {k N : Nat} (hk : 4 ≤ k) (hN : 22 ≤ N) {S : List Nat}
    (h : MaximalFree k N S) : 6 ≤ S.length
L165: theorem three_term_boundary :
    MaximalFree 3 3 [0,2] ∧ ¬ (∃ u ∈ [0,2], ∃ v ∈ [0,2], 1 + v = 2*u)

#### lean/CertificateGap.lean
L6: private theorem split_length (S : List Nat) (m : Nat) :
    (S.filter (· < m)).length + (S.filter (m ≤ ·)).length = S.length
L16: theorem r_subadditive {k : Nat} (hk : 1 ≤ k) (m n : Nat) :
    r k (m+n) ≤ r k m + r k n
L54: theorem floor_gain {p q offset block gain : Nat} (hq : 0 < q)
    (slope : gain*q ≤ p*block) (n : Nat) :
    (p*n+offset)/q + gain ≤ (p*(n+block)+offset)/q
L64: theorem row_gap {p q offset : Nat} (hq : 0 < q) (slope : 54*q ≤ p*211)
    (cert : ∀ n, r 3 n ≤ (p*n+offset)/q) (block : r 3 211 ≤ 43) (n : Nat) :
    r 3 (n+211) + 11 ≤ (p*(n+211)+offset)/q
L74: theorem cutoff22_affine_crossover (n : Nat) :
    16 * (13*n+178) ≤ 31 * (7*n+82) ↔ 34 ≤ n
L79: theorem cutoff22_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (13*n+178)/31 < (7*n+82)/16) ↔ 78 ≤ N
L98: theorem cutoff22_round5_affine (n : Nat) :
    (31 * (18*n+248) ≤ 43 * (13*n+178) ↔ 34 ≤ n) ∧
    (31 * (18*n+248) = 43 * (13*n+178) ↔ n = 34)
L104: theorem cutoff22_round5_dominates (n : Nat) :
    (18*n+248)/43 ≤ (13*n+178)/31
L108: theorem cutoff22_round5_first_strict :
    (∀ n : Nat, n < 65 → (18*n+248)/43 = (13*n+178)/31) ∧
    (18*65+248)/43 = 32 ∧ (13*65+178)/31 = 33
L119: theorem cutoff22_round5_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (18*n+248)/43 < (13*n+178)/31) ↔ 1325 ≤ N
L137: theorem density_upper_of_affine {k D a b p q C : Nat}
    (density : CutoffDensity.IsDensity k D a b)
    (cert : ∀ w, CutoffDensity.Admissible k D w → q*w.count true ≤ p*w.length+C) :
    a*q ≤ b*p
L166: def four22Residues : List Nat := [0, 3, 11, 13, 14, 16, 17, 18, 23, 24, 25]
L169: private theorem four22_modular : ∀ x : Fin 27, ∀ j : Fin 22,
    ¬ ∀ i : Fin 4, (x.val+i.val*(j.val+1))%27 ∈ four22Residues
L174: theorem four22_period_admissible (n : Nat) :
    CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord four22Residues 27 n)
L185: theorem four22_density_bracket {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    (cert : ∀ w, CutoffDensity.Admissible 4 22 w → 55*w.count true ≤ 23*w.length+318) :
    11*b ≤ 27*a ∧ 55*a ≤ 23*b
L200: theorem four22_bracket_arithmetic :
    (23/55 : Rat) < 18/43 ∧ (18/43 : Rat) - 23/55 = 1/2365 ∧
    (11/27 : Rat) < 23/55 ∧ (23/55 : Rat) - 11/27 = 16/1485
L217: theorem cutoff22_23_55_affine (n : Nat) :
    (43 * (23*n+318) ≤ 55 * (18*n+248) ↔ 34 ≤ n) ∧
    (43 * (23*n+318) = 55 * (18*n+248) ↔ n = 34)
L223: theorem cutoff22_23_55_first_strict :
    (∀ n : Nat, n < 77 → (23*n+318)/55 = (18*n+248)/43) ∧
    (23*77+318)/55 = 37 ∧ (18*77+248)/43 = 38
L233: theorem cutoff22_23_55_dominates (n : Nat) :
    (23*n+318)/55 ≤ (18*n+248)/43
L241: theorem cutoff22_23_55_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (23*n+318)/55 < (18*n+248)/43) ↔ 2345 ≤ N
L254: def cutoff22Witness34 : List Bool :=
  (List.range 34).map fun i =>
    [1, 2, 3, 5, 6, 8, 9, 14, 15, 16, 18, 19, 25, 26, 27, 29, 30, 32, 33, 34].contains (i+1)
L259: theorem cutoff22_witness34 :
    cutoff22Witness34.length = 34 ∧ cutoff22Witness34.count true = 20 ∧
    CutoffDensity.Admissible 4 22 cutoff22Witness34
L272: def Cutoff22LineHolds (p q c : Nat) : Prop :=
  ∀ n (w : List Bool), w.length = n → CutoffDensity.Admissible 4 22 w →
    q * w.count true ≤ p * n + c
L276: theorem cutoff22_intercept_necessary {p q c : Nat} (bound : Cutoff22LineHolds p q c) :
    q * 20 ≤ p * 34 + c
L281: private theorem cutoff22_sharp_intercept {p q C : Nat} (touch : q * 20 = p * 34 + C)
    (bound : Cutoff22LineHolds p q C) (c : Nat) : Cutoff22LineHolds p q c ↔ C ≤ c
L292: theorem cutoff22_four_sharp_intercepts (c : Nat) :
    (Cutoff22LineHolds 7 16 82 → (Cutoff22LineHolds 7 16 c ↔ 82 ≤ c)) ∧
    (Cutoff22LineHolds 13 31 178 → (Cutoff22LineHolds 13 31 c ↔ 178 ≤ c)) ∧
    (Cutoff22LineHolds 18 43 248 → (Cutoff22LineHolds 18 43 c ↔ 248 ≤ c)) ∧
    (Cutoff22LineHolds 23 55 318 → (Cutoff22LineHolds 23 55 c ↔ 318 ≤ c))

#### lean/Cutoff22Induction.lean
L8: abbrev History := Nat → Prop
L10: def initial : History := fun a => a = 0
L12: def advance (h : History) (g : Nat) : History :=
  fun a => a = 0 ∨ (a < 66 ∧ ∃ i, h i ∧ a = g+i)
L15: def Legal (h : History) (g : Nat) : Prop :=
  ∀ d, g ≤ d → d ≤ 22 → ¬ (h (d-g) ∧ h (2*d-g) ∧ h (3*d-g))
L18: structure Closed (label : History → Nat → Prop) (p q M : Nat) : Prop where
  initialLabel : ∃ s, label initial s ∧ q ≤ p+s
  bounded : ∀ h s, label h s → s ≤ M
  transition : ∀ h s t, label h s → p*t < s → Legal h (t+1) →
    ∃ u, label (advance h (t+1)) u ∧ s+q ≤ u+p*(t+1)
L24: private def At (w : List Bool) (i : Nat) : Prop := w[i]? = some true
L26: private theorem tail_admissible {b : Bool} {w : List Bool}
    (ok : CutoffDensity.Admissible 4 22 (b::w)) : CutoffDensity.Admissible 4 22 w
L36: private def Embedded (w : List Bool) (t : Nat) (h : History) : Prop :=
  ∀ i, h i → At w (t+i)
L39: private theorem legal_of_embedded {w : List Bool} {t : Nat} {h : History}
    (embed : Embedded w t h) (ok : CutoffDensity.Admissible 4 22 (true::w)) :
    Legal h (t+1)
L57: private theorem advance_embedded {w : List Bool} {t : Nat} {h : History}
    (embed : Embedded w t h) : Embedded (true::w) 0 (advance h (t+1))
L64: private def Invariant (label : History → Nat → Prop) (p q : Nat) (w : List Bool) : Prop :=
  q*w.count true ≤ p*w.length ∨ ∃ t h s, label h s ∧ Embedded w t h ∧
    q*w.count true+p*t ≤ p*w.length+s
L71: theorem all_words {label : History → Nat → Prop} {p q M : Nat}
    (cert : Closed label p q M) (w : List Bool) (ok : CutoffDensity.Admissible 4 22 w) :
    q*w.count true ≤ p*w.length+M
L115: abbrev Row := List Nat × Nat
L117: def ages (row : Row) : History := fun a => a ∈ row.1
L119: def nextAges (r : Row) (g : Nat) : List Nat :=
  0 :: ((r.1.map (g+·)).filter (· < 66))
L122: def gapLegal (r : Row) (g : Nat) : Bool :=
  (List.range 22).all fun i =>
    let d := i+1
    !(g ≤ d && r.1.contains (d-g) && r.1.contains (2*d-g) && r.1.contains (3*d-g))
L127: def checkRows (rows : List Row) (p q M : Nat) : Bool :=
  rows.any (fun r => r.1 == [0] && q ≤ p+r.2) &&
  rows.all fun r => r.2 ≤ M && (List.range r.2).all fun t =>
    !(p*t < r.2 && gapLegal r (t+1)) ||
      rows.any fun u => u.1 == nextAges r (t+1) && r.2+q ≤ u.2+p*(t+1)
L133: private def Listed (rows : List Row) (h : History) (s : Nat) : Prop :=
  ∃ r ∈ rows, h = ages r ∧ s = r.2
L136: theorem closed_of_check {rows : List Row} {p q M : Nat} (hp : 0 < p)
    (checked : checkRows rows p q M = true) : Closed (Listed rows) p q M
L171: def threeRows : List Row := [([0],1),([0,1],2),([0,1,2],3)]
L173: theorem calibrated_upper (w : List Bool) (ok : CutoffDensity.Admissible 4 22 w) :
    4*w.count true ≤ 3*w.length+3
L177: theorem calibrated_reject : checkRows (threeRows.take 2) 3 4 3 = false
L179: theorem density_of_closed {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    {label : History → Nat → Prop} (cert : Closed label 23 55 318) :
    11*b ≤ 27*a ∧ 55*a ≤ 23*b

#### lean/Cutoff23Plateau.lean
L10: def residues : List Nat := [0,1,2,4,5,7,8,9,15,17,19]
L12: abbrev word (n : Nat) := CutoffWindow.periodicWord residues 27 n
L15: theorem modular : ∀ a : Fin 27, ∀ e : Fin 26,
    ¬ ∀ i : Fin 4, (a.val+i.val*(e.val+1))%27 ∈ residues
L18: theorem admissible (n : Nat) : CutoffDensity.Admissible 4 26 (word n)
L27: theorem prefix_lower (n : Nat) : 11*n ≤ 27*(word n).count true
L42: def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 4 D w → 27*w.count true ≤ 11*w.length+c
L45: theorem affine {D : Nat} (lo : 23 ≤ D) (upper : Upper 23 166) : Upper D 166
L49: theorem exact_of_upper {D : Nat} (lo : 23 ≤ D) (hi : D ≤ 26) (upper : Upper 23 166) :
    CutoffDensity.IsDensity 4 D 11 27
L57: theorem witness34_all_cutoffs (D : Nat) :
    CutoffDensity.Admissible 4 D CertificateGap.cutoff22Witness34
L66: theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 166 ≤ c
L74: theorem intercept_sharp {D : Nat} (lo : 23 ≤ D) (upper : Upper 23 166)
    (c : Nat) : Upper D c ↔ 166 ≤ c
L84: theorem cutoff27_prefix_iff (n : Nat) :
    CutoffDensity.Admissible 4 27 (word n) ↔ n ≤ 81
L105: theorem drop_from_cutoff22 : (16/39 : Rat) - 11/27 = 1/351

#### lean/GapHistory.lean
L8: def history (w : List Bool) (age : Nat) : Prop :=
  ∃ i, i + age + 1 = w.length ∧ w[i]? = some true
L11: def avoidsFour (D : Nat) (H : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → d ≤ D → ¬ (H a ∧ H (a+d) ∧ H (a+2*d) ∧ H (a+3*d))
L15: theorem history_iff {D : Nat} {w : List Bool} :
    avoidsFour D (history w) ↔ CutoffDensity.Admissible 4 D w
L41: def advance (g : Nat) (H : Nat → Prop) (a : Nat) : Prop :=
  a = 0 ∨ (g ≤ a ∧ H (a-g))
L45: def permits (D g : Nat) (H : Nat → Prop) : Prop :=
  ∀ d, g ≤ d → d ≤ D → ¬ (H (d-g) ∧ H (2*d-g) ∧ H (3*d-g))
L50: theorem permits_candidates {D g : Nat} {H : Nat → Prop} :
    permits D g H ↔ ∀ a, a+g ≤ D → ¬ (H a ∧ H (2*a+g) ∧ H (3*a+2*g))
L62: theorem advance_iff {D g : Nat} {H : Nat → Prop} (positive : 0 < g) :
    avoidsFour D (advance g H) ↔ avoidsFour D H ∧ permits D g H
L93: def appendGap (w : List Bool) (g : Nat) : List Bool :=
  w ++ (List.replicate (g-1) false ++ [true])
L96: private theorem occupied_appendGap {w : List Bool} {g i : Nat} (hg : 0 < g) :
    (appendGap w g)[i]? = some true ↔ w[i]? = some true ∨ i + 1 = w.length + g
L116: theorem history_appendGap {w : List Bool} {g a : Nat} (hg : 0 < g) :
    history (appendGap w g) a ↔ advance g (history w) a
L132: theorem admissible_appendGap {D g : Nat} {w : List Bool} (hg : 0 < g) :
    CutoffDensity.Admissible 4 D (appendGap w g) ↔
      CutoffDensity.Admissible 4 D w ∧ permits D g (history w)
L140: theorem permits_congr {D g : Nat} {H J : Nat → Prop} (positive : 0 < g)
    (agree : ∀ a, a < 3*D → (H a ↔ J a)) : permits D g H ↔ permits D g J
L150: def trim (depth : Nat) (H : Nat → Prop) (a : Nat) : Prop := a < depth ∧ H a
L154: theorem successor_trim (depth g : Nat) (H : Nat → Prop) :
    trim depth (advance g (trim depth H)) = trim depth (advance g H)
L167: private theorem realize (n : Nat) (H : Nat → Prop) (bounded : ∀ a, H a → a < n) :
    ∃ w : List Bool, w.length = n ∧ history w = H
L185: theorem one_less_age_insufficient {D : Nat} (large : 0 < D) :
    ∃ u v : List Bool, u.length = 3*D ∧ v.length = 3*D ∧ history u 0 ∧ history v 0 ∧
      CutoffDensity.Admissible 4 D u ∧ CutoffDensity.Admissible 4 D v ∧
      (∀ a, a < 3*D-1 → (history u a ↔ history v a)) ∧
      ¬ CutoffDensity.Admissible 4 D (appendGap u 1) ∧
      CutoffDensity.Admissible 4 D (appendGap v 1)

#### lean/FiniteFrontier.lean
L21: def cyclicFreeUpTo (D : Nat) (w : List Bool) : Bool :=
  (List.range w.length).all fun a =>
    (List.range (D + 1)).all fun d =>
      d == 0 || !(w[a]! && w[(a + d) % w.length]! && w[(a + 2 * d) % w.length]!)
L27: def period28 : List Bool :=
  [true, true, false, true, true, false, false, false, false, true, true, false,
   true, true, false, false, false, false, false, false, false, false, false, false,
   false, false, false, false]
L33: def period52 : List Bool :=
  [true, true, false, true, false, false, false, true, true, false, true, false,
   false, false, false, false, false, false, true, false, false, false, false, false,
   false, false, false, false, false, false, false, false, true, false, false, false,
   false, true, true, false, false, true, false, true, false, false, false, false,
   false, false, false, false]
L40: theorem period28_free_27 : cyclicFreeUpTo 27 period28 = true
L41: theorem period28_fails_28 : cyclicFreeUpTo 28 period28 = false
L42: theorem period28_ones : period28.count true = 8
L43: theorem period28_density : 8 * 7 = 2 * 28
L45: theorem period52_free_51 : cyclicFreeUpTo 51 period52 = true
L46: theorem period52_fails_52 : cyclicFreeUpTo 52 period52 = false
L47: theorem period52_ones : period52.count true = 12
L48: theorem period52_density : 12 * 13 = 3 * 52
L52: def bit (mask i : Nat) : Bool := mask.testBit i
L55: def apFreeMask (k N mask : Nat) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun d =>
      d == 0 || decide (N ≤ a + (k - 1) * d) ||
        !((List.range k).all fun i => bit mask (a + i * d))
L61: def maskSize (N mask : Nat) : Nat :=
  (List.range N).foldl (fun c i => if bit mask i then c + 1 else c) 0
L65: def r (k N : Nat) : Nat :=
  ((List.range (2 ^ N)).filter (apFreeMask k N)).foldl
    (fun best mask => max best (maskSize N mask)) 0
L70: theorem r_4_7 : r 4 7 = 5
L72: theorem r_4_8 : r 4 8 = 6
L74: theorem r_4_6 : r 4 6 = 5
L76: theorem r_5_9 : r 5 9 = 8

#### lean/Debug.lean

#### lab/atlas_review_20261130/CutoffDensity.lean
L7: def Admissible (k D : Nat) (w : List Bool) : Prop :=
  ∀ start d : Nat, 0 < d → d ≤ D →
    ¬ (∀ j : Fin k, w[start + j.val * d]? = some true)
L11: theorem admissible_smaller_cutoff {k d D : Nat} {w : List Bool}
    (h : Admissible k D w) (le : d ≤ D) : Admissible k d w
L19: def IsDensity (k D a b : Nat) : Prop :=
  0 < b ∧ ∀ t : Nat, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (∀ w : List Bool, w.length = n → Admissible k D w →
      t * (b * w.count true) ≤ t * (a * n) + b * n) ∧
    (∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      t * (a * n) ≤ t * (b * w.count true) + b * n)
L28: theorem of_finite_bounds {k D a b upperError lowerError : Nat} (hb : 0 < b)
    (upper : ∀ w, Admissible k D w → b * w.count true ≤ a * w.length + upperError)
    (lower : ∀ n, ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      a * n ≤ b * w.count true + lowerError) : IsDensity k D a b
L49: private theorem compare_densities {k D a b c d : Nat}
    (first : IsDensity k D a b) (second : IsDensity k D c d) : c*b ≤ a*d
L76: theorem density_unique {k D a b c d : Nat}
    (first : IsDensity k D a b) (second : IsDensity k D c d) : a*d = c*b
L82: def Triple52 (a b : Nat) := IsDensity 3 52 a b
L83: def Four22 (a b : Nat) := IsDensity 4 22 a b
L84: def Five25 (a b : Nat) := IsDensity 5 25 a b
L86: theorem zero_denominator_excluded (k D a : Nat) : ¬ IsDensity k D a 0
L90: example : ¬ Admissible 3 1 [true, true, true]

#### lab/witness211/Witness211.lean
L10: def sites : List Nat :=
  [3,4,9,11,12,16,22,24,25,27,31,48,52,54,55,57,63,67,68,70,75,76,
   91,142,145,150,152,156,161,164,165,168,181,182,187,189,190,195,202,204,205,207,211]
L14: def zeroBased : List Nat := sites.map (· - 1)
L16: theorem cardinality : zeroBased.length = 43
L18: private theorem noThird : ∀ x ∈ zeroBased, ∀ y ∈ zeroBased,
    x < y → 2*y-x ∉ zeroBased
L21: theorem admissible : IntervalAdmissible 3 211 zeroBased
L30: theorem lower211 : 43 ≤ r 3 211

#### lab/cutoff22-future/BlockInduction.lean
L12: def Block (row : History → Nat → Prop) (p q M : Nat) : Nat → History → Nat → Prop
  | 0, h, s => s ≤ M ∧ ∃ u, row h u ∧ s ≤ u
  | n+1, h, s => s ≤ M ∧ ∀ t, p*t < s → Legal h (t+1) →
      Block row p q M n (advance h (t+1)) (s+q-p*(t+1))
L19: theorem all_words_of_blocks {row : History → Nat → Prop} {p q M first stride : Nat}
    (root : Block row p q M first initial (q-p))
    (repeatBlock : ∀ h s, row h s → Block row p q M (stride+1) h s)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    q * word.count true ≤ p * word.length + M
L43: theorem cutoff22_affine_of_blocks {row : History → Nat → Prop} {first stride : Nat}
    (root : Block row 16 39 236 first initial 23)
    (repeatBlock : ∀ h s, row h s → Block row 16 39 236 (stride+1) h s)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    39 * word.count true ≤ 16 * word.length + 236

#### lab/cutoff22-future/Compression.lean
L11: def Pending (h : History) (e : Nat) : Prop :=
  0 < e ∧ ∃ d i j k, d ≤ 22 ∧ e+i=d ∧ e+j=2*d ∧ e+k=3*d ∧ h i ∧ h j ∧ h k
L14: @[ext] structure State where
  recent : Nat → Prop
  blocked : Nat → Prop
L18: def compress (h : History) : State :=
  ⟨fun a => a < 44 ∧ h a, Pending h⟩
L21: theorem pending_range {h : History} {e : Nat} (hit : Pending h e) : e ≤ 22
L25: theorem legal_iff {h : History} {g : Nat} (pos : 0 < g) :
    Legal h g ↔ ¬ (compress h).blocked g
L38: def step (s : State) (g : Nat) : State :=
  ⟨fun a => a < 44 ∧ (a=0 ∨ ∃ i, s.recent i ∧ a=g+i),
   fun e => s.blocked (g+e) ∧ 0 < e ∨
     0 < e ∧ e ≤ 22 ∧ ∃ i j, g+i=e ∧ g+j=2*e ∧ s.recent i ∧ s.recent j⟩
L43: private theorem old_site {h : History} {g a : Nat} (hit : advance h g a) (pos : 0 < a) :
    ∃ i, h i ∧ a=g+i
L49: private theorem shifted_pending (h : History) {g : Nat} (pos : 0 < g) (e : Nat) :
    Pending (advance h g) e ↔ (step (compress h) g).blocked e
L72: theorem step_compress (h : History) {g : Nat} (pos : 0 < g) :
    compress (advance h g) = step (compress h) g
L92: def readerState (view : History) (inherited : Nat → Prop) : State :=
  ⟨(compress view).recent, fun e => Pending view e ∨ inherited e⟩
L95: private theorem pending_mono {small large : History} (incl : ∀ a, small a → large a)
    {e : Nat} : Pending small e → Pending large e
L100: theorem reader_at_checkpoint (h : History) :
    readerState (compress h).recent (compress h).blocked = compress h
L110: theorem reader_step (view : History) (inherited : Nat → Prop) {g : Nat} (pos : 0 < g) :
    readerState (advance view g) (fun e => 0 < e ∧ inherited (g+e)) =
      step (readerState view inherited) g
L133: theorem compress_eq_of_bits {h h' : History}
    (recent : ∀ a : Fin 44, h a.val ↔ h' a.val)
    (pending : ∀ t : Fin 22, Pending h (t.val+1) ↔ Pending h' (t.val+1)) :
    compress h = compress h'
L153: def Path : List Nat → History → Nat → Nat → Prop
  | [], _, score, out => score=out
  | t::ts, h, score, out => 16*t < score ∧ Legal h (t+1) ∧
      Path ts (advance h (t+1)) (score+39-16*(t+1)) out
L158: theorem identical_continuations (gaps : List Nat) {h h' : History}
    (same : compress h = compress h') (score out : Nat) :
    Path gaps h score out ↔ Path gaps h' score out
L172: def Block (row : State → Nat → Prop) : Nat → State → Nat → Prop
  | 0, s, value => value ≤ 236 ∧ ∃ u, row s u ∧ value ≤ u
  | n+1, s, value => value ≤ 236 ∧ ∀ t, 16*t < value → ¬ s.blocked (t+1) →
      Block row n (step s (t+1)) (value+39-16*(t+1))
L177: theorem block_iff (row : State → Nat → Prop) (n : Nat) (h : History) (value : Nat) :
    Cutoff22Block.Block (fun v => row (compress v)) 16 39 236 n h value ↔
    Block row n (compress h) value
L186: theorem affine_of_compressed_blocks {row : State → Nat → Prop} {first stride : Nat}
    (root : Block row first (compress initial) 23)
    (repeatBlock : ∀ s v, row s v → Block row (stride+1) s v)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    39*word.count true ≤ 16*word.length+236

#### lab/cutoff22-future/ReplayBlocks.lean
L9: @[inline] private def read32 (b : @& ByteArray) (i : Nat) : UInt64 :=
  b[i]!.toUInt64 ||| (b[i+1]!.toUInt64 <<< 8) |||
    (b[i+2]!.toUInt64 <<< 16) ||| (b[i+3]!.toUInt64 <<< 24)
L13: @[inline] private def read64 (b : @& ByteArray) (i : Nat) : UInt64 :=
  read32 b i ||| (read32 b (i+4) <<< 32)
L16: private structure Checkpoints where
  bytes : ByteArray
  slots : Array Nat
  d : UInt64
  p : UInt64
  q : UInt64
  cap : UInt64
L26: private def bucket (b : @& ByteArray) (slots : @& Array Nat) (occ forbid : UInt64) : Nat := Id.run do
  let mask := slots.size - 1
  let h := (occ ^^^ (forbid * 0x9e3779b97f4a7c15)) * 0xd6e8feb86659fd93
  let mut i := ((h ^^^ (h >>> 32)) &&& mask.toUInt64).toNat
  for _ in [:slots.size] do
    let pos := slots[i]!
    if pos == 0 || (read64 b pos == occ && read32 b (pos+8) == forbid) then return i
    i := (i+1) &&& mask
  return slots.size
L36: @[inline] private def lowMask (width : UInt64) : UInt64 := (1 <<< width) - 1
L41: private partial def completesAmong (lo hi g candidates : UInt64) : Bool :=
  if candidates == 0 then false else
    let lowest := candidates &&& (0-candidates)
    let a := lowest.log2
    let e := a+g
    let third := a+2*e
    let bit := if third < 64 then lo >>> third else hi >>> (third-64)
    if (lo >>> (a+e)) &&& bit &&& 1 != 0 then true
    else completesAmong lo hi g (candidates ^^^ lowest)
L51: @[inline] private def completes (lo hi d g : UInt64) : Bool :=
  g ≤ d && completesAmong lo hi g (lo &&& lowMask (d-g+1))
L54: private partial def leafForbidden (lo hi d g forbid : UInt64) : UInt64 :=
  if g > d then forbid else
    let next := if completes lo hi d g then forbid ||| (1 <<< (g-1)) else forbid
    leafForbidden lo hi d (g+1) next
L59: private def covered (tbl : @& Checkpoints) (lo hi inherited score : UInt64) : Bool := Id.run do
  let forbid := leafForbidden lo hi tbl.d 1 inherited
  let occ := lo &&& lowMask (2*tbl.d)
  let slot := bucket tbl.bytes tbl.slots occ forbid
  if slot ≥ tbl.slots.size then return false
  let pos := tbl.slots[slot]!
  return pos != 0 && read32 tbl.bytes (pos+12) ≥ score
L69: private abbrev peakFlag : UInt64 := 0x8000000000000000
L70: private abbrev visitMask : UInt64 := 0xffffffff
L72: @[inline] private def combine (x y : UInt64) : UInt64 :=
  let sum := (x &&& (peakFlag-1)) + (y &&& (peakFlag-1))
  if y == 0 || (sum &&& visitMask) < (x &&& visitMask) || sum ≥ peakFlag then 0
  else sum ||| ((x ||| y) &&& peakFlag)
L80: private partial def walk (tbl : @& Checkpoints) (lo hi inherited score depth : UInt64) : UInt64 :=
  if score > tbl.cap then 0 else
  let start : UInt64 := if score == tbl.cap then 1 ||| peakFlag else 1
  if depth == 0 then
    if covered tbl lo hi inherited score then start ||| ((1 : UInt64) <<< 32) else 0
  else children tbl lo hi inherited score (depth-1) 1 0 start
L87: private partial def children (tbl : @& Checkpoints)
    (lo hi inherited score childDepth g zeroCost total : UInt64) : UInt64 :=
  if zeroCost ≥ score then total else
    let alreadyBlocked := g ≤ tbl.d && (inherited >>> (g-1)) &&& 1 != 0
    let nextTotal := if alreadyBlocked || completes lo hi tbl.d g then total else
      -- Only ages below 3D are queried. Two limbs cover every supported cutoff.
      let nextLo := if g < 64 then (lo <<< g) ||| 1 else 1
      let nextHi := if g < 64 then (hi <<< g) ||| (lo >>> (64-g))
                    else if g < 128 then lo <<< (g-64) else 0
      let nextForbid := if g < tbl.d then inherited >>> g else 0
      combine total (walk tbl nextLo nextHi nextForbid (score+tbl.q-zeroCost-tbl.p) childDepth)
    if nextTotal == 0 then 0
    else children tbl lo hi inherited score childDepth (g+1) (zeroCost+tbl.p) nextTotal
end
  ...
L102: private def requireIO (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)
L105: def verify (path : System.FilePath) : IO Unit := do
  let b ← IO.FS.readBinFile path
  requireIO (b.size ≥ 36 && b.extract 0 8 == "AP4BLOCK".toUTF8) "invalid AP4BLOCK header"
  let d := read32 b 8
  let p := read32 b 12
  let q := read32 b 16
  let first := read32 b 20
  let stride := read32 b 24
  let cap := read32 b 28
  let n := (read32 b 32).toNat
  requireIO (1 ≤ d && d ≤ 26 && 1 ≤ p && p < q && q ≤ 10000 && first ≤ 128 &&
    1 ≤ stride && stride ≤ 64 && q-p ≤ cap && cap ≤ 100000) "invalid parameters"
  requireIO (b.size == 36+16*n) "incorrect payload length"
  let capacity := 2 ^ ((Nat.log2 (2*n))+1)
  ...
L145: def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: replay_blocks certificate.ap4")
  AP4BlockReplay.verify path

#### lab/cutoff22-23-55/Cutoff22Replay.lean
L9: @[inline] private def u32 (bytes : @& ByteArray) (i : Nat) : UInt64 :=
  bytes[i]!.toUInt64 ||| (bytes[i+1]!.toUInt64 <<< 8) |||
    (bytes[i+2]!.toUInt64 <<< 16) ||| (bytes[i+3]!.toUInt64 <<< 24)
L13: @[inline] private def u64 (bytes : @& ByteArray) (i : Nat) : UInt64 :=
  u32 bytes i ||| (u32 bytes (i+4) <<< 32)
L16: @[inline] private def mix (lo hi : UInt64) : UInt64 := Id.run do
  let x := lo ^^^ ((hi+1) * 0x9e3779b97f4a7c15)
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  return x ^^^ (x >>> 31)
L25: private def bucket (bytes : @& ByteArray) (index : @& Array Nat)
    (lo hi : UInt64) : Nat := Id.run do
  let mask := index.size - 1
  let mut slot := (mix lo hi &&& mask.toUInt64).toNat
  for _ in [:index.size] do
    let i := index[slot]!
    if i == 0 || (u64 bytes i == lo && u64 bytes (i+8) == hi) then
      return slot
    slot := (slot+1) &&& mask
  return index.size
L36: @[inline] private def bitAt (lo hi age : UInt64) : Bool :=
  if age < 64 then (lo >>> age) &&& 1 != 0 else (hi >>> (age-64)) &&& 1 != 0
L41: private def legal (lo hi g : UInt64) : Bool := Id.run do
  let mut d := g
  while d ≤ 22 do
    if bitAt lo hi (d-g) && bitAt lo hi (2*d-g) && bitAt lo hi (3*d-g) then
      return false
    d := d + 1
  return true
L51: @[inline] private def successor (lo hi g : UInt64) : UInt64 × UInt64 :=
  if g ≥ 66 then (1, 0)
  else if g ≥ 64 then (1, (lo <<< (g-64)) &&& 3)
  else ((lo <<< g) ||| 1, ((hi <<< g) ||| (lo >>> (64-g))) &&& 3)
L56: private def requireIO (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)
L59: def verify (path : System.FilePath) (p q ceiling : Nat) : IO Unit := do
  requireIO (0 < p && p < q && q < 2^32 && ceiling < 2^31)
    "expected 0 < p < q < 2^32 and a nonnegative signed-32-bit label bound"
  let bytes ← IO.FS.readBinFile path
  requireIO (bytes.size ≥ 24) "truncated header"
  requireIO (u32 bytes 0 == 4 && u32 bytes 4 == 22 &&
    (u32 bytes 8).toNat == p && (u32 bytes 12).toNat == q) "unexpected certificate parameters"
  let n := (u64 bytes 16).toNat
  requireIO (n > 0 && 24 + 20*n == bytes.size) "incorrect record count or trailing bytes"
  let capacity := 2 ^ (Nat.log2 ((4*n+2)/3) + 1)
  let mut index : Array Nat := Array.replicate capacity 0
  let mut maximum := 0
  for r in [:n] do
    let i := 24 + 20*r
  ...
L104: def main (args : List String) : IO Unit := do
  let [path,p,q,limit] := args | throw (IO.userError "Usage: cutoff22_replay DUMP P Q MAX_LABEL")
  let some p := p.toNat? | throw (IO.userError "invalid numerator")
  let some q := q.toNat? | throw (IO.userError "invalid denominator")
  let some limit := limit.toNat? | throw (IO.userError "invalid label bound")
  Cutoff22Replay.verify path p q limit

#### lab/cutoff22-lower/Period78.lean
L7: def residues : List Nat :=
  [0,1,4,6,7,9,12,14,16,17,20,26,27,29,30,33,35,38,39,41,42,48,
   51,52,54,56,59,61,62,64,67,68]
L12: theorem modular : ∀ a : Fin 78, ∀ d : Fin 22,
    ¬ ∀ i : Fin 4, (a.val+i.val*(d.val+1)) % 78 ∈ residues
L15: theorem admissible (n : Nat) :
    CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord residues 78 n)
L24: theorem contains_step23 : ∀ i : Fin 4, (16+i.val*23)%78 ∈ residues
L26: theorem full_period : ∀ t : Fin 77, ∃ i : Fin 78,
    residues.contains i.val != residues.contains ((i.val+t.val+1)%78)
L29: theorem lower {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b) :
    16*b ≤ 39*a
L37: theorem bracket {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 23 55 318) :
    16*b ≤ 39*a ∧ 55*a ≤ 23*b
L43: theorem endpoints :
    (16/39 : Rat) - 11/27 = 1/351 ∧ (23/55 : Rat) - 16/39 = 17/2145
L48: theorem prefix_lower (n : Nat) :
    16*n ≤ 39*(CutoffWindow.periodicWord residues 78 n).count true
L72: theorem exact_of_upper (upper : ∀ w, CutoffDensity.Admissible 4 22 w →
    39*w.count true ≤ 16*w.length+236) : CutoffDensity.IsDensity 4 22 16 39
L78: theorem exact_of_closed {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 16 39 236) : CutoffDensity.IsDensity 4 22 16 39
L84: theorem period78_capacity {S : List Nat} (distinct : S.Nodup) (range : ∀ x ∈ S, x < 78)
    (legal : ∀ n, CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord S 78 n))
    (density : CutoffDensity.IsDensity 4 22 16 39) : S.length ≤ residues.length
L93: theorem maximizing_period_multiple {p w : Nat} (attains : 39*w = 16*p) : 39 ∣ p
L99: theorem intercept_necessary {c : Nat} (bound : CertificateGap.Cutoff22LineHolds 16 39 c) :
    236 ≤ c
L104: theorem intercept_sharp {label : Cutoff22Induction.History → Nat → Prop}
    (cert : Cutoff22Induction.Closed label 16 39 236) (c : Nat) :
    CertificateGap.Cutoff22LineHolds 16 39 c ↔ 236 ≤ c
L113: theorem integer_band (n : Nat) : (16*n+236)/39 ≤ (16*n+38)/39+6

#### lab/CutoffDoubling.lean
L6: theorem dyadicChain (b : Nat → Nat) (p q D h : Nat)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b (2^h * D)
L21: theorem withinWindow (b : Nat → Nat) (p q D h n : Nat)
    (decreasing : ∀ i j, i ≤ j → b j ≤ b i) (inWindow : n ≤ 2^h * D)
    (step : ∀ j < h, p * b (2^j * D) ≤ q * b (2^(j+1) * D)) :
    p^h * b D ≤ q^h * b n

#### lab/atlas_review_20261130/StrictPrefix28.lean
L6: def Strict {α : Type} (score : List α → Int) (word : List α) : Prop :=
  ∀ (p q : List α), word = p ++ q → p ≠ [] → 0 < score p
L12: theorem strictBound_to_all {α : Type} (legal : List α → Prop) (score : List α → Int)
    (C : Int) (addScore : ∀ p q, score (p ++ q) = score p + score q)
    (suffixClosed : ∀ p q, legal (p ++ q) → legal q)
    (strictBound : ∀ w, legal w → Strict score w → score w ≤ C) :
    ∀ w, legal w → score w ≤ C
L40: def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (w[i]? = some true ∧ w[i+d]? = some true ∧ w[i+2*d]? = some true)
L44: theorem legal_suffix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D q
L53: def score (w : List Bool) : Int := 29 * (w.count true : Int) - 8 * (w.length : Int)
L55: theorem score_append (p q : List Bool) : score (p ++ q) = score p + score q
L61: theorem cutoff28_interval
    (enumeration : ∀ w, Legal 28 w → Strict score w → score w ≤ 136)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136
L75: theorem strict_prefix {α : Type} {f : List α → Int} {p q : List α}
    (hs : Strict f (p ++ q)) : Strict f p
L81: theorem legal_prefix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D p
L93: theorem cutoff28_interval_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136
L111: def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ copies w n
L115: theorem score_copies (w : List Bool) (n : Nat) :
    score (copies w n) = (n : Int) * score w
L124: theorem periodic_upper_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 (copies w 137)) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int)

#### lab/atlas_review_20261130/FiveTermCutoffs.lean
L8: def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (∀ t : Fin 5, w[i + t.val * d]? = some true)
L12: theorem legal_suffix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D q
L19: theorem legal_prefix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D p
L27: def surplus (q p : Nat) (w : List Bool) : Int :=
  (q : Int) * (w.count true : Int) - (p : Int) * (w.length : Int)
L30: theorem surplus_append (q p : Nat) (a b : List Bool) :
    surplus q p (a ++ b) = surplus q p a + surplus q p b
L37: def history (w : List Bool) : List Bool := w.drop (w.length - 28)
L39: theorem history_length (w : List Bool) : (history w).length ≤ 28
L42: theorem history_snoc (w : List Bool) (b : Bool) :
    history (history w ++ [b]) = history (w ++ [b])
L53: structure Potential (label : List Bool → Int) : Prop where
  initial : 0 ≤ label []
  bounded : ∀ h : List Bool, h.length ≤ 28 → label h ≤ 96
  step : ∀ (h : List Bool) (b : Bool), h.length ≤ 28 → Legal 7 (h ++ [b]) →
    0 < label h + surplus 25 16 [b] →
    label h + surplus 25 16 [b] ≤ label (history (h ++ [b]))
L60: private theorem strict_le_label (label : List Bool → Int) (cert : Potential label) :
    ∀ w, Legal 7 w → Cutoff28.Strict (surplus 25 16) w →
      surplus 25 16 w ≤ label (history w)
L84: theorem cutoff7_interval (label : List Bool → Int) (cert : Potential label)
    (D : Nat) (hD : 7 ≤ D) (w : List Bool) (hw : Legal D w) :
    25 * (w.count true : Int) ≤ 16 * (w.length : Int) + 96
L95: theorem cutoff25_interval
    (upTo102 : ∀ u, u.length < 103 → Legal 25 u →
      Cutoff28.Strict (surplus 8 5) u → surplus 8 5 u ≤ 42)
    (empty103 : ∀ u, u.length = 103 → Legal 25 u → ¬ Cutoff28.Strict (surplus 8 5) u)
    (D : Nat) (hD : 25 ≤ D) (w : List Bool) (hw : Legal D w) :
    8 * (w.count true : Int) ≤ 5 * (w.length : Int) + 42
L117: def word25 : List Bool := "1110110101111011110001001".toList.map (· == '1')
L118: def word27 : List Bool := "011001010111001101100110110".toList.map (· == '1')
L120: def cyclicFree (word : List Bool) (D : Nat) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin D,
    ¬ (∀ t : Fin 5, word[(a.val + t.val * (j.val+1)) % word.length]? = some true)
L125: theorem word25_certificate :
    word25.length = 25 ∧ word25.count true = 16 ∧ cyclicFree word25 24
L131: theorem word27_certificate :
    word27.length = 27 ∧ word27.count true = 15 ∧ cyclicFree word27 26
L137: theorem repetition_free (word : List Bool) (nonempty : 0 < word.length) (D : Nat)
    (cert : cyclicFree word D) (i d : Nat) (hd : 0 < d) (leD : d ≤ D) :
    ¬ (∀ t : Fin 5, word[(i + t.val * d) % word.length]? = some true)
L148: def finiteFree (word : List Bool) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin ((word.length - 1)/4),
    ¬ (∀ t : Fin 5, word[a.val + t.val * (j.val+1)]? = some true)
L152: theorem finiteFree_legal (word : List Bool) (cert : finiteFree word) (D : Nat) :
    Legal D word
L163: def sharp19 : List Bool := "1111011110111101111".toList.map (· == '1')
L164: def sharp94 : List Bool :=
  ("111101111011110111100000011110111101111011110000001111011110111101111" ++
   "0000001111011110111101111").toList.map (· == '1')
L169: theorem sharp19_certificate : sharp19.length = 19 ∧ surplus 25 16 sharp19 = 96 ∧
    ∀ D, Legal D sharp19
L176: theorem sharp94_certificate : sharp94.length = 94 ∧ surplus 8 5 sharp94 = 42 ∧
    ∀ D, Legal D sharp94

#### lab/atlas_review_20261130/CyclicDensity.lean
L8: def count (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count a n + (a n).toNat
L12: def Periodic (a : Nat → Bool) (p : Nat) : Prop := ∀ i, a (i+p) = a i
L15: def CyclicFree (a : Nat → Bool) (p : Nat) : Prop :=
  ∀ i d, ¬ p ∣ d → ¬ (a i = true ∧ a (i+d) = true ∧ a (i+2*d) = true)
L18: def Legal (D : Nat) (a : Nat → Bool) : Prop :=
  ∀ i d, 0 < d → d ≤ D → ¬ (a i = true ∧ a (i+d) = true ∧ a (i+2*d) = true)
L21: def IntervalBound (D numerator denominator error : Nat) : Prop :=
  ∀ a, Legal D a → ∀ n, denominator * count a n ≤ numerator * n + error
L24: theorem count_add (a : Nat → Bool) (n m : Nat) :
    count a (n+m) = count a n + count (fun i => a (n+i)) m
L30: theorem count_periods {a : Nat → Bool} {p : Nat} (h : Periodic a p) (m : Nat) :
    count a (p*m) = count a p * m
L39: theorem periodic_upper {D P Q C p : Nat} {a : Nat → Bool}
    (bound : IntervalBound D P Q C) (hp : D < p) (period : Periodic a p)
    (free : CyclicFree a p) : Q * count a p ≤ P * p
L56: def word19 (i : Nat) : Bool := [8,10,11,15,16,18].contains (i % 19)
L58: theorem word19_periodic : Periodic word19 19
L62: private theorem word19_residues : ∀ i d : Fin 19, d.val ≠ 0 →
    ¬ (word19 i.val = true ∧ word19 (i.val+d.val) = true ∧
       word19 (i.val+2*d.val) = true)
L66: theorem word19_free : CyclicFree word19 19
L72: theorem word19_count : count word19 19 = 6
L76: theorem sharp_over_all_periods {C₁₂ C₁₃ : Nat}
    (at12 : IntervalBound 12 56 177 C₁₂) (at13 : IntervalBound 13 6 19 C₁₃) :
    (∀ p, 13 ≤ p → ∀ a, Periodic a p → CyclicFree a p → 19 * count a p ≤ 6 * p) ∧
    (Periodic word19 19 ∧ CyclicFree word19 19 ∧ count word19 19 = 6)

#### lab/astra_heisenberg/FiveTerm.lean
L7: abbrev Site := Fin 64
L9: def x (a : Site) := a.val / 16
L10: def y (a : Site) := a.val / 4 % 4
L11: def z (a : Site) := a.val % 4
L13: def site (u v w : Nat) : Site := Fin.ofNat 64 (16*(u%4) + 4*(v%4) + w%4)
L15: def mul (c : Nat) (a g : Site) : Site :=
  site (x a + x g) (y a + y g) (z a + z g + c*x a*y g)
L18: def iter (c : Nat) (a g : Site) : Nat → Site
  | 0 => a
  | n+1 => mul c (iter c a g n) g
L22: def word (c : Nat) (a g : Site) : List Site :=
  [a, iter c a g 1, iter c a g 2, iter c a g 3, iter c a g 4]
L26: def Free (c : Nat) (A : Site → Bool) :=
  ∀ a g : Site, (word c a g).Nodup → (word c a g).all A = false
L29: def size (A : Site → Bool) := (List.finRange 64).countP A
L32: def inc := site 1 1 0
L33: def point (r t : Fin 8) := iter 1 (site 0 (r.val / 2) (r.val % 2)) inc t.val
L34: def block (r : Fin 8) := (List.finRange 8).map (point r)
L36: def window (t : Fin 8) : List (Fin 8) := [t,t+1,t+2,t+3,t+4]
L41: theorem decode_encode : ∀ a : Site, site (x a) (y a) (z a) = a
L43: private theorem partition : ((List.finRange 8).map block).flatten.Perm (List.finRange 64)
L46: private theorem windows_are_progressions : ∀ r t : Fin 8,
    (window t).map (point r) = word 1 (point r t) inc ∧
    (word 1 (point r t) inc).Nodup
L50: private def bits (a b c d e f g h : Bool) (i : Fin 8) : Bool :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
L54: private theorem cycle_six (B : Fin 8 → Bool)
    (H : ∀ t : Fin 8, (window t).all B = false) : (List.finRange 8).countP B ≤ 6
L69: private theorem block_six (A : Site → Bool) (h : Free 1 A) (r : Fin 8) :
    (block r).countP A ≤ 6
L79: private theorem sum_blocks (A : Site → Bool) (h : Free 1 A) (rs : List (Fin 8)) :
    (rs.map block).flatten.countP A ≤ rs.length * 6
L89: theorem heisenberg_upper (A : Site → Bool) (h : Free 1 A) : size A ≤ 48
L93: def witness (a : Site) : Bool := decide (x a ≠ 0)
L95: theorem heisenberg_witness_free : Free 1 witness
L99: theorem heisenberg_witness_size : size witness = 48
L101: theorem heisenberg_maximum :
    (∀ A, Free 1 A → size A ≤ 48) ∧ (∃ A, Free 1 A ∧ size A = 48)
L105: theorem abelian_repeats : ∀ a g : Site, iter 0 a g 4 = a
L107: theorem abelian_maximum :
    (∀ A, Free 0 A → size A ≤ 64) ∧ (∃ A, Free 0 A ∧ size A = 64)

#### lab/astra_heisenberg/FiveTermIncrements.lean
L11: def unitSite : Site := site 0 0 0
L13: def oddStep (g : Site) : Bool := x g % 2 == 1 && y g % 2 == 1
L15: def orderEight (g : Site) : Prop :=
  iter 1 unitSite g 8 = unitSite ∧
  (∀ j : Fin 8, j.val ≠ 0 → iter 1 unitSite g j.val ≠ unitSite)
L19: instance (g : Site) : Decidable (orderEight g) := by unfold orderEight; infer_instance
L21: theorem fourth_power : ∀ g : Site, iter 1 unitSite g 4 = site 0 0 (2 * x g * y g)
L24: theorem eighth_power : ∀ g : Site, iter 1 unitSite g 8 = unitSite
L26: theorem order_eight_iff : ∀ g : Site, orderEight g ↔ oddStep g = true
L28: def increments : List Site := (List.finRange 64).filter oddStep
L30: theorem mem_increments (g : Site) : g ∈ increments ↔ orderEight g
L33: theorem increment_count : increments.length = 16
L36: def inverse (a : Site) : Site :=
  site (4 - x a) (4 - y a) (4 + x a * y a - z a)
L39: theorem inverse_both_sides : ∀ a : Site,
    mul 1 a (inverse a) = unitSite ∧ mul 1 (inverse a) a = unitSite
L42: def commutator (a b : Site) : Site := mul 1 (mul 1 (mul 1 a b) (inverse a)) (inverse b)
L45: theorem commutator_formula : ∀ a b : Site,
    commutator a b = site 0 0 (16 + x a * y b - y a * x b)
L48: theorem commutator_range (p : Site) :
    (∃ a b : Site, commutator a b = p) ↔ x p = 0 ∧ y p = 0
L65: def centralSites : List Site := (List.finRange 64).filter (fun p => x p == 0 && y p == 0)
L67: theorem central_count : centralSites.length = 4
L69: theorem central_products : ∀ u v : Fin 4,
    mul 1 (site 0 0 u.val) (site 0 0 v.val) = site 0 0 (u.val + v.val)
L72: theorem central_inverses : ∀ u : Fin 4,
    inverse (site 0 0 u.val) = site 0 0 (4 - u.val)
L75: theorem five_distinct_iff : ∀ a g : Site,
    (word 1 a g).Nodup ↔ oddStep g = true
L78: def orderedParameters : List (Site × Site) :=
  (List.finRange 64).flatMap (fun a => increments.map (fun g => (a, g)))
L81: theorem mem_orderedParameters (a g : Site) :
    (a,g) ∈ orderedParameters ↔ (word 1 a g).Nodup
L85: theorem ordered_count : orderedParameters.length = 1024
L87: theorem orderedParameters_nodup : orderedParameters.Nodup
L101: private theorem recover : ∀ a g : Site, mul 1 (inverse a) (mul 1 a g) = g
L103: theorem word_injective (a g b h : Site) (eq : word 1 a g = word 1 b h) : a = b ∧ g = h
L113: def orderedWords : List (List Site) :=
  orderedParameters.map (fun (a,g) => word 1 a g)
L116: theorem orderedWords_exact : orderedWords.Nodup ∧ orderedWords.length = 1024
L126: def supportMask (w : List Site) : Nat :=
  w.foldr (fun p m => m ||| (1 <<< p.val)) 0
L129: theorem testBit_supportMask (w : List Site) (i : Nat) :
    (supportMask w).testBit i = true ↔ ∃ p ∈ w, p.val = i
L146: theorem supportMask_eq_iff (u v : List Site) :
    supportMask u = supportMask v ↔ ∀ p : Site, p ∈ u ↔ p ∈ v
L163: private def orderedMasks : List Nat :=
  orderedParameters.map (fun (a,g) => supportMask (word 1 a g))
L168: private def residue (m : Nat) : Fin 17 := Fin.ofNat 17 m
L169: private def bucket (r : Fin 17) : List Nat := orderedMasks.filter (fun m => residue m == r)
L171: private theorem mem_bucket (m : Nat) (r : Fin 17) :
    m ∈ bucket r ↔ m ∈ orderedMasks ∧ residue m = r
L174: def supports : List Nat := (List.finRange 17).flatMap (fun r => (bucket r).eraseDups)
L176: private theorem mem_inventory (m : Nat) : m ∈ supports ↔ m ∈ orderedMasks
L184: theorem mem_supports (m : Nat) : m ∈ supports ↔
    ∃ a g : Site, (word 1 a g).Nodup ∧ supportMask (word 1 a g) = m
L193: theorem support_count : supports.length = 512
L195: theorem supports_nodup : supports.Nodup
L207: def multiplicity (m : Nat) : Nat := orderedMasks.count m
L209: theorem support_multiplicity (m : Nat) (hm : m ∈ supports) : multiplicity m = 2

#### lab/astra_heisenberg/CosetRelaxation.lean
L8: abbrev Residue := Fin 5
L11: def size (B : Residue → Bool) := (List.finRange 5).countP B
L14: def hasWindow (B : Residue → Bool) (k : Nat) : Prop :=
  ∃ s : Residue, ∀ j : Fin k, B (s + Fin.ofNat 5 j.val) = true
L17: private def bits (a b c d e : Bool) (i : Residue) :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e
L21: private theorem allFiveBits : ∀ a b c d e : Bool,
    let B
L27: theorem five_cycle (B : Residue → Bool) :
    (size B ≤ 3 ↔ ¬hasWindow B 4) ∧ (size B ≤ 4 ↔ ¬hasWindow B 5)
L39: theorem family_of_five_cycles {I X : Type} (line : I → Residue → X) (A : X → Bool) :
    ((∀ i, size (A ∘ line i) ≤ 3) ↔ (∀ i, ¬hasWindow (A ∘ line i) 4)) ∧
    ((∀ i, size (A ∘ line i) ≤ 4) ↔ (∀ i, ¬hasWindow (A ∘ line i) 5))
L45: abbrev Point := Residue × Residue × Residue
L47: def affine (a d : Point) (t : Residue) : Point :=
  (a.1+t*d.1, a.2.1+t*d.2.1, a.2.2+t*d.2.2)
L50: private theorem coordinate_shift : ∀ a d t j : Residue, (a+t*d)+j*d = a+(t+j)*d
L52: private theorem affine_shift (a d : Point) (t j : Residue) :
    affine (affine a d t) d j = affine a d (t+j)
L57: theorem affine_injective (a d : Point) (hd : d ≠ (0,0,0)) {i j : Residue}
    (h : affine a d i = affine a d j) : i = j
L69: def affineRows (A : Point → Bool) (bound : Nat) :=
  ∀ a d : Point, d ≠ (0,0,0) → size (A ∘ affine a d) ≤ bound
L73: def affineFree (A : Point → Bool) (k : Nat) :=
  ∀ a d : Point, d ≠ (0,0,0) → ¬ (∀ j : Fin k, A (affine a d (Fin.ofNat 5 j.val)) = true)
L76: private theorem affine_iff (A : Point → Bool) (k bound : Nat)
    (localLaw : ∀ B, size B ≤ bound ↔ ¬hasWindow B k) :
    affineRows A bound ↔ affineFree A k
L90: theorem affine_four_and_five (A : Point → Bool) :
    (affineRows A 3 ↔ affineFree A 4) ∧ (affineRows A 4 ↔ affineFree A 5)

#### lab/astra_heisenberg/CosetCounterexample.lean
L12: def cyclicWord (k n a d : Nat) := (List.range k).map (fun j => (a+j*d)%n)
L14: def cyclicEdges (k n : Nat) : List (List Nat) :=
  ((List.range n).flatMap (fun a => (List.range n).map (cyclicWord k n a))).filter
    (fun w => decide w.Nodup)
L18: def cyclicFree (k n mask : Nat) : Bool :=
  (cyclicEdges k n).all (fun w => !(w.all mask.testBit))
L21: def weight (n mask : Nat) := (List.range n).countP mask.testBit
L24: def capacity (k n : Nat) : Nat :=
  (((List.range (2^n)).filter (cyclicFree k n)).map (weight n)).foldl max 0
L27: theorem cyclic_capacities :
    capacity 3 7 = 3 ∧ capacity 3 1 = 1 ∧ capacity 5 1 = 1 ∧
    capacity 5 2 = 2 ∧ capacity 5 4 = 4 ∧ capacity 5 8 = 6
L32: def orbit7 (a d : Fin 7) : List Nat :=
  (cyclicWord 7 7 a.val d.val).eraseDups
L35: theorem all_seven_cosets (a d : Fin 7) :
    (orbit7 a d).countP (7 : Nat).testBit ≤ capacity 3 (orbit7 a d).length ∧
    (orbit7 a d).countP (11 : Nat).testBit ≤ capacity 3 (orbit7 a d).length
L47: theorem seven_bad_and_good :
    weight 7 7 = 3 ∧ weight 7 11 = 3 ∧
    cyclicFree 3 7 7 = false ∧ cyclicFree 3 7 11 = true
L52: def order (g : Site) : Nat :=
  if g = site 0 0 0 then 1 else
  if iter 1 (site 0 0 0) g 2 = site 0 0 0 then 2 else
  if iter 1 (site 0 0 0) g 4 = site 0 0 0 then 4 else 8
L57: theorem exact_order : ∀ g : Site,
    0 < order g ∧ iter 1 (site 0 0 0) g (order g) = site 0 0 0 ∧
    ∀ t : Fin 8, 0 < t.val → t.val < order g → iter 1 (site 0 0 0) g t.val ≠ site 0 0 0
L62: def coset (a g : Site) : List Site := (List.range (order g)).map (iter 1 a g)
L64: def bad : List Site := word 1 (site 0 0 0) inc
L66: def overlap (a g : Site) := bad.filter (coset a g).contains
L68: theorem bad_has_five : bad.Nodup ∧ bad.length = 5
L70: theorem bad_contains_progression : ¬ Free 1 bad.contains
L76: theorem passes_every_coset (a g : Site) :
    (overlap a g).length ≤ capacity 5 (order g)
L96: theorem heisenberg_counterexample :
    (∀ a g : Site, (overlap a g).length ≤ capacity 5 (order g)) ∧
      ¬ Free 1 bad.contains
L100: def badFour : List Site := bad.take 4
L102: def freeFour (A : Site → Bool) :=
  ∀ a g : Site, ((word 1 a g).take 4).Nodup → ((word 1 a g).take 4).all A = false
L105: theorem four_capacities :
    capacity 4 1 = 1 ∧ capacity 4 2 = 2 ∧ capacity 4 4 = 3 ∧ capacity 4 8 = 5
L108: theorem order_four_cosets : ∀ a g : Site, order g = 4 →
    (badFour.filter (coset a g).contains).length ≤ 3
L111: theorem heisenberg_four_counterexample :
    (∀ a g : Site, (badFour.filter (coset a g).contains).length ≤ capacity 4 (order g)) ∧
      ¬ freeFour badFour.contains

#### lab/comb042_replay/ReturnCone.lean
L9: def amplitudes (defect : Int → Bool) : Nat → Int → Int × Int
  | 0, x => if x = 0 then (1, 1) else (0, 0)
  | t + 1, x =>
    let fromRight := amplitudes defect t (x + 1)
    let fromLeft := amplitudes defect t (x - 1)
    ((if defect (x + 1) then -1 else 1) * (fromRight.1 - fromRight.2),
     fromLeft.1 + fromLeft.2)
L18: theorem outside_reach (d : Int → Bool) (t : Nat) (x : Int)
    (outside : x < -(t : Int) ∨ (t : Int) < x) : amplitudes d t x = (0, 0)
L29: theorem agree_in_return_cone (r : Nat) (d e : Int → Bool)
    (agree : ∀ y : Int, -(r : Int) ≤ y → y ≤ (r : Int) → d y = e y)
    (t : Nat) (x : Int)
    (lower : (t : Int) - 2 * (r : Int) ≤ x)
    (upper : x ≤ 2 * (r : Int) - (t : Int)) :
    amplitudes d t x = amplitudes e t x
L47: def returnNumerator (d : Int → Bool) (t : Nat) : Int :=
  let a := amplitudes d t 0
  a.1 ^ 2 + a.2 ^ 2
L51: theorem return_locality (r : Nat) (d e : Int → Bool)
    (agree : ∀ y : Int, -(r : Int) ≤ y → y ≤ (r : Int) → d y = e y) :
    returnNumerator d (2 * r) = returnNumerator e (2 * r)
L58: theorem return_at_40 (d e : Int → Bool)
    (agree : ∀ y : Int, -20 ≤ y → y ≤ 20 → d y = e y) :
    returnNumerator d 40 = returnNumerator e 40
L65: theorem boundary_defect_at_four :
    returnNumerator (fun _ => false) 4 = 4 ∧
    returnNumerator (fun x => decide (x = 2)) 4 = 20

#### lab/comb042_replay/WalkRankings.lean
L7: structure Row where
  sites : List Nat
  originReturn : Rat
  participation : Rat
  secondMoment : Rat
  massWithinFive : Rat
  norm : Rat
L17: private def fractionExpr (cell : String) : Option Expr := do
  let (num, den) ← match cell.splitOn "/" with
    | [n] => pure (← n.toNat?, 1)
    | [n, d] => pure (← n.toNat?, ← d.toNat?)
    | _ => none
  guard (den > 0)
  return mkApp2 (mkConst ``mkRat) (toExpr (Int.ofNat num)) (toExpr den)
L41: def rows : List Row := readWalkTable (include_str "extremal_supports.tsv")
L43: def cantor : List Nat := [1,3,4,9,10,12,13,27,28,30,31,36,37,39,40]
L44: def leastParticipation : List Nat := [1,2,4,9,10,12,13,27,28,30,31,36,37,39,40]
L45: def leastSecondMoment : List Nat := [1,2,4,5,10,12,13,27,28,30,31,36,37,39,40]
L46: def cantorReturn : Rat := mkRat 61024094993 137438953472
L47: def cantorParticipation : Rat := mkRat 9444732965739290427392 1776238776027333992179
L48: def cantorSecondMoment : Rat := mkRat 1639363841935 17179869184
L52: theorem supportRows :
    rows.length = 20 ∧ (rows.map Row.sites).eraseDups.length = 20 ∧
    rows.all (fun r =>
      r.sites.length == 15 && decide (r.sites.Pairwise (· < ·)) &&
      r.sites.all (fun a => 1 ≤ a && a ≤ 40 &&
        r.sites.all (fun b => b ≤ a || !(r.sites.contains (2*b-a))))) = true
L59: theorem cantorObservables :
    (rows.filter (fun r => r.sites == cantor)).map
      (fun r => (r.originReturn, r.participation, r.secondMoment)) =
    [(cantorReturn, cantorParticipation, cantorSecondMoment)]
L65: theorem uniqueMaxReturn :
    (rows.filter (fun r => cantorReturn ≤ r.originReturn)).map Row.sites = [cantor]
L68: theorem participationRank :
    rows.countP (fun r => r.participation < cantorParticipation) = 15 ∧
    rows.countP (fun r => cantorParticipation < r.participation) = 4
L72: theorem secondMomentRank :
    rows.countP (fun r => r.secondMoment < cantorSecondMoment) = 12 ∧
    rows.countP (fun r => cantorSecondMoment < r.secondMoment) = 7
L76: def minParticipation : Rat := mkRat 2361183241434822606848 935023827603429821479
L77: def minSecondMoment : Rat := mkRat 3131033330899 34359738368
L79: theorem uniqueMinima :
    (rows.filter (fun r => r.participation ≤ minParticipation)).map
      (fun r => (r.sites, r.participation)) = [(leastParticipation, minParticipation)] ∧
    (rows.filter (fun r => r.secondMoment ≤ minSecondMoment)).map
      (fun r => (r.sites, r.secondMoment)) = [(leastSecondMoment, minSecondMoment)]
L93: private def advance (sites : List Nat) (x carry : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(0, carry)]
  | (l,r) :: tail =>
      let outgoing := if 0 < x && sites.contains x.toNat then r - l else l - r
      (outgoing, carry) :: advance sites (x+2) (l+r) tail
L99: private def amplitudes (sites : List Nat) : Nat → List (Int × Int)
  | 0 => [(1,1)]
  | t+1 => advance sites (-(t : Int)) 0 (amplitudes sites t)
L103: private structure Sums where
  origin : Nat := 0
  fourth : Nat := 0
  second : Nat := 0
  near : Nat := 0
  total : Nat := 0
L110: private def sumProbabilities (x : Int) (acc : Sums) : List (Int × Int) → Sums
  | [] => acc
  | (l,r) :: tail =>
      let p := l.natAbs^2
      let q := r.natAbs^2
      let m := p+q
      sumProbabilities (x+2) {
        origin := acc.origin + (if x = 0 then m else 0)
        fourth := acc.fourth + p^2 + q^2
        second := acc.second + x.natAbs^2 * m
        near := acc.near + (if x.natAbs ≤ 5 then m else 0)
        total := acc.total + m
      } tail
L124: private def matchesRatio (value : Rat) (num den : Nat) : Bool :=
  den > 0 && decide (value.num * (den : Int) = (num : Int) * (value.den : Int))
L130: def scoresMatch (row : Row) : Bool :=
  let s := sumProbabilities (-40) {} (amplitudes row.sites 40)
  let d := 2^41
  matchesRatio row.originReturn s.origin d &&
    matchesRatio row.participation (d*d) s.fourth &&
    matchesRatio row.secondMoment s.second d &&
    matchesRatio row.massWithinFive s.near d &&
    matchesRatio row.norm s.total d
L141: theorem checkedWalk : rows.all scoresMatch = true

#### lab/sparse_formal/LocalWindows.lean
L8: def weight (mask width : Nat) : Nat :=
  ((List.range width).filter fun i => mask.testBit i).length
L11: def hasTriple (mask start step : Nat) : Bool :=
  mask.testBit start && mask.testBit (start + step) && mask.testBit (start + 2 * step)
L14: def freeInWindow (mask width : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range (width - 2 * d)).all fun a => !(hasTriple mask a d)
L17: def cyclicFree (mask period : Nat) (steps : List Nat) : Bool :=
  steps.all fun d => (List.range period).all fun a =>
    !(mask.testBit a && mask.testBit ((a + d) % period) && mask.testBit ((a + 2*d) % period))
L22: theorem sevenWindow :
    ∀ m : Fin 128, freeInWindow m.val 7 [1, 3] = true → weight m.val 7 ≤ 4
L26: theorem sevenPeriodic :
    cyclicFree 45 7 [1, 3] = true ∧ weight 45 7 = 4
L30: theorem rejectedMask : cyclicFree 51 7 [1, 3] = false
L33: theorem ninePeriodic :
    cyclicFree 27 9 [1, 2, 3, 4, 5, 6, 7, 8] = true ∧ weight 27 9 = 4

#### lab/sparse_formal/OneThreeDensity.lean
L7: def count (a : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => count a start len + (a (start + len)).toNat
L12: def Legal (a : Nat → Bool) (n : Nat) : Prop :=
  ∀ x d, (d = 1 ∨ d = 3) → x + 2*d < n →
    (!(a x && a (x+d) && a (x+2*d))) = true
L16: private theorem count_split (a : Nat → Bool) (s m n : Nat) :
    count a s (m+n) = count a s m + count a (s+m) n
L22: private theorem count_le (a : Nat → Bool) (s n : Nat) : count a s n ≤ n
L29: private theorem restrict {a : Nat → Bool} {m n : Nat} (h : Legal a n) (hm : m ≤ n) :
    Legal a m
L32: private def pack (a b c d e f g : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat + 64*g.toNat
L35: private theorem pack_spec : ∀ a b c d e f g : Bool,
    let m
L43: theorem count_seven {a : Nat → Bool} {n s : Nat} (h : Legal a n) (hs : s+7 ≤ n) :
    count a s 7 ≤ 4
L60: theorem finite_upper {a : Nat → Bool} (n : Nat) (h : Legal a n) :
    7 * count a 0 n ≤ 4*n+8
L94: def witness (i : Nat) := (45 : Nat).testBit ((i + 2) % 7)
L96: theorem witness_legal (n : Nat) : Legal witness n
L106: private theorem witness_block (q : Nat) : count witness (7*q) 7 = 4
L110: theorem witness_multiples (q : Nat) : count witness 0 (7*q) = 4*q
L116: private def feasible (n c : Nat) := ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = c
L118: private noncomputable def sizes (n : Nat) : List Nat := by
  classical
  exact 0 :: (List.range (n+1)).filter fun c => decide (feasible n c)
L122: private theorem sizes_ne_nil (n : Nat) : sizes n ≠ []
L125: noncomputable def maximum (n : Nat) := (sizes n).max (sizes_ne_nil n)
L127: theorem le_maximum {a : Nat → Bool} {n : Nat} (h : Legal a n) : count a 0 n ≤ maximum n
L134: theorem maximum_attained (n : Nat) :
    ∃ a : Nat → Bool, Legal a n ∧ count a 0 n = maximum n
L149: theorem maximum_upper (n : Nat) : 7*maximum n ≤ 4*n+8
L154: private theorem maximum_step (n : Nat) : maximum (n+7) ≤ maximum n + 4
L161: theorem maximum_at_multiples (q : Nat) : maximum (7*q) = 4*q
L174: private theorem witness_tail (q r : Nat) (hr : r < 7) : 4*r ≤ 7*count witness (7*q) r
L185: theorem maximum_sandwich (n : Nat) : 4*n ≤ 7*maximum n ∧ 7*maximum n ≤ 4*n+8
L197: theorem density_four_sevenths (q : Nat) (_hq : 0 < q) :
    ∃ n₀, ∀ n ≥ n₀,
      q*(7*maximum n) ≤ q*(4*n)+n ∧ q*(4*n) ≤ q*(7*maximum n)+n
L209: theorem sharp_boundary :
    ∃ a : Nat → Bool, Legal a 5 ∧ 7*count a 0 5 = 4*5+8
L222: theorem boundary_constant_iff (c : Nat) :
    (∀ n, 7*maximum n ≤ 4*n+c) ↔ 8 ≤ c
L235: private theorem five_rigid {a : Nat → Bool} {n s : Nat} (h : Legal a n)
    (hs : s+5 ≤ n) (hw : 4 ≤ count a s 5) :
    a s = true ∧ a (s+1) = true ∧ a (s+2) = false ∧ a (s+3) = true ∧ a (s+4) = true
L250: private theorem maximum_twelve : maximum 12 ≤ 7
L268: theorem maximum_formula (n : Nat) :
    maximum n = if n = 5 then 4 else (4*n+6)/7
L299: theorem rejected_word_fails : ¬ Legal (fun x => (51 : Nat).testBit (x%7)) 8

#### grok-dossier/lean-core/GrokFinite.lean
L18: def mem (m i : Nat) : Bool := (m >>> i) % 2 == 1
L21: def hasAP (k N m : Nat) : Bool :=
  (List.range N).any fun a => (List.range N).any fun d =>
    d ≥ 1 && a + (k - 1) * d < N && (List.range k).all fun i => mem m (a + i * d)
L25: def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => m % 2 + popcount n (m / 2)
L30: def rk (k N : Nat) : Nat :=
  (List.range (2 ^ N)).foldl
    (fun b m => if !hasAP k N m && popcount N m > b then popcount N m else b) 0
L35: def periodicFree (k D : Nat) (w : List Nat) : Bool :=
  (List.range w.length).all fun a => (List.range (D + 1)).all fun d =>
    d == 0 || !((List.range k).all fun i => w.getD ((a + i * d) % w.length) 0 == 1)
L39: def ones (w : List Nat) : Nat := w.foldl (· + ·) 0
L41: def residues (P : Nat) (S : List Nat) : List Nat := (List.range P).map fun i => if S.contains i then 1 else 0
L44: theorem r3_1 : rk 3 1 = 1
L45: theorem r3_2 : rk 3 2 = 2
L46: theorem r3_3 : rk 3 3 = 2
L47: theorem r3_4 : rk 3 4 = 3
L48: theorem r3_5 : rk 3 5 = 4
L49: theorem r3_6 : rk 3 6 = 4
L50: theorem r3_7 : rk 3 7 = 4
L51: theorem r3_8 : rk 3 8 = 4
L52: theorem r3_9 : rk 3 9 = 5
L53: theorem r3_10 : rk 3 10 = 5
L54: theorem r3_11 : rk 3 11 = 6
L55: theorem r3_12 : rk 3 12 = 6
L56: theorem r4_1 : rk 4 1 = 1
L57: theorem r4_2 : rk 4 2 = 2
L58: theorem r4_3 : rk 4 3 = 3
L59: theorem r4_4 : rk 4 4 = 3
L60: theorem r4_5 : rk 4 5 = 4
L61: theorem r4_6 : rk 4 6 = 5
L62: theorem r4_7 : rk 4 7 = 5
L63: theorem r4_8 : rk 4 8 = 6
L64: theorem r4_9 : rk 4 9 = 7
L65: theorem r4_10 : rk 4 10 = 8
L66: theorem r4_11 : rk 4 11 = 8
L67: theorem r5_1 : rk 5 1 = 1
L68: theorem r5_2 : rk 5 2 = 2
L69: theorem r5_3 : rk 5 3 = 3
L70: theorem r5_4 : rk 5 4 = 4
L71: theorem r5_5 : rk 5 5 = 4
L72: theorem r5_6 : rk 5 6 = 5
L73: theorem r5_7 : rk 5 7 = 6
L74: theorem r5_8 : rk 5 8 = 7
L75: theorem r5_9 : rk 5 9 = 8
L76: theorem r5_10 : rk 5 10 = 8
L77: theorem r5_11 : rk 5 11 = 9
L80: theorem erratum_E19 : rk 4 7 = 5 ∧ rk 4 7 ≠ 7 - 1
L83: theorem prop516_k3_N1 : rk 3 1 = 1
L84: theorem prop516_k3_N2 : rk 3 2 = 2
L85: theorem prop516_k3_N3 : rk 3 3 = 2
L86: theorem prop516_k3_N4 : rk 3 4 = 3
L87: theorem prop516_k3_N5 : rk 3 5 = 4
L88: theorem prop516_k3_N6 : rk 3 6 = 4
L89: theorem prop516_k4_N1 : rk 4 1 = 1
L90: theorem prop516_k4_N2 : rk 4 2 = 2
L91: theorem prop516_k4_N3 : rk 4 3 = 3
L92: theorem prop516_k4_N4 : rk 4 4 = 3
L93: theorem prop516_k4_N5 : rk 4 5 = 4
L94: theorem prop516_k4_N6 : rk 4 6 = 5
L95: theorem prop516_k4_N7 : rk 4 7 = 5
L96: theorem prop516_k4_N8 : rk 4 8 = 6
L97: theorem prop516_k5_N1 : rk 5 1 = 1
L98: theorem prop516_k5_N2 : rk 5 2 = 2
L99: theorem prop516_k5_N3 : rk 5 3 = 3
L100: theorem prop516_k5_N4 : rk 5 4 = 4
L101: theorem prop516_k5_N5 : rk 5 5 = 4
L102: theorem prop516_k5_N6 : rk 5 6 = 5
L103: theorem prop516_k5_N7 : rk 5 7 = 6
L104: theorem prop516_k5_N8 : rk 5 8 = 7
L105: theorem prop516_k5_N9 : rk 5 9 = 8
L106: theorem prop516_k5_N10 : rk 5 10 = 8
L111: theorem beta3_52_lower :
    periodicFree 3 52 (residues 65 [0,1,7,8,17,18,21,22,31,32,38,39,51,53]) = true ∧
    ones (residues 65 [0,1,7,8,17,18,21,22,31,32,38,39,51,53]) = 14
L117: theorem beta4_22_lower :
    periodicFree 4 22 [1,0,0,1,0,0,0,0,0,0,0,1,0,1,1,0,1,1,1,0,0,0,0,1,1,1,0] = true ∧
    ones [1,0,0,1,0,0,0,0,0,0,0,1,0,1,1,0,1,1,1,0,0,0,0,1,1,1,0] = 11
L122: theorem beta4_22_word_not_free_at_27 :
    periodicFree 4 27 [1,0,0,1,0,0,0,0,0,0,0,1,0,1,1,0,1,1,1,0,0,0,0,1,1,1,0] = false
L128: theorem roth_escape_margin : 56 * 19 - 6 * 177 = 2 ∧ 177 * 19 = 3363
L130: theorem beta4_22_bracket : 11 * 55 < 23 * 27 ∧ 23 * 43 < 18 * 55 ∧ 18 * 31 < 13 * 43 ∧ 13 * 7 < 3 * 31 ∧ 3 * 16 < 7 * 7
L132: theorem beta3_52_bracket : 14 * 48 < 11 * 65 ∧ 11 * 13 < 3 * 48
L134: theorem sa2_26 : 123372457 < 13 * 10 ^ 7 ∧ 123372457 * 10 ^ 8 / 260000000 = 47450945
L139: theorem erratum_E12 : 27 ^ 11 = 5559060566555523
L142: theorem erratum_E24 : 47588195 * 230000000 < 109452849 * 10 ^ 8 ∧
    109452849 * 10 ^ 8 < 47588196 * 230000000
L145: theorem erratum_E29 : 480612 * 47500000 < 22829073 * 10 ^ 6 ∧
    22829073 * 10 ^ 6 < 480613 * 47500000
L150: theorem erratum_P2 :
    20715833 * 10 ^ 6 ≤ 487432 * 17 * 2500000 ∧
    43538257 * 10 ^ 6 ≤ 483759 * 18 * 5000000 ∧
    22829073 * 10 ^ 6 ≤ 480613 * 19 * 2500000 ∧
    57044927 * 10 ^ 6 ≤ 475375 * 24 * 5000000 ∧
    118697327 * 10 ^ 6 ≤ 474790 * 25 * 10 ^ 7

#### grok-dossier/tsotchke-lab/moonlab/RosenbergAP3.lean
L9: structure Gadget where
  a : Bool
  b : Bool
  c : Bool
  w : Bool
L15: def bit (x : Bool) : Int := if x then 1 else 0
L18: def term (g : Gadget) : Int :=
  let a := bit g.a
  let b := bit g.b
  let c := bit g.c
  let w := bit g.w
  2 * w * c + 3 * (a * b - 2 * a * w - 2 * b * w + 3 * w)
L25: def penalty (g : Gadget) : Int := 2 * bit (g.a && g.b && g.c)
L26: def consistent (g : Gadget) : Prop := g.w = (g.a && g.b)
L28: theorem term_lower (g : Gadget) : penalty g ≤ term g
L32: theorem term_eq_iff (g : Gadget) : term g = penalty g ↔ consistent g
L37: def total (f : Gadget → Int) : List Gadget → Int
  | [] => 0
  | g :: gs => f g + total f gs
L41: theorem total_lower (gs : List Gadget) : total penalty gs ≤ total term gs
L48: theorem total_eq_iff (gs : List Gadget) :
    total term gs = total penalty gs ↔ ∀ g ∈ gs, consistent g
L64: def reducedEnergy (k t : Nat) : Int := -(k : Int) + 2 * (t : Int)
L68: theorem deleting_hit_lowers (k t more : Nat) :
    reducedEnergy k t < reducedEnergy (k + 1) (t + more + 1)

#### neon4-dossier/lean/Neon4Erdos142.lean

#### neon4-dossier/lean/Neon4Erdos142/Core.lean
L12: def HasAP (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)
L16: def APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ HasAP A k
L20: def listMem (S : List Nat) (x : Nat) : Prop := x ∈ S
L23: def ValidSubset (k N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x, x ∈ S → x < N) ∧ APFree (listMem S) k
L27: theorem apFree_mono {A B : Nat → Prop} {k : Nat}
    (hB : APFree B k) (hsub : ∀ x, A x → B x) : APFree A k
L33: theorem apFree_length_mono {A : Nat → Prop} {k l : Nat}
    (hA : APFree A k) (hkl : k ≤ l) : APFree A l
L39: theorem validSubset_mono_N {k M N : Nat} {S : List Nat}
    (hS : ValidSubset k M S) (hMN : M ≤ N) : ValidSubset k N S
L44: theorem validSubset_mono_k {k l N : Nat} {S : List Nat}
    (hS : ValidSubset k N S) (hkl : k ≤ l) : ValidSubset l N S
L49: def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => if b == a then bs else b :: eraseNat a bs
L53: theorem mem_eraseNat_of_ne {a x : Nat} {L : List Nat} (hne : x ≠ a) (hx : x ∈ L) :
    x ∈ eraseNat a L
L69: theorem length_eraseNat_of_mem {a : Nat} {L : List Nat} (ha : a ∈ L) :
    (eraseNat a L).length + 1 = L.length
L87: theorem nodup_subset_length_le :
    ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x, x ∈ L1 → x ∈ L2) → L1.length ≤ L2.length
L104: theorem nodup_filter (p : Nat → Bool) {L : List Nat} (h : L.Nodup) : (L.filter p).Nodup
L118: theorem nodup_map_on {f : Nat → Nat} {L : List Nat}
    (hinj : ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y)
    (h : L.Nodup) : (L.map f).Nodup
L136: theorem validSubset_split_subadditive {k M N : Nat} {S : List Nat}
    (hS : ValidSubset k (M + N) S) :
    ∃ (L R : List Nat), ValidSubset k M L ∧ ValidSubset k N R ∧ S.length = L.length + R.length
L191: theorem validSubset_lipschitz_one {k N : Nat} {S : List Nat}
    (hS : ValidSubset k (N + 1) S) :
    ∃ L : List Nat, ValidSubset k N L ∧ S.length ≤ L.length + 1
L205: theorem carryFree_decomp_unique {m a1 b1 a2 b2 : Nat}
    (ha1 : a1 < m) (ha2 : a2 < m) (heq : a1 + 2 * m * b1 = a2 + 2 * m * b2) :
    a1 = a2 ∧ b1 = b2
L222: theorem carryFree_three_step {m a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 < m) (h1 : a1 < m) (h2 : a2 < m)
    (heq : (a2 + 2 * m * b2) + (a0 + 2 * m * b0) = 2 * (a1 + 2 * m * b1)) :
    a2 + a0 = 2 * a1 ∧ b2 + b0 = 2 * b1
L245: private theorem linear_pair_inc (f : Nat → Nat) (k : Nat)
    (h2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1))
    (h01 : f 0 ≤ f 1) :
    ∀ i, (i < k → f i = f 0 + i * (f 1 - f 0)) ∧
         (i + 1 < k → f (i + 1) = f 0 + (i + 1) * (f 1 - f 0))
L268: private theorem linear_pair_dec (f : Nat → Nat) (k : Nat)
    (h2 : ∀ i, i + 2 < k → f (i + 2) + f i = 2 * f (i + 1))
    (h10 : f 1 ≤ f 0) :
    ∀ i, (i < k → f i + i * (f 0 - f 1) = f 0) ∧
         (i + 1 < k → f (i + 1) + (i + 1) * (f 0 - f 1) = f 0)
L291: def carryFreeList (m : Nat) (A B : List Nat) : List Nat :=
  B.flatMap (fun b => A.map (fun a => a + 2 * m * b))
L295: theorem carryFreeList_length (m : Nat) (A B : List Nat) :
    (carryFreeList m A B).length = A.length * B.length
L305: theorem mem_carryFreeList {m : Nat} {A B : List Nat} {x : Nat} :
    x ∈ carryFreeList m A B ↔ ∃ a b, a ∈ A ∧ b ∈ B ∧ x = a + 2 * m * b
L316: theorem carryFreeList_nodup {m : Nat} {A B : List Nat}
    (hA_nd : A.Nodup) (hA_lt : ∀ a, a ∈ A → a < m) (hB_nd : B.Nodup) :
    (carryFreeList m A B).Nodup
L342: theorem carryFree_product_valid {k m v : Nat} {A B : List Nat}
    (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hA : ValidSubset k m A) (hB : ValidSubset k v B) :
    ValidSubset k (2 * m * v) (carryFreeList m A B) ∧
    (carryFreeList m A B).length = A.length * B.length

#### neon4-dossier/lean/Neon4Erdos142/Saturation.lean
L16: def IsMaximal3APFree (N : Nat) (A : List Nat) : Prop :=
  ValidSubset 3 N A ∧
  ∀ x : Nat, x < N → x ∉ A → HasAP (listMem (x :: A)) 3
L25: def pairBlockers (a b : Nat) : List Nat :=
  [2 * a - b, (a + b) / 2, 2 * b - a]
L28: theorem pairBlockers_length (a b : Nat) : (pairBlockers a b).length = 3
L32: def pairBlockersSym (a b : Nat) : List Nat :=
  if a ≤ b then pairBlockers a b else pairBlockers b a
L35: theorem pairBlockersSym_length (a b : Nat) : (pairBlockersSym a b).length = 3
L40: def allBlockers : List Nat → List Nat
  | [] => []
  | a :: rest => rest.flatMap (pairBlockersSym a) ++ allBlockers rest
L45: theorem flatMap_pairBlockersSym_length (a : Nat) (rest : List Nat) :
    (rest.flatMap (pairBlockersSym a)).length = 3 * rest.length
L55: theorem two_mul_allBlockers_length (A : List Nat) :
    2 * (allBlockers A).length = 3 * A.length * (A.length - 1)
L76: theorem mem_allBlockers_of_pair {A : List Nat} {u v x : Nat}
    (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (hx : x ∈ pairBlockersSym u v) : x ∈ allBlockers A
L110: theorem mem_allBlockers_of_blocked {A : List Nat} {x : Nat}
    (hfree : APFree (listMem A) 3) (_hx_not : x ∉ A)
    (hhas : HasAP (listMem (x :: A)) 3) : x ∈ allBlockers A
L169: theorem saturation_quadratic_bound {N : Nat} {A : List Nat}
    (hmax : IsMaximal3APFree N A) :
    2 * N ≤ 2 * A.length + 3 * A.length * (A.length - 1)
L192: theorem saturation_16_ge_4 {A : List Nat} (hmax : IsMaximal3APFree 16 A) :
    4 ≤ A.length

#### neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean
L23: def base4Shift : Nat → Nat
  | 0 => 0
  | t + 1 => 4 * base4Shift t + 1
L28: theorem three_mul_base4Shift (t : Nat) : 3 * base4Shift t + 1 = 4 ^ t
L36: def base4ZeroOne : Nat → List Nat
  | 0 => [0]
  | t + 1 => (base4ZeroOne t).map (fun u => 4 * u) ++ (base4ZeroOne t).map (fun u => 4 * u + 1)
L41: theorem base4ZeroOne_length (t : Nat) : (base4ZeroOne t).length = 2 ^ t
L49: theorem mem_base4ZeroOne_succ {t x : Nat} :
    x ∈ base4ZeroOne (t + 1) ↔
      ∃ u, u ∈ base4ZeroOne t ∧ (x = 4 * u ∨ x = 4 * u + 1)
L62: theorem base4ZeroOne_nodup (t : Nat) : (base4ZeroOne t).Nodup
L77: theorem base4ZeroOne_le (t : Nat) : ∀ x, x ∈ base4ZeroOne t → x ≤ base4Shift t
L92: theorem base4ZeroOne_no_3ap_eq (t : Nat) :
    ∀ a b c, a ∈ base4ZeroOne t → b ∈ base4ZeroOne t → c ∈ base4ZeroOne t →
      a + c = 2 * b → a = b ∧ b = c
L120: theorem base4ZeroOne_cover (t : Nat) :
    ∀ x, x < 4 ^ t → ∃ a b, a ∈ base4ZeroOne t ∧ b ∈ base4ZeroOne t ∧
      x + a = 2 * b + base4Shift t
L159: theorem hasAP3_of_eq {A : List Nat} {x u v : Nat}
    (hu : u ∈ A) (hv : v ∈ A) (hxnot : x ∉ A) (heq : x + u = 2 * v) :
    HasAP (listMem (x :: A)) 3
L199: def base4SatAt (t N : Nat) : List Nat :=
  (base4ZeroOne t).map (fun u => u + (N - 1 - 2 * base4Shift t))
L202: theorem base4SatAt_length (t N : Nat) : (base4SatAt t N).length = 2 ^ t
L207: theorem base4SatAt_isMaximal (t N : Nat) (hlo : base4Shift t < N) (hhi : N ≤ 4 ^ t) :
    IsMaximal3APFree N (base4SatAt t N)
L238: def base4Bridge (t : Nat) : List Nat :=
  base4ZeroOne t ++ (base4ZeroOne t).map (fun u => u + (2 * base4Shift t + 1))
L241: theorem base4Bridge_length (t : Nat) : (base4Bridge t).length = 2 ^ (t + 1)
L247: theorem base4Bridge_isMaximal (t N : Nat)
    (hlo : 4 ^ t < N) (hhi : N ≤ base4Shift (t + 1) + 1) :
    IsMaximal3APFree N (base4Bridge t)
L304: theorem exists_quartic_bracket (N : Nat) (hN : 1 ≤ N) :
    ∃ t : Nat, base4Shift t < N ∧ N ≤ base4Shift (t + 1) + 1
L322: theorem two_pow_sq (t : Nat) : 2 ^ t * 2 ^ t = 4 ^ t
L334: theorem opposite_erdos_142_pow4_exact (t : Nat) :
    (∃ A : List Nat, IsMaximal3APFree (4 ^ t) A ∧ A.length = 2 ^ t) ∧
    (∀ A : List Nat, IsMaximal3APFree (4 ^ t) A →
      2 * 4 ^ t ≤ 2 * A.length + 3 * A.length * (A.length - 1))
L348: theorem opposite_erdos_142_theta_sqrt_all_N (N : Nat) (hN : 1 ≤ N) :
    (∃ A : List Nat, IsMaximal3APFree N A ∧ A.length * A.length ≤ 4 * N) ∧
    (∀ A : List Nat, IsMaximal3APFree N A →
      2 * N ≤ 2 * A.length + 3 * A.length * (A.length - 1))

#### neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean
L22: def IsMaximal4APFree (N : Nat) (A : List Nat) : Prop :=
  ValidSubset 4 N A ∧
  ∀ x : Nat, x < N → x ∉ A → HasAP (listMem (x :: A)) 4
L37: def pairBlockers4 (A : List Nat) (a b : Nat) : List Nat :=
  if b ≤ 2 * a ∧ A.contains (2 * a - b) then [3 * a - 2 * b, 2 * b - a]
  else if A.contains (2 * b - a) then [2 * a - b, 3 * b - 2 * a]
  else [2 * a - b, 2 * b - a]
L42: theorem pairBlockers4_length (A : List Nat) (a b : Nat) :
    (pairBlockers4 A a b).length = 2
L50: def pairBlockers4Sym (A : List Nat) (a b : Nat) : List Nat :=
  if a ≤ b then pairBlockers4 A a b else pairBlockers4 A b a
L53: theorem pairBlockers4Sym_length (A : List Nat) (a b : Nat) :
    (pairBlockers4Sym A a b).length = 2
L59: def allBlockers4Aux (A : List Nat) : List Nat → List Nat
  | [] => []
  | a :: rest => rest.flatMap (pairBlockers4Sym A a) ++ allBlockers4Aux A rest
L63: def allBlockers4 (A : List Nat) : List Nat := allBlockers4Aux A A
L65: theorem flatMap_pairBlockers4Sym_length (A : List Nat) (a : Nat) (rest : List Nat) :
    (rest.flatMap (pairBlockers4Sym A a)).length = 2 * rest.length
L75: theorem allBlockers4Aux_length (A L : List Nat) :
    (allBlockers4Aux A L).length = L.length * (L.length - 1)
L91: theorem mem_allBlockers4Aux_of_pair {A L : List Nat} {u v x : Nat}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hx : x ∈ pairBlockers4Sym A u v) : x ∈ allBlockers4Aux A L
L124: theorem mem_pairBlockers4_of_blocked {A : List Nat} (hfree : APFree (listMem A) 4)
    {a b x : Nat} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) (hxnot : x ∉ A) :
    -- Case 0: x = a - 2d, a - d ∈ A  (4-AP: x, a-d, a, b)
    ((b ≤ 2 * a ∧ 2 * b ≤ 3 * a ∧ x + 2 * b = 3 * a ∧ (2 * a - b) ∈ A) → x ∈ pairBlockers4 A a b) ∧
    -- Case 1: x = a - d, (a - 2d ∈ A ∨ b + d ∈ A)
    ((b ≤ 2 * a ∧ x + b = 2 * a) → x ∈ pairBlockers4 A a b) ∧
    -- Case 2: x = b + d
    ((x + a = 2 * b) → x ∈ pairBlockers4 A a b) ∧
    -- Case 3: x = b + 2d, b + d ∈ A  (4-AP: a, b, b+d, x)
    ((x + 2 * a = 3 * b ∧ (2 * b - a) ∈ A) → x ∈ pairBlockers4 A a b)
L188: theorem mem_allBlockers4_of_blocked {A : List Nat} {x : Nat}
    (hfree : APFree (listMem A) 4) (hxnot : x ∉ A)
    (hhas : HasAP (listMem (x :: A)) 4) : x ∈ allBlockers4 A
L264: theorem saturation4_quadratic_lower_bound {N : Nat} {A : List Nat}
    (hmax : IsMaximal4APFree N A) :
    N ≤ A.length * A.length
L295: def base5Shift : Nat → Nat
  | 0 => 0
  | t + 1 => 5 * base5Shift t + 1
L300: theorem four_mul_base5Shift (t : Nat) : 4 * base5Shift t + 1 = 5 ^ t
L308: def base5ZeroOneTwo : Nat → List Nat
  | 0 => [0]
  | t + 1 =>
      (base5ZeroOneTwo t).map (fun u => 5 * u) ++
      (base5ZeroOneTwo t).map (fun u => 5 * u + 1) ++
      (base5ZeroOneTwo t).map (fun u => 5 * u + 2)
L315: theorem base5ZeroOneTwo_length (t : Nat) : (base5ZeroOneTwo t).length = 3 ^ t
L322: theorem mem_base5ZeroOneTwo_succ {t x : Nat} :
    x ∈ base5ZeroOneTwo (t + 1) ↔
      ∃ u, u ∈ base5ZeroOneTwo t ∧ (x = 5 * u ∨ x = 5 * u + 1 ∨ x = 5 * u + 2)
L336: theorem base5ZeroOneTwo_nodup (t : Nat) : (base5ZeroOneTwo t).Nodup
L357: theorem base5ZeroOneTwo_le (t : Nat) : ∀ x, x ∈ base5ZeroOneTwo t → x ≤ 2 * base5Shift t
L373: theorem base5ZeroOneTwo_no_4ap_eq (t : Nat) :
    ∀ a b c d, a ∈ base5ZeroOneTwo t → b ∈ base5ZeroOneTwo t →
      c ∈ base5ZeroOneTwo t → d ∈ base5ZeroOneTwo t →
      a + c = 2 * b → b + d = 2 * c → a = b ∧ b = c ∧ c = d
L402: theorem base5ZeroOneTwo_cover (t : Nat) :
    ∀ x, x < 5 ^ t → ∃ u v w,
      u ∈ base5ZeroOneTwo t ∧ v ∈ base5ZeroOneTwo t ∧ w ∈ base5ZeroOneTwo t ∧
      u + w = 2 * v ∧ v + x = 2 * w + base5Shift t
L452: theorem hasAP4_of_eq {A : List Nat} {x u v w : Nat}
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hxnot : x ∉ A)
    (h1 : u + w = 2 * v) (h2 : v + x = 2 * w) :
    HasAP (listMem (x :: A)) 4
L492: def base5Sat4 (t : Nat) : List Nat :=
  (base5ZeroOneTwo t).map (fun u => u + base5Shift t)
L495: theorem base5Sat4_length (t : Nat) : (base5Sat4 t).length = 3 ^ t
L499: theorem base5Sat4_isMaximal (t : Nat) : IsMaximal4APFree (5 ^ t) (base5Sat4 t)
L526: theorem opposite_erdos_142_k4_pow5_sandwich (t : Nat) :
    (∃ A : List Nat, IsMaximal4APFree (5 ^ t) A ∧ A.length = 3 ^ t) ∧
    (∀ A : List Nat, IsMaximal4APFree (5 ^ t) A → 5 ^ t ≤ A.length * A.length)

#### neon4-dossier/lean/Neon4Erdos142/ExactWitnesses.lean
L17: def is3APFreeBool (A : List Nat) : Bool :=
  A.all fun a =>
    A.all fun b =>
      if a < b then
        !(A.contains (2 * b - a))
      else
        true
L26: theorem apFree3_of_bool {A : List Nat} (h : is3APFreeBool A = true) :
    APFree (listMem A) 3
L45: def checkSatCertBool (N : Nat) (A : List Nat) (cert : Nat → Nat × Nat) : Bool :=
  (List.range N).all fun x =>
    if A.contains x then true
    else
      let p := cert x
      let a := p.1
      let b := p.2
      A.contains a && A.contains b && decide (a < b) &&
        (x + b == 2 * a || a + b == 2 * x || a + x == 2 * b)
L56: theorem maximal_of_satCert {N : Nat} {A : List Nat} {cert : Nat → Nat × Nat}
    (hnd : A.Nodup)
    (hlt : A.all (fun x => decide (x < N)) = true)
    (hfree : is3APFreeBool A = true)
    (hsat : checkSatCertBool N A cert = true) :
    IsMaximal3APFree N A
L113: def satWitness16 : List Nat := [5, 6, 9, 10]
L116: def cert16 (x : Nat) : Nat × Nat :=
  match x with
  | 0 => (5, 10)   -- 0, 5, 10
  | 1 => (5, 9)    -- 1, 5, 9
  | 2 => (6, 10)   -- 2, 6, 10
  | 3 => (6, 9)    -- 3, 6, 9
  | 4 => (5, 6)    -- 4, 5, 6
  | 7 => (5, 6)    -- 5, 6, 7
  | 8 => (6, 10)   -- 6, 8, 10
  | 11 => (9, 10)  -- 9, 10, 11
  | 12 => (6, 9)   -- 6, 9, 12
  | 13 => (5, 9)   -- 5, 9, 13
  | 14 => (6, 10)  -- 6, 10, 14
  | 15 => (5, 10)  -- 5, 10, 15
  ...
L132: theorem satWitness16_maximal : IsMaximal3APFree 16 satWitness16
L138: theorem exact_s3_16_eq_4 :
    (∃ A : List Nat, IsMaximal3APFree 16 A ∧ A.length = 4) ∧
    (∀ A : List Nat, IsMaximal3APFree 16 A → 4 ≤ A.length)
L145: def cantorCrystal14 : List Nat := [0, 1, 3, 4, 9, 10, 12, 13]
L149: def ternaryCert (x : Nat) : Nat × Nat :=
  let d0 := x % 3
  let d1 := (x / 3) % 3
  let d2 := (x / 9) % 3
  let a0 := if d0 == 1 then 1 else 0
  let b0 := if d0 == 0 then 0 else 1
  let a1 := if d1 == 1 then 1 else 0
  let b1 := if d1 == 0 then 0 else 1
  let a2 := if d2 == 1 then 1 else 0
  let b2 := if d2 == 0 then 0 else 1
  (a0 + 3 * a1 + 9 * a2, b0 + 3 * b1 + 9 * b2)
L161: theorem cantorCrystal14_valid : ValidSubset 3 14 cantorCrystal14 ∧ cantorCrystal14.length = 8
L167: theorem cantorCrystal14_blocks_all_27 : IsMaximal3APFree 27 cantorCrystal14
L172: theorem carryFree_cantor_squared :
    ValidSubset 3 392 (carryFreeList 14 cantorCrystal14 cantorCrystal14) ∧
    (carryFreeList 14 cantorCrystal14 cantorCrystal14).length = 64

#### neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean
L20: def AsympEquiv (f g : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
    (q - 1) * g N ≤ q * f N ∧ (q - 1) * f N ≤ q * g N
L24: theorem asympEquiv_refl (f : Nat → Nat) : AsympEquiv f f
L33: theorem tautology_exploit_unconstrained_asymptotic (r : Nat → Nat → Nat) :
    ∃ answer : Nat → Nat → Nat, ∀ k : Nat, AsympEquiv (r k) (answer k)
L40: def OAI_HasAP (A : Nat → Prop) (k : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)
L43: def OAI_APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ OAI_HasAP A k
L48: def FC_HasNontrivialAP (A : Nat → Prop) (k : Nat) : Prop :=
  1 < k ∧ ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → A (a + i * d)
L51: def FC_APFree (A : Nat → Prop) (k : Nat) : Prop :=
  ¬ FC_HasNontrivialAP A k
L55: theorem oai_eq_fc_of_ge_two (A : Nat → Prop) {k : Nat} (hk : 2 ≤ k) :
    OAI_APFree A k ↔ FC_APFree A k
L64: theorem oai_vs_fc_diverge_k0 :
    ¬ OAI_APFree (fun _ => False) 0 ∧ FC_APFree (fun _ => False) 0
L74: theorem oai_vs_fc_diverge_k1 :
    ¬ OAI_APFree (fun x => x = 0) 1 ∧ FC_APFree (fun x => x = 0) 1
L88: def CycHasAP3_DefA (N : Nat) (A : Nat → Prop) : Prop :=
  ∃ a d : Nat, a < N ∧ 0 < d ∧ d < N ∧
    A a ∧ A ((a + d) % N) ∧ A ((a + 2 * d) % N)
L93: def CycHasAP3_DefB (N : Nat) (A : Nat → Prop) : Prop :=
  ∃ a d : Nat, a < N ∧ 0 < d ∧ d < N ∧
    a ≠ (a + d) % N ∧ a ≠ (a + 2 * d) % N ∧ (a + d) % N ≠ (a + 2 * d) % N ∧
    A a ∧ A ((a + d) % N) ∧ A ((a + 2 * d) % N)
L100: theorem cyclic_defA_vs_defB_diverge_mod2 :
    CycHasAP3_DefA 2 (fun x => x < 2) ∧ ¬ CycHasAP3_DefB 2 (fun x => x < 2)

#### neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean
L15: def PatchedRelOne (f g : Nat → Nat) : Prop :=
  ∀ m : Nat, 2 ≤ m → ∃ N₀ : Nat, ∀ N ≥ N₀,
    (m - 1) * g N ≤ m * f N ∧ m * f N ≤ (m + 1) * g N
L20: theorem log2_two_pow_succ_sub_one (k : Nat) :
    Nat.log2 (2 ^ (k + 1) - 1) = k
L33: theorem le_two_pow_succ_sub_one (n : Nat) : n ≤ 2 ^ (n + 1) - 1
L44: theorem nat_log2_truncation_not_harmless_for_relOne :
    ¬ PatchedRelOne (fun N => N) (fun N => 2 ^ Nat.log2 N)

#### neon4-dossier/lean/Neon4Erdos142/Reductions.lean
L16: def natProd (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | J + 1 => natProd f J * f J
L25: theorem dyadic_telescoping_identity (r : Nat → Nat) (J : Nat) :
    r (2 ^ J) * natProd (fun j => 2 * r (2 ^ j)) J =
    (2 ^ J * r 1) * natProd (fun j => r (2 ^ (j + 1))) J
L53: theorem pigeonhole_adjacent_ratio (a : Nat → Nat) (p q m : Nat)
    (hpos : ∀ i, i ≤ m → 0 < a i)
    (hsep : q ^ m * a 0 < p ^ m * a m) :
    ∃ j : Nat, j < m ∧ q * a j < p * a (j + 1)
L91: theorem monotone_grid_squeeze {r f : Nat → Nat} {n0 N n1 A B C D P Q : Nat}
    (hr_mono : ∀ x y, x ≤ y → r x ≤ r y)
    (hf_mono : ∀ x y, x ≤ y → f x ≤ f y)
    (hlo : n0 ≤ N) (hhi : N ≤ n1)
    (hlb0 : A * f n0 ≤ B * r n0)
    (hub1 : D * r n1 ≤ C * f n1)
    (hgrid : Q * f n1 ≤ P * f n0) :
    A * Q * f N ≤ B * P * r N ∧ D * Q * r N ≤ C * P * f N
L124: theorem nonvacuity_pigeonhole :
    ∃ j : Nat, j < 2 ∧ 4 * (2 ^ j) < 3 * (2 ^ (j + 1))
L133: theorem adversarial_pigeonhole_equality_fails :
    ¬ (∃ j : Nat, j < 2 ∧ 2 * (2 ^ j) < 1 * (2 ^ (j + 1)))

#### neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean
L16: def intSum : List Int → Int
  | [] => 0
  | v :: vs => v + intSum vs
L21: def intSqSum : List Int → Int
  | [] => 0
  | v :: vs => v * v + intSqSum vs
L26: theorem int_sq_nonneg (x : Int) : 0 ≤ x * x
L31: theorem intSqSum_nonneg (vs : List Int) : 0 ≤ intSqSum vs
L43: def sos2QuadForm (v0 : Int) (vs : List Int) : Int :=
  4 * v0 * v0 + 4 * v0 * intSum vs + intSum vs * intSum vs + intSqSum vs
L48: theorem sos2_moment_matrix_psd (v0 : Int) (vs : List Int) :
    0 ≤ sos2QuadForm v0 vs
L80: structure SA2Feasible3AP (e1 ex ey : Int) : Prop where
  norm_pos : 0 < e1
  y_nonneg : 0 ≤ ey
  y_le_x : ey ≤ ex
  rlt_upper : ex + ex - ey ≤ e1
  ap_linear : ex + ex + ex ≤ 2 * e1
  ap_deg2_lift : ey + ey ≤ ex
  ap_deg2_comp : 2 * ex + ex + ex - ey - ey ≤ 2 * e1
  ap_outside_pos : 3 * ey ≤ 2 * ex
  ap_outside_comp : 5 * ex - 3 * ey ≤ 2 * e1
L97: theorem sos2_sa2_blindness_barrier (N : Nat) :
    SA2Feasible3AP 4 2 1 ∧
    (∀ (v0 : Int) (vs : List Int), 0 ≤ sos2QuadForm v0 vs) ∧
    (intSum (List.replicate N (2 : Int)) = 2 * (N : Int))
L115: theorem sa2_full_four_sevenths_barrier (N : Nat) :
    SA2Feasible3AP 7 4 2 ∧
    (intSum (List.replicate N (4 : Int)) = 4 * (N : Int))

#### neon4-dossier/lean/Neon4Erdos142/TranscriptUnstudiedAudits.lean
L47: def IsHolographicMembrane (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ b d, b < N → A b = true → 1 ≤ d → d ≤ b → b + d < N → A (b - d) ≠ A (b + d)
L51: private theorem bool_ne_true_right {x y : Bool} (hne : x ≠ y) (hy : y = true) : x = false
L54: private theorem bool_ne_false_right {x y : Bool} (hne : x ≠ y) (hy : y = false) : x = true
L57: private theorem bool_ne_true_left {x y : Bool} (hne : x ≠ y) (hx : x = true) : y = false
L60: private theorem bool_ne_false_left {x y : Bool} (hne : x ≠ y) (hx : x = false) : y = true
L65: theorem holographic_membrane_no_interior_ge4 (N : Nat) (A : Nat → Bool)
    (hM : IsHolographicMembrane N A) (b : Nat)
    (hlo : 4 ≤ b) (hhi : b + 4 < N) (hb : A b = true) : False
L134: private theorem membrane_reflect (N : Nat) (A : Nat → Bool)
    (hM : IsHolographicMembrane N A) :
    IsHolographicMembrane N (fun x => A (N - 1 - x))
L145: private theorem membrane_no_3 (N : Nat) (A : Nat → Bool)
    (hN : 8 ≤ N) (hM : IsHolographicMembrane N A) (h3 : A 3 = true) : False
L177: private theorem membrane_no_2 (N : Nat) (A : Nat → Bool)
    (hN : 8 ≤ N) (hM : IsHolographicMembrane N A) (h2 : A 2 = true) : False
L205: theorem holographic_membrane_only_boundary_four (N : Nat) (A : Nat → Bool)
    (hN : 8 ≤ N) (hM : IsHolographicMembrane N A) (b : Nat)
    (hbN : b < N) (hb : A b = true) :
    b = 0 ∨ b = 1 ∨ b = N - 2 ∨ b = N - 1
L236: def boundaryFour (N x : Nat) : Bool :=
  if x = 0 then true
  else if x = 1 then true
  else if x = N - 2 then true
  else if x = N - 1 then true
  else false
L245: theorem holographic_membrane_four_achievable (N : Nat) (hN : 5 ≤ N) :
    IsHolographicMembrane N (boundaryFour N)
L292: def erosionStep (N : Nat) (A : Nat → Prop) (b : Nat) : Prop :=
  A b ∧ ¬ ∃ d, 1 ≤ d ∧ d ≤ b ∧ b + d < N ∧ A (b - d) ∧ A (b + d)
L298: theorem midpoint_erosion_one_step_collapse (N : Nat) (hN : 3 ≤ N) (b : Nat) :
    erosionStep N (fun x => x < N) b ↔ (b = 0 ∨ b = N - 1)
L317: def popParity : Nat → Bool
  | 0 => false
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
    xor (decide ((n + 1) % 2 = 1)) (popParity ((n + 1) / 2))
L323: private theorem popParity_zero : popParity 0 = false
L326: private theorem popParity_eq (n : Nat) :
    popParity n = xor (decide (n % 2 = 1)) (popParity (n / 2))
L332: private theorem popParity_double (b : Nat) : popParity (2 * b) = popParity b
L338: private theorem popParity_xor (a c : Nat) :
    popParity (a ^^^ c) = xor (popParity a) (popParity c)
L358: theorem xor_shift_odd_popcount_valid (a b c : Nat)
    (ha : popParity a = true) (hb : popParity b = true) (hc : popParity c = true) :
    a ^^^ c ≠ 2 * b
L367: def oddPopCount : Nat → Nat
  | 0 => 0
  | n + 1 => oddPopCount n + if popParity n then 1 else 0
L371: private theorem popParity_pair_opposite (k : Nat) :
    popParity (2 * k + 1) = !(popParity (2 * k))
L383: theorem odd_popcount_count_even (m : Nat) : oddPopCount (2 * m) = m
L395: def parityPerm : Nat → List Nat → List Nat
  | 0, xs => xs
  | fuel + 1, xs =>
    let odds := (xs.filter (fun x => x % 2 == 1)).map (fun x => x / 2)
    let evens := (xs.filter (fun x => x % 2 == 0)).map (fun x => x / 2)
    (parityPerm fuel odds).map (fun y => 2 * y + 1) ++
    (parityPerm fuel evens).map (fun y => 2 * y)
L405: def HasMonotone3AP (L : List Nat) : Prop :=
  ∃ i j k, ∃ (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j ∧ j < k ∧ L[i] ≠ L[k] ∧ L[i] + L[k] = 2 * L[j]
L410: private theorem mem_parityPerm (fuel : Nat) (xs : List Nat) (x : Nat) :
    x ∈ parityPerm fuel xs ↔ x ∈ xs
L427: private theorem length_parityPerm (fuel : Nat) (xs : List Nat) :
    (parityPerm fuel xs).length = xs.length
L448: private theorem parityPerm_no_monotone_3ap (fuel : Nat) (xs : List Nat)
    (hbnd : ∀ x ∈ xs, x < 2 ^ fuel) : ¬ HasMonotone3AP (parityPerm fuel xs)
L531: private theorem lt_two_pow_self (n : Nat) : n < 2 ^ n
L539: theorem parity_split_perm_monotone_3ap_free (N : Nat) :
    (parityPerm N (List.range N)).length = N ∧
    (∀ x, x ∈ parityPerm N (List.range N) ↔ x < N) ∧
    ¬ HasMonotone3AP (parityPerm N (List.range N))
L556: theorem parity_locked_mod4_valid (a b c : Nat)
    (ha : a % 4 = 0 ∨ a % 4 = 1) (hb : b % 4 = 0 ∨ b % 4 = 1) (hc : c % 4 = 0 ∨ c % 4 = 1)
    (hsum : a + c = 2 * b) (hpac : a % 2 = c % 2) :
    b % 2 = a % 2
L567: theorem klein_bottle_half_interval_valid (N a b c : Nat)
    (ha : a ≤ N / 2) (hb : b ≤ N / 2) (hc : c ≤ N / 2) :
    a + c + 2 * b ≠ 2 * N + 2
L577: theorem braid_step_ge2_parity_split (A : Nat → Prop)
    (hBraid : ∀ a d, 2 ≤ d → A a → A (a + d) → A (a + 2 * d) → False) :
    (∀ x d, 1 ≤ d → A (2 * x) → A (2 * (x + d)) → A (2 * (x + 2 * d)) → False) ∧
    (∀ x d, 1 ≤ d → A (2 * x + 1) → A (2 * (x + d) + 1) → A (2 * (x + 2 * d) + 1) → False)
L600: theorem omega_dual_fiber_3ap_free (Ω : Nat → Nat) (A : Nat → Prop)
    (hOm : ∀ a d, 1 ≤ d → A a → A (a + d) → A (a + 2 * d) →
      Ω a + Ω (a + 2 * d) = 2 * Ω (a + d) → False)
    (m a d : Nat) (hd : 1 ≤ d)
    (h1 : A a ∧ Ω a = m) (h2 : A (a + d) ∧ Ω (a + d) = m) (h3 : A (a + 2 * d) ∧ Ω (a + 2 * d) = m) :
    False
L611: def HasBoundedGaps (prev N τ : Nat) : List Nat → Prop
  | [] => N ≤ prev + τ
  | x :: xs => x ≤ prev + τ ∧ HasBoundedGaps x N τ xs
L619: theorem syndetic_gap_size_lb (prev N τ : Nat) (L : List Nat)
    (hg : HasBoundedGaps prev N τ L) :
    N ≤ prev + τ * (L.length + 1)
```
