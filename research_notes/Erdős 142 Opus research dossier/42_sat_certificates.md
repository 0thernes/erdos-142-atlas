AI-assisted working document, not peer-reviewed.

Prepared for the user by claude-sonnet-5-5 (repo campaign, SAT and certificate programme planner), 2026-12-01 11:38 PT.

# 42 — The SAT and certificate programme: inventory, tools, pipeline design, measurements, backlog

Worked from commit `c2aa10bf7735549c4288f9a298005f264be1a764`. `HEAD` moved to `fb4c61df10fec974eada50f6298da4b9dd494da7` during the pass (white-paper and site rebuilds, a Lean CI Windows port). None of those commits touched the SAT harness, so nothing below depends on the move. Companion file: `reconciled/SAT_backlog.csv` (48 rows: INF1-INF6 for infrastructure and SB01-SB42 for claims). Labels follow AGENTS.md (`verified`, `computer-assisted`, `reported`, `unverified`, ...). "Measured" means this pass ran it. "Extrapolated" means a fit, not a measurement.

Nothing here claims a solution of Erdős #142. Every item is a finite fact, and the point of the programme is to say what kind of evidence stands behind each one.

---

## 0. The short version

1. **What exists.** One real certificate lane: Grok's 312 UNSAT upper bounds for r_k(N) (k=3: N 3-77, k=4: N 4-67, k=5: N 5-102, k=6: N 6-80), each checked by `drat-trim` and by `cake_lpr` (the CakeML checker proved correct in HOL4). Its trusted base is the CNF encoder, which is not verified and has no second implementation. Everything else (OEIS b-files to 211/142/115/147, the Opus branch-and-bound recomputation to 152/109/107, saturation numbers, cyclic caps, game thresholds, group caps, supersaturation) is search output, or a witness, or a checked-by-C++ potential function, or a small kernel-checked `decide`.
2. **What is missing.** (a) No Lean statement connects the CNF to "no k-AP-free subset of [N] of size T". (b) No certificate for 199 non-jump steps of the b-files beyond Grok's range (k=3: 113 steps N 78-211; k=4: 49; k=5: 10; k=6: 27). (c) No Lean witness theorem for most jump nodes. (d) The replay is not run by CI (`.github/workflows/grok-certs.yml` checks only the receipt count). (e) Saturation numbers beyond n=49 (k=3) and n=39 (k=4), cyclic caps beyond p=47, and the game thresholds have no certificate at all.
3. **The tools were closer than reported.** `GR49` describes the Grok seat's box (no make/g++, no native CaDiCaL). On this machine every elan toolchain ships `cadical.exe` 2.1.2 (DRAT, LRAT and FRAT output), the C compiler is MinGW GCC 16.1.0, WSL has GCC 13.3, `minisat` 2.2.1 and `z3` 4.8.12. Missing: `kissat`, `drat-trim` and `lrat-check` as installed programs (other agents left source copies in temp folders, I compiled my own), `dpr-trim`, `cake_lpr`, `python-sat`, OR-tools.
4. **Prototype (measured).** I wrote two CNF encoders and a plain-Python reference, a C++ brute force, a C++ equivalence checker, a 230-line DRUP-emitting CDCL, and a pipeline. Result: all 585 encoder-equivalence cases pass (negative control caught), brute force equals the repository b-file for k=3 N=5..56, and **161 UNSAT instances (k=3 N 30-78, k=4 N 20-60, k=5 N 20-90) were solved by the Lean-bundled CaDiCaL with direct LRAT output and re-checked by the C LRAT checker, all VERIFIED**, plus 29 window-chain instances (k=3, N 60-88) and 52 proofs through the independent DRUP route (`drat-trim -L`). 51 of 51 truncated-proof controls were rejected. Seven of these certificates were also turned into core-Lean theorems `cnf.Unsat` (N=8..32).
5. **The Lean bridge has a policy conflict.** Core Lean 4.35 already contains a verified LRAT checker: `Std.Tactic.BVDecide.LRAT.check_sound : check lratProof cnf → cnf.Unsat`. It works with `native_decide` (measured, N<=32). `decide +kernel` is stuck (measured, N=8) at `Assignment.ofClause`. The repository's own `scripts/lean_sorry_fence_audit.py` (called from `ci.yml:167-170`) rejects `native_decide` everywhere. Someone must choose between a new fenced tier, a kernel-reducible re-implementation, or leaving the proof layer to `cake_lpr`.
6. **Scale (measured and extrapolated).** Plain CDCL with LRAT certifies r_3(N) up to N about 78-88 in minutes (0.7 to 1.2 GB of LRAT at the top); the cost grows by about 1.21 per unit of N for k=3 and k=4 (plain encoding) (Grok's glucose4 data give the same 1.213). Extrapolating to N=187..211 gives 10^13 seconds and petabytes of LRAT, so those need a cluster plus a smarter decomposition, as Ergezer's 7,850 worker-hours show. r_3(212) is open research. k=5 is easy to N=115.

---

## 1. Inventory: every finite claim and the evidence behind it

Evidence classes used in the table. **E0** search with no certificate (only a program's word). **E1** witness only (lower bound, re-checked by code). **E2** upper-bound certificate checked by in-repo non-formal code (integer potential function, LP dual, exhaustive closure). **E3** DRAT/LRAT proof checked by `drat-trim` and/or `cake_lpr` (encoder trusted). **E4** Lean kernel-checked theorem (core Lean `decide`). Sources: `research_notes/.../93_claims_ledger.csv` (1,719 rows; `claim_tag`: documentary 708, paper proof 601, numerical 233, conjecture 138, kernel-checked 25, certificate-checked 14; finite-claim key families VALUE 83, DENSITY 31, COMPUTE 123, CONSTRUCT 80), notes 05, 24, 27, C1, `FINDINGS.tsv` (554 lines), `BOUND_ZOO.csv` (126 rows), `lean/`, `neon4-dossier/`, `mcode-lab/`, `grok-dossier/`.

| # | Family | Claim and range | E0 | E1 | E2 | E3 | E4 | Gap |
|---|---|---|---|---|---|---|---|---|
| F1a | r_k(N) upper bounds, Grok range | 312 UNSAT rows (k=3: 75 N<=77, k=4: 64 N<=67, k=5: 98 N<=102, k=6: 75 N<=80) | | | | **yes** (`grok-dossier/lab/verified_sat/results.jsonl`, 312/312) | r_3<=12, r_4<=11, r_5<=11 by `decide` (`grok-dossier/lean-core/GrokFinite.lean`) | encoder unverified, no second encoder, not in CI |
| F1b | r_k(N) lower bounds | witness at every jump node, k=3..6 | Python/C re-checks (ledger E142-C-0791: 33+45+61 witnesses; Grok G2 witness in each row) | yes | | | `lean/FiniteFrontier.lean`, `GrokWitness.lean`, `Witness211.lean` cover a handful | no Lean witness theorem for most of the 42+57+66+94 = 259 jump nodes |
| F1c | r_k(N), beyond Grok range, OEIS b-files | k=3 N 78-211, k=4 N 68-142, k=5 N 103-115, k=6 N 81-147 | b-files (Cariboni 2018, method unpublished); published brute force to N=186 (GGK, Dybizbański EJC 2012: N<=123) | | | none | none | 113+49+10+27 = **199 non-jump steps** with no certificate in this repository |
| F1d | r_k(N), Opus recomputation | k=3 N<=152, k=4 N<=109, k=5 N<=107 (368 values) | **E0**: bitset B&B, 197 UNSAT steps + 23 split-bound (PRE) steps, no proof (note C1 §1) | witnesses double-checked | | overlap with F1a | | of C1's UNSAT steps, **92 lie beyond Grok's certified range** (k=3: 62 in N 78-152; k=4: 26 in N 68-109; k=5: 4 in N 103-107); the 23 PRE steps are derivable from smaller values and need only an arithmetic lemma |
| F1e | r_3(212) in {43,44} | open | Ergezer arXiv:2606.04016: ~7,850 worker-hours, 2 unresolved chunks; DRAT for the closed chunks (slowest drat-trim check 80,960.68 s, `reported`) | 43-witness | | not inspected here | Ergezer ships Lean files (R3Base etc.) as targets | open research |
| F2 | Maximum-set counts | A262347 for N<=108 (C1 enumeration, agrees with OEIS), orbit and uniqueness tables | **E0** (two programs) | | | | | no counting certificate; research-level |
| F3 | Szekeres and min-span records | r_3((3^n+1)/2)=2^n for n<=5; a(n) records (Wroblewski DB 306 entries); Pegg counterexample a(128)<=1092; r_3(215)>=44 | n<=5 equality rests on F1c/F1d | witnesses re-checked by three codes (ledger E142-C-0736) | | N<=77 only | few | n=5 (N=122, 123) beyond certified range; n=6 (N=365) open |
| F4 | Bounded-difference densities beta_3(D), D=1..27 | 2/3,2/3,1/2,4/9,4/9,4/9,4/9,4/9,2/5,4/11,1/3,56/177,6/19x4 (D<=16); 6/19 (D 13-18); 8/27 (D 19-26); 2/7 (D=27) | | periodic words (Lean `decide` for some) | **yes**: integer potentials checked edge by edge by independent C++/Python (D=19: 14,273,328 windows, 19,925,242 edges) | | `lean/FiniteFrontier.lean`, `Cutoff23Plateau.lean`, `Period78.lean`: words and conditional deductions, not the potentials | potentials are checked by two C++ programs, not by Lean; cannot be SAT |
| F5 | beta_4(D), beta_5(D) | beta_4(1..6), beta_4(7)=beta_4(8)=6/11, beta_4(22)=16/39, beta_4(23..26)=11/27; beta_5(1..5), beta_5(6)=11/17 | | words | E2 (dump replays: k=4 D=22 is 94,724,059 histories, 29 s, 2.1 GB) | | `Period78.lean`, `Cutoff23Plateau.lean` | upper inequality not in Lean |
| F6 | Sherali-Adams / Lasserre values | U(N)<N/2 for N>=17, first-round SA value 4N/7, PSD separations | | | **E2**: exact-rational duals `sa_round2_cert_N16..19.json` | | `SoSBarrier.lean` (feasible side), `GrokU.lean` (U(1), U(3)) | no LP-value definition; Farkas certificate not checked in Lean |
| F7 | Saturation numbers | s_3(n), n<=65; s_4(n), n<=44; four-term minima 7,8 for n 12-20 with minimizer counts | search (Neon Rust) | 109 witnesses valid and maximal (Eshkol checker, `lab/saturation_endpoints/verify.py`) | | | combinatorial theorems in `Saturation.lean`, `Base4Saturation.lean`, `ExactWitnesses.lean` | minimality: independent HiGHS MILP to n=49 (k=3) and n=39 (k=4); **single implementation beyond**; no SAT proof |
| F8 | Cyclic caps cap_3(Z_n) | mcode: 52 numeric values for periods 3..60, 7 null; GR106: cap_3(Z_53)=11, Z_59=12, Z_61=13 | HiGHS MILP, B&B | | | | | convention bug MC01 (even p, degenerate difference); no certificates |
| F9 | Group caps, order 64 | 4-AP-free: Heisenberg H_4 optimum 32, Z_8^2 28, Z_4^3 36 | parity exhaustion and MILP | | | | `lab/astra_heisenberg/*.lean` (five-term and coset results) | no certificate for "33 is impossible" |
| F10 | Positional games | Maker-Breaker 3-AP on [N]: Maker-first N=5, Breaker-first N=10; k=4: 13 and 17; k=5 Maker loses N 16-19 (N=20 killed at 1.6 GB); Avoider-Enforcer and Waiter-Client thresholds (Neon C24) | **E0**: memoised minimax, two programs agree for k=3 | | | | | no strategy certificates; k=4 Breaker-first single program |
| F11 | Supersaturation m(N,t) | N=3..36 | CP-SAT, no certificate (`FINDINGS.tsv` GR40) | | | | | no certificate |
| F12 | Small finite counterexamples and errata | r_4(7)=5 refutes OP01 formula; a(128)<=1092 refutes Pegg; E12, E19, E24, E29, P-2, P-7 arithmetic | | | | | `GrokFinite.erratum_*`, `prop516_*` (`decide`) | Pegg witness (128 elements in [1,1092]) not in Lean |
| F13 | Documentary finite facts | vdW and Schur small values, cap sets 1,2,4,9,20,45,112, Golomb 28 | literature | | | | | portal facts; low priority |

### 1.1 How the Grok harness works (read, not rerun: `python-sat` is not installed here)

`grok-dossier/lab/g2_sat_cert.py` builds, for each (k, N) with claimed r, the CNF "S contains no k-AP and |S| >= r+1": one variable per element, one negative k-clause per k-AP with d from 1 to (N-1)//(k-1), and a sequential-counter cardinality encoding from `pysat.card.CardEnc.atleast(..., EncType.seqcounter)`. There is no symmetry breaking and no lemma from smaller N. It solves with glucose4 and `with_proof=True` and stores the CNF and DRUP SHA-256. `grok-dossier/lab/verified_sat/lrat_replay.py` then, per row: rebuilds the CNF and matches the hash (312/312 match), regenerates the DRUP proof and matches the archived proof hash (312/312), runs `drat-trim cnf proof -L lrat`, and runs `cake_lpr cnf lrat --CML_HEAP_SIZE=2048 --CML_STACK_SIZE=256`, accepting only `s VERIFIED UNSAT`. Proof files are deleted after checking; `results.jsonl` keeps SHA-256 and sizes. Reported totals: drat-trim 784.7, 1051.8, 603.5 and 435.6 s for k=3..6 (2,875.6 s), cake_lpr 106.2, 112.9, 62.6 and 60.8 s (342.5 s), largest LRAT 323, 463, 596 and 431 MB, total LRAT about 6.7 GB.

What this establishes: the CNF with that hash is unsatisfiable, by a formally verified checker. What it does not: that the CNF means what the README says (concern `GR70` already states this), and nothing connects it to a Lean statement.

### 1.2 Certificate-gap arithmetic (derived by this pass from the four b-files)

A value r_k(N) for all N<=M follows from (i) a witness at each jump node (r(N)=r(N-1)+1) and (ii) an UNSAT result at each non-jump node (T=r(N-1)+1). The step r(N)<=r(N-1)+1 is a trivial Lipschitz fact and needs no solver. Grok's rows prove the stronger T=r(N)+1 even at jump nodes, so they spend effort where none is needed.

| k | b-file to | jumps | non-jumps | non-jumps in Grok range | non-jumps beyond | jump witnesses beyond |
|---|---|---|---|---|---|---|
| 3 | 211 | 42 | 168 | 55 (N<=77) | **113** (N 78-211) | 21 |
| 4 | 142 | 57 | 84 | 35 (N<=67) | **49** (N 69-142) | 26 |
| 5 | 115 | 66 | 48 | 38 (N<=102) | **10** (N 103-115) | 3 |
| 6 | 147 | 94 | 52 | 25 (N<=80) | **27** (N 81-147) | 40 |

---

## 2. Tools on this machine (checked 2026-12-01; nothing installed)

| Tool | Where | Version | Notes |
|---|---|---|---|
| CaDiCaL | `bin/cadical.exe` in each of the four elan toolchains (Lean 4.33.1, 4.34.1, 4.35.0, 4.37.0-rc1) | 2.1.2 | `--lrat`, `--frat`, `--no-binary`, `--checkproof` (internal). **Used for the measurements.** `-t` is not an option in this build; time limits must come from the caller. |
| C compiler, Windows | MinGW-W64 UCRT | GCC/g++ 16.1.0 | also `clang.exe` in the Lean toolchains; CMake present, no `make` on PATH |
| WSL2 Ubuntu 24.04 | 24 logical CPUs, 23 GB visible | GCC/g++ 13.3.0, Python 3.12.3, git, curl | no pip, no cmake, no cargo/rustc |
| minisat | WSL | 2.2.1 (Debian build) | no DRAT output |
| z3 | WSL | 4.8.12 | `sat.drat.file=` writes a proof, but `drat-trim` rejects it (measured: "conflict claimed, but not detected" on k=3 N=22 T=10 and 11, with and without deletion lines, and with the cardinality solver and several preprocessing options disabled). **Unusable as a proof source.** |
| Python | `py -3.12`; default `python` is 3.9 | numpy 2.5.4, scipy 1.18.1 | scipy gives HiGHS (`scipy.optimize.milp`) for cross-checks. No `pysat`, `ortools`, `z3` module |
| Lean | elan: 4.33.1, 4.34.1, 4.35.0 (default), 4.37.0-rc1 | 4.35.0 | 4.35+ also ship `lean4lean`, `nanoda_bin`, `leanchecker-paranoid`, `con-leche`, `con-ron` (independent kernel checkers) |
| `drat-trim`, `lrat-check` | **source only**, left by other agents in two folders under the temp drive (`e142-upper-replay-tools` and `atlas-line-lrat-...`; not durable): `drat-trim.c` (SHA-256 `d834b649...`, header "Last edit April 21, 2024") and `lrat-check.c` (SHA-256 `bf07c2ac...`, "Last edit July 2023") | upstream headers | I compiled my own copies (Linux and Windows) and did not run the other agents' `.exe` files. |
| Missing | `kissat`, `dpr-trim`, `cake_lpr`, `python-sat`, `ortools`, a system-wide `drat-trim` | | `cake_lpr` needs the CakeML-generated `cake_lpr.S` (Grok built it from CakeML commit 033aad5 with `make`); I cannot fetch it offline. |

**How CI could provide them (not run here).** Ubuntu runners have `gcc` and `make`. Pin by commit and SHA-256: compile `drat-trim.c` and `lrat-check.c` (single files, `gcc -O2`, seconds); take CaDiCaL from the Lean toolchain that `ci.yml` already installs with elan (verified here only for the Windows toolchains; the Linux tarballs are expected to carry `bin/cadical` too, `unverified`); build `cake_lpr` once from the pinned `cake_lpr.S` and cache the binary by SHA-256 with `actions/cache`; never install by floating tag. The repository pins none of these today: `requirements.txt` and `requirements.lock` do not mention `python-sat`, and `grok-dossier/lab/verified_sat/lrat_replay.py` hard-codes `/workspace/tools/drat-trim/drat-trim`, `/workspace/tools/cake_lpr/cake_lpr` and `/workspace/erdos142/tmp_lrat`.

---

## 3. Pipeline design

### 3.1 Layers and what each one certifies

| Layer | Artefact | Certifies | Check |
|---|---|---|---|
| L0 spec | Lean `def`: k-AP-free set, `maxCard` (already in `grok-dossier/lean-core`, Mathlib bridge `FV142BridgeB`) | what r_k(N) means | review, `#print axioms` |
| L1 encoder | `enc(k, N, T, variant) : CNF` plus a Lean theorem **E-sound**: if S is k-AP-free with |S| >= T then some assignment extending S satisfies `enc` | CNF-UNSAT implies r_k(N) < T | one-time Lean proof (only this direction is needed; the aux variables are definable from S) |
| L2 solver | CaDiCaL 2.1.2 `--lrat --no-binary --unsat` | nothing (untrusted) | proof is checked |
| L3 proof check | `lrat-check` (C, fast screen) then `cake_lpr` (verified) | CNF unsatisfiable | verdict string |
| L4 receipt | JSON per instance (below) | provenance, regeneration | hashes |
| L5 Lean bridge | `LRAT.check_sound` instance, or fenced external tier | closes the proof layer in Lean | see 3.5 |

### 3.2 Encoders (written and tested in this pass)

All three share the clause set "for every AP a, a+d, ..., a+(k-1)d with d>=1 inside [N]: not all in S".

* `seq`: Sinz sequential counter on the negated literals (at most N-T of the x_i false).
* `tot`: totalizer, in-count implies output, on the negated literals.
* `sort`: Batcher odd-even merge sorting network, in-count implies output.
* `pref`: exact order-encoding prefix counters c[i][t] (both directions), total constraint c[N][T], and optionally the **window bounds** |S ∩ (i,j]| <= r(j-i) as clauses `-c[j][s] v c[i][s-r]`. Window bounds make the certificate **conditional on the certificates of r(L), L < N**, so receipts must form a DAG with explicit dependencies. Endpoint forcing x_1 = x_N = 1 is valid whenever T > r(N-1).

Convention traps recorded for the other claim types: AP means d>=1 (for subsets of the integers d and -d give the same sets; GR31); in Z_n with n even the degenerate difference d=n/2 must be included (MC01, an error that over-counted cap_3(Z_p)); "k distinct terms" versus "k terms of a group progression" is a different problem in groups of order 64 (GR178, MC25).

### 3.3 Symmetry breaking: measured policy

At k=3, N=50 (T=17): `seq` 1.45 s, 55,625 conflicts; `seq` plus lex-leader reflection 1.11 s, 37,639 conflicts, LRAT 5.9 MB against 8.4 MB. A 25% gain does not pay for a justification obligation. Recommended policy for the certified lane: **no solver-side symmetry breaking**; use endpoint forcing (justified by the previous certificate through the Lipschitz lemma) and window bounds (conditional on earlier receipts), which gave a 4x reduction in conflicts at N=50 (55,625 to 13,364) and closed N=58 in 0.07 s with no conflicts. If reflection symmetry is wanted, justify it by a Lean lemma (reflection is a bijection preserving AP-freeness and cardinality, so the lex-leader clauses are satisfiable whenever the original is). A proof-producing route (PR or DPR clauses checked by `dpr-trim`) is not available here (`dpr-trim` is missing).

### 3.4 A second, independent encoder and brute-force equivalence (done)

* `tools brute k N`: plain depth-first search, no SAT, no tables, prints r and a witness.
* `tools eq F.cnf k N T`: for **every** x in {0,1}^N decides, by a naive DPLL with x as assumptions, whether some auxiliary assignment satisfies the CNF, and compares with "x is k-AP-free and |x| >= T". This tests the CNF at the specification level, independently of encoder internals.
* Result: **585 cases** (k in {3,4,5}; N in {5,8,10,12}; every T from 1 to N+1; five encoder variants `seq`, `tot`, `sort`, `pref`, `pref+win`), **0 failures**. Negative control: building for T and testing the specification for T+1 flags 24 of 1,024 assignments at N=10. Brute force against `grok-dossier/lab/bA003002.txt` agrees for all 52 values k=3, N=5..56.

### 3.5 Proof production and the Lean bridge

* **Production.** CaDiCaL 2.1.2 with `--lrat --no-binary` writes LRAT directly; no `drat-trim -L` conversion is needed (the conversion is the slow step: `drat-trim -L` on a comparable DRUP proof at N=56 took 10.5 s, against 2.6 s for the whole CaDiCaL run with LRAT output). Keep the DRUP route (`minicdcl` here, glucose4 in the Grok lane) as an independent producer for cross-checking.
* **Checking.** `lrat-check` (C, 0.46 s for a 36 MB LRAT) as a fast screen on every instance; `cake_lpr` as the verified checker (Grok: about 7 times faster than `drat-trim` in total, 14 s for a 323 MB LRAT); `drat-trim` only for DRAT inputs.
* **Lean.** The toolchain contains `Std.Tactic.BVDecide.LRAT.check_sound (lratProof : Array IntAction) (cnf : CNF Nat) : check lratProof cnf → cnf.Unsat`, with no Mathlib dependency, and `parseLRATProof : ByteArray → Except String (Array IntAction)`.
  * `by decide +kernel` on `check` (and on a structural fuel variant of `check.go` that I wrote) is **stuck at `Assignment.ofClause`** for N=8 (measured). The kernel cannot reduce Std's `for`-loop implementation, so a kernel-only bridge needs a new, kernel-reducible checker with its own soundness proof (not estimated by measurement; plan on 1-3 weeks and re-use of Std's `State` lemmas).
  * `by native_decide` works. Measured: r_3(8), (12), (16), (20) in 2.2 to 8.7 s; r_3(24) 16.8 s (134 KB Lean file); r_3(28) needs `set_option maxHeartbeats 0`, 47 s (269 KB); r_3(32) 95 s (421 KB). Literal embedding of the proof in an `Array` is the bottleneck, so beyond N about 32 the proof must be loaded as a blob and parsed with `parseLRATProof` (this is how `bv_decide` works; not prototyped). Axioms printed: `propext`, `Classical.choice`, `Quot.sound` and one `native_decide` axiom per theorem.
  * **Conflict.** `scripts/lean_sorry_fence_audit.py` states that any file containing `native_decide` fails the audit (called from `.github/workflows/ci.yml` lines 167-170). `grok-dossier/lean-core/GrokFinite.lean` uses `decide +kernel`, which the audit allows. Three options: (a) add a third fenced tier "compiler-trusted LRAT" with an explicit axiom label; (b) write the kernel-reducible checker; (c) keep Lean on the statement layer (E-sound) and use `cake_lpr` as the proof layer, labelled `computer-assisted` with its trusted base listed. **Recommendation: (c) now, (b) as a funded project, (a) only if the owner accepts a compiler-trusted tier.**
  * Independent kernels (`nanoda_bin`, `lean4lean`) can re-check kernel-only proofs; they cannot re-check `native_decide`.

### 3.6 Certificate store

One receipt per (claim, k, N, T, encoder, window set): `{claim_id, k, N, T, encoder, encoder_version, variant, depends_on[], cnf_sha256, vars, clauses, solver{name, version, argv}, proof_format, proof_sha256, proof_bytes, solve_s, checker{name, version, verdict, s}, witness (for SAT), regeneration_command, date, host}`. Proofs are **regenerated, not committed** (measured sizes: 0.2 MB at N=30, 8 MB at N=50, 84 MB at N=66, 355 MB at N=76, 798 MB at N=81 for the window variant). Commit receipts only; store LRAT above 10 MB as release assets or not at all, keyed by `proof_sha256`. Determinism: CaDiCaL runs are deterministic for a fixed binary and CNF, so the proof hash is reproducible (Grok matched 312/312 glucose4 proof hashes); record the exact binary SHA-256. Index receipts from `FINDINGS.tsv` and from the ledger with a `SAT-` id.

---

## 4. Prototype measurements (task 4)

Sources of the prototype (held in the scratchpad masters, to be placed under `lab/sat_pipeline/` by the improvement wave): `enc.py` (encoders, 230 lines), `tools.cpp` (brute force and equivalence checker, 95 lines), `minicdcl.cpp` (DRUP-emitting CDCL, 100 lines), `pipeline.py`, `cad_pipe.py`, `chain.py`, `encbench.py`, `lrat2lean.py`. Host: 24 logical CPUs, one thread per solver.

### 4.1 Correctness checks

| Check | Result |
|---|---|
| Brute force versus b-file `bA003002.txt` | 52/52 equal (k=3, N=5..56) |
| Encoder equivalence (all assignments) | 585/585 pass, negative control caught |
| SAT side (T=r) | satisfiable with decoded witness re-checked in Python, 52/52 |
| UNSAT side via own CDCL, `drat-trim -L`, `lrat-check` | 52/52 VERIFIED (k=3 N=5..56) |
| UNSAT side via CaDiCaL LRAT, `lrat-check` | 161/161 VERIFIED (k=3 N 30-78: 49, k=4 N 20-60: 41, k=5 N 20-90: 71) |
| Window-chain variant, CaDiCaL LRAT, `lrat-check` | 29/29 VERIFIED (k=3 N 60-88; N=63, 71, 74, 82 closed with zero conflicts) |
| Truncated-proof negative control (first half of lemmas, then the empty clause) | rejected 51/51 |
| Corrupting one literal of a mid-proof lemma | **accepted** in 12 of 24 runs (k=3 N 7-30), because backward checking ignores lemmas outside the core. This is expected; do not use it as a negative control. |
| Lean `check_sound` with `native_decide` | r_3(8), (12), (16), (20), (24), (28), (32) all pass |

### 4.2 Timings and sizes (CaDiCaL 2.1.2, `seq`, T=r+1; "chain" is `pref` plus window bounds plus endpoint forcing)

| k | N | r | solve | conflicts | LRAT | `lrat-check` |
|---|---|---|---|---|---|---|
| 3 | 30 | 12 | 0.09 s | 1,248 | 0.2 MB | 0.08 s |
| 3 | 50 | 16 | 1.54 s | 55,625 | 8.4 MB | 0.45 s |
| 3 | 60 | 19 | 4.0 s | 106,163 | 17.4 MB | 0.89 s |
| 3 | 66 | 20 | 27.4 s | 452,442 | 83.8 MB | 3.7 s |
| 3 | 70 | 20 | 135.7 s | 1,557,393 | 328.6 MB | 12.1 s |
| 3 | 76 | 22 | 96.8 s | 1,673,201 | 355.0 MB | 12.1 s |
| 3 | 78 | 22 | 207.7 s | 2,966,386 | 669.1 MB | 20.2 s |
| 3 chain | 78 | 22 | 68.2 s | 1,054,360 | 281.6 MB | 10.3 s |
| 3 chain | 80 | 22 | 159.0 s | 2,302,953 | 636.1 MB | 22.9 s |
| 3 chain | 81 | 22 | 171.0 s | 2,888,048 | 797.7 MB | 24.6 s |
| 3 chain | 87 | 24 | 48.4 s | 1,111,553 | 311.6 MB | 8.7 s |
| 3 chain | 88 | 24 | 273.7 s | 3,965,817 | 1,187.0 MB | 34.0 s |
| 4 | 50 | 26 | 0.58 s | 23,134 | 3.1 MB | 0.20 s |
| 4 | 60 | 30 | 3.9 s | 101,663 | 15.2 MB | 0.74 s |
| 5 | 60 | 40 | 0.34 s | 12,875 | 2.0 MB | 0.14 s |
| 5 | 75 | 48 | 3.7 s | 91,985 | 14.7 MB | 0.83 s |
| 5 | 90 | 60 | 0.51 s | 22,251 | 3.6 MB | 0.24 s |

Instances alternate between easy and hard with the position of the jump nodes, so single rows are noisy.

Own minimal CDCL (no deletion, linear variable choice): 17.3 s at k=3 N=56 against 1.7 s for Grok's glucose4 and 2.6 s for CaDiCaL; the proofs are of similar length (128,182 against 153,224 lemmas). It is good enough to prove the DRUP route, not for production.

Encoding comparison at k=3 N=50 (all UNSAT, all VERIFIED): `seq` 1.45 s / 55,625 conflicts; `tot` 1.86 s / 41,850; `sort` 3.36 s / 78,153; `pref` 1.95 s / 50,577; `seq`+reflection 1.11 s / 37,639; `pref`+windows 0.35 s / 13,364; adding endpoints or reflection to that changes nothing. At N=58 `pref`+windows needs zero conflicts. `tot` has the fewest variables (336 against 1,700 for `seq`), which matters for Lean literals.

### 4.3 Growth (fits are derived by this pass; the large-N figures are extrapolation, not measurement)

| Series | Growth of solve time per unit N | Fitted time at N=100 | at N=211 |
|---|---|---|---|
| CaDiCaL `seq`, k=3, N>=50 | x1.218 | 1.4e4 s | 4.2e13 s |
| Grok glucose4, k=3, N>=30 (their `g2_k3.jsonl`) | x1.213 | | |
| CaDiCaL `seq`, k=4, N>=40 | x1.204 | 1.1e4 s | 9.5e12 s |
| Grok glucose4, k=4 | x1.316 | | |
| CaDiCaL `seq`, k=5, N>=60 | x1.047 | 2 s | 280 s |
| Grok glucose4, k=5 / k=6 | x1.051 / x1.120 | | |
| CaDiCaL chain, k=3, N>=64 | x1.11 by regression over 22 nonzero-conflict points, but hard clusters climb about x5 per N (N=86: 8 s, 87: 48 s, 88: 274 s) | about 1e2 s by the fit (unreliable) | not meaningful |
| Opus branch-and-bound (no proof), k=3 / 4 / 5 (note C1) | x1.139 / x1.197 / x1.182 | | N=212 about 10^2 to 10^3 machine-hours (C1, extrapolated) |

LRAT size grows about x1.19 per unit N (k=3, 4). At the 10^13 s fit for N=211 the LRAT would be of order 10^6 TB, so a plain run is not an option. The window bounds make single instances much easier but did not change the growth rate within the measured window.

### 4.4 Szekeres failure candidates as SAT witness searches (measured calibration)

Plain `seq` encoding, CaDiCaL `--sat`, N=365: T=64 (the Szekeres set has 64 elements) is found in **0.4 s** (110,230 variables, 252,917 clauses). T=65 (form (ii), r_3(365) > 64) times out at 180 s. N=364, T=64 (form (i), a(64) < 365) times out at 150 s. A SAT hit on either would break the Szekeres pattern at n=6; neither hit is expected, and an UNSAT answer is far out of reach. Treat this as open research; search methods (local search, structured seeds from Wroblewski's modular gadgets) are listed in the backlog.

---

## 5. Ranking of the backlog (full table in `reconciled/SAT_backlog.csv`)

Feasibility classes: **here** (this machine, minutes to hours), **here-long** (this machine, days), **cluster**, **open** (research, not a scheduling problem).

1. **INF1 (here, high):** Lean theorem E-sound for `seq` and `tot`. Without it the 312 receipts remain "CNF is UNSAT", not "r_k(N) <= m".
2. **SB12 (here, high):** Lean witness theorems for all 259 jump nodes (`decide +kernel`, core Lean), generated from the b-files. Moves F1b from E1 to E4.
3. **INF2 (here, high):** CI smoke job: cadical (from the Lean toolchain) and `lrat-check` on k=3..5, N<=40, a minute; full replay on a schedule.
4. **SB01 to SB04 (here-long, high):** re-certify Grok's range with a second encoder (`tot`) and CaDiCaL LRAT, producing receipts with `depends_on` and the verified checker. Measured cost for the k=3 part: 945 s solve, 3.1 GB of LRAT, 116 s of checking.
5. **SB05 and the k=4..6 extensions (here-long, medium-high):** certified non-jump steps k=3 N 78-~95, k=4 N 68-~80, k=5 N 103-115 (easy), k=6 N 81-~100. These give the first public certificates in that range.
6. **SB20 to SB22 (here, high):** Lean `decide` for the potentials of beta_3(D), D<=12 and beta_4, beta_5 small D.
7. **SB25 (here, high):** saturation minimality by LRAT (replaces the single-implementation claim).
8. **SB26 (here, medium-high):** cyclic caps by LRAT with the affine symmetry justified by a lemma.
9. **SB28, SB29 (here, medium-high):** game thresholds as strategy-tree certificates with a small verifier and Lean `decide` for small N.
10. **INF3 (decision):** the `native_decide` policy.
11. **SB06, SB07 (cluster, high):** r_3(96..211) with certificates; **SB35** (Ergezer reproduction, needs a download); **SB08, SB15, SB16 (open):** r_3(212) and the Szekeres candidates.

---

## 6. Findings (each has file, location, fix)

| Id | Class | Where | What is wrong | Fix |
|---|---|---|---|---|
| F42-01 | concern | `grok-dossier/certs/inventory.py` row SAT312, `inventory.tsv` | Label `verified` suggests a closed trusted base, but the encoder is unverified and has no second implementation (the README of `verified_sat` says so). `computer-assisted` states what happened. | Relabel `computer-assisted` and list the trusted base, or close it with INF1 and a cross-encoder run. |
| F42-02 | gap | `.github/workflows/grok-certs.yml` | CI checks the receipt count (312) only; no solver or checker runs. Also `ci.yml` never runs `lrat_replay.py`. | INF2: smoke job with cadical and `lrat-check` for N<=40 and a scheduled replay with a pinned toolchain. |
| F42-03 | issue | `grok-dossier/lab/verified_sat/lrat_replay.py` (constants `DT`, `CAKE`, `TMP`) | Hard-coded `/workspace/...` paths, `pysat` not pinned in `requirements.txt` or `requirements.lock`, so the harness cannot be rerun from a clean checkout. | Read tool paths from environment variables; pin `python-sat`, drat-trim commit, cake_lpr source hash. |
| F42-04 | hole | same file | No negative control (a tampered proof, a satisfiable instance) in the SAT lane; the Lean lane has `TamperMustFail.lean`. | Add: truncated proof must be rejected; T=r must be SAT. |
| F42-05 | gap | `grok-dossier/lab/g2_k*.jsonl` | Rows prove T=r+1 at jump nodes where the Lipschitz lemma already gives the bound. The minimal obligation is the 199+ non-jump steps plus witnesses. | Schedule by the table in 1.2 and use endpoint forcing at non-jump nodes. |
| F42-06 | gap | `lean/`, `grok-dossier/lean-core/` | No theorem links an encoder to `maxCard`; the finite r_k are `decide` for N<=12 only. | INF1. |
| F42-07 | dilemma | `scripts/lean_sorry_fence_audit.py`, `.github/workflows/ci.yml:167-170` | The only working LRAT bridge needs `native_decide`, which the fence forbids; the kernel route is stuck (measured). | Owner decision among options (a), (b), (c) in 3.5. |
| F42-08 | problem | `z3` 4.8.12 in WSL | DRAT output cannot be checked by `drat-trim`. | Do not use `z3` as a proof source; use CaDiCaL. |
| F42-09 | concern | `FINDINGS.tsv` GR49 | Describes the Grok seat's box (no make/g++, no native CaDiCaL, 2 GB RAM). Do not generalise: on this machine there is GCC 16.1.0 and CaDiCaL 2.1.2 inside every Lean toolchain. | Add a clarifying row (do not rewrite GR49). |
| F42-10 | blindspot | all certificate claims for F7 to F11 | Saturation, cyclic, group and game results have one implementation or an MILP/CP-SAT run each; none has a proof certificate, and MC01 shows these conventions are error-prone. | Backlog rows SB25 to SB30. |
| F42-11 | concern | note C1 / `FINDINGS.tsv` | C1's 92 beyond-range UNSAT steps and the PRE (split-bound) steps are search or composition results with no receipt; the PRE steps rest on smaller values. | Receipts with `depends_on`; PRE as an arithmetic lemma in Lean. |
| F42-12 | gap | `grok-dossier/lab/r3_212/README.md` | The 212 attempt used kissat with window constraints and stopped with N=211, T=43 unfinished; no receipts. Ergezer's DRAT artefacts were not inspected anywhere in the repository. | SB08, SB35; a download needs the owner's permission. |

---

## 7. What would change the plan

* A working `cake_lpr` binary or its `.S` source: removes the largest remaining trusted-base question for new proofs.
* A funded kernel-reducible LRAT checker: turns every receipt into a pure kernel proof.
* A cluster slot: only this reaches the b-file tail (N=96..211) and Ergezer's hard pockets.
* Better decomposition rather than more CPU: window bounds alone did not change the growth rate (4.3). The literature uses witness-based case splits (Ergezer: 12,582,912 chunks, 100,000 processed); that, not a faster solver, is the lever for N>100.
