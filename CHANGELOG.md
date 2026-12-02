# Changelog

## v0.14.2 (Wave 13 Frontier-Chain) — December 2, 2026 — Exact 5-AP Maker–Breaker Threshold (`M_MF(5) = 28`), New `Q9` Log-Concavity Break at `N = 104`, All-Period Cyclic 6-AP Ceiling (`≤ 2/3`), Binary-Trie `T5.13`, & 6-Kernel Audit

- **Exact 5-AP Maker–Breaker Threshold `M_MF(5) = 28` & Breaker-First Bracket `31 ≤ M_BF(5) ≤ 37` (`Q14`, `NW13B1`/`NW13F1`):** Determined the exact Maker-first threshold `M_MF(5) = 28` on `[N]` (Breaker wins for `N ≤ 27`, Maker wins for `N ≥ 28`, extending the prior `N ≤ 23` partial bound) and bracketed `31 ≤ M_BF(5) ≤ 37`, independently verified across orthogonal Erdős–Selfridge potential-pruned solvers in C++20 (`lab/neon_frontier_chain/mb_es_solver_v2.cpp`, `mb_k5_dag_and_bf.cpp`) and Rust 1.94.1 (`mb_verify_rust.rs`, verified with mirror symmetry off on `k = 4` baselines `12, 13, 16, 17`). Unconditionally formalized `∀ N ≥ 28, MakerWins5 N true 0 0` in zero-Mathlib Lean 4.35.0 (`lean/MakerBreaker5AP.lean`, `MakerBreaker5APTable.lean`, `MakerBreaker5APShard0..7.lean`, `MakerBreaker5APFinal.lean`) using a 16-subtree BST of `10,202` internal canonical states plus `52,285` inline `O(1)` 2-move fork witnesses (`62,487`-node canonical DAG `k5_N28_MF_dag.json` + standalone Python verifier `verify_mb5_dag.py` + 2 live tamper rejections).
- **Closed `OI24` & Discovered New `Q9` Top-Coefficient Log-Concavity Failure at `N = 104` (`NW13B2`/`NW13F2`):** Independent 24-thread Rust 1.94.1 `u128` bit-reversal (`lab/neon_frontier_chain/logconcavity_rust.rs`) and Zig 0.17.1 LTR bitshift (`lab/logconcavity_zig/lc_counter.zig`) counters matched digit-for-digit across all rows `N = 87..100` (closing single-implementation issue `OI24`) and discovered the first top-coefficient failure above `N = 74`: at `N = 104` (`r_3(104) = 28`), `T(104,26) = 76,618`, `T(104,27) = 268`, `T(104,28) = 1`, giving `268² = 71,824 < 76,618 × 1` (`ρ = 0.937430 < 1`, `FAIL_TOP`).
- **Constructive Lean All-Period Cyclic 6-AP Ceiling `sup_{P ≥ 8} cap_6(ℤ_P)/P ≤ 2/3` & 3-Cutoff Hidden Roth-Escape Cascade (`NW13B3`/`NW13F3`):** Strictly constructive zero-Mathlib Lean 4.35.0 (`lean/RothEscapeCascade.lean`, axioms `[propext, Quot.sound]` only — zero `Classical.choice`) proves `cap_6(ℤ_8) ≤ 4`, `cap_6(ℤ_9) ≤ 5`, `cap_6(ℤ_10) ≤ 5`, and bridges the dual-verified C++20/Zig cutoff-10 upper bound `3 f_{6,10}(n) ≤ 2n + 14` (`verify_cutoffs.zig` 1-bit fixed-point DP with 4 exact proofs and 4 live tamper rejections) to prove `sup_{P ≥ 8} cap_6(ℤ_P)/P ≤ 2/3 < 75/112 = β_6(9) < 277/412 = β_6(8) < 28/41 = β_6(7)` (record period `P = 412` at `D = 8`).
- **Independent Binary-Trie `T5.13` Closure, Sharper Self-Contained `H_5` Closure, 6-Kernel Audit, & Standalone AMS-LaTeX Paper (`NW13F4`/`NW13F5`):** Added independent binary-trie Lean 4.35.0 proof of P1 Theorem 5.13 (`lean/SA2FullCertEngine.lean`, `SA2CertDataA..D.lean`, `SA2FullCerts.lean`, all 12 dual certificates + 3 live tamper controls; `lean/SheraliAdamsUniversal.lean`; upgraded `T5.13` in `coverage.tsv` to `proved`) and sharper self-contained 155-plane `H_5` proof (`lean/H5AffineCap.lean`, `+660 > 186` for all `|C| ≥ 42`, backed by C++20 `{0,1,2}` + Rust `u128` `{0,2,4}` exhaustive refutations). Audited all 20 new Lean modules across 6 independent Lean kernels (`lean`, `VerifyFiniteAxioms`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`; receipt `lab/neon_frontier_chain/results/six_kernel_audit.json`), compiled standalone AMS-LaTeX monograph (`papers/frontier_chain/erdos142_q14_q9_k6_frontier.pdf`, 7 pp., 0 overfull `\hbox` warnings), and synchronized suite papers (`P1`, `P5`) and all repository registers.

## v0.14.1 (Wave 11 Extension) — December 2, 2026 — World-Record `β₃(1..84)` (+20 Cutoffs), Unconditional Lean `T5.13` / `N=40`, `K6RothEscape`, Triple-Verified `N=104` `Q9` Break, & `neon4-dossier` `v1.8.0`

- **World-Record Three-Term Bounded-Difference Extension Through `D = 84` (`NW14B1`/`NW14B2`/`NW14F1`):** Extended exact $\beta_3(D)$ by **+20 consecutive cutoffs past `D = 64`** via exact $\beta_3(65..68) = 14/69$ (`69 f_{3,D}(n) ≤ 14n + 530`, drop `56/4485`, `cutoff65_k3_14_69.ap3w`, `3,788,346,719` transitions, `2,929` leaves) and exact **$\beta_3(69..84) = 1/5$** (`5 f_{3,D}(n) ≤ n + 39`, drop `1/345`, `cutoff69_k3_1_5.ap3w`, `5,877,671,102` transitions, `83,218` leaves), plus an ultra-compact `166`-checkpoint `3,356 B` `D = 52` certificate (`cutoff52_k3_14_65.ap3`, `1,426×` fewer checkpoints). All three certificates are **bit-for-bit tri-verified** by C++20/OpenMP/BMI2 ASM (`dflow_checkpoint_omp_asm.cpp`), `#![forbid(unsafe_code)]` Safe Rust (`verify_dflow_cert.rs`), and Zig 0.17.0 `ReleaseSafe` (`verify_dflow_cert.zig`) with live peak-tamper rejection (`exit 1`), and formalized in `leanchecker`-verified zero-Mathlib Lean 4.35.0 (`lean/Cutoff52Plateau.lean` compact, `lean/Cutoff65Plateau.lean`, `lean/Cutoff69Plateau.lean`), with the exact same 41-site Cantor crystal achieving sharpness (`466`, `530`, `39`) across all three plateaus.
- **Unconditional Lean 4.35.0 `T5.13` Closure & Finite-`N` `SA_R2` Record `N = 40` (`NW14B3`/`NW14F2`):** Depth-6 8-way radix trie (`OctTrie.merge`, $\le 33$ kernel frames) across six `leanchecker`-verified zero-Mathlib modules (`lean/SA2CertEngine.lean`, `SA2CertsPart1..3.lean`, `SA2Cert40.lean`, `SA2CertsKernel.lean`, closing `E34` via `SA2FeasibleFull`) unconditionally proves `thm_5_13_unconditional` and **`lim UFull(N)/N ≤ 94,340,413/200,000,000 = 0.471702065`** (shrinking P5 `Q6` width by `21.6%` to `0.010164` against `6/13`), paired with 10 verified exact rational IPM certificates `sa_round2_cert_neon_N{26..40}.json`.
- **Unconditional Lean 4.35.0 Higher-`k` Roth Escape (`NW14B4`/`NW14F3`):** `lean/K6RothEscape.lean` (`leanchecker` `32.01s`, zero external certificates) unconditionally proves `β₆(1..6)`, all-period globally 6-AP-free cyclic ceiling `5/7`, exact `k=6, D=5` Roth-escape margin `11/15 - 5/7 = 2/105`, and CaDiCaL period-50 step-8 escape at `D=7`.
- **Triple-Language Corroboration of `N = 104` `Q9` Log-Concavity Resurgence (`NW14F4`):** Independent descending RTL C++20/OpenMP (`tail_logconcavity_100_104_omp.csv`, `154.70s`) and clean-room ascending LTR Zig `ReleaseSafe` (`tail_logconcavity_104_zig_safe.csv`, `143.44s`) match `NW13F2` bit-for-bit on `N = 100` (`PASS`, `ratio = 3.100482`) and `N = 104` (`FAIL_TOP`, `r_3(104)=28, c_26=76618, c_27=268, c_28=1`, `71824 < 76618`, `ratio = 0.937430`).
- **Native Exotic-Toolchain Synthesis & `neon4-dossier` `v1.8.0` (`NW14F5`):** Compiled `eshkol-run.exe -r` exact AD on Elsholtz–Roth 2026 (`arXiv:2611.40206v1`, residuals `≤ 2.05e-16`), native C11 `libquantumsim.dll` 16-qubit D-flow entanglement/QGTL (`k=3..6`), pre-registered 480-trial controlled Intel `RDSEED` (`18.65M` retries) + Moonlab Born-rule vs classical PRNG study (`NULL_HELD_NO_ENTROPY_ADVANTAGE`, closing `B28`–`B32`), refreshed 5-kernel audit of all `75/75` `Neon4Erdos142` theorems, verbatim `33/33` Wave 11 `#print axioms`, Figure 6 (`neon4_wave10_frontier_chain.png`), and spotless `neon4-dossier` `v1.8.0` white paper PDF/HTML (`0` syntax leaks).

## v0.14.0 — December 2, 2026 — Five Linked Frontier Closures (`Triple52`, `Four27`, `Five25`, `H_5=42`, All-Round `SA_t`) & 5-Kernel Zero-Mathlib Lean 4.35.0 Verification

- **Exact Closure of `Triple52` (`β₃(52..64) = 14/65`, sharp intercept `466`, P5 Q3 & Q2 through `D=64`, `NW11B1`/`NW11F1`):** Dual-certified by Rust (`lab/cutoff52-64/gen_cutoff52.rs`) and independent 16-goroutine Go raw 104-bit coordinate checker (`verify_cutoff52.go`: `236,797` checkpoints, `208,813,335` visits, `288,414` leaves, `max=466`, deposited `cert_k3_d52_14_65.ap3.xz` + ISO C++20 mirror); zero-Mathlib Lean 4.35.0 (`lean/Cutoff52Plateau.lean`, verified across 5 independent Lean kernels in 6 runs) proves 3-AP compression, coordinate-reader equivalence, block-checkpoint induction, period-65 witness, 41-site sharpness (`466`), drop `1/65` from `3/13`, and `CutoffDensity.Triple52` closure. Extends exact $\beta_3(D)$ from $D=51$ to **$D=64$** (+13 cutoffs; next open cutoff $D=65$ has period-85 lower witness $1/5$ through $D=84$).
- **Exact Closure of `Four27` (`β₄(27..34) = 2/5`, sharp intercept `32`, P5 Q4a, `NW11B2`/`NW11F2`):** Dual-certified by Rust (`lab/cutoff27-34/gen_cutoff27.rs`) and independent 16-goroutine Go raw 81-bit coordinate checker (`verify_cutoff27.go`: `12,892` checkpoints, `2,364,977,034` visits, `22,498` leaves, `max=32`, deposited `cert_k4_d27_2_5.ap4.xz` + ISO C++20 mirror + native Lean 4.35 `ReplayBlocks27.lean`); 5-kernel zero-Mathlib Lean 4.35.0 (`lean/Cutoff27Plateau.lean`) links `Cutoff22Compression` + `Cutoff27Period35` + `CertificateGap` to prove exact density $2/5$, sharp intercept `32`, drop `1/135` from `11/27`, and `no_period_attains_11_27`. Extends exact $\beta_4(D)$ from $D=26$ to **$D=34$** (+8 cutoffs; atlas reaches **92 additional exact $(k,D)$ entries** beyond Raff–Zeilberger 2009; next open cutoff $D=35$ has period-55 lower witness $21/55$ through $D=54$).
- **Sharp Tightening of `Five25` (`5/9 ≤ β₅(25..26) ≤ 3/5`, sharp intercept `38`, `cp=0`, P5 Q4b, `NW11B3`/`NW11F3`):** Zero-checkpoint tree search (`max_depth=64`) with **exact visit-for-visit match** (`179,812,211` visits, `0` survivors, `max_surplus=38`) between Rust `u128` compressed verifier (`lab/cutoff5-25/verify_cutoff5_25.rs`) and independent Go raw 100-bit coordinate checker (`verify_cutoff5_25.go`, plus ISO C++20 mirror); 5-kernel `lean/Cutoff5_25.lean` proves tree soundness, period-27 witness, and 94-site sharpness (`38`), narrowing `[5/9, 5/8]` by `1/40` to width `2/45` (36% tighter).
- **100% Self-Contained Exact Closure of `H_5 / AG(3,5)` (`α₄(H₅) = m₃(AG(3,5)) = 42`, P5 Q13 & Edel–Landjev 2010 §4.1, `NW11B4`/`NW11F4`):** 5-kernel zero-Mathlib `lean/HeisenbergH5.lean` proves odd-coordinate bijection `h5_iff_ag35`, kernel-checks the 42-point cap in `AG(3,5)` and `H_5`, and proves the self-contained 155-plane double-counting theorem `cap43_has_plane_ge_10` ($\sum_P(X_P-7)(X_P-9)=+606>0$, removing Edel–Landjev Thm 8 dependence); exhaustive Rust (`lab/heisenberg_h5/h5_exact.rs`) proves UNSAT for size 43 across all 12 $\mathrm{AGL}(2,5)$ 10-plane orbits (**128,978,013,388 nodes**), corroborated node-for-node by Rust and Go (`verify_h5_11plane.go`) on 11-plane exhaustion (`5,862,973,174` nodes at 44; `15,170,311,634` at 43; positive SAT control at 42).
- **All-Round Sherali–Adams Quantitative Integrality-Gap Barrier (`lean/SheraliAdamsBarrier.lean`, P5 Q6 & Sherali–Adams half of Q7, `NW11B5`/`NW11F5`):** 5-kernel zero-Mathlib proof of explicit 2-moment exchangeable pseudo-distribution (`y_S = 0` for `|S| ≥ 3`) proving $\mathrm{SA}_t(H_3(N)) \ge \frac{2(t+1)}{t^2+3t+3}N$ (`4/7, 6/13, 8/21, 10/31, ...`), strictly beating naive uniform $2/(t+3)$ for every $t \ge 1$ (`beats_uniform_k3`, zero `Classical.choice`), $\mathrm{SA}_1(H_k(N)) \ge \frac{(k-1)^2}{k^2-k+1}N$ strictly beating $(k-1)/(k+1)$ for every $k \ge 3$ (`beats_uniform_round1`, zero `Classical.choice`), and round-2 $U_{\text{full}}(N) \ge \frac{6}{13}N$ narrowing P5 Q6 $\lim U(N)/N$ to $[6/13,\, 123372457/260000000]$ (width $<0.013$). Fixed-level Lasserre/SDP Q7 remains open.
- **5-Kernel / 6-Run Lean Audit & Hardening Cycles 1–3 (`NW11F6`–`NW11F8`):** Verified all 5 new modules (33 audited theorems, zero `sorry`, zero `native_decide`, standard axioms only) across `lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` plus live negative tamper rejection (`NegativeTamperTest.lean` and `NegativeTamperNeon4.lean`, logged in `docs/results/six_kernel_audit_v014.txt`); fixed `grok-dossier/certs/inventory.py` (`LRAT_NEON` drift + 4 new certificate rows), fixed `ReplayBlocks27.lean` termination on `Nat` depth, synchronized all front doors/papers/registers/site/white-paper pack/manifests, and kept Build Standard v1.2.0 at `70/70 (100%)`.
- **Chained Frontier Extension (`NW12B1`–`NW12B4`, `NW12F1`–`NW12F6`, `E34`, 5-Kernel Verified):**
  - **Link 1 (`lean/SAHierarchyBlindness.lean`, `E34`):** Kernel-proved zero-Mathlib analogue `E34` of `E33` (`SA2DualSoundness.SA2Feasible` admits `4N/7`, so `CertifiedSA2Blocks SA2Upper → False`), proved exact symmetric round-2 optimum `6/13` (`[propext, Quot.sound]` only), and gave an independent `kSubsets` hypergeometric proof of the Sherali–Adams half of `Q7` (`SA_t(H_k(N)) ≥ ((k-1)/(t+k)) N`).
  - **Link 2 (`lean/Exponent4GroupBound.lean`, `lean/Z4RankObstruction.lean`):** Proved the universal zero-search algebraic bound $2|S|\le |G|+|G[2]|$ for every finite abelian group of exponent dividing 4 (closing order-64 abelian group **#8/11** $\alpha_4(\mathbb{Z}_4^3)=36$ in zero search, plus $\alpha_4(\mathbb{Z}_4^4)\le 136$), AND proved the infinite-dimensional sharp phase transition **$\alpha_4(\mathbb{Z}_4^n)\le 2^{n-1}(2^n+1)$ with equality if and only if $n\in\{1,2,3\}$** and strict drop for EVERY $n\ge 4$ via half-cube hyperplane rigidity and an $\mathbb{F}_2$-rank pigeonhole-parity obstruction ($2n < 2^n - 2$), yielding order-256 $\alpha_4(\mathbb{Z}_4^4)\le 135$ (bracketed $[120, 135]$ by an exhaustively verified 120-site witness).
  - **Link 3 (`lean/GeneralCompression.lean`, `lean/HigherCutoffsFrontier.lean`, `lab/zig_dflow_frontier/`):** Proved uniform lossless `(recent_{(k-2)D}, blocked_D)` state compression for ALL $k\ge 3, D\ge 1$ (`[propext, Quot.sound]` only) and extended the six-term bounded-difference ladder through **$D=10$ exact** plus sharp $D=11$ bracket ($\beta_6(7)=28/41$, $\beta_6(8)=277/412$, $\beta_6(9)=75/112$, $\beta_6(10)=17/26$, $\beta_6(11)\in[13/20, 15/23]$ width $1/460$), every cutoff exhibiting a 5-kernel verified hyper-periodic Roth escape ($P=123, 412, 112, 26, 60$); finite upper closures (`127,664,576` total edges including `Five25`/`Triple52` cross-checks) verified bit-for-bit by Zig 0.17.1 (`tzcntq`) and Safe Rust 1.94.1 (`#![forbid(unsafe_code)]`, `-D warnings`).
  - **Link 4 (`lab/tsotchke_quantum_bridges/`) & 5-Kernel Audit (`lab/zig_dflow_frontier/six_kernel_chain_audit.txt`) & Monograph (`papers/chained_frontier/erdos142_chained_breakthroughs.pdf`):** Live native compiled Eshkol v1.3.6 exact AD audit + native C11 binary linking both Moonlab `libquantumsim.dll` (`16`-qubit exact `S_2 = 3.00000000` bits on $\mathbb{Z}_4^2$ vs `5.41503750` bits and `5.66x` QGTL peak on $\mathbb{Z}_{16}$, `max_diag_err = 0.0`) and `tsotchke/quantum_rng` (`quantum_rng.o` 40-vs-40 RCT on $\mathbb{Z}_4^4$); all 36 chained theorems passed all 5 independent Lean 4.35.0 kernels in 6 runs (`con-leche`: 11,657 decls, `con-ron`: 11,657 decls, `nanoda_bin`: 13,005 decls) plus live `NegativeTamperChain` rejection.

## v0.13.0 — December 2, 2026 — Unconditional Lean P5.7 (`D=12` Roth Escape) + `β₃(1..18)` + `neon4-dossier` `v1.6.0`

- **Unconditional Zero-Mathlib Lean 4.35.0 Closure of P1 Proposition 5.7 (`OP42`)**: `lean/StrictPrefixCertEngine.lean`, `lean/RothEscapeD13.lean`, and `lean/RothEscapeD12.lean` (`leanchecker`-verified, zero `native_decide`, standard axioms only) certify the entire Raff–Zeilberger ladder $\beta_3(1..18)$ and prove `prop_5_7_roth_escape`, moving `P5.7` from `partial` to `proved` (**22 proved, 6 decide, 9 partial, 0 open** across 41 rows).
- **Dual Independent Order-64 Abelian Proofs & Zero-Mathlib Saturation Asymptotics**: Added `lean/Order64AbelianExt.lean` (structural DFS + affine orbits corroborating `Order64LRAT.lean` on 7/11 order-64 abelian groups + $\alpha_4(\mathbb{Z}_{64})\le 26$) and `neon4-dossier/lean/Neon4Erdos142/SaturationAsymptotics.lean` (closing `T5.17`/`E21` without Mathlib), wired into `lean/lakefile.toml`, `lean/VerifyFiniteAxioms.lean`, and `.github/workflows/ci.yml`.
- **Synced `neon4-dossier` `v1.6.0` (`paper/NEON4_ERDOS142_WHITE_PAPER.{md,html,pdf}`, `CLAIMS.md`, `110/110` Verified-LRAT SAT proofs)** matching sovereign `0thernes/erdos-142-frontier-dossier` `v1.6.0` (3/3 green Ubuntu CI, `0TH-2026-030` sealed).
- **Hygiene & CI**: Removed stray `lean/_bench_tmp.lean`, fixed `SaturationAsymptotics.lean` repository path in `grok-dossier/lean-coverage/coverage.tsv` (`lint_text --repo` 0 findings), added `lab/sat/lrat.py` (`test_lrat.py`), and rebuilt all five P1–P5 PDFs, 10-format `white-paper/` pack, GitHub Pages, static indexes, and manifests.

## v0.11.0 — December 2, 2026 — proof-carrying release

- Core Lean proves the full `r_3` table through `N = 48` in default CI; general-`k` tables reach `r_4(0..30)`, `r_5(0..28)`, `r_6(0..32)` with native bitmask kernels and forward-checked soundness.
- Kernel-checked LRAT/RUP soundness with six live CaDiCaL replays, four tamper controls and a zero-TCB `W(2;3) ≤ 9` certificate.
- Roth escape at `D = 12`: word 177 is bounded-difference free and not cyclic-free; `cap_3(Z_13/Z_15/Z_17/Z_19)` upper certificates and the exact `2/3363` margin.
- Constant separation E10 kernel-checked (555tery `2.219010` vs EHPS `2.220039`); Lasserre-2 certificate export; SAT LRAT bridge (54 SAT tests).
- Multi-AI dossier aliases (Antigravity, DeepSeek, all lanes), Pages rebuild, 143 lab + 26 site tests green.

## December 1, 2026 · The ternary set in [365]

- Two independent searches excluded 65-site progression-free sets sharing 57 or more sites with the 64-site ternary seed. The atlas, P1 and the multi-system dossier record the bound and the open unrestricted question. Finding AST365D7 includes the full histogram. [Counts and reproduction](lab/szekeres365-neighborhood/README.md)

## December 1, 2026 · Integrated research dossier and paper audit

- Merged the Linux Lean replay, literature update, multi-system dossier, register corrections and paper errata. The live dossier reads the Elsholtz–Roth and Yang evidence labels from the bound register. [Dossier](site/dossier.html) · [Literature update](docs/research/DELTA_20261201.md)
- Fixed the loss of bibliography citations inside rendered proofs in P1. The regression checks that the proof citation survives the Pandoc filter and the end-of-proof mark appears once. [Regression](lab/tests/test_paper_build.py)
- Replayed the period-35 cyclic certificate against its archived formula. An independent direct enumeration checked the 365-site deletion census, and a resource-limited search left the unrestricted 65-site question open. [Period-35 receipt](grok-dossier/certs/cyclic_k4_d22/period35-replay.json) · [365-site replay](lab/szekeres365-neighborhood/README.md)

## December 1, 2026 · Saturation and relaxation errata

- Corrected the public three-term ladder to show all 51 certified cutoffs. Fixed the order-64 group table and linked the four-term computation and five-term proofs. The two corrections are recorded as ASTFIG01 and ASTFIG02.

- Corrected the pair-completion argument for maximal progression-free sets. The pair {3,5} in [7] has three possible completions to a three-term progression. Two incidence counts give bounds for every interval length, including $N \le s^2$ at four terms. [Proof](ATLAS.md#81-saturation)
- Corrected a false bound on the remainder in the second-round Sherali–Adams argument. A four-site support in a five-site interval has excess 3/2. The erratum gives the replacement proof and executable controls. [Scientific errata](papers/suite/ERRATA-2026-12-01.md)

## December 1, 2026 · Finite proof and SAT replay

- Generalized the Lean proof for compressed four-term histories. For cutoffs 23 through 26, the two checkpoint closure conditions at cutoff 23 imply the exact density. The certificate entries are checked by native readers. [Theorem and scope](lab/cutoff23-26/README.md)
- Fixed the target-zero reflection constraint in the finite SAT encoder and checked complete 43-site models for intervals of lengths 211 and 212. The 44-site decision at length 212 remains open. [Models, hashes and controls](grok-dossier/lab/r3_212/README.md)

All notable changes to the Erdős #142 atlas. Format: Keep a Changelog. Versioning: SemVer.

## Unreleased

## 0.12.0 — 2026-12-02 (US Pacific)

- **Zero-Mathlib Lean 4.35.0 O(1)-bitmask LRAT SAT Verifier & 7/11 Order-64 Abelian Optima** (`lean/LeanLRAT.lean`, `lean/Order64LRAT.lean`, `lab/sat/lrat_bridge.py`, `OP37`, `OP64L`): proved `lrat_unsat_sound`, framed Sinz sequential-counter soundness, and interval/finite-group CNF bridges (`leanchecker`-verified, zero `native_decide`, standard axioms only); kernel-checked 22 exact interval equalities ($r_3(14)$, $r_3(20)$, full $r_4(10..20)$, full $r_5(12..20)$) plus 6 tamper controls, and upgraded the kernel-checked order-64 abelian census from 5/11 to **7/11 exact groups** ($\alpha_4(\mathbb{Z}_4\times\mathbb{Z}_8)=16 \implies \alpha_4(\mathbb{Z}_2\times\mathbb{Z}_4\times\mathbb{Z}_8)=32$, $\alpha_4(\mathbb{Z}_{32})=13 \implies \alpha_4(\mathbb{Z}_2\times\mathbb{Z}_{32})=26$, and $\alpha_4(\mathbb{Z}_{64})\le 26$); 15/15 LRAT bridge tests pass.
- **Zero-Mathlib Lean 4.35.0 Order-2 Lasserre Verifier** (`lean/Lasserre2Cert.lean`, `lab/astra_lasserre2/export_lean_cert.py`, `OP38`, `OP14L`): upgrades P1 Proposition 5.14 out of `not formalizable now` → `partial`; derives $|\mu(S)|\le D$ unconditionally from PSD + normalization, proves exact algebraic soundness of `lab/astra_lasserre2/check.py` (`lasserre2_gram_sound`), **live kernel-checks** exact integer Gram separation certificates at $N=8$ ($L_2(8)\le 4.0217 < 60/13 = \mathrm{SA}_1^+(8)$) and $N=10$ ($L_2(10)\le 5.0185 < 137/27 = U(10) < 166/29 = \mathrm{SA}_1^+(10)$), proves unconditional $L_2(N)\ge N/2$ for $1\le N\le 16$, and proves all-$N\ge 17$ strict-below-$1/2$ block induction + limiting density $<0.4032$.
- **Complete Unconditional Zero-Mathlib Kernel Proof of `P5.7` (`D=12` Roth Escape) & Full Raff–Zeilberger Ladder $\beta_3(1..18)$ (`StrictPrefixCertEngine.lean`, `RothEscapeD13.lean`, `RothEscapeD12.lean`, `Order64AbelianExt.lean`, `SaturationAsymptotics.lean`, `lab/sat/lrat.py`, `OP42`)**: closed P1 Proposition 5.7 unconditionally from `partial` → **`proved`** via 9,453-state (`D=13`) and 18,940-state (`D=12`) closed strict-prefix potential BSTs proving `β_3(13..18)=6/19`, `β_3(12)=56/177`, `max_cyclic_density_ge_13`, `beta3_ladder_1_to_18`, `cyclic_attained_except_12`, and `prop_5_7_roth_escape` (`leanchecker`-verified, zero `native_decide`, standard axioms only); added independent direct structural-DFS + affine-orbit kernel proof `Order64AbelianExt.lean` corroborating `Order64LRAT.lean` on 7/11 order-64 abelian optima + $\alpha_4(\mathbb{Z}_{64})\le26$; added zero-Mathlib `SaturationAsymptotics.lean` (`T5.17`, `E21`); added pure-stdlib RUP-to-LRAT compiler/verifier `lab/sat/lrat.py` (`test_lrat.py`); added `.lake` exclusion in `lint_text.py` and removed stray `lean/_bench_tmp.lean`. Lean coverage reaches **22 proved, 6 decide, 9 partial, 1 statement, 0 open, 1 not formalizable now (prose `E13`), 2 not formalizable** across 41 rows.
- **Mathlib Lean 4.33.1 Closers (`GrokConstants.lean`, `GrokProp515.lean`, `GrokSaturation.lean`, `GrokProp57.lean`, `OP39`)**: closed Erratum **`E10`** from `not formalizable now` → **`proved`** (proving $2.2190 < c_{\text{555tery}} < 2.2191 < 2.2200 < c_{\text{EHPS}} < 2.2201$, strict ordering Elsholtz–Roth $<$ 555tery $<$ Strjker $<$ EHPS $<$ Behrend, and exact base-2 conversion $1/\sqrt{\ln 2}\in(1.2011, 1.2012)$); provided independent Mathlib proofs of `P5.15`, `T5.17`, `E21`, and the all-period `P5.7` cyclic Roth-escape transfer.
- **Differential SAT Cross-Verifier (`lab/sat/test_cross_verifier.py`, `OP40`)**: verifies 100% agreement between `verify_rup.py` and `drup.py` across all 23 CDCL+RUP receipts, 5 multi-family CaDiCaL proofs, and 4 negative tamper controls.
- **CI, Wiring, Editions & Live Multi-AI Dossier (`OP41`)**: wired `MakerBreaker3AP`, `Order64Abelian`, `LeanLRAT`, `Order64LRAT`, and `Lasserre2Cert` into `lean/lakefile.toml` and `.github/workflows/ci.yml` (`leanchecker`); fixed `grok-papers-check` `REPO_MAP.md` classification of `RELEASE_v0.11.0.md`; integrated Sanders 2011 / Bloom 2016 (`B051`) and `docs/TERMINOLOGY.md` into `README.md`, `INDEX.md`, `docs/index.md`, `docs/SYSTEM_DESIGN.md`, and P1–P5 (Edition 3.5); rebuilt all five canonical PDFs, the 10-format `white-paper/` pack, the live multi-AI GitHub Pages dossier (`site/`), static Lean/directory indexes, and SHA-256 manifests. [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.12.0)

## 0.11.0 — 2026-12-02 (US Pacific)

- Extended default-CI zero-Mathlib Lean 4.35.0 exact tables to $r_3(0..48)$ (`MaxCardBitFast47/48`, 2.05–2.59 GiB), $r_4(0..30)$, $r_5(0..28)$, and $r_6(0..29)$ (`MaxCardHigherK`), added constructive `LratSoundness.lean` (`W(2;3)\le 9`) and `RothEscape.lean`, closed `P5.15`, `T5.17`, and `E21` in Mathlib (`BehrendRounding.lean`, `GrokThm517.lean`), expanded `neon4-dossier/sat/` to 110/110 Verified-LRAT proofs (`LRAT_NEON`), and closed residual errata bookkeeping (`NW10F1`–`NW10F6`). [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.11.0)

## 0.10.0 — 2026-12-02 (US Pacific)

- Closed the last `open` theorem row in `grok-dossier/lean-coverage/coverage.tsv` (`open: 1 → 0`, `proved: 13 → 17` across 41 rows) with eight new zero-Mathlib Lean 4 (`v4.35.0`) kernel modules — zero `sorry`, zero `native_decide`, zero custom axioms, every module independently checked by `lake env leanchecker` and audited in `lean/VerifyFiniteAxioms.lean` with a live negative tamper control (`lean/NegativeTamperTest.lean`):
  - **P1 Lemma 5.2 & Theorem 5.4** (`lean/StrictPrefixReduction.lean`): general strict-prefix reduction for arbitrary $k, D, p, q, M$ (purely constructive axioms `[propext, Quot.sound]`, zero `Classical.choice`) plus general finite certificate inequality.
  - **P1 Theorem 5.10** (`lean/SheraliAdams1.lean`, `lean/SheraliAdams1Certs.lean`): complete kernel proof of $\mathrm{SA}_1(N) = 4N/7$ for every $N \ge 11$ and $\mathrm{SA}_1(10) = 166/29$ (all 15 exact rational duals $N = 3..17$, all 6 non-uniform primals, uniform $4N/7$ witness, strong block induction).
  - **P1 Theorem 5.11** (`lean/PSDSeparationTheory.lean`, `lean/PSDSeparation.lean`): complete kernel proof of the first PSD separation — equality $\mathrm{SA}_1^+(N) = \mathrm{SA}_1(N)$ for all $1 \le N \le 14$ (including exact integer SOS witnesses at $N = 8, 10$), strict separation $\mathrm{SA}_1^+(N) < 4N/7$ for every $N \ge 15$ (7 kernel-checked PSD duals plus stride-7 induction), 15-site bracket $25/3 \le \mathrm{SA}_1^+(15) \le 433/51$, all-size window sandwich $(N+1)/2 \le \mathrm{SA}_1^+(N) \le (N+L-1)(L+1)/(2L)$, and exact limiting density $1/2$.
  - **P1 Proposition 5.16 & Erratum E19** (`lean/OppositeRegime.lean`): independent zero-Mathlib kernel proof for all $k \ge 3$, $1 \le N \le 2k$ directly against `Erdos142Patched.r`, plus general refutation `refutes_op01_even` for every even $k \ge 4$.
  - **Suffix-pruned exact $r_3(0..44)$ table** (`lean/MaxCardBitmask.lean`): zero-Mathlib kernel proof of `Erdos142Patched.r 3 N = A003002(N)` for every $0 \le N \le 44$ in 23 s and under 300 MB RAM inside default CI, overcoming the 7.22–11.14 GiB Mathlib memory ceiling at $N = 24$ (+20 lengths).
  - **Zero-Mathlib round-two Sherali–Adams block reduction** (`lean/SA2DualSoundness.lean`): subadditivity, unconditional $U(N) \ge N/2$ for $1 \le N \le 16$, complete block cover $U(N) < N/2$ for all $N \ge 17$ from the 12 certified block bounds, and exact limiting density $123372457/260000000$.
- Found and fixed silent false-positive bug in `lab/sat/bruteforce.py:39` (`chain &= mask >> d` shifted by $d$ instead of $j\cdot d$, rejecting any 2-term pair for $k \ge 3$), duplicate dict key `seat_conflicts` and `"(none)"` Lake project overcount in `site/dossier.py`, missing `diagrams.html`/`principles.html` colophon links in `site/build_site.py`, unbackticked `ascii-Erdos` lint break in `grok-dossier/HANDOFF_t28u.md`, and `best_model = None` edge case in `lab/sat/solve.py`. (`NW9F1`, `NW9F2`)
- Upgraded `lab/sat/` performance and proof certification (`NW9F7`): occurrence-list BCP plus cardinality forcing sped up stdlib `dpll.py` 27.3× on $N = 20, k = 3$ ($0.0518\text{ s} \to 0.0019\text{ s}$); precomputed prefix bitmasks plus suffix-cap pruning sped up `bruteforce.py` 6× on $N = 24$ ($0.0326\text{ s} \to 0.0055\text{ s}$); added zero-dependency full DRAT (RUP + RAT + deletion) verifier `lab/sat/drup.py`, cyclic $\mathbb{Z}/p\mathbb{Z}$ and saturation $s_k(N)$ CNF encoders, `--certify` mode in `solve.py`/`smoke.py`, and 22 live-replayable DRAT receipts in `lab/sat/drup_receipts.json` (33/33 unit and tamper tests passing).
- Rebuilt P1–P5 (Edition 3.4), the 10-format academic pack (`white-paper/`), GitHub Pages multi-AI dossier (`site/`), static Lean/directory indexes, and SHA-256 manifests at fixpoint. [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.10.0)

## 0.9.0 — 2026-12-02 (US Pacific)

- Proved P1 Proposition 5.22 (the Maker–Breaker 3-AP game thresholds $N\ge 5$ for Maker first and $N\ge 10$ for Breaker first, together with determinacy and board monotonicity) for all $N:\mathbb{N}$ in zero-Mathlib Lean 4 (`v4.35.0`, pure kernel `decide`, zero `native_decide`, zero `sorry`, axioms `propext, Quot.sound`). [Proof](lean/MakerBreaker3AP.lean)
- Formalized the general $\mathbb{Z}_2$-factor doubling law $\alpha_4(\mathbb{Z}_2\times G)=2\alpha_4(G)$ (for every finite group without order-3 elements) and cyclic index-2 upper bound $\alpha_4(\mathbb{Z}_{2m})\le 2\alpha_4(\mathbb{Z}_m)$ in zero-Mathlib Lean 4, proving exact two-sided maxima for 5 of the 11 abelian groups of order 64 inside the kernel and checking lower witnesses for all 12 order-64 groups including $H_4$. [Proof](lean/Order64Abelian.lean)
- Completed the exact 11/11 order-64 abelian 4-AP-free census plus $H_4$ and closed open issue `OI07` on $\mathbb{Z}_{64}$: $\alpha_4(\mathbb{Z}_{64})=24$ is the unique minimum among order-64 abelian groups. Verified via two independent routes: standalone C++20 parity-split enumeration and 78 CaDiCaL DRAT/RUP UNSAT proofs across all $\mathrm{AGL}(1,\mathbb{Z}_{32})$ orbits independently checked by `lab/sat/verify_rup.py`. Also verified $\alpha_4(\mathbb{Z}_4\times\mathbb{Z}_{16})=26 < 28=\alpha_4(\mathbb{Z}_8^2)$ via orthogonal parity splits despite identical 4-AP counts (1,632). [Census and proofs](lab/z64_control/README.md)
- Proved P1 Proposition 5.8 (`GrokStmt.prop5_8_raghavan` / `Stmt_Prop5_8`) and unconditional Proposition 5.16 (`GrokStmt.prop5_16` / `Stmt_Prop5_16`) in Mathlib Lean 4 (`v4.33.1`, zero `sorry`, standard axioms only). [Prop 5.8](grok-dossier/lean-ci/proofs/GrokProp58.lean) · [Prop 5.16](grok-dossier/lean-ci/proofs/GrokProp516.lean)
- Discovered and kernel-proved formalization bug `E33` in `GrokU.lean:51` (`GrokU.feasible` restricted `ap2Val` to intra-AP pairs, forcing $4N/7\le U(N)$ for all $N$ and blocking Theorem 5.13). Repaired via `GrokU.feasibleFull` / `GrokU.UFull` in `GrokThm513.lean` with a sound general dual verifier (`UFull_le_of_dualCert`), live kernel check of `sa_N10.json` ($U_{\text{full}}(10)\le 137/27 < 40/7\le U(10)$), Fekete limit, and block-cover induction for Theorem 5.13. [Audit and repair](grok-dossier/lean-ci/proofs/GrokThm513.lean) · [Errata](docs/ERRATA.md)
- Added a pure-Python stdlib CDCL SAT solver with RUP proof emission and an independent RUP/DRAT verifier (zero shared solver code, supporting `d` clause deletions and CaDiCaL proofs), plus 23 certified Erdős #142 receipts and 20 tamper tests. [SAT engine](lab/sat/cdcl_rup.py) · [RUP verifier](lab/sat/verify_rup.py)
- Updated P1–P5 (Edition 3.3), the 10-format academic pack, system design diagrams (`docs/SYSTEM_DESIGN.md`), Lean coverage (`COVERAGE.md`: 41 rows — 13 proved, 7 decide, 14 partial, 1 statement, 1 open, 3 not formalizable now, 2 not formalizable), GitHub Pages workflow triggers, and live Pages dossier. [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.9.0)

## 0.8.0 — 2026-12-01 (US Pacific)

- Kernel-checked `maxCard 3 n = r3ClaimAt n` through $n=24$ with a Bool-valued bitmask enumerator (soundness in CI; the $n=16..24$ table theorems were compiled locally in 184.4 s at peak RSS 12.0 GiB and are not in default CI, because a single $n=16$ decide already peaked at 7.3 GiB). [Enumerator](grok-dossier/lean-ci/proofs/GrokMaxCardEnum.lean) · [Table](grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable.lean)
- Independently replayed the five archived $s_4$ DRUP traces with both `drat-trim` and `cake_lpr` (`s VERIFIED UNSAT`). The $s_4$ census counts and the untraced $n=45,46$ solver decisions remain computer-assisted. Certificate inventory is now 16 rows. [Replay](lab/saturation4_certificates/replay.py) · [Inventory](grok-dossier/certs/inventory.tsv)
- Rebuilt the five-paper suite with Pandoc 3.6.4 from this tree (P1 33 pp, P2 16 pp, P3 9 pp, P4 16 pp, P5 12 pp). [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.8.0)
- Extended the four-term saturation census through length 54. At lengths 25 and 33 a single labelled minimum set exists. Five archived UNSAT proofs cover the stated thresholds and uniqueness tests. Two core Lean theorems explain how maximal sets extend when sites are appended. [Census, proofs and scope](lab/saturation4_certificates/README.md)
- Corrected the exponent hypothesis in P1 Proposition 5.8 and supplied the maximum-attainment argument in Theorem 5.3. [Paper source](papers/suite/p1/src/05_thm.md)
- Identified the published 2005 lower construction for the three-term $8/27$ plateau. Combined it with the cutoff-19 certificate to determine the exact maximum on every interval of length $27q+14$ at cutoffs 19 through 26. [Finite equality, Lean scope and prior art](lab/neon_plateau_replay/README.md#earlier-construction-and-exact-finite-maxima)
- At period 54 and four-term cutoff 27, the exact maximum is 18 occupied sites. Two computations verify it, and an unconditional Lean coset argument gives an upper bound of 21. [Witness, Lean, SAT and search replays](lab/cutoff27-period54/README.md)
- A period-35 witness gives $2/5\le\beta_4(D)\le11/27$ at four-term cutoffs 27 through 34. The maximum over all periods through 81 is $2/5$, and any period attaining $11/27$ at cutoff 27 is at least 108. [Proof, exhaustive checks and limitations](lab/cutoff27-period35/README.md)

## 0.7.0 — 2026-12-01 (US Pacific)

- Proved all four conjuncts of P1 Lemma 5.12 in Lean: $U(1)\le 1$, $U(3)\le 2$, $U(a+b)\le U(a)+U(b)$, and $r_3(N)\le U(N)$. No sorry; axioms propext, Classical.choice, Quot.sound. Coverage: 41 rows, proved 10, decide 7, partial 14, statement 2, open 1, not formalizable now 5, not formalizable 2. [Proof](grok-dossier/lean-ci/proofs/GrokU.lean) · [Coverage](grok-dossier/lean-coverage/COVERAGE.md)
- Added a kernel checker for the GrokCor54 line-certificate arithmetic (envelope values $E(44)=16$, $E(45)=17$, $E(211)=59$; the claimed A003002 table against every tabulated line on $0\le n\le 211$ and the strict window $45\le n\le 210$). Agreement of the table with `maxCard`, $r_3(211)\le 43$, and each line's infinite tail remain hypotheses. [Checker](grok-dossier/lean-ci/proofs/GrokCor54.lean)
- Kernel-checked the six top-coefficient log-concavity failures at $N=58,59,63,64,65,74$. The $r_3$ values used match OEIS A003002 and the k=3 cake_lpr upper receipts. Certificate inventory is now 13 rows, including the $\beta_3$ plateaus $8/27$ ($D=19$–$26$) and $3/13$ ($D=39$–$51$). [Lean](grok-dossier/lean-ci/proofs/GrokLogConcave.lean) · [Inventory](grok-dossier/certs/inventory.tsv)
- Updated the Pages dossier contributor record and coverage/certificate tables. [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.7.0)

- Checked five structural laws for interval maxima, recovered an idempotent historical errata replay, and bound SAT resume records to the input formula, proof and checker identities. [Interval laws](lean/IntervalLaws.lean) · [Errata replay](scripts/apply_errata_2026-12-01.py) · [SAT verification](grok-dossier/lab/verified_sat/README.md)

- Proved the logical prefix-counter encoding for the finite `r_3(212)` experiment and tested the emitted DIMACS on small instances. [Logical proof and replay](grok-dossier/lab/r3_212/README.md)
- Formalized the nearest-integer rounding loss in the Behrend calculation and corrected the paper's statement of its scope. [Lean proof](grok-dossier/lean-ci/proofs/BehrendRounding.lean)
- Updated the interactive dossier's contributor evidence, mathematical synthesis, and navigation to the full paper and certificate collection. [Dossier sources](site/README.md)

- Corrected the register of open findings, extended the action ledger to the proof and SAT registers, and tested its counts against the source rows. [Ledger](LEAN_WILLS.md)
- Reduced memory use when auditing immutable Git trees. The previous and revised readers produced identical audit files on 1,687 paths. [Benchmark and independent replay](docs/research/INVENTORY_REPLAY.md)

## 0.6.0 — 2026-12-01 (US Pacific)

- Recorded cake_lpr-verified UNSAT receipts that no cyclic word of period 23–48 beats density $11/27$ at four-term cutoff 22 (26 of 26 periods). The LRAT traces are not in git (they total about 4.4 GiB). This does not change $\beta_4(22)=16/39$. [Receipts](grok-dossier/certs/cyclic_k4_d22/)
- Added a Lean implication proof of the unnamed corollary after P1 Theorem 5.4 (strictness for every $n\ge45$) from the certificate hypotheses and the finite window 45–210 (`GrokCor54`). The coverage table now has 41 rows (proved 8, decide 7, partial 14, statement 2). [Coverage](grok-dossier/lean-coverage/COVERAGE.md)
- Extended the cheap certificates CI to the inventory, the eight Grok SA_R2 dual certificates ($N=17$ and $20$–$26$), and the cyclic receipts check.

- Fixed the core Lean CI job: `GrokWitness.lean` is copied into the shard directory before compilation, so Lean accepts the input path.
- Updated the live GitHub Pages dossier in place: director credit (Alexander S. Donahue, 0thernes), a current-status preamble generated from the live registers ($\beta_4(22)=16/39$, the $\beta_3$ ladder, cake_lpr 312/312, Lean coverage, findings counts, $r_3(212)$ unchecked), dated inline updates in the 30 November narrative, and companion pages for the papers, Lean coverage, certificates and claims atlas. [Site](https://0thernes.github.io/erdos-142-atlas/) · [Release](https://github.com/0thernes/erdos-142-atlas/releases/tag/v0.6.0) · [GR215](FINDINGS.tsv)

- Determined the four-term density at cutoffs 23–26. All four equal $11/27$. The sharp all-length upper inequality, lower witness and exact drop from cutoff 22 have independent replays. [Theorem and evidence](lab/cutoff23-26/README.md)
- Verified the cutoff-22 compressed transition semantics in Lean, identified the interval Roth number exactly at every length, and recorded later dispositions of historical findings. [Compression theorem](lab/cutoff22-future/Compression.lean) · [Formal and historical review](docs/research/HISTORICAL_REPLAY.md)

- Reduced the four-term cutoff-22 certificate from 7,078,452 to 3,593,468 bytes by sorting its checkpoint rows before XZ compression. The generator reproduces the ordered certificate, and independent comparison with the historical stream checks every row. [File format and verification](lab/cutoff22-future/README.md)

- Determined the exact four-term cutoff-22 density, $16/39$. A period-78 witness meets an independent all-length upper certificate with sharp intercept 236. The compressed proof, verifier, formal deductions and failing controls are included. [Upper certificate](lab/cutoff22-future/README.md) · [Lower construction](lab/cutoff22-lower/README.md)
- Replayed the preceding 1.89 GB transition certificate in native Lean. The kernel proves the all-word implication. [Evidence](lab/cutoff22-23-55/README.md)
- Derived a fixed-index shrinking adjacent-ratio bound on a set of upper density at least $1/4094$ from two published estimates. Added kernel proofs of the deduction and a counterexample to the full-limit inference. [Proof and references](lab/fixed_index_density/README.md)

- Fixed a false acceptance in the positive-prefix certificate reader and replayed the cutoff-22 upper bound on the archived dump. Lean now checks the four-term extension rule and proves the sharp contiguous suffix length for every positive cutoff. [Proof, counterexample and evidence](papers/suite/FRONTIER-ADDENDUM.md#what-the-cutoff-verifier-checks)
- Corrected the research program's implication from slow variation, the Neon paper's semidefinite-lift and integer-logarithm claims, and its finite game table. [Programs](PROGRAMS.md) · [Publication errata](docs/research/LANGUAGE_CHECKS.md)
- Split unknown and open findings in the generated summary, recorded the literature comparison for AS15, and repaired the original SSD runner rule. [Findings](grok-dossier/OPEN_ISSUES_REGISTER.md) · [Priority search](docs/NOVELTY_GATE.md#as15-and-the-two-meanings-of-a-prescribed-pair) · [Checklist comparison](repo-checklist/A25_REPLAY.json)

- Checked the pointwise part of P1 Corollary 5.9 in Lean for every $N\ge1$. The minimizing adjacent ratio is at most the 62nd root of $r_3(N)/r_{65}(N)$. The separate fixed-index liminf conclusion assumes Proposition 5.8. [Proof](grok-dossier/lean-ci/proofs/GrokCor59.lean)
- Repaired two clipped theorem passages in the four-page Neon TeX paper and checked the resulting page geometry. [Typesetting erratum](docs/research/LANGUAGE_CHECKS.md)
- Confirmed the four-term cutoff-22 bound $\beta_4(22)\le23/55$ with a second, Linux replay of Neon's unchanged checker (2^28-slot table). Lean checks the endpoint ordering $11/27<23/55<18/43<13/31$ and the density bracket under the all-word upper certificate. [Runs](grok-dossier/lab/prefix_cert/RESULTS.md) · [Lean proof](lean/CertificateGap.lean)
- Added a diagram of every P1 claim and the Lean file or verifier that checks it (P4), system design diagrams for the layout, pipeline, entity model and CI, and a front-door summary of current bounds with evidence labels in the README. [Diagrams](docs/SYSTEM_DESIGN.md)
- Proved in Lean with Mathlib, without `sorry`: the qualitative form of P1 Theorem 5.5, $\log\beta_3(D)/\log D\to0$ (`GrokStmt.thm5_5`), and Corollary 5.9 from Proposition 5.8 (`GrokStmt.cor5_9_of_prop5_8`). The coverage table now has 7 rows proved, up from 5 at v0.5.0. [Coverage](grok-dossier/lean-coverage/COVERAGE.md)
- Extended the text lint to catch `\ln` against the notation table, ambiguous multi-digit log bases and broken relative links, and fixed what it found in P1 (ten `\ln`, and $2^{\log_3 2}$ previously printed as $2^{\log_{32}}$).
- Made the Lean CI parallel without dropping checks: the core finite facts are kernel-checked in parallel shards and the Mathlib files compile in dependency waves, with toolchain caches. New `just` recipes: `check`, `papers`, `lean-core`, `lean-mathlib`, `ci-local`.

- Closed the independent check of the $23/55$ upper certificate at four-term cutoff 22. The unchanged Neon checker reached 94,724,059 histories, verified 95,095,130 edges and returned maximum surplus 318. The exact density lies between $11/27$ and $23/55$. [Computational evidence and memory requirements](lab/cutoff22-23-55/README.md)

- Proved an odd-cardinality bound for maximal progression-free sets of every length $k\ge4$ and checked all four-term maximal sets through interval length 20. [Theorem and replay](lab/saturation_endpoints/README.md)
- Fixed overflow in upper-certificate verification and missed wraparound progressions in short periodic words. The graph solver uses less memory and reproduces the archived results. [Counterexamples, timing and output digests](lab/mcode_graph_replay.md)

- Proved the general cutoff-density inequalities and the exact threshold for agreement with unrestricted progression avoidance in a finite window. [Lean proof and boundary example](lean/CutoffWindow.md)
- Isolated named-volume previews, checked the five PDFs against their artifact paths and build revisions before publication, and batched the Git blob replay. The academic PDF now links its table of contents to its chapter bookmarks. [Five-volume build](papers/suite/README.md) · [Academic edition](white-paper/INDEX.md)

- Replayed all 312 nontrivial proofs behind Grok's finite upper bounds. Each regenerated proof matched the historical SHA-256 and passed drat-trim. The associated 326 progression-free witnesses were checked directly.

- Established the exact first interval where the semidefinite and linear lifts differ. They agree through 14 and differ at every size from 15 onward. At 15, exact lifted rows give the semidefinite upper bound 17/2.
- Reconstructed all 312 archived nontrivial SAT input hashes from the interval and a prefix-count proof. Added source-sensitive duplicate merging and lossless export of the authored conflict register.

- Adding a positive semidefinite moment constraint to the first lift gives limiting optimum density exactly 1/2. The window proof gives a finite upper bound and credits Dash's earlier construction.

- Determined the full first-round Sherali–Adams optimum for the interval triple-AP hypergraph at every length. The value is 4N/7 for N≥11, with an exact exception at N=10. Fifteen finite primal/dual certificates use rational arithmetic. The notes credit earlier numerical results, the uniform moment witness and the source of the relaxation.
- Rebuilt the ten-format atlas with full register-field exports and checks for mathematical symbols, citation targets and reproducibility.

- Audited physical workspace files, Git blobs, archive members, PDF pages and the two local reference libraries. Added an offline reading index with lossless token and Unicode checks and explicit limits on semantic verification.
- Corrected the fixed-length question in the atlas and white paper. Opposite orders of the length and interval limits give zero and one. A monotone growing-length schedule realizes every subsequential density between them.
- Classified all scalar run-count relaxations on the cutoff-19 graph and tightened the cutoff-27 upper bound to 384/1321 using neighbor-conditioned marker counts. Recorded the proof and remaining gap.
- Preserved the finite-boundary, cyclic-convention and Sherali–Adams counterexamples in an attributed errata note. Strengthened the claim merge to preserve hypotheses, proof labels and refutations.

- AS20 (computer-assisted, problem) records minimum saturated four-term-free sets for interval lengths 1 through 20, including multiplicities and witnesses.

- Added exact two-step density formulas, the general sparse-difference comparison, the certified fixed-cardinality census through nine steps, and kernel-checked finite windows. At six-term progression length, classified all three minimizing two-step families. The sparse atlas records equality cases and open cardinalities.
- Independently replayed Neon 4’s exact `8/27` cutoff plateau from 19 through 26, including all 19,925,242 transitions in the upper certificate. Classified the 81 maximizing periodic words at cutoff 19 and proved the strict next-cutoff upper bound `517/1746`, subsequently strengthened to `16/55` with one run count and `25/86` with run counts at gaps 21 and 27. A verified period-28 word supplies the lower bound `2/7`.
- Independently replayed 555tery’s stronger three-term lower-bound coefficient. Updated the bound register with the checked theorem and its provenance.
- Corrected the log-power hypothesis for triples, the bounded-factor criterion, and the distinction between Lean equivalence and division. Historical refutations and the failed period-seven witness remain in the ledger.

## 0.5.0 — 2026-11-30 (US Pacific)

- Improved the upper bound for four-term progressions at cutoff 22 to $\beta_4(22)\le18/43\approx0.418605$ (was $7/16$; an intermediate $13/31$ came first), each with three agreeing checkers; the interval is now $[11/27,18/43]$. Computer-assisted, not formally verified. [Certificate and checks](grok-dossier/lab/prefix_cert/RESULTS.md)
- Checked all 312 SAT proofs behind the finite $r_k$ upper bounds with the formally verified checker `cake_lpr` (312 of 312 verified). [Record](grok-dossier/lab/verified_sat/README.md)
- Added 70 kernel-checked finite facts in core Lean (values of $r_3,r_4,r_5$, the $\beta_3(52)$ and $\beta_4(22)$ witnesses, Proposition 5.16 instances, the arithmetic of errata E12, E19, E24, E29 and P-2) in a dedicated CI job, and Lean proofs of Lemma 5.1 and Theorem 5.3 (both halves), with a CI gate against `sorry`, `admit`, `native_decide` and new axioms in Grok Lean files. [Lean core](grok-dossier/lean-core/), [statements](grok-dossier/lean-ci/proofs/GrokStatements.lean)
- Published a Lean coverage table for every numbered statement and mathematical erratum of the main paper, with existence checks for every cited Lean name. [Coverage](grok-dossier/lean-coverage/COVERAGE.md)
- Retypeset the five papers from generated LaTeX (`amsart`, theorem environments, cross-reference links, BibTeX bibliography), with one shared notation table, a plain-language summary at the top of each abstract, and mechanical checks of glyphs and of every printed decimal including rounding direction (one lower interval end fixed). [Papers](papers/suite/README.md)
- Added `lean/FiniteFrontier.lean`: kernel-checked period-28/52 witnesses, their densities, and four small opposite-regime values, with a `#print axioms` receipt (`propext` only) in `lean/VerifyFiniteAxioms.lean`; P1 now carries claim 19 and a finite-Lean section.
- Added `docs/NOTATION.md`, the symbols/glyphs/LaTeX/claim-language spine, and linked it from the README and docs index.

- Proved that the patched interval recurrence computes the genuine extremal cardinality for every positive progression length. The proof supplies an attaining set and bounds every competing set, independently of the open asymptotic conjecture. [Lean theorem](lean/IntervalMaximum.lean) · [Formalization guide](FORMALIZATION.md)

- Corrected the cyclic-coset criterion in MC29. Its count constraints admit explicit four- and five-term progressions in the order-64 Heisenberg group. The exact cyclic-coordinate test recovers the same 832 and 512 forbidden supports as enumeration by initial point and increment. [Counterexamples and scope](papers/suite/FRONTIER-ADDENDUM.md#comb-044--when-cyclic-coset-counts-detect-a-progression)

- Added Lean 4.35.0 proofs of the 48- and 64-site group maxima, the cyclic-density transfer with its explicit certificate hypotheses, and exact rankings read from the deposited walk table. [Theorems, inputs and replay scope](FORMALIZATION.md)

- Published a [frontier addendum](papers/suite/FRONTIER-ADDENDUM.md) with 66 exact cutoff entries beyond the cited printed table across three progression lengths, contributor attribution and the limits of the priority search.
- Deposited the [exact 20-support walk table](lab/comb042_replay/extremal_supports.tsv), two independent enumerations and an offline replay of the 90 upstream measurements. Added the raw second-moment ranking and corrected the coverage of the [cyclic sweep](lab/atlas_review_20261130/verify_cyclic_coverage.py).

- Certified the five-term density 16/25 at cutoffs 7–24 and the strict drop to at most 5/8 at cutoff 25. Corrected the invalid period-two seed. [Proof and independent checks](lab/atlas_review_20261130/k5-cutoff7.md) · [Cutoff 25](lab/atlas_review_20261130/k5-cutoff25.md)
- Updated the academic edition, corrected the five-paper series by erratum, and added release-source checks for the publication and regression controls for the repository checklist. [Edition checks](docs/research/EDITION_CHECKS.md) · [Series erratum](papers/suite/ERRATA-v0.4.0.md) · [Checklist](repo-checklist/README.md)

- Added exact cutoff-doubling ratios through 25, certified enclosures through 32 and proofs of a one-dilation criterion and a uniform count of large losses. Corrected the last plateau endpoint in the decay report. [Calculation and proofs](seats/astra-cutoff-doubling.md)
- Replayed the census of inclusion-maximal triple-free sets by two exhaustive methods across interval lengths 1 through 40. [Table and checks](lab/tsotchke_fit/saturation.md)

## 0.4.0 — 2026-12-01 (Asia/Manila)

- **Licence:** the repository is relicensed to Apache-2.0 by the owner's decision (official `LICENSE` text, new `NOTICE`, `REUSE.toml`, SPDX headers on Grok-owned code). Third-party material keeps its own licence: OEIS data CC BY-SA 4.0, the vendored Build Standard CC BY 4.0, other quoted works as listed in `NOTICE` and `THIRD_PARTY_NOTICES.md`. Tags up to v0.3.7 carry the MIT licence text; that grant is not withdrawn for those versions.
- **Paper series** `papers/suite/` ("Erdős #142 Atlas paper series"), Markdown and PDF, built by `python papers/suite/build.py` from one repository state: P1 Main White Paper (edition 3.0 of the Grok-seat paper; edition 2.1 kept as `grok-dossier/WHITE_PAPER_edition2.1.*`), P2 Methods, Verification and Audit Dossier, P3 Navigator (contents, repository map, glossary, notation, subject index, summary), P4 Atlas (taxonomy, entity model, dependency and cross-reference graphs, charts generated from the registers), P5 Open Problems, Errata and Risk Register. Not peer-reviewed; "certified" means a machine-checked certificate.
- **Mathematics (one changed statement):** a direct second-round Sherali–Adams certificate at N = 26, verified by the Eshkol verifier and Neon's reconstructing verifier, gives U(26) ≤ 123372457/10^7 and lim U(N)/N ≤ 0.47450945 (was 0.47478931 from N = 25); GR203, P1 Thm 5.13. A statement about a relaxation only.
- **Register:** decisions with reasons for every sweep item and conflict (`grok-dossier/resolutions.tsv`); the register now reports closed / handed off / open against the v0.3.7 baseline and counts the six mirrored conflicts once. At v0.3.7: 29 sweep items, 16 errata and 39 conflict rows not closed. At v0.4.0: 2 sweep items open (both owner-only), 0 errata and 0 conflicts open; the rest are closed or handed off to the owning lane with the correction recorded. Rows GR200–GR203.
- **Build and CI:** runner images pinned (`ubuntu-24.04`, `windows-2025`, `macos-15`; OI19); the release job's `SHA256SUMS` covers the paper series; the redaction script is a dry run by default and matches the real key pattern (OI28); audit-driver declarations corrected (OI02); eight Grok lab logs listed in the lab manifest but never committed are restored (GR201); Grok ledger ids RV01–RV06 renamed GL01–GL06 to remove a collision (OI16); `docs/privacy.md`.
- **Versions and releases:** GitHub Releases created for the existing tags v0.3.5, v0.3.6 and v0.3.7 (notes from this file) and for v0.4.0. Versions 0.1.0–0.3.4 below were never tagged or released; their entries are kept as history. Tags are annotated and not signed (owner-only, AX09).
- Tag `v0.4.0`.

## 0.3.7 — 2026-11-30 (US Pacific)

- Grok open-issues register (`grok-dossier/OPEN_ISSUES_REGISTER.md`, generated by `grok-dossier/tools/make_open_issues.py`): 33 sweep items, the consolidated errata E01–E32, every open conflict and every open findings row, each with class, label, status, owner, evidence and next step; Alex-only actions listed separately. Nothing deleted.
- Versioned errata page `docs/ERRATA.md` (generated), docs index, verification guide, data dictionary, `examples/README.md`, `question` issue form, `.gitleaks.toml`, hash-locked `requirements.lock`, `.python-version`, `.zenodo.json` (metadata only; no deposit). `CITATION.cff` gains the ORCID iD, type, url and three references (validated with cffconvert).
- Grok white paper edition 2.1 (25-page PDF; edition 2.0 kept as `WHITE_PAPER_edition2.0.*`): keywords, MSC 2020 codes, author and affiliation block, figure/table and references conventions, a reproducibility appendix with artifact digests, Table 6 to N = 92, and errata to edition 2.0 (P-1 ledger tag overstated; P-2 five upper-bound decimals rounded down; P-3 N = 85 status).
- Top-coefficient log-concavity: N = 85 passes (GR197). Neon's independent OpenMP counter agrees with every Grok row 70–86 and extends the table to 92 (all pass); failures remain N = 58, 59, 63, 64, 65, 74.
- Register GR194–GR199: A24 false positive and its fix by the owners; stale `repo.yaml` declarations (handoff to the audit driver); Astra's exports with the old decimal; errata residual re-check; OEIS licence misstated as CC-BY-NC (it is CC BY-SA 4.0); "at most 0.480612" rounds a bound down.
- Also in this release window (owner lanes, 15:14–15:24 PST): Build Standard A24, B24 and B28 closed (audit 69 pass, 0 partial, 0 fail, 21 n/a), 33 evidence logs committed, Neon WAVE7 tail counter and beta_5 self-check, Astra's N = 26 SA certificate.
- `data/MANIFEST.sha256` regenerated: 17 of its 24 digests no longer matched the committed `lab/out` files (OI33).
- Tag `v0.3.7`.

## 0.3.6 — 2026-11-30 (US Pacific; 2026-12-01 Manila)

- Grok white paper edition 2.0 (`grok-dossier/WHITE_PAPER.md`, 22-page PDF). It has a claims ledger, a state of the art whose references were resolved against Crossref and arXiv, theorems with status lines, computational records, a novelty assessment, errata E01–E27, reproducibility, cross-seat attribution, open questions, risks and gaps, and AI/CRediT/COI statements. Edition 1 is kept as `WHITE_PAPER_edition1.*`.
- Register GR181–GR192. OEIS A334187 already contains the top-coefficient rows N ≤ 70 (E16). Bloom–Sisask's 1/9 is an unrefereed preprint, so refereed inputs alone give r₃/r_m → 0 only for m ≥ 4097 (E26). The primary source for 5/41 is that same note (E27). The opposite-regime statement fails at N = 2k−1 for even k (E19). The status of E01–E15 was re-checked. Eshkol recounted N = 65. Five white papers overlap.
- Repaired the CI "Register fixed point" step that 3649ea1 broke (E17). `CLAIMS.md` now shows the real version (E18; `scripts/make_standard_docs.py` reads `VERSION`).
- Repository hygiene (minimal edits, logged in `seats/MERGE_LOG.md`): `just clean` no longer deletes evidence or the committed registers; `.gitignore` keeps result and audit logs; `.gitattributes` pins LF for checksum files and `CITATION.cff`. Added `seats/grok-claims.md` and `docs/GROK_COMPLIANCE_REPORT.md`.
- Tags: `v0.3.5` (annotated, at Astra's attested release commit d671df9) and `v0.3.6`.
- Post-tag addendum (same day, after `v0.3.6`): top-coefficient rows N = 83 and 86 (both pass; GR193), white paper Table 6 updated, fence-audit sorry counts in §11. The tag was not moved.

## 0.3.5 — 2026-12-01 (Manila)

- Integrated Grok’s expanded 30-repository inventory and thirteen donor-experiment register entries. The new 23-site linear relaxation certificate improves the limiting upper bound to 109452849/230000000. Closure of 22–26 yields strictness at all lengths from 17 onward.
- Incorporated the independent Grok round-seven report, including the no-power-law consequence for cutoff densities. Closed the remaining C13 constant attribution and C18 decimal gloss in the current paper sources.
- Applied Edel and Landjev's projective multiple-cap theorem to the affine modulus-five problem. Two of their 44-caps have a plane with exactly two points, giving the 42-point affine lower bound in prior work. The independent elementary upper certificate of 49 remains available.
- Independently verified the Z/8 × Z/8 optimum of 28 by integer exhaustion. Two abelian groups of order 64 have maxima on opposite sides of the Heisenberg value of 32.
- Corrected the repository-wide seed declaration. Eight full-budget reruns of the original annealer attained 14 in three of four trials at length 36 and all four trials at length 37. An independent exact search checked both benchmarks.

## 0.3.4 — 2026-12-01 (Manila)

- Integrated Neon Wave 6 at c2e9592. The three-term cutoff-52 certificate strictly separates the 3/13 plateau from the new interval [14/65,11/48]. The four-term exact ladder reaches 21.
- Replayed the independent cutoff-52 verifier and the four-term upper and periodic constructions. Both review editions retain the previous bounds as dated intermediate results.

## 0.3.3 — 2026-12-01 (Manila)

- Independently verified MCode's 32-point Heisenberg optimum, corrected the progression counting convention, and compared with the published 36-point abelian optimum on the same 64 sites.
- Proved the odd-modulus change of coordinates, with seven checked Lean declarations and a verified 42 through 49 enclosure at modulus five.

## 0.3.2 - 2026-12-01 (Manila)

- Certified the 3/13 plateau from cutoff 39 through 51 and updated the descriptive decay fits.
- Included the native Moonlab complement readout, the two-account TsoTchke inventory and the mathematical scope of the donor experiments.
- Clarified the different moment relaxations, the construction coefficient, and the admitted answer in the patched Lean statement.

## 0.3.1 — 2026-12-01 (Manila)

- Integrated the cutoff proofs, the improved 0.4792844 linear relaxation bound, the N=74 log-concavity failure, the contributor record and the checked 27-repository Tsotchke inventory into academic Appendices Q–S. Added executable Eshkol and independent Python boundary checks, two coefficient counters and a standalone Lean proof with finite hypotheses.
- Corrected the rounding and relaxation claims in the scientific review, the pack index, and the order of release attestation and verification. The original unrestricted problem remains open.

## 0.3.0 - 2026-12-01

- Exact `beta_3(D)` for `D = 27..38` by the strict-prefix method: `2/7`, `8/29`, `10/37`, `10/39`; `3/13 <= beta_3(39) <= 4/17` (width 1/221). The D=27 theorem has two maximizing period-28 orbits; the method bypasses the raw De Bruijn memory wall.
- Round-2 Sherali-Adams breaks `1/2` at N=17 and its limit is at most `0.480612`; the five-tier hierarchy is LP1 > SA_R1 > SoS2 > SA_R2 > SoS4 >> r3.
- Opposite-regime boundary correction: at N=7,k=4 two deletions are needed; exact counts for 1 <= N <= 2k. Complement-triple census; r3/r65 positive-density form (1/62 at Raghavan 1/6).
- Tsotchke stack audit: 27 public repos mapped to #142 gaps; 3-body annealer baseline matches r3(N) at 19/21 lengths; Lee-Yang zero fit N^-0.627 (R^2 0.9988).
- Google-AI corrections C1-C19 applied; 427 findings / 104 bounds; white paper 0.3.0 with Appendices J-P.

## [0.1.0] — 2026-11-29

### Added
- `ATLAS.md` — the joint-fixed-point synthesis: defect exponent, three renormalisation flows (N, D, k), the bounded-difference bridge, the local-maximum game, the entropy bridge, the saturation dual, the countermodel, the formal audit, 15 programs.
- `FINDINGS.tsv` — 154 findings across all ten classes, with evidence, next action, status, label.
- `BOUND_ZOO.csv` — 42 bounds, corrected to the Raghavan 1/6 frontier.
- `ZONES.csv` — 80 lenses (20 zones × 4).
- `PORTALS.csv` — 60 adjacent domains with distance, type, risk, first experiment.
- `HYPOTHESES.md` — T1–T5, O-C1, D1/D2, E1, S1, N1/N2.
- `PROGRAMS.md` — 15 programs with first experiments and VOI.
- `FORMALIZATION.md` — Lean vacuity proof, `3≤k` bug, `answer` hole, #3 status conflict.
- `MYTHS.md` — 20 misreadings, including the stale 1/9 frontier.
- `SOURCES.md` — source spine, 40 sources, tiers and dates.
- `DEDUPE.md` — corecursive dedupe spec and the 54/202 lattice case study.
- `SELF_MODEL.md` — three fixed points, strange loop, coverage matrix, empty cells.
- `lab/analysis.py` — exact values, defect, D-flow, dedupe; outputs in `lab/out/`.
- `lab/tests/test_lab.py` — 12 regression tests, all passing.
- `scripts/gen_tables.py` — regenerates the four tables.
- `seats/` — charters for Astra, Fable, Neon, GLM; merge protocol.
- `docs/` — architecture, methods, glossary.
- `justfile`, CI, license, citation, contribution files.

### Changed
- Corrected the three-term frontier from 1/9 (Bloom–Sisask 2023) to 1/6 (Raghavan 2026); the 1/9 remains as a dated snapshot.
- Corrected the "shape pinned down" phrase: the window `[1/6,1/2]` allows no exponent limit.
- Corrected the prior dossier's arXiv identifier for the Bloom–Sisask 1/9 improvement.
- Added the difference-cutoff scale `D`, missing from the prior dossier.

### Verified
- `verify_halves.py`: 50 interval optima, extension histograms, witnesses.
- `finite_range.py verify`: 24 certificates.
- `constraint_cores.py verify`: 54 target-density families, 202 higher-density families; 13 minimal sufficient, 19 maximal insufficient.
- `lab/analysis.py`: exact values, dyadic identity, D-flow table, dedupe case.
- `lab/tests`: 12/12 pass.

### Known issues
- `β_3(D)` computed only to D=13; D=14+ open.
- The D-flow fit at D≤13 cannot discriminate the exponent (all R² ≈ 0.86).
- Kıral 2026 is unverified.
- The formula-class fix is proposed, not accepted upstream.
- The 44-set at N=212 is not excluded.

## Plans recorded after 0.1.0 (historical)

- D=14..20 β table; slow-variation test; entropy ratio for N≤30; Lean patch submission; seat merge pilot.
