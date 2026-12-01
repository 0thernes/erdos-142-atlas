# Tsotchke repositories against Erdős #142: map, experiments, results

Grok seat, Tsotchke round, 2026-11-30 (times PT). Brief from the owner: check every Tsotchke repository, use the ones that fit on the atlas's open items, never fabricate, and record what does not build or does not help. Rows `GR168` onward are in [`seats/grok-tsotchke-findings.tsv`](../seats/grok-tsotchke-findings.tsv). Code, certificates and raw outputs are in [`tsotchke-lab/`](tsotchke-lab/). The cross-seat sweep for today is in [`SEATS_TODAY.md`](SEATS_TODAY.md).

Compute ran on the shared Linux box (8 cores, 15 GB). Nothing ran on the MSI: it had about 7 GB free of 49.7 GB while round 7 ran β₃(27) there.

**Summary.**
- There are **30 repositories**: 17 owned on `tsotchke`, 10 on `Tsotchke-Corporation`, and 3 where `tsotchke` is a collaborator. This settles TSFIT3's 27 versus 30. The missing three are the collaborator repos.
- Three repos did real work here: **Eshkol** (exact rational/bignum verifier and counter), **Moonlab** (its own native quantum annealer and circuit simulator), and **Rosette Wire** (receipts that tie two verifiers together).
- Everything Tsotchke ran was a replay or a validation. None of it beat classical computation, and none was expected to at these sizes.
- The new mathematics came from classical code written to give those replays an independent second side:
  - fresh round-2 Sherali–Adams duals, which give U(N) < N/2 for N = 20, 21, 23 (see the table for 22, 24–26) and lower the limit bound;
  - log-concavity tail counts past N = 75;
  - a same-order abelian control that weakens the Heisenberg-versus-torus reading of MC25.

## 1. Inventory (30 repos)

Local mirror on the MSI, found by search: `Z:\[Vibe Coded (AI)]\(Tsotchke)\`.
- It contains `mirrors\<26 repos>`, `Eshkol\eshkol_repo`, `tsotchke_repos.txt`, `tsotchke_corp_repos.txt`, `update-tsotchke-corpus.py/.bat`, `register-scheduled-sync.ps1` and `mirrors\sync_log.txt`.
- Freshness was checked by comparing local HEADs with `git ls-remote`. Every mirror matches online except **ulg**: local `d3f7d918` (2026-11-26) against online `68093b6` (pushed 2026-11-30 01:24 PT).
- The 3 collaborator repos are not mirrored.
- Box shallow clones are at `/workspace/tsotchke/<owner>_<name>`.

Relevance key: **used** = built and run on an open item here; **other lane** = already used by another seat and cited, not repeated; **plausible, not run** = could fit, with the reason it was not run; **irrelevant** = nothing in it applies to #142.

| # | Repo | Org | Lang | HEAD | Local path (MSI) | Purpose | Relevance | Tried | Result |
|---:|---|---|---|---|---|---|---|---|---|
| 1 | [eshkol](https://github.com/tsotchke/eshkol) | tsotchke | C++ | 690b845 | `Eshkol\eshkol_repo` | Lisp-like scientific language, exact bignum/rational arithmetic, AD, quantum modules | **used** | Release v1.3.6-evolve linux-x64 (sha256 a1c467ed… matched SHA256SUMS) with libLLVM 21 and BLAS. Five programs: SA_R2 verifier, saturation witness checker, top-coefficient counter, QAOA circuit simulator, cert serializer glue | All checks pass (§2). Slower than C (N=58 tail: 233 s against 6 s) |
| 2 | [moonlab](https://github.com/tsotchke/moonlab) | tsotchke | C | cd3b234 | `mirrors\moonlab` | Quantum simulator library (state vector, annealing, QAOA, tensor networks) | **used** | Built `libquantumsim.so.1.2.1` from source (cmake; tests, examples, LTO and WERROR off). Ran its native `moonlab_quantum_anneal_qubo` on a Rosenberg QUBO of max-3-AP-free | Ground energy −r₃(N) and degeneracy A262347(N) for N=5..8, up to 20 qubits (§2.6). No advantage |
| 3 | [rosette-wire](https://github.com/tsotchke/rosette-wire) (fork) | tsotchke | Lisp | bb34bbe | `mirrors\rosette-wire` | Composable computation with receipts and registered verifiers across Eshkol and Moonlab | **used** | SBCL composition: Eshkol handler plus Neon's Python verifier as registered verifier, applied to Neon's SA_R2 certs | Receipts pass N=16..19. Mutant refused (§2.2) |
| 4 | [quantum_geometric_tensor](https://github.com/tsotchke/quantum_geometric_tensor) | tsotchke | C | 770994a | `mirrors\quantum_geometric_tensor` | Hybrid classical-quantum learning framework | other lane | Not repeated; Neon AX16 and C36 (QGT/MBL probe) | Cited |
| 5 | [spin_based_neural_network](https://github.com/tsotchke/spin_based_neural_network) | tsotchke | C | 9e8f2d0 | `mirrors\spin_based_neural_network` | Spin-based neural computation | other lane | Not repeated; Neon C40 (SpinNN RBM, wave 6) | Cited |
| 6 | [libirrep](https://github.com/tsotchke/libirrep) | tsotchke | C | 6c6acab | `mirrors\libirrep` | SO(3)/SU(2)/O(3)/SE(3) representations | other lane | MC25 used its prebuilt DLL for Heisenberg groups. I replayed the combinatorics with group tables written from scratch (needs no library) | Replay agrees on H(Z₄); new same-order controls (§2.8) |
| 7 | [tensorcore](https://github.com/tsotchke/tensorcore) | tsotchke | Python/Metal | 553823c | `mirrors\tensorcore` | Tensor-core kernels for Apple Silicon | plausible, not run | Needs an Apple Silicon GPU; the box and the MSI have none | — |
| 8 | [ulg](https://github.com/Tsotchke-Corporation/ulg) | Corp | JS | 68093b6 | `mirrors\ulg` (**stale**, d3f7d918) | Browser WebGPU/CPU simulation runtime | plausible, not run | WebGPU in a browser. It would add nothing over native code here | Mirror staleness recorded |
| 9 | [PIMC](https://github.com/tsotchke/PIMC) | tsotchke | Java | 39222e8 | `mirrors\PIMC` | Path-integral Monte Carlo | plausible, not run | A heuristic sampler cannot certify anything; the exact methods already reach further | — |
| 10 | [PINN](https://github.com/tsotchke/PINN) | tsotchke | C | 8ec2936 | `mirrors\PINN` | Physics-informed neural net | irrelevant | No continuous PDE in the open items | — |
| 11 | [classical_rng](https://github.com/tsotchke/classical_rng) | tsotchke | C | b9c2a10 | `mirrors\classical_rng` | Fast non-cryptographic RNG | plausible, not run | Could seed randomized searches. No open item needs it (all runs here are exact or seeded) | — |
| 12 | [quantum_rng](https://github.com/tsotchke/quantum_rng) | tsotchke | C | 1a77e77 | `mirrors\quantum_rng` | Semi-classical QRNG | irrelevant | Randomness quality does not bear on any exact item | — |
| 13 | [llm-arbitrator](https://github.com/tsotchke/llm-arbitrator) | tsotchke | TS | 5672fbd | `mirrors\llm-arbitrator` | MCP multi-LLM orchestration | irrelevant to the math | Workflow tooling only | — |
| 14 | [gpt2-basic](https://github.com/tsotchke/gpt2-basic) | tsotchke | Python/BASIC | f1d51a4 | `mirrors\gpt2-basic` | DOS/486 transformer | irrelevant | — | — |
| 15 | [simple_mnist](https://github.com/tsotchke/simple_mnist) | tsotchke | C | 1982424 | `mirrors\simple_mnist` | MNIST MLP | irrelevant | — | — |
| 16 | [asteroids](https://github.com/tsotchke/asteroids) | tsotchke | C | a84fa16 | `mirrors\asteroids` | Game | irrelevant | — | — |
| 17 | [homebrew-eshkol](https://github.com/tsotchke/homebrew-eshkol) | tsotchke | Ruby | 7cc5d13 | `mirrors\homebrew-eshkol` | Brew tap | irrelevant (packaging) | — | — |
| 18 | [homebrew-moonlab](https://github.com/tsotchke/homebrew-moonlab) | tsotchke | Ruby | 9650642 | `mirrors\homebrew-moonlab` | Brew tap | irrelevant (packaging) | — | — |
| 19 | [GeoRefine](https://github.com/Tsotchke-Corporation/GeoRefine) | Corp | Python | a7f1f70 | `mirrors\GeoRefine` | Bit-exact model codec and verification | plausible, not run | Its bit-exact replay idea is what Rosette already gives; no model to encode | — |
| 20 | [bonsai-fidelity-study](https://github.com/Tsotchke-Corporation/bonsai-fidelity-study) | Corp | Python | 09f59af | `mirrors\bonsai-fidelity-study` | LLM fidelity study | irrelevant | — | — |
| 21 | [quantum-quake](https://github.com/Tsotchke-Corporation/quantum-quake) (fork) | Corp | C | 904094a | `mirrors\quantum-quake` | Quantum-inspired engine in a Quake runtime | irrelevant beyond its annealing pattern | Pattern covered by Moonlab's native annealer | — |
| 22 | [Quantum-RNG-API](https://github.com/Tsotchke-Corporation/Quantum-RNG-API) | Corp | JS | b02c703 | `mirrors\Quantum-RNG-API` | REST API for quantum_rng | irrelevant | — | — |
| 23 | [SolanaQuantumFlux](https://github.com/Tsotchke-Corporation/SolanaQuantumFlux) | Corp | TS | 7c951ef | `mirrors\SolanaQuantumFlux` | Solana randomness SDK | irrelevant | — | — |
| 24 | [pq-consensus-bandwidth](https://github.com/Tsotchke-Corporation/pq-consensus-bandwidth) | Corp | Go | 245c3be | `mirrors\pq-consensus-bandwidth` | PQ consensus measurements | irrelevant | — | — |
| 25 | [logo-lab](https://github.com/Tsotchke-Corporation/logo-lab) | Corp | JS | 19ff17f | `mirrors\logo-lab` | Visual identity lab | irrelevant | — | — |
| 26 | [OBLITERATUS](https://github.com/Tsotchke-Corporation/OBLITERATUS) (fork) | Corp | — | a5a1ffa | `mirrors\OBLITERATUS` | Refusal-geometry interpretability | irrelevant | — | — |
| 27 | [.github](https://github.com/Tsotchke-Corporation/.github) | Corp | — | ea3554d | `mirrors\.github` | Org profile | irrelevant | — | — |
| 28 | [mattneel/tuizr](https://github.com/mattneel/tuizr) | collaborator | Zig | dbb0159 | not mirrored | TUI renderer | irrelevant | — | — |
| 29 | [ubernaut/obliterate](https://github.com/ubernaut/obliterate) | collaborator | JS | 8e6565d | not mirrored | Game | irrelevant | — | — |
| 30 | [what-social-construct/homotopical-encrypt](https://github.com/what-social-construct/homotopical-encrypt) | collaborator | Lean | eac922d (pushed 2026-11-29 20:59 PT) | not mirrored | Lean cryptography | irrelevant to the math | Tooling pattern only; the atlas's Lean work already uses Mathlib and Lean 4 directly | — |

## 2. Experiments (exact commands; all outputs are real and in `tsotchke-lab/results/`)

Paths below are box paths: `E=/workspace/tsotchke/eshkol-bin/eshkol-v1.3.6-evolve-linux-x64-lite`, `X=/workspace/tsotchke/exp`. Eshkol entry points take arguments through environment variables because `main` with parameters is rejected. Quantum modules need `ESHKOL_PATH=/workspace/tsotchke/tsotchke_eshkol/lib`.

### 2.1 Round-2 Sherali–Adams: Eshkol replay of Neon's certificates (AX07, single implementation until now)

`SA2_CERT=$X/eshkol/N17.sexp $E/bin/eshkol-run -r $X/eshkol/verify_sa2.esk`

The `.sexp` files are a pure reserialization of Neon's JSON (`cert2sexp.py`). The verifier expands every product term by bitmask into multilinear monomials with exact rationals. It checks that the objective minus the certified combination has no monomial of degree above 3, and it absorbs the residual over [0,1] with y_T = 0 on APs. Neon's verifier uses a different expansion.

| N | terms | upper bound (exact) | per site | matches Neon's header |
|---:|---:|---|---:|---|
| 16 | — | 8000009/1000000 | 0.50000 | #t |
| 17 | 508 | 20715833/2500000 | 0.48743 | #t |
| 18 | 517 | 43538257/5000000 | 0.48373 | #t |
| 19 | 585 | 22829073/2500000 | 0.48061 | #t |
| 17, tampered | 508 | 8286533/1000000 | — | **#f** (refused) |

### 2.2 Rosette Wire receipts

`sbcl --script $X/rosette/sa2_receipt.lisp`

Handler: the Eshkol verifier. Registered verifier: Neon's Python verifier in a fresh process. A receipt passes only if both give the same exact numerator.
- Receipts pass for N=16..19 (`rosette/out/receipt_N*.json`).
- The mutant N=17 receipt is refused: Eshkol 82863333 against Python 82863332.

### 2.3 Round-2 SA: independent primal, fresh integer duals, U(N) < N/2 beyond 21

LP primal: `python sa_r2_lp.py N`. Formulation: y on subsets of size ≤ 4 with y = 0 on APs. Row families: atom, 2-AP-product and ap2 kinds 0..3. At N=16 there are 31,360 rows, which is Neon's 31,416 minus the 56 ap0 rows. HiGHS dual simplex.

| N | 7 | 10 | 12 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|
| LP value | 4 | 5.0740741 | 6.0837200 | 8 | 8 | 8.0000000 | 8.2863237 | 8.7076404 | 9.1316190 | 9.5855649 |

The LP values for 17..19 agree with Neon's certified bounds to within their rounding slack.

Duals: `python sa_r2_cert.py N...`, then `bash eshkol/check_grok_cert.sh N`.
- `sa_r2_cert.py` rounds the HiGHS duals to a common denominator 10⁷ and writes a Neon-format JSON certificate (`sa_round2_cert_grok_N*.json`).
- `check_grok_cert.sh` runs (1) the Eshkol exact verifier, (2) fills the header from Eshkol's numbers, and (3) runs Neon's `verify_sa_round2_certs.py --require-below-half` on the same file.
- Every row below passed both verifiers.

| N | SA rows | LP value (HiGHS) | active dual terms | certified upper bound (exact) | decimal | per site | < 1/2 | Eshkol | Neon verifier |
|---:|---:|---:|---:|---|---:|---:|---|---|---|
| 17 | 40256 | 8.2863237 | 500 | 2071583/250000 | 8.2863320 | 0.48743130 | yes | pass | pass |
| 20 | 77520 | 9.5855649 | 670 | 95855759/10000000 | 9.5855759 | 0.47927880 | yes | pass | pass |
| 21 | 94640 | 10.0402539 | 681 | 100402677/10000000 | 10.0402677 | 0.47810799 | yes | pass | pass |
| 22 | 113960 | 10.4806264 | 693 | 13100797/1250000 | 10.4806376 | 0.47639262 | yes | pass | pass |
| 23 | 136620 | 10.9452688 | 753 | 109452849/10000000 | 10.9452849 | 0.47588196 | yes | pass | pass |
| 24 | 161920 | 11.4089686 | 860 | 57044927/5000000 | 11.4089854 | 0.47537440 | yes | pass | pass |
| 25 | 191200 | 11.8697137 | 950 | 118697327/10000000 | 11.8697327 | 0.47478931 | yes | pass | pass |

Best per-site bound: N=25, **lim SA_R2(N)/N ≤ 118697327/250000000 < 0.47478931**. Decimals in this table are rounded upward, because they quote upper bounds; an earlier version rounded 0.4758819522 down to 0.47588195, which is the error Astra flagged as AGRD1.

**Closing 22..26.** Astra's SA_BLOCKS uses U(1) ≤ 1, U(3) ≤ 2 and U(a+b) ≤ U(a)+U(b) (restriction to disjoint blocks). With the new 22- and 23-site certificates, exact rational arithmetic gives:
- U(24) ≤ U(23)+U(1) = 119452849/10⁷ = 11.9452849 < 12
- U(25) ≤ U(22)+U(3) = 15600797/1250000 = 12.4806376 < 12.5
- U(26) ≤ U(23)+U(3) = 129452849/10⁷ = 12.9452849 < 13

Together with U(22), U(23) < N/2 here and Astra's 17..21 and N ≥ 27, **U(N) < N/2 for every N ≥ 17**. The threshold is exactly 17, since U(16) ≥ r₃(16) = 8 (every 3-AP-free set is a feasible integral point; the LP value is 8.0000000). This settles the RV03/RV04 gap for the pure linear round-two relaxation only. It says nothing new about r₃ itself.
Direct certificates for N = 26 did not finish in this round. They are not needed for the statement above and would only tighten those individual values.

**Consequences.**
- Subadditivity of SA_R2 with Fekete gives lim SA_R2(N)/N ≤ U(n)/n for every certified n. That lowers RV03's limit bound of **0.4792844** to the best per-site entry above.
- N=20 is also tighter than Astra's U(20) ≤ 9.585688.
- RV03/RV04 left U(22)..U(26) undecided: block covers on the nine earlier block lengths cannot settle them (RV04). The 22- and 23-site certificates are the extra block information RV04 asked for. See "Closing 22..26" above.
- Prior art: Dash (2001) gives LS+ ≥ N/2. That bound is a different hierarchy and does not conflict with these. A published round-2 SA value for H₃(N) was not found; this was not exhaustively checked.

### 2.4 Log-concavity tail of the independence polynomial (AX13, RV01): third implementation, extended past 75

`R3FILE=r3_table.txt ./apfree_count 100 N r3(N)-2` (C; branch and bound for r₃(1..100), then DFS counts of sizes ≥ t with a suffix bound).
- r₃(1..100) agrees with OEIS A003002 at every N (3 min 55 s).
- c_{r₃} agrees with A262347 at every N computed.
- Every coefficient agrees exactly with Neon's two C++ counters (`tail_logconcavity_58_66.csv`, `tail_logconcavity_omp_63_69.csv`; N=58..69) and with Astra's `validated.json` (N=58..60, 70..75). So every row 58..75 now has at least two implementations, and rows past 75 have one.
- The Eshkol counter (`TC_N=58 TC_TMIN=17 $E/bin/eshkol-run -r top_coeffs.esk`) reproduces N=58 = (34226, 187, 2) in 233 s, N=59 = (85112, 500, 4) in 362 s, N=63 = (33485, 162, 2) in 761 s and N=64 = (86719, 408, 4) in 1645 s; N=65 was still running when the loop was stopped. More rows are in `tsotchke-lab/results/eshkol_top_coeffs.out`.

Top-index test: c_{r−1}² ≥ c_r·c_{r−2}. "ratio" = c_{r−1}²/(c_r·c_{r−2}).

| N | r₃ | c_{r−2} | c_{r−1} | c_r | c_r = A262347 | ratio | top LC |
|---:|---:|---:|---:|---:|---|---:|---|
| 58 | 19 | 34226 | 187 | 2 | yes | 0.5109 | **FAIL** |
| 59 | 19 | 85112 | 500 | 4 | yes | 0.7343 | **FAIL** |
| 60 | 19 | 200848 | 1535 | 6 | yes | 1.9552 | PASS |
| 61 | 19 | 479538 | 4600 | 14 | yes | 3.1518 | PASS |
| 62 | 19 | 1076266 | 13024 | 48 | yes | 3.2834 | PASS |
| 63 | 20 | 33485 | 162 | 2 | yes | 0.3919 | **FAIL** |
| 64 | 20 | 86719 | 408 | 4 | yes | 0.4799 | **FAIL** |
| 65 | 20 | 205033 | 1096 | 8 | yes | 0.7323 | **FAIL** |
| 66 | 20 | 474641 | 3192 | 16 | yes | 1.3417 | PASS |
| 67 | 20 | 1160483 | 9938 | 28 | yes | 3.0395 | PASS |
| 68 | 20 | 2723107 | 31144 | 108 | yes | 3.2981 | PASS |
| 69 | 20 | 5841940 | 77972 | 319 | yes | 3.2623 | PASS |
| 70 | 20 | 12518830 | 206104 | 1046 | yes | 3.2440 | PASS |
| 71 | 21 | 499592 | 3122 | 4 | yes | 4.8774 | PASS |
| 72 | 21 | 1208154 | 9496 | 26 | yes | 2.8707 | PASS |
| 73 | 21 | 2943046 | 27077 | 82 | yes | 3.0380 | PASS |
| 74 | 22 | 79166 | 278 | 1 | yes | 0.9762 | **FAIL** |
| 75 | 22 | 210218 | 930 | 2 | yes | 2.0572 | PASS |
| 76 (new) | 22 | 616649 | 4270 | 13 | yes | 2.2744 | PASS |
| 77 (new) | 22 | 1547301 | 13846 | 63 | yes | 1.9667 | PASS |
| 78 (new) | 22 | 3606370 | 37832 | 188 | yes | 2.1110 | PASS |
| 79 (new) | 22 | 8831534 | 112578 | 635 | yes | 2.2599 | PASS |
| 80 (new) | 22 | 20544097 | 319372 | 2148 | yes | 2.3114 | PASS |
| 81 (new) | 22 | 43181667 | 737418 | 5196 | yes | 2.4236 | PASS |
| 82 (new) | 23 | 1878828 | 14856 | 10 | yes | 11.7467 | PASS |
| 84 (new) | 24 | 110811 | 416 | 1 | yes | 1.5617 | PASS |

My C counter covers 58..84 and the Eshkol counter re-counts the rows listed in `tsotchke-lab/results/eshkol_top_coeffs.out`.

- The top-index failures occur only just after r₃ steps up: 58, 59 (r₃ = 19), 63..65 (r₃ = 20) and 74 (r₃ = 22).
- There was no failure after the 71 step (r₃ = 21), and none at any computed N in 75..84. That includes the steps at 82 (r₃ = 23, ratio 11.75) and 84 (r₃ = 24, ratio 1.56, with a single maximum set).
- So "failure right after a step" is not a rule: three of the six steps from 58 to 84 (71, 82, 84) pass.
- N = 83 was still running in the background at the time of writing (`nohup`, log `tsotchke-lab/results/c_lc_a.out`).
- N = 74 fails narrowly: ratio 0.9762, with a single maximum set.
- Prior-art boundary: A051013 stops at N ≤ 80 and A262347 at N ≤ 140, so the c_r values are known. The c_{r−1} and c_{r−2} counts and the log-concavity verdicts are coefficient-level data the novelty checklist lists as not covered. Wider literature was not searched.

### 2.5 Saturation numbers s₃, s₄ (Neon, single implementation beyond Astra's s₄ ≤ 20)

`python sat_milp.py k n1 n2`: HiGHS MILP with z-linearized saturation constraints, a different method from Neon's Rust search.
- **s₃(n) for n = 1..49 and s₄(n) for n = 1..39** agree with Neon's values, every one solved to proven optimality.
- Larger n hit the time budget.
- The Eshkol checker (`SAT_FILE=sat_witnesses.sexp check_saturation.esk`) accepts all 109 of Neon's witnesses as 3-AP-free (or 4-AP-free) and maximal, for s₃ n = 1..65 and s₄ n = 1..44. It rejects all 3 negative controls.

### 2.6 Moonlab native quantum annealer

`B=/workspace/tsotchke/moonlab-build; gcc -O2 anneal_ap3.c -I/workspace/tsotchke/tsotchke_moonlab/src -L$B -Wl,-rpath,$B -lquantumsim -lm -o anneal_ap3; OMP_NUM_THREADS=2 ./anneal_ap3 N T steps`
- QUBO: Rosenberg reduction with one ancilla per 3-AP, λ=2, M=3.
- Sampling: 4096 samples, seed 142.
- The exact ground energy is −r₃(N) and the ground degeneracy equals A262347(N) at every size.

| N | qubits | degeneracy | success, T=10, 1000 steps | success, T=50, 2000 steps | uniform baseline |
|---:|---:|---:|---:|---:|---:|
| 5 | 9 | 1 | 0.2137 | 0.9343 | 0.00195 |
| 6 | 12 | 4 | 0.2756 | 0.7802 | 0.000977 |
| 7 | 16 | 10 | 0.3560 | 0.8846 | 0.000153 |
| 8 | 20 | 25 | 0.4795 | 0.9751 (320 s) | 2.38e-5 |

This validates the library and the encoding; it is not a method for r₃. The 25-qubit N=9 run was stopped for memory and CPU on the shared box. TSFIT1's annealing used a Python reimplementation; this is the first run of Moonlab's own binary on the problem.

### 2.7 QAOA in Eshkol's circuit simulator

`QAOA_N=N QAOA_GRID=16 $E/bin/eshkol-run -r qaoa_ap3.esk`
- Setup: p = 1, cubic cost with λ = 2, built from RZ, RZZ and a CNOT–RZ–CNOT ladder for the 3-body terms.
- At N = 6 it matches a numpy reference (`qaoa_ref.py`) to about 1e−15.

| N | r₃ | optimal sets | P(opt), uniform | best P(opt) on grid | best ⟨−cost⟩ |
|---:|---:|---:|---:|---:|---:|
| 6 | 4 | 4 | 0.0625 | 0.2777 | 2.369 |
| 8 | 4 | 25 | 0.0977 | 0.4173 | 2.589 |
| 10 | 5 | 24 | 0.0234 | 0.0930 | 2.673 |

It is slow (15 s at 10 qubits) and offers nothing at these sizes.

### 2.8 Positional games (NE24, single implementation)

`./apgame mb|ae k n first`: plain negamax with a transposition table, no threat heuristics.
- **48 of 48** values agree with Neon:
  - Avoider–Enforcer, k = 3, n = 1..16, both move orders;
  - Maker–Breaker, k = 4, n = 12..18, both orders, with the Breaker-first threshold at n = 17;
  - Maker–Breaker, k = 5, n = 19: Maker loses in both orders.
- k = 5 at n ≥ 20 was stopped (CPU and memory on the shared box) and was not replayed.

### 2.9 MC25 control: Heisenberg against same-order abelian groups

`python group_4ap.py`: exact HiGHS MILP over 4-sets {x, xg, xg², xg³} of distinct elements, with group tables written from scratch.

| Group | order | 4-AP supports | max 4-AP-free | density | solver |
|---|---:|---:|---:|---:|---|
| Z_4 | 4 | 1 | 3 | 3/4 = 0.7500 | optimal |
| H(Z_4) Heisenberg | 64 | 832 | 32 | 32/64 = 0.5000 | optimal |
| Z_4^3 | 64 | 448 | 36 | 36/64 = 0.5625 | optimal |
| Z_8^2 | 64 | 1632 | 28 | 28/64 = 0.4375 | optimal |
| Z_2^2xZ_16 | 64 | 1600 | 32 | 32/64 = 0.5000 | optimal |
| Z_64 | 64 | 1936 | 24 (lower bound only; time limit) | 24/64 = 0.3750 | time limit |
| Z_2xZ_4xZ_8 | 64 | 1216 | 32 | 32/64 = 0.5000 | optimal |
| H(Z_3) Heisenberg | 27 | 0 | 27 | 27/27 = 1.0000 | optimal |

- H(Z₄) has 832 supports, matching MCode's 1664 counted in both directions and Astra's `lab/astra_heisenberg`, whose 32 is proved with a matched Z₄³ control at 36.
- **New here:** another abelian group of the same order, Z₈², has a *smaller* maximum (28/64 = 0.4375) than H(Z₄) (32/64), and Z₂²×Z₁₆ ties it at 32.
- So "nilpotent is harder than abelian" does not hold at order 64 once more than one abelian group is checked. The Z₄³ contrast is real, but the ordering depends on which abelian group is the control.
- MC25's comparison with Z₄ (order 4) mixes group order with structure.

## 3. Gaps and what did not help

**Did not help, or cannot help at these sizes.**
- Moonlab annealing and Eshkol QAOA reproduce r₃ and A262347 on 9–20 qubits. They are validations of the libraries and of the QUBO/cubic encodings. They cannot reach the open sizes, and exact classical search is many orders of magnitude faster.
- Eshkol as a counter is about 40× slower than C on the same DFS (N=58: 233 s against 6 s). Its value here is exact rational arithmetic in a separate toolchain.
- PIMC, PINN, classical_rng, quantum_rng and the corporate products have no exact role in #142.
- tensorcore needs Apple Silicon and ulg needs a browser with WebGPU. Neither was run.

**Gaps left open.**
- r₃(212) ∈ {43, 44} (GA24, Ergezer) was not attempted. It is far beyond one shared box.
- Positional games with k = 5 at n ≥ 20 were not replayed; Neon's values there remain single-implementation.
- s₃ and s₄ beyond the proven MILP range above remain single-implementation for minimality. The MILP hit its 600 s per-n cap at s₃ n = 50 and s₄ n = 41 (incumbents 8 and 13, not proven), and I stopped it there. Every witness was checked for validity.
- The log-concavity tail stopped where the timeout or budget hit (see the table). The next r₃ steps are at N = 82 and 84.
- SA_R2 at N = 26 was still running as a direct certificate (background `nohup`, log `tsotchke-lab/results/sa_r2_cert_c.out`). U(26) < 13 is already proved by subadditivity, so it can only tighten the value.
- Z₆₄ hit the MILP time limit, so its 24 is a lower bound only.
- MC25 at m = 5 (Astra: between 42 and 49) and m = 7 were not attempted.
- No certificate here was formalized in Lean. Round 7 owns Lean CI.
- The 3 collaborator repos are not in the MSI mirror, and ulg's mirror is 4 days stale. `update-tsotchke-corpus.py` should be run.

**Shared-box incident.**
- At about 09:08 PT an out-of-memory kill on the shared box took down another agent's 11.4 GB Python job (pid 195094; most likely round 7's Lasserre-2 cvxpy run) while the load was about 15.
- Each of my jobs was under 0.5 GB, but my CPU load added to the pressure.
- After the kill I stopped the k = 5 game runs and the 25-qubit anneal, capped OpenMP at 2 threads and serialized the larger LPs.
- Round 7 should re-check whether that run needs restarting.

## 4. Reproduction

All code is in `tsotchke-lab/` (paths inside assume the box layout above).
- Build Eshkol: download the release, check its sha256, `apt install libllvm21 libblas-dev liblapack-dev` from apt.llvm.org (trixie).
- Build Moonlab: `cmake -DBUILD_TESTS=OFF -DBUILD_EXAMPLES=OFF -DBUILD_BENCHMARKS=OFF -DENABLE_VISUALIZATION=OFF -DWERROR=OFF -DENABLE_LTO=OFF` with `liblapacke-dev libssl-dev libomp-dev`.
- Build Rosette: `apt install sbcl`, with ASDF pointed at the clone.
- Python: scipy ≥ 1.11 (HiGHS) and numpy.
