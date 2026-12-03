# Algorithms, Data Structures, Proof Encodings & Complexity Reference (`v0.19.10`, Edition 7.10)

**Purpose.** Technical specification of every computational algorithm, bit-level data structure, SAT/LRAT proof encoding, convex-relaxation duality architecture, and verification complexity bound across all six implementation languages in `0thernes/erdos-142-atlas` (Lean 4.35.0, x86-64 BMI2-SHLD ASM, ISO C++20, `#![forbid(unsafe_code)]` Safe Rust, Zig 0.17 `ReleaseSafe`, Go, and Python 3.12 stdlib). For high-level mathematical method limits (Roth, Kelley–Meka, Raghavan, LSS), see [`docs/methods.md`](methods.md).

---

## 1. Bounded-Difference Automaton & Lossless Compression (`β_k(D)`)

### 1.1 Uncompressed State-Space Identity
For progression length $k$ and maximum forbidden step $D$, any admissible 0/1 word over $\{1,\dots,n\}$ depends only on the suffix of length $(k-1)D$ (for $k=3$, length $2D$). The exact number of valid history states satisfies the verified **State-Space Identity**:
$$\lvert\mathrm{States}(\beta_3(D))\rvert = I_3(2D)$$
confirmed across $19/19$ exact matches ($D = 1,\dots,19$; $I_3(38) = 14{,}273{,}328$, $I_3(52) = 1{,}278{,}115{,}032$). Consequently, naive state-graph dynamic programming scales exponentially with the 3-AP independence polynomial $I_3(2D)$, hitting memory walls around $D = 19$ (`lab/out/beta3_D19.json` `MemoryError`).

### 1.2 Strict-Prefix Potential Reduction & Lossless `(recent, blocked)` Compression
To reach $D = 84$ ($k=3$), $D = 34$ ($k=4$), $D = 26$ ($k=5$), and $D = 11$ ($k=6$), the atlas uses two kernel-proved reductions:
1. **Strict-Prefix Potential Reduction (`lean/StrictPrefixReduction.lean`):** To certify $q f_{k,D}(n) \le p n + M$, assign bit score $w(1) = q - p > 0$ and $w(0) = -p < 0$. Any word exceeding surplus $M$ contains a minimal positive-prefix subword whose every nonempty prefix has strictly positive score, pruning all non-positive prefix trajectories while preserving soundness.
2. **Lossless Window Compression (`lean/GeneralCompression.lean`, `compressed_potential_sound_all_k`):** Instead of tracking the full $(k-1)D$-bit history, track only `(recent, blocked)` over a $(k-2)D$-bit active window:
   - `recent`: bitmask of occupied positions within the last $(k-2)D$ steps;
   - `blocked`: bitmask of future positions within horizon $D$ already forbidden by an earlier $(k-1)$-term progression;
   - Transition on bit $b \in \{0, 1\}$ updates both masks in $O(1)$ hardware instructions using 64-bit / 128-bit bitshifts (`shld` / BMI2 in x86-64 ASM and Zig/Rust `u128`).
3. **Checkpoint-Compressed Induction (`Cutoff52Plateau`, `Cutoff65Plateau`, `Cutoff69Plateau`, `Cutoff27Plateau`, `Cutoff5_25`):**
   - Branch-and-bound DFS with memoized checkpoint tables verifies all legal transitions without storing the full $I_3(2D)$ graph.
   - **Verified scale:** $k=3, D=39\text{--}51$ ($11{,}503{,}082$ edges), $k=3, D=52\text{--}84$ (tri-verified ASM/C++20, Safe Rust, Zig `ReleaseSafe`), $k=4, D=27\text{--}34$ ($12{,}892$ checkpoints, $2{,}364{,}977{,}034$ raw 81-bit visits, dual Rust+Go + Lean `ReplayBlocks27.lean`), $k=5, D=25\text{--}26$ ($179{,}812{,}211$ visits, $0$ checkpoints, bit-exact Rust/Go match), $k=6, D=7\text{--}10$ ($127{,}664{,}576$ edges across 4 languages: ASM, C++20, Safe Rust, Zig).

---

## 2. SAT Encodings, Symmetry Breaking & Certified UNSAT Pipelines

| Component | Data structure / encoding | Complexity & size | Independent verifier / trust base |
|---|---|---|---|
| Progression avoidance CNF | For each $k$-AP $\{a, a+d, \dots, a+(k-1)d\} \subseteq [N]$ (or finite group $G$), one negative clause $(\neg x_a \lor \dots \lor \neg x_{a+(k-1)d})$. | $O(N^2 / k)$ clauses for intervals; $O(\lvert G\rvert^2)$ for finite groups. | Equivalence proved in Lean (`Erdos142Sat.satisfies_rows_iff_apFree`, `LeanLRAT.interval_ap_cnf_sound`). |
| Cardinality at-least-$m$ encoding (Sinz) | Sequential counter network `s[i][j]` enforcing $\sum_{i=1}^N x_i \ge m$ via $3 N m$ clauses. | $O(N m)$ variables and clauses; unit-propagation arc-consistent. | Proved in Lean (`G2SequentialCounter.g2_model_iff`, `LeanLRAT.sinz_at_least_sound`). |
| Binary-Totalizer cardinality encoding (Order-64 Staircase) | Balanced binary merge tree of unary counters for $\sum x_i \ge m$ on 64-element groups, drastically reducing LRAT proof length vs Sinz. | $O(N \log N)$ auxiliary variables, $O(N m)$ clauses; certified `112,319` LRAT steps across 23 `< 1 MiB` Lean shards (`Order64H4LRAT`, `Order64Twist2LRAT`). | Verified inside zero-Mathlib Lean 4.35.0 (`Staircase64SplitEngine`) across 5 independent kernels. |
| Orbit symmetry breaking | Automorphism-group lexicographic orbit splitting ($\mathrm{Aut}(G)$ cosets on $\mathbb{Z}_{64}$, $\mathbb{Z}_8^2$, order-32 non-abelian groups). | Splits intractable monolithic UNSAT into `345` pure-RUP LRAT subproblems (`464,086` clause additions, `0` RAT steps). | Replayed by CaDiCaL 2.1.2 → `drat-trim -L` → `cake_lpr` (HOL4-verified) & Lean 4.35.0 (`Order64N8Engine`, `Order64_Z8xZ8_LRAT`). |
| In-kernel Lean LRAT verification | $O(1)$ bitmask/array clause-database evaluator checking Reverse Unit Propagation (RUP) hint chains without `native_decide`. | Linear $O(\sum \lvert\text{hints}\rvert)$ kernel reduction steps; zero compiler trust (`[propext, Quot.sound]`). | Two independent implementations (`lean/LratSoundness.lean`, `lean/LeanLRAT.lean`) + negative tamper controls. |

---

## 3. Convex Relaxation Hierarchies: Zero-Float LP & SoS Certification

1. **Exact Rational 2D Multiplicative Følner Grids (`SA2ExactLimit`, `SA2ExactSixThirteenths`):**
   - Embeds scale-invariant affine templates on finite multiplicative Følner grids $\{2^a 3^b\}$ and $\{2^a 9^b\}$ with exact integer/rational dual multipliers.
   - **Complexity:** $O(1)$ finite template verification inside Lean yields an unconditional $\forall N$, $N \to \infty$ asymptotic bound with zero floating-point rounding error, closing P5 Q6 at exact $\lim U_{\mathrm{full}}(N)/N = 6/13$.
2. **Rook-Placement Sherali–Adams Transpose Duality (`RookFolnerSA`):**
   - Models feasible round-$r$ moment assignments on $H_k(N)$ via non-attacking rook counts $B(m, n)$ and $R(k, r)$ on affine grid orbits.
   - Yields closed-form rational limits $\mathrm{SA}_2(H_4)/N \to 21/34$, $\mathrm{SA}_2(H_5)/N \to 52/73$, and strict $\mathrm{SA}_3(H_3)/N \in [8/21, 8/19] < 6/13$ in $O(1)$ kernel arithmetic.
3. **$\mathrm{AGL}(1, \mathbb{F}_p)$-Invariant Degree-6 SoS / Lasserre-3 Certification (`Lasserre3CyclicSOS`, `lab/lasserre3_agl/`):**
   - Exploits the affine symmetry group $\mathrm{AGL}(1, \mathbb{F}_p)$ of order $p(p-1)$ to block-diagonalize the order-3 moment matrix.
   - **Zero-float certificate:** Converts floating-point Clarabel/SCS SDP duals into an exact integer $92 \times 92$ Cholesky factorization $Q = L D^{-1} L^\top$ (verified via exact integer multiplication in Lean) plus a Gershgorin diagonally-dominant primal PSD certificate proving $4 \le L_3^+(\mathbb{Z}_{13}) \le 40001/10000 < 40859/10000 \le L_2^+(\mathbb{Z}_{13})$, and Safe Rust `i128` verification to $p \in \{11, 13, 23, 29\}$.
4. **Biased-Fourier Order-2 Lasserre Barrier (`lab/neon_spectral_sos/`):**
   - Constructs an explicit integer-scaled pseudodistribution $\mu$ on $H_3(N)$ via degree-2 Fourier-biased moments; PSD-ness reduces algebraically to sum-of-squares over integer linear forms, establishing $L_2(H_3(N)) \ge N^{2/3}/2$ for all $N \ge 1000$ in closed form.

---

## 4. Positional Games & Exact Independence Polynomial Counting

1. **Maker–Breaker & Avoider–Enforcer Retrograde DAGs (`MakerBreaker4AP`, `MakerBreaker5APFinal`, `AvoiderEnforcerOscillation`):**
   - **Bitboard state representation:** Disjoint player bitmasks `(maker_mask, breaker_mask)` packed into `u64` words; $k$-AP completion tested in $O(1)$ via precomputed line masks.
   - **Canonical DAG compression (`STree8`):** Deduplicates winning strategy trees into 8-way balanced tries plus inline 2-move fork certificates (`10,202` internal nodes + `52,285` inline forks for $M_{\mathrm{MF}}(5) = 28$; `31,729`-node strategy DAG for $N = 16$ AF 4-AP Avoider–Enforcer) and terminates open branches via the kernel-proved Erdős–Selfridge potential criterion (`ErdosSelfridgeKAP`).
2. **Exact Bitmask DP & Top-Coefficient Log-Concavity (`MaxCardBitFast48`, `GrokMaxCardBitFast49`, `lab/logconcavity_zig/`):**
   - **Lean `MaxCardBitFast*`:** Meet-in-the-middle / prefix-suffix branch-and-bound inside Lean 4.35.0 using native GMP `Nat` bitmasks (zero `native_decide`) certifying all `140` default-CI exact values ($r_3(0\text{--}49)$, $r_4(0\text{--}30)$, $r_5(0\text{--}28)$, $r_6(0\text{--}29)$).
   - **Top-tail log-concavity (`N = 1..104`):** Exact integer bitboard DFS enumerating all maximal and near-maximal 3-AP-free sets (`T(N, r_3)`, `T(N, r_3-1)`, `T(N, r_3-2)`), triple-verified across ISO C++20/BMI2, `#![forbid(unsafe_code)]` Safe Rust, and Zig 0.17 `ReleaseSafe`, confirming `N = 87..100` (`OI24` closed) and the `N = 104` failure ($268^2 < 76{,}618 \cdot 1$, $\rho = 0.937430$).

---

## 5. Multi-Language Trust Matrix & Negative Controls

Every computational claim in the atlas must clear at least one independent cross-verification barrier before promotion to `computer-assisted` or `proof-checked`:

| Language / tool | Primary role in atlas | Hardening / safety rule |
|---|---|---|
| **Lean 4.35.0** (zero-Mathlib) | Formal theorems, LRAT & rational SoS/SA/game replay | `autoImplicit = false`, `-DwarningAsError=true`, `0` sorry/axiom/admit/`native_decide`, 5/6-kernel audit |
| **Lean 4.33.1 + Mathlib** | Real-analysis theorems (Prop. 5.15, Thm 5.3, Thm 5.17, `GrokConstants`) | Pinned `lake-manifest.json`, `TamperMustFail.lean` CI rejection |
| **Safe Rust** (`#![forbid(unsafe_code)]`) | Independent DP, `i128` SoS duals, saturation, game & log-concavity verifiers | Zero `unsafe` blocks, checked integer overflow, differential CLI parity |
| **Zig 0.17** (`ReleaseSafe`) | Independent bit-compressed DP (`D=84`, `k=6`), 51-group order-32 census, $s_4(1\text{--}46)$ | Safety-checked arithmetic in `ReleaseSafe`, bit-exact edge/state counts |
| **ISO C++20 / x86-64 BMI2 ASM** | High-throughput OpenMP search, strategy DAG generation, $N=104$ crystal search | Never trusted alone; every upper certificate independently replayed in Rust/Zig/Go/Lean |
| **Go / Python 3.12 stdlib** | Clean-room differential verifiers (`lab/sat/`, `verify_sa_round2_certs.py`, `gen_tables.py`) | Zero external runtime dependencies for verifiers; exact `fractions.Fraction` / arbitrary-precision `int` |
