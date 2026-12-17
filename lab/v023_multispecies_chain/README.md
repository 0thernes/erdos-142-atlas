# Five-Link Unified Frontier Chain Multi-Language Verification Suite (`lab/v023_multispecies_chain/`)

Clean-room, 8-language independent verification suite and verbatim execution receipts for the Erdős #142 Atlas `v0.23.0` (Edition 11.0) Five-Link Unified Frontier Chain:

- **Link 1 (`MultiSpeciesCertData.lean`, `MultiSpeciesReducibleTower.lean` — RECORD (ATLAS CLAIM)):** Decoupled 3-species slope-tilted reducible tower $(B_d, G_d, F_d)$ with affine slope triples $(\alpha_B, \beta_B) = (23/16, 1/8)$, $(\alpha_G, \beta_G) = (7/5, 27/200)$, and $(\alpha_F, \beta_F) = (6/5, 27/200)$ ($K = 120$, `2,106` exact quadratic Bernstein subcells: `748 + 704 + 654`), proving the continuous spectral enclosure $0.559472 \le r_\infty \le 0.559714$ across all rationals $w \in [0, 3/4)$ — strictly beating BOTH Elsholtz & Roth (Nov 30, 2026, `arXiv:2611.40206v1`, $\le 0.55515$, $> 1.00778^d$ per dimension) AND `v0.22.0` single-species ($\le 0.559431$). Establishes new Behrend constants **$C < 2.58900$** (base-2, exact $2.588995$) and **$C' < 2.15549$** (natural-log, exact $2.155480$, first below $2.15550$ in this atlas; conditional on the unformalized transfer, unrefereed) for $r_3(N)$ and $c = 0.559472$ for $r_3((\mathbb{Z}/m\mathbb{Z})^n)$, keeping the $\sqrt{\log N}$ exponent unchanged.
- **Link 2 (`SubKrawtchoukCapAndH3Loc.lean`, `SubKrawtchoukUniversalLoc.lean`, `SubKrawtchoukH4Loc.lean` — Sub-Krawtchouk Full-Localizing Lasserre Chain crossing below $k = 2t$ down to $k = t + 1$):**
  - Exact zero-residual 5-term SoS $L_2^{\mathrm{loc}+}(\mathrm{Cap}(\mathbb{F}_3^n)) \ge 3^{n-1}$ ($\forall n$) and $L_2^{\mathrm{loc}+}(H_3(N)) \ge N/10$ ($\forall N$).
  - Universal all-order sub-Krawtchouk full-localizing barrier $L_t^{\mathrm{loc}+}(E) \ge N / \mathrm{universalLocDenom}(t, k, \Delta_2)$ for EVERY $t \ge 2$, $k \ge t + 2$, and bounded-pair-codegree hypergraph $E$ (specializing to $L_3^{\mathrm{loc}+}(H_5)$, $L_4^{\mathrm{loc}+}(H_6)$, $L_5^{\mathrm{loc}+}(H_7)$).
  - Critical-diagonal Degree-6 barrier $L_3^{\mathrm{loc}+}(H_4(N)) \ge N / 17$ for EVERY $N \in \mathbb{N}$ (reusing `Lasserre3H4Final.muL3H4` with zero denominator loss, verifying BOTH $M_3(\mu) \succeq 0$ AND all Order-2 4-AP localizing matrices $M_2((3 - \sum_{u \in e} x_u)\mu) \succeq 0$).
- **Link 3 (`mb_k5_dfpn_v023.cpp` — Breaker-First 5-AP Maker–Breaker atlas record (unrefereed)):** Exact Pawlewicz–Lew $1+\varepsilon$ depth-first proof-number (`df-pn`) solver (passing all 8/8 exact $k \in \{3, 4\}$ MF/BF self-checks) achieving $>200\times$–$2{,}300\times$ node reductions over negamax alpha-beta, refuting all **17/17** symmetry-inequivalent Breaker openings at $N = 34$ BF (hardest opening `mv = 13` in `17,434,890` nodes / `35.76s` at `tt = 2^26`, `mv = 15` in `6,036,051` nodes / `9.95s`) and tightening the world threshold to **$31 \le M_{\mathrm{BF}}(5) \le 34$** (plus `14/17` openings closed Maker at $N = 33$ and `13/16` at $N = 32$).
- **Link 4 (`FrontierV023Cert.lean`, `k9_k8_cutoff_v023.cpp`, `periodic_witness_finder.cpp` — World-First Prime-Square $k = 9$ Cutoff Ladder & Exact Composite $\beta_8(10) = 43/56$ Closure):**
  - Universal prime-square collapse law (`prime_square_period_fails_at_p`): for every $p \ge 2$, the naive period-$p^2$ word fails at step $d = p$.
  - Unconditional Lean-kernel $\beta_9(1) = \beta_9(2) = 8/9$ (`first_ap = 3`) and unconditional zero-gap $\beta_9(3) = \dots = \beta_9(6) = 6/7$ via a 146-state Bellman–Ford potential (`cert146K9D3`, skipping $7/8$ completely; naive period-8 $7/8$ refuted at step 2).
  - Exact 4-language bit-exact $\beta_9(7) = \beta_9(8) = 22/27$ ($P = 27 = 3^3$, `first_ap = 9`, `335,020` / `353,061` states, `353,059` / `364,327` edges) and sharp brackets $\beta_9(9) \in [29/37, 39/49]$ (`21,670,645` states, `21,965,928` edges), $\beta_9(10\text{--}11) \in [7/9, 39/49]$, $\beta_9(12) \in [10/13, 39/49]$.
  - **Exact closure of `v0.22.0`'s open cutoff $\beta_8(10) = 43/56$** ($P = 56$, `mask = 0xf7eef7bd7cddf9`, `first_ap = 11`, `7,630,466` states, `7,649,231` bit-exact verified edges across C++20/BMI2 and Safe Rust).

## Verification Matrix & Verbatim Receipts (8 Languages)

| Track / Language | Source File(s) | Links Verified | Verbatim Receipt |
|---|---|---|---|
| **Lean 4.35.0 (6 Independent Kernels)** | `lean/MultiSpeciesReducibleTower.lean`, `lean/SubKrawtchouk*.lean`, `lean/FrontierV023Cert.lean`, `lean/VerifyV023UnifiedAxioms.lean`, [`run_six_kernels_v023.py`](run_six_kernels_v023.py) | All 53 audited theorems + standalone zero-import `lean/palomar_multispecies_chain/` + live negative tamper exit 1 | [`receipts/six_kernel_v023_receipt.txt`](receipts/six_kernel_v023_receipt.txt), [`receipts/six_kernel_v023_summary.json`](receipts/six_kernel_v023_summary.json) |
| **Safe Rust (`#![forbid(unsafe_code)]`)** | [`verify_v023_rust.rs`](verify_v023_rust.rs) | Links 1, 2, 4: all `2,106` exact `i128` Bernstein subcells, `Cap(F_3^2)` 12/12 + `H_3(10)` 20/20 + `H_4(10)` 12/12 full 56×56 Degree-6 floating-point Cholesky checks, **`8,366,801` bit-exact edges** (`k=9` + `k=8 D=10`) + 8 tampers | [`receipts/rust_v023_receipt.txt`](receipts/rust_v023_receipt.txt) |
| **Zig 0.17.1 (`-OReleaseSafe`)** | [`verify_v023_zig.zig`](verify_v023_zig.zig) | Links 1, 2, 4: all `2,106/2,106` subcells, `Cap(F_3^2)` & `H_4(10)` 56×56 Cholesky PSD, bit-exact `k=9 D=1,2,3,7,8` | [`receipts/zig_v023_receipt.txt`](receipts/zig_v023_receipt.txt) |
| **ISO C11 (`-Werror`) + x86-64 NASM ASM** | [`v023_asm_kernel.asm`](v023_asm_kernel.asm), [`verify_v023_c11_asm.c`](verify_v023_c11_asm.c) | Links 1, 2, 4: hand-written Win64 NASM kernels (`asm_check_kap_modP`, `asm_k9_step_gap`), Cholesky PSD, bit-exact `k=9 D=1,2,3,7,8` (`717,570` edges) + tampers | [`receipts/c11_nasm_v023_receipt.txt`](receipts/c11_nasm_v023_receipt.txt) |
| **C++20 / OpenMP / BMI2** | [`mb_k5_dfpn_v023.cpp`](mb_k5_dfpn_v023.cpp), [`k9_k8_cutoff_v023.cpp`](k9_k8_cutoff_v023.cpp), [`periodic_witness_finder.cpp`](periodic_witness_finder.cpp) | Link 3 (`M_BF(5) <= 34` 17/17 closure via `1+ε` df-pn + `N=33,32` sweep) & Link 4 (`k=8 D=10 43/56`, `k=9 D=1..9`, `21.97M` edges at `D=9`) | [`receipts/mbf5_v023_tt26_closure_receipt.txt`](receipts/mbf5_v023_tt26_closure_receipt.txt), [`receipts/mbf5_exact_sweep_34_33_32_31_receipt.txt`](receipts/mbf5_exact_sweep_34_33_32_31_receipt.txt), [`receipts/k9_k8_exact_ladder_v023_receipt.txt`](receipts/k9_k8_exact_ladder_v023_receipt.txt), [`receipts/k9_d9_upper_39_49_receipt.txt`](receipts/k9_d9_upper_39_49_receipt.txt) |
| **Compiled Eshkol v1.3.6-evolve (LLVM AOT AD)** | [`eshkol_v023_multispecies_ad.esk`](eshkol_v023_multispecies_ad.esk) | Exact higher-order AD sensitivity of Link 1 (`dC'/dr = -3.316940`, crossover scales), Link 2 (`H_4` W2 margin at `q=17`), Link 4 (`k=9` defect elasticity) | [`receipts/eshkol_v023_ad_receipt.txt`](receipts/eshkol_v023_ad_receipt.txt) |
| **Moonlab (`libquantumsim.dll`) + QGTL + `quantum_rng`** *(quarantined)* | [`moonlab_qgtl_qrng_v023_rct.c`](moonlab_qgtl_qrng_v023_rct.c) | Exact statevector purity/Rényi-2 on `Cap(F_3^2)`, `H_3(16)`, `H_4(16)`, `H_5(16)` (`max_diag_err <= 5.551e-17`) + pre-registered 80v80 honest null RCT on `Z/27Z` (`22.000 vs 22.000`) | [`receipts/moonlab_qgtl_qrng_v023_receipt.txt`](receipts/moonlab_qgtl_qrng_v023_receipt.txt) |

> **Epistemic Hygiene Note:** The Moonlab / QGTL / `tsotchke/quantum_rng` bridge is strictly quarantined in `lab/v023_multispecies_chain/` (and `lab/tsotchke_quantum_bridges/`). Pure-math Paper 15 (`papers/journal/paper15-multispecies-towers-and-subkrawtchouk-sos/`) contains zero quantum/QRNG claims.

## Replay the Rust verifier

Run these commands in a POSIX shell at the Atlas root with `rustc` on the search path. The executable and tests go to a temporary directory. The example deliberately runs the verifier outside the checkout.

```sh
set -eu
root=$(pwd -P)
src="$root/lab/v023_multispecies_chain/verify_v023_rust.rs"
out=$(mktemp -d)
rustc --test -D warnings "$src" -o "$out/tests"
"$out/tests"
rustc -O -D warnings "$src" -o "$out/verify"
(cd "$out" && ./verify --repo-root "$root")
```

An explicit `--repo-root PATH` selects exactly `PATH/lean/MultiSpeciesCertData.lean`. With no arguments the verifier searches the working directory and its ancestors for the nearest copy. If discovery fails, an argument is invalid or the selected file cannot be read, it exits with status 2 before starting the checks.

Compare the output with the [saved Rust receipt](receipts/rust_v023_receipt.txt), allowing for elapsed time. The last line must contain `RUST_V023_MULTISPECIES_ALL_PASS` and `total_bit_exact_edges=8366801`. The Bernstein subcell and edge checks use integer arithmetic. Link 2 uses floating-point Cholesky checks with tolerances. The Rust program reads the certificate arrays directly and does not invoke Lean.
