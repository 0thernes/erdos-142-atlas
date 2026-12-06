# v0.21.0 Multi-Language Frontier Verification & Exotic Stack Lab (`lab/v021_frontier_chain/`)

Clean-room multi-language verification and native hardware/exotic-stack instrumentation backing
our six new zero-Mathlib Lean 4.35.0 modules (`LasserreAllLevelBarrier`, `Lasserre2Sharp10`,
`RookFolnerTower`, `Z4SurplusCollapse`, `SabatiniNilpotentBridge`, `CyclicSaturationSqrt`).

## Verified Components & Receipts

| Component | Toolchain / Flags | Receipt | Key Verified Result |
|---|---|---|---|
| [`verify_v021_rust.rs`](verify_v021_rust.rs) | Safe Rust (`#![forbid(unsafe_code)]`, `rustc --edition=2021 -O -D warnings`) | [`rust_receipt.txt`](rust_receipt.txt) | Links 1–4 exact `i128`/`u128`, `128/128` maximal tamper on `Z_4^4`, `Heis(3)` Baer iso, `Twist2` `H_0` obstruction, Csajbók–Nagy `m = 81..1000` |
| [`verify_v021_zig.zig`](verify_v021_zig.zig) | Zig 0.17 (`zig build-exe -OReleaseSafe`) | [`zig_receipt.txt`](zig_receipt.txt) | `L_t(2..12)`, 5-tier SA tower, 65,536-mask `F_2^4` sumset gap (`|A| ∈ {5..8} → max_av = 8`), `Z_4^4` `128`-witness, `m = 81..500` |
| [`z4pow4_bmi2_asm.cpp`](z4pow4_bmi2_asm.cpp) | C++20 + x86-64 inline ASM (`popcntl`, `rdseed`, `-Wall -Wextra -Werror`) | [`cpp20_asm_receipt.txt`](cpp20_asm_receipt.txt) | Hardware `RDSEED=TRUE`, `128/128` maximal tamper, `1,000,000` full `Z_4^4` checks in `~180 ms` |
| [`eshkol_v021_ad.esk`](eshkol_v021_ad.esk) | Compiled Eshkol v1.3.6-evolve (`eshkol-run.exe` → native LLVM) | [`eshkol_v021_receipt.txt`](eshkol_v021_receipt.txt) | Exact forward/higher-order AD on `α*(t)`, `SA_2(H_k)`, `Z_4^n` collapse, ZeHua Lu (`arXiv:2611.30110v1`) cap-set gap `0.192798`, saturation dichotomy |
| [`moonlab_qgtl_sabatini_qrng.c`](moonlab_qgtl_sabatini_qrng.c) | ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror`) + Moonlab `libquantumsim.dll` + `tsotchke/quantum_rng` + Intel `RDSEED` | [`moonlab_qgtl_sabatini_qrng_receipt.txt`](moonlab_qgtl_sabatini_qrng_receipt.txt) | 16-qubit Moonlab bipartite entropy (`max_err <= 1.388e-17`) separating order-16 non-abelian class-2 groups + pre-registered 4-arm RCT (`200` trials) on `(ℤ/4ℤ)^4` |
| [`verify_v021_exact.py`](verify_v021_exact.py) | Python 3.12 (`fractions`, HiGHS MILP, PySAT `Cadical195`, SciPy B28–B32 stats) | [`v021_exact_summary.json`](v021_exact_summary.json) | Exact Pareto-MILP `α_4((ℤ/4ℤ)^4) = 128` (`Case 1 = 120`, `Case 2 = 128`), CaDiCaL `Z_4^5` `512`-hyperplane `UNSAT`, Kruskal–Wallis / Holm–Bonferroni / Cliff's δ RCT audit |

## Evidential Boundaries
- All mathematical proofs rest on our 6-kernel Lean 4.35.0 modules (zero Mathlib, zero `sorry`, zero `native_decide`).
- The 4-arm RNG RCT (`QRNG` vs `RDSEED` vs `MOONLAB_BORN` vs `SPLITMIX64`) on `(ℤ/4ℤ)^4` is an honest empirical baseline confirming stochastic null equivalence across entropy sources, while our algebraic palindromic lift achieves the exact optimum `128` (`+12` above the best stochastic search trial `116`).
- Zero compiled binaries are stored in this directory (Build Standard `A24`).
