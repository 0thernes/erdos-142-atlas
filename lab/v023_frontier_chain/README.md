# `lab/v023_frontier_chain/` — 6-Toolchain Native Verification & 6-Kernel Lean Audit Suite

Author: Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
License: Apache-2.0

Independent multi-language verification and 6-independent-kernel Lean 4.35.0 audit suite for the four interlocked frontier results documented in Paper 20 (`papers/journal/paper20-degree6-capset-phase-and-exact-frontiers/`):

1. **Unconditional Non-Symmetric Degree-6 Cap-Set Phase Transition on $\mathbb{F}_3^n$ ($\forall n \ge 4$):**
   `lean/Lasserre3CapSetData.lean` + `lean/Lasserre3CapSetPhase.lean` paired with `lean/Lasserre2LocSubBoundary.lean` and `lean/Lasserre3LocH4.lean`.
   - Verified across 6/6 independent Lean 4.35.0 kernels (`VerifyCapSetPhaseAxioms.lean`: 47/47 headline theorems strictly within `[propext, Classical.choice, Quot.sound]`), standalone zero-import Palomar package `lean/palomar_capset_degree6/`, AND 4 independent native implementations (Safe Rust, Zig 0.17.1, ISO C11 + x86-64 NASM, compiled Eshkol AD).
2. **Exact Closure of Maker–Breaker 5-AP Threshold $M_{\mathrm{BF}}(5) = 32$ (Open Problem Q14):**
   - `mb_k5_nuclear_dfpn.cpp`: $(1 + 1/4)$ `df-pn` discovery engine (8/8 exact $k = 3, 4$ self-checks).
   - `mb_k5_strict_audit.cpp` (C++20/OpenMP/BMI2) & `verify_v023_phase_rust.rs` (Safe Rust `#![forbid(unsafe_code)]`): **dual-language strict ZERO-`dom`, ZERO-`vcf`, ZERO-`effMask`, self-asserting Hales–Jewett Disjoint-Pair** auditors independently verifying ALL 15/15 symmetric Maker replies to Breaker center opening `mv = 15` on $[31]$ are Breaker wins AND ALL 16/16 symmetric Breaker openings on $[32]$ are Maker wins (`receipts/mbf5_eq_32_strict_audit_receipt.txt` + `receipts/rust_all4_verified_receipt.txt`).
3. **Exact Closures of $\beta_7(8) = 31/42$ (48/48 `k = 7`) and $\beta_9(9) = 50/63$:**
   - Lower bounds: machine-checked in Lean 4.35.0 (`CompositeCutoffLaws.beta_7_lower_D8_31_42` period 84, `62/84 = 31/42`; `CompositeCutoffLaws.beta_9_lower_D9_50_63` period 63, `50/63`, choice-free `[propext, Quot.sound]`).
   - Matching upper bounds: **triple-language bit-exact Myhill–Nerode dead-bit-pruned automaton + independent edge audit** across C++20 (`cutoff_myhill_nerode.cpp`), Safe Rust (`verify_v023_phase_rust.rs`), and Zig 0.17.1 (`verify_v023_phase_zig.zig`):
     - $\beta_7(8) \le 31/42$: `19,163,421` states, `30,809,329` verified edges, `max_surplus = 241`.
     - $\beta_9(9) \le 50/63$: `15,042,903` states, `24,339,451` verified edges, `max_surplus = 300`.
4. **Universal Composite & Even-$k$ Bounded-Difference Cutoff Laws:**
   `lean/CompositeCutoffLaws.lean` (`beta_k_exact_below_lpf`, `even_step2_parity_block_upper`, `beta_even_half_split_exact`, `beta_prime_plus_one_exact`, plus 13 exact ladders).

## Quarantined Exploratory Quantum Diagnostic (`moonlab_qgtl_v023_phase.c`)

Strictly isolated inside `lab/v023_frontier_chain/` (never cited or mentioned in pure-math Paper 20). Links Tsotchke Moonlab (`libquantumsim.dll`) + QGTL Fubini–Study susceptibility on $H_3(\mathbb{F}_3^2)$ ($9$ qubits, $\alpha = 4$, `deg = 54`) and $H_4(14)$ ($14$ qubits, $\alpha = 9$, `deg = 30`), plus a pre-registered `tsotchke/quantum_rng` vs. SplitMix64 RCT on 5-AP-free greedy exploration in $[32]$ reporting an **honest null result** (`QRNG mean = 20.080 ± 0.997, best = 22` vs. `PRNG mean = 20.050 ± 0.973, best = 22`).

## Reproducibility

```powershell
python -B lab/v023_frontier_chain/run_all_verifiers.py
python -B lab/v023_frontier_chain/run_six_kernels_phase.py
```

All binaries are compiled inside a temporary directory and removed on exit; zero compiled binaries remain in the repository.
