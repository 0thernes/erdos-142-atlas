# Four-Language Bit-Exact Bounded-Difference Cutoff Closures (`β_6(7) = 28/41`, `β_6(8) = 277/412`, `β_5(25) ≤ 11/18`)

**Status:** Exact closures `β_6(7) = 28/41` and `β_6(8) = 277/412` verified **bit-for-bit identically across four independent implementations** (`x86-64 BMI2-SHLD ASM`, portable `C++20`, safe `#![forbid(unsafe_code)]` Rust, and clean-room `Zig 0.17`), with all periodic lower-bound witnesses and the coprimality minimal-period theorem (`Nat.Coprime 277 412 ⇒ period ≥ 412`) kernel-checked in zero-Mathlib Lean 4.35.0 (`lean/CutoffFrontierExt.lean`).

## Headline Results

| Cutoff | Prior Status | New Certified Result | States | Verified Edges | Exact Witness Period & First AP |
|---|---|---|---|---|---|
| `k=6, D=7` | `[2/3, 13/19]` (`NW10B1`) | **`β_6(7) = 28/41` EXACT** (`41 f ≤ 28n + 174`) | `312,285` | `329,224` | `P = 123` (`84/123`, min period `123`, `first_ap = 8`) |
| `k=6, D=8` | `[2/3, 17/25]` (`NW10B1`) | **`β_6(8) = 277/412` EXACT** (`412 f ≤ 277n + 1862`) | `2,288,742` | `2,435,294` | `P = 412` (`277/412`, **min period `412`**, `gcd = 1`, `first_ap = 9`) |
| `k=5, D=25` | `[5/9, 5/8]` (`K5B25`) | **`5/9 ≤ β_5(25) ≤ 11/18`** (`18 f ≤ 11n + 118`) | `56,600,836` | `56,625,822` | Period-27 lower (`5/9`) |

## Files & Reproduction

- `hpc_cutoff_engine.cpp` — 16-byte/slot 128-bit positive-prefix prover + SPFA positive-cycle extractor (`-DPURE_CPP` for portable C++20; default enables x86-64 `SHLD`/BMI2 inline assembly).
- `verify_cutoffs.rs` / `rust_verification.txt` — Clean-room `#![forbid(unsafe_code)]` Rust verifier (`rustc -O -D warnings lab/hpc_cutoffs/verify_cutoffs.rs && ./verify_cutoffs --verify-records`).
- `verify_cutoffs.zig` / `zig_verification.txt` — Clean-room Zig 0.17 verifier (`zig build-exe -OReleaseFast lab/hpc_cutoffs/verify_cutoffs.zig && ./verify_cutoffs`).
- Lean 4.35.0 lower-bound & minimal-period proofs: `lean/CutoffFrontierExt.lean` (`word123_free_7`, `word412_free_8`, `period_ge_412_of_density_277_412`, `k6_frontier_strict_ladder`).
