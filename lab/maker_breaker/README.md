# Maker–Breaker $k$-AP Thresholds (`Q14`: `k = 4` Kernel-Proved `13`/`17` + `k = 5` Exact `W*(5) = 28`)

**Status:**
- **`k = 4` (Maker-first = `13`, Breaker-first = `17`):** **100% kernel-proved for ALL `N : Nat`** in zero-Mathlib Lean 4.35.0 (`lean/MakerBreaker4AP.lean`), including a full zero-Mathlib proof of the **Erdős–Selfridge (1973) Potential Theorem** (`es_breaker_wins_breakerTurn`, `es_breaker_wins_makerTurn`) and four O(1)-witness GMP-native static `STree8` strategy DAGs (`142`, `125`, `2,979`, `2,693` nodes), audited across 5 independent Lean kernels AND cross-verified independently in safe Rust (`#![forbid(unsafe_code)]`, `verify_mb.rs`, `0.029s`).
- **`k = 5` Maker-first (`W*(5) = 28`):** Solved exactly via bitmask alpha-beta with reflection-canonicalized transposition tables and rigorous Erdős–Selfridge potential pruning (`mb_kap.cpp`):
  - `N = 27`: **BREAKER WINS** (`642,400,070` nodes, `193.2s`)
  - `N = 28`: **MAKER WINS** (`45,045,071` nodes, `13.5s`)
  - Prior art: Beck (1981) / Kusch–Rué–Spiegel–Szabó; `k = 3` (`5`/`10`) formalized in `lean/MakerBreaker3AP.lean`.

## Files & Reproduction

- `mb_kap.cpp` — Bitmask alpha-beta + reflection-canonicalized TT + Erdős–Selfridge potential pruner (`k = 3, 4, 5`).
- `mb4_dags.json` — Exported topological strategy DAGs for all four `k = 4` boundaries (`N = 12, 13, 16, 17`).
- `verify_mb.rs` / `rust_verification.txt` — Clean-room `#![forbid(unsafe_code)]` Rust verifier (`rustc -O -D warnings lab/maker_breaker/verify_mb.rs && ./verify_mb`).
- Lean 4.35.0 proof: `lean/MakerBreaker4AP.lean` (`maker_first_4ap_threshold`, `breaker_first_4ap_threshold`).
