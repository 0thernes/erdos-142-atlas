# General $k$-AP Erdős–Selfridge Potential Theorem & Independent 4-AP Maker–Breaker Master

This directory contains the C++20 strategy extractors, Lean 4.35.0 generator, and independent Zig 0.17.0 verifier for the general $k$-AP Erdős–Selfridge Potential Theorem and an independent balanced-Trie 4-AP Maker–Breaker master proof.

## Certified results (`v0.16.0`)

- **General $k$-AP Erdős–Selfridge Potential Theorem (`lean/ErdosSelfridgeKAP.lean`, `[propext, Quot.sound]` only):** proves Breaker's potential-method winning condition for arbitrary $k \ge 2$ and $N \in \mathbb{N}$ directly in zero-Mathlib Lean 4.35.0.
- **Independent 4-AP Maker–Breaker Master (`lean/MakerBreakerKAPMaster.lean`, `lean/MakerBreaker4AP_{MF,BF16,BF17}.lean`):** independently verifies exact all-$N$ thresholds ($N \ge 13$ Maker first, $N \ge 17$ Breaker first) via balanced-Trie DAGs.
- **Independent Zig 0.17.0 verification (`verify_mb4.zig`):** `ALL 21 CHECKS PASSED`.

## Reproduction

- Zig 0.17.0: `zig build-exe -O ReleaseSafe verify_mb4.zig && ./verify_mb4`
- Lean 4.35.0: `cd ../../lean && lake build ErdosSelfridgeKAP MakerBreaker4AP_MF MakerBreakerKAPMaster`
