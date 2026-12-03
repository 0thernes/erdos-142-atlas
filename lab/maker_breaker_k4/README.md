# Pillar B — Strict Avoider–Enforcer $k$-AP Parity Oscillations & Universal All-$N$ Laws

Reproducible laboratory for **Pillar B** of the Erdős #142 Four-Pillar Frontier (`FPB2`, `FPF2`).

## Headline Results

- **Universal Parity Laws (`lean/AvoiderEnforcerTheory.lean`):**
  - **Step-2 Parity Monotonicity (`enforcer_step2_monotonicity`):** For all `N, k : Nat` and both starting players, `EnforcerWins N k t 0 0 → EnforcerWins (N + 2) k t 0 0`.
  - **Constructive `+1`-Shift Duality (`enforcer_shift1_af_to_ef`, axioms `[propext, Quot.sound]` only):** `EnforcerWins N k true 0 0 → EnforcerWins (N + 1) k false 0 0`.
- **Complete All-$N$ `k = 3` Classification (`lean/AvoiderEnforcerK3AllN.lean`):** Avoider-first Enforcer wins iff `N = 5 ∨ N ≥ 7` (parity flip `4:AV, 5:ENF, 6:AV, 7:ENF`); Enforcer-first iff `N = 6 ∨ N ≥ 8`.
- **Quadruple `k = 4` Parity Oscillation (`lean/AvoiderEnforcerK4Base.lean`, `lean/AvoiderEnforcerOscillation.lean`):** Four consecutive winner reversals across `N = 10..15` (AF) and `N = 11..16` (EF), all odd `N ≥ 11` (AF) and all even `N ≥ 12` (EF) are Enforcer wins, and complete all-`N` `k = 4` classification conditional on `EnforcerWins 16 4 true 0 0` (`ae_k4_complete_of_N16`).
- **Dual Independent `N = 16` Closure:** Clean-room Zig 0.17.0 (`verify_mb4.zig`, `26/26` checks) and C++20 (`mb_k4_solver.cpp`, `min_ae16.cpp`, minimized `31,729`-node strategy DAG in `ae16_min_dag.json`) independently certify `EnforcerWins 16 4 true 0 0`.

## Replay Commands

```bash
# Compile and run clean-room Zig 0.17.0 verifier (from repository root)
zig build-exe -OReleaseFast -lc lab/maker_breaker_k4/verify_mb4.zig -femit-bin=lab/maker_breaker_k4/verify_mb4
./lab/maker_breaker_k4/verify_mb4

# Rebuild and 5-kernel audit Lean 4.35.0 formalization
cd lean && lake build AvoiderEnforcerOscillation
python lab/tests/verify_four_pillar_six_kernels.py AvoiderEnforcerOscillation
```
