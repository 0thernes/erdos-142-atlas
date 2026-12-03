# Pillar D — Exact 4-AP Saturation Census $s_4(1..46)$ & Universal Saturation Barriers

Reproducible laboratory for **Pillar D** of the Erdős #142 Four-Pillar Frontier (`FPB4`, `FPF4`).

## Headline Results

- **Universal Saturation Barriers (`lean/SaturationK4Theory.lean`, `lean/SaturationK4Exact.lean`):**
  - **Theorem D.1 (`saturation_lower_sqrt_all_k_ge_4`):** For every `k ≥ 4`, `N : Nat`, and maximal `k`-AP-free `S ⊆ [0, N)`, `N ≤ |S|^2` (`s_k(N) ≥ ceil(sqrt(N))`).
  - **Theorem D.2 (`saturation_k3_lower_all_N`):** For every `N : Nat` and maximal 3-AP-free `S ⊆ [0, N)`, `2N ≤ 3|S|^2 − |S|` (`sqrt(2N/3)` vs `sqrt(N)` exact `sqrt(3/2)` structural separation).
- **Exact 4-AP Saturation Census (`s4_exact.json`, `s4_lrat_zig_receipt.txt`, `lean/SaturationK4Exact.lean`):**
  - Complete 5-kernel Lean 4.35.0 LeanLRAT closure of exact `s_4(1..22) = [1, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8]`, plus kernel-checked maximal 4-AP-free witnesses `N = 23..46` (`upper_s4_23_to_46`) and exact palindromic symmetry at `N = 33` (`|S| = 11`, `[5, 9, 11, 13, 14, 16, 18, 19, 21, 23, 27]`).
  - Complete exact sequence `s_4(1..46) = 1, 2, 3^3, 4^2, 5^2, 6^2, 7^5, 8^6, 9^3, 10^2, 11^6, 12^6, 13^6, 14`, with `N = 4..33` (`30/30` native CaDiCaL LRAT UNSAT proofs, ~6.04M hints + 2 negative tamper controls) independently verified in Zig 0.17.0 (`verify_s4.zig`, verbatim SHA-256 receipt in `s4_lrat_zig_receipt.txt`).

## Replay Commands

```bash
# Regenerate local raw LRAT traces s4_lrat_certs.json (gitignored per A24 >5 MB rule) via native CaDiCaL
python lab/saturation_k4/build_s4_lrat.py

# Compile and run clean-room Zig 0.17.0 verifier (46/46 maximal witnesses + 30/30 LRAT proofs + 2 tampers)
zig build-exe -OReleaseFast -lc lab/saturation_k4/verify_s4.zig -femit-bin=lab/saturation_k4/verify_s4
./lab/saturation_k4/verify_s4

# Rebuild and 5-kernel audit Lean 4.35.0 formalization
cd lean && lake build SaturationK4Exact
python lab/tests/verify_four_pillar_six_kernels.py SaturationK4Exact
```
