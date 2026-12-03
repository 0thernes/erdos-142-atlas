# Pillar C — Complete Order-16 (14/14) & Order-32 (51/51) Non-Abelian AP Atlases

Reproducible laboratory for **Pillar C** of the Erdős #142 Four-Pillar Frontier (`FPB3`, `FPF3`).

## Headline Results

- **Order-16 Complete Atlas (`lean/NonAbelianOrder16Atlas.lean`, 5-kernel verified incl. `nanoda_bin` 3,178 decls):** All 14 groups of order 16 (`all14_are_groups`), all `C(14, 2) = 91` pairwise non-isomorphisms (`all14_pairwise_noniso`), all `42` exact values of `α_3`, `α_4`, `α_4^{2s}`, and Theorems C.1–C.3:
  - **C.1 (Pauli 4-AP drop):** `α_4(D_8 * C_4) = 10 < 12 = α_4(C_4 × C_2^2) = α_4((C_4 × C_2) ⋊ C_2)` on identical order profile `{1:1, 2:7, 4:8}` and `#4AP = 16`.
  - **C.2 (Opposite-sign 3-AP lift):** `α_3(C_4 × C_4) = 6 < 8 = α_3(C_4 ⋊ C_4) = α_3(Q_8 × C_2)` on `{1:1, 2:3, 4:12}`.
  - **C.3 (Two-sided 4-AP modular splitting):** `α_4^{2s}(M_{16}) = 8 < 10 = α_4^{2s}(C_8 × C_2)` despite identical `α_3 = 8` and `α_4 = 10`.
- **Order-32 Complete Atlas (`order32_results.json`, `order32_tables.json`) & Lean Splitting Theorems (`lean/NonAbelianOrder32Splitting.lean`):**
  - **C.4:** `α_3(Q_{32}) = 8 < 9 ≤ α_3(A)` across all 7 Abelian groups of order 32.
  - **C.5:** Quadruple isospectral 3-AP splitting `8 < 10 < 12 < 16` (`2.0×` spread) on identical order profile `{1:1, 2:7, 4:24}` and `#3AP = 384`.
  - **C.6:** Bidirectional isospectral 4-AP splitting: drop `20 < 24` (`G32_38` vs `C_4 × C_2^3`) AND odd rise `17 > 16` (`G32_12` vs `C_8 × C_4`).
  - **C.7:** 2-qubit Pauli extraspecial drop `α_4(2_-^{1+4}) = 18 < 20 ≤ α_4(G32_50)` on `{1:1, 2:11, 4:20}` (`80` distinct 4-AP hyperedges = `320` half-oriented tuples).

## Replay Commands

```bash
# Rust 1.94.1 & C11+x86-64 ASM Order-16 verifiers (from repository root)
rustc --edition 2021 -O lab/nonabelian_atlas/verify_nonabelian.rs -o lab/nonabelian_atlas/verify_nonabelian
./lab/nonabelian_atlas/verify_nonabelian
gcc -O2 -std=c11 lab/nonabelian_atlas/asm_verify_order16.c -o lab/nonabelian_atlas/asm_verify_order16
./lab/nonabelian_atlas/asm_verify_order16

# Zig 0.17.0 clean-room Order-32 verifier (51/51 groups, 1,671,168 triples, 7/7 CaDiCaL LRAT proofs)
zig build-exe -OReleaseFast -lc lab/nonabelian_atlas/verify_order32.zig -femit-bin=lab/nonabelian_atlas/verify_order32
./lab/nonabelian_atlas/verify_order32
```
