# Pillar A — $\mathrm{AGL}(1, \mathbb{F}_p)$-Invariant Level-3 Lasserre SOS & Strict $L_3^+ < L_2^+$ Separation

Reproducible laboratory for **Pillar A** of the Erdős #142 Four-Pillar Frontier (`FPB1`, `FPF1`).

## Headline Results

- **Unconditional Lean 4.35.0 Theorem A.1 (`lean/Lasserre3CyclicSOS.lean`):** Without assuming symmetry on the pseudo-expectation `μ`,
  $$\alpha_3(\mathbb{Z}_{13}) = 4 \le L_3^+(\mathbb{Z}_{13}) \le \frac{40001}{10000} < \frac{40859}{10000} \le L_2^+(\mathbb{Z}_{13}),$$
  certified via a zero-float integer degree-6 SOS dual (`Lasserre3DualCerts.lean`) and an exact `92 × 92` integer Cholesky + Gershgorin diagonal-dominance primal witness (`Lasserre3PrimalZ13.lean`, diagonal-dominance margin `+2,923,515`), alongside `L_3^+(Z_11) ≤ 40006/10000` and three negative tamper theorems.
- **Rust 1.94.1 `i128` Cross-Verification (`verify_l3_sos.rs`):** Independently verifies exact integer degree-6 SOS duals for `p ∈ {11, 13, 23, 29}` and the three-way separation on `Z_23`: `6 < 6.007186 ≤ L_3^+(Z_23) ≤ 6.025723 < 6.9218 = L_2^+(Z_23)`.

## Replay Commands

```bash
# Compile and run Rust 1.94.1 exact i128 verifier (from repository root)
rustc --edition 2021 -O lab/lasserre3_agl/verify_l3_sos.rs -o lab/lasserre3_agl/verify_l3_sos
./lab/lasserre3_agl/verify_l3_sos

# Rebuild and audit Lean 4.35.0 formalization
cd lean && lake build Lasserre3CyclicSOS
python lab/tests/verify_four_pillar_six_kernels.py Lasserre3CyclicSOS
```
