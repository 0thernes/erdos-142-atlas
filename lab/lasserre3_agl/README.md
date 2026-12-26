# Pillar A — $\mathrm{AGL}(1, \mathbb{F}_p)$-Invariant Level-3 Lasserre SOS & Strict $L_3^+ < L_2^+$ Separation

Reproducible laboratory for **Pillar A** of the Erdős #142 Four-Pillar Frontier (`FPB1`, `FPF1`).

## Headline Results

- **Unconditional Lean 4.35.0 Theorem A.1 (`lean/Lasserre3CyclicSOS.lean`):** Without assuming symmetry on the pseudo-expectation `μ`,
  $$\alpha_3(\mathbb{Z}_{13}) = 4 \le L_3^+(\mathbb{Z}_{13}) \le \frac{40001}{10000} < \frac{40859}{10000} \le L_2^+(\mathbb{Z}_{13}),$$
  certified via a zero-float integer degree-6 SOS dual (`Lasserre3DualCerts.lean`) and an exact `92 × 92` integer Cholesky + Gershgorin diagonal-dominance primal witness (`Lasserre3PrimalZ13.lean`, diagonal-dominance margin `+2,923,515`), alongside `L_3^+(Z_11) ≤ 40006/10000` and three negative tamper theorems.
- **Rust cross-check and correction (11 December 2026).** The verifier uses integer dual coefficients for orders 11, 13, 23 and 29. Its primal Cholesky test uses floating point. At order 23 the original displayed upper value 6.025723 rounds down, and 6.9218 is a numerical estimate of the level-two optimum. The [integer replays](../angle16/CYCLIC.md) certify $L_3^+ \le 6.025724 < 6.9208495 \le L_2^+$ at order 23 and $L_3^+ \le 8.010331 < 8.4286180 \le L_2^+$ at order 29. The [closed cyclic gap proofs](../angle16_kernel/README.md) use the same lower values and upper bounds below 6.901 and 8.391. The sharper bounds here retain their executable status. The older three-way claim requires a separate lower certificate at level three.

## Replay Commands

```bash
# Compile and run Rust 1.94.1 exact i128 verifier (from repository root)
rustc --edition 2021 -O lab/lasserre3_agl/verify_l3_sos.rs -o lab/lasserre3_agl/verify_l3_sos
./lab/lasserre3_agl/verify_l3_sos

# Rebuild and audit Lean 4.35.0 formalization
cd lean && lake build Lasserre3CyclicSOS
python lab/tests/verify_four_pillar_six_kernels.py Lasserre3CyclicSOS
```
