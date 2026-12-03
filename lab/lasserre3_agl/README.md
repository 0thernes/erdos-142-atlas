# Lasserre-3 ($L_3^+$) Strict Separation over Cyclic Groups $\mathbb{Z}_p$

This directory holds the exact certificate generator, zero-float Safe Rust verifier, and Lean 4.35.0 exporter proving the **first pure-kernel strict $L_3^+ < L_2^+$ separation** on the 3-AP hypergraph over $\mathbb{Z}_p$.

## Certified results (`v0.16.0`)

- **Lean 4.35.0 pure-kernel (`lean/Lasserre3CyclicSOS.lean`):**
  $$\alpha_3(\mathbb{Z}_{13}) = 4 \;\le\; L_3^+(\mathbb{Z}_{13}) \;\le\; \frac{40001}{10000} \;<\; \frac{40859}{10000} \;\le\; L_2^+(\mathbb{Z}_{13}),$$
  together with $L_3^+(\mathbb{Z}_{11}) \le 40006/10000$ (axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
- **Safe Rust zero-float `i128` verifier (`verify_l3_sos.rs`):**
  - Re-verifies `p = 11, 13` and extends to **three-way strict separation on $\mathbb{Z}_{23}$**:
    $$6 = \alpha_3(\mathbb{Z}_{23}) \;<\; 6.007186 \;\le\; L_3^+(\mathbb{Z}_{23}) \;\le\; 6.025723 \;<\; 6.9218 \;\le\; L_2^+(\mathbb{Z}_{23}),$$
  - Certifies $L_3^+(\mathbb{Z}_{29}) \le 8.010331$, and rejects live tampered certificates (`ALL PILLAR A CHECKS PASSED`).

## Files & reproduction

- `l3_agl_solver.py` — $\mathrm{AGL}(1,\mathbb{Z}_p)$-invariant symmetry-reduced SDP formulation.
- `certify_l3_separation.py` — rational certificate extraction into `l3_exact_certs.json`.
- `gen_lasserre3_lean.py` — generates `lean/Lasserre3{Theory,DualCerts,PrimalData,PrimalSliceA,PrimalSliceB,PrimalZ13,CyclicSOS}.lean`.
- `verify_l3_sos.rs` — zero-float Safe Rust verifier (`rustc -O verify_l3_sos.rs -o verify_l3_sos && ./verify_l3_sos`).
