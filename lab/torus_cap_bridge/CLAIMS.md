# Claims & Verification Boundary (`torus_cap_bridge`)

| ID | Claim | Verification Tier | Lean Theorem |
|----|-------|-------------------|--------------|
| T1 | Universal Reducible $\iff$ Cap-Set equivalence on $(\mathbb{Z}/3\mathbb{Z})^d$ for all $d \in \mathbb{N}$ | Kernel-checked (Lean 4.35.0, zero Mathlib) | `TorusCapBridge.reducible_iff_capSet` |
| T2 | $r_3(\mathbb{F}_3^1) \le 2$ and $r_3(\mathbb{F}_3^2) \le 4$ | Kernel-checked (Lean 4.35.0) | `TorusCapBridge.cap1_le_2`, `TorusCapBridge.cap3_plane_le_4` |
| T3 | $r_3(\mathbb{F}_3^3) = 9$ and $\mathrm{AGL}(3,3)$-uniqueness of $Q_9$ | Kernel-checked (Lean 4.35.0) | `TorusCapBridge.cap3_le_9`, `TorusCapBridge.cap3_unique_Q9` |
| T4 | Pellegrino's Theorem: $M(3,4) = r_3(\mathbb{F}_3^4) = 20$ | Kernel-checked (Lean 4.35.0) | `TorusCapBridge.pellegrino_cap4_le_20`, `TorusCapBridge.reducible4_le_20`, `TorusCapBridge.pel20_is_reducible` |
| T5 | All-$m$ 4D discrete torus reducible density ceiling $81 |E| \le 20 (3m)^4$ | Kernel-checked (Lean 4.35.0) | `TorusCapBridge.torus4_reducible_density` |
| T6 | Higher-dimensional continuous volume ceiling $v_5 \le 5/27$, $v_6 \le 112/729$, $v_d \le 0.9184^d$ | Literature-cited (EFLS 2002, Potechin 2008, Ellenberg–Gijswijt 2017) + Lean rational ratio checks | `TorusCapBridge.{ratio_d4_bounds, ratio_d5_exact, ratio_d6_bounds, eg_decay_strict}` |
| T7 | Erdős Problem #142 asymptotic formula for $r_k(N)$ | **OPEN** (not solved) | Explicitly disclaimed |
