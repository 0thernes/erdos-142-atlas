# Claims Registry & Verification Evidence

Every mathematical and computational claim in this repository is classified strictly by its verification mechanism.

| ID | Claim | Classification | Exact Verification Artifact & Command |
| :--- | :--- | :--- | :--- |
| C1 | Concrete `AG(2,5)` moment equations, even/odd parity bounds, and `b(AG(2,5)) ≥ 9` (`ag25_blocker_ge_9`) | **Kernel-Checked Lean 4** | `ConcreteAG35/Affine2D.lean`, `lake build ConcreteAG35.VerifyAxioms` (Lean `v4.35.0`, zero Mathlib, `[propext, Classical.choice, Quot.sound]`, 0 errors/warnings). |
| C2 | Concrete `AG(3,5)` plane pullback, 6-plane pencil identity, singleton bound, and 4,650-flag vanishing identity | **Kernel-Checked Lean 4** | `ConcreteAG35/Affine3D.lean`: `planeSize_ge_9`, `sum_pencil_planeSize`, `singleton_pencil_bound`, `sum_planeWeight_eq_zero` (`[propext, Classical.choice, Quot.sound]`). |
| C3 | Every concrete 53-point blocker of `AG(3,5)` contains a plane of size `≥ 16` and admits an `AGL(1,5)`-reindexed canonical split `(9,9,9,9,17)` or `(9,9,9,10,16)` | **Kernel-Checked Lean 4** | `ConcreteAG35/Affine3D.lean`: `ag35_B53_forced_large_plane`, `ag35_B53_canonical_split` (`k53 = (3,4,2,-1,-4)`, min class weight `+73 > 0`). |
| C4 | Every concrete 54-point blocker of `AG(3,5)` contains a plane of size `≥ 16` (discharging all abstract assumptions of `Pencil54.lean`) | **Kernel-Checked Lean 4** | `ConcreteAG35/Affine3D.lean`: `ag35_B54_forced_large_plane` (`k54 = (6,9,7,0,-7)`, min class weight `+5 > 0`). |
| C5 | All 28,375 planar 9-blockers partition into 6 `AGL(2,5)`-orbits and reduce under the `z`-preserving affine subgroup (`|H| = 300,000`) to 2,759 canonical pairs `(B₀, B₁)` | **Auditable Computation** | `canonical_pairs_2759.json`, `certify_b53_drat.py`. |
| C6 | All 2,759 canonical `|B| = 53` CNF instances are UNSAT, certifying `b(AG(3,5)) ≥ 54` and `r_5(F_5^3) ≤ 71` | **Independently DRAT-Trim Certified** | `b53_drat_certification_receipt.json` (2,759/2,759 `s VERIFIED`, `1,485,349,746` DRAT steps, `26,162,589,954` bytes, Merkle `b79ee0025824793115a5a661015a2ef8c067ba57c6e08d2157b393e18cfb68e1`) + `drat_specimens_replay_receipt.json` (25/25 archived ASCII specimens independently replayed in 145.691s, Merkle `7883877328ac7c27d6b8a5e7253b2b801665395ab19406ea32ca979fe8fc05b1`). |
