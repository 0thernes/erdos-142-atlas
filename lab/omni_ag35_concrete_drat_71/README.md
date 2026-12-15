# Concrete Zero-Mathlib Lean 4 Geometry of $\mathrm{AG}(3,5)$ and Complete 2,759-Pair `drat-trim` Certification of $r_5(\mathbb{F}_5^3) \le 71$

**Author:** Alexander Stephen Donahue — Independent Researcher, Spokane, WA, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`  
**Version:** `1.0.0` · **License:** Apache-2.0

## Overview

Every nontrivial 5-term arithmetic progression (5-AP) in $\mathbb{F}_5^3$ is an affine line of $\mathrm{AG}(3,5)$, so $r_5(\mathbb{F}_5^3) = 125 - b(\mathrm{AG}(3,5))$, where $b(\mathrm{AG}(3,5))$ is the minimum size of an affine line-blocking set. This repository delivers:

1. **Zero-Mathlib Concrete Lean 4 Geometry (`ConcreteAG35`, Lean `v4.35.0`, `autoImplicit = false`):**
   Constructs concrete $\mathrm{AG}(2,5)$ on `Fin 5 × Fin 5` (25 points, 30 lines) and concrete $\mathrm{AG}(3,5)$ on `Fin 5³` (125 points, 775 lines, 155 planes in 31 parallel classes, 4,650 incident line–plane flags), proving with ZERO abstract incidence hypotheses:
   - `ag25_blocker_ge_9`: Every concrete planar blocker of $\mathrm{AG}(2,5)$ has size $\ge 9$.
   - `ag35_B53_forced_large_plane` & `ag35_B53_canonical_split`: Every concrete 53-point blocker of $\mathrm{AG}(3,5)$ admits a parallel class whose slices satisfy $(9,9,9,9,17)$ or $(9,9,9,10,16)$ up to $\mathrm{AGL}(1,5)$.
   - `ag35_B54_forced_large_plane`: Every concrete 54-point blocker of $\mathrm{AG}(3,5)$ contains a plane of size $\ge 16$ (discharging every abstract geometric assumption of `Pencil54.lean`).
   - All 11 audited declarations in `ConcreteAG35/VerifyAxioms.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` (0 errors, 0 warnings, 0 `sorry`, 0 custom axioms, 0 `native_decide`).

2. **Complete 2,759-Pair `drat-trim` Certification of $B = 53$ UNSAT ($r_5(\mathbb{F}_5^3) \le 71$):**
   - Reduces the $28{,}375^2$ ordered pairs of planar 9-blockers on $(z=0, z=1)$ to **2,759 canonical pairs** across all 6 $\mathrm{AGL}(2,5)$-orbits via the $z$-preserving affine subgroup of order $300{,}000$.
   - Refutes **2,759 / 2,759** pairs with unmodified CaDiCaL (v1.9.5 / v1.7.3) and independently verifies **2,759 / 2,759** DRAT proofs with unmodified `drat-trim` (`rc = 0`, `s VERIFIED`, 0 failures, 0 SAT counterexamples):
     - **Total verified DRAT steps:** `1,485,349,746`
     - **Total DRAT volume verified:** `26,162,589,954` bytes (~26.16 GB)
     - **Master SHA-256 Merkle root:** `b79ee0025824793115a5a661015a2ef8c067ba57c6e08d2157b393e18cfb68e1`
   - Independently replays **25 / 25** archived ASCII `.cnf`/`.drat` specimens (`drat_specimens_replay_receipt.json`, `specimens_merkle_sha256 = 7883877328ac7c27d6b8a5e7253b2b801665395ab19406ea32ca979fe8fc05b1`, 145.691s, `s VERIFIED`).

## Quick Verification

```bash
lake build ConcreteAG35 ConcreteAG35.VerifyAxioms
python3 replay_drat_specimens.py
sha256sum -c CHECKSUMS.sha256
```
