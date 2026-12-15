# AGENTS.md — Concrete AG(3,5) Lean 4 Geometry and 2,759-Pair DRAT Certification

## Project Overview
This repository delivers two tightly coupled, machine-checked results advancing finite-field bounds adjacent to Erdős Problem #142 ($k = 5$ in $\mathbb{F}_5^3$):
1. **Zero-Mathlib Concrete Lean 4 Geometry (`ConcreteAG35`, Lean `v4.35.0`, `autoImplicit = false`):** Constructs concrete `AG(2,5)` on `Fin 5 × Fin 5` (25 points, 30 lines, 6 parallel classes) and concrete `AG(3,5)` on `Fin 5 × Fin 5 × Fin 5` (125 points, 775 lines, 155 planes in 31 parallel classes, 4,650 incident line–plane flags), proving with ZERO abstract geometry assumptions:
   - `ag25_blocker_ge_9`: Every concrete line-hitting set of `AG(2,5)` has size $\ge 9$.
   - `ag35_B53_forced_large_plane` & `ag35_B53_canonical_split`: Every concrete 53-point blocker of `AG(3,5)` contains a plane of size $\ge 16$, forcing its parallel class (up to sharp 2-transitivity of $\mathrm{AGL}(1,5)$) into the canonical slice profile $(9,9,9,s_3,s_4)$ with $(s_3,s_4) \in \{(9,17),(10,16)\}$.
   - `ag35_B54_forced_large_plane`: Every concrete 54-point blocker of `AG(3,5)` contains a plane of size $\ge 16$, discharging all abstract geometry assumptions of `Pencil54.lean` directly on concrete `Fin 5³`.
2. **Complete 2,759-Pair DRAT-Trim UNSAT Certification of $B = 53$ ($r_5(\mathbb{F}_5^3) \le 71$):** Reduces all ordered pairs of planar 9-blockers on slices $(z=0, z=1)$ to exactly 2,759 canonical pairs across the 6 $\mathrm{AGL}(2,5)$-orbits of the 28,375 planar 9-blockers, solves every single pair via unmodified CaDiCaL 1.7.3 with binary DRAT proofs, and independently verifies all 2,759 UNSAT proofs with unmodified `drat-trim` (`s VERIFIED`, exit code 0), supplemented by independent replay of 25 archived ASCII `.cnf`/`.drat` specimens (`drat_specimens_replay_receipt.json`).

## Author & Attribution
- **Author:** Alexander Stephen Donahue
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **ORCID:** `0009-0006-8168-9648`
- **Contact:** `0_0@0thernes.art`
- **GitHub:** `https://github.com/0thernes`

## Build & Verification Commands
```bash
# Zero-Mathlib Lean 4 build + #print axioms audit (Lean v4.35.0)
lake build ConcreteAG35 ConcreteAG35.VerifyAxioms

# Independent replay of the 25 archived ASCII DRAT specimens (WSL Linux + drat-trim)
python3 replay_drat_specimens.py

# Full 2,759-pair binary DRAT certification (WSL Linux + cadical 1.7.3 + drat-trim)
python3 certify_b53_wsl.py

# LaTeX compilation (Tectonic)
tectonic paper/main.tex
```

## Non-Negotiable Integrity Rules (Build Standard v1.2.0)
1. **Zero Proof Holes:** No `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`. All 11 declarations in `ConcreteAG35/VerifyAxioms.lean` must print strictly within `[propext, Classical.choice, Quot.sound]`.
2. **Cryptographic Proof Integrity:** Never alter or synthesize DRAT receipts; all SHA-256 digests and Merkle roots must come directly from unmodified `drat-trim` runs returning exit code 0 and `s VERIFIED`.
3. **Repository Hygiene (`R1`–`R8`):** Commit straight to `main`; exclude heavy (>100 MB) raw ASCII `drat_specimens/` from git tracking (keeping `drat_specimens_replay_receipt.json` tracked & hashed); no git hooks, branch protection, PR templates, or Copilot configs.
