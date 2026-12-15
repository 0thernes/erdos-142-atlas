# AGENTS.md — Unconditional All-Order Lasserre Barrier (`UnconditionalLasserre`)

## Project Overview
This repository provides a completely self-contained, unconditional Lean 4 formalization (`UnconditionalLasserre`, Lean `v4.34.1` + Mathlib `d13f23b7`, `autoImplicit = false`), an independent Python oracle (`verify_lasserre_small.py`), and an AMS-LaTeX paper (`paper/main.tex` / `paper/main.pdf`) proving an unconditional all-order Lasserre / Sum-of-Squares (SoS) integrality gap barrier for 3-term arithmetic progression (3-AP) independent-set relaxations over odd-prime finite-field vector spaces $\mathbb{F}_q^n$, integer intervals $\{0,\dots,N-1\}$, cap-set degree lower bounds $r = \Omega_\rho(n/\log(2n))$, and order-$(r+2) \to r$ singleton and 3-AP edge localizing inequalities.

## Author & Attribution
- **Author:** Alexander Stephen Donahue
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **ORCID:** `0009-0006-8168-9648`
- **Contact:** `0_0@0thernes.art`
- **GitHub:** `https://github.com/0thernes`

## Build & Verification Commands
```bash
# Lean 4 build + full #print axioms audit (requires Lean v4.34.1 + Mathlib d13f23b7)
lake build UnconditionalLasserre UnconditionalLasserre.VerifyAxioms

# Independent Python numerical / exact-rational oracle
python3 verify_lasserre_small.py

# LaTeX compilation (Tectonic)
tectonic paper/main.tex
```

## Non-Negotiable Integrity Rules (Build Standard v1.2.0)
1. **Zero Proof Holes:** No `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`. Every exported theorem in `UnconditionalLasserre/VerifyAxioms.lean` must print strictly `[propext, Classical.choice, Quot.sound]`.
2. **Statement Fidelity:** Do not weaken theorem statements or substitute vacuous hypotheses; keep `STATEMENT_FIDELITY.md` synchronized with `UnconditionalLasserre/MainBarrier.lean`.
3. **Honest Boundaries:** This work proves unconditional Lasserre / SoS integrality gaps; it does NOT improve asymptotic upper bounds on $r_k(N)$ or solve Erdős Problem #142.
4. **Repository Hygiene (`R1`–`R8`):** Commit directly to `main`; do not add git hooks, branch protection, PR templates, Dependabot/Renovate, or Copilot configuration files.
