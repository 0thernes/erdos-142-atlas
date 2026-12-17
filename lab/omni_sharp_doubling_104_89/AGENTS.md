# AGENTS.md — Sharp Uniform Doubling Barrier (`02_sharp_uniform_doubling_barrier_104_89`)

Canonical agent entry point for this repository (Build Standard v1.2.0, A32).

## Repository Purpose

Zero-Mathlib, strictly constructive Lean 4 (`v4.35.0`) formalization and AMS-LaTeX white paper proving the uniform doubling-glue barrier $104/89$, companion barriers $48/41$ and $32/27$, universal Stanley-lift inequalities, and a kernel-checked finite-tree refutation of unrestricted half-density lifting for $r_3$.

## Hard Rules (Build Standard v1.2.0)

- **R1–R2:** Never add git hooks, branch protection, PR templates, or gating checks. Commit directly to `main`.
- **R4:** No Dependabot, Renovate, CodeRabbit, or `.github/copilot-instructions.md`.
- **R6:** Never fabricate numbers, proofs, or audits. Every claim maps to `CLAIMS.md`.
- **Author & Legal Hygiene:** Author is `Alexander Stephen Donahue`, Affiliation `Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`. Never write `"0thernes LLC"`.

## Verification Commands

```bash
lake build SharpDoublingBarrier SharpDoublingBarrier.VerifyAxioms
lean -j1 -DwarningAsError=true KnotErratum.lean
python verify_exact_104_89.py
python verify_all_lean_conditions.py
tectonic -X compile paper/main.tex
```

## File Map

- `SharpDoublingBarrier/PeriodicPWL.lean` — Generic constructive simplex engine (`extra_d`, `F_d`).
- `SharpDoublingBarrier/Barriers.lean` — Barriers $104/89$, $48/41$, $32/27$ and universal Stanley lifts.
- `SharpDoublingBarrier/RothFiniteCert.lean` — Embedded exact branch-and-bound proof tree for `free3_count_18_le_8` and `meshBarrier_lift_false_for_r3`.
- `SharpDoublingBarrier/VerifyAxioms.lean` — Constructive axiom audit (19 public declarations).
- `verify_exact_104_89.py`, `verify_all_lean_conditions.py` — Independent exact-arithmetic Python oracles.
- `paper/main.tex`, `paper/main.pdf` — Publication-ready 4-page AMS-LaTeX white paper.
