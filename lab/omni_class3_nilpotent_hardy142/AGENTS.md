# AGENTS.md — Class-3 Nilpotent & Hardy Spec (`05_class3_nilpotent_and_hardy_spec_142`)

Canonical agent entry point for this repository (Build Standard v1.2.0, A32).

## Repository Purpose

Zero-Mathlib Lean 4 (`v4.35.0`) formalization and AMS-LaTeX white paper proving the class-2 vs. class-3 nilpotent AP-reduction phase transition (Heisenberg Baer linearity vs. Lazard quadratic drift & $Q_{16}$ strict separation) and the exp-log / specification separation theorems for Erdős Problem #142.

## Hard Rules (Build Standard v1.2.0)

- **R1–R2:** Never add git hooks, branch protection, PR templates, or gating checks. Commit directly to `main`.
- **R4:** No Dependabot, Renovate, CodeRabbit, or `.github/copilot-instructions.md`.
- **R6:** Never fabricate proofs, audits, or DOIs. Every claim maps to `CLAIMS.md`.
- **Author & Legal Hygiene:** Author is `Alexander Stephen Donahue`, Affiliation `Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`. Never write `"0thernes LLC"`.

## Verification Commands

```bash
lake build NilpotentAndHardySpec NilpotentAndHardySpec.VerifyAxioms
tectonic -X compile paper/main.tex
```

## File Map

- `NilpotentAndHardySpec/Class3Nilpotent.lean` — Heisenberg Baer linearity, class-3 Lazard quadratic drift, $Q_{16}$ strict separation, Hall–Witt identity, and $2\sqrt{m}$ bound.
- `NilpotentAndHardySpec/GameProofErdos142Spec.lean` — Exp-log Cantor diagonalization, distinct frontier shapes, superconstant exponent chasm, and multiplicative log-asymptotic non-separation.
- `NilpotentAndHardySpec/VerifyAxioms.lean` — `#print axioms` audit for all 19 public theorems.
- `paper/main.tex`, `paper/main.pdf` — Publication-ready 4-page AMS-LaTeX white paper.
