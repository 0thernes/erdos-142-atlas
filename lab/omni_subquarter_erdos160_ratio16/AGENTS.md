# AGENTS.md — Subquarter Consequences (`01_subquarter_erdos160_and_ratio16`)

Canonical agent entry point for this repository (Build Standard v1.2.0, A32).

## Repository Purpose

Lean 4 formalization (`v4.34.1` + Mathlib `d13f23b7` + local `R3` replay) and AMS-LaTeX white paper proving machine-checked consequences of the subquarter Kelley–Meka/Bloom–Sisask $r_3(N)$ bound for Erdős Problem #160, universal $[3,16]$ adjacent-ratio windows, and finite-group coset transfer.

## Hard Rules (Build Standard v1.2.0)

- **R1–R2:** Never add git hooks, branch protection, PR templates, or gating checks. Commit directly to `main`.
- **R4:** No Dependabot, Renovate, CodeRabbit, or `.github/copilot-instructions.md`.
- **R6:** Never fabricate theorem results, axiom audits, DOIs, or hashes. Every claim must map to `CLAIMS.md` and a real run of `lake build`.
- **Author & Legal Hygiene:** Author is `Alexander Stephen Donahue`, Affiliation `Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`. Never write `"0thernes LLC"`.

## Verification Commands

```bash
lake build SubquarterConsequences SubquarterConsequences.VerifyAxioms
tectonic -X compile paper/main.tex
```

## File Map

- `SubquarterConsequences/Erdos160Subquarter.lean` — Erdős #160 coloring lower bound.
- `SubquarterConsequences/Rankin17AndRatioWindow16.lean` — Rankin $k=17$ bound and universal $[3,16]$ adjacent-ratio window.
- `SubquarterConsequences/SabatiniSubquarterGroups.lean` — Cyclic/subgroup/element-order transfer.
- `SubquarterConsequences/VerifyAxioms.lean` — `#print axioms` audit for all 11 public theorems.
- `c0ldzy17_independent_replay_receipt.json` — Local `LeanChecker.replayFromImports` receipt for the upstream `R3` dependency.
- `paper/main.tex`, `paper/main.pdf` — Publication-ready AMS-LaTeX white paper.
