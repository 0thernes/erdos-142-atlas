# Paper 22 — The Universal Battle Template: An Area-Agnostic Method for Turning Open Mathematical Targets into Machine-Checked Results

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`), Independent Researcher, Spokane, WA, USA
- **Email:** `0_0@0thernes.art`
- **Target Venue:** *Journal of Symbolic Logic* / *Bulletin of the London Mathematical Society* / *Journal of Combinatorial Theory, Series A*
- **License:** Apache-2.0
- **Epistemic Status:** Preprint; not peer reviewed; no minted DOI. **Erdős Problem #142 on the asymptotics of `r_k(N)` remains open.**

## Contents

- `main.tex` — AMS-LaTeX source (Playbook v1.3 Gold Standard, pure mathematics)
- `refs.bib` — Verified BibTeX bibliography
- `dist/Donahue_2026_universal_battle_template.pdf` — Compiled PDF
- `dist/arxiv_submission.tar.gz` — Clean-room arXiv source tarball (`main.bbl`, `main.tex`, `refs.bib`)
- `dist/SHA256SUMS` — Cryptographic SHA-256 manifest

## What the paper contains

1. The twelve-slot Universal Battle Template, with a machine-checked taxonomy of 83 areas of mathematics.
2. The Finitary Battle Principle: certificate soundness and completeness, no-false-certificate, downward monotonicity, cross-validation of two independent recursions, and the first-counterexample-beyond-the-certified-range statement.
3. Three cross-area instances: the unit-increment theorem for hereditary families with its Erdős #142 progression-free corollary and a machine-checked witness plus maximality certificate; (W(2,3) = 9) by two independent routes; and the taxicab number (1729).
4. A 44-theorem axiom audit: every audited theorem depends only on a subset of `[propext, Classical.choice, Quot.sound]`.

## Lean 4 companion (zero-Mathlib, Lean 4.35.0)

| Module | Role |
|---|---|
| `lean/UniversalBattleCore.lean` | twelve slots, battle classes, area taxonomy |
| `lean/UniversalBattleCertificate.lean` | the Finitary Battle Principle and the battery |
| `lean/UniversalBattleExtrema.lean` | hereditary families, unit-increment theorem, Erdős #142 instance |
| `lean/UniversalBattleRamsey.lean` | colouring enumeration, battery instance, (W(2,3)=9) |
| `lean/UniversalBattleNumberTheory.lean` | the taxicab instance |
| `lean/VerifyBattleAxioms.lean` | the 44-theorem axiom audit |

## Rebuild

```powershell
python scripts/build_journal_paper.py papers/journal/paper22-universal-battle-template Donahue_2026_universal_battle_template
```

```powershell
cd lean
& "$env:USERPROFILE\.elan\bin\lake.exe" build UniversalBattleCore UniversalBattleCertificate UniversalBattleExtrema UniversalBattleRamsey UniversalBattleNumberTheory VerifyBattleAxioms
```
