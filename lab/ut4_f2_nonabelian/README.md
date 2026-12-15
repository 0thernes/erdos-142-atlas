# Breaking Past Baer Correspondence: Exact $\alpha_4(\mathrm{UT}_4(\mathbb{F}_2)) = 34$

Standalone zero-Mathlib Lean 4.36.0 formalization + monolithic zero-symmetry-breaking CaDiCaL LRAT certificate + AMS-LaTeX white paper proving the exact $4$-AP-free number of the non-abelian step-3 nilpotent order-64 group $\mathrm{UT}_4(\mathbb{F}_2)$ (the Sylow 2-subgroup of $\mathrm{GL}_4(\mathbb{F}_2)$).

- **Author:** Alexander Stephen Donahue (ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), Independent Researcher, Spokane, Washington)
- **License:** Apache-2.0

## Main Results
1. **Exact Value in the Abelian Spectral Gap:** $\alpha_4(\mathrm{UT}_4(\mathbb{F}_2)) = 34$, strictly absent from all 11 abelian groups of order 64 ($\{24, 26, 28, 32, 36, 40, 48, 64\}$).
2. **Strictly Beyond Baer Step-2 Correspondence:** `UT4F2Exact.lean` proves full group laws, exact nilpotency class **3** (`[G,[G,G]] ≠ 1`, `[G,[G,[G,G]]] = 1`), non-abelian order-$\le 2$ count **`28`** (not a power of 2: $16 < 28 < 32$), exact left = right 4-AP coincidence (`288` distinct supports), and pure-kernel lower-bound witness `0xff9600f03cff60f0` of size 34 (10 of 13 theorems depend on ZERO axioms!).
3. **Zero-Symmetry-Breaking Pure-RUP LRAT Upper Bound:** `ut4_f2_ge35.cnf` (`1,891` vars, `3,976` clauses = `288` 4-AP clauses + Sinz $|S| \ge 35$) refuted by CaDiCaL 2.1.2 (`2,147,250` pure-RUP additions, `0` RAT steps) and checked in `12.3s` by `../order64_lrat/lrat_verify.rs` with a live negative tamper control.

> Note: The 375 MB raw ASCII proof `ut4_f2_ge35.lrat` is gitignored; regenerate and verify end-to-end with `python -B verify.py --generate`.

## Verification Commands
```powershell
lean -DwarningAsError=true UT4F2Exact.lean
python -B verify.py --generate
tectonic paper.tex
```
