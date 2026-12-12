# Problem 22 · Coefficients of the 3-AP-free triangle

[Research note](shape.pdf) · [LaTeX](shape.tex) · [Results by length](summary.csv) · [Local findings](FINDINGS.tsv) · [Lean axiom report](axioms.txt)

**11 December 2026 · Unrefereed.** The outstanding questions are whether infinitely many rows fail log-concavity and whether every row is unimodal. Erdős #142 remains open. This companion has its own evidence and leaves the numbered white-paper editions and their audited theorem totals unchanged.

Write $T(n,k)$ for the number of $k$-subsets of $[1,n]$ with no nonconstant three-term arithmetic progression, and $r=r_3(n)$. All comparisons use integers or exact rationals. A negative minor means $T(n,k)^2 < T(n,k-1)T(n,k+1)$. The top triple is centered at $k=r-1$. Interior tests here have $1\le k\le r-2$.

| Result | Scope | Evidence |
|---|---|---|
| Every complete row is unimodal | $0\le n\le80$. Only rows 1 and 3 have ties. | `computer-assisted` reconstruction and [kernel arithmetic](Rows.lean) |
| Negative minors occur only at the top in these rows | 6 of 1,023 comparisons fail, at lengths 58, 59, 63, 64, 65, 74. All 944 interior comparisons pass strictly. | [Checks](check_rows.py) and [table](summary.csv) |
| The same six failures occur after dividing by $\binom nk$ | The 867 interior tests with $k\ge2$ have minimum ratio $158/155$ at $(80,2)$. There is equality at $k=1$. | [Reconstruction](build_rows.py) and [kernel arithmetic](Rows.lean) |
| A unique maximum can give either sign | The top triples fail at 74 and 104 and pass at 84, 114 and 122. Above 80 these are **selected tails only**. | Archived counts checked by [verify.py](verify.py) |
| Strict initial log-concavity | $4n\ge21k^2$ for the ordinary row. For the normalized row, $n\ge8k^2$ and $k\ge2$. | `paper-only` Theorem 2.1 and [conditional arithmetic](Moment.lean) |
| Upper-tail descent and location of every mode | For each fixed $\varepsilon>0$, descent above $(1/2+\varepsilon)r$ for sufficiently large good lengths. Every mode is $(1/2+o(1))r$. The exceptional lengths and the corresponding jump ranks each have logarithmic density zero. | `paper-only` [Theorem 3.1](tail.tex) and [conditional double count](Shadow.lean) |

## The test for a unique maximum

If the largest set is unique then reflection fixes it, it spans the interval, and its size is even for $r>1$. Write $m,z$ for the numbers of **inclusion-maximal** sets at levels $r-1,r-2$. List all $(r-2)$-subsets of the maximum once and all one-point deletions of the $m$ maximal sets. Let $w$ count repetitions beyond the first occurrence of each entry. A top failure occurs exactly when

$$ z-w > r(r+1)/2 + (r+1)m + m^2. $$

The lower bounds $z\ge73559$ at 74 and $z\ge69760$ at 104 follow from the archived coefficients. [Singleton.lean](Singleton.lean) checks the algebra under the counting identity proved in [Proposition 4.1](census.tex). A route to infinitude still needs an infinite family and quantitative control of $z-w$. Descent alone does not fix the signs of the minors.

## Reproduce

From this directory run the offline checks with Python 3.9 or newer. The optional Atlas argument checks the original OpenMP, C++ and Zig receipts for the specified overlaps. In the Dossier, point it at an Atlas checkout.

```sh
python -B verify.py
python -B verify.py --atlas ../..
lean -j1 Rows.lean
lean -j1 Moment.lean
lean -j1 Shadow.lean
lean -j1 Singleton.lean
python -B figure.py
tectonic shape.tex
```

The four files use Lean 4.35.0 with only Init. The ten printed declarations in [axioms.txt](axioms.txt) use at most the standard axioms. The kernel checks signs and unimodality of the supplied data, plus specified implications. The enumeration, incidence hypotheses, variance estimate, Kruskal–Katona application, containers and exceptional-set estimates require the separate arguments in the paper.

For the independent bit-mask search use a C++20 compiler. The cap is 64. Capture standard output as an ASCII or UTF-8 CSV. The published run matches all 831 positive entries through 64 and checks the terminal zeros. The OEIS comparison below uses curl and five SHA-256 pins. With existing b-files replace `--fetch` by `--directory DIR`.

```sh
g++ -O3 -std=c++20 rows.cpp -o rows
./rows 64 > replay64.csv
python -B verify.py --replay replay64.csv
python -B build_rows.py --fetch --check
```

The expected [summary](summary.csv) SHA-256 is `326d67651182489185febcc4e3990c826df3d2eb290b09f44f08315192415afe`. Source digests are in [check_rows.py](check_rows.py). The plot rounds positions only.

## Sources, rights and credit

* Alois P. Heinz and Fausto A. C. Cariboni, [OEIS A334892](https://oeis.org/A334892), sets containing the last point. Add each row to the preceding complete row with zero extension. All 957 overlapping entries agree with [A334187](https://oeis.org/A334187). The cross-checks also use [A003002](https://oeis.org/A003002), [A051013](https://oeis.org/A051013) and [A262347](https://oeis.org/A262347). The OEIS Foundation and contributors retain their rights. The reconstructed data in `Rows.lean`, `summary.csv` and the derived figure are distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
* The Grok, Neon and Astra teams contributed prior work on the [Atlas](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9) and [Frontier Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/000051c7c03c74712412f69bf9639939962a1747). See ACOEF1, NW13F2, TL26F4 and the receipt paths in `verify.py`. The separate receipt at 104 gives $268^2-76618=-4794$. No arithmetic sign is inferred from a rounded ratio.
* The total-count result at logarithmic density one is prior work of [Pollard and OpenAI Codex](https://projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d) and [Yang](https://arxiv.org/abs/2611.39808). The paper supplies the coefficient-level argument. Priority is unverified. Directed by Alexander Stephen Donahue with AI-assisted work in Codex.
