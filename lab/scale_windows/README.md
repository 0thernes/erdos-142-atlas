# Dyadic density losses and maximal progression-free sets in intervals

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub 0thernes](https://github.com/0thernes)

[Atlas](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/scale_windows) · [Dossier](https://github.com/0thernes/erdos-142-frontier-dossier/tree/main/lab/scale_windows) · [Source identifiers](IDENTIFIERS.md) · [Roadmap audit, items 8–28](AUDIT.md) · [Lean reports](axioms.txt)

**12 December 2026 · Two unrefereed preprints.** Erdős 142 asks for an asymptotic formula for the largest progression-free subset of an interval. The formula remains open. These papers address two different questions about that problem.

## How small can a maximal set be?

[Read the paper](Slots.pdf) · [LaTeX](Slots.tex) · [Proof for the lower thresholds](Thin.lean) · [Two offsets](Two.lean) · [One offset](One.lean)

An inclusion-maximal free set is one to which no point can be added while preserving freedom. Write $m$ for its size in an interval of length $N$. The table lists inequalities proved in Lean. Each entry applies to every $k$ at least the specified threshold. In the last column the lower bound has leading constant one.

| Exponent $p$ | First threshold and inequality | Two offsets | One offset |
| --- | --- | --- | --- |
| $7/12$ | $k≥12$, $N+3m≤4m^{12/7}$ | $k≥14$, $N+m≤2m^{12/7}$ | $k≥20$, $m≥N^{7/12}$ |
| $24/41$ | $k≥24$, $N+7m≤8m^{41/24}$ | $k≥30$, $N+m≤2m^{41/24}$ | $k≥44$, $m≥N^{24/41}$ |
| $41/70$ | $k≥48$, $N+15m≤16m^{70/41}$ | $k≥62$, $N+m≤2m^{70/41}$ | $k≥92$, $m≥N^{41/70}$ |

**Proof-checked.** Starting with $(e_0,f_0)=(4,7)$, put $(e_{n+1},f_{n+1})=(2f_n,4f_n-e_n)$. The three families give $(N+(q-1)m)^{e_{n+1}}≤q^{e_{n+1}}m^{f_{n+1}}$ for all $n≥0$.

| Theorem | Minimum $k$ | $q$ |
| --- | --- | --- |
| [thinTower](Thin.lean) | $12·2^n$ | $4·2^n$ |
| [twoTower](Two.lean) | $16·2^n-2$ | $2$ |
| [oneTower](One.lean) | $24·2^n-4$ | $1$ |

The [determinant identity](Recurrence.lean) proves strict improvement at each stage. The limit $2-\sqrt2$ follows by solving the fixed-point equation in the paper. It is a limit of lower exponents as the thresholds increase. We do not obtain that exponent at a fixed length or prove optimality. The exponent iteration comes from [Katz and Tao](https://arxiv.org/abs/math/0102135). The construction realizes the projections with consecutive sites and controls every possible insertion position.

## Where must a failure of sharp counting appear?

[Read the paper](Windows.pdf) · [LaTeX](Windows.tex) · [Finite inverse theorem](Inverse.lean) · [Unconditional finite specialization](Product.lean)

Write $G_j=\log(2^j/r_k(2^j))$, $d_j=G_{j+1}-G_j$ and $c_j=d_j-d_{j+1}$.

**Proof-checked.** The actual finite extremum is defined over the powerset in [Prime.lean](Prime.lean). Exact residue bounds, a prime-product overlap test and [interval tiling](Bridge.lean) give the explicit scarcity test in the paper. If it holds, sufficiently large loss must occur in a longer block or $c_j$ must exceed a computable threshold nearby. The [padded product](Product.lean) removes the first alternative for a specified block bound. [Curvature.lean](Curvature.lean) proves quantitative localization under a uniform block budget. The scarcity input is a sufficient inequality, not a claim that an infinite family of scarce sets exists.

**Paper only.** The one-sided window ending at the next dyadic endpoint bounds the excess log count and forces many progressions in larger hosts. A fixed relative counting excess forces a positive $c_j$ of order at least $(\log\log N)^{-1-u}$ nearby, where $u=1/(1-1/\lceil\log_2 k\rceil)$. The external construction estimate and container argument, exceptional-scale count and scalar example are outside the Lean proof. The required decay of $c_j$ for the actual extremal function remains open. The scalar example tests the method and gives no counterexample to the counting conjecture.

## Reproduce the checks

Use Python 3.12 and Lean 4.35.0 via elan. Run these commands in the directory containing this file. The first command needs no Mathlib. The second rebuilds both papers' Lean modules with a local Mathlib checkout at [56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its library and dependencies already built or populated by `lake exe cache get`.

```text
python replay.py --core
python replay.py --mathlib /path/to/mathlib4
python -B stress.py
python -B saturation_test.py
python -B flexible_test.py
python -B one_test.py
tectonic Slots.tex
tectonic Windows.tex
```

The 21 modules have 72 printed dependency reports. The replay copies sources into a temporary directory, compiles with warnings as errors and compares the printed axiom reports. The allowed dependencies are `propext`, `Quot.sound` and `Classical.choice`. This package is separate from the Dossier's historical 132-theorem suite.

| Independent integer check | Observed coverage |
| --- | --- |
| [Prime budgets](stress.py) | 163,835 subsets and 6,717,235 prime-family tests, including 1,159,826 with positive left side |
| [Full set of offsets](saturation_test.py) | 17,402 maximal sets and 29,178 stage inequalities |
| [Restricted and paired offsets](flexible_test.py) | 10,983 maximal sets, 20,997 restricted and 11,200 two-offset inequalities |
| [Single offset](one_test.py) | 28,501 maximal sets, 57,516 inequalities and 154,251 reconstructed witnesses |

These populations overlap. Finite tests check implementations and boundary cases. The universal bounds come from the proofs. The largest boundary-only cases in the first two saturation scripts have $N≤2$. The exact test ranges appear in the scripts.

## Provenance

[PathBound.lean](PathBound.lean) and [Six.lean](Six.lean) come from [the item 20 library](https://github.com/0thernes/erdos-142-atlas/tree/ab59e43cc38cdfc2b77c0c1dcc4d87bd945ab9bd/lab/saturation_powers). The manuscripts cite their mathematical inputs. Codex agents assisted with discovery, drafting, formalization and testing. Priority and peer review have not been established. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
