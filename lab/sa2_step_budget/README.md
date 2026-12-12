# How many common differences suffice at round two for three-term progressions?

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes) · 12 December 2026

[Paper](StepBudget.pdf) · [LaTeX](StepBudget.tex) · [Standalone Lean 4 proof](StepBudget.lean) · [Dependency reports](axioms.txt) · [Independent checks](check.py) · [Roadmap audit, angles 8–28](Roadmap.md) · [Identifiers](IDENTIFIERS.md)

## The answer for three terms

**SB1 · gap · proof-checked.** On the sites $0,\ldots,N$, keep all translates of each chosen three-term progression step. Write $U_N(S)$ for the maximum of the mean singleton occupancy in the pure linear second Sherali–Adams relaxation. A budget $b$ counts the allowed number of distinct positive steps through $N$. There is a single set $S$ obeying

$$
|S\cap[1,N]|\le b(N)\quad\text{for every }N,
\qquad U_N(S)\longrightarrow6/13
$$

if and only if $b(N)\to\infty$. No monotonicity is required. A budget of 100 steps at arbitrarily large cutoffs fails, however large it is elsewhere. A budget tending to infinity arbitrarily slowly works with a suitable choice of steps. The assertion is existential. It gives no guarantee for arbitrary sets of that size.

**SB2 · gap · proof-checked.** Even if the steps are chosen separately at each cutoff, any list of at most $m$ steps gives

$$
U_N(S)\ge \frac6{13}+\frac{1}{1300000\,((4m+4)100^m)^2}.
$$

The proof places all selected steps on a circle, separated from zero and short enough to use line coordinates locally. A quadratic perturbation of the moments needs a correction for triples whose gaps are in the ratio $1:3$. The identity placement yields the additional lower bound $6/13+1/(1300000(50N+51)^2)$ even with every step present. Neither numerical constant is claimed optimal.

These results resolve the bounded-count question for triples in the [earlier paper](https://github.com/0thernes/erdos-142-atlas/blob/4994e93e6159453e48b01e5086cbbbbb05148b1b/lab/sa2_sparse_steps/IntervalRate.pdf). The [full interval limit](https://github.com/0thernes/erdos-142-atlas/blob/45a8987c0596feee4385531c4fed1047c25d05c6/lean/SA2ExactLimit.lean) is prior work. The standalone source rechecks that input and proves both directions. The gap is in the relaxation. The asymptotic formula for $r_k(N)$, the optimal dependence on $m$, and the extension of necessity to $k>3$ remain outside this result. Priority beyond the cited work is unverified.

## Reproduce

Use Lean 4.35.0 and Python 3.9 or newer. No Mathlib checkout or numerical solver is required.

```text
python -B replay.py
```

Alternatively, pass an absolute path to the Lean executable as the first argument. The individual commands are

```text
lean -j1 -DwarningAsError=true StepBudget.lean
python -B check.py
tectonic -X compile StepBudget.tex
```

**SB3 · concern · verified.** [The replay](replay.txt) compares the complete Lean output against [48 dependency reports](axioms.txt) and the Python output against [the exact record](check.json). The Python test constructs unsigned circle distances and expands all ordered words of zero, one and two literals directly. Six examples cover 224,846 atoms, 86,544 lifted edge rows and 1,404,400 variable bounds. Four deliberate corruptions are rejected. Omitting the quarter correction breaks the row on $(0,2,4)$ pinned by $X_0(1-X_1)$. [SHA-256](SHA256SUMS) covers both the inputs and outputs.

## Proof map

| Declaration in `BoundedStep` | What to inspect |
|---|---|
| `Sparse`, `realize` | The Atlas moment constraints with the edge quantifiers restricted to the selected steps. All four signs of two distinct pins, single pins and repeated-site reductions are checked. |
| `adaptive_gap`, `interval_gap` | Existence of explicit feasible integer-scaled tables with positive denominator and the advertised excess. |
| `necessary`, `adaptive_necessity` | The finite obstruction and its consequence for a different step predicate at every cutoff. |
| `blocks`, `restrict_ap`, `block_upper` | Construction of one set for a divergent budget and the upper bound by averaging translated progressions. |
| `budget_iff` | The complete equivalence. The limit uses attainable lower bounds and eventual bounds $6/13+2/q$ for all integers $q\ge1$. |

Each of the four main theorem reports lists only `propext`, `Classical.choice` and `Quot.sound`. The paper explains passage from integer-scaled tables to the real linear program via its rational vertices. The accompanying code reuses the cited project proofs under Apache-2.0. OpenAI Codex agents assisted with exploration, formalization, verification and manuscript preparation.
