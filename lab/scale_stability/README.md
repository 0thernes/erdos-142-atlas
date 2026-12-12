# Five-term constructions and density stability

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · 12 December 2026

[Five-term paper](FiveTerms.pdf) · [Source](FiveTerms.tex) · [Stability paper](Stability.pdf) · [Source](Stability.tex) · [Roadmap 8–28 audit](audit.md) · [Replay](replay.py) · [Dependencies](axioms.txt) · [Results](checks.txt)

These unrefereed manuscripts address [Erdős problem 142](https://www.erdosproblems.com/142). They give an explicit construction and a test of regularity. The asymptotic equivalent and the pointwise regularity question remain open. OpenAI Codex agents assisted with the search, mathematics, verification and typesetting. Priority is unverified.

## A lower bound for five terms

Write $r_k(N)$ for the maximum size of a subset of $\{0,\ldots,N-1\}$ containing no $k$-term arithmetic progression of positive step. For positive odd $s$, $q=15s$, $m\ge2$, $d,t\ge0$ and $q^d\le N$, [Five.five_bound](Bound.lean) proves

$$
(9s)^d\lceil m/4\rceil^t\le(d+1)(tm^2+1)(dq^2+m^t+1)r_5(N).
$$

The digit bands $[2s,7s)$ and $[11s,15s)$ retain exactly three fifths of the alphabet. Two types of modular progression cause wrapping after doubling. Each has positive cost in the same direction. Fixing the total number of high labels forces zero cost at every prefix. Consecutive prefixes recover the doubled digits without assuming that the original digits have no carries.

The paper optimizes the inequality. For $L=\log_2 N$, $C=6(\log_2(5/3))^{1/3}=5.4195969\ldots$, it gives $r_5(N)\gg N L^{-2/3}2^{-C L^{1/3}}$. A separate concentration argument improves the prefactor to $L^{-1/3}$. The leading coefficient decreases from [P11](https://github.com/0thernes/erdos-142-atlas/tree/67c2af88159e6f832abea4c5171dfdab79c2d6e4/lab/p11_staircase)'s 5.517446 and [O’Bryant](https://arxiv.org/abs/0811.3057v3)'s 6. [Hunter, §5.2](https://arxiv.org/pdf/2401.16106v3#page=11) previously announced a saving. No global record is claimed.

## A criterion for slow variation

For each $2^j\le N\le2^{j+1}$, let $A$ be progression-free with $|A|\ge B r_k(N)/(B+1)$, where $B=2^b$. Test a union $P$ of at most $2^h$ disjoint arithmetic progressions of any positive steps. Maximize the positive part of

$$
\frac{|A\cap P|}{|A|}-\frac{|P|}{N} - \left(1-\frac{|A|}{r_k(N)}\right)
$$

over all these choices, giving $D_j$. Put $d_j=r_k(2^j)/2^j$ and $\theta_j=1-d_{j+1}/d_j$. For fixed $b,h$, [Stability.slow_iff_stable](Equivalence.lean) identifies vanishing excess discrepancy with uniform slow variation of $r_k(N)/N$ over bounded dilations. The formal test even allows lists whose total occupancy does not exceed $|A|$, summing lengths and counting multiplicity. The converse uses only single disjoint prefixes. There is a quantitative comparison for $J\ge\max(b,h)$.

$$
\frac1{2B}\sum_{i=J}^{J+H-1}\theta_i
\ \le\ \sum_{j=J}^{J+H-1}D_j
\ \le\ 4+(2h+10)\sum_{i=J-h}^{J+H-1}\theta_i .
$$

The paper derives the uniform mean bound $O_k((1+h)(H+h)^{1/\lceil\log_2 k\rceil}/H)$ using the padded product and O’Bryant. A vanishing mean permits isolated exceptional scales. Already at $k=4,N=5$ the optimizer $\{0,1,2,4\}$ has discrepancy $3/20$ on $\{0,2,4\}$ with $\theta_2=0$. The recurrence in [Dyadic.lean](Dyadic.lean) retains the needed earlier losses.

## Verification and boundaries

| Scope | Evidence |
|---|---|
| Actual interval maximum, attainment, padding and cell restriction | [Extremal](Extremal.lean) |
| Outer labels, prefix lifts, inner construction, cardinality via colour and rank | [Five](Five.lean), [Outer](Outer.lean), [FiveTransfer](FiveTransfer.lean), [Inner](Inner.lean), [Packing](Packing.lean), [Bound](Bound.lean) |
| Simultaneous error and its sum, reverse mesh, density variation | [Dyadic](Dyadic.lean), [Decay](Decay.lean), [Variation](Variation.lean), [Bridge](Bridge.lean), [Equivalence](Equivalence.lean) |
| Real circle cases and finite examples | [Exact projection](check_five.py) and [finite scale tests](check_scales.py) |
| Optimal density 3/5 for two intervals, doubling and arbitrary independent rows with equal column label totals | [Integer polytope search](optimal_five.py), computer-assisted. Correlated prefix tests alone and more general alphabets are outside this upper bound. |
| Asymptotic optimizations, concentration, logarithmic restatement and uniform mean | Mathematical proofs in the papers, outside the Lean declarations |

Run the following from this directory with Python 3.9 or newer, elan and the Lean 4.35.0 toolchain. The optional last two commands rebuild the papers with Tectonic.

~~~sh
python -B replay.py
tectonic FiveTerms.tex
tectonic Stability.tex
~~~

The runner uses a fresh temporary directory and the standard library, enables warnings as errors, compares all 35 printed dependency reports against [axioms.txt](axioms.txt), runs leanchecker and repeats the three Python checks. Only propext, Classical.choice and Quot.sound are permitted. The package is independent of the repositories’ legacy theorem counts. The [roadmap audit](audit.md) is a review of earlier pinned source records. These checks do not replay all 21 previous projects.
