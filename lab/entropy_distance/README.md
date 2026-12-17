# Counting progression-free sets by deletion distance to a matching

**Subsequent study · counting v1.2.0 · paper-only.** A [matching argument](../entropy_sharp/README.md) gives the sharp triple factor $\sqrt{304/343}$ and classifies equality. The formal proof still needs the decomposition for arbitrary unmatched triples. The sections below record the earlier branching result and its original scope.

[Paper](distance.pdf) · [LaTeX](distance.tex) · [Lean theorem](Main.lean) · [Eight-point certificate](CycleWitness.lean) · [Independent checks](checks.txt) · [Roadmap review, items 8–28](ROADMAP.md)

**12 December 2026 · item 26 · SP-43 / E1.** Alexander Stephen Donahue, Independent Researcher, Spokane, Washington. [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648). Unrefereed. Historical priority is unverified.

## Exact real bound · 17 December 2026

[Paper](real_endpoint.pdf) · [LaTeX](real_endpoint.tex) · [Lean](RealEndpoint.lean) · [Kernel replay](endpoint-axioms.txt)

**Proof-checked.** Write $a=1-2^{1-k}$ and $p=1-2^{-k}$. In the inequality below use
$$
g_k=\frac{1+\sqrt{1+8a^2}}{4p},\qquad g_3=\frac{2+\sqrt{22}}{7}.
$$
The expression minimizes the factor admitted by the branching test. The best universal factor is still unknown. This formalizes the limit argument from the [earlier supplement](threshold.pdf).

**Computer-assisted.** For the 524,288 induced triple hosts in $[0,19)$ the exact factor gives 246 strictly smaller integer upper bounds than $47789/50000$. No host violates the new bound. The [check](verify.py) expands the power in $\mathbb Z[\sqrt{22}]$ and uses integer square root after scaling the numerator.

## Rational bounds and the counting parameters

Let $I$ count independent subsets of a finite $k$-uniform hypergraph on $v$ vertices. Let $\tau$ be its minimum vertex cover size. Deleting a vertex discards all its incident edges. Let $t$ be the minimum number of deletions leaving pairwise disjoint edges. Write $u=2^{-k}$ and $p=1-u$.

**Proof-checked.** For $k\ge3$,

$$
\frac{I}{2^v}\le p^\tau g_k^t,\qquad
g_3=\frac{47789}{50000},\qquad
g_k=1-\frac{u(1-2u)}{3p^2}\quad(k\ge4).
$$

**Which intersection controls the estimate?** The [supplement](threshold.pdf) ([source](threshold.tex)) improves the original $239/250$ for triples. Let $x=pg$ with $0<g\le1$. For every $k\ge3$, the short-edge test and all intersection tests together reduce to

$$
2x^2\ge x+(1-2u)^2.
$$

The intersection of size one gives this exact condition. For triples the threshold of this proof is $(2+\sqrt{22})/7$. Lean checks the rational criterion and brackets the threshold between $95577/100000$ and $47789/50000$. The [formal extension](RealEndpoint.lean) now proves the real bound for every $k\ge3$. A factor below the threshold can still be valid by another argument.

The [packing upper bound](../entropy_e1/README.md) uses a smaller factor per pair of overlapping edges whose unions are disjoint across pairs. Both estimates apply, so take their minimum. The [deletion lower bound](../entropy_stability/README.md) uses $t$ with a baseline depending on the edge count. The [degree-cap estimate](../entropy_transfer/README.md) concerns a different asymptotic comparison.

**Refuted strengthening.** For triples, applying the packing factor $46/49$ per deletion fails on $U=\{0,1,2,3,7,9,11,18\}$. Its five progressions have $\tau=3$ and $t=2$.

$$
I/2^8=152/256=532/896>529/896=(7/8)^3(46/49)^2.
$$

The witness refutes a proposed substitution in this work. The published packing estimate remains valid. For every $k\ge3$ a sampled triangle encodes a five-cycle with the same obstruction. The manuscript proves that separated copies amplify the failure exponentially.

**Open.** For induced triple hosts the optimal universal deletion factor lies in $[\sqrt{304/343},(2+\sqrt{22})/7]$. The finite bound sharpens the comparison with induced hosts of maximum degree one in the regime specified in the paper. The all-length counting question E1 and the asymptotic formula in Erdős #142 remain open.

## What Lean checks

| Source | Scope |
|---|---|
| [Cover](../entropy_e1/Cover.lean), [Deletion](Deletion.lean) | Rank bound and branching with two lower bounds on the original constraints. Every shortened trace must be hit before a residual matching is accepted. |
| [Price](Price.lean), [Main](Main.lean) | Explicit rational factors, uniform independent-set inequality, strict five-cycle inequality for the block count |
| [RealEndpoint](RealEndpoint.lean) | `endpoint_iff` characterizes rational trial factors, `uniform_endpoint` proves the real inequality and `triple_endpoint` evaluates it for triples. |
| [Threshold](Threshold.lean) | `valid_iff_one` reduces the rational test to one quadratic. `triple_bound` proves the improved count. |
| [CycleWitness](CycleWitness.lean) | Complete enumeration and both minima for eight actual integers, using Lean's standard library |
| [Triangle](Triangle.lean) | The exact five positive-step progressions on the encoded triangle in every rank $k\ge3$ |
| [CycleCover](CycleCover.lean), [CycleCount](CycleCount.lean) | Minima and packing for six nonempty blocks, exact count of independent configurations in the prescribed block sizes |

The paper identifies the geometric points with the abstract blocks. The all-length transfer uses [Yang's manuscript](https://tianchi-yang.github.io/papers/counting-sets-without-arithmetic-progressions.pdf) and is paper-only. The finite Python tests do not certify any limiting statement.

## Replay

Use Lean 4.35.0 and the matching Mathlib checkout, with both Lean executables on PATH and Mathlib and its dependencies on LEAN_PATH. Keep the sibling file [Cover.lean](../entropy_e1/Cover.lean). Run from this directory with Python 3.10 or later.

~~~text
python -B replay.py
python -B verify.py
tectonic distance.tex
tectonic threshold.tex
tectonic real_endpoint.tex
~~~

[Replay](replay.py) builds all ten modules in a fresh directory with warnings treated as errors, checks dependency reports and invokes leanchecker for each module. See the [nine-module transcript](axioms.txt) from 12 December and the [five-module replay](endpoint-axioms.txt) for the real bound. The [independent program](verify.py) uses exact integer and rational arithmetic. It checks the scalar inequalities through 128, regenerates the triangles through 32 and scans all 524,288 hosts in the zero-based interval of length 19. Six violate the proposed substitution and none violate the improved bound.
