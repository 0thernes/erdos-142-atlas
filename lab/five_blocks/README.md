# Five blocks and uniform growth for progression-free intervals

Alexander Stephen Donahue · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Five-page paper](Five.pdf) · [LaTeX](Five.tex) · [Standalone Lean 4](Lower.lean) · [Exact tests](check_five.py) · [Output](checked.txt)

Write $r_k(n)$ for the largest size of a subset of $n$ consecutive integers containing no nonconstant arithmetic progression of length $k$.

## Sharp doubling when $k\ge4$

**Proof-checked · problem · 12 December 2026.** For all $k\ge4$ and $n\ge1$,

$$
r_k(2n)\ge r_k(n)+r_k(\lceil n/2\rceil)\ge\tfrac32 r_k(n).
$$

Set $b=\lceil n/2\rceil$. Pack a maximizer on the first $n$ sites and a second maximizer on the last $b$ sites of a $2n$-site interval. A crossing step is at least $n-b+1\ge b$. The third and fourth terms must lie together in the short block, where their distance cannot reach $b$. Cutting an $n$-site interval in half gives the second inequality. The values $r_4(2)=2$ and $r_4(4)=3$ give equality.

The theorems `halfBlock`, `doubleFour` and `sharpFour` settle the four-term case of [Atlas issue 7](https://github.com/0thernes/erdos-142-atlas/issues/7). **The proposed $5/4$ factor for triples remains open here.** The argument needs the fourth term.

## Growth below the golden ratio

**Proof-checked · gap.** Put $Q=2^j$ and $C_j=Q(1+2j+8j^2)$. For $k\ge3$ the theorem `fiveGrowth` gives

$$
55Qn+52m+1\le34Qm
\quad\Longrightarrow\quad
r_k(m)\le C_j\big(r_k(m)-r_k(n)\big).
$$

In particular `at809` proves this gain with $C_{13}=11{,}296{,}768$ whenever $500m\ge809n$. The shorter dilation $809/500=1.618$ is below the golden ratio. The [earlier proof](https://github.com/0thernes/erdos-142-atlas/tree/1e074cc720567a8f6304b9e83bd6b4cb2272246d/lab/interval_growth) supplied the extremal definition and the two-block inequality. This proof transfers small increments using distances that double on each side of the midpoint. Two transfers suffice. A fifth block fills a gap between four copies of a shorter optimizer.

**Derived · gap.** For each real $\lambda>55/34$ choose $2^j>52\lambda/(34\lambda-55)$. The [paper](Five.pdf) obtains a gain of at least $1/C_j$ relative to the larger maximum for every $m\ge\lambda n$, and gives the corresponding lower limit for $m=\lfloor\lambda n\rfloor$. The endpoint $55/34$, the doubling limit and the fixed-length asymptotic in [Erdős #142](https://www.erdosproblems.com/142) remain undecided by these arguments.

## Reproduction

Run with Lean 4.35.0 and Python 3.10 or newer in this directory.

~~~text
lean -j1 -DwarningAsError=true -o Lower.olean Lower.lean
python -B check_five.py
tectonic Five.tex
~~~

The formal proof uses the standard library. The [axiom reports](axioms.txt) cover the constructions, quantitative inequalities and sharpness example. Independent tests check the support intervals, parity and descent calculations and exact maxima for all six lengths from 3 through 8 on intervals up to 18 sites. The formal proof does not assume the test results. This AI-assisted preprint makes no claim of priority or peer review.
