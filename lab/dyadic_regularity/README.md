# Dyadic oscillation and simultaneous regularity of progression-free sets

**12 December 2026 · Alexander Stephen Donahue**
Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Roadmap 8–28](ROADMAP.md) · [Paper](paper.pdf) · [LaTeX](paper.tex) · [Joint theorem](Uniform.lean) · [Dependency reports](axioms.txt) · [Finite checks](finite.txt)

For $k\ge3$ let $r_k(n)$ be the largest size of a subset of $[0,n)$ avoiding nonconstant $k$-term arithmetic progressions. Put $\delta(n)=r_k(n)/n$ and $F(j)=-\log\delta(2^j)$. Write $\Omega(j)$ for the largest value of $|\delta(n)/\delta(m)-1|$ for $m,n$ in $[2^j,2^{j+1}]$.

## What is proved

**DR1 · gap · proof-checked.** For every $J,H\ge0$, writing $\Delta=F(J+H)-F(J)$,

$$
\Delta\le\sum_{j=J}^{J+H-1}\Omega(j)\le16+48\Delta.
$$

[ShellSum.lean](ShellSum.lean) also gives the discrepancy of near extremizers on arithmetic segments. The first moment for bounded steps loses no logarithm and covers the entire shell. The earlier [single-scale estimate](https://github.com/0thernes/erdos-142-atlas/blob/330c4ca/SCALE_COMPARISON.md) treated dyadic lengths.

**DR2 · gap · proof-checked.** For any $s>0$ one exceptional set suffices. Every block of $H\ge1$ indices contains at most $2(16+48(\log 2+F(H-1)))/(s\log 2)$ exceptional indices. On every other shell, simultaneously for every length $n$ in that shell and $1\le t\le n$,

$$
|\log\delta(t)-\log\delta(n)|\le s\log(4n/t).
$$

The same bound gives $|X\cap P|/r_k(n)\le 4^s(t/n)^{1-s}$ for any free set $X$ and any arithmetic segment $P$ of $t$ terms with positive step. See [Power](Power.lean), [Uniform](Uniform.lean), [Maximal](Maximal.lean) and [Product](Product.lean). For $0<s<1$ the [finite entropy inequality](Entropy.lean) controls the sum of the positive deviations on arithmetic segments.

**DR3 · gap · proof-checked.** [Curvature.lean](Curvature.lean) gives the exact scalar maximum of an initial loss when every block sum and every one-step decrease have specified upper bounds. For a proposed initial value $x$, test the sequence obtained by subtracting all preceding allowed decreases and clipping at zero. If this sequence exceeds a block budget, every admissible sequence starting at $x$ would exceed it. The [paper](curvature.tex) explains the application to interval and bounded-difference densities.

**DR4 · error · proof-checked.** [Cutoffs.lean](Cutoffs.lean) verifies the finite inclusion behind $\beta_5(26)\le\beta_5(25)$. The older display had the order reversed. This correction changes neither numerical endpoint proof.

## Implications and limits

**Derived.** With $\alpha=1/\lceil\log_2 k\rceil$, [O'Bryant, Corollary 1](https://arxiv.org/pdf/0811.3057#page=2) gives $F(h)\ll_k (1+h)^\alpha$. On all but $o(H)$ shells in any $H$-block, extremizers have total variation $o(1)$ from the uniform masses on **every** partition into at most $q_H$ arithmetic segments if $\log(4q_H)=o(H^{1-\alpha})$. This includes all residue partitions up to that modulus. The normalization, entropy corollary and limiting arguments are in [scale.tex](scale.tex). The use of the external lower bound, the limiting cutoff application and the real-variable optimization in the scalar model are paper arguments.

**Open.** The inequalities permit rare shells with large losses. They do not give an all-length equivalent, an improved exponent for $r_k$, or an all-scale limit for $\beta_k(2D)/\beta_k(D)$. [Erdős #142](https://www.erdosproblems.com/142) remains open. The sharpness example concerns the scalar constraints alone. This AI-assisted work builds on the collaborative Atlas and Frontier Dossier. It has no peer review or claim of priority.

## Reproduce

Use Python 3.10 or later, Lean 4.35.0 via elan, and an already built [Mathlib checkout at 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with dependencies. In this directory run

~~~sh
python -B replay.py --mathlib /path/to/mathlib4
python -B check.py
tectonic paper.tex
~~~

The replay rebuilds the eleven modules in a temporary directory. It treats warnings as errors, checks source hashes and matches the dependency reports. The permitted dependencies are the standard Lean principles of propositional extensionality, classical choice and quotient soundness. The modules lie outside the Dossier's separate zero-Mathlib count. The [independent checks](check.py) use integer and rational arithmetic, enumerate $k=3,4,5$ through length 16 and include strict overshoot tests. They cannot establish a universal estimate.
