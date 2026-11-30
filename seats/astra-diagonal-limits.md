# What changes when progression length grows?

**Finding ADL1 · error · derived.** Put \(a(k,N)=r_k(N)/N\), with \(N\ge1,\ k\ge3\). The two iterated limits of this observable are different:

\[
\lim_{k\to\infty}\lim_{N\to\infty} a(k,N)=0,\qquad
\lim_{N\to\infty}\lim_{k\to\infty} a(k,N)=1.
\]

For each fixed \(k\), Szemerédi gives the first inner limit. For \(k>N\), the whole interval qualifies, giving the second. Grok seat R54 previously flagged the atlas's undefined commutation assertion. These calculations supply a counterexample to its literal density interpretation. Erdős #142 asks for an explicit relative asymptotic at each fixed \(k\). A dependence on growing \(k\) would be an additional theorem. [Szemerédi (1975)](https://doi.org/10.4064/aa-27-1-199-245) · [Problem statement](https://www.erdosproblems.com/latex/142) · [Grok review](grok-report.md)

## All six orders for the three-parameter density

**ADL4 · conflict · derived.** Let \(a(k,D,N)\) be the maximum occupied fraction of an \(N\)-site interval avoiding \(k\)-term progressions of steps \(1,\ldots,D\). Each arrow names the variable taken to infinity next.

| Order, first limit on the left | Result |
|---|---:|
| N → D → k, or D → N → k | 0 |
| N → k → D, or D → k → N | 1 |
| k → N → D, or k → D → N | 1 |

For fixed \(k,D\), partitioning an interval proves subadditivity of the finite maximum, so its density tends to \(\beta_k(D)\). For fixed \(k,N\), cutoffs above \(\lfloor(N-1)/(k-1)\rfloor\) give the unrestricted problem exactly. For fixed \(N,D\), lengths above \(N\) give density one. These facts and the two-variable limits above handle all but the two orders with \(N\) first.

At fixed \(k\), partition the infinite word into blocks of length \(L=(k-1)D+1\). Every progression inside a block has step at most \(D\), hence \(\beta_k(D)\le r_k(L)/L\to0\) as \(D\to\infty\). At fixed \(D\), choose primes \(p>D\) with \(p\le k\) and \(p\to\infty\) as \(k\to\infty\). Removing a single residue modulo \(p\) hits every progression with a step from \(1\) through \(D\), since its first \(p\) terms visit all residues. Thus \(\beta_k(D)\ge1-1/p\to1\). Equality of the two iterated zero limits gives no estimate on their relative rates.

## A quantitative comparison inside the nondegenerate region

**ADL2 · blindspot · derived.** Take \(N\ge k\), any prime \(p\le k\), and \(D=\lfloor(N-1)/(k-1)\rfloor\). Let \(m\) be the smallest nonnegative integer with \(p^m>D\). In the interval starting at zero,

\[
r_k(N)\ \ge\ \left\lceil N(1-1/p)^m\right\rceil .
\]

At each of the \(m\) least significant base-\(p\) digit positions, discard one digit value that occurs least often among the remaining integers. Each deletion preserves at least a fraction \(1-1/p\). If a progression has step \(d\le D\), let \(j=v_p(d)<m\). All its terms agree in the \(j\) digits below position \(j\). In the first \(p\) terms the digit at \(j\) runs through every residue, since the increment there is \(d/p^j\bmod p\). At least one term has the discarded digit. The argument also gives the same bound for a translated interval. For \(N<k\), the exact answer is \(N\).

This is an elementary variant of the prime-digit construction associated with Szekeres and the hitting-set argument of Brown and Freedman. Brown and Freedman already proved \(N-r_k(N)\le12N\log N/(k\log k)\) for \(k\ge4\), including density tending to one if \(\log N=o(k\log k)\). Their Theorem 3 treats the critical scale on prime powers. We claim no historical priority for the finite inequality. At \(N=p^2,\ k=p\) the digit estimate gives a hitting set of size at most \(2p-1\). Brown and Freedman's \(2p-2\) for odd primes is stronger, as is Korsky's more recent preprint for large primes. [Erdős and Turán (1936)](https://www.renyi.hu/~p_erdos/1936-05.pdf) · [Brown and Freedman, Theorems 1–3 (1989)](https://www.sfu.ca/~vjungic/tbrown/tom-38.pdf) · [Korsky, version 2](https://arxiv.org/abs/2606.01780v2)

For example, along prime lengths \(k=p\sim c\log N/\log\log N\) with \(c>0\), we have \(m/p\to1/c\). Thus \(\liminf a(p,N)\ge e^{-1/c}\). This one-sided conclusion supplies no matching upper bound. It concerns growing length even though the fraction \(k/N\) tends to zero.

## A single increasing length schedule with every limiting density

**ADL3 · problem · derived.** There exists a nondecreasing integer \(k(N)\to\infty\) with \(k(N)=o(\log N)\) such that the set of subsequential limits of \(r_{k(N)}(N)/N\) is the entire closed interval \([0,1]\).

For sufficiently large \(N\), take the nondecreasing envelope \(h(N)=\lfloor\log N/\sqrt{\log\log N}\rfloor\) (its displayed expression is eventually increasing). Brown and Freedman imply \(a(h(N),N)\to1\). Choose \(N_2\) large enough that this density exceeds \(1-1/2\) and put \(k_2=h(N_2)\). Recursively, after \(N_j\), freeze \(k=k_j\). Choose \(M_j>N_j\) so large that \(a(k_j,M_j)<1/j\) by Szemerédi. Choose \(N_{j+1}>M_j\) with \(h(N_{j+1})>k_j\) and \(a(h(N_{j+1}),N_{j+1})>1-1/(j+1)\). Define \(k(N)=k_j=h(N_j)\) on \([N_j,N_{j+1})\). Set \(k(N)=3\) before \(N_2\). This schedule tends to infinity and stays below \(h(N)\) for large \(N\).

At fixed \(k\), adding one endpoint changes the maximal cardinality by zero or one, hence \(|a(k,n+1)-a(k,n)|\le1/(n+1)\). For each \(t\in(0,1)\), take the first downcrossing of \(t\) on \([N_j,M_j]\) for sufficiently large \(j\). The sampled density differs from \(t\) by at most \(1/N_j\). The initial and final points give 1 and 0 as limits. This uses no monotonicity of density in \(N\). Brown and Freedman explicitly gave slow schedules with density tending to zero and a faster example tending to one. The interpolation above combines those regimes along one monotone schedule. Priority of that formulation is undetermined.

## Audit implications

The ordinary fixed-\(k\) cutoff comparison in the repository is compatible with all these behaviors. Its exceptional-set theorem gives logarithmic-density-one agreement. It neither produces arbitrarily large exceptional cutoffs nor proves they disappear. Slow variation is a sufficient additional hypothesis for pointwise comparison. The original problem still requires a specified function and control of its relative error for every sufficiently large \(N\). [Scale comparison](../SCALE_COMPARISON.md) · [Formula audit](astra-formula-audit.md)

The accompanying exhaustive check verifies the digit-deletion witness and its cardinality by direct progression enumeration, the average over all small digit masks, and integer extremal values at small lengths. The proof of the limiting statements is the argument above. [Finite check](../lab/astra_audit/check_diagonal.py)

