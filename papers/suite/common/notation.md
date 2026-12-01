Table: Notation for the whole series. This table is the canonical symbol list of the atlas; the prose and glyph conventions (when to write ≤ or `\le`, claim wording, rounding, register ids) are in `docs/NOTATION.md`. Definitions are in [P1, §3].

| symbol | meaning |
|---|---|
| $[N]$ | $\{1,\dots,N\}$ |
| $k$-AP | a set $\{a,a+d,\dots,a+(k-1)d\}$ of $k$ integers with common difference $d\ge1$ |
| $r_k(N)$ | largest size of a $k$-AP-free subset of $[N]$ (Erdős #142 asks for its asymptotics) |
| $\alpha_k(N)$ | the density $r_k(N)/N$ |
| $f_{k,D}(n)$, $f_D(n)$ | largest number of ones in a 0/1 word of length $n$ with no $k$ ones in progression with difference $1\le d\le D$; $f_D=f_{3,D}$ |
| $\beta_k(D)$ | bounded-difference density $\lim_{n\to\infty}f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n$ (P1 Lemma 5.1); the map $D\mapsto\beta_k(D)$ is the *D-flow* |
| $\sigma(w)$, $p/q$, $M$ | certificate score $q\cdot\#\text{ones}(w)-p\,\lvert w\rvert$, target density, maximal score: $q\,f_{k,D}(n)\le pn+M$ |
| $\operatorname{cap}_3(\mathbb Z_n)$ | largest size of a subset of $\mathbb Z/n\mathbb Z$ with no nontrivial 3-AP (A304884) |
| $I_3(N)$, $T(N,j)$ | number of 3-AP-free subsets of $[N]$; number of those with $j$ elements (A051013, A334187) |
| $Z_N(z)$ | independence polynomial $\sum_j T(N,j)z^j$ of $H_3(N)$ |
| $H_3(N)$ | 3-uniform hypergraph on $[N]$ whose edges are the 3-APs |
| $\mathrm{SA}_1(N)$ | first-round Sherali–Adams value on $H_3(N)$ |
| $\mathrm{SA}_1^{+}(N)$ | first PSD lift ($\mathrm{SA}_1$ plus a PSD moment matrix); written $G(N)$ before v0.5.0, renamed because `docs/NOTATION.md` uses $G_k(N)$ for the defect |
| $G_k(N)$ | defect $\log(N/r_k(N))$ |
| $e_3(N)$ | normalized defect exponent $\log G_3(N)/\log\log N$; Raghavan's preprint and the construction lower bound give $1/6\le\liminf e_3\le\limsup e_3\le1/2$ |
| $U(N)$ | pure linear second-round Sherali–Adams value, also written $\mathrm{SA}_{R2}(N)$ |
| $L_2(n)$ | order-two Lasserre (Boolean SoS of degree 4) value |
| $s_k(N)$ | least size of an inclusion-maximal $k$-AP-free subset of $[N]$ |
| $H_m$ | Heisenberg group over $\mathbb Z/m$, of order $m^3$ (subscript only, no argument; not the hypergraph $H_3(N)$) |
| $\log$ | natural logarithm; $\log_2$ when base 2 is meant |
| $f\sim g$, $f=o(g)$, $f=O(g)$, $f\asymp g$ | $f/g\to1$; $f/g\to0$; $\lvert f\rvert\le Cg$ eventually; $f=O(g)$ and $g=O(f)$ |
| $x\approx0.4194$ | decimal shown to the printed digits; upper bounds are rounded up and lower bounds down |
| E$nn$, OI$nn$, CP$nn$, AX$nn$, GR$nnn$ | erratum, sweep item, conflict, owner-only action (in `grok-dossier/alex_only.tsv`; `FINDINGS.tsv` reuses the AX prefix for research rows, see MC33), Grok findings row |
