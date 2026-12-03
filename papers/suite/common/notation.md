Table: Notation for the whole series. This table is the canonical symbol list of the atlas; the prose and glyph conventions (when to write ≤ or `\le`, claim wording, rounding, register ids) are in `docs/NOTATION.md`. Definitions are in [P1, §3].

| symbol | meaning |
|---|---|
| $[N]$ | $\{1,\dots,N\}$ |
| $k$-AP | a set $\{a,a+d,\dots,a+(k-1)d\}$ of $k$ integers with common difference $d\ge 1$ |
| $r_k(N)$ | largest size of a $k$-AP-free subset of $[N]$ (Erdős #142 asks for its asymptotics) |
| $\alpha_k(N)$ | the density $r_k(N)/N$ |
| $f_{k,D}(n)$, $f_D(n)$ | largest number of ones in a 0/1 word of length $n$ with no $k$ ones in progression with difference $1\le d\le D$; $f_D=f_{3,D}$ |
| $\beta_k(D)$ | bounded-difference density $\lim_{n\to\infty}f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n$ (P1 Lemma 5.1); the map $D\mapsto\beta_k(D)$ is the *D-flow* |
| $\sigma(w)$, $p/q$, $M$ | certificate score $q\cdot\#\text{ones}(w)-p\,\lvert w\rvert$, target density, maximal score: $q\,f_{k,D}(n)\le pn+M$ |
| $\operatorname{cap}_k(\mathbb{Z}_P)$ | largest size of a subset of $\mathbb{Z}/P\mathbb{Z}$ with no nontrivial $k$-AP ($k=3$ is A304884; for $k=6$, $\sup_{P\ge 8}\operatorname{cap}_6(\mathbb{Z}_P)/P\le 2/3$) |
| $\alpha_k(G)$, $\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)$ | largest size of a subset of a finite group $G$ avoiding nontrivial right-power progressions $a,ad,\dots,ad^{k-1}$ (complete 11/11 order-64 abelian atlas, 5-group Order-64 Commutator Rigidity Staircase $36>34>32$, $Q_8\times Q_8=28$, $H_m$, dihedral $D_{2n}$, dicyclic $Q_{4n}$, extraspecial $E_d^\pm$, and 51-group order-32 non-abelian atlas); $\alpha_k^{\mathrm{anti}}(\mathbb{Z}_n)$ is the maximum subset avoiding anti-progressions (used in $\alpha_4(Q_{4n})=\alpha_4(\mathbb{Z}_{2n})+\alpha_4^{\mathrm{anti}}(\mathbb{Z}_{2n})$) |
| $m_3(\mathrm{AG}(3,q))$ | maximum size of a 4-point-collinearity-free cap in the 3-dimensional affine space over $\mathbb{F}_q$ ($\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$) |
| $I_3(N)$, $T(N,j)$, $\rho(N)$ | number of 3-AP-free subsets of $[N]$; number with $j$ elements (A051013, A334187); top-coefficient log-concavity ratio $\rho(N)=T(N,r_3-1)^2/(T(N,r_3-2)\,T(N,r_3))$ ($\rho<1$ fails; for example, $\rho(104)=0.937430$) |
| $Z_N(z)$ | independence polynomial $\sum_j T(N,j)z^j$ of $H_3(N)$ |
| $H_k(N)$ | $k$-uniform hypergraph on $[N]$ whose edges are the nonconstant $k$-APs ($H_3(N)$ for triples) |
| $\mathrm{SA}_t(H_k(N))$, $B(m,n)$, $R(k,r)$ | round-$t$ Sherali–Adams linear relaxation of $H_k(N)$ (for $t=1$, exact limit $(k-1)^2/(k^2-k+1)$) and Rook-Placement polynomials on $m\times n$ Følner grids giving exact $\mathrm{SA}_2(H_4)/N\to 21/34$, $\mathrm{SA}_2(H_5)/N\to 52/73$, and strict $\mathrm{SA}_3(H_3)/N\le 8/19 < 6/13$ |
| $\mathrm{SA}_1^{+}(N)$ | first PSD lift ($\mathrm{SA}_1$ plus a PSD moment matrix); written $G(N)$ before v0.5.0, renamed because `docs/NOTATION.md` uses $G_k(N)$ for the defect |
| $G_k(N)$ | defect $\log(N/r_k(N))$ |
| $e_3(N)$ | normalized defect exponent $\log G_3(N)/\log\log N$; Raghavan's preprint and the construction lower bound give $1/6\le\liminf e_3\le\limsup e_3\le 1/2$ |
| $U_{\mathrm{full}}(N)$, $U(N)$ | full pure linear second-round Sherali–Adams value on $H_3(N)$ (also written $\mathrm{SA}_{R2}(N)$); exact zero-gap limit $\lim_{N\to\infty}U_{\mathrm{full}}(N)/N = 6/13$ (Q6 closed) |
| $L_2(n)$, $L_t^+(G)$ | order-2 (degree-4 Boolean SoS) and order-$t$ PSD Lasserre relaxation values; $L_2(H_3(N))\ge N^{2/3}/2$ ($N\ge 1000$) and strict $L_3^+(\mathbb{Z}_{13}) < L_2^+(\mathbb{Z}_{13})$ |
| $s_k(N)$, $E_{1,1}(A)$, $E_{2,1}(A)$ | least size of an inclusion-maximal $k$-AP-free subset of $[N]$ and asymmetric additive energies bounding $(N-\lvert A\rvert)^2\le 16\lvert A\rvert\max(E_{1,1}(A), E_{2,1}(A))$ for $k\ge 4$ ($s_3(N)=\Theta(\sqrt{N})$, $s_k(N)/\sqrt{N}\to\infty$ for $k\ge 4$, exact $s_4(1\text{--}46)$ + 30/30 LRAT, prime-base $s_5(43^t)\le 20^t < N^{4/5}$) |
| $M_{\mathrm{MF}}(k)$, $M_{\mathrm{BF}}(k)$ | Maker-first and Breaker-first $k$-AP Maker–Breaker thresholds on $[N]$ ($k=3$: $5/10$; $k=4$: $13/17$; $k=5$: $M_{\mathrm{MF}}(5)=28$, $31\le M_{\mathrm{BF}}(5)\le 37$); paired with strict Avoider–Enforcer parity monotonicity and quadruple $k=4$ oscillation (10–15 AF / 11–16 EF) |
| $H_m$, $D_{2n}$, $Q_{4n}$, $E_d^\pm$ | Heisenberg group over $\mathbb{Z}/m\mathbb{Z}$ (order $m^3$, subscript only; not $H_k(N)$), dihedral group, generalized quaternion/dicyclic group, and extraspecial 2-group |
| $\log$ | natural logarithm; $\log_2$ when base 2 is meant |
| $f\sim g$, $f=o(g)$, $f=O(g)$, $f\asymp g$ | $f/g\to 1$; $f/g\to 0$; $\lvert f\rvert\le Cg$ eventually; $f=O(g)$ and $g=O(f)$ |
| $x\approx 0.4194$ | decimal shown to the printed digits; upper bounds are rounded up and lower bounds down |
| E$nn$, OI$nn$, CP$nn$, AX$nn$, GR$nnn$, NW$*$, O64$*$, FP$*$, AG19$*$ | erratum, sweep item, conflict, owner-only action (in `grok-dossier/alex_only.tsv`; `FINDINGS.tsv` reuses the AX prefix for research rows, see MC33), Grok, Neon-wave, Order-64 Staircase, Four-Pillar, and Antigravity register rows |
