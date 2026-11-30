# The semidefinite first lift has limiting density one half

**30 November 2026 · 0thernes Erdős #142 atlas · Astra research note.**

Let $G(N)$ be the maximum total singleton mass in the full first lift of the interval three-term progression constraints, with a positive-semidefinite moment matrix. For $N\ge7$ and every integer $L\ge1$,

$$
\frac{N+1}{2}\ \le\ G(N)\ \le\ \frac{(N+L-1)(L+1)}{2L}.
\tag{1}
$$

The upper bound holds for every $N\ge1$. It gives $\lim_{N\to\infty}G(N)/N=1/2$. For the linear lift on the same rows the limiting density is $4/7$, and for the integral extremal function $r_3(N)$ it is zero by Roth's theorem. The three limits are therefore distinct. At finite sizes the first two relaxations can coincide. Both give 4 at seven sites. [Exact linear lift and seven-site certificate](astra-full-sa.md) · [Erdős Problems, #142](https://www.erdosproblems.com/142)

## Model and previous work

A subsequent finite-certificate argument determines the first strict separation. The two optima agree for 1≤N≤14 and differ for every N≥15. The window argument below independently gives a simpler sufficient threshold of 196 and an asymptotic estimate on G(N). [Proof of the sharp threshold](../lab/astra_psd_onset/README.md)

Take $I=\{0,\ldots,N-1\}$ and edges $E=\{a,a+d,a+2d\}\subseteq I$ for integers $d>0$. Write $x_i$ for singleton moments, $Y_{ij}=Y_{ji}$ for pair moments, and $Y_{ii}=x_i$. The objective is $S=\sum_i x_i$. Require $0\le x_i\le1$ and $\max(0,x_i+x_j-1)\le Y_{ij}\le\min(x_i,x_j)$ for $i\ne j$. For every edge impose $g_E=2-\sum_{i\in E}x_i\ge0$. For every $j\in I$, including $j\notin E$, impose its two lifted rows
$$
0\ \le\ 2x_j-\sum_{i\in E}Y_{ji}\ \le\ g_E.
$$
The left inequality multiplies the original row by $x_j$ and the right one uses $1-x_j$, after multilinearization. Finally require
$$
M=\begin{pmatrix}1&x^\mathsf{T}\\x&Y\end{pmatrix}\succeq0.
$$
This is the first Lovász–Schrijver $N_+$ operator on the specified linear formulation. Stating the rows removes the dependence on a hierarchy's numbering convention. [Burer and Vandenbussche, §§1 and 4.3.2](https://doi.org/10.1137/040609574)

Sanjeeb Dash studied this interval model in his 2001 Rice dissertation. Chapter 6, equation (6.5) and the discussion of Table 6.3 explicitly give the $N/2$ feasible barrier using the matrix in (4.13). Dash also describes the upper bound as close to $N/2$. That discussion supplies no explicit error term. Burer and Vandenbussche later computed bounds for both lifts on intervals of sizes 60 through 150. Their published Table 5 gives the two sets of numerical bounds; Table 2 includes more accurate linear results at 60 and 70. This note derives the finite upper estimate in (1) and a finite refinement of the lower witness. Historical priority for these refinements remains unestablished. [Dash, Chapters 4 and 6](https://repository.rice.edu/bitstreams/8b85d465-00ba-442e-859b-da064efdc7bb/download#page=87) · [Burer and Vandenbussche, Tables 2 and 5](https://sburer.github.io/papers/012-liftproject.pdf)

## A rational feasible point

Take $x_i=u$ for all $i$ and $Y_{ij}=u/2$ for $i\ne j$. Assume $0\le u\le4/7$. The pair inequalities follow from $u/2\le u$ and $1-2u+u/2\ge0$. Each original AP row has slack $2-3u\ge0$. When $j\in E$, its positive multiplier has slack $2u-(u+u/2+u/2)=0$. When $j\notin E$, its slack is $2u-3u/2=u/2$, and the complementary slack is $2-7u/2\ge0$. This checks every linear row, with no assumptions on overlap between edges.

The Schur complement of $M$ is
$$
Y-xx^\mathsf{T}=\frac{u}{2}I_N+\left(\frac u2-u^2\right)\mathbf1\mathbf1^\mathsf{T}.
$$
Its eigenvalues are $u/2$ on $\mathbf1^\perp$ and $u((N+1)/2-Nu)$ on the all-ones direction. Consequently
$$
u=\min\!\left(\frac47,\frac{N+1}{2N}\right)
$$
is feasible for every $N\ge1$. Taking $u=1/2$ recovers Dash's witness, whose Schur complement is $I_N/4$. For $N\ge7$ the displayed choice gives objective $(N+1)/2$. It is optimal among assignments with constant singleton and constant off-diagonal moments. Indeed, for a positive common singleton $u$ and off-diagonal $v$, one inside multiplier gives $2v\le u$. The all-ones PSD test gives $Nu^2\le u+(N-1)v\le (N+1)u/2$. This argument uses the existence of at least one AP, which holds throughout $N\ge7$. [Neon's Lean declarations for Dash's half-density assignment](../neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean)

## A finite interval inequality

Extend $x_i$ by zero off $I$, and set $Y_{ij}=0$ when either index is outside $I$. For each $d\ge1$ and every $i\in\mathbb Z$,
$$
Y_{i-d,i}+Y_{i,i+d}\le x_i.
\tag{2}
$$
For three sites inside $I$, apply the positive multiplier at the center of the AP and use $Y_{ii}=x_i$. If one neighbor is outside, the surviving entry is at most $x_i$ by the pair bounds. With both neighbors outside or the center outside, the left side vanishes. Summing (2) over $i$ and using symmetry gives $2D_d\le S$, where $D_d=\sum_iY_{i,i+d}$. Each term in $D_d$ enters once at each endpoint.

For an integer $L\ge1$ take every window $W_a=\{a,\ldots,a+L-1\}$ meeting $I$. There are $N+L-1$ such starts, $1-L\le a\le N-1$. Write $m_a=\sum_{i\in W_a}x_i$ and $Q_a=\sum_{i,j\in W_a}Y_{ij}$. Applying $Y-xx^\mathsf{T}\succeq0$ to the indicator of $I\cap W_a$ gives $Q_a\ge m_a^2$. Each site lies in exactly $L$ windows, hence Cauchy–Schwarz yields
$$
\frac{(LS)^2}{N+L-1}\le\sum_a m_a^2\le\sum_a Q_a.
$$
A pair at distance $1\le d<L$ occurs in exactly $L-d$ windows. Counting diagonals and the two orders of each pair gives
$$
\sum_a Q_a=LS+2\sum_{d=1}^{L-1}(L-d)D_d
\le LS+S\sum_{d=1}^{L-1}(L-d)=\frac{L(L+1)}2S.
$$
For $S>0$, divide by $L^2S/(N+L-1)$ to obtain (1). The case $S=0$ satisfies it directly. Allowing windows to cross both boundaries is what makes all pair multiplicities exact, even for $L>N$.

The upper bound equals $N/2+\tfrac12(L+(N-1)/L)$. For $N\ge2$, choose $L=\lceil\sqrt{N-1}\rceil$ to obtain $G(N)\le N/2+\sqrt{N-1}+1/2$. Dividing the two sides of (1) by $N$ proves the stated limit. For explicit finite separation, $L=14$ gives $G(N)\le15(N+13)/28<4N/7$ whenever $N\ge196$. This threshold suffices for a strict gap. The linked finite certificates sharpen this threshold to 15. The exact finite $G(N)$ in general and the optimal order of $G(N)-N/2$ remain open.

## Checks and register scope

Independent exact-arithmetic checks traversed both AP multiplier rows for every edge and site for the displayed uniform assignment through $N=32$ (128,080 lifted inequalities). An exhaustive interval check covered the 260 admissible binary words of lengths 1 through 8 and all $1\le L\le12$, giving 3,120 checks of the window counts and inequalities. The rational PSD witness passed the same window checks for all 96 pairs $(N,L)$ in that range. These finite checks exercise the endpoints and the $L>N$ case. Equations (1) and (2) have the all-size proofs above. The repository's rational block checker verifies the separate linear optimum used in the comparison. [Linear checker](../lab/astra_sa_blocks/check.py)

| Register field | Value for this result |
|---|---|
| Object | Full first AP lift on the integer interval, with the augmented moment matrix positive semidefinite |
| Type and shape | Upper, finite window bound for each $L$; lower, constant rational moments; exact limiting density $1/2$ |
| Quantifiers | Upper for all $N,L\ge1$; lower $(N+1)/2$ for all $N\ge7$; strict linear-versus-PSD gap for all $N\ge196$ |
| Evidence and label | Direct derivation and finite rational arithmetic checks. Dash's $N/2$ lower witness is established prior work |
| Scope and next question | The integer extremal size $r_3(N)$ has a different limiting density. The finite semidefinite correction and its priority remain undetermined |

