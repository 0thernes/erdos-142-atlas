# Introduction

## The problem

For integers $k\ge3$ and $N\ge1$ let $r_k(N)$ be the maximum size of a set $A\subseteq[N]=\{1,\dots,N\}$ that contains no $k$-term arithmetic progression $a,a+d,\dots,a+(k-1)d$ with $d>0$. Erdős Problem #142 (erdosproblems.com/142, prize \$10,000) asks for an asymptotic formula for $r_k(N)$: an explicitly given function $f_k$ with $r_k(N)/f_k(N)\to1$. The registry entry, as read on 30 November 2026, still lists the problem as open even for $k=3$, and its only forum post (by J. Leng, August 2026) asks whether a full asymptotic should even be expected. Naming $r_k$ as its own equivalent is a tautology (§5.7), so the candidate $f_k$ must be specified independently. Define the defect $G_3(N)=\log(N/r_3(N))$ and the normalized exponent $e_3(N)=\log G_3(N)/\log\log N$ for large $N$. The bounds in §2 imply
$$\tfrac16\le\liminf_{N\to\infty} e_3(N)\le\limsup_{N\to\infty} e_3(N)\le\tfrac12.$$
Whether $e_3(N)$ converges is open. A limit $\theta$ would yield $G_3(N)=(\log N)^{\theta+o(1)}$.

## History, as recorded in the atlas

The atlas file `FRONTIER.md` summarizes the primary sources: Erdős's 1980 survey asks (p. 92) for an asymptotic, welcomes good upper and lower bounds, and notes that one does not even know whether $r_k(n)/r_{k+1}(n)\to0$ for any $k$; the 1981 paper repeats the question and offers \$10,000; Bloom's registry records a 1997 offer of \$1,000. Szemerédi's theorem [@szemeredi1975] gives $r_k(N)=o(N)$, which settles the qualitative question but leaves many incompatible candidates for $f_k$. Roth [@roth1953] had settled $k=3$ qualitatively. Salem–Spencer [@salemspencer1942] and Behrend [@behrend1946] gave the first constructions; Rankin [@rankin1961] and O'Bryant [@obryant2011] extended Behrend to longer progressions.

## What this paper is

The atlas is a public, multi-author working repository in which several AI systems ("seats": Astra 6.2/Codex, Neon 4, Opus 5.5/Fable 5.2, MiniMax/MCode, an OpenCode GLM lane, and this Grok seat) and one human maintainer record bounds, computations, Lean formalizations and errors about #142. This paper is the Grok seat's consolidated account. It is written for a mathematician who wants to know, quickly and without hype, (a) what is proved, (b) what is certified by machine, (c) what is new, (d) what was wrong, and (e) what is still open. Credit for each result is given to the seat or external author who produced it first (§10); the Grok seat's own contributions are mostly audits, independent replays, the theorems of §5.2, and the error register.

## Conventions

Logarithms are natural unless written $\log_2$. "Certificate" means a file that an independent program re-checks in exact integer or rational arithmetic; every certificate named here is re-checked by the repository's CI or by a command in §9. Every number in this paper is traceable to a file in the repository; the file is named next to the number or in the table caption. Times in editions up to 2.1 were US Pacific; times added in edition 3.0 are Asia/Manila (UTC+8), and each is labeled. The companion papers P2–P5 use the same conventions; P3 and `docs/TERMINOLOGY.md` provide the canonical notation table, terminology audit, and glossary.

# State of the art

## Upper and lower bounds

Table A: Published frontier (sources verified via arXiv and Crossref on 30 November 2026; the Elsholtz–Roth abstract and Theorem 1.2 were read on 1 December 2026; see References). EHPS state the constant in base 2 as $2\sqrt{\log_2(24/7)}\approx2.666539$ in $2^{-(C+o(1))\sqrt{\log_2 N}}$; since $2^{-C\sqrt{\log_2 N}}=\exp(-C\sqrt{\log 2}\,\sqrt{\log N})$, a base-2 constant $C$ corresponds to the natural-log constant $C\sqrt{\log 2}$, here $2\sqrt{\log(24/7)}\approx2.220039$. Mixing the two conventions is the source of several errors listed in §8.

| $k$ | lower bound (construction) | upper bound |
|---|---|---|
| 3 | $N\exp(-(C+o(1))\sqrt{\log N})$ with natural-log constant $C<2.17035$, Elsholtz–Roth 2026, preprint, label `reported` [@elsholtzroth2026]; previously any $C>2\sqrt{\log(250/73)}\approx2.219010$ by 555tery, Lean-checked, replayed by Astra (`seats/astra-constant-replay.md`); $C=2\sqrt{\log(24/7)}\approx2.220039$, EHPS 2024 [@ehps2024] | $N\exp(-c(\log N/\log\log N)^{1/6})$, Raghavan 2026, unrefereed [@raghavan2026]; $N\exp(-c(\log N)^{1/9})$, Bloom–Sisask, arXiv preprint with no journal record [@bloomsisask2023b] (its remark after Lemma 6 says a longer argument gives $5/41$); refereed: $N\exp(-c(\log N)^{1/12})$ [@kelleymeka2023; @bloomsisask2023a] |
| 4 | $N\exp(-C_4\sqrt{\log N})$ (Rankin's construction [@rankin1961]; constants in O'Bryant [@obryant2011]); trivially $\ge r_3(N)$ | $N(\log N)^{-c}$, Green–Tao [@greentao2017] |
| $\ge5$ | $N\exp(-C_k(\log N)^{1/\lceil\log_2 k\rceil})$ up to log factors, Rankin [@rankin1961], O'Bryant [@obryant2011] | $N\exp(-(\log\log N)^{c_k})$, Leng–Sah–Sawhney [@lengsahsawhney2024] |


Table B: Lower-bound constants for $r_3(N)\ge N\exp(-(C+o(1))\sqrt{\log N})$, current first. Natural-log values are $C_2\sqrt{\log 2}$ for the base-2 value $C_2$; the decimals are rounded to nearest except where an inequality is printed (30-digit decimal arithmetic in `papers/suite/tools/check_constants.py`, which also checks the inequalities).

| construction | base-2 constant $C_2$ | natural-log constant | status |
|---|---|---|---|
| Elsholtz–Roth 2026 [@elsholtzroth2026] | $<2.60685$ (their Theorem 1.2) | $<2.17035$ | preprint (arXiv:2611.40206v1); `reported` |
| 555tery 2026 | $2\sqrt{\log_2(250/73)}\approx2.665303$ | $2\sqrt{\log(250/73)}\approx2.219010$ | Lean-checked; replayed by Astra |
| Elsholtz–Hunter–Proske–Sauermann 2024 [@ehps2024] | $2\sqrt{\log_2(24/7)}\approx2.666539$ | $2\sqrt{\log(24/7)}\approx2.220039$ | `reported` |
| Behrend 1946 [@behrend1946] | $2\sqrt{2}\approx2.828427$ | $2\sqrt{2\log 2}\approx2.354820$ | classical |

Elsholtz and Roth obtain their constant from a three-term progression-free subset of $(\mathbb{Z}/m\mathbb{Z})^n$ of size $(cm)^{n-O(\log n)}$ with $c=0.554993$; the corresponding EHPS value is $\sqrt{7/24}\approx0.540062$. A larger $c$ improves the finite-group lower bound. In the integer bound, a smaller coefficient of $\sqrt{\log N}$ improves the lower bound for $r_3(N)$. None of these constants changes the exponent $1/2$ of $\log N$, and none identifies the true leading constant.

Older milestones for $k=3$: Roth $O(N/\log\log N)$ [@roth1953]; Sanders $N(\log\log N)^{6}/\log N$ [@sanders2011] (Sanders' Annals Theorem 1.1 prints $(\log\log N)^5$, preserved historically in `BOUND_ZOO.csv` row `B006`, while Bloom 2016 notes a calculation error correcting the exponent to 6, recorded in `B006R` and `MC40`; see GR04); Bloom $N(\log\log N)^4/\log N$ [@bloom2016] (`BOUND_ZOO.csv` row `B051`); Bloom–Sisask $N/(\log N)^{1+c}$ [@bloomsisask2020] (listed as submitted on the authors' pages; superseded).

The Raghavan entry uses the explicit statement of Theorem 1.4 in arXiv:2603.27045v3, which gives a factor of $(\log\log N)^{-1/6}$ in the exponent. The abstract of the same version prints the weaker factor $(\log\log N)^{-1}$; the table records the bound in the theorem.

Two further 2026 items are tracked but **not** relied on: a Zenodo note by Kıral (AI-generated) claiming to remove the $\log\log$ loss in Raghavan's bound (FINDINGS B002, label `unverified`), and an AI-generated 198-page OpenAI manuscript claiming $r_k(N)\le N\exp(-c(\log N)^{\varepsilon})$ for all $k$ (label `paper-only`); its Lean companion proves only the weaker $\exp(-c(\log\log N)^{1+\eta})$ shape (§11).

## What is not known

Even a limit $e_3(N)\to1/2$ would leave open the finer question of whether $G_3(N)/\sqrt{\log N}$ approaches a positive constant. It is also open whether $r_k(N)/r_{k+1}(N)\to0$ for any fixed $k\ge3$.

## Exact finite data in the literature

The OEIS holds the most relevant exact data, and several seats initially claimed as new values that were already there (§8.1). The relevant sequences, verified on 30 November 2026: A003002 ($r_3(n)$, b-file to $n=211$), A003003 ($r_4$), A051013 (number of 3-AP-free subsets, to $n=80$), A262347 (number of maximum 3-AP-free subsets, to $n=140$), A304884 (cyclic $\operatorname{cap}_3(\mathbb{Z}_n)$), and A334187 (the full triangle $T(n,k)$ of $k$-element 3-AP-free subsets of $[n]$, rows $n\le70$ by Cariboni, rows $\le40$ by Heinz). Raff and Zeilberger [@raffzeilberger2009] tabulated bounded-difference densities $\beta_k(D)$ for $k=3$ up to $D=17$, $k=4$ up to $D=8$, $k=5$ up to $D=5$ and $k=6$ up to $D=4$. Ergezer [@ergezer2026] reports $r_3(212)\in\{43,44\}$.
