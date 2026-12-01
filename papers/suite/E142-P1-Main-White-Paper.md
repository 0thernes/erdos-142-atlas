# Erdős Problem #142 at the Finite Frontier: Certified Bounded-Difference Densities, Relaxation Thresholds, a Ratio Remark, and a Complete Error Register

*Erdős #142 Atlas paper series, P1: Main White Paper. Edition 3.2 of the Grok-seat white paper (atlas release v0.6.0)*

Alexander S. Donahue (0thernes), maintainer  
Independent researcher (no institution); ORCID 0009-0006-8168-9648  
Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas  
Not reviewed line by line by the maintainer or by any outside mathematician; not peer-reviewed  
Licence: Apache-2.0 (repository); OEIS data CC BY-SA 4.0  
Contact: issues at github.com/0thernes/erdos-142-atlas

1 December 2026 (US Pacific, UTC−8)

## Abstract

**In brief.** Erdős Problem #142 asks how large a set of integers up to $N$ can be without a $k$-term arithmetic progression. It is open, and this paper does not solve it. It collects what the atlas computed and proved around it: exact values of a bounded-difference version of the problem, exact values of standard linear and semidefinite relaxations, three short theorems linking these to $r_3(N)$, and a complete list of the errors we found in our own work. Every claim carries a label saying how it was checked (Lean kernel, independent certificate checker, paper proof, numerics or citation).

Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the largest size of a subset of $\{1,\dots,N\}$ with no $k$-term arithmetic progression. **The problem remains open, and nothing in this paper or in the atlas it describes proves an asymptotic formula, or even the order of magnitude, of $r_k(N)$ for any $k\ge 3$.** For $k=3$ the best published bounds are $N\exp(-(C+o(1))\sqrt{\log N})\le r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$, with $C=2\sqrt{\log(24/7)}\approx2.2200$ from Elsholtz–Hunter–Proske–Sauermann (2024), a further Lean-checked improvement to $2.219010$ by the external author 555tery, and the upper bound from Raghavan's unrefereed 2026 preprint.

This paper consolidates what a group of AI research seats and one human maintainer produced in the public repository `0thernes/erdos-142-atlas` through the working source revision `152e60e1c89e9947953fe10d7a226323757162a2` identified in Appendix A. It separates three kinds of output: (i) results that, as far as a logged literature search can tell, are new; (ii) results that are new only as a computation or formalization of known mathematics; and (iii) rediscoveries. Category (i) is entirely finite or method-level. It includes the exact bounded-difference densities $\beta_3(D)=8/27$ for $19\le D\le 26$ and the exact ladder through $D=51$ ($\beta_3(D)=3/13$ for $39\le D\le 51$) with $14/65\le\beta_3(52)\le 11/48$; exact $\beta_4(D)$ through $D=26$, including $\beta_4(22)=16/39$ and the $11/27$ plateau for $23\le D\le26$; the first-round Sherali–Adams value $4N/7$; the exact $N=15$ onset of the first semidefinite separation; and a certified statement that the pure linear second-round Sherali–Adams relaxation is strictly below $N/2$ for every $N\ge17$ and has limiting density at most $0.47450945$. We prove three short theorems connecting the bounded-difference ladder to $r_3$: a two-sided sandwich, a finite-length certificate inequality, and the exclusion of every power law $\beta_3(D)\asymp D^{-\alpha}$. Published bounds also imply a positive upper-density set of lengths on which one fixed adjacent ratio with $3\le j\le4096$ tends to zero. Its index and worldwide priority remain unknown. We also publish a complete error register: 15 consolidated errata from earlier rounds, 17 further ones found while preparing editions 2.0 and 2.1 (including that the top-coefficient log-concavity data for $N\le70$ were already derivable from OEIS A334187, that our own release had broken the repository's register fixed-point check, and that the atlas misstates the OEIS licence), three errata to edition 2.0 of this paper, and every open gap, risk, conflict and blindspot we know of; the open items are tracked with owners in `grok-dossier/OPEN_ISSUES_REGISTER.md`.

This edition (3.2) is the flagship of a five-paper series built from one repository state (`papers/suite/`): P1 (this paper) states the problem, the frontier, the results with their evidential labels, the novelty assessment, the errata and the open questions; P2 documents the methods, the verification and audit process, the certificates and how to check them, falsifiability and reproducibility; P3 is the navigator (contents of the whole suite and repository, index, glossary, notation, executive summary, conclusions); P4 maps the atlas (taxonomy, entity model, dependency graphs, charts generated from the registers); P5 is the open-problems, errata and risk register written as a research agenda. Cross-references of the form [P2, §3] point into the companion papers. At four-term cutoff 22 a period-78 word with 32 occupied sites and the sharp all-length inequality $39f_{4,22}(n)\le16n+236$ give $\beta_4(22)=16/39$ (Table 2). At cutoff 23 a second certificate gives $27f_{4,23}(n)\le11n+166$. A period-27 word attains the limiting density $11/27$ through cutoff 26. All 312 SAT proofs passed the formally verified checker `cake_lpr`. Lean with Mathlib checks Lemma 5.1, both bounds in Theorem 5.3 for three-term progressions (`GrokStmt.thm5_3`), the qualitative form of Theorem 5.5 (`GrokStmt.thm5_5`), and both parts of Corollary 5.9. Its pointwise bound holds for every $N\ge1$ (`GrokStmt.cor5_9_pointwise`), and the fixed-index refinements take explicit external estimates as hypotheses (§5). A separate Lean proof gives the sharp finite-window length for every $k\ge2$ and proves the density comparisons under an explicit limiting-density hypothesis (§5). The finite checks behind several statements and errata appear in §4, §11 and [P2, §4]. The PDFs are now typeset from generated `amsart` LaTeX with theorem environments, cross-reference links and a BibTeX bibliography.

**Keywords:** Erdős problems; arithmetic progressions; Roth's theorem; Szemerédi's theorem; bounded differences; Sherali–Adams hierarchy; Lasserre hierarchy; independence polynomial; Lean 4; AI-assisted mathematics; research integrity.

**MSC 2020:** 11B25 (primary); 11B30, 05D10, 11Y55, 90C05, 90C22, 91A46, 68V15 (secondary).

# 1 Claims ledger

Every headline claim of this paper is listed here with its evidential
tag, following §5 and §8 of the maintainer’s *Defensible Independent AI
Research Playbook* (edition 1.3). Tags: **K** = Lean-kernel-checked;
**C** = certificate-checked by an independent program (exact rational or
integer arithmetic); **P** = paper proof given in this paper or in a
cited source; **N** = numerical (floating point, not a certificate);
**R** = reported from an external source and not re-derived here; **X**
= conjecture or open. A result marked “single implementation” has been
checked by only one program.

| \#  | Claim                                                                                                                                                                                                                                                | Tag                                                          | Novelty (§7)                                                                  | Where                      |
|-----|------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------------------------------------------------------------|-------------------------------------------------------------------------------|----------------------------|
| 1   | Erdős \#142 is open; no asymptotic formula and no order of magnitude is known for any $k\ge3$.                                                                                                                                                       | R                                                            | —                                                                             | §2                         |
| 2   | $\beta_3(D)=8/27$ for $19\le D\le26$; drop from $6/19$ at $D=19$.                                                                                                                                                                                    | C                                                            | new as far as we can tell                                                     | Thm 5.6, Tab. 1            |
| 3   | Exact $\beta_3(D)$ for $27\le D\le51$; $14/65\le\beta_3(52)\le11/48$.                                                                                                                                                                                | C                                                            | new as far as we can tell                                                     | Tab. 1                     |
| 4   | Exact $\beta_4(D)$ for $1\le D\le26$, with $\beta_4(22)=16/39$ and $\beta_4(D)=11/27$ for $23\le D\le26$. Roth escapes at $D=11,12,13$.                                                                                                              | C                                                            | Raff–Zeilberger printed results through $D=8$. Worldwide priority unverified. | Tab. 2                     |
| 5   | Sandwich $\max_n r_3(n)/(n+D)\le\beta_3(D)\le\min_{m\le2D+1}r_3(m)/m$.                                                                                                                                                                               | P + K                                                        | elementary; likely folklore                                                   | Thm 5.3                    |
| 6   | Finite certificate $r_3(n)\le\lfloor(pn+M_D)/q\rfloor$, exact for 29 values $n\le44$.                                                                                                                                                                | P + C                                                        | new as a bookkeeping device                                                   | Thm 5.4                    |
| 7   | $\beta_3(D)=D^{-o(1)}$: no power law fits asymptotically.                                                                                                                                                                                            | P                                                            | probably folklore                                                             | Thm 5.5                    |
| 8   | For some fixed $3\le j\le4096$, the ratio $r_j/r_{j+1}$ decays along lengths of upper density at least $1/4094$. Raghavan’s preprint narrows the index range to $3\le j\le64$.                                                                       | P + K (analytic estimates supplied)                          | priority unverified                                                           | Prop. 5.8, Cor. 5.9        |
| 9   | First-round Sherali–Adams optimum on interval 3-APs is exactly $4N/7$ for $N\ge11$.                                                                                                                                                                  | C + K (lower bound)                                          | new as far as we can tell                                                     | Thm 5.10                   |
| 10  | First PSD lift equals the LP for $N\le14$ and is strictly smaller for every $N\ge15$.                                                                                                                                                                | C                                                            | new as far as we can tell                                                     | Thm 5.11                   |
| 11  | Pure linear second-round SA: $U(N)<N/2$ for every $N\ge17$, threshold exactly 17; $\lim U(N)/N\le123372457/260000000=0.47450945$.                                                                                                                    | C + P                                                        | new as far as we can tell (relaxation only)                                   | Thm 5.13                   |
| 12  | Order-two Lasserre value $L_2(17)<17/2$ (certificate); numerically $L_2(n)=r_3(n)$ for $9\le n\le17$.                                                                                                                                                | C (17, 19, 23) + N                                           | unclear                                                                       | Prop. 5.14                 |
| 13  | Rounding Behrend’s dimension costs exactly $\log2\,\delta^2/(d^*+\delta)\le\log2/(4(d^*-1/2))\sim0.1020/\sqrt{\log N}$; the “integer-dimension ripple” is false.                                                                                     | P + N                                                        | new as a refutation                                                           | Prop. 5.15                 |
| 14  | $s_3(N)=\Theta(\sqrt N)$ (Csajbók–Nagy), Lean-formalized; $\sqrt N\le s_4(N)$ and $s_4(5^t)\le3^t$.                                                                                                                                                  | K                                                            | first known; second unclear                                                   | Thm 5.17                   |
| 15  | Two Lean libraries’ AP-free predicates agree for $k\ge2$ and differ at $k\in\{0,1\}$; the unconstrained “exists $f$” statement is tautological.                                                                                                      | K                                                            | formal bridge new; math trivial                                               | Thm 5.18, Prop. 5.19       |
| 16  | Top-coefficient log-concavity of the 3-AP independence polynomial fails for $N\in\{58,59,63,64,65,74\}$ and holds for every other $N\le92$; row data for $N\le70$ were already in OEIS A334187.                                                      | C (two independent counters for $N\le86$; one for $87$–$92$) | data $\le70$ known; $71$–$92$ priority unverified                             | Tab. 6, E16                |
| 17  | Maximum 4-AP-free (right progressions) set in the Heisenberg group $H_4$ is 32 of 64, against 36 for $(\mathbb Z/4)^3$, 28 for $(\mathbb Z/8)^2$ and 32 for $\mathbb Z_2^2\times\mathbb Z_{16}$ and $\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$. | C                                                            | unclear                                                                       | Prop. 5.21, Tab. 7         |
| 18  | Maker-Breaker 3-AP game on $[N]$: Maker first wins iff $N\ge5$; Maker second iff $N\ge10$.                                                                                                                                                           | C (two solvers)                                              | unclear (folklore-level)                                                      | Prop. 5.22, Tab. 8         |
| 19  | Finite Lean checks: the period-28 word is 3-AP-free through step 27 and fails at 28; the period-52 word is free through 51 and fails at 52; the densities are 2/7 and 3/13; selected small opposite-regime values are exact.                         | K                                                            | new as formalization                                                          | `lean/FiniteFrontier.lean` |

# 2 Introduction

## 2.1 The problem

For integers $k\ge3$ and $N\ge1$ let $r_k(N)$ be the maximum size of a
set $A\subseteq[N]=\{1,\dots,N\}$ that contains no $k$-term arithmetic
progression $a,a+d,\dots,a+(k-1)d$ with $d>0$. Erdős Problem \#142
(erdosproblems.com/142, prize \$10000) asks for an asymptotic formula
for $r_k(N)$: an explicitly given function $f_k$ with
$r_k(N)/f_k(N)\to1$. The registry entry, as read on 30 November 2026,
still lists the problem as open even for $k=3$, and its only forum post
(by J. Leng, August 2026) asks whether a full asymptotic should even be
expected. Naming $r_k$ as its own equivalent is a tautology (§5.7), so
the candidate $f_k$ must be specified independently. Define the defect
$G_3(N)=\log(N/r_3(N))$ and the normalized exponent
$e_3(N)=\log G_3(N)/\log\log N$ for large $N$. The bounds in §2 imply
$$\tfrac16\le\liminf_{N\to\infty} e_3(N)\le\limsup_{N\to\infty} e_3(N)\le\tfrac12.$$
Whether $e_3(N)$ converges is open. A limit $\theta$ would yield
$G_3(N)=(\log N)^{\theta+o(1)}$.

## 2.2 History, as recorded in the atlas

The atlas file `FRONTIER.md` summarises the primary sources: Erdős’s
1980 survey asks (p. 92) for an asymptotic, welcomes good upper and
lower bounds, and notes that one does not even know whether
$r_k(n)/r_{k+1}(n)\to0$ for any $k$; the 1981 paper repeats the question
and offers \$10000; Bloom’s registry records a 1997 offer of \$1000.
Szemerédi’s theorem (Szemerédi 1975) gives $r_k(N)=o(N)$, which settles
the qualitative question but leaves many incompatible candidates for
$f_k$. Roth (Roth 1953) had settled $k=3$ qualitatively. Salem–Spencer
(Salem and Spencer 1942) and Behrend (Behrend 1946) gave the first
constructions; Rankin (Rankin 1961) and O’Bryant (O’Bryant 2011)
extended Behrend to longer progressions.

## 2.3 What this paper is

The atlas is a public, multi-author working repository in which several
AI systems (“seats”: Astra 6.2/Codex, Neon 4, Opus 5.5/Fable 5.2,
MiniMax/MCode, an OpenCode GLM lane, and this Grok seat) and one human
maintainer record bounds, computations, Lean formalizations and errors
about \#142. This paper is the Grok seat’s consolidated account. It is
written for a mathematician who wants to know, quickly and without hype,
(a) what is proved, (b) what is certified by machine, (c) what is new,
(d) what was wrong, and (e) what is still open. Credit for each result
is given to the seat or external author who produced it first (§10); the
Grok seat’s own contributions are mostly audits, independent replays,
the theorems of §5.2, and the error register.

## 2.4 Conventions

Logarithms are natural unless written $\log_2$. “Certificate” means a
file that an independent program re-checks in exact integer or rational
arithmetic; every certificate named here is re-checked by the
repository’s CI or by a command in §9. Every number in this paper is
traceable to a file in the repository; the file is named next to the
number or in the table caption. Times in editions up to 2.1 were US
Pacific; times added in edition 3.0 are Asia/Manila (UTC+8), and each is
labelled. The companion papers P2–P5 use the same conventions; P3 has
the full notation table and glossary.

# 3 State of the art

## 3.1 Upper and lower bounds

Table A: Published frontier (sources verified via arXiv and Crossref on
30 Nov 2026; see References). EHPS state the constant in base 2 as
$2\sqrt{\log_2(24/7)}$ in $2^{-(C+o(1))\sqrt{\log_2N}}$; converting
gives $2\sqrt{\log(24/7)}\approx2.2200$ in natural units. Mixing the two
conventions is the source of several errors listed in §8.

| $k$    | lower bound (construction)                                                                                                                                                                                            | upper bound                                                                                                                                                                                                                                                                                                                                  |
|--------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 3      | $N\exp(-(2\sqrt{\log(24/7)}+o(1))\sqrt{\log N})$, EHPS 2024 (Elsholtz et al. 2024); constant $2.219010$ (any $C>2\sqrt{\log(250/73)}$) by 555tery, Lean-checked, replayed by Astra (`seats/astra-constant-replay.md`) | $N\exp(-c(\log N/\log\log N)^{1/6})$, Raghavan 2026, unrefereed (Raghavan 2026); $N\exp(-c(\log N)^{1/9})$, Bloom–Sisask, arXiv preprint with no journal record (Bloom and Sisask 2023a) (its remark after Lemma 6 says a longer argument gives $5/41$); refereed: $N\exp(-c(\log N)^{1/12})$ (Kelley and Meka 2023; Bloom and Sisask 2023b) |
| 4      | $N\exp(-C_4\sqrt{\log N})$ (Rankin’s construction (Rankin 1961); constants in O’Bryant (O’Bryant 2011)); trivially $\ge r_3(N)$                                                                                       | $N(\log N)^{-c}$, Green–Tao (Green and Tao 2017)                                                                                                                                                                                                                                                                                             |
| $\ge5$ | $N\exp(-C_k(\log N)^{1/\lceil\log_2k\rceil})$ up to log factors, Rankin (Rankin 1961), O’Bryant (O’Bryant 2011)                                                                                                       | $N\exp(-(\log\log N)^{c_k})$, Leng–Sah–Sawhney (Leng, Sah, and Sawhney 2024)                                                                                                                                                                                                                                                                 |

Older milestones for $k=3$: Roth $O(N/\log\log N)$ (Roth 1953); Sanders
$N(\log\log N)^{6}/\log N$ (Sanders 2011) (the atlas’s BOUND_ZOO row
B006 prints exponent 5; see GR04); Bloom $N(\log\log N)^4/\log N$ (Bloom
2016); Bloom–Sisask $N/(\log N)^{1+c}$ (Bloom and Sisask 2020) (listed
as submitted on the authors’ pages; superseded).

Two further 2026 items are tracked but **not** relied on: a Zenodo note
by Kıral (AI-generated) claiming to remove the $\log\log$ loss in
Raghavan’s bound (FINDINGS B002, label `unverified`), and an
AI-generated 198-page OpenAI manuscript claiming
$r_k(N)\le N\exp(-c(\log N)^{\varepsilon})$ for all $k$ (label
`paper-only`); its Lean companion proves only the weaker
$\exp(-c(\log\log N)^{1+\eta})$ shape (§11).

## 3.2 What is not known

Even a limit $e_3(N)\to1/2$ would leave open the finer question of
whether $G_3(N)/\sqrt{\log N}$ approaches a positive constant. It is
also open whether $r_k(N)/r_{k+1}(N)\to0$ for any fixed $k\ge3$.

## 3.3 Exact finite data in the literature

The OEIS holds the most relevant exact data, and several seats initially
claimed as new values that were already there (§8.1). The relevant
sequences, verified on 30 Nov 2026: A003002 ($r_3(n)$, b-file to
$n=211$), A003003 ($r_4$), A051013 (number of 3-AP-free subsets, to
$n=80$), A262347 (number of maximum 3-AP-free subsets, to $n=140$),
A304884 (cyclic $\operatorname{cap}_3(\mathbb Z_n)$), and A334187 (the
full triangle $T(n,k)$ of $k$-element 3-AP-free subsets of $[n]$, rows
$n\le70$ by Cariboni, rows $\le40$ by Heinz). Raff and Zeilberger (Raff
and Zeilberger 2009) tabulated bounded-difference densities $\beta_k(D)$
for $k=3$ up to $D=17$, $k=4$ up to $D=8$, $k=5$ up to $D=5$ and $k=6$
up to $D=4$. Ergezer (Ergezer 2026) reports $r_3(212)\in\{43,44\}$.

# 4 Definitions and notation

| symbol                                     | meaning                                                                                                                                                  |
|--------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------|
| $[N]$                                      | $\{1,\dots,N\}$                                                                                                                                          |
| $k$-AP                                     | a set $\{a,a+d,\dots,a+(k-1)d\}$ of $k$ integers with common difference $d\ge1$                                                                          |
| $r_k(N)$                                   | largest size of a $k$-AP-free subset of $[N]$ (Erdős \#142 asks for its asymptotics)                                                                     |
| $\alpha_k(N)$                              | the density $r_k(N)/N$                                                                                                                                   |
| $f_{k,D}(n)$, $f_D(n)$                     | largest number of ones in a 0/1 word of length $n$ with no $k$ ones in progression with difference $1\le d\le D$; $f_D=f_{3,D}$                          |
| $\beta_k(D)$                               | bounded-difference density $\lim_{n\to\infty}f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n$ (P1 Lemma 5.1); the map $D\mapsto\beta_k(D)$ is the *D-flow*              |
| $\sigma(w)$, $p/q$, $M$                    | certificate score $q\cdot\#\text{ones}(w)-p\,\lvert w\rvert$, target density, maximal score: $q\,f_{k,D}(n)\le pn+M$                                     |
| $\operatorname{cap}_3(\mathbb Z_n)$        | largest size of a subset of $\mathbb Z/n\mathbb Z$ with no nontrivial 3-AP (A304884)                                                                     |
| $I_3(N)$, $T(N,j)$                         | number of 3-AP-free subsets of $[N]$; number of those with $j$ elements (A051013, A334187)                                                               |
| $Z_N(z)$                                   | independence polynomial $\sum_j T(N,j)z^j$ of $H_3(N)$                                                                                                   |
| $H_3(N)$                                   | 3-uniform hypergraph on $[N]$ whose edges are the 3-APs                                                                                                  |
| $\mathrm{SA}_1(N)$                         | first-round Sherali–Adams value on $H_3(N)$                                                                                                              |
| $\mathrm{SA}_1^{+}(N)$                     | first PSD lift ($\mathrm{SA}_1$ plus a PSD moment matrix); written $G(N)$ before v0.5.0, renamed because `docs/NOTATION.md` uses $G_k(N)$ for the defect |
| $G_k(N)$                                   | defect $\log(N/r_k(N))$                                                                                                                                  |
| $U(N)$                                     | pure linear second-round Sherali–Adams value, also written $\mathrm{SA}_{R2}(N)$                                                                         |
| $L_2(n)$                                   | order-two Lasserre (Boolean SoS of degree 4) value                                                                                                       |
| $s_k(N)$                                   | least size of an inclusion-maximal $k$-AP-free subset of $[N]$                                                                                           |
| $H_m$                                      | Heisenberg group over $\mathbb Z/m$                                                                                                                      |
| $\log$                                     | natural logarithm; $\log_2$ when base 2 is meant                                                                                                         |
| $f\sim g$, $f=o(g)$, $f=O(g)$, $f\asymp g$ | $f/g\to1$; $f/g\to0$; $\lvert f\rvert\le Cg$ eventually; $f=O(g)$ and $g=O(f)$                                                                           |
| $x\approx0.4194$                           | decimal shown to the printed digits; upper bounds are rounded up and lower bounds down                                                                   |
| E$nn$, OI$nn$, CP$nn$, AX$nn$, GR$nnn$     | erratum, sweep item, conflict, owner-only action, Grok findings row                                                                                      |

Notation for the whole series. This table is the canonical symbol list
of the atlas; the prose and glyph conventions (when to write ≤ or `\le`,
claim wording, rounding, register ids) are in `docs/NOTATION.md`.
Definitions are in \[P1, §3\].

**Progressions.** A $k$-AP is a set $\{a,a+d,\dots,a+(k-1)d\}$ with
$d\ge1$. $r_k(N)$ is as in §1; $r_k(N)\le r_{k+1}(N)$ because a
$k$-AP-free set is $(k+1)$-AP-free. $\alpha_k(N)=r_k(N)/N$.

**Bounded differences.** For $D\ge1$ let $f_{k,D}(n)$ be the maximum
number of ones in a 0/1 word of length $n$ with no $k$ ones in positions
$a,a+d,\dots,a+(k-1)d$ for $1\le d\le D$. Write $f_D=f_{3,D}$. The
bounded-difference density is $\beta_k(D)=\lim_{n\to\infty}f_{k,D}(n)/n$
(Lemma 5.1). This model is due to Raff and Zeilberger (Raff and
Zeilberger 2009); the atlas calls the sequence $D\mapsto\beta_k(D)$ the
*D-flow*.

**Counting.** $I_3(N)$ is the number of 3-AP-free subsets of $[N]$
(A051013). $T(N,j)$ is the number of $j$-element 3-AP-free subsets
(A334187), and $Z_N(z)=\sum_j T(N,j)z^j$ is the *independence
polynomial* of the 3-AP hypergraph $H_3(N)$. “Top-coefficient
log-concavity at $N$” means $T(N,r-1)^2\ge T(N,r-2)T(N,r)$ with
$r=r_3(N)$.

**Saturation.** $s_k(N)$ is the minimum size of an inclusion-maximal
$k$-AP-free subset of $[N]$ (the “opposite” of \#142).

**Cyclic.** $\operatorname{cap}_3(\mathbb Z_n)$ is the maximum size of a
subset of $\mathbb Z/n\mathbb Z$ with no nontrivial 3-AP (A304884).

**Relaxations.** Let $H_3(N)$ be the 3-uniform hypergraph on $[N]$ whose
edges are the 3-APs. All relaxations below maximise $\sum_i y_{\{i\}}$.

- *First-round Sherali–Adams* $\mathrm{SA}_1(N)$: moments $y_S$ for
  $|S|\le2$ satisfying the products of each edge inequality
  $x_a+x_b+x_c\le2$ and each bound $0\le x_i\le1$ with one further
  factor $x_j$ or $1-x_j$ (Sherali and Adams 1990).
- *First PSD lift* $\mathrm{SA}_1^{+}(N)$: $\mathrm{SA}_1$ plus positive
  semidefiniteness of the $(N+1)\times(N+1)$ moment matrix (Burer and
  Vandenbussche 2006).
- *Pure linear second-round Sherali–Adams* $U(N)=\mathrm{SA}_{R2}(N)$:
  degree-3 moments, constraints are (a) all eight sign patterns
  $\prod_{i\in T}x_i^{\pm}\ge0$ on triples $T$ (“atoms”), (b) each edge
  inequality $2-x_a-x_b-x_c\ge0$, and (c) each edge inequality
  multiplied by $x_ux_v$, $x_u(1-x_v)$, $(1-x_u)x_v$ or
  $(1-x_u)(1-x_v)$; with $y_T=0$ for every 3-AP $T$. No PSD constraint.
  This is exactly the formulation reconstructed by
  `neon4-dossier/lab/verify_sa_round2_certs.py`.
- *Order-two Lasserre* $L_2(n)$: moments $y_S$ for $|S|\le4$,
  $y_\varnothing=1$, $y_S=0$ if $S$ contains a 3-AP, and
  $(y_{I\cup J})_{|I|,|J|\le2}\succeq0$ (Lasserre 2001). (The atlas also
  calls this “Boolean SoS4”.)

**Groups.** In the Heisenberg group $H_m$ with elements
$(x,y,z)\in(\mathbb Z/m)^3$ and product
$(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$, a right 4-progression is
$\{a,ag,ag^2,ag^3\}$ with four distinct elements.

**Games.** In the Maker–Breaker 3-AP game on $[N]$ two players
alternately claim unclaimed integers; Maker wins by owning a 3-AP.

# 5 Verification architecture

The atlas uses four layers of evidence, each with a different failure
mode.

1.  **Lean 4 kernel.** Zero-Mathlib projects (`neon4-dossier/lean`, Lean
    4.35.0; `lean/`, the patched \#142 statement) are built in CI with
    `lake build --wfail`, `leanchecker`, an axiom audit (`#print axioms`
    within `propext`, `Classical.choice`, `Quot.sound`) and a negative
    tamper test that must fail. Neon additionally reports five
    independent kernels (leanchecker, leanchecker-paranoid, con-leche,
    con-ron, nanoda) accepting all 40 audited declarations (Neon C32;
    single run on the MSI, not re-run in CI). Mathlib drafts
    (`erdos142-opus-computation/lean_drafts`,
    `neon4-dossier/upstream-proposal`) compile in an optional workflow
    (`.github/workflows/grok-lean-mathlib.yml`) and carry 8 quarantined
    `sorry`s (§11).
2.  **Exact certificates.** Bounded-difference upper bounds are integer
    potential certificates: for a target density $p/q$, every legal
    transition in a finite history graph satisfies an integer inequality
    whose closure proves $q\,f_D(n)\le pn+M$ (Lemma 5.2). Lower bounds
    are explicit periodic words checked at every cyclic start.
    Relaxation upper bounds are rational dual certificates whose
    constraint rows are *reconstructed from symbolic tags* by the
    verifier, never read from the certificate.
3.  **SAT.** 312 nontrivial CNF proofs behind the Grok seat’s finite
    $r_k$ upper bounds were regenerated and their hashes matched; each
    passed `drat-trim` (Astra replay,
    `lab/astra_audit/verify_grok_encoding.py`). Since v0.5.0 all 312
    also pass the playbook’s verified chain `drat-trim -L` → LRAT →
    `cake_lpr` (CakeML, proved correct in HOL4; GR206). Only the CNF
    encoder remains unverified.
4.  **Independent replay.** Wherever possible a result is reproduced by
    a second seat with different code (for example Neon’s Rust
    $\beta_3(19)$ solver against Astra’s C++ replay; Neon’s SA$_{R2}$
    certificates against an Eshkol verifier written by the Grok seat).
    Results with only one implementation are flagged.

The CI workflow `.github/workflows/ci.yml` regenerates the registers and
runs 50 unit tests on Linux, Windows and macOS, and about 45 certificate
checkers and the Lean kernel audit on Linux; and is *informational*: a
red run is recorded as a finding, not used as a gate. A separate
blocking workflow (`grok-novelty-gate.yml`) refuses any register row
labelled “new” without a prior-art citation.

# 6 Theorems, lemmas and propositions

Each result carries a status line: **Status** (K, C, P, N, R, X as in
the claims ledger), **Source** (who proved or computed it first) and
**Evidence** (files). Proofs are given in full when they are short;
otherwise a precise reference is given.

## 6.1 Basic lemmas on bounded differences

**Lemma 5.1 (existence of $\beta_k(D)$).** For fixed $k,D$ the sequence
$f_{k,D}$ is subadditive, $f_{k,D}(m+n)\le f_{k,D}(m)+f_{k,D}(n)$, hence
$\beta_k(D)=\lim_n f_{k,D}(n)/n=\inf_n f_{k,D}(n)/n$ exists.

*Proof.* A legal word of length $m+n$ splits into a legal prefix of
length $m$ and a legal suffix of length $n$. Apply Fekete’s lemma.
$\square$

*Status:* P + K (both halves proved in Lean with Mathlib:
`GrokStmt.f_subadditive`, `GrokStmt.tendsto_beta`,
`grok-dossier/lean-ci/proofs/GrokStatements.lean`). *Source:* standard;
Raff–Zeilberger (Raff and Zeilberger 2009).

**Lemma 5.2 (strict-prefix reduction).** Fix $D$ and a rational target
$p/q$. Give a word $w$ the score
$\sigma(w)=q\cdot\#\{\text{ones of }w\}-p\cdot|w|$. Let $\mathcal P$ be
the set of legal words all of whose nonempty prefixes have strictly
positive score. If $\sigma(w)\le M$ for every $w\in\mathcal P$, then
$\sigma(w)\le M$ for every legal word $w$, and so $q\,f_D(n)\le pn+M$
for all $n$ and $\beta_3(D)\le p/q$.

*Proof.* Let $w$ be legal. If $w\notin\mathcal P$ and $w$ is nonempty,
let $u$ be its shortest nonempty prefix with $\sigma(u)\le0$ and write
$w=uv$. Then $v$ is legal (a suffix of a legal word), $|v|<|w|$, and
$\sigma(w)=\sigma(u)+\sigma(v)\le\sigma(v)$. Iterating ends at the empty
word (score $0\le M$, since the empty word is vacuously in $\mathcal P$)
or at a word of $\mathcal P$. $\square$

*Status:* P. *Source:* Astra (`lab/astra_prefix_density/README.md`,
`lab/astra_cyclic27/`). The finite exploration of $\mathcal P$ through
its last $2D$ bits is what makes the certificates at $D\ge27$ feasible:
the full De Bruijn-type state graph at $D=19$ already has
$14{,}273{,}328$ vertices and $19{,}925{,}242$ edges (Neon C16), whereas
the strict-prefix graph at $D=27$ needs $79{,}685$ histories
(`grok-dossier/beta_ladder/ladder.json`).

## 6.2 The bridge between the D-flow and $r_3$

**Theorem 5.3 (sandwich).** For every $D\ge1$,
$$\max_{n\ge1}\frac{r_3(n)}{n+D}\;\le\;\beta_3(D)\;\le\;\min_{1\le m\le 2D+1}\frac{r_3(m)}{m}.$$

*Proof.* Lower bound: let $A\subseteq[n]$ be 3-AP-free with $|A|=r_3(n)$
and repeat the block “indicator of $A$, then $D$ zeros” with period
$n+D$. Two ones in different blocks are more than $D$ apart, so a
forbidden triple with step $d\le D$ lies in one block and hence in $A$,
which is impossible. The word has density $r_3(n)/(n+D)$. Upper bound: a
window of length $m\le2D+1$ in a legal word contains no 3-AP at all,
since any 3-AP inside it has step $\le(m-1)/2\le D$; so it holds at most
$r_3(m)$ ones. Tile a long word by such windows and use Lemma 5.1.
$\square$

*Status:* The padding and finite-window bounds are proved in Lean for
every $k\ge2$, conditional on the limiting density specification. For
$k=3$ the admissibility predicates agree on every word of length at most
$2(D+1)$. The first longer interval contains the triple $0,D+1,2(D+1)$.
This threshold is sharp for agreement of predicates. Two different
families of admissible sets can still have the same maximum size. For
the originally tabulated windows, the comparison at $D=51$ gives
$32/173\le3/13\le27/103$. Grok and Opus supplied the earlier finite
comparisons. The hypotheses and proof are in `lean/CutoffWindow.lean`.
The independent three-term formalization proves both bounds as
`GrokStmt.thm5_3` in
`grok-dossier/lean-ci/proofs/GrokSandwichLower.lean`.

**Theorem 5.4 (finite certificate inequality).** If Lemma 5.2 certifies
$p/q$ at cutoff $D$ with maximal score $M_D$, then for all $n\ge1$
$$r_3(n)\le f_D(n)\le\Big\lfloor\frac{pn+M_D}{q}\Big\rfloor .$$

*Proof.* A 3-AP-free subset of $[n]$ is a legal word for every $D$, and
Lemma 5.2 bounds its score by $M_D$. $\square$

Let $E(n)$ denote the minimum of these bounds over the 38 rows with
$1\le D\le38$. A comparison with OEIS A003002 for $1\le n\le211$ gives
equality at 29 values, the last at $n=44$. At $n=211$ it gives
$E(211)=59$ and $r_3(211)=43$. *Evidence:*
`grok-dossier/beta_decay_grok.py` and
`grok-dossier/beta_ladder/ladder.json` (Grok seat).

**Corollary (strictness for every $n\ge45$).** Each of the 38 slopes is
at least $10/39$. Each floor in the minimum therefore increases by at
least $\lfloor211\cdot10/39\rfloor=54$ when $n$ increases by 211.
Splitting a progression-free set into consecutive intervals gives
$r_3(n+211)\le r_3(n)+43$. Since $E(n)\ge r_3(n)$, we obtain
$E(n+211)-r_3(n+211)\ge11$ for every $n\ge0$. The finite comparison
covers $45\le n\le210$. The value of $r_3(212)$ remains open.

*Evidence:* `lean/CertificateGap.lean` proves interval subadditivity for
all $k\ge1$ and the per-row gap conditional on the certified slope, line
bound, and 211-site bound. The finite input checks are in
`lab/tests/test_certificate_gap.py`.

**Theorem 5.5 (no power law).** As $D\to\infty$, $\beta_3(D)=D^{-o(1)}$.
Precisely, for large $D$,
$$c(\log D)^{1/9}\;\le\;\log\frac1{\beta_3(D)}\;\le\;C\sqrt{\log D}+\log2,$$
and with Raghavan’s unrefereed bound the left side improves to
$c(\log D)^{1/6-o(1)}$.

*Proof.* By Theorem 5.3 with $n=D$, $\beta_3(D)\ge r_3(D)/(2D)$, and
Behrend–EHPS gives $r_3(D)/D\ge\exp(-C\sqrt{\log D})$. By Theorem 5.3
with $m=2D+1$ and Bloom–Sisask (Bloom and Sisask 2023a) (a preprint;
with refereed Kelley–Meka the exponent is $1/12$),
$\beta_3(D)\le r_3(2D+1)/(2D+1)\le\exp(-c(\log D)^{1/9})$. $\square$

*Consequence.* Any fit $\beta_3(D)\approx aD^{-\alpha}$ with $\alpha>0$
is asymptotically false regardless of its $R^2$. On the 13 drop points
in $3\le D\le51$, least-squares fits of $\log(1/\beta)$ against
$\sqrt{\log D}$, $\log D$, $(\log D)^{1/6}$ and $\log\log D$ have
residual sums of squares $0.0292$, $0.0258$, $0.0366$, $0.0419$; the
best power $(\log D)^g$ has $g=0.93$. Two-parameter fits on 13 points
cannot separate these shapes; the ladder does not measure the decay
exponent (`grok-dossier/BETA_DECAY_GROK.md`). *Status:* P + K for the
qualitative statement: $\log\beta_3(D)/\log D\to0$ is `GrokStmt.thm5_5`
(`grok-dossier/lean-ci/proofs/GrokThm55.lean`), which uses Theorem 5.3
at $n=D$ and Mathlib’s Behrend bound $r_3(N)\ge N\exp(-4\sqrt{\log N})$.
For $D\ge1$, `GrokStmt.beta_three_lower` proves
$\beta_3(D)\ge\frac12\exp(-4\sqrt{\log D})$. Taking logarithms gives the
displayed upper bound on $\log(1/\beta_3(D))$ with $C=4$. The growing
lower bounds on this logarithm use the cited papers. *Source:* Grok
seat. Probably folklore.

**Theorem 5.6 (certified ladder).** The values in Table 1 (§6) are
exact, except where an interval is given. In particular
$\beta_3(D)=8/27$ for $19\le D\le26$, $\beta_3(27)=2/7$, and
$\beta_3(D)=3/13$ for $39\le D\le51$, while
$14/65\le\beta_3(52)\le11/48<3/13$.

*Status:* C. *Sources:* $D\le17$ Raff–Zeilberger; $D=18$ canonical lab
and Neon; $19\le D\le26$ Neon 4 (two Rust solvers), replayed by Astra in
C++; $D=27$ Astra (two maximizing period-28 orbits); $28\le D\le51$
Astra; $D=52$ upper Neon (C37), lower Astra
(`lab/atlas_review_20261130/cutoff52-witness.json`). The Grok seat
independently replayed $D\le38$ (`grok-dossier/beta_ladder/`).

**Proposition 5.7 (the $D=12$ Roth escape).** The extremal periodic word
for $\beta_3(12)=56/177$ contains a 3-AP of step 13, and every fully
3-AP-free periodic word of period $p\ge13$ has density at most
$\operatorname{cap}_3(\mathbb Z_{19})/19=6/19$; the margin is
$56/177-6/19=2/3363$. For $D\le16$, $D=12$ is the only cutoff at which
the bounded-difference optimum is not attained by a progression-free
word. *Status:* C. *Source:* MCode (BOUND_ZOO MCB06), via a cyclic MILP.
*Analogue for $k=4$:* Neon C39 finds escapes at $D=11$ ($27/56$, period
56) and $D=12,13$ ($33/70$, period 140).

## 6.3 The ratio question

**Proposition 5.8.** Let $\theta$ be such that
$r_3(N)\le N\exp(-c(\log N)^{\theta}/L(N))$ with $L(N)=(\log N)^{o(1)}$.
If $\lceil\log_2 m\rceil>1/\theta$, then $r_3(N)/r_m(N)\to0$. With
$\theta=1/6$ (Raghavan, $L=(\log\log N)^{1/6}$) this holds for $m\ge65$;
with $\theta=1/9$ (Bloom–Sisask) for $m\ge513$; with $\theta=1/12$
(Kelley–Meka) for $m\ge4097$.

*Proof.* Rankin–O’Bryant (Rankin 1961; O’Bryant 2011) give
$r_m(N)\ge N\exp(-C_m(\log N)^{1/n})$ with $n=\lceil\log_2m\rceil$. Then
$\log(r_3/r_m)\le -c(\log N)^\theta/L(N)+C_m(\log N)^{1/n}\to-\infty$
when $1/n<\theta$. For $\theta=1/t$ this means $n\ge t+1$,
i.e. $m\ge2^t+1$. $\square$

**Corollary 5.9.** Assuming Proposition 5.8, some fixed $j$ with
$3\le j\le64$ has $\liminf_{N\to\infty}r_j(N)/r_{j+1}(N)=0$. For every
$N\ge1$, the unconditional pointwise inequality is
$\min_{3\le j\le64} r_j(N)/r_{j+1}(N)\le \bigl(r_3(N)/r_{65}(N)\bigr)^{1/62}$.
An index attaining this minimum can depend on $N$.

*Proof.* $r_3/r_{65}=\prod_{j=3}^{64}r_j/r_{j+1}$ with every factor in
$(0,1]$; if every factor had a positive liminf the product would too.
Each of the 62 factors is at least their minimum. Multiplying these
inequalities and taking the 62nd root gives the quantitative bound.
$\square$

*Status:* P + K for the pointwise bound at every $N\ge1$
(`GrokStmt.cor5_9_pointwise`) and for the implication from Proposition
5.8 to the fixed-index liminf conclusion (`GrokStmt.cor5_9_of_prop5_8`,
`grok-dossier/lean-ci/proofs/GrokCor59.lean`), while Proposition 5.8
itself is only stated in Lean; $m\ge65$ depends on Raghavan’s unrefereed
preprint and $m\ge513$ on Bloom–Sisask’s arXiv note, which has no
journal record either; refereed work alone (Kelley–Meka, FOCS 2023)
gives $m\ge4097$ (E26). The asymptotic argument leaves the fixed index
unidentified and gives small ratios along a subsequence. Convergence of
the full sequence remains open. *Source:* first recorded in the atlas by
`lab/RATIO_NOTE.md` and by an Opus Lean statement
(`FV142V.weakRatio_4096`, a `sorry`); restated with exact inputs by the
Grok seat (`grok-dossier/R3_RJ_REMARK.md`). *Priority:* no published
statement found (search log in that file); likely folklore. A question
to Raghavan was drafted but **not sent**.

**Quantitative form with published analytic inputs (derived).** There
exist a fixed $j$ with $3\le j\le4096$ and a constant $d>0$ such that

$$
E_j=\{N\ge1:r_j(N)/r_{j+1}(N)\le\exp(-d(\log N)^{1/12})\},
\qquad \limsup_{M\to\infty}\frac{|E_j\cap[1,M]|}{M}\ge\frac{1}{4094}.
$$

*Proof.* Put $L=\log N$. The Kelley–Meka upper bound and O’Bryant’s
lower construction give $r_3(N)\le N\exp(-cL^{1/12})$ and
$r_{4097}(N)\ge N\exp(-CL^{1/13})$ for positive constants $c,C$ and all
sufficiently large $N$. Since $CL^{1/13}\le(c/2)L^{1/12}$ eventually,
the product of the 4,094 adjacent ratios from 3 through 4096 is at most
$\exp(-(c/2)L^{1/12})$. At least one factor satisfies the defining
inequality of $E_j$ with $d=c/8188$. The union of these 4,094 sets
contains all sufficiently large lengths. Finite subadditivity of upper
density gives one fixed set with upper density at least $1/4094$. Along
it the adjacent ratio tends to zero, and positivity gives zero liminf
for the same index.

*Formal scope (proof-checked).*
`GrokStmt.fixed_index_4096_from_estimates` derives both conclusions from
the two analytic estimates supplied as Lean hypotheses. The mathematical
conclusion uses the published estimates. The identity of the index and
convergence along all lengths remain open. [Analytic inputs, proof and
Lean
statement](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/fixed_index_density/README.md)

## 6.4 Relaxation hierarchies on $H_3(N)$

**Theorem 5.10 (first-round Sherali–Adams).** $\mathrm{SA}_1(N)=4N/7$
for every $N\ge11$, and $\mathrm{SA}_1(10)=166/29$.

*Status:* C (15 exact rational primal/dual pairs plus a
block-restriction argument, `lab/astra_sa_blocks/`, re-checked in CI);
the lower bound $\ge4N/7$ for all $N$ is also K (Neon,
`SoSBarrier.sa2_full_four_sevenths_barrier`, which names the first round
“$\mathrm{SA}_2^{\text{full}}$”). *Source:* Astra with Neon’s moment
witness. *Prior art:* Dash’s 2001 thesis has the $N/2$ barrier for a
different (Lovász–Schrijver) hierarchy; the exact value $4N/7$ was not
found in the literature.

**Theorem 5.11 (first PSD separation).** The first PSD lift equals the
first linear lift for $N\le14$ and is strictly smaller for every
$N\ge15$; $25/3\le\mathrm{SA}_1^{+}(15)\le433/51$. For all $N\ge7$ and
$L\ge1$, $(N+1)/2\le\mathrm{SA}_1^{+}(N)\le(N+L-1)(L+1)/(2L)$, so the
limiting density is exactly $1/2$.

*Status:* C for the threshold (`lab/astra_psd_onset/`,
`lab/astra_psd_cut/`), P for the window bound
(`seats/astra-psd-windows.md`). *Source:* Astra. Burer–Vandenbussche
(Burer and Vandenbussche 2006) report numerics only.

**Lemma 5.12 (subadditivity of $U$).** $U(a+b)\le U(a)+U(b)$,
$U(1)\le1$, $U(3)\le2$, and $U(N)\ge r_3(N)$.

*Proof.* Given a feasible moment vector on $[a+b]$, restrict it to the
moments supported in $\{1,\dots,a\}$, and translate those supported in
$\{a+1,\dots,a+b\}$ to $\{1,\dots,b\}$. Every constraint of $U$ on a
sub-interval (atoms, edge inequalities, their products with pair
factors, and $y_T=0$ on 3-APs) is also a constraint on $[a+b]$, and
translation maps 3-APs to 3-APs, so both restrictions are feasible; the
objective splits. $U(1)\le1$ follows from the atom $1-x_1\ge0$ and
$U(3)\le2$ from the edge $\{1,2,3\}$. The indicator of a 3-AP-free set
gives a feasible integral point, so $U(N)\ge r_3(N)$. $\square$

**Theorem 5.13 (second-round SA is strictly below one half from 17
on).** $U(N)<N/2$ for every $N\ge17$, and $U(N)\ge N/2$ for every
$N\le16$. Moreover
$$\lim_{N\to\infty}\frac{U(N)}N=\inf_N\frac{U(N)}N\le\frac{U(26)}{26}\le\frac{123372457}{260000000}=0.47450945 .$$

*Proof.* For $N\le16$, $r_3(N)\ge N/2$ (A003002), so $U(N)\ge N/2$ by
Lemma 5.12. Rational dual certificates give $U(N)<N/2$ for
$N=17,\dots,26$: $N=16$–$19$ by Neon (AX07), $N=20$ by Astra
($U(20)\le1198211/125000$) and the Grok seat ($\le95855759/10^7$), and
$N=17,20$–$25$ by the Grok seat, each re-verified by Neon’s
reconstructing verifier and by an independent Eshkol verifier. The Grok
values are $U(17)\le2071583/250000$, $U(21)\le100402677/10^7$,
$U(22)\le13100797/1250000$, $U(23)\le109452849/10^7$,
$U(24)\le57044927/(5\cdot10^6)$, $U(25)\le118697327/10^7$,
$U(26)\le123372457/10^7$ (1023 dual terms, 223 600 constraint rows;
verified on 1 Dec 2026 by the Eshkol verifier and by Neon’s
reconstructing verifier with `--require-below-half`). (Before the $N=26$
certificate, $U(26)\le U(23)+U(3)\le12.9452849<13$ already closed
$N=26$.) For $N\ge27$, Astra’s block cover
(`lab/atlas_review_20261130/SA_BLOCKS.md`, checked by
`verify_sa_blocks.py` in CI) writes $N$ as a sum of certified blocks
with strict per-block slack. The limit statement is Fekete’s lemma
applied to Lemma 5.12. $\square$

*Status:* C + P. *Source:* Neon (certificates 16–19, onset at 17), Astra
(block subadditivity, $N\ge27$, $U(20)$), Grok seat (certificates 17,
20–26, closure of 22–26, limit bound). *Scope:* this is a statement
about a relaxation. It says the relaxation’s density bound falls below
$1/2$; it says nothing new about $r_3$, whose density is far smaller.
Edition 2.1 stated the limit bound from $N=25$ ($<0.47478931$); the
direct $N=26$ certificate improves it (P-7). Astra’s separate $N=26$
certificate (`lab/atlas_review_20261130/sa_N26.json`,
$U(26)\le12.353687$) is consistent with it and weaker.

**Proposition 5.14 (order-two Lasserre).**
$L_2(17)\le40007124496144471/(5\cdot10^{15})\approx8.00142<17/2$,
$L_2(19)\le41311698349313621/(5\cdot10^{15})$ and
$L_2(23)\le46363623121702599/(5\cdot10^{15})$; restriction to blocks
gives limiting density strictly below $1/2$. Numerically (interior
point, Clarabel through cvxpy), $L_2(n)=r_3(n)$ to six decimals for
$9\le n\le17$.

*Status:* C for the three bounds (`lab/astra_lasserre2/check.py`, in
CI), N for the equalities (`grok-dossier/lasserre2/run_n8_17.txt`).
*Source:* Astra (certificates), Grok seat (numerical replay). *Open:* a
rational certificate that $L_2(17)=8$; $L_2(n)$ for $n\ge18$ (11.4 GB at
$n=18$ ran out of memory on the shared box).

## 6.5 Constructions

**Proposition 5.15 (the integer-dimension “ripple” is not real).** Let
$g(d)=d\log2+2\log N/d$, the leading log-loss of Behrend’s construction
as a function of the dimension, minimised at $d^*=\sqrt{2\log N/\log2}$
with $g(d^*)=2\sqrt{2\log2\,\log N}$. For every real $\delta$ with
$d^*+\delta>0$,
$$g(d^*+\delta)-g(d^*)=\frac{\log2\,\delta^2}{d^*+\delta}.$$ Hence
rounding $d^*$ to the nearest integer ($|\delta|\le1/2$) costs at most
$\log2/(4(d^*-\tfrac12))=(1+o(1))\,0.10202/\sqrt{\log N}\to0$ in the
exponent, a multiplicative factor tending to 1.

*Proof.* Using $2\log N=d^{*2}\log2$:
$g(d^*+\delta)-g(d^*)=\delta\log2-\frac{2\log N\,\delta}{d^*(d^*+\delta)}=\delta\log2\big(1-\frac{d^*}{d^*+\delta}\big)=\frac{\log2\,\delta^2}{d^*+\delta}$.
$\square$

*Status:* P (exact identity), cross-checked numerically by the Grok seat
(`seats/grok-google-ai-findings.tsv` GR97) and by Neon’s Eshkol
automatic differentiation ($0.1020148/\sqrt{\log N}$, C35). *Source:*
Grok seat. It refutes a lead carried from an AI-generated transcript
into several atlas files (E07).

**Proposition 5.16 (opposite regime, $N\le2k$).** For integers $k\ge3$
and $1\le N\le2k$: $r_k(N)=N$ if $N<k$; $r_k(N)=N-1$ if $k\le N\le2k-2$,
or $N=2k-1$ with $k$ odd; $r_k(N)=N-2$ if $N=2k-1$ with $k$ even, or
$N=2k$.

*Proof.* If $N\le2k-2$, a $k$-AP with step $d\ge2$ needs
$2(k-1)\le N-1$, impossible, so the $k$-APs are the runs $[s,s+k-1]$,
$1\le s\le N-k+1$; all contain position $k$ (as $N-k+1\le k$), so
deleting it suffices and one deletion is necessary. If $N=2k-1$ the
$k$-APs are the $k$ runs, whose only common point is $k$, and the single
step-2 progression $\{1,3,\dots,2k-1\}$, which contains $k$ iff $k$ is
odd; for $k$ even, deleting $k$ and $1$ suffices. At $N=2k$ the two
disjoint consecutive $k$-site blocks require at least two deletions.
Removing $k,k+1$ hits every consecutive $k$-site interval and both
step-two parity classes. A step of at least three requires a span of at
least $3(k-1)>2k-1$. Thus two deletions suffice. $\square$

*Status:* P (all stated lengths) + K for every instance with $k\le5$
(`decide`, `grok-dossier/lean-core/GrokFinite.lean`) + C (the
independent `lab/astra_boundary/check.py` replay checks the optimum and
multiplicity for $3\le k\le50$ and $1\le N\le2k$). *Source:*
OpenCode/canonical lane, corrected by Astra (CHANGELOG 0.3.0). The
earlier statement “$r_k(N)=N-1$ for all $k\ge\lceil(N+1)/2\rceil$” (Grok
ledger row OP01) is false at $N=2k-1$, $k$ even (first case $r_4(7)=5$);
see E19.

## 6.6 Saturation (the opposite problem)

**Theorem 5.17.** (a) Every inclusion-maximal 3-AP-free
$A\subseteq[0,N)$ satisfies $2N\le2|A|+3|A|(|A|-1)$, and for every
$N\ge1$ there is a maximal one with $|A|^2\le4N$; hence
$\sqrt{2N/3}\lesssim s_3(N)\le2\sqrt N$, and $s_3(4^t)\le2^t$. (b) Every
maximal 4-AP-free $A\subseteq[0,5^t)$ has $5^t\le|A|^2$, and there is
one of size $3^t$.

*Status:* K (Neon,
`Base4Saturation.opposite_erdos_142_theta_sqrt_all_N`,
`opposite_erdos_142_pow4_exact`,
`Base5Saturation4.opposite_erdos_142_k4_pow5_sandwich`; axioms within
the standard three). *Source:* (a) is Csajbók–Nagy (Csajbók and Nagy
2025), Construction 4.12 and Theorem 4.13, here formalized from scratch
by Neon; (b) is Neon’s base-5 analogue; we found no source for it, but
the search was short. Exact values: $s_3(n)$ for $n\le65$ and $s_4(n)$
for $n\le44$ (Neon, Rust); independently re-proved by MILP for $s_3$,
$n\le49$, and $s_4$, $n\le39$, with all 109 witnesses re-checked in
Eshkol (Grok, GR174).

## 6.7 Formal statements

**Theorem 5.18 (library bridge).** The OpenAI `APFree` predicate and the
Formal Conjectures (Firsching et al. 2026) `IsAPOfLengthFree` predicate
agree for every $k\ge2$ and differ at $k=0$ and $k=1$. *Status:* K (Neon
`FormalAudit.oai_eq_fc_of_ge_two`, zero axioms). *Source:* Neon. The
mathematics is trivial; the formal cross-library check is, as far as we
know, new.

**Proposition 5.19 (tautology).** The unconstrained statement “there
exists $f:\mathbb N\to\mathbb N$ with $r_k(N)\sim f(N)$” is provable by
$f:=r_k$. *Status:* K (Neon
`FormalAudit.tautology_exploit_unconstrained_asymptotic`). The loophole
was also flagged publicly by T. Bloom (X post of 28 Nov 2026, verified
by the Grok seat).

**Proposition 5.20 (rounding and relative error).** Replacing $N$ by
$2^{\lfloor\log_2 N\rfloor}$ can prevent relative error from tending to
zero. Just below successive powers of two, the ratio of the rounded
value to $N$ tends to $1/2$. Lean checks this obstruction in
`PatchedGrammarRefutation`. The general conjecture in
`lean/Erdos142Patched.lean` has one explicit `sorry`. Its specialization
at $k=3$ invokes that same theorem. Both declarations depend on
`sorryAx`.

## 6.8 Groups and games

**Proposition 5.21 (Heisenberg versus abelian, order 64).** The maximum
size of a subset of $H_4$ with no four distinct terms $a,ag,ag^2,ag^3$
is 32. For the same notion in abelian groups of order 64:
$(\mathbb Z/4)^3$: 36; $(\mathbb Z/8)^2$: 28;
$\mathbb Z_2^2\times\mathbb Z_{16}$: 32;
$\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$: 32; $\mathbb Z_{64}$:
at least 24 (search hit its time limit). For odd moduli a change of
coordinates maps right-power progressions in $H_m$ to affine
progressions, so the hypergraph cannot distinguish the structures there;
for $m=5$ the optimum lies in $[42,44]$.

*Status:* C ($H_4$: MCode via Tsotchke’s libirrep, Astra’s exhaustive
certificate, Grok’s independent replay; abelian controls: Grok, HiGHS
optimality, single implementation except $(\mathbb Z/8)^2$, which Astra
re-proved by integer exhaustion); K for the odd-modulus straightening
(Astra, seven Lean declarations); the affine interval $[42,44]$ follows
from Edel–Landjev’s projective cap theorem and plane spectra. Astra also
gives a direct 42-point witness and an elementary upper bound of 49
(`lab/astra_heisenberg/five.md`). *Reading:* “nilpotent is harder than
abelian” is control-dependent at order 64: one abelian group is harder
than $H_4$ and one is easier (E22, GR178).

**Proposition 5.22 (Maker–Breaker 3-AP game).** Maker, moving first, can
force a 3-AP in $[N]$ iff $N\ge5$; moving second, iff $N\ge10$. For
4-APs with Breaker first, the threshold is 17. *Status:* C (Neon exact
solver; Grok independent minimax for $N\le13$ and an independent negamax
agreeing on 48 of 48 values, GR175). An online encyclopedia page
claiming threshold 12 is contradicted. *Priority:* tiny exact game
values of this kind are folklore-level; no source located.

# 7 Computational records

All values below are reproduced by commands in §9. “Single
implementation” marks a value checked by only one program.

## 7.1 Bounded-difference densities

Table 1: $\beta_3(D)$, exact unless an interval is shown. Decimals of
exact values are rounded to nearest; for an interval the lower end is
rounded down and the upper end up (checked by
`papers/suite/tools/check_numbers.py`). Sources:
`grok-dossier/beta_ladder/ladder.json` ($D\le38$),
`lab/astra_prefix_density/`, `lab/astra_prefix_crosscheck/cutoff39.md`
($39$–$51$), `neon4-dossier/CLAIMS.md` C37 and
`lab/atlas_review_20261130/cutoff52-witness.json` ($52$).

| $D$   | $\beta_3(D)$      | decimal                | min. period | first source; replays                                             |
|-------|-------------------|------------------------|-------------|-------------------------------------------------------------------|
| 1–2   | $2/3$             | 0.666667               | 3           | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 3     | $1/2$             | 0.500000               | 4           | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 4–8   | $4/9$             | 0.444444               | 9           | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 9     | $2/5$             | 0.400000               | 10          | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 10    | $4/11$            | 0.363636               | 11          | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 11    | $1/3$             | 0.333333               | 12          | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 12    | $56/177$          | 0.316384               | 177         | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 13–17 | $6/19$            | 0.315789               | 19          | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 18    | $6/19$            | 0.315789               | 19          | canonical lab + Neon (7,207,773 states); Grok replay              |
| 19–26 | $8/27$            | 0.296296               | 27          | Neon 4 (2 Rust solvers), Astra C++ replay; Grok replay            |
| 27    | $2/7$             | 0.285714               | 28          | Astra (strict prefix); Grok replay                                |
| 28    | $8/29$            | 0.275862               | 29          | Astra (strict prefix); Grok replay                                |
| 29–36 | $10/37$           | 0.270270               | 37          | Astra (strict prefix); Grok replay                                |
| 37–38 | $10/39$           | 0.256410               | 39          | Astra (strict prefix); Grok replay                                |
| 39–51 | $3/13$            | 0.230769               | 52          | Astra (closed 39–51); Neon $4/17$ interim                         |
| 52    | $[14/65,\,11/48]$ | \[0.215384, 0.229167\] | 65 (lower)  | Neon C37 (upper), Astra (lower witness)                           |

The drop points ($D=3,4,9,10,11,12,13,19,27,28,29,37,39$) are the only
informative data for decay fits (13 points). The certificate graph sizes
grow from 3 histories at $D=1$ to 2,978,198 at $D=37$ (strict-prefix
exploration) and 16,132,384 histories for Neon’s $D=52$ upper bound.

Table 2: $\beta_k(D)$ for $k\ge4$. Sources: `neon4-dossier/CLAIMS.md`
C17, C38, C39; `grok-dossier/beta_ladder/k_ladder.json` (Grok replay of
$k=4$, $4\le D\le21$; $k=5$, $D=5,6$; $k=6$, $D=4$).

| $k$ | $D$    | $\beta_k(D)$  | note                                                                                                                                                                                                                                                                                                                                                                                                                             |
|-----|--------|---------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| 4   | 1, 2–3 | $3/4$, $2/3$  | Raff–Zeilberger; Neon replay                                                                                                                                                                                                                                                                                                                                                                                                     |
| 4   | 4      | $3/5$         | Raff–Zeilberger; Neon, Grok replay                                                                                                                                                                                                                                                                                                                                                                                               |
| 4   | 5–6    | $4/7$         | Raff–Zeilberger; Neon, Grok replay                                                                                                                                                                                                                                                                                                                                                                                               |
| 4   | 7–8    | $6/11$        | Raff–Zeilberger; Neon, Grok replay                                                                                                                                                                                                                                                                                                                                                                                               |
| 4   | 9–10   | $6/11$        | Neon (new beyond RZ); Grok replay                                                                                                                                                                                                                                                                                                                                                                                                |
| 4   | 11     | $27/56$       | Neon; period 56, contains a 4-AP of step 12 (Roth escape); Grok replay                                                                                                                                                                                                                                                                                                                                                           |
| 4   | 12–13  | $33/70$       | Neon; period 140, step-14 4-AP (Roth escape); Grok replay (upper bound in C only)                                                                                                                                                                                                                                                                                                                                                |
| 4   | 14–16  | $8/17$        | Neon; Grok replay                                                                                                                                                                                                                                                                                                                                                                                                                |
| 4   | 17–21  | $5/11$        | Neon; Grok replay                                                                                                                                                                                                                                                                                                                                                                                                                |
| 4   | 22     | $16/39$       | A period-78 word has 32 occupied sites. The all-length upper bound is $39f_{4,22}(n)\le16n+236$. [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-future/README.md) |
| 4   | 23–26  | $11/27$       | Neon’s period-27 word of weight 11 avoids every step through 26. The cutoff-23 certificate gives $27f_{4,23}(n)\le11n+166$ for every $n$. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff23-26/README.md)                                                                                                                         |
| 4   | 27     | $\le11/27$    | Monotonicity gives the upper bound. The period-27 construction fails at step 27. The exact value is open.                                                                                                                                                                                                                                                                                                                        |
| 5   | 5      | $2/3$         | Raff–Zeilberger; Grok replay                                                                                                                                                                                                                                                                                                                                                                                                     |
| 5   | 6      | $11/17$       | MCode and Neon (period 34); Grok replay                                                                                                                                                                                                                                                                                                                                                                                          |
| 5   | 7–24   | $16/25$       | The finite upper inequality is $25f_{5,D}(n)\le16n+96$. A period-25 word attains the density through cutoff 24. The cyclic 16-point construction appears in Halbeisen and Halbeisen (2005). [Interval proof, evidence and prior art](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/atlas_review_20261130/k5-cutoff7.md)                                                          |
| 5   | 25     | $[5/9,\,5/8]$ | A period-27 word gives the lower bound. Two integer enumerations establish $8f_{5,25}(n)\le5n+42$. [Strict-drop proof and certificates](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/atlas_review_20261130/k5-cutoff25.md)                                                                                                                                                      |
| 6   | 1, 2–4 | $5/6$, $4/5$  | Raff–Zeilberger; Neon replay                                                                                                                                                                                                                                                                                                                                                                                                     |

For every length $n$, the chosen period-78 rotation gives
$16n\le39f_{4,22}(n)$. The independent coordinate-based verifier
reconstructed 811,806,470 positive-prefix visits from 1,130,075
checkpoints and checked the upper inequality. A 20-point word of length
34 gives $39\cdot20-16\cdot34=236$, proving optimality of the additive
constant at this slope. Lean checks the periodic lower bound and the
implication from the all-word upper inequality to this exact density.
The finite upper computation remains computer-assisted. [Periodic
witness and Lean
proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-lower/README.md)
· [Upper certificate and independent
replay](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff22-future/README.md)

At cutoff 23 the limiting density drops by exactly $1/351$. For
$23\le D\le26$ the same upper certificate applies because every
admissible word at cutoff $D$ also meets the cutoff-23 constraints. The
periodic witness has 11 occupied residues in 27 positions and avoids
each of the 26 nonzero step residues. This gives the lower bound
simultaneously for all four cutoffs. [Cutoff-23 certificate and plateau
proof](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/cutoff23-26/README.md)

The earlier cutoff-22 upper certificates gave successive slopes $7/16$,
$13/31$, $18/43$ and $23/55$. The length-34 word attained their
respective constants 82, 178, 248 and 318. The $18/43$ integer bound
first improves the $13/31$ integer bound at $n=65$ and is strictly
smaller for every $n\ge1325$. The $23/55$ and $18/43$ affine bounds both
equal 20 at $n=34$ and differ by $(n-34)/2365$, with the earlier bound
first in the subtraction. \[P2, §4\] gives the replay of the earlier
certificates.

## 7.2 Exact values of $r_k$ and counts

Table 3: exact values and counts, with the published range for
comparison.

| quantity                            | range in atlas                                                                  | status                                  | prior art                                                |
|-------------------------------------|---------------------------------------------------------------------------------|-----------------------------------------|----------------------------------------------------------|
| $r_k(N)$, finite                    | 312 DRAT proofs (Grok): $k=3$ to $N=77$, $k=4$ to 67, $k=5$ to 102, $k=6$ to 80 | C (drat-trim; hashes replayed by Astra) | values in A003002–A003005; the proofs are infrastructure |
| $r_3(N)$                            | Opus C solver to 152                                                            | R (not replayed past OEIS)              | A003002 to 211                                           |
| $r_3(212)$                          | $\{43,44\}$; HiGHS MILP 600 s inconclusive                                      | X                                       | Ergezer 2026 reports the same interval                   |
| spot values                         | $r_3(100)=27$, $r_3(150)=35$, $r_3(211)=43$                                     | R (OEIS)                                | A003002                                                  |
| $I_3(N)$                            | to 52 (Neon), $I_3(60)=14{,}052{,}658{,}778$                                    | C                                       | A051013 to 80                                            |
| maximum-set counts                  | to 108 (Opus)                                                                   | C                                       | A262347 to 140                                           |
| $\operatorname{cap}_3(\mathbb Z_n)$ | $n\le60$ and 177 (MCode); 53, 59, 61 (Grok)                                     | C                                       | A304884, all match                                       |
| state identity                      | $\#$states of the $\beta_3(D)$ automaton $=I_3(2D)$, $D\le19$                   | C (two implementations)                 | elementary bijection                                     |

## 7.3 Relaxation hierarchy on $H_3(N)$

Table 4. Per-site values (upper bounds on the limiting density of each
relaxation).

| relaxation                       | per-site limit                      | first $N$ below $1/2$ | evidence         |
|----------------------------------|-------------------------------------|-----------------------|------------------|
| basic LP ($x_a+x_b+x_c\le2$)     | $2/3$ (constant point feasible)     | never                 | elementary       |
| $\mathrm{SA}_1$                  | exactly $4/7$ for $N\ge11$          | never                 | Thm 5.10         |
| first PSD lift $\mathrm{SA}_1^+$ | exactly $1/2$                       | never                 | Thm 5.11         |
| $\mathrm{SA}_{R2}=U$             | $\le123372457/260000000=0.47450945$ | 17                    | Thm 5.13         |
| Lasserre $L_2$                   | $\le L_2(23)/23\approx0.403162$     | 17                    | Prop. 5.14$^{a}$ |
| $r_3(N)/N$                       | $\to0$                              | 17 ($8/17$)           | Roth             |

$^{a}$ Lemma 5.12’s restriction argument applies to $L_2$ (principal
submatrices of a PSD matrix are PSD), so $L_2$ is subadditive and its
limit is at most $L_2(23)/23$.

Table 5. Second-round SA certificates (exact upper bounds; “per site” is
$U(N)/N$ rounded upward to six places, so each printed decimal is itself
an upper bound; all pass
`verify_sa_round2_certs.py --require-below-half`; CI runs both sets).

| $N$ | $U(N)\le$          | per site | producer                       |
|-----|--------------------|----------|--------------------------------|
| 16  | $8000009/10^6$     | 0.500001 | Neon                           |
| 17  | $20715833/2500000$ | 0.487432 | Neon; Grok ($2071583/250000$)  |
| 18  | $43538257/5000000$ | 0.483759 | Neon                           |
| 19  | $22829073/2500000$ | 0.480613 | Neon                           |
| 20  | $95855759/10^7$    | 0.479279 | Grok (Astra: $1198211/125000$) |
| 21  | $100402677/10^7$   | 0.478108 | Grok                           |
| 22  | $13100797/1250000$ | 0.476393 | Grok                           |
| 23  | $109452849/10^7$   | 0.475882 | Grok                           |
| 24  | $57044927/5000000$ | 0.475375 | Grok                           |
| 25  | $118697327/10^7$   | 0.474790 | Grok                           |
| 26  | $123372457/10^7$   | 0.474510 | Grok                           |

## 7.4 Saturation, log-concavity, groups and games

Saturation (Neon C07, C18, C22; Grok GR174): $s_3(16)=4$, $s_3(36)=8$,
$s_3(4^t)=2^t$ and $s_3(4^t+1)=2^t+1$ for $t\le3$; $s_4(5)=3$,
$s_4(25)=9$ with jumps at $N=2,6,26$; $s_3$ is monotone on $n\le65$ and
$s_4$ on $n\le44$.

Table 6. Top coefficients $T(N,r-2),T(N,r-1),T(N,r)$ of the 3-AP
independence polynomial, $r=r_3(N)$, and the ratio
$\rho=T(N,r-1)^2/(T(N,r-2)T(N,r))$; failure of log-concavity means
$\rho<1$. Rows $N\le70$ are in OEIS A334187 (Cariboni). Rows 70–86 were
computed by two independent programs, the Grok C counter `apfree_count`
(`grok-dossier/tsotchke-lab/results/c_lc_*.out`) and Neon’s OpenMP
counter
(`neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`),
with exact agreement on all 17 rows; rows 58–69 were also computed by
two Neon C++ counters and 58–60, 70–75 by Astra; the failing rows 58,
59, 63, 64, 65 were recomputed in Eshkol
(`grok-dossier/tsotchke-lab/results/eshkol_top_coeffs.out`). Rows marked
† (87–92) come from Neon’s counter alone. Commas group digits in every
cell.

| $N$  | $r$ | $T(N,r-2)$ | $T(N,r-1)$ | $T(N,r)$ | $\rho$  |          |
|------|-----|------------|------------|----------|---------|----------|
| 58   | 19  | 34,226     | 187        | 2        | 0.5109  | **fail** |
| 59   | 19  | 85,112     | 500        | 4        | 0.7343  | **fail** |
| 60   | 19  | 200,848    | 1,535      | 6        | 1.9552  |          |
| 61   | 19  | 479,538    | 4,600      | 14       | 3.1518  |          |
| 62   | 19  | 1,076,266  | 13,024     | 48       | 3.2834  |          |
| 63   | 20  | 33,485     | 162        | 2        | 0.3919  | **fail** |
| 64   | 20  | 86,719     | 408        | 4        | 0.4799  | **fail** |
| 65   | 20  | 205,033    | 1,096      | 8        | 0.7323  | **fail** |
| 66   | 20  | 474,641    | 3,192      | 16       | 1.3417  |          |
| 67   | 20  | 1,160,483  | 9,938      | 28       | 3.0395  |          |
| 68   | 20  | 2,723,107  | 31,144     | 108      | 3.2981  |          |
| 69   | 20  | 5,841,940  | 77,972     | 319      | 3.2623  |          |
| 70   | 20  | 12,518,830 | 206,104    | 1,046    | 3.2440  |          |
| 71   | 21  | 499,592    | 3,122      | 4        | 4.8774  |          |
| 72   | 21  | 1,208,154  | 9,496      | 26       | 2.8707  |          |
| 73   | 21  | 2,943,046  | 27,077     | 82       | 3.0380  |          |
| 74   | 22  | 79,166     | 278        | 1        | 0.9762  | **fail** |
| 75   | 22  | 210,218    | 930        | 2        | 2.0572  |          |
| 76   | 22  | 616,649    | 4,270      | 13       | 2.2744  |          |
| 77   | 22  | 1,547,301  | 13,846     | 63       | 1.9667  |          |
| 78   | 22  | 3,606,370  | 37,832     | 188      | 2.1110  |          |
| 79   | 22  | 8,831,534  | 112,578    | 635      | 2.2599  |          |
| 80   | 22  | 20,544,097 | 319,372    | 2,148    | 2.3114  |          |
| 81   | 22  | 43,181,667 | 737,418    | 5,196    | 2.4236  |          |
| 82   | 23  | 1,878,828  | 14,856     | 10       | 11.7467 |          |
| 83   | 23  | 4,510,784  | 40,610     | 84       | 4.3525  |          |
| 84   | 24  | 110,811    | 416        | 1        | 1.5617  |          |
| 85   | 24  | 280,417    | 1,306      | 4        | 1.5206  |          |
| 86   | 24  | 693,489    | 3,292      | 7        | 2.2325  |          |
| 87 † | 24  | 1,644,695  | 8,656      | 18       | 2.5309  |          |
| 88 † | 24  | 4,130,982  | 27,106     | 58       | 3.0665  |          |
| 89 † | 24  | 9,659,800  | 79,140     | 300      | 2.1612  |          |
| 90 † | 24  | 22,143,581 | 218,566    | 893      | 2.4158  |          |
| 91 † | 24  | 53,401,799 | 634,842    | 2,879    | 2.6214  |          |
| 92 † | 25  | 1,786,292  | 9,476      | 14       | 3.5906  |          |

Across all indices, not just the top, the full polynomials for $N\le70$
(from A334187) are log-concave except at the top index for
$N=58,59,63,64,65$ (Grok check of the OEIS b-file). Every failure lies
just after an increase of $r_3$, but the increases at $N=71$, $82$, $84$
and $92$ are followed by passes, so “failure after a step” is not a
rule. The plateau $r_3=24$ for $84\le N\le91$ passes throughout.

Table 7. Maximum 4-AP-free subsets (four distinct right-progression
terms) in groups of order 64 (Prop. 5.21;
`grok-dossier/tsotchke-lab/results/py_group_4ap.out`,
`lab/astra_heisenberg/`).

| group                                           | max     | status                                  |
|-------------------------------------------------|---------|-----------------------------------------|
| $H_4$ (Heisenberg mod 4)                        | 32      | C (MCode, Astra, Grok)                  |
| $(\mathbb Z/4)^3$                               | 36      | C, previously published value           |
| $(\mathbb Z/8)^2$                               | 28      | C (Grok MILP; Astra integer exhaustion) |
| $\mathbb Z_2^2\times\mathbb Z_{16}$             | 32      | C (Grok MILP, single)                   |
| $\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$ | 32      | C (Grok MILP, single)                   |
| $\mathbb Z_{64}$                                | $\ge24$ | time limit                              |

Table 8. Positional games (Neon C13, C24; Grok GR175 and GM01).

| game                              | result                                                     | replay                     |
|-----------------------------------|------------------------------------------------------------|----------------------------|
| Maker–Breaker 3-AP, Maker first   | Maker wins iff $N\ge5$                                     | Grok, $N\le13$             |
| Maker–Breaker 3-AP, Maker second  | Maker wins iff $N\ge10$                                    | Grok, $N\le13$             |
| Maker–Breaker 4-AP, Breaker first | threshold 17                                               | Grok, $12\le N\le18$       |
| Maker–Breaker 5-AP, Maker first   | Maker loses for $N\le23$ (Neon); $N=19$ both orders (Grok) | partial                    |
| Avoider–Enforcer 3-AP             | non-monotone at $5\to6$ and $6\to7$, stable from 8         | Grok, $N\le16$ both orders |

The Neon audit covers 40 declarations. All 40 pass its kernel checks and
29 are independent of `Classical.choice`. The patched formulation has
one open assumption, shared by the general theorem and its three-term
specialization. Astra’s odd-modulus coordinate change has seven checked
declarations. Section 11 gives the source-wide counts at this volume’s
build revision.

**Cyclic coset correction (MC29).** In the order-64 Heisenberg group,
four consecutive powers of $(1,1,0)$ obey every four-term cyclic coset
cardinality bound. Five consecutive powers obey every five-term bound.
Each set is itself a forbidden progression. Lean proves both
counterexamples for every coset. At modulus five any four sites on a
five-point line are consecutive after a shift. This makes cardinality
sufficient on those lines for four and five terms. The independent
five-term optimum on the order-64 group is 48. The proofs are in
`lab/astra_heisenberg/CosetCounterexample.lean`, `CosetRelaxation.lean`
and `FiveTerm.lean` in the same directory.

# 8 Novelty assessment

Following pass 4 of the playbook’s review protocol (“assume it is
already known, then try to find it”), every result is classified as
**new as far as we can tell** (a logged search found nothing), **new
only as computation or formalization** (the mathematics or the values
are known; the certificate, extension or Lean proof is ours), **known /
rediscovered**, or **unclear** (search too short). The searches covered
OEIS (A003002–A003005, A051013, A262347, A304884, A334187), the
Raff–Zeilberger tables, arXiv full-text search and Google Scholar-style
web search, erdosproblems.com/142 and its forum, and the reference lists
of the papers cited in §2, on 29–30 November 2026. They were not
exhaustive; MathSciNet and zbMATH were **not** searched (no access).

| result                                                                                                | class                                                                    | prior-art evidence                                                                                                                                                                                                                    |
|-------------------------------------------------------------------------------------------------------|--------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| $\beta_3(D)=8/27$, $19\le D\le26$; drop at 19                                                         | new as far as we can tell                                                | RZ 2009 v2 stops at $D=17$; no later table found                                                                                                                                                                                      |
| exact $\beta_3(D)$, $27\le D\le51$; $\beta_3(52)$ interval                                            | new as far as we can tell                                                | as above                                                                                                                                                                                                                              |
| $\beta_3(18)=6/19$                                                                                    | new only as computation                                                  | value continues a plateau visible in RZ                                                                                                                                                                                               |
| $\beta_4(D)$ exact for $9\le D\le26$, including $16/39$ at 22, $11/27$ at 23–26, and escapes at 11–13 | 18 exact parameter entries beyond the printed table, priority unverified | Raff–Zeilberger’s printed table stops at $D=8$                                                                                                                                                                                        |
| $\beta_5(6)=11/17$                                                                                    | new only as computation                                                  | RZ stops at $D=5$                                                                                                                                                                                                                     |
| $\beta_3(13..17)$, $\beta_4(7..8)$, $\beta_6(1..4)$                                                   | **known**                                                                | RZ 2009 (E01)                                                                                                                                                                                                                         |
| $\mathrm{SA}_1=4N/7$ for $N\ge11$                                                                     | new as far as we can tell                                                | Dash 2001 (thesis, as cited in `lab/astra_sa_blocks/`; not re-read) gives only an $N/2$ barrier for another hierarchy                                                                                                                 |
| PSD onset at 15                                                                                       | new as far as we can tell                                                | Burer–Vandenbussche 2006: numerics only                                                                                                                                                                                               |
| $U(N)<N/2$ for all $N\ge17$; limit $\le0.47450945$                                                    | new as far as we can tell                                                | no prior statement of SA round 2 on $H_3(N)$ found                                                                                                                                                                                    |
| $L_2$ certificates; numerical exactness $9\le n\le17$                                                 | unclear                                                                  | not searched beyond arXiv                                                                                                                                                                                                             |
| Theorem 5.3 (sandwich)                                                                                | unclear, likely folklore                                                 | elementary                                                                                                                                                                                                                            |
| Theorem 5.4 (certificate inequality)                                                                  | new as a bookkeeping device                                              | —                                                                                                                                                                                                                                     |
| Theorem 5.5 (no power law)                                                                            | unclear, likely folklore                                                 | two-line consequence of standard bounds                                                                                                                                                                                               |
| Prop. 5.8 and Cor. 5.9, including the fixed-index upper-density consequence from published bounds     | derived, worldwide priority unverified                                   | the Kelley–Meka and O’Bryant estimates suffice at $j\le4096$ [Analytic inputs, proof and Lean statement](https://github.com/0thernes/erdos-142-atlas/blob/152e60e1c89e9947953fe10d7a226323757162a2/lab/fixed_index_density/README.md) |
| Prop. 5.15 (ripple identity)                                                                          | new as a refutation                                                      | the claim refuted comes from an AI transcript, not the literature                                                                                                                                                                     |
| Prop. 5.16 (opposite regime)                                                                          | unclear, likely folklore                                                 | elementary                                                                                                                                                                                                                            |
| Thm 5.17(a) $s_3=\Theta(\sqrt N)$                                                                     | **known** (Csajbók–Nagy 2025); Lean formalization new                    | E05                                                                                                                                                                                                                                   |
| Thm 5.17(b) $k=4$ base-5 sandwich                                                                     | unclear                                                                  | short search only                                                                                                                                                                                                                     |
| Thm 5.18 (library bridge)                                                                             | new as formalization; math trivial                                       | —                                                                                                                                                                                                                                     |
| Prop. 5.19 (tautology)                                                                                | known (flagged publicly by Bloom)                                        | X post 28 Nov 2026                                                                                                                                                                                                                    |
| Prop. 5.21 (Heisenberg 32 vs 36, 28, 32)                                                              | unclear                                                                  | $(\mathbb Z/4)^3=36$ is published; $H_4$ value not found                                                                                                                                                                              |
| Prop. 5.22 (MB thresholds 5, 10)                                                                      | unclear, folklore-level                                                  | tiny exact values not found tabulated                                                                                                                                                                                                 |
| top-coefficient log-concavity failures, $N\le70$                                                      | **data known**                                                           | derivable from A334187 rows $\le70$ (E16); the observation itself was not found stated                                                                                                                                                |
| rows $71\le N\le84$                                                                                   | new only as computation                                                  | beyond A334187                                                                                                                                                                                                                        |
| $I_3(N)$ to 60, $\operatorname{cap}_3(\mathbb Z_n)$, max-set counts, $r_3(N)$                         | **known**                                                                | A051013, A304884, A262347, A003002 (E02–E04)                                                                                                                                                                                          |
| $r_3(212)\in\{43,44\}$                                                                                | **known**                                                                | Ergezer 2026                                                                                                                                                                                                                          |
| Behrend vs Salem–Spencer crossover at $N=27^{11}$                                                     | new only as computation                                                  | elementary once set up                                                                                                                                                                                                                |
| 312 DRAT proofs for finite $r_k$                                                                      | new only as infrastructure                                               | values known                                                                                                                                                                                                                          |

**Summary.** Nothing in this table bears on the asymptotic question. The
genuinely new items are finite exact values in a bounded-difference
model, exact values and thresholds for standard relaxations, and
formal-methods infrastructure. That is the honest size of the
contribution.

# 9 Errata

This section lists every error we know of in the literature as used by
the atlas, in the atlas’s own files, and in the Grok seat’s earlier
output. “Open” means the text is still wrong in the file named; owner
lanes fix their own files (the atlas’s merge rule forbids overwriting
another seat’s files), and handoffs are recorded in
`seats/grok-corrections-for-google-ai-lane.md` and `seats/MERGE_LOG.md`.
Line numbers refer to commit `3649ea1`.

## 9.1 Errors about the literature (made in AI-generated sources and corrected in the atlas)

| id   | wrong claim                                    | correct statement                                                                                                                         | evidence                  |
|------|------------------------------------------------|-------------------------------------------------------------------------------------------------------------------------------------------|---------------------------|
| L-1  | “\#142 is solved” (AI transcript)              | open; registry, 30 Nov 2026                                                                                                               | erdosproblems.com/142     |
| L-2  | “Kushal” Raghavan                              | Rushil Raghavan                                                                                                                           | arXiv 2603.27045          |
| L-3  | Rankin exponent for $k=4$ is $1/3$             | $1/\lceil\log_2 4\rceil=1/2$                                                                                                              | (O’Bryant 2011)           |
| L-4  | Behrend/EHPS crossover at $4.7\times10^{22}$   | mixes base-2 constants into natural-log formulas; exact integer crossover with Salem–Spencer is $27^{11}=5{,}559{,}060{,}566{,}555{,}523$ | Neon C14, BOUND_ZOO NTB11 |
| L-5  | $r_3(100)=30$; a “SAT wall” near 100–150       | $r_3(100)=27$; $r_3(150)=35$ known                                                                                                        | A003002                   |
| L-6  | EHPS use a Gaussian tilt and annuli            | EHPS use a random torus embedding and a two-dimensional block of area $\to7/24$                                                           | (Elsholtz et al. 2024)    |
| L-7  | integer-dimension ripple $\psi(\sqrt{\log N})$ | false (Prop. 5.15)                                                                                                                        | GR97                      |
| L-8  | Sanders’ bound has $(\log\log N)^5$            | $(\log\log N)^6$ (Sanders 2011)                                                                                                           | GR04; fixed (B006R)       |
| L-9  | “the order of magnitude is unknown” is a myth  | it is true and is the open problem                                                                                                        | E06                       |
| L-10 | Grokipedia: MB 3-AP threshold 12               | Maker-first 5, Maker-second 10 (Prop. 5.22)                                                                                               | GM01                      |

## 9.2 Consolidated atlas errata E01–E15 (status re-checked for this edition)

| id  | file(s)                             | error                                                                                          | status at this edition                                                                                                                                                                                                                                  |
|-----|-------------------------------------|------------------------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| E01 | D11, B043, MCB01–03, MC06, Neon C17 | priority claimed for $\beta_3(13..17)$, $\beta_4(7..8)$, $\beta_6(1..4)$, which are in RZ 2009 | **fixed** (GR119)                                                                                                                                                                                                                                       |
| E02 | B045, Neon C20                      | $I_3$ “extended to 52” lies inside A051013 (to 80)                                             | **fixed** (GR120)                                                                                                                                                                                                                                       |
| E03 | MCB05, MC02, GR106                  | $\operatorname{cap}_3(\mathbb Z_n)$ values are in A304884                                      | **fixed** (GR121)                                                                                                                                                                                                                                       |
| E04 | B047                                | “counts extend A262347 to 108”; A262347 reaches 140                                            | **fixed** (GR122)                                                                                                                                                                                                                                       |
| E05 | Neon C18                            | Csajbók–Nagy’s theorem labelled a new resolution                                               | **fixed** (C18 relabelled (E), credited)                                                                                                                                                                                                                |
| E06 | MYTHS M20                           | “order of magnitude unknown” called a myth                                                     | **fixed** (M20 now TRUE)                                                                                                                                                                                                                                |
| E07 | ripple carried as a lead            | refuted                                                                                        | **partly fixed**: ATLAS.md:138 and FIDELITY.md rows fixed; `google-ai-search/IDEAS.md:135` still lists the ripple as an added lead; DIGEST.md:24 and `white-paper/ERDOS_142_ATLAS.md:1670` keep a ripple experiment (acceptable as a check if labelled) |
| E08 | IDEAS A5, DIGEST, white paper       | Gaussian tilt/annuli attributed to EHPS                                                        | **partly fixed**: A5 is labelled speculation; white-paper:1672 still lists the search without the disclaimer                                                                                                                                            |
| E09 | DIGEST, white paper                 | GA rows cited before they existed                                                              | **fixed** (0c0638d)                                                                                                                                                                                                                                     |
| E10 | ATLAS:136, EXPERIMENTS:41, :75      | “EHPS 2.219010”                                                                                | **partly fixed**: ATLAS:298 and EXPERIMENTS:41 correct; `lab/EXPERIMENTS_2026-11-30.md:75` still says “below EHPS 2.219” (EHPS is 2.220039; 2.219010 is 555tery)                                                                                        |
| E11 | FIDELITY row 22                     | Bloom’s X post “not independently verified”                                                    | **partly fixed**: the verdict column says verified, but the same row still ends “Not independently verified here”                                                                                                                                       |
| E12 | BOUND_ZOO NTB11                     | wrong integer for $27^{11}$                                                                    | **fixed** (BOUND_ZOO.csv:88 now prints 5,559,060,566,555,523)                                                                                                                                                                                           |
| E13 | EXPERIMENTS E2                      | twin sets allow $A=B$                                                                          | **fixed** (disjoint version now treated)                                                                                                                                                                                                                |
| E14 | FIDELITY row 14                     | 11 values for 17 $N$                                                                           | **fixed** (full list given)                                                                                                                                                                                                                             |
| E15 | ATLAS, HYPOTHESES                   | Salem–Spencer “two limits”                                                                     | **fixed** (limit-point set $[1,2^{\log_3 2}]$ in ATLAS:352, :475, HYPOTHESES:31, :110)                                                                                                                                                                  |

Net: 11 of 15 fixed, 4 partly fixed, none wholly open (E07, E08, E10,
E11 have residual sentences).

## 9.3 New errata found while preparing this edition

| id  | file(s)                                                                                                                      | error                                                                                                                                                                | correction                                                                                                                                                                                      | status                                                                                                            |
|-----|------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------------------------------------------|
| E16 | Grok ledger GL05, formerly RV05 (“no source found for the coefficient triangle beyond small n”); GR173 (no A334187 citation) | top-coefficient log-concavity data treated as unpublished                                                                                                            | OEIS A334187 has every row $n\le70$, so the failures at 58, 59, 63, 64, 65 can be read off it (Grok check of the b-file). Astra had already cited A334187 (`33f77fc`). The new data begin at 71 | fixed here; register row GR181                                                                                    |
| E17 | `seats/grok-tsotchke-findings.tsv` at `3649ea1`                                                                              | the Grok seat’s last push changed its seat table without regenerating `FINDINGS.tsv`, so CI’s “Register fixed point” step fails on main (GR171, GR173, GR174 differ) | regenerate tables and manifests                                                                                                                                                                 | **fixed** in the v0.3.6 commits                                                                                   |
| E18 | `scripts/make_standard_docs.py:25` → `CLAIMS.md`                                                                             | ledger header hard-codes “Version: 0.1.0” while `VERSION` is 0.3.5                                                                                                   | read `VERSION`                                                                                                                                                                                  | fixed in v0.3.6 (minimal edit, MERGE_LOG)                                                                         |
| E19 | `lab/EXPERIMENTS_2026-11-30.md:9` (Codex lane), copied into Grok ledger OP01                                                 | “$r_k(N)=N-1$ for all $k\ge\lceil(N+1)/2\rceil$”                                                                                                                     | false at $N=2k-1$, $k$ even: $r_4(7)=5$ (the 4-APs of $[7]$ have no common element); Prop. 5.16                                                                                                 | **partly fixed**: ATLAS.md:140 corrected 2026-12-01; EXPERIMENTS:9 still states it; Grok OP01 corrected in v0.3.6 |
| E20 | `seats/grok-state-of-atlas.md` E12                                                                                           | the erratum text quotes the same integer twice and so does not show the error it reports                                                                             | the original wrong value is not recoverable from the fixed row; E12 is fixed regardless                                                                                                         | noted here                                                                                                        |
| E21 | Neon C18 text                                                                                                                | “$s_3(N)\le4\sqrt N$”                                                                                                                                                | the Lean theorem proves $|A|^2\le4N$, i.e. $s_3(N)\le2\sqrt N$ (C18 understates; nothing false)                                                                                                 | handoff to Neon                                                                                                   |
| E22 | MC25 reading                                                                                                                 | “nilpotent harder than abelian”                                                                                                                                      | control-dependent at order 64: $(\mathbb Z/8)^2$ (28) is harder than $H_4$ (32), $(\mathbb Z/4)^3$ (36) easier                                                                                  | GR178; handoff to MCode                                                                                           |
| E23 | `grok-dossier/README.md`                                                                                                     | “no existing file was edited, nothing was pushed”                                                                                                                    | stale since round 4                                                                                                                                                                             | fixed in v0.3.6                                                                                                   |
| E24 | GR171 at `cdf8835`                                                                                                           | $109452849/230000000$ rounded *down* to 0.47588195                                                                                                                   | round upward (AGRD1); current bound $0.47450945$ (v0.4.0)                                                                                                                                       | fixed in Grok files; Astra’s copy of the old decimal remains (handoff)                                            |
| E25 | earlier drafts of this paper (Kelley–Meka)                                                                                   | a guessed FOCS DOI resolved to an unrelated paper during reference checking for this edition                                                                         | correct DOI 10.1109/FOCS57990.2023.00059 (Crossref)                                                                                                                                             | caught before publication; recorded as a near miss                                                                |
| E26 | ATLAS.md:17, FRONTIER.md:23, earlier drafts of Prop. 5.8 (this seat)                                                         | Bloom–Sisask’s $1/9$ (arXiv 2309.02353) treated as refereed                                                                                                          | the note is an arXiv preprint with no journal record (authors’ pages; Crossref); the refereed frontier is Kelley–Meka $1/12$; Cor. 5.9 with refereed inputs only needs $m\ge4097$               | fixed here; handoff to atlas owners                                                                               |
| E27 | ATLAS.md:136                                                                                                                 | “5/41 … announced before the 1/9 paper … needs a primary source”                                                                                                     | the primary source is the $1/9$ note itself: its remark after Lemma 6 says a more elaborate version gives $5/41$                                                                                | handoff                                                                                                           |
| E28 | `AGENTS.md:128`, `README.md:173`, `INDEX.md:16`, `SECURITY.md:15`, register row C13, Neon paper                              | OEIS data called “CC-BY-NC 4.0”                                                                                                                                      | the OEIS End-User Licence Agreement says CC BY-SA 4.0 (oeis.org wiki, fetched 30 Nov 2026)                                                                                                      | handoff (GR199)                                                                                                   |
| E29 | `scripts/update_wp_builder.py:31`, `white-paper/ERDOS_142_ATLAS.md` (SA hierarchy line)                                      | “limiting density at most 0.480612”: $22829073/47500000=0.48061206\ldots$ rounded *down* and stated as an upper bound                                                | 0.480613 if rounded; superseded by $0.47478931$                                                                                                                                                 | handoff (GR199)                                                                                                   |
| E30 | `repo.yaml`, written from `scripts/audit_build_standard.py`                                                                  | A02 “no badge ribbon”, A21 “no ADR directory”; B02 n/a                                                                                                               | both exist; B02 has pins and, since v0.3.7, a hash lockfile                                                                                                                                     | fixed at v0.4.0 (OI02)                                                                                            |
| E31 | `scripts/redact_akia_literal.py`                                                                                             | redaction script: its old and new strings are identical and its root is `scripts/`                                                                                   | a no-op; the tree was already clean (A24 passes)                                                                                                                                                | fixed at v0.4.0 (OI28)                                                                                            |
| E32 | register row WAVE7                                                                                                           | tail run said to cover $N=70..90$                                                                                                                                    | committed output covers $70..92$                                                                                                                                                                | handoff (OI30)                                                                                                    |

## 9.4 Errata to edition 2.0 of this paper

| id  | where                                        | error                                                                                                                              | correction in 2.1                                                                                                   |
|-----|----------------------------------------------|------------------------------------------------------------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------|
| P-1 | claims ledger row 16                         | tagged “C (three counters)” and “71–86 new”, although rows 76–86 then had one implementation and no priority search beyond A334187 | two independent counters for 70–86 (Grok C, Neon OpenMP; 17 of 17 rows agree), one for 87–92; “priority unverified” |
| P-2 | Table 5, per-site column, $N=17,18,19,24,25$ | decimals of upper bounds rounded to nearest, so five printed values were slightly *below* the certified bound (same class as E24)  | rounded upward; caption states the rule                                                                             |
| P-3 | §9, box jobs                                 | $N=85$ reported as not done                                                                                                        | done; passes (Table 6)                                                                                              |

## 9.5 Errata to edition 2.1 of this paper

| id  | where                             | error                                                                                              | correction in 3.0                                                                                                                    |
|-----|-----------------------------------|----------------------------------------------------------------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------|
| P-4 | §12, data availability            | licence stated as MIT with a README disagreement (OI25)                                            | the owner relicensed the repository to Apache-2.0 at v0.4.0 (`LICENSE`, `NOTICE`); OEIS data stay CC BY-SA 4.0                       |
| P-5 | E16                               | cited “Grok ledger RV05”, an id that collides with Astra’s FINDINGS row RV05 (OI16)                | the Grok ledger ids are now GL01–GL06; E16 cites GL05                                                                                |
| P-6 | E30, E31                          | listed as handoffs                                                                                 | fixed at v0.4.0 in the repository-wide tooling (`scripts/audit_build_standard.py`, `scripts/redact_akia_literal.py`); see \[P5, §3\] |
| P-7 | Thm 5.13, abstract, ledger row 11 | limit bound from $N=25$, $<0.47478931$, and “a direct $N=26$ certificate was still being computed” | not an error but an update: the $N=26$ certificate gives $\lim U(N)/N\le0.47450945$                                                  |

E25 is recorded because the playbook’s red-team table lists hallucinated
references as an error class; the only defence was mechanical resolution
of every identifier (References).

# 10 Reproducibility

**Repository.** `github.com/0thernes/erdos-142-atlas`, branch `main`.
Appendix A identifies the research-input commit for this rendering of
edition 3.2. Edition 3.1 is preserved at [its publication
commit](https://github.com/0thernes/erdos-142-atlas/blob/87aca3e3e1594a9ec412064f5c533e2e32ef342e/papers/suite/E142-P1-Main-White-Paper.md).
The archived editions 3.0, 2.1 and 2.0 are available at tags `v0.4.0`,
`v0.3.7` and `v0.3.6`, respectively. The repository retains the earlier
papers (`grok-dossier/WHITE_PAPER_edition*.{md,pdf}`, this paper under
`papers/suite/`). The previous attested release (Astra,
`RELEASE_AUDIT.md`, source commit `d671df9`) is tagged `v0.3.5`.
`MANIFEST.sha256` and `RELEASE_MANIFEST.sha256` give digests of tracked
Git blobs at the release commit, excluding the two outer manifests
themselves. Appendix A digests refer to the build commit.

**One command.** `just reproduce` runs the recipes
`tables standard lab test verify halves crosscheck pack manifest`.
Without `just`: `python scripts/gen_tables.py`,
`python scripts/make_standard_docs.py`,
`python -m unittest discover -s lab/tests`, then the verifiers below.

**Continuous integration** (informational by design: “a red run is a
finding, not a barrier”; since v0.4.0 every runner image is pinned:
`ubuntu-24.04`, `windows-2025`, `macos-15`). `.github/workflows/ci.yml`
has these jobs. *lab*: regenerates the registers and checks the fixed
point (`git diff --exit-code` on `FINDINGS.tsv`, `BOUND_ZOO.csv`,
`ZONES.csv`, `PORTALS.csv`), runs the lab and the tests, re-verifies the
prior certificates, the cutoff-28 enumeration, the all-length linear
relaxation, the half-extension and the sparse-difference certificates,
and verifies both sets of second-round SA certificates with
`--require-below-half`. It also runs the Lean sorry/axiom fence audit,
the novelty and citation-integrity checks, the MCode cross-check and the
Build Standard audit. *cross-platform*: generates the tables and runs
the tests on Ubuntu, Windows and macOS. *lean*: a Lean 4.35.0 kernel
audit of `neon4-dossier` with a negative tamper test. Further jobs build
the docs site and, on a `release` event, attest release hashes.
`grok-novelty-gate.yml` fails on uncited novelty claims and replays the
Grok $\beta_3$ ladder. `grok-lean-mathlib.yml` (optional) compiles the
Mathlib-dependent Lean files unchanged against Lean 4.33.1 and the
pinned formal-conjectures commit `72c0a46`.

**Verifier commands behind §6.**

| claim                                  | command (repository root)                                                                                                                | expected                                                                    |
|----------------------------------------|------------------------------------------------------------------------------------------------------------------------------------------|-----------------------------------------------------------------------------|
| second-round SA certificates (Table 5) | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file (box re-run, 30 Nov)                              |
| $\beta_3$ ladder, $D\le38$             | `python -B grok-dossier/beta_ladder/verify.py`                                                                                           | agrees with `ladder.json`                                                   |
| $\beta_k$, $k\ge4$                     | `python -B grok-dossier/beta_ladder/verify_k.py`                                                                                         | agrees with `k_ladder.json`                                                 |
| cutoff 39–51                           | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there)                                                                   | `cutoff39.tsv`, `receipt.tsv`                                               |
| finite $r_k$ proofs                    | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`)                                                             | pass                                                                        |
| 312 SAT proofs                         | Astra’s replay (CHANGELOG, Unreleased; `docs/research/SCIENTIFIC_REVIEW.md:67`)                                                          | 312 hashes match; `drat-trim` accepts                                       |
| Lean (Mathlib files)                   | `grok-dossier/lean-ci/run_all.sh`                                                                                                        | 8 files compile; `TamperMustFail.lean` fails (`results_box_2026-11-30.txt`) |
| LC rows (Grok)                         | `grok-dossier/tsotchke-lab/c/lc_scan2.sh` (calls `apfree_count`)                                                                         | `results/c_lc_*.out`                                                        |
| LC rows (Neon, independent)            | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp` (OpenMP; self-check against A334187 rows 58–63)                          | `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`     |
| open issues and errata                 | `python grok-dossier/tools/make_open_issues.py --check`                                                                                  | no stale file                                                               |

**Full process.** How each class of claim was produced, checked, audited
and cross-reviewed, what would refute it, and how to authenticate the
files is the subject of \[P2\]. **What the repository alone cannot
reproduce.** (i) The Eshkol and Moonlab runs need the Tsotchke
toolchains (`grok-dossier/tsotchke-lab/README.md`). Their outputs are
cross-checks, not primary evidence. (ii) The $L_2$ bounds rest on
rationalised SDP solutions. The exact check can be re-run; the solver
run is not bit-for-bit. (iii) The `drat-trim` → LRAT → `cake_lpr` chain
(a formally verified checker) has **not** been run, so SAT acceptance
rests on `drat-trim`, which is unverified C. (iv) The 8 quarantined
`sorry`s in the Mathlib-dependent drafts are not discharged
(`grok-dossier/lean-ci/README.md`).

**Box jobs at writing time (edition 3.0, 1 Dec 2026, Manila).** Grok’s
$N=26$ run finished at 08:27 Manila (LP solve 22 884 s;
`grok-dossier/tsotchke-lab/results/sa_r2_cert_c.out`). Its certificate
`grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json` was
verified exactly by the Eshkol verifier and by Neon’s verifier, and is
used in Thm 5.13 (P-7). No other Grok box job is running. The text of
edition 2.1 follows. **(Edition 2.1, 30 Nov 2026, about 16:00 PST.)**
Grok’s $N=26$ second-round SA run (started about 13:17 PST) was still
running and is not used. Another seat committed a separate $N=26$
certificate (`lab/atlas_review_20261130/sa_N26.json`, upper bound
$12353687/10^6$, i.e. $U(26)/26\le0.4751418$); it does not improve the
$N=25$ limit bound and is not re-verified here. The $N=85$ count
finished (passes; Table 6). Grok’s $N=87$ and $N=88$ counts were still
running; Table 6’s rows 87–92 come from Neon’s counter. Completed jobs
are recorded in `grok-dossier/tsotchke-lab/results/`,
`grok-dossier/OPEN_ISSUES_REGISTER.md` (OI17, OI29) and the changelog,
never silently.

# 11 Cross-seat attribution

The atlas is written by several AI “seats” working in parallel on one
repository, each in its own directory and seat files
(`seats/MERGE_PROTOCOL.md`). This paper is the Grok seat’s synthesis. It
credits each result to the seat that first established it, from the
register (`FINDINGS.tsv`, field `source`) and the commit history. When
two seats obtained a result independently, both are named.

| seat                 | main contributions used here                                                                                                                                                                                                                                                                                                                                                                                                                                                    | where                                                                   |
|----------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------|
| **Astra**            | cutoff-22 period-78 witness, checkpoint upper certificates for four-term cutoffs 22 and 23, exact-density transfer and published-input fixed-index proof. Earlier work includes the strict-prefix theorem and $\beta_3(27..51)$ (APFX1, cutoff 39); first-round SA closed form $4N/7$, $N\ge11$ (ASA1); PSD onset at 15 (Thm 5.12); Lasserre $L_2$ certificates; $U(20)\le1198211/125000$; Heisenberg/abelian order-64 table; replay of the 312 SAT proofs; Release Audit 0.3.5 | `lab/astra_*`, `seats/astra-*.md`, `RELEASE_AUDIT.md`                   |
| **Neon**             | $\beta_3(19)=8/27$ (Rust), $\beta_3(52)\le11/48$ (C37), $\beta_4(1..21)$ (C38), $U(16..19)$ certificates and their verifier, $I_3$ and saturation tables, the saturation theorems in Lean (Thm 5.17), the exact game solver, the zero-Mathlib Lean kernel project, the upstream formal-conjectures patch                                                                                                                                                                        | `neon4-dossier/`                                                        |
| **Opus**             | Lean statement audit: the vacuity of the formal-conjectures \#142 statement (Prop. 5.19) and its bridge lemmas; cross-model audit logs                                                                                                                                                                                                                                                                                                                                          | `opus-dossier/`, `erdos142-opus-computation/`                           |
| **Codex / OpenCode** | atlas skeleton and registers, finite-range verifier, constraint cores, first experiments (opposite regime, twin sets, window LP)                                                                                                                                                                                                                                                                                                                                                | `erdos142-codex-computation/`, `lab/`                                   |
| **MCode**            | independent three-route cross-check of the bounded-difference flow; MC series (cyclic caps, the Roth escape, groups; $H_4$ via libirrep)                                                                                                                                                                                                                                                                                                                                        | `mcode-lab/`                                                            |
| **Grok** (this seat) | independent replay of $\beta_3$ to $D=38$ and of $\beta_k$ for $k=4,5,6$; $U(N)<N/2$ for $N\ge17$ via certificates $N=17,20..25$ plus the limit argument; ripple refutation; Google-AI transcript audit and its 19 corrections; top-coefficient rows 71–84; games; Tsotchke tool-chain runs (Eshkol verifier, C counters); 312 SAT proofs (generation); this paper                                                                                                              | `grok-dossier/`, `seats/grok-*`                                         |
| **Google AI lane**   | the 59-block transcript used as an idea source, audited in `google-ai-search/FIDELITY.md`                                                                                                                                                                                                                                                                                                                                                                                       | `google-ai-search/`                                                     |
| **GLM, Fable**       | early reports, kept as historical inputs                                                                                                                                                                                                                                                                                                                                                                                                                                        | `REPORT FROM ABLITERATED GLM 5.3.txt`, `seats/glm.md`, `seats/fable.md` |

**Conflicts between seats** are logged in `seats/CONFLICTS.tsv` and
`seats/grok-google-ai-conflicts.tsv`. None of them is about a theorem’s
truth. They concern priority wording (E01–E05, E16), decimal rounding
(E24) and the reading of a control (E22).

**External software and data.** OEIS b-files (A003002–A003005, A051013,
A262347, A304884, A334187); `drat-trim`; Lean 4 and Mathlib; the
formal-conjectures repository (Google DeepMind); Tsotchke Corporation’s
public repositories (Eshkol, Moonlab; licences in
`THIRD_PARTY_NOTICES.md`).

# 12 Open questions, problems, risks and gaps

Everything here is kept on purpose. The playbook asks for limitations to
be stated before a reader finds them. Items are grouped by kind. Each
has an identifier so that later editions can mark it closed.

## 12.1 Open mathematical questions

| id  | question                                                                                                                           | what is known                                                                                                                                                                                            | where                                |
|-----|------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------------------------------------|
| Q1  | Erdős \#142 itself: an asymptotic formula for $r_k(N)$ for any fixed $k\ge3$                                                       | open. For $k=3$, $(\log N/\log\log N)^{1/6}\ll G_3(N)\ll\sqrt{\log N}$ by Raghavan’s preprint (Theorem 1.4) and the Behrend construction. Existence of a limiting exponent remains open.                 | §2                                   |
| Q2  | Is $\beta_3(D)=\max_{P>D}\operatorname{cap}_3(\mathbb Z_P)/P$ for every $D\ge13$?                                                  | observed for $13\le D\le51$ (with A304884 to $P=79$); fails at $D=12$ (Prop. 5.7)                                                                                                                        | `grok-dossier/beta_ladder/README.md` |
| Q3  | $\beta_3(52)\in[14/65,\,11/48]$: which?                                                                                            | Neon upper certificate, Astra lower witness                                                                                                                                                              | Table 1                              |
| Q4  | $\beta_4(27)\le11/27$ and $\beta_5(25)\in[5/9,5/8]$                                                                                | At four-term cutoff 27 the period-27 word contains a progression of step 27. Can another periodic word attain $11/27$, or does the optimum drop again?                                                   | Table 2 and \[P2, §4\]               |
| Q5  | The decay rate of $\beta_3(D)$; is $\log(1/\beta_3(D))\asymp\sqrt{\log D}$?                                                        | Thm 5.3 ties it to $r_3$; no power law (Thm 5.5); fits on 13 drop points cannot separate $\sqrt{\log D}$ from $\log D$                                                                                   | §5                                   |
| Q6  | $\lim U(N)/N$ for second-round SA                                                                                                  | $\le123372457/260000000$ (from $N=26$); no positive lower bound beyond the trivial one is proved                                                                                                         | Thm 5.13                             |
| Q7  | Does any fixed level of SA or Lasserre give $o(N)$ on $H_3(N)$?                                                                    | unknown; a “no” would be an integrality-gap theorem and would explain why relaxations cannot reach \#142                                                                                                 | §5                                   |
| Q8  | $L_2(n)$ for $n\ge18$; a rational certificate for $L_2(17)=8$                                                                      | numerical equality $9\le n\le17$; memory limit at 18                                                                                                                                                     | Prop. 5.14                           |
| Q9  | Does top-coefficient log-concavity fail for infinitely many $N$? Is the whole sequence $T(N,\cdot)$ log-concave away from the top? | failures at 58, 59, 63, 64, 65, 74 and none elsewhere among $N\le92$                                                                                                                                     | Table 6                              |
| Q10 | $\lim s_3(N)/\sqrt N$, if it exists; the order of $s_4(N)$                                                                         | $\Theta(\sqrt N)$ for $k=3$; base-5 sandwich for $k=4$                                                                                                                                                   | Thm 5.17                             |
| Q11 | $r_3(N)/r_4(N)\to0$?                                                                                                               | Published estimates yield one unidentified $j\le4096$ with zero liminf on the strength of a quantitative upper-density bound. The index $j=3$ and convergence along all lengths remain open.             | Prop. 5.8, Cor. 5.9                  |
| Q12 | $r_3(212)\in\{43,44\}$                                                                                                             | Ergezer’s hard pocket; the split bound $\min_a r_3(a)+r_3(212-a)=44$ cannot decide it; a time-boxed SAT run (kissat, CaDiCaL, 4 h) was started in v0.5.0 and claims nothing (`grok-dossier/lab/r3_212/`) | (Ergezer 2026)                       |
| Q13 | 4-AP-free sets in $H_m$ for $m>4$; whether nilpotency helps                                                                        | order 64 only; control-dependent (E22)                                                                                                                                                                   | Prop. 5.21                           |
| Q14 | Maker–Breaker thresholds for $k\ge5$                                                                                               | $k=3$ exact, $k=4$ one threshold                                                                                                                                                                         | Prop. 5.22                           |
| Q15 | A non-vacuous formal statement of \#142 accepted upstream                                                                          | patch drafted (`neon4-dossier/upstream-proposal/`), not merged; it still uses `sorry`                                                                                                                    | Prop. 5.19–5.20                      |

## 12.2 Problems with the methods

- **P1. Finite data cannot touch the asymptotics.** Every exact value
  here concerns bounded $N$, bounded $D$ or a relaxation. Thm 5.5 shows
  why curve fitting cannot decide the asymptotic form. The paper’s
  results are context for \#142, not progress on it.
- **P2. Relaxations are weak by design.** First-round SA stops at
  $4N/7$, the PSD lift at $N/2$, second-round SA below $0.475N$, while
  $r_3(N)/N\to0$. Gaps of this size are expected (Q7).
- **P3. The strict-prefix method’s state count grows quickly.** The
  exploration at $3/13$ exceeded 33 M states before Astra’s cutoff-39
  argument. $D=52$ is undecided because of cost, not because of a known
  obstruction.
- **P4. Memory.** $L_2(18)$ needed more than 11.4 GB and failed on the
  shared box.

## 12.3 Errors, bugs and holes (open at this edition)

- **B1.** Residual errata E07, E08, E10, E11, E19, E21, E22, E24,
  E26–E29, E32 (§8), in other seats’ files; every one is recorded as a
  correction and handed off to its owner (\[P5, §3\]).
- **B2.** The source audit at this volume’s build revision counts 18
  explicit `sorry` sites in 7 designated open or draft files, including
  archived copies. It counts 0 such sites across 66 files in its proved
  tier. That tier contains 613 theorem and lemma declarations. A source
  count and a kernel replay answer different questions. Proposition 5.20
  identifies the shared open assumption in the patched problem
  statement. Two of the eight quarantined Mathlib-draft `sorry`s (step
  (A3) of `FV142BridgeA` and `three_noPowerLaw`) now have
  kernel-checked, sorry-free replacements in Grok-owned files, handed to
  the owner and not yet applied (GR204), so the in-file count is
  unchanged.
- **B3.** *Closed at v0.5.0.* All 312 nontrivial SAT proofs were
  converted to LRAT by `drat-trim` and accepted by `cake_lpr`, the
  CakeML checker verified in HOL4 (GR206;
  `grok-dossier/lab/verified_sat/`). The CNF encoder itself is not
  verified.
- **B4.** *Closed at v0.4.0.* The Build Standard audit passes 69 items
  with no partial and no failure; the A24 false positive was fixed by
  its owners and B24, B28 were closed by theirs
  (`docs/BUILD_STANDARD_COMPLIANCE.md`,
  `docs/GROK_COMPLIANCE_REPORT.md`).
- **B5.** Tracked build artefacts under `.lake/` and large binaries
  (`Erdos-142-research-packet.zip`, `Erdos-142-research.pdf`) are in the
  tree and the manifest. Removing them would change digests other seats
  cite, so they are documented, not deleted.
- **B6.** CI is informational. A red run on `main` (E17) went unnoticed
  until this edition’s replica run.

## 12.4 Risks

- **K1. Common-mode AI error.** AI seats wrote every generator, verifier
  and proof script here. Two seats agreeing is weaker evidence than two
  humans agreeing, because models share training data and habits. No
  human mathematician has checked any argument in this paper. The only
  independent checks are the Lean kernel and exact rational arithmetic.
- **K2. False novelty.** Six priority claims were wrong before this
  edition (E01–E05, E16). Each time a public table already held the
  data. The base rate says some “new as far as we can tell” items in §7
  are known. MathSciNet and zbMATH were not searched.
- **K3. Unrefereed inputs.** Raghavan’s $1/6$ exponent, Bloom–Sisask’s
  $1/9$ and Ergezer’s $r_3(212)$ are preprints. The thresholds $m\ge65$
  and $m\ge513$ use the first two. Published bounds suffice for
  $m\ge4097$ and the corresponding fixed adjacent index $j\le4096$ in
  Corollary 5.9.
- **K4. Social sources.** The Bloom post is an X post. It is cited only
  for a public remark, not as mathematics.
- **K5. Single implementations.** LC rows 87–92 (Neon only), the abelian
  controls except $(\mathbb Z/8)^2$, and the $D=18$ value from the lab
  pipeline each come from one implementation.
- **K6. Shared-repository hazards.** Seats edit shared generated files,
  and an edit to a seat table without regeneration breaks CI (E17).
  Overwrites are prevented only by protocol.
- **K7. Timestamp drift.** Commits up to v0.3.7 are in US Pacific time;
  the owner now works in Asia/Manila (UTC+8), and v0.4.0 text uses
  Manila time; one changelog heading reads “2026-12-01 (Manila)”.
  Ordering by date across seats is unreliable, so ordering uses commit
  hashes.

## 12.5 Dilemmas and conflicts

- **D1. Which white paper is canonical?** *Decided at v0.4.0 by the
  owner:* this paper (P1 of the series in `papers/suite/`) is the main
  white paper. The seat papers (Astra’s
  `white-paper/ERDOS_142_ATLAS.md`, Neon’s `neon4-dossier/paper/`,
  MCode’s `mcode-lab/WHITE_PAPER_Erdos142.md`, the Opus research
  dossier) stay as seat papers with their own errata; where a number
  differs, the register and `docs/ERRATA.md` decide.
- **D2. Priority wording.** “First in the repository” and “first in the
  literature” were conflated repeatedly. This paper uses only the four
  classes of §7.
- **D3. Authorship.** AI systems cannot be authors under COPE and arXiv
  policy. The human maintainer takes responsibility for publishing but
  has not verified the mathematics. Submitting anywhere needs a human
  reader first.
- **D4. Contacting authors.** A courtesy note to R. Raghavan about the
  use of the preprint was drafted and deliberately **not** sent.
- **D5. Repository size against reproducibility.** Keeping every log
  keeps evidence but bloats the tree; `just clean` was made
  non-destructive for evidence.
- Seat conflicts are listed in `seats/CONFLICTS.tsv` (53 rows) and
  `seats/grok-google-ai-conflicts.tsv` (whose six rows duplicate
  CP25–CP30). At v0.4.0 every one has a recorded decision or handoff
  (`grok-dossier/resolutions.tsv`; \[P5, §4\]).

## 12.6 Blind spots and gaps

- **G1.** Literature in languages other than English, theses and
  conference abstracts were not searched.
- **G2.** Multidimensional analogues (corners), polynomial progressions
  and the finite-field (cap-set) analogue are mentioned but not studied.
- **G3.** For $k\ge5$ the atlas has finite values only and no asymptotic
  commentary beyond the Leng–Sah–Sawhney bounds (Leng, Sah, and Sawhney
  2024).
- **G4.** The Behrend-type construction optimisation (variational
  constant, digit weights) is numerical exploration with no theorem.
- **G5.** No integrality-gap lower bound for any relaxation (Q7).
- **G6.** No experiment tests a hypothesis registered in advance against
  a held-out range, The closest is the ladder pattern Q2: it was stated
  at $D\le38$ and stayed consistent through $D=51$, but it was not
  pre-registered.
- **G7.** The Google-AI items in GR116 (Klein-bottle sequence, swap
  graph, bounded-gap sets, smooth-number and digit-reversal variants,
  golden-ratio near-progressions) remain untested.

## 12.7 Contemplations

The data suggest a sober reading. The atlas’s exact computations are
reliable and now well checked. They show how far finite methods and
fixed-level relaxations reach, and that is not far. Real progress on
\#142 for $k=3$ has come from analytic density-increment and
almost-periodicity arguments (Kelley–Meka, Bloom–Sisask, Raghavan), none
of which a finite computation models. The most promising “computational”
direction is negative: proving that every bounded-level relaxation stays
linear in $N$ (Q7). That result would tell future AI-assisted efforts
where not to look.

# 13 Limitations and threats to validity

1.  **Scope.** No result here proves or disproves any asymptotic
    statement about $r_k(N)$. The paper’s theorems concern finite
    ranges, a bounded-difference model, standard relaxations, small
    groups and games.
2.  **Construct validity.** The bounded-difference density $\beta_3(D)$
    is linked to $r_3$ only through the sandwich of Thm 5.3. A ladder of
    exact $\beta_3$ values says nothing quantitative about $r_3(N)/N$
    for $N\gg D$.
3.  **Internal validity.** The certificates are exact, but the code that
    checks them is AI-written (K1). Kernel-checked statements are only
    as faithful as their formal statements. Opus and Neon found the
    \#142 formal statement vacuous (Prop. 5.19), which shows the risk is
    real.
4.  **External validity.** Patterns seen in finite data (Q2, Q9) are
    observations, labelled N or “observed”, never conjectures with
    evidence weight.
5.  **Novelty.** See K2 and §7. Treat every “new as far as we can tell”
    as provisional.
6.  **Selection.** This paper reports every exact value the atlas
    certified, not a chosen subset. Refuted leads (the ripple, the
    twin-set loophole, the false MB threshold) are reported too.

# 14 Statements

**AI-contribution statement.** This paper and almost all the code,
certificates and proofs it reports were produced by AI systems working
as “seats” in the repository (§10). The paper itself was drafted by the
Grok seat, an AI research agent, on 30 November 2026 (US Pacific) and
revised as edition 3.0 on 1 December 2026 (Asia/Manila). It was
assembled from the repository’s registers and files; every number was
traced to a file named in the text, and every reference identifier was
resolved mechanically against Crossref or arXiv (References). Lean
statements were checked by the Lean kernel, exact certificates by exact
rational or integer arithmetic, SAT proofs by `drat-trim`. **No human
mathematician has checked any argument in this paper.** No AI system is
listed as an author.

**Human contributions (CRediT).** Alexander S. Donahue (0thernes; ORCID
0009-0006-8168-9648, independent researcher): Conceptualization (choice
of problem and research directions); Project administration; Resources
(repository, compute, the Google AI transcript); Supervision (directing
the seats). He did not perform Validation or Formal analysis of the
mathematics, and this statement does not claim he did.

**Competing interests.** None. No funding, no employer, no commercial
entity.

**Data and code availability.** The source revision printed in Appendix
A identifies the data and code for this rendering in
`github.com/0thernes/erdos-142-atlas`. The repository uses the Apache
License 2.0 (`LICENSE`, `NOTICE`, `REUSE.toml`; the owner relicensed the
repository from MIT/CC-BY-4.0 at v0.4.0, and earlier tags keep their
terms). Third-party data and code keep their licences (`NOTICE`,
`THIRD_PARTY_NOTICES.md`). OEIS data are CC BY-SA 4.0.

**Prompts and logs.** The seats’ working logs are in `seats/`,
`opus-dossier/cross_model_audit/logs/`,
`grok-dossier/tsotchke-lab/results/` and the commit history. No archival
DOI or Software Heritage identifier has been minted yet (open item; see
`docs/GROK_COMPLIANCE_REPORT.md`).

**Tone.** This paper does not claim to solve or advance Erdős \#142.
Where it says “new”, it means one of the four classes of §7.

**How to cite.** Use `CITATION.cff`. To cite a specific claim, give the
register identifier (e.g. GR171) and the tag.

**Corrections.** Report an error by opening an issue (the repository has
a `question` issue form for this). Errata are kept in §8 of each
edition, in `docs/ERRATA.md` (versioned, generated) and in the register
(`class = error`), and are never deleted. Every open item, with its
owner and next step, is in `grok-dossier/OPEN_ISSUES_REGISTER.md`.

**Figure and table conventions.** Every table has a numbered caption
that states its source files and how many independent implementations
stand behind each row. Exact values are printed as fractions or
integers; decimals are rounded to the stated number of places and, for
upper bounds, rounded upward (E24). Large integers carry thousands
separators. A row computed by only one implementation is marked. The
paper has no figures (the companion P4 carries the maps and charts):
every quantity it reports is a finite exact value or a certified bound,
and is printed in a table that can be checked line by line against the
cited file.

**References style.** Numbered (BibTeX, `plainnat` through `natbib`) in
the PDF, typeset from the generated LaTeX source `papers/suite/tex/`;
author–date (Chicago, pandoc citeproc) in the Markdown rendering. Every
entry was resolved mechanically (DOI through Crossref, arXiv identifier
through its abstract page) on 30 November 2026; preprints are labelled
as such in the text and are never described as refereed (E26). OEIS
sequences and register rows are cited inline by identifier.

## 14.1 Finite Lean checks

`lean/FiniteFrontier.lean` kernel-checks the finite witnesses behind the
cutoff-27 and cutoff-39 constructions: `period28_free_27`,
`period28_fails_28`, `period52_free_51`, `period52_fails_52`, the counts
`period28_ones = 8` and `period52_ones = 12`, and the density identities
`8·7 = 2·28` and `12·13 = 3·52`. It also checks four small
opposite-regime values (`r_4_7 = 5`, `r_4_6 = 5`, `r_4_8 = 6`,
`r_5_9 = 8`) by exhaustive bitmask search.

The proofs are `decide`; `lean/VerifyFiniteAxioms.lean` prints the
`#print axioms` receipt. The finite theorems depend on `propext` only
(the two count theorems on no axiom), with no `sorryAx` and no
`Classical.choice`. The module is finite: it does not prove the upper
inequality $13 f_{39}(n) \le 3n + 85$, and it says nothing asymptotic
about `r_k(N)`.

# References

Every DOI below was resolved against the Crossref REST API and every
arXiv identifier against its arXiv abstract page on 30 November 2026
(`papers/suite/tools/refs_verified.json`, copied from
`grok-dossier/white-paper-build/`). Titles, authors, venues, volumes and
pages are copied from those records. OEIS sequences are cited by
A-number in the text (oeis.org, accessed 29–30 November 2026). The
erdosproblems.com page for \#142 was accessed on 30 November 2026.

<div id="refs" class="references csl-bib-body hanging-indent"
entry-spacing="0">

<div id="ref-behrend1946" class="csl-entry">

Behrend, F. A. 1946. “On Sets of Integers Which Contain No Three Terms
in Arithmetical Progression.” *Proceedings of the National Academy of
Sciences* 32 (12): 331–32. <https://doi.org/10.1073/pnas.32.12.331>.

</div>

<div id="ref-bloom2016" class="csl-entry">

Bloom, Thomas F. 2016. “A Quantitative Improvement for Roth’s Theorem on
Arithmetic Progressions.” *Journal of the London Mathematical Society*
93: 643–63. <https://doi.org/10.1112/jlms/jdw010>.

</div>

<div id="ref-bloomsisask2020" class="csl-entry">

Bloom, Thomas F., and Olof Sisask. 2020. “Breaking the Logarithmic
Barrier in Roth’s Theorem on Arithmetic Progressions.”
<https://arxiv.org/abs/2007.03528>.

</div>

<div id="ref-bloomsisask2023b" class="csl-entry">

———. 2023a. “An Improvement to the Kelley–Meka Bounds on Three-Term
Arithmetic Progressions.”

</div>

<div id="ref-bloomsisask2023a" class="csl-entry">

———. 2023b. “The Kelley–Meka Bounds for Sets Free of Three-Term
Arithmetic Progressions.” *Essential Number Theory* 2: 15–44.
<https://doi.org/10.2140/ent.2023.2.15>.

</div>

<div id="ref-burervandenbussche2006" class="csl-entry">

Burer, Samuel, and Dieter Vandenbussche. 2006. “Solving Lift-and-Project
Relaxations of Binary Integer Programs.” *SIAM Journal on Optimization*
16: 726–50. <https://doi.org/10.1137/040609574>.

</div>

<div id="ref-csajboknagy2025" class="csl-entry">

Csajbók, Bence, and Zoltán Lóránt Nagy. 2025. “Complete 3-Term
Arithmetic Progression Free Sets of Small Size in Vector Spaces and
Other Abelian Groups.” *Journal of Combinatorial Theory, Series A* 215:
106061. <https://doi.org/10.1016/j.jcta.2025.106061>.

</div>

<div id="ref-ehps2024" class="csl-entry">

Elsholtz, Christian, Zach Hunter, Laura Proske, and Lisa Sauermann.
2024. “Improving Behrend’s Construction: Sets Without Arithmetic
Progressions in Integers and over Finite Fields.”

</div>

<div id="ref-ergezer2026" class="csl-entry">

Ergezer, Mehmet. 2026. “Witness-Split + Window-Cardinality Refinement
for $r_3(N)$: Architecture, Empirical Results, and a Structural Hard
Pocket.”

</div>

<div id="ref-firsching2026" class="csl-entry">

Firsching, Moritz, Paul Lezeau, Salvatore Mercuri, et al. 2026. “Formal
Conjectures: An Open and Evolving Benchmark for Verified Discovery in
Mathematics.”

</div>

<div id="ref-greentao2017" class="csl-entry">

Green, Ben, and Terence Tao. 2017. “New Bounds for Szemerédi’s Theorem,
III: A Polylogarithmic Bound for $r_4(N)$.” *Mathematika* 63: 944–1040.
<https://doi.org/10.1112/S0025579317000316>.

</div>

<div id="ref-kelleymeka2023" class="csl-entry">

Kelley, Zander, and Raghu Meka. 2023. “Strong Bounds for
3-Progressions.” In *2023 IEEE 64th Annual Symposium on Foundations of
Computer Science (FOCS)*, 933–73.
<https://doi.org/10.1109/FOCS57990.2023.00059>.

</div>

<div id="ref-lasserre2001" class="csl-entry">

Lasserre, Jean B. 2001. “Global Optimization with Polynomials and the
Problem of Moments.” *SIAM Journal on Optimization* 11: 796–817.
<https://doi.org/10.1137/S1052623400366802>.

</div>

<div id="ref-lengsahsawhney2024" class="csl-entry">

Leng, James, Ashwin Sah, and Mehtaab Sawhney. 2024. “Improved Bounds for
Szemerédi’s Theorem.”

</div>

<div id="ref-obryant2011" class="csl-entry">

O’Bryant, Kevin. 2011. “Sets of Integers That Do Not Contain Long
Arithmetic Progressions.” *The Electronic Journal of Combinatorics* 18.
<https://doi.org/10.37236/546>.

</div>

<div id="ref-raffzeilberger2009" class="csl-entry">

Raff, Paul, and Doron Zeilberger. 2009. “Finite Analogs of Szemerédi’s
Theorem.”

</div>

<div id="ref-raghavan2026" class="csl-entry">

Raghavan, Rushil. 2026. “Improved Bounds for 3-Progressions.”

</div>

<div id="ref-rankin1961" class="csl-entry">

Rankin, R. A. 1961. “Sets of Integers Containing Not More Than a Given
Number of Terms in Arithmetical Progression.” *Proceedings of the Royal
Society of Edinburgh. Section A* 65: 332–44.
<https://doi.org/10.1017/S0080454100017726>.

</div>

<div id="ref-roth1953" class="csl-entry">

Roth, K. F. 1953. “On Certain Sets of Integers.” *Journal of the London
Mathematical Society* s1-28: 104–9.
<https://doi.org/10.1112/jlms/s1-28.1.104>.

</div>

<div id="ref-salemspencer1942" class="csl-entry">

Salem, R., and D. C. Spencer. 1942. “On Sets of Integers Which Contain
No Three Terms in Arithmetical Progression.” *Proceedings of the
National Academy of Sciences* 28 (12): 561–63.
<https://doi.org/10.1073/pnas.28.12.561>.

</div>

<div id="ref-sanders2011" class="csl-entry">

Sanders, Tom. 2011. “On Roth’s Theorem on Progressions.” *Annals of
Mathematics* 174: 619–36.
<https://doi.org/10.4007/annals.2011.174.1.20>.

</div>

<div id="ref-sheraliadams1990" class="csl-entry">

Sherali, Hanif D., and Warren P. Adams. 1990. “A Hierarchy of
Relaxations Between the Continuous and Convex Hull Representations for
Zero-One Programming Problems.” *SIAM Journal on Discrete Mathematics*
3: 411–30. <https://doi.org/10.1137/0403036>.

</div>

<div id="ref-szemeredi1975" class="csl-entry">

Szemerédi, E. 1975. “On Sets of Integers Containing $k$ Elements in
Arithmetic Progression.” *Acta Arithmetica* 27: 199–245.
<https://doi.org/10.4064/aa-27-1-199-245>.

</div>

</div>

# Appendix A. Artifact digests

These SHA-256 values identify Git blob bytes at source commit
`152e60e1c89e9947953fe10d7a226323757162a2`. The source commit identifies
the input artifacts for this rendering.

**Table 5 (Grok certificates).**

- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N17.json`  
  `013f4ab5f57e82a12f470085f78fd52d0fee7e3c3374b547cc55a55321425c56`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N20.json`  
  `caddcef46bf89d1a64f236f926764d6d3af5c64b91439b5fdd4ebb83c5f4e99d`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N21.json`  
  `9a305ed5dbff536c53a38e21fa5f89e5aa52ed67c2a675f0886e1141c7b591eb`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N22.json`  
  `256c2e99c5a54545e64b2d8a6bf63afc1cdaac9dbdd7a45c34256670d774e623`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json`  
  `ac9415ad8090ea76145d9ec59e32071b24a856ed93ec8fb8ac282e606cc96693`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N24.json`  
  `1b4525deaa7156c32aa624ae43b53ecdc9f290d19fb067c9d20881a8d809e6c7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N25.json`  
  `b8796ad8e0029c1bc2b2d5d5275f8e0b90f817a96efd202d1ce01e80fe2cf2b7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json`  
  `6009b6ba5759e569d45181253dcae8c5c6302bc27bcf1e06266415f643b31188`

**Table 5 verifier.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`

**Tables 1-2 (beta ladders).**

- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `grok-dossier/beta_ladder/k_ladder.json`  
  `26b37ccb54df04c54227842073ab17fae8f73880e7065eea08f28fccb88ce3fb`

**Table 6 (top coefficients).**

- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `grok-dossier/tsotchke-lab/results/c_lc_a.out`  
  `ad5e600f3dfecec5a63e23425a852200d03153221413328d3b25d5cfafaa922b`
- `grok-dossier/tsotchke-lab/results/c_lc_b.out`  
  `24dbb02bf9ff92e90c6ba72e4ff06a8bd415cf00645d8b93e112c0cf92e7fc67`
- `grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out`  
  `451514cc24d2cb27eb5ac2e4c2a2a095c98cb6034647ff0fb587ae5e7b66f270`
- `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`  
  `6dfff11721b86db4a622d99745108f145b3f06b9820fd31b9c6b38348c628244`

**References.**

- `papers/suite/tools/refs_verified.json`  
  `4f65f568e983af3e294904296b472b4b08a5359e10f2b3aae226c8fd08f23198`
- `papers/suite/common/refs.bib`  
  `fed05e395814fb5baa881428cb57666aee25747d6ab0c711c7f517aac4aa5c65`

**Build environment.** `pandoc 3.1.11.1`,
`XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`,
`BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`,
`Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
