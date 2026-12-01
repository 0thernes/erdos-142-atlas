---
title: "Erdős Problem #142 at the Finite Frontier: Certified Bounded-Difference Densities, Relaxation Thresholds, a Ratio Remark, and a Complete Error Register"
subtitle: "Erdős #142 Atlas paper series, P1: Main White Paper. Edition 3.2 of the Grok-seat white paper (atlas release v{{version}})"
author:
  - "Alexander S. Donahue (0thernes), maintainer"
  - "Independent researcher (no institution); ORCID 0009-0006-8168-9648"
  - "Drafted by the Grok seat (an AI system) of the multi-seat Erdős #142 atlas"
  - "Not reviewed line by line by the maintainer or by any outside mathematician; not peer-reviewed"
  - "Licence: Apache-2.0 (repository); OEIS data CC BY-SA 4.0"
  - "Contact: issues at github.com/0thernes/erdos-142-atlas"
date: "1 December 2026 (US Pacific, UTC−8)"
abstract: |
  **In brief.** Erdős Problem #142 asks how large a set of integers up to $N$ can be without a $k$-term arithmetic progression. It is open, and this paper does not solve it. It collects what the atlas computed and proved around it: exact values of a bounded-difference version of the problem, exact values of standard linear and semidefinite relaxations, three short theorems linking these to $r_3(N)$, and a complete list of the errors we found in our own work. Every claim carries a label saying how it was checked (Lean kernel, independent certificate checker, paper proof, numerics or citation).

  Erdős Problem #142 asks for an asymptotic formula for $r_k(N)$, the largest size of a subset of $\{1,\dots,N\}$ with no $k$-term arithmetic progression. **The problem remains open, and nothing in this paper or in the atlas it describes proves an asymptotic formula, or even the order of magnitude, of $r_k(N)$ for any $k\ge 3$.** For $k=3$ the best published bounds are $N\exp(-(C+o(1))\sqrt{\log N})\le r_3(N)\le N\exp(-c(\log N/\log\log N)^{1/6})$, with $C=2\sqrt{\log(24/7)}\approx2.2200$ from Elsholtz–Hunter–Proske–Sauermann (2024), a further Lean-checked improvement to $2.219010$ by the external author 555tery, and the upper bound from Raghavan's unrefereed 2026 preprint.

  This paper consolidates what a group of AI research seats and one human maintainer produced in the public repository `0thernes/erdos-142-atlas` through the working source revision `{{commit}}` identified in Appendix A. It separates three kinds of output: (i) results that, as far as a logged literature search can tell, are new; (ii) results that are new only as a computation or formalization of known mathematics; and (iii) rediscoveries. Category (i) is entirely finite or method-level. It includes the exact bounded-difference densities $\beta_3(D)=8/27$ for $19\le D\le 26$ and the exact ladder through $D=51$ ($\beta_3(D)=3/13$ for $39\le D\le 51$) with $14/65\le\beta_3(52)\le 11/48$; exact $\beta_4(D)$ through $D=26$, including $\beta_4(22)=16/39$ and the $11/27$ plateau for $23\le D\le26$; the first-round Sherali–Adams value $4N/7$; the exact $N=15$ onset of the first semidefinite separation; and a certified statement that the pure linear second-round Sherali–Adams relaxation is strictly below $N/2$ for every $N\ge17$ and has limiting density at most $0.47450945$. We prove three short theorems connecting the bounded-difference ladder to $r_3$: a two-sided sandwich, a finite-length certificate inequality, and the exclusion of every power law $\beta_3(D)\asymp D^{-\alpha}$. Published bounds also imply a positive upper-density set of lengths on which one fixed adjacent ratio with $3\le j\le4096$ tends to zero. Its index and worldwide priority remain unknown. We also publish a complete error register: 15 consolidated errata from earlier rounds, 17 further ones found while preparing editions 2.0 and 2.1 (including that the top-coefficient log-concavity data for $N\le70$ were already derivable from OEIS A334187, that our own release had broken the repository's register fixed-point check, and that the atlas misstates the OEIS licence), three errata to edition 2.0 of this paper, and every open gap, risk, conflict and blindspot we know of; the open items are tracked with owners in `grok-dossier/OPEN_ISSUES_REGISTER.md`.

  This edition (3.2) is the flagship of a five-paper series built from one repository state (`papers/suite/`): P1 (this paper) states the problem, the frontier, the results with their evidential labels, the novelty assessment, the errata and the open questions; P2 documents the methods, the verification and audit process, the certificates and how to check them, falsifiability and reproducibility; P3 is the navigator (contents of the whole suite and repository, index, glossary, notation, executive summary, conclusions); P4 maps the atlas (taxonomy, entity model, dependency graphs, charts generated from the registers); P5 is the open-problems, errata and risk register written as a research agenda. Cross-references of the form [P2, §3] point into the companion papers. At four-term cutoff 22 a period-78 word with 32 occupied sites and the sharp all-length inequality $39f_{4,22}(n)\le16n+236$ give $\beta_4(22)=16/39$ (Table 2). At cutoff 23 a second certificate gives $27f_{4,23}(n)\le11n+166$. A period-27 word attains the limiting density $11/27$ through cutoff 26. All 312 SAT proofs passed the formally verified checker `cake_lpr`. Lean with Mathlib checks Lemma 5.1, both bounds in Theorem 5.3 for three-term progressions (`GrokStmt.thm5_3`), the qualitative form of Theorem 5.5 (`GrokStmt.thm5_5`), and both parts of Corollary 5.9. Its pointwise bound holds for every $N\ge1$ (`GrokStmt.cor5_9_pointwise`), and the fixed-index refinements take explicit external estimates as hypotheses (§5). A separate Lean proof gives the sharp finite-window length for every $k\ge2$ and proves the density comparisons under an explicit limiting-density hypothesis (§5). The finite checks behind several statements and errata appear in §4, §11 and [P2, §4]. The PDFs are now typeset from generated `amsart` LaTeX with theorem environments, cross-reference links and a BibTeX bibliography.

  **Keywords:** Erdős problems; arithmetic progressions; Roth's theorem; Szemerédi's theorem; bounded differences; Sherali–Adams hierarchy; Lasserre hierarchy; independence polynomial; Lean 4; AI-assisted mathematics; research integrity.

  **MSC 2020:** 11B25 (primary); 11B30, 05D10, 11Y55, 90C05, 90C22, 91A46, 68V15 (secondary).
---

\newpage

# Claims ledger {.unnumbered}

Every headline claim of this paper is listed here with its evidential tag, following §5 and §8 of the maintainer's *Defensible Independent AI Research Playbook* (edition 1.3). Tags: **K** = Lean-kernel-checked; **C** = certificate-checked by an independent program (exact rational or integer arithmetic); **P** = paper proof given in this paper or in a cited source; **N** = numerical (floating point, not a certificate); **R** = reported from an external source and not re-derived here; **X** = conjecture or open. A result marked "single implementation" has been checked by only one program.

| # | Claim | Tag | Novelty (§7) | Where |
|---|---|---|---|---|
| 1 | Erdős #142 is open; no asymptotic formula and no order of magnitude is known for any $k\ge3$. | R | — | §2 |
| 2 | $\beta_3(D)=8/27$ for $19\le D\le26$; drop from $6/19$ at $D=19$. | C | new as far as we can tell | Thm 5.6, Tab. 1 |
| 3 | Exact $\beta_3(D)$ for $27\le D\le51$; $14/65\le\beta_3(52)\le11/48$. | C | new as far as we can tell | Tab. 1 |
| 4 | Exact $\beta_4(D)$ for $1\le D\le26$, with $\beta_4(22)=16/39$ and $\beta_4(D)=11/27$ for $23\le D\le26$. Roth escapes at $D=11,12,13$. | C | Raff–Zeilberger printed results through $D=8$. Worldwide priority unverified. | Tab. 2 |
| 5 | Sandwich $\max_n r_3(n)/(n+D)\le\beta_3(D)\le\min_{m\le2D+1}r_3(m)/m$. | P + K | elementary; likely folklore | Thm 5.3 |
| 6 | Finite certificate $r_3(n)\le\lfloor(pn+M_D)/q\rfloor$, exact for 29 values $n\le44$. | P + C | new as a bookkeeping device | Thm 5.4 |
| 7 | $\beta_3(D)=D^{-o(1)}$: no power law fits asymptotically. | P | probably folklore | Thm 5.5 |
| 8 | For some fixed $3\le j\le4096$, the ratio $r_j/r_{j+1}$ decays along lengths of upper density at least $1/4094$. Raghavan’s preprint narrows the index range to $3\le j\le64$. | P + K (analytic estimates supplied) | priority unverified | Prop. 5.8, Cor. 5.9 |
| 9 | First-round Sherali–Adams optimum on interval 3-APs is exactly $4N/7$ for $N\ge11$. | C + K (lower bound) | new as far as we can tell | Thm 5.10 |
| 10 | First PSD lift equals the LP for $N\le14$ and is strictly smaller for every $N\ge15$. | C | new as far as we can tell | Thm 5.11 |
| 11 | Pure linear second-round SA: $U(N)<N/2$ for every $N\ge17$, threshold exactly 17; $\lim U(N)/N\le123372457/260000000=0.47450945$. | C + P | new as far as we can tell (relaxation only) | Thm 5.13 |
| 12 | Order-two Lasserre value $L_2(17)<17/2$ (certificate); numerically $L_2(n)=r_3(n)$ for $9\le n\le17$. | C (17, 19, 23) + N | unclear | Prop. 5.14 |
| 13 | Rounding Behrend's dimension costs exactly $\log2\,\delta^2/(d^*+\delta)\le\log2/(4(d^*-1/2))\sim(\log 2)^{3/2}/(4\sqrt{2\log N})$; this excludes a nonvanishing nearest-integer penalty in the leading objective. | P + N | elementary identity; no priority claim | Prop. 5.15 |
| 14 | $s_3(N)=\Theta(\sqrt N)$ (Csajbók–Nagy), Lean-formalized; $\sqrt N\le s_4(N)$ and $s_4(5^t)\le3^t$. | K | first known; second unclear | Thm 5.17 |
| 15 | Two Lean libraries' AP-free predicates agree for $k\ge2$ and differ at $k\in\{0,1\}$; the unconstrained "exists $f$" statement is tautological. | K | formal bridge new; math trivial | Thm 5.18, Prop. 5.19 |
| 16 | Top-coefficient log-concavity of the 3-AP independence polynomial fails for $N\in\{58,59,63,64,65,74\}$ and holds for every other $N\le92$; row data for $N\le70$ were already in OEIS A334187. | C (two independent counters for $N\le86$; one for $87$–$92$) | data $\le70$ known; $71$–$92$ priority unverified | Tab. 6, E16 |
| 17 | Maximum 4-AP-free (right progressions) set in the Heisenberg group $H_4$ is 32 of 64, against 36 for $(\mathbb Z/4)^3$, 28 for $(\mathbb Z/8)^2$ and 32 for $\mathbb Z_2^2\times\mathbb Z_{16}$ and $\mathbb Z_2\times\mathbb Z_4\times\mathbb Z_8$. | C | unclear | Prop. 5.21, Tab. 7 |
| 18 | Maker-Breaker 3-AP game on $[N]$: Maker first wins iff $N\ge5$; Maker second iff $N\ge10$. | C (two solvers) | unclear (folklore-level) | Prop. 5.22, Tab. 8 |
| 19 | Finite Lean checks: the period-28 word is 3-AP-free through step 27 and fails at 28; the period-52 word is free through 51 and fails at 52; the densities are 2/7 and 3/13; selected small opposite-regime values are exact. | K | new as formalization | `lean/FiniteFrontier.lean` |

\newpage
