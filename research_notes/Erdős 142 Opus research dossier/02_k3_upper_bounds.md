# Erdős #142 dossier, part 02: UPPER bounds for r_3(N): the complete dated ladder, the methods, their barriers, and what reaching exp(-c sqrt(log N)) would take

Compiled 2026-11-29 by Claude Opus 5.5 (researcher 02, scope: k = 3 upper bounds only). Cross-links: 03 (lower bounds / Behrend), 04 (k >= 4, r_k/r_{k+1}), 06 (analogues), 10 (formalization), 12/13 (divergent ideas / adversarial critique).

Tag legend: [PROVEN] = published or refereed theorem, with citation; [CONSENSUS] = accepted by the field though possibly unrefereed; [HEURISTIC] = expert or my own reasoned estimate, not a theorem; [SPECULATION] = idea with no supporting argument beyond plausibility; [UNVERIFIED] = claimed somewhere but I could not confirm (or peer review absent).

Conventions used below: L(alpha) = log(2/alpha) (Bloom–Sisask notation); KM write density 2^{-d}, so d is about log_2(1/alpha). "theta-bound" means r_3(N) <= N exp(-c (log N)^theta). "Cost exponent e" means a proof shows that a 3AP-free set of density alpha forces log N <= C L(alpha)^e, which yields theta = 1/e.

HEADLINE STATUS (2026-11-29):
- Best claimed: theta = 1/6 - o(1), more precisely |A| <= exp(-c (log N)^{1/6} / log log N) N (Raghavan, arXiv:2603.27045, v1 27 Mar 2026, v3 15 May 2026; no journal reference). [UNVERIFIED as to refereeing]
- Best widely accepted: theta = 1/9 (Bloom–Sisask, arXiv:2309.02353, Sep 2023; arXiv-only note, but cited as the best bound by Peluse's 2025 survey). [CONSENSUS]
- Best refereed: theta = 1/12 (Kelley–Meka, FOCS 2023; Bloom–Sisask exposition, Essential Number Theory 2023). [PROVEN]
- Behrend (lower bound, scope 03): theta cannot exceed 1/2. So if r_3(N) = N exp(-(log N)^{theta* + o(1)}) then 1/6 <= theta* <= 1/2 (the lower end conditional on Raghavan).

---

## 1. The ladder: exact statements, dates and identifiers, Roth 1953 to November 2026 (including every 2024–2026 item found)

### Takeaway
Upper bounds passed through three eras: double-logarithmic (Roth 1953), power-of-log (Heath-Brown/Szemerédi 1987 to Bloom–Sisask 2020, which broke the N/log N barrier), and quasi-polynomial (Kelley–Meka 2023 onward: 1/12, then 1/9, then 1/6 - o(1) claimed in 2026). The only post-2023 improvement in the exponent that I found is Raghavan (2026). The 2026 OpenAI all-k preprint explicitly claims no improvement for three-term progressions.

### Cited Findings

Ladder table (bounds are for r_3(N), the largest 3AP-free subset of {1,...,N}):

| # | Date (first public) | Authors | Bound | Identifier / venue | Core method | Tag |
|---|---|---|---|---|---|---|
| 0 | 1936 | Erdős–Turán | problem posed; conjectured r_3(N) = o(N) | J. London Math. Soc. 11 (1936) 261–264 | n/a | [PROVEN] historical |
| 1 | 1953 | K. F. Roth | N / log log N | J. London Math. Soc. 28 (1953) 104–109, doi:10.1112/jlms/s1-28.1.104 | Fourier density increment onto long APs | [PROVEN] |
| 2 | 1987 | D. R. Heath-Brown | N / (log N)^c, some c > 0 (exact c not verified) | J. London Math. Soc. (2) 35 (1987) 385–394, doi:10.1112/jlms/s2-35.3.385 | L^2 (many large Fourier coefficients) density increment | [PROVEN]; c [UNVERIFIED] |
| 3 | 1990 (received 16 Nov 1987) | E. Szemerédi | N / (log N)^{c}; paper remarks exponent above 1/4 attainable with careful computation | Acta Math. Hungar. 56 (1990) 155–158, doi:10.1007/BF01903717 | Roth's method plus combinatorial ideas | [PROVEN] |
| 4 | 1999 | J. Bourgain | N (log log N)^{1/2} / (log N)^{1/2} | GAFA 9 (1999) 968–984, doi:10.1007/s000390050105 | density increment on (regular) Bohr sets | [PROVEN] |
| 5 | 2008 | J. Bourgain | N (log log N)^2 / (log N)^{2/3} | J. Anal. Math. 104 (2008) 155–192, doi:10.1007/s11854-008-0020-x | refined Bohr-set increments | [PROVEN] |
| 6 | arXiv 30 Jul 2010 | T. Sanders | N / (log N)^{3/4 - o(1)} | arXiv:1007.5444; J. Anal. Math. 116 (2012) 53–82 | Bohr sets, refined | [PROVEN] |
| 7 | arXiv 30 Oct 2010 | T. Sanders | N (log log N)^6 / log N (paper stated exponent 5; calculation error) | arXiv:1011.0104; Ann. of Math. (2) 174 (2011) 619–636, doi:10.4007/annals.2011.174.1.20 | Bohr sets, Croot–Sisask almost-periodicity, Chang's lemma, combinatorics | [PROVEN] (exponent 6) |
| 8 | arXiv 22 May 2014 | T. F. Bloom | N (log log N)^4 / log N | arXiv:1405.5800; J. London Math. Soc. (2) 93 (2016) 643–663, doi:10.1112/jlms/jdw010 | structure of the large spectrum (energy, Bateman–Katz inspired) | [PROVEN] |
| 9 | arXiv 30 Oct 2018 | Bloom–Sisask | N / (log N)^{1 - o(1)} (new proof) | arXiv:1810.12791; Discrete Analysis 2019:4, doi:10.19086/da.7884 | physical space: Hölder plus almost-periodicity | [PROVEN] |
| 10 | arXiv 3 May 2020 | T. Schoen | N (log log N)^{3 + o(1)} / log N | arXiv:2005.01145; Adv. Math. 386 (2021) 107801 | Bloom's method plus Bateman–Katz ideas | [PROVEN] |
| 11 | arXiv 7 Jul 2020 (v2 1 Sep 2021) | Bloom–Sisask | N / (log N)^{1+c}, c > 0 absolute | arXiv:2007.03528 (no journal reference found) | Bateman–Katz-type structure of spectra, additive frameworks, spectral boosting, almost-periodicity | [CONSENSUS]; publication [UNVERIFIED] |
| 12 | arXiv 10 Feb 2023 (v6 28 Oct 2024) | Z. Kelley, R. Meka | N 2^{-Omega((log N)^{1/12})} (from a count of at least 2^{-O(d^12)} N^2 solutions of x+y=2z) | arXiv:2302.05537; FOCS 2023, pp. 933–973, doi:10.1109/FOCS57990.2023.00059 | Hölder lifting, spectral positivity, sifting (dependent random choice), Sanders' invariance lemma (Croot–Sisask + Chang), constant-factor density increments | [PROVEN] |
| 13 | arXiv 14 Feb 2023 (v1 said 1/11; v3 13 May 2025 says 1/12) | Bloom–Sisask | exp(-c (log N)^{1/12}) N, via classical Bohr sets | arXiv:2302.07211; Essent. Number Theory 2 (2023) 15–44, doi:10.2140/ent.2023.2.15 | KM ideas on regular Bohr sets | [PROVEN] (1/12) |
| 14 | arXiv 5 Sep 2023 | Bloom–Sisask | exp(-c (log N)^{1/9}) N | arXiv:2309.02353 (single version, 9 pp; no journal reference found) | improved bootstrapping of almost-periodicity | [CONSENSUS] |
| 14b | 2023 (announced) | Bloom–Sisask | exponent 5/41 via lengthy optimisation, never written up | remarks in arXiv:2309.02353 and 2302.07211v3 | same | [UNVERIFIED] |
| 15 | arXiv 27 Mar 2026 (v3 15 May 2026) | R. Raghavan (UCLA) | exp(-c (log N)^{1/6} / log log N) N, i.e. exp(-(log N)^{1/6 - o(1)}) N | arXiv:2603.27045 (24 pp; no journal reference) | iterated and weighted sifting, BS bootstrapping, careful Bohr-radius control | [UNVERIFIED] (unrefereed) |
| 16 | 23 Sep 2026 (released 6 Oct 2026) | OpenAI | r_k(N) <= C_k N exp(-c_k (log N)^{eps_k}) for every k >= 3; no improvement claimed for k = 3 | github.com/openai/math preprint (198 pp) | LSS inverse theorem + KM unbalancing/sifting (degree one) + Schoen–Sisask almost-periodicity | [UNVERIFIED] |

Rung-by-rung evidence:
- Rows 1–7 and 8: the history table in Bloom's 2014 paper lists Roth N/log log N; Szemerédi 1990 and Heath-Brown 1987 N/(log N)^c; Bourgain 1999 (log log N)^{1/2} N/(log N)^{1/2}; Bourgain 2008 (log log N)^2 N/(log N)^{2/3}; Sanders 2012 N/(log N)^{3/4-o(1)}; Sanders 2011 (log log N)^6 N/log N; and proves (log log N)^4 N/log N — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [PROVEN]
- Bloom states that the (log log N)^5 bound claimed in Sanders 2011 came from a calculation error and that the method gives (log log N)^6 — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [CONSENSUS] (Kelley–Meka also quote exponent 6 — [KM, arXiv:2302.05537](https://arxiv.org/abs/2302.05537).)
- Sanders' Annals abstract states the bound only as N / log^{1-o(1)} N; submitted 30 Oct 2010 — [arXiv:1011.0104](https://arxiv.org/abs/1011.0104). Sanders' 3/4 paper: submitted 30 Jul 2010, revised 31 Jan 2011, J. Anal. Math. 116 (2012) 53–82 — [arXiv:1007.5444](https://arxiv.org/abs/1007.5444). [PROVEN]
- Kelley–Meka's own introduction describes the same ladder: Roth about 1/log log N; Heath-Brown and Szemerédi 1/(log N)^c; Bourgain and Sanders reaching c = 1/2, 2/3, 3/4; Sanders (log log N)^6/log N; Bloom one fewer power of (log log N)^2; Schoen one more log log; Bloom–Sisask 1/(log N)^{1+c} — [KM, arXiv:2302.05537](https://arxiv.org/abs/2302.05537). [PROVEN]
- Szemerédi 1990 (scan): main inequality has the form N/(log n)^{c_3}; received 16 November 1987; his closing remark says that in one case the exponent can be taken near 1/3, and a more careful computation of the other case allows an exponent above 1/4 in the theorem — [Szemerédi, Acta Math. Hungar. 56 (1990), scan](https://www.cs.umd.edu/users/gasarch/TOPICS/vdw/szlog.pdf). [PROVEN]
- Heath-Brown's own exponent: not found in any source I could open; the Gowers 1998 paper only says Szemerédi and Heath-Brown reduced Roth's estimate to N about exp((1/delta)^C) — [Gowers, GAFA 8 (1998)](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/Gowers4.pdf). [UNVERIFIED]
- Bloom attributes the standard conversion of L^2 information on the balanced function into a density increment to Heath-Brown 1987 and Szemerédi 1990 — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [CONSENSUS]
- Bloom–Sisask 2019: submitted 30 Oct 2018, revised 9 May 2019, Discrete Analysis 2019:4, abstract bound N/(log N)^{1-o(1)} — [arXiv:1810.12791](https://arxiv.org/abs/1810.12791); DOI 10.19086/da.7884 per the OpenAI reference list — [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN]
- Schoen: submitted 3 May 2020, abstract (log log N)^{3+o(1)} N / log N — [arXiv:2005.01145](https://arxiv.org/abs/2005.01145); Adv. Math. 386 (2021) 107801 — [KM reference list](https://arxiv.org/abs/2302.05537). [PROVEN]
- Bloom–Sisask 2020: v1 7 Jul 2020, v2 1 Sep 2021; bound N/(log N)^{1+c}; abstract says it proves the first nontrivial case of an Erdős conjecture — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). Their introduction says four proofs of N/(log N)^{1-o(1)} existed (Sanders, Bloom, Bloom–Sisask, plus Schoen's improvement of the o(1)), and that their result is the first to pass the N/log N barrier that all other approaches hit — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). Corollary: divergent reciprocal sum implies infinitely many 3APs; also a primes corollary improving Naslund's (log log N)^{-1+o(1)} to (log N)^{-c} relative density — same source. [CONSENSUS]
- erdosproblems.com #3 credits Bloom–Sisask with the k = 3 case of the reciprocal-sum conjecture and says Kelley–Meka later proved much better bounds; page last edited 16 Oct 2026 — [erdosproblems #3](https://www.erdosproblems.com/3). [PROVEN] (as page content)
- Kelley–Meka: six arXiv versions, v1 10 Feb 2023, v2 18 Jun 2023, v3 9 Aug 2023, v4 26 Sep 2023, v5 5 Jan 2024, v6 28 Oct 2024 — [arXiv:2302.05537](https://arxiv.org/abs/2302.05537). Theorem 1.2: density at least 2^{-d} gives at least 2^{-O(d^12)} N^2 triples with x+y=2z, so a nontrivial 3AP exists unless log N <= O(d^12) — [KM v6](https://arxiv.org/abs/2302.05537). FOCS 2023 pages 933–973 and DOI from the reference lists of [Raghavan](https://arxiv.org/abs/2603.27045) and [OpenAI](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [PROVEN]
- Bloom–Sisask exposition: v1 14 Feb 2023 abstract gives exponent 1/11 and a count of exp(-O(L(alpha)^11)) N^2 — [arXiv:2302.07211v1](https://arxiv.org/pdf/2302.07211v1); the journal page shows exponent 1/12, received 20 Feb 2023, revised 21 Nov 2023, accepted 26 Nov 2023, published 31 Dec 2023, ENT 2(1) 15–44 — [MSP, Essential Number Theory](https://msp.org/ent/2023/2-1/p02.xhtml); arXiv v2 1 Apr 2025 and v3 13 May 2025 also state 1/12 — [arXiv:2302.07211](https://arxiv.org/abs/2302.07211). [PROVEN]
- Bloom–Sisask note: single version 5 Sep 2023, 9 pages, Theorem 1 gives exp(-c (log N)^{1/9}) N — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353); no journal publication found by search — [search, 2026-11-29](https://arxiv.org/abs/2309.02353v1). [CONSENSUS]
- Peluse's survey *Finding arithmetic progressions in dense sets of integers* (arXiv v1, 26 Sep 2025, Stanford) gives Kelley–Meka exp(-C (log N)^{1/12}) and Bloom–Sisask's improvement to 1/9 as the state of the art (pre-Raghavan), and mentions Elsholtz–Hunter–Proske–Sauermann's improvement of Behrend — [Peluse, arXiv:2509.22962](https://arxiv.org/abs/2509.22962). [CONSENSUS]
- Raghavan: v1 27 Mar 2026, v2 1 May 2026, v3 15 May 2026, 24 pages, comments say the revisions fixed typos; abstract bound exp(-c log(N)^{1/6} (log log N)^{-1}) N — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). Theorem 1.4 is stated for A in Z/NZ with N odd (equivalently exp(-log(N)^{1/6-o(1)}) N); Theorem 1.5 gives exp(-Omega(log(N)^{1/5})) N in F_q^n with N = q^n, which he notes is not new because of the polynomial method; affiliation UCLA; acknowledgements thank Terence Tao for guidance and Bloom and Sisask for introducing the weighted sifting argument — [Raghavan, arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [UNVERIFIED] (no refereed version found)
- Wikipedia's Roth's theorem article lists Kelley–Meka 1/12, Bloom–Sisask 1/9, the 5/41 statement made without proof, and Raghavan's 2026 preprint as the latest entry — [Wikipedia](https://en.wikipedia.org/wiki/Roth%27s_theorem_on_arithmetic_progressions). [CONSENSUS] (secondary)
- OpenAI preprint *Quasipolynomial Bounds for Arithmetic Progressions* (author OpenAI, dated 23 Sep 2026): Theorem 1.1 r_k(N) <= C_k N exp(-c_k (log N)^{eps_k}) for each fixed k >= 3, exponent not optimized; its prior-bounds section cites Raghavan's 1/6 - o(1) as obtained, and says no improvement of the three-term exponent is claimed — [OpenAI paper](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf); README with author and date — [README](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/README.md). [UNVERIFIED]
- Thomas Bloom's blog post (8 Oct 2026) says OpenAI released the repository on Tuesday 6 October with 372 proof claims, that he had not checked the proofs, and that for k = 3 a bound of this shape was already known (Kelley–Meka) — [erdosproblems blog:10](https://www.erdosproblems.com/forum/thread/blog:10). [PROVEN] (as statement of the blog)
- Other 2024–2026 arXiv items found in this scope, none of which improves r_3 upper bounds: Lewko, *A Fourier-Free Density-Increment Proof of Roth's Theorem*, 19 May 2026 (elementary proof; bound not stated in abstract) — [arXiv:2605.19310](https://arxiv.org/abs/2605.19310); Grimmelt–Teräväinen, *Random linear configurations in dense sets and primes*, 30 Jul 2026 (polylog-density sets contain generic configurations; not an r_3 bound) — [arXiv:2607.28091](https://arxiv.org/abs/2607.28091); Bhangale–Khot–Liu–Minzer, *A Counting Lemma for Somewhat Restricted 3-APs*, 18 Aug 2026 (dense sets of F_p^n) — [arXiv:2608.17365](https://arxiv.org/abs/2608.17365). [PROVEN] (as descriptions of the abstracts)
- Spin-offs of KM methods (outward transfer, not r_3 bounds): Jaber–Liu–Lovett–Ostuni–Sawhney, *Quasipolynomial bounds for the corners theorem*, 9 Apr 2025 (corner-free A in G x G has |A| <= |G|^2 exp(-(log |G|)^{Omega(1)})) — [arXiv:2504.07006](https://arxiv.org/abs/2504.07006); *Sparse graph counting and Kelley-Meka bounds for binary systems*, 21 Nov 2023 — [arXiv:2311.12248](https://arxiv.org/abs/2311.12248) (authors not verified by me).
- alphaXiv discovery for 2024–2026 improvements of KM/BS/Raghavan returned only Raghavan as a new upper-bound paper (others were lower-bound papers 2401.16106, 2406.12290, 2401.12802) — [alphaXiv entry for 2603.27045](https://www.alphaxiv.org/abs/2603.27045). [UNVERIFIED] (absence of evidence)

### Inferences
- Three-era picture [HEURISTIC]: Roth needs log log N >~ 1/alpha (exponential cost in 1/alpha); the 1987–2021 bounds need log N >~ alpha^{-1/c} (polynomial cost); KM onward need log N >~ L(alpha)^e (polylogarithmic cost), with e = 12, 9, then 6 + o(1).
- Rate [HEURISTIC, not predictive]: theta went 1/12 (Feb 2023) to 1/9 (Sep 2023) to 1/6 - o(1) (Mar 2026), roughly doubling in three years; the 1/9 to 1/6 step came from new ideas (iterated sifting plus radius control), not from optimisation.
- Status layering matters for any downstream writer: "current best" is 1/6 - o(1) (claimed), 1/9 (accepted), or 1/12 (refereed) depending on the standard of evidence.
- The OpenAI all-k result does not move the k = 3 frontier by its own statement, so for this scope it is a re-derivation of the 2023 shape.

### Gaps
- Heath-Brown's 1987 exponent c (no primary text accessed).
- Whether Raghavan's paper has been refereed, accepted, or independently checked (no evidence either way beyond the acknowledgements and citations by OpenAI and Wikipedia).
- Whether anything after May 2026 improves 1/6 (no systematic scan of arXiv listings June–November 2026 was done; only search engines and alphaXiv).
- Publication status of Bloom–Sisask 2020 (log barrier) and Bloom–Sisask 2023 (1/9).
- Roth's 1952 Comptes Rendus announcement not verified.

---

## 2. Methods, their barriers, and the best exponent the Kelley–Meka framework can plausibly give (including proven limitations of density increments)

### Takeaway
Every upper bound in the ladder is a density-increment argument; the decisive 2023 change was getting constant-factor increments at polylogarithmic cost, using physical-space tools (Hölder lifting, spectral positivity, sifting, almost-periodicity). In 2023 Bloom–Sisask judged 1/7 to be the natural limit of these methods and 1/3 (perhaps 1/4) the limit of any Bohr-set density increment; Raghavan's 2026 claim of 1/6 - o(1) has already passed the first of those predictions. The only proven limitation I found is a formal example in Kelley–Meka's appendix showing that spreadness of a single set cannot force 3AP counts beyond the logarithmic regime; no theorem caps Bohr-set density increments at 1/3 or 1/4.

### Cited Findings
Method lineage and barriers:
- Roth–Meshulam scheme: a large nontrivial Fourier coefficient gives an increment of strength [alpha, 1]: density alpha to alpha(1 + c alpha) on a codimension-1 subspace or long AP; iterating gives exp(-O(1/alpha)) counts (Meshulam in F_3^n) — [Bloom–Sisask, arXiv:2007.03528](https://arxiv.org/abs/2007.03528); Kelley–Meka summarize the Roth–Meshulam argument as needing only spreadness with respect to codimension-one subspaces — [KM appendix A](https://arxiv.org/abs/2302.05537). [PROVEN]
- The N/log N (logarithmic) barrier: all approaches before 2020 stalled at density 1/log N — [Bloom–Sisask, arXiv:2007.03528](https://arxiv.org/abs/2007.03528). Bateman–Katz broke the analogous 3^n/n barrier for cap sets (3^n/n^{1+c}, JAMS 25 (2012) 585–613) and Bloom–Sisask built on their structure-of-spectra ideas, adding spectral boosting and almost-periodicity — same source. Kelley–Meka describe Bateman–Katz's sum-of-cubes approach as reaching d = (1+c) lg n and breaking the technical barrier — [KM appendix A](https://arxiv.org/abs/2302.05537). [CONSENSUS]
- Bohr sets: Bourgain introduced regular Bohr sets as the integer substitute for subspaces; they are only approximately closed under addition, which forces narrowing and regularity losses — [Bloom–Sisask, arXiv:2302.07211](https://arxiv.org/abs/2302.07211). [CONSENSUS]
- Bloom 2016's key lemma: a large subset of the large spectrum is covered by about eta^{-1} log(1/alpha) characters rather than Chang's eta^{-2} log(1/alpha) — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [PROVEN]
- Kelley–Meka steps (their own summary): Hölder to get a k-norm discrepancy; decouple to self-convolutions; spectral positivity converts downward deviations of A*A into upward ones; sifting finds A' with A'*A' concentrated on the superlevel set; Sanders' invariance lemma (Croot–Sisask plus Chang) gives a subspace of codimension O(d^4 k^4); averaging gives a constant-factor increment — [KM, arXiv:2302.05537](https://arxiv.org/abs/2302.05537). Their sifting lemma extends Schoen's pre-BSG lemma — same source. [PROVEN]
- Bloom–Sisask's five named steps: Hölder lifting, unbalancing, dependent random choice (sifting), almost-periodicity, density increment; they note the 2019 physical-space approach corresponds to steps 1, 4, 5, and that the two new steps, a couple of pages long, outperform the elaborate Fourier-side approach; Shkredov supplied a purely physical proof of unbalancing — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211) and [v1](https://arxiv.org/pdf/2302.07211v1). [PROVEN]
- Kelley–Meka's integer route was ad hoc (iterating over high-dimensional progressions, Freiman 2-homomorphisms, a new device called safe sets, Schoen–Sisask translation invariance); they asked whether iterated increments on Bohr sets could be analyzed directly (Question 6.2) — [KM, arXiv:2302.05537](https://arxiv.org/abs/2302.05537). Bloom–Sisask answered Question 6.2 affirmatively using classical Bohr sets — [arXiv:2302.07211](https://arxiv.org/abs/2302.07211). [PROVEN]

Cost accounting from the sources (per-increment cost, number of increments, total):

| Work | F_q^n: cost per increment | increments | total codim, giving exponent | Z: rank / size bookkeeping | integer exponent |
|---|---|---|---|---|---|
| KM 2023 | codim O(k^4 d^4) with k about d, i.e. O(d^8) | O(d) | O(d^9): 1/9 | dimension +O(d^8) per step, final O(d^9); log-size loss O(d^12) | 1/12 |
| BS exposition (v3) | codim O(L(alpha)^4 L(gamma)^4) | O(L) | C L^9: 1/9 | rank C p^4 L^5; size exp(-C p^5 log(2p/alpha) L^6), p about L | 1/12 (v1 had 1/11) |
| BS 1/9 note | codim O(L(alpha)^4 L(gamma)^2) | O(L) | L^7: 1/7 | rank +O(L^4 p^2) per step, final rank O(L^7), size exp(-O(L^9)) | 1/9 |
| Raghavan 2026 | codim O(L(alpha)^4) | O(L) | O(L^5): 1/5 | rank +O(L^4) per step, final O(L^5); cumulative radius exp(-O(L log L)); size exp(-O(L^6 log L)) | 1/6 - o(1) |

Sources for the table: KM's proof of Theorem 1.2 (at most O(d) increments, final dimension O(d^9), log-size loss O(d^12)) and the F_q^n codimension O(k^4 d^4) — [KM](https://arxiv.org/abs/2302.05537); BS Theorems 4/5 and Proposition 12 — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211); BS Proposition 9, Proposition 10 and the iteration summary (rank O(L^7), density exp(-O(L^9))) — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353); Raghavan Proposition 3.1, Proposition 4.2 and the proof of Theorem 1.4 — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [PROVEN] for KM/BS-exposition rows, [CONSENSUS] for BS note, [UNVERIFIED] for Raghavan.

What each improvement changed:
- 1/12 to 1/9: in the almost-periodicity bootstrapping, Bloom–Sisask replace the indicator of the superlevel set by mu_A o mu_A before bootstrapping, so the needed k is about L(alpha) instead of L(alpha_1), about L(alpha)^2 — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [CONSENSUS]
- They add that the extra Bohr-set size loss of about d L(alpha) is what loses two logarithms between F_p^n and the integers — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [CONSENSUS]
- 1/9 to 1/6: Bloom–Sisask had noted that bounding the inner products of mu_A o mu_A against mu_{A_i} o mu_{A_i} would sharpen bootstrapping; Raghavan iterates sifting whenever that bound fails, at most O(L(alpha)) times, with densities still alpha^{O(L(alpha))}, so k = O(1) suffices; on Bohr sets he introduces weighted sifting (Lemma 4.6), a probabilistic localization (Lemma 4.8), and exploits large increments sigma to lose only (c/2dL)^{O(log sigma)} in radius per step, using a narrowing lemma from Schoen's *On convex equations* (arXiv:2310.09584) — [Raghavan](https://arxiv.org/abs/2603.27045). He remarks that the reciprocals of his finite-field and integer exponents differ by 1 + o(1) instead of 2 — same source. [UNVERIFIED]

Expert statements on limits:
- Bloom–Sisask (exposition v3): a small modification gives 1/9, a tedious optimisation gives 5/41, the finite-field exponent goes from 1/9 to 1/7; they believe an exponent of 1/7 is "the natural limit of these methods" (Bloom–Sisask, [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211)), so anything better needs significant new ideas; the Behrend exponent 1/2 seems far out of reach; and 1/3 (or perhaps 1/4) seems to be the limit of any density-increment argument with Bohr sets, whether Kelley–Meka style or traditional Fourier — same source. [HEURISTIC]
- In the 1/9 note they say they expect other ideas to make the lengthy 5/41 optimisation redundant, so they chose not to present it — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [HEURISTIC]
- Raghavan: it is unclear whether a bound of near-Behrend strength could be proved by a density increment on Bohr sets; if it could, the passage from F_q^n to Z/NZ would also have to lose only one logarithm — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [HEURISTIC]
- Kelley–Meka: the parameter regime d = Theta(log n) (density about 1/poly(n) in F_q^n) is, in their informal view, the limit of what a generic density-increment argument can reasonably reach, and they say explicitly this is not a formal claim — [KM appendix A](https://arxiv.org/abs/2302.05537). [HEURISTIC]
- Bloom–Sisask in 2020 believed the Behrend lower bound much closer to the truth than their own upper bound, and conjectured r(N) << exp(-c'(log N)^c) (Conjecture 13.1, later proved by KM); Conjectures 13.2 and 13.3 on additive structure of spectra remain stated as open there — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [HEURISTIC] (13.2/13.3 status after 2020 not checked)

Proven limitations:
- Kelley–Meka's Question A.3 example: in F_2^n with d = lg n, A = (F_2^d minus {0}) x F_2^{n-d} and B = {0} x F_2^{n-d} satisfy B + B = B and <A, B*B> = 0, while A is spread (its sup density is 1/(1 - 2^{-d}), about 1 + 1/n); so for d >= lg n, spreadness of A alone cannot force any solutions, answering Gowers' 2011 blog question; but for upper control, and for spreadness of two sets, KM's machinery works up to d about n^{1/9} — [KM appendix A](https://arxiv.org/abs/2302.05537). [PROVEN]
- Question A.4 (whether a large sum of cubes of Fourier coefficients forces a large k-norm discrepancy with k polynomial in d) was posed by KM — [KM appendix A](https://arxiv.org/abs/2302.05537); Bloom–Sisask v1 state that they answer A.4 affirmatively — [arXiv:2302.07211v1](https://arxiv.org/pdf/2302.07211v1). [UNVERIFIED] whether retained in the published version.
- Behrend's construction bounds every method: no upper bound better than N exp(-C sqrt(log N)) can be true — [Bloom–Sisask, arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [PROVEN]
- For the sumset relative of the problem, the Freiman–Halberstam–Ruzsa construction shows no exponent better than Omega(1/L(alpha)) is possible for long APs in A+A+A — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [PROVEN]

### Inferences
- [HEURISTIC, my reconstruction, not in the sources] Bookkeeping identity: the integer exponent is the reciprocal of (number of increments) x (rank added per increment) x (log of inverse radius accumulated). With O(L) increments, per-step rank r and cumulative log(1/rho) about L log L (Raghavan-style control), the loss is about L^2 r log L; with r = L^4 this gives Raghavan's L^6 log L; with an ideal r = O(L) it gives L^3 log L, i.e. 1/3 - o(1); with the older per-step radius loss of alpha^{O(1)}, cumulative log(1/rho) is about L^2, giving L^4, i.e. 1/4. This reproduces Bloom–Sisask's 1/3-or-perhaps-1/4 ceiling and suggests their ceiling assumes per-step rank at least about L.
- [HEURISTIC] Under that reconstruction Raghavan's improvement is two-fold: per-step rank L^8 to L^4 (F_q^n side) and radius cost alpha^{O(1)} per step to (dL)^{O(log sigma)} (integer side); the 1/7 natural-limit estimate assumed the old radius bookkeeping.
- [HEURISTIC] The proven KM example says the old one-set Roth–Meshulam endgame is dead beyond the log barrier; the modern endgame must use spreadness of two sets, which KM provide.
- [SPECULATION] The next plausible rung, if per-step rank can be cut from L^4 to L^3 with Raghavan's radius control, would be exponent about 1/5 in Z (cost L^5 log L); no source suggests this.

### Gaps
- No proven theorem that Bohr-set density increments cannot exceed 1/3 or 1/4; only heuristics.
- No known lower bound on the rank or codimension needed for a constant-factor density increment of a 3AP-free (or few-3AP) set; I found no "Behrend-type obstruction" to density increments.
- Status of Bloom–Sisask's Conjectures 13.2 and 13.3 and of KM Question A.4 after 2023 not verified.
- The 5/41 computation was never published; cannot be checked.
- The OpenAI paper's eps_3 and whether its machinery could beat 1/6 for k = 3 are unknown.

---

## 3. What it would take to reach exp(-c (log N)^{1/2}) (Behrend shape)

### Takeaway
The experts' published view is that the Behrend exponent is far out of reach for density-increment methods on Bohr sets (Bloom–Sisask: these cap at 1/3 or 1/4); Raghavan is more agnostic but says the finite-field-to-integer loss would have to be at most one logarithm. Reaching 1/2 seems to require either radically cheaper increments (rank about O(1) per constant-factor step with negligible radius loss) or a non-increment method; no integer analogue of the polynomial method exists.

### Cited Findings
- Behrend's 3AP-free sets have density exp(-O((log N)^{1/2})); refinements by Elkin and Green–Wolf do not change the shape — [Bloom–Sisask, arXiv:2007.03528](https://arxiv.org/abs/2007.03528); Elsholtz–Hunter–Proske–Sauermann improved Behrend's constant — [Peluse survey](https://arxiv.org/abs/2509.22962), [arXiv:2406.12290](https://arxiv.org/abs/2406.12290); Hunter's quasipolynomial improvement — [arXiv:2401.16106](https://arxiv.org/abs/2401.16106). [PROVEN] (scope 03 for details)
- Bloom–Sisask: the Behrend exponent seems quite far out of reach; 1/3 or 1/4 is the limit of any Bohr-set density increment — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211). [HEURISTIC]
- Raghavan: unclear whether near-Behrend bounds could follow from Bohr-set increments; would need only a one-log loss between F_q^n and Z/NZ — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [HEURISTIC]
- No known analogue of the polynomial method for the integer problem — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211); algebraic methods have not been adapted to the integers — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [CONSENSUS]
- Bloom–Sisask (2020) listed two deficiencies in their own approach and conjectured statements about spectra which, combined with their methods, they believed would give quasi-polynomial bounds — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [HEURISTIC]

### Inferences
- [HEURISTIC] Required budget: Behrend corresponds to log N about L(alpha)^2. A density-increment proof at that scale must lose at most about L^2 in log-size in total. With O(L) constant-factor increments, each step may cost only O(L) in (rank x log inverse radius): for example O(1) new frequencies each carrying O(L) of radius cost, or O(L) new frequencies each carrying O(1) of radius cost. Current: L^4 frequencies per step (Raghavan) and (log L) radius cost per frequency.
- [HEURISTIC] Finite-field test case: by Raghavan's remark, a density-increment proof of |A| <= q^n exp(-c n^{1/2}) in F_q^n (total codimension O(L^2), i.e. O(L) per step) is a natural model problem; it would be far weaker than Ellenberg–Gijswijt yet would be the analytic prerequisite.
- [SPECULATION] Behrend's set itself lives on a sphere in a box of dimension about sqrt(log N) and side about exp(sqrt(log N)), which looks like a Bohr set of rank about L and width about e^{-L}; a proof reaching Behrend must essentially find containers of that size and show 3AP-free sets cannot be spread inside them. This "the extremal set is itself a near-optimal container" picture is an unexplored angle in the sources I read.
- [SPECULATION] Non-increment routes: an integer analogue of slice rank is ruled out at power-saving strength by Behrend, but a "quasi-polynomial slice rank" or an entropy method is not ruled out by anything I found.
- [HEURISTIC] Cross-link to scope 04: since r_4(N) >= r_3(N), proving r_3(N)/r_4(N) -> 0 through r_3 upper bounds alone would need an r_3 upper bound below the best r_4 construction (Rankin-type, also of shape exp(-C sqrt(log N)) for k = 4 per Peluse's description of Rankin's exponent 1/ceil(log k)), i.e. Behrend shape with a constant better than the best 4AP-free construction.

### Gaps
- No source quantifies the minimum per-step rank cost for constant-factor increments.
- No source discusses Behrend sets as Bohr-set-like containers in the density-increment endgame.
- Whether 1/2 is reachable in F_q^n by analytic (non-polynomial) methods: no source found.

---

## 4. Explicit numerical constants and effective versions

### Takeaway
No explicit constant c is known for any integer quasi-polynomial bound (KM, BS 1/9, Raghavan); all are stated with an unspecified absolute c > 0. The only explicit-constant Kelley–Meka-type statement I found is the Lean formalization LeanAPAP's finite-field theorem (codimension at most 2^148 times L^9); its integer counterpart is still a stub with sorry. The 2020 log-barrier constant was estimated by its authors as triple-exponentially small.

### Cited Findings
- KM, BS 2023 (both), Raghavan state their constants only as some absolute c > 0 — [KM](https://arxiv.org/abs/2302.05537), [BS 1/12](https://arxiv.org/abs/2302.07211), [BS 1/9](https://arxiv.org/abs/2309.02353), [Raghavan](https://arxiv.org/abs/2603.27045); Peluse's survey gives no explicit constants — [Peluse](https://arxiv.org/abs/2509.22962). [PROVEN] (as absence in statements)
- Raghavan fixes an internal constant c = 1/(2^13 x 100) for his Bohr-set regularity assertions (not the final c) — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [UNVERIFIED]
- Bloom–Sisask 2020: c is in principle effectively computable but arduous; a back-of-the-envelope estimate is c about 2^{-2^{2^{1000}}}; overcoming one of two obstacles would only raise it to about 2^{-1000} — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [PROVEN] (as the authors' estimate)
- LeanAPAP (Yaël Dillies; a search summary of the Lean Zulip archive says Bloom and Mehta took part in planning in July 2023 — [Zulip archive](https://leanprover-community.github.io/archive/stream/113488-general/topic/LeanAPAP.html), [UNVERIFIED]): README says the source is the Bloom–Sisask exposition and the targets are R(F_q^n) <= q^{n - c n^{1/9}} and an integer bound — [LeanAPAP README](https://github.com/YaelDillies/LeanAPAP); the file APAP/FiniteField.lean (645 lines, 0 occurrences of sorry as fetched 2026-11-29) contains theorem ff: for prime q >= 3 and a nonempty 3AP-free A in an F_q-vector space G, finrank G <= 2^148 x curlog(dens A)^9, with a density-increment factor 65/64 in the induction — [FiniteField.lean](https://github.com/YaelDillies/LeanAPAP/blob/master/APAP/FiniteField.lean); APAP/Integer.lean is a 12-line stub stating #A <= N / exp(c log N^{1/12}) proved by sorry — [Integer.lean](https://github.com/YaelDillies/LeanAPAP/blob/master/APAP/Integer.lean); repo last pushed 2026-11-23 (mathlib bumps) — [GitHub API](https://github.com/YaelDillies/LeanAPAP). Prerequisite files APAP/Prereqs/Bohr/Basic.lean and Regular.lean contain one sorry each and DummyPositivity.lean 14 — [repo tree](https://github.com/YaelDillies/LeanAPAP). [PROVEN] (as file contents); transitive soundness of ff [UNVERIFIED]
- The OpenAI Lean formalization covers only the reciprocal-sum consequence, not the quantitative bound — [OpenAI Lean doc 159](https://github.com/openai/math/blob/main/lean/docs/159.md); Bloom reads the Lean code as proving only the weaker exp(-(log log N)^{1+c_k}) N bound — [Bloom blog](https://www.erdosproblems.com/forum/thread/blog:10). [UNVERIFIED]

### Inferences
- [HEURISTIC] All these proofs are constructive and effective in principle (iterated explicit increments); extracting constants is bookkeeping, as LeanAPAP's 2^148 shows for F_q^n.
- [HEURISTIC, my arithmetic] LeanAPAP's ff is non-vacuous only when the dimension exceeds 2^148, about 3.6 x 10^44, because curlog is at least 1.
- [HEURISTIC, my arithmetic, assuming implied constants equal 1] The 2020 factor (log N)^c with c about 2^{-2^{2^{1000}}} exceeds 2 only when log log N exceeds roughly 0.69 x 2^{2^{2^{1000}}}: the barrier-breaking bound is numerically invisible at every physical N, yet it settles the k = 3 reciprocal-sum statement.
- [HEURISTIC, my arithmetic with c = 1] exp(-(log N)^{1/12}) beats N/log N-type bounds only once (log N)^{1/12} exceeds log log N, around log N of order 10^{20}; Raghavan's form overtakes 1/log N around the same scale (log N of order 10^{21}). Quasi-polynomial bounds are invisible at computable N (exact r_3 values are known only for small N; scope 05).

### Gaps
- No explicit constant for any integer quasi-polynomial bound.
- LeanAPAP: exact definition of curlog and whether ff depends on sorried lemmas (would need building the project and printing axioms).
- No effective/explicit version of Raghavan's argument.

---

## 5. Finite-field model (F_3^n, F_q^n, F_q[t]) and Z/NZ: what transfers to the integers and what does not

### Takeaway
Z/NZ and {1,...,N} are interchangeable up to constants. The finite-field model is the proving ground: Meshulam to Roth/Bourgain, Bateman–Katz to Bloom–Sisask 2020, and KM's F_q^n argument to the integer bounds via Bohr sets, at a price (KM 9 to 12, BS 7 to 9, Raghavan 5 to 6 + o(1) in reciprocal exponents). The polynomial method (Croot–Lev–Pach, Ellenberg–Gijswijt), which gives the true exponential order in F_q^n, does not transfer, and Behrend proves that no power-saving method can.

### Cited Findings
- Embeddings: {1,...,N} into Z/(2N+1)Z loses only a constant factor in density and creates no wrap-around progressions — [BS 2020](https://arxiv.org/abs/2007.03528), [BS exposition v3 Theorem 21](https://arxiv.org/abs/2302.07211), [Raghavan](https://arxiv.org/abs/2603.27045); KM use N' about 3N, and note the reverse reduction loses nothing — [KM Section 6](https://arxiv.org/abs/2302.05537); BS v1 used Z/(3N+1)Z — [v1](https://arxiv.org/pdf/2302.07211v1). [PROVEN]
- Bloom–Sisask 2020's Corollary 3.2 holds for any finite abelian group of odd order — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528); the BS Bohr-set structure theorem is stated for any finite abelian group — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211). [PROVEN]
- KM: their F_q^n count q^{-O(d^9)} |F_q^n|^2 is strictly worse than what the polynomial method plus Fox–Lovász (via Kleinberg–Sawin–Speyer) gives, q^{-O(d)} |F_q^n|^2; its interest is that the analytic proof transfers — [KM](https://arxiv.org/abs/2302.05537). [PROVEN]
- BS: no known analogue of the polynomial method for the integers — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211); Croot–Lev–Pach (Z_4^n, Annals 185 (2017) 331–337) and Ellenberg–Gijswijt (F_q^n, Annals 185 (2017) 339–343) superseded Bateman–Katz with bounds c^n, c < 3 — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528). [CONSENSUS]
- F_q^n analytic exponents: KM n^{1/9}; BS n^{1/7} (Theorem 2, q odd prime) — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353); Raghavan exp(-Omega(log(N)^{1/5})) with N = q^n — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [PROVEN]/[CONSENSUS]/[UNVERIFIED] respectively.
- KM's structural result (large subspace inside sumsets) is not known to follow from algebraic methods — [KM](https://arxiv.org/abs/2302.05537); its integer transfer gives long APs in A+A+A: length exp(-C log(2/alpha)^3) N^{c/log(2/alpha)^9} (BS v3), improving Sanders' N^{alpha^{1+o(1)}} — [arXiv:2302.07211v3](https://arxiv.org/abs/2302.07211), and exp(-O(L^2)) N^{Omega(1/L^7)} in the 1/9 note — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [PROVEN]/[CONSENSUS]
- The F_2^n version of the sumset result was used by Hunter and Pohoata for a Ramsey problem on monochromatic subspaces — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353). [CONSENSUS]
- The finite-to-integer loss: an additional Bohr-set size loss of about d L(alpha) loses two logs — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353); Raghavan reduces the reciprocal gap to 1 + o(1) by controlling radii — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). [CONSENSUS]/[UNVERIFIED]
- F_q[t] analogue: Bloom 2016 proves (log n)^2/n x q^n for subsets of polynomials of degree below n (finite characteristic helps) — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [PROVEN]
- In characteristic 2 the equation x + y = 2z degenerates (2z = 0), so only odd q are meaningful — [KM proof of Theorem 1.3](https://arxiv.org/abs/2302.05537). [PROVEN]
- KM's introduction recalls that Behrend's construction was already used in 1983 for a multi-party communication protocol (Chandra–Furst–Lipton) — [KM](https://arxiv.org/abs/2302.05537); the corners paper uses KM-type bounds for number-on-forehead lower bounds — [arXiv:2504.07006](https://arxiv.org/abs/2504.07006). [PROVEN]

### Inferences
- [HEURISTIC] What transfers: physical-space steps (Hölder, unbalancing, sifting, almost-periodicity, Chang) transfer to any finite abelian group; what costs extra: approximate closure of Bohr sets (narrowing, regularity, radius); what does not transfer at all: slice rank / polynomial method (power saving impossible in Z by Behrend).
- [HEURISTIC] Normalization distortion: KM's finite-field statement gives alpha <= 2^{-Omega(n^{1/9})}, BS v3 writes q^{n - c n^{1/9}}, LeanAPAP gives a q-independent codimension bound, and Raghavan writes exp(-Omega((n log q)^{1/5})); these agree for fixed q but differ in q-uniformity.
- [SPECULATION] F_q[t] would be a natural intermediate model for testing whether 1/6 can be pushed (it has subgroups like F_q^n but behaves like Z); KM-type bounds there were not checked.

### Gaps
- Whether KM/BS/Raghavan-type bounds have been written for F_q[t].
- Whether the q-dependence in finite-field statements is uniform.
- Whether any analytic method gives q^{n - c n^{1/2}} or better in F_q^n.

---

## 6. Claims, retractions, errata; anything claiming exp(-c (log N)^{1/2}) or Behrend-sharpness

### Takeaway
I found no claim (credible or otherwise) of an upper bound of Behrend shape or a proof that Behrend is sharp. I did find several errata and status wrinkles inside the ladder: Sanders 2011's exponent 5 (really 6), the Bloom–Sisask exposition's 1/11 (corrected to 1/12 in refereeing), the unproved 5/41 announcement, Raghavan's typo-fix revisions, and the OpenAI release's gap between its PDF claim and its Lean scope.

### Cited Findings
- Searches for claimed proofs that Behrend is optimal or that r_3(N) <= N exp(-c sqrt(log N)) found only lower-bound improvement papers — [search: Hunter 2024](https://arxiv.org/abs/2401.16106), [EHPS 2024](https://arxiv.org/abs/2406.12290). [UNVERIFIED] (absence)
- Sanders 2011: claimed (log log N)^5 due to a calculation error; method gives exponent 6 — [Bloom, arXiv:1405.5800](https://arxiv.org/abs/1405.5800). [CONSENSUS]
- Bloom–Sisask exposition: v1 abstract and Theorem 1 state 1/11 — [arXiv:2302.07211v1](https://arxiv.org/pdf/2302.07211v1); journal version and arXiv v3 state 1/12 — [MSP](https://msp.org/ent/2023/2-1/p02.xhtml), [arXiv v3](https://arxiv.org/abs/2302.07211). v1's Theorem 4 has Bohr-set density exp(-O(L^6 p^4 (L + p))), v3's Theorem 5 has exp(-C p^5 log(2p/alpha) L^6) — same sources. [PROVEN]
- The 5/41 exponent is stated without proof — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353), [Wikipedia](https://en.wikipedia.org/wiki/Roth%27s_theorem_on_arithmetic_progressions). [UNVERIFIED]
- Raghavan v2 and v3: comments say they fix a couple of typos — [arXiv:2603.27045](https://arxiv.org/abs/2603.27045). In v1 the finite-field induction states the codimension of V_j is at most C L^4 times that of V_{j-1} (reads multiplicatively; additive is clearly meant) — [Raghavan v1](https://arxiv.org/abs/2603.27045). [UNVERIFIED] (whether fixed in v3)
- Kelley–Meka went through six arXiv versions (Feb 2023 to Oct 2024); v5 shrank from 105 KB to 70 KB — [arXiv:2302.05537](https://arxiv.org/abs/2302.05537). Nature of changes [UNVERIFIED].
- OpenAI 2026: PDF claims all-k quasipolynomial bounds; Lean comparator file contains only the Erdős reciprocal statement; Bloom reads the Lean code as proving a weaker exp(-(log log N)^{1+c_k}) bound; Bloom's disclaimers note plagiarism accusations around the release and that some proofs appeared online earlier; he stresses none of these close the problems — [Bloom blog](https://www.erdosproblems.com/forum/thread/blog:10), [Lean doc 159](https://github.com/openai/math/blob/main/lean/docs/159.md). [UNVERIFIED]
- erdosproblems.com #3 mentions the OpenAI PDF claim and formalised reciprocal-sum proof, but for r_3 lists only Bloom–Sisask 2020 and Kelley–Meka — [erdosproblems #3](https://www.erdosproblems.com/3); #140 (r_3 << N/(log N)^C for all C) is marked proved by Kelley–Meka, last edited 20 Dec 2025 — [erdosproblems #140](https://www.erdosproblems.com/140). [PROVEN] (page contents)
- LeanAPAP README says the integer target is 1/9 and calls it a slight improvement over Kelley–Meka, while the same README states the main result with 1/12 and Integer.lean states 1/12 — [README](https://github.com/YaelDillies/LeanAPAP), [Integer.lean](https://github.com/YaelDillies/LeanAPAP/blob/master/APAP/Integer.lean). [PROVEN] (as inconsistency)
- Citation slip: Gowers 1998 lists Roth's 1953 paper as pp. 245–252, while the DOI and most sources give 104–109 — [Gowers 1998](https://www.math.cmu.edu/~af1p/Teaching/AdditiveCombinatorics/Gowers4.pdf), [OpenAI reference list](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf). [UNVERIFIED] (cause)

### Inferences
- [HEURISTIC] The 1/11 to 1/12 correction matches the later diagnosis (Bohr-set narrowing costs d L(alpha), not d log d); the v1 Proposition 14 used d log d, so v1 probably undercounted the narrowing cost.
- [HEURISTIC] Memory contamination risk: an agent recalling "Bloom–Sisask 1/11" is recalling a superseded arXiv v1; I myself initially recalled 1/11, and also an unsupported value for the 2020 constant (the paper's own estimate is 2^{-2^{2^{1000}}}).

### Gaps
- No public referee or expert verification record for Raghavan or for the OpenAI k-general proof.
- Change logs for KM v2–v6 and BS v2–v3 not found.

---

## Gaps, holes and blindspots
- Heath-Brown 1987: exact exponent c never verified; secondary claims of specific values could not be traced to the primary text.
- Szemerédi 1990: the scanned remark (exponent near 1/3 in one case; above 1/4 overall with care) is OCR-degraded; exact admissible exponent ambiguous.
- Roth's 1952 C. R. note not checked; Roth 1953 page-number discrepancy (104–109 vs 245–252) unresolved in cause.
- Bourgain 1999/2008 and Sanders 2011/2012 read only through abstracts and others' tables; their internal barrier discussions not read.
- Publication status unknown: Bloom–Sisask 2020 (log barrier; cited as submitted), Bloom–Sisask 2023 (1/9), Raghavan 2026 (1/6). The 1/9 is widely accepted yet apparently unrefereed.
- No independent verification of Raghavan's 1/6 - o(1) located (no refereed version, no expert blog post, no formalization); his v1 contains at least one apparent typo in an induction hypothesis.
- No systematic arXiv listing scan for June–November 2026; a post-May-2026 improvement beyond 1/6 could have been missed.
- The 5/41 exponent: announced, never written; unverifiable.
- KM Question A.4: Bloom–Sisask v1 claim an affirmative answer; whether this survives in the journal version unverified.
- Bloom–Sisask 2020 Conjectures 13.2/13.3 on structure of spectra: post-2020 status unknown.
- No proven ceiling for Bohr-set density increments (the 1/3–1/4 figure is heuristic); no lower bound on per-step rank for constant-factor increments; no source treats Behrend sets as obstructions for density increments.
- No explicit constant c for any integer quasi-polynomial bound; Raghavan's c = 1/(2^13 x 100) is internal only; LeanAPAP integer theorem is an unproved stub (and targets 1/12, not 1/9).
- LeanAPAP finite-field theorem: transitive dependence on sorried prerequisites (DummyPositivity has 14 sorries, Bohr files 1 each) and definition of curlog not checked.
- OpenAI preprint: value of eps_3, internal soundness, and whether its k = 3 specialization is even as strong as 1/12: unknown.
- q-uniformity of finite-field statements inconsistent across KM, BS, Raghavan, LeanAPAP.
- F_q[t] analogues of the quasi-polynomial bounds not checked.
- erdosproblems.com (#3, #140, and #142, which points to #3) does not record the 1/9 or 1/6 exponents: the canonical Erdős database lags the literature in this scope.
- Peluse 2025 survey: last part (Section 6 end, references) not read; may contain barrier discussion.
- KM's FOCS 2023 best-paper status, Quanta coverage, Tao/Kalai blog discussions, MathOverflow threads on limits of KM: not checked.
- My bookkeeping reconstruction of the 1/3–1/4 ceiling is mine, not the sources'.
- Whether r_3 upper bounds have been stated uniformly for all finite abelian groups of odd order at quasi-polynomial strength (plausible from BS Theorem 5, not verified as a stated theorem).
- Exact authorship of arXiv:2311.12248 (binary systems) not verified.

## Contradictions / disputed points
- Bloom–Sisask exposition exponent: 1/11 (arXiv v1, Feb 2023) vs 1/12 (ENT journal version, Dec 2023; arXiv v2/v3, 2025). Resolution: 1/12 is the refereed value.
- Sanders 2011: paper's (log log N)^5 vs Bloom's correction to (log log N)^6 (KM and later papers use 6).
- "Current best bound": Bloom–Sisask 1/9 (Peluse 2025 survey; Raghavan's own introduction calls it the best known before his paper) vs Raghavan 1/6 - o(1) (Wikipedia; OpenAI preprint) vs erdosproblems #3 (names only Kelley–Meka). A dispute of evidential status, not of mathematics.
- Predicted ceilings vs outcome: Bloom–Sisask (2023) called 1/7 the natural limit of KM methods; Raghavan (2026) claims 1/6 - o(1). Either his iterated sifting plus radius control are the kind of significant new idea they anticipated, or the ceiling estimate was too pessimistic.
- Ceiling for Bohr-set density increments: Bloom–Sisask say 1/3 (perhaps 1/4); Raghavan says it is not clear whether near-1/2 is possible this way (more agnostic).
- LeanAPAP README: integer target 1/9 vs README's main-result statement and Integer.lean, both 1/12.
- OpenAI release: PDF claims exp(-(log N)^{c_k}) for all k; Lean comparator covers only the reciprocal-sum statement; Bloom reads the Lean development as proving only exp(-(log log N)^{1+c_k}).
- OpenAI release size: 372 proof claims released 6 Oct 2026 (Bloom's blog) vs 761 preprint directories in the repository listing on 2026-11-29 (my gh listing); counting basis or later additions unknown.
- Roth 1953 pagination: 104–109 (DOI, most sources) vs 245–252 (Gowers 1998 reference list).
- Szemerédi 1990 exponent: some secondary summaries attribute a small specific value; the paper's own remark says above 1/4 is attainable.
- Finite-field normalization: 2^{-Omega(n^{1/9})} (KM) vs q^{-Omega(n^{1/9})} (BS v1/v3) vs a q-free codimension bound (LeanAPAP) vs exp(-Omega((n log q)^{1/5})) (Raghavan).
- erdosproblems #3 footer reads "accessed 2026-11-30" when fetched on 2026-11-29 (server time zone), a trivial timestamp conflict.

## Weird, opposite and distorted angles in this scope
- Numerical vacuity of a landmark: the 2020 log-barrier theorem's estimated c about 2^{-2^{2^{1000}}} means its improvement over N/log N is invisible for every N that could ever be written down, yet it settled the k = 3 reciprocal-sum statement, and was then made obsolete two and a half years later. [HEURISTIC arithmetic]
- Formal but astronomically delayed: LeanAPAP's machine-checked finite-field Kelley–Meka bound says something only in dimension above 2^148 (about 3.6 x 10^44). [HEURISTIC arithmetic]
- Gap in absolute terms: at N = exp(10^24), with all constants set to 1, Raghavan's bound allows relative density about e^{-182} while Behrend sets have density about e^{-10^12}; the open interval in log-density spans ten orders of magnitude even though both sides have "the same shape". [HEURISTIC arithmetic]
- What Erdős #142 really asks, seen from here: an asymptotic formula would need theta*, the constant, and lower-order terms; today even theta* is only known to lie in [1/6, 1/2] (conditional on Raghavan). The upper-bound ladder is three levels of precision away from the question.
- Simplicity beating complexity: Bloom–Sisask note that the two decisive new KM steps fit in a couple of pages yet beat a long Fourier-analytic program, and that Hölder lifting, a one-line inequality, had been rarely used before. Length inversion: a 9-page human note (1/9) and a 24-page student paper (1/6) vs a 198-page AI paper that claims no k = 3 gain.
- Inverted model problem: KM's finite-field theorem is strictly weaker than the polynomial method's, yet it is the blueprint; the integers are exactly where the stronger method must fail (Behrend forbids power saving).
- Opposite problem in disguise: every modern upper bound is a lower bound on the number of solutions of x + y = 2z (2^{-O(d^12)} N^2), compared with the trivial |A| solutions; the "upper bound for r_3" is a supersaturation theorem.
- Degenerate distortions: in characteristic 2 the 3AP condition collapses (2z = 0), so every set is trivially fine; Raghavan's cyclic-group theorem needs N odd; density increments onto ever smaller containers are trivially available, so the whole game is bookkeeping of container size.
- Same object, opposite roles: Behrend's construction is an upper-bound-killer in mathematics and a protocol (an algorithm) in communication complexity (Chandra–Furst–Lipton 1983); KM-type upper bounds become communication lower bounds (corners, 2025).
- Prediction as challenge (game theory): Bloom–Sisask chose not to publish the 5/41 optimisation, betting that new ideas would supersede it; within three years a UCLA author, who thanks them for introducing him to weighted sifting and thanks Tao for guidance, passed both 5/41 and their 1/7 natural-limit estimate. Published ceilings function as targets.
- One node, many roles: Thomas Bloom is author or coauthor of five rungs (2016, 2019, 2020, 2023 x 2), maintainer of erdosproblems.com (whose #3/#140/#142 pages omit his own 1/9 and Raghavan's 1/6), the public reader of the OpenAI claims, acknowledged in Raghavan's paper, and reportedly present at LeanAPAP's planning (unverified). This is a concentration of epistemic authority (no wrongdoing implied), and a single point of failure for database freshness.
- Ghost exponent: "1/11" existed only in arXiv v1 of the exposition; language models trained on early-2023 text may confidently repeat it.
- Fourier-free echoes: Lewko's 2026 Fourier-free Roth proof (bound unstated) and Shkredov's Fourier-free unbalancing show the field drifting back to physical-space arguments, Roth's 1953 method in new clothes.
- The forum for #3 on erdosproblems.com shows that posting new comments has been suspended (reason not stated), a side effect of the AI-claims era. [UNVERIFIED reason]

## Leads not followed (and why)
- Heath-Brown 1987 primary text (paywalled; not found open-access) — would settle his exponent.
- Bourgain 1999/2008, Sanders 2011/2012 full texts (time budget; relied on Bloom's table and abstracts).
- Kelley–Meka Simons Institute slides (2023) and Kelley's thesis — might state the authors' own view of limits; not fetched.
- Tao's blog, Gil Kalai's blog, Quanta, MathOverflow on KM limits — secondary; skipped for budget.
- Schoen, *On convex equations* (arXiv:2310.09584) — Raghavan relies on it for radius control; not read.
- Filmus–Hatami–Hosseini–Kelman (arXiv:2311.12248) and Kelley–Lovett–Meka NOF work — outward transfers, outside this scope.
- Hunter–Pohoata Ramsey note — application, outside scope.
- Full systematic arXiv listing scan (math.CO, math.NT) for June–November 2026 — would catch any post-Raghavan improvement; not done.
- Building LeanAPAP and printing axioms of ff — would settle formal soundness; too heavy for this pass (scope 10).
- OpenAI Lean development OAI/Combinatorics/Progressions and the PDF's eps_3 — scope 04/10.
- erdosproblems history pages for #3/#142 and the formal-conjectures 142.lean file — scope 10.
- Peluse survey's final pages — fetch truncated at 100,000 characters.
- Lewko 2026 PDF — to see what bound a Fourier-free increment gives; low priority.
