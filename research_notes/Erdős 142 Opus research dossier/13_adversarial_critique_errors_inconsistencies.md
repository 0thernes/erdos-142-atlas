# Erdős #142 — Adversarial critique of the standard narrative: errors, inconsistencies, misquotations, hidden assumptions, overclaims (scope 13)

Researcher scope: (13) adversarial critique. Compiled 2026-11-29 (the erdosproblems.com server stamps its citation line "accessed 2026-11-30", a time-zone artefact). Every source below was fetched during this session unless marked otherwise. I did not build any Lean code myself.

Epistemic tags: [PROVEN] = established in a cited primary source, or an elementary argument written out here; [CONSENSUS] = widely stated, not checked against the original; [HEURISTIC] = a reasoned estimate or a computation that ignores unknown constants; [SPECULATION]; [UNVERIFIED] = I could not confirm it.

Notation: L = log₂N, ln = natural log. F(N) = ln(N/r₃(N)) is the "deficiency" of r₃.

Headline findings, explained in detail below:
1. The "1/12 vs 1/11 vs 1/9" confusion comes from arXiv version history. Bloom–Sisask's exposition (arXiv:2302.07211) said 1/11 in v1 (Feb 2023) and v2 (Apr 2025). It says 1/12 in v3 (May 2025) and in the journal version. Kelley–Meka's own theorem states only "β > 0". The record has since moved from 1/9 to 5/41 (announced but never written out) and then to 1/6 (Raghavan, preprint, Mar–May 2026). Raghavan's abstract and his main theorem state different log-log factors.
2. In 2024 Behrend's 78-year-old constant was beaten: 2√2 ≈ 2.828 became 2√(log₂(24/7)) ≈ 2.667 (EHPS). None of the four relevant Wikipedia pages mentions this. None of the erdosproblems.com pages #3, #139, #140 or #142 mentions any lower bound at all.
3. The OpenAI release of 6 Oct 2026 claims r_k(N) ≤ C_k N exp(−c_k(log N)^{ε_k}) for all k ≥ 3. Its Lean code proves only Erdős #3 and a weaker bound, exp(−c(log log N)^{1+η}). OpenAI's own catalogue places a "Lean" link next to the stronger claim. erdosproblems #3 calls the N/(log N)^C bound "now known for all k≥3", while #140 still restricts it to k = 3.
4. The #142 page says #3 is "(essentially)" r_k(N) = o_k(N/log N). The exact condition is that Σ_m r_k(2^m)/2^m converges for every k. That condition is strictly between "o(N/log N)" and "O(N/(log N (log log N)^{1+ε}))". formal-conjectures turned the paraphrase into a Lean "open" variant, which now contradicts its own 3.lean.
5. The formal statement of #142 is satisfiable by tautology (answer := r). Its convention gives r₀ = r₁ = N. The site displays $10000, which is site policy (show the highest amount), not a commitment to pay. Since 6 Oct 2026 the site shows no open/solved status at all.

---

## Q1. Frequently repeated claims: constants, exponents, priority, arXiv vs journal years

### Takeaway
The repeated numbers mostly trace to real sources, but they are often mixed up. Base-2 and natural-log constants get swapped. A count-theorem exponent gets treated as if it were the density theorem. arXiv and journal versions disagree. Statements that were "current" in one year get repeated after they went stale. The upper-bound exponent for k = 3 has moved five times since February 2023 (β>0 → 1/11 → 1/12 → 1/9 → 5/41 announced → 1/6, the last a preprint). After 78 years, the constant in Behrend's lower bound moved in 2024.

### Cited Findings

**1a. Behrend's constant and its lower-order factor**
- [PROVEN] Behrend's bound in base-2 form is r₃(N) ≥ N·2^{−(2√2+o(1))√L}, and Behrend's own lower-order factor is (log₂N)^{−1/4}. In full: r₃(N) ≥ Ω(N·2^{−2√2√L}·L^{−1/4}). — [EHPS 2024, §1, arXiv:2406.12290](https://arxiv.org/abs/2406.12290); the same form appears in [Elkin's abstract, arXiv:0801.4310](https://arxiv.org/abs/0801.4310).
- [PROVEN, arithmetic] The base-2 constant 2√2 ≈ 2.8284 equals the natural-log constant 2√(2 ln 2) ≈ 2.3548, because 2^{−a√L} = exp(−a√(ln2)·√(ln N)). Writing "exp(−2√2√(log N))" with natural logs gives a weaker, wrong constant. My own computation from the EHPS/Elkin formulas.
- [PROVEN] Kelley–Meka's own paper describes Behrend loosely: "for infinitely many values N there are indeed subsets A⊆[N] of density roughly δ≈2^{−log(N)^{1/2}}". Behrend's construction works for every large N, and the paraphrase drops the constant 2√2. — [arXiv:2302.05537v6 HTML, §1](https://arxiv.org/html/2302.05537v6).
- [PROVEN] Bloom–Sisask 2020 state Behrend only as r(N) ≫ exp(−O((log N)^{1/2})), i.e. as density. — [arXiv:2007.03528v2](https://arxiv.org/html/2007.03528v2).

**1b. Size of Elkin's improvement**
- [PROVEN] Elkin's abstract says his construction "improves the result of Behrend by a factor of Θ(√log n)". It gives |S| = Ω(n·log^{1/4} n / 2^{2√2√(log₂n)}), so the lower-order factor changes from L^{−1/4} to L^{+1/4}. The exponent constant is unchanged. — [arXiv:0801.4310 (28 Jan 2008)](https://arxiv.org/abs/0801.4310).
- [PROVEN] Green and Wolf gave a short proof of Elkin's bound: [arXiv:0810.0732 (5 Oct 2008)](https://arxiv.org/abs/0810.0732), "submitted to volume in honour of Mel Nathanson". It was printed in *Additive Number Theory* (Springer, 2010), pp. 141–144 — [reference list of arXiv:2309.02353](https://arxiv.org/html/2309.02353v1).
- [PROVEN] O'Bryant's explicit form, using log = log₂ and n = ⌈log k⌉:
  - r₃(N) > N(√360/(eπ^{3/2}) − ε)(2 log N)^{1/4}·4^{−√(2 log N)}
  - r_k(N) > C N 2^{−n2^{(n−1)/2}(log N)^{1/n} + (1/(2n)) log log N}
  - Source: [arXiv:0811.3057; Electron. J. Combin. 18 (2011) P59](https://arxiv.org/abs/0811.3057).
- Inconsistent dating of Elkin [PROVEN]: O'Bryant's abstract says "2008"; Kelley–Meka cite "[Elk10]"; EHPS write "In 2010, Elkin [13]"; Wikipedia cites Israel J. Math. 184 (2011) 93–128 ([Salem–Spencer set](https://en.wikipedia.org/wiki/Salem%E2%80%93Spencer_set), [Szemerédi's theorem](https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem) raw wikitext). The same result therefore appears as 2008, 2010 or 2011.

**1c. The 2024 break of Behrend's constant (missing from most narratives)**
- [PROVEN] Elsholtz–Hunter–Proske–Sauermann prove r₃(N) ≥ N·2^{−(C+o(1))√L} with C = 2√(log₂(24/7)) ≈ 2.667. They call this "the first improvement upon a classical construction of Behrend from 1946 beyond lower-order factors (in particular, it is the first quasipolynomial improvement)". They also prove r₃(F_pⁿ) ≥ (cp)ⁿ with c > 1/2. — [arXiv:2406.12290 (18 Jun 2024), which "replaces the two manuscripts arXiv:2401.12802 and arXiv:2401.16106"](https://arxiv.org/abs/2406.12290).
- [PROVEN, arithmetic] In natural logs the constant is 2√(ln(24/7)) ≈ 2.2200, against Behrend's 2.3548; the ratio is ≈ 0.9428. My computation.
- [PROVEN] EHPS say their idea is "motivated by studying three-term progression free sets in F_pⁿ". The record-holding construction is therefore no longer Behrend's sphere. — [EHPS §1](https://arxiv.org/html/2406.12290v1).
- Zach Hunter, an EHPS co-author, is thanked on the #142 page, yet the page never mentions EHPS — [erdosproblems.com/142](https://www.erdosproblems.com/142).

**1d. The k=3 upper-bound exponent saga (1/12 vs 1/11 vs 1/9 vs 5/41 vs 1/7 vs 1/6)**
- Kelley–Meka: [arXiv:2302.05537](https://arxiv.org/abs/2302.05537), v1 10 Feb 2023 through v6 28 Oct 2024; published in FOCS 2023, pp. 933–973, DOI 10.1109/FOCS57990.2023.00059 (as cited on Wikipedia).
  - [PROVEN] Their abstract and Theorem 1.1 give no number: "for some absolute constant exponent β>0", with density at most 2^{−Ω(log(N)^β)}. Their Theorem 1.2 does carry a number: density ≥ 2^{−d} forces ≥ 2^{−O(d^{12})}N² progressions, which corresponds to β = 1/12 ([HTML v6](https://arxiv.org/html/2302.05537v6)). "Kelley–Meka's 1/12" is therefore read off a counting theorem rather than stated in their headline theorem.
- Bloom–Sisask's exposition, arXiv:2302.07211:
  - [PROVEN] v1 (14 Feb 2023) and v2 (1 Apr 2025) abstracts state |A| ≤ exp(−c(log N)^{1/11})N "result of Kelley and Meka" ([v1](https://arxiv.org/abs/2302.07211v1), [v2](https://arxiv.org/abs/2302.07211v2)).
  - [PROVEN] v3 (13 May 2025) says 1/12, and so does the published version, Ess. Number Theory 2 (2023) 15–44, DOI 10.2140/ent.2023.2.15 ([v3](https://arxiv.org/abs/2302.07211v3); [MSP page](https://msp.org/ent/2023/2-1/p02.xhtml)).
  - [UNVERIFIED] Nothing in the arXiv comments explains the change; the v3 comment is just "25 pages". Anyone citing the arXiv version between 2023 and May 2025 got 1/11.
- [PROVEN] The v3 text of 2302.07211 contains four predictions: 1/12 "can be replaced by 1/9 with a relatively clean argument"; "a further tedious lengthy technical optimisation allows for an exponent of 5/41"; "We believe that an exponent of 1/7 ... is the natural limit of these methods". It also says the F_qⁿ exponent improves from 1/9 to 1/7. — [arXiv HTML v3](https://arxiv.org/html/2302.07211v3).
- [PROVEN] Bloom–Sisask, arXiv:2309.02353 (5 Sep 2023; v1 only, no journal reference): |A| ≤ exp(−c(log N)^{1/9})N. The 5/41 improvement is mentioned only "see the remarks after the proof of Lemma 6". In F_qⁿ the bound is |A| ≪ q^{n−cn^{1/7}}. — [arXiv:2309.02353](https://arxiv.org/abs/2309.02353).
- Raghavan, arXiv:2603.27045 (UCLA; v1 27 Mar 2026, v2 1 May 2026, v3 15 May 2026; comment "Revised to fix a couple of typos"):
  - [PROVEN] The abstract (all versions) says |A| ≤ exp(−c log(N)^{1/6}·loglog(N)^{−1})N.
  - [PROVEN] Theorem 1.4 in v3 says exp(−log(N)^{1/6−o(1)})N, "more specifically" exp(−Ω(log(N)^{1/6}·loglog(N)^{−1/6}))N. Theorem 1.4 in v1 was stated for A ⊆ Z/NZ with N odd, with loglog(N)^{−1}. The abstract never caught up with the stronger v3 theorem.
  - Sources: [abs](https://arxiv.org/abs/2603.27045), [HTML v3](https://arxiv.org/html/2603.27045v3), [HTML v1](https://arxiv.org/html/2603.27045v1).
- [PROVEN, statement] Raghavan's 1/6 is larger than the 1/7 that Bloom–Sisask in 2023 called "the natural limit of these methods". His method is "an iterated variant of the sifting argument of Kelley and Meka, as well as an improved bootstrapping argument for Croot–Sisask almost-periodicity due to Bloom and Sisask". [UNVERIFIED] The result is not refereed.
- [PROVEN] Raghavan himself says it is "not clear whether a bound ... of size exp(−log(N)^{1/2−o(1)}), nearly matching Behrend's example, could possibly be proved using a density increment involving Bohr sets", and that this "would also need ... a loss of one logarithm between the F_qⁿ and Z/NZ cases" — [HTML v3](https://arxiv.org/html/2603.27045v3).

**1e. Bloom–Sisask 2020 and the "logarithmic barrier"**
- [PROVEN] Bloom–Sisask 2020: r₃(N) ≪ N/(log N)^{1+c} for some absolute c > 0, "the first non-trivial case of a conjecture of Erdős on arithmetic progressions". arXiv:2007.03528, v1 7 Jul 2020, v2 1 Sep 2021; the arXiv metadata shows no journal reference. — [arXiv:2007.03528](https://arxiv.org/abs/2007.03528).
- [PROVEN] I found no explicit value of c in the v2 text (searched "456", "explicit", "c = "). Wikipedia says the constant "has not been explicitly computed" ([Salem–Spencer set](https://en.wikipedia.org/wiki/Salem%E2%80%93Spencer_set)). Any specific numeric c attributed to BS 2020 should be treated as [UNVERIFIED].
- [PROVEN] Same paper, Conjecture 13.1: r(N) ≪ exp(−O((log N)^c)). The authors add: "We believe that the lower bound in (25) is much closer to the truth", and "whether c=1/2 is permissible is much more uncertain". — [arXiv:2007.03528v2 HTML](https://arxiv.org/html/2007.03528v2).

**1f. k ≥ 4 forms (Gowers, Green–Tao, Leng–Sah–Sawhney, OpenAI 2026)**
- [PROVEN] Green–Tao: r₄(N) ≪ N(log N)^{−c}, "which appears to be the limit of our methods". Their abstract gives the history: Gowers 1998 had r₄ ≪ N(log log N)^{−c}, and Green–Tao 2005 had N e^{−c√(log log N)}. — [arXiv:1705.01703; Mathematika 63 (2017) 944–1040](https://arxiv.org/abs/1705.01703).
- [PROVEN] Leng–Sah–Sawhney: "for k≥5, there exists c_k>0 such that r_k(N) ≪ N exp(−(log log N)^{c_k})". Proved via "quasipolynomial bounds on the inverse theorem for the Gowers U^k-norm" and "the density increment strategy of Heath-Brown and Szemerédi as reformulated by Green and Tao". — [arXiv:2402.17995 (28 Feb 2024)](https://arxiv.org/abs/2402.17995).
- [PROVEN] Gowers 2001: r_k(N) ≤ N/(log log N)^{2^{−2^{k+9}}}, as quoted in [Szemerédi's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem).
- OpenAI, family 159, "Quasipolynomial Bounds for Arithmetic Progressions" (author "OpenAI", dated 23 Sep 2026, public 6 Oct 2026):
  - [PROVEN, claim exists] Theorem 1.1: for each k ≥ 3 there are C_k, c_k, ε_k > 0 with r_k(N) ≤ C_kN·exp(−c_k(log N)^{ε_k}) for all N ≥ 2. The paper adds that "the exponent is not optimized" and "no improvement of the three-term exponent is claimed". — [intro TeX](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex).
  - [UNVERIFIED] Whether Theorem 1.1 is correct.
- [PROVEN] What the Lean actually proves. QuantitativeDensityBound k: ∃ C, c, η > 0 such that ∀ N ≥ 3, extremalNumber k N ≤ C·N·exp(−c·(log log N)^{1+η}), for every k ≥ 3. ReciprocalProgressionTheorem is Erdős #3. — [Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean), [Conclusions.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean).
  - OpenAI's own docs say only the reciprocal-sum statement is the comparator-checked result: "The paper's quantitative upper bound ... is outside this statement" — [lean/docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md).
  - The comparator challenge file contains only the #3 statement, ending in `sorry`; its JSON names the solution module OAI.Combinatorics.Progressions.Main and permits the axioms propext, Quot.sound and Classical.choice — [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean), [ErdosReciprocal.json](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.json).
- [UNVERIFIED by me] Third parties report that the comparator accepted the proof: Plectis Atlas ("accepted ... 2472 s; peak memory 14.3 GiB"; one other runner "REFUSED"/no verdict) — [Plectis Atlas family 159](https://wcook04.github.io/plectis-atlas/families/159.html). Erdős Problem a Day reports a kernel replay printing only propext, Classical.choice and Quot.sound for both theorems — [erdosproblemaday #3 entry](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed).

**1g. Priority and arXiv-vs-journal dates**
- [PROVEN] Heath-Brown 1987 (J. London Math. Soc. (2) 35, 385–394) and Szemerédi 1990 (Acta Math. Hungar. 56, 155–158) carry the identical title "Integer sets containing no arithmetic progressions". Different sources list them in different orders: Wikipedia's Roth page says "Szemerédi, Heath-Brown, Bourgain, and Sanders"; LSS and the OpenAI paper say "Heath-Brown and Szemerédi". — [Roth's theorem (Wikipedia)](https://en.wikipedia.org/wiki/Roth%27s_theorem_on_arithmetic_progressions); [arXiv:2402.17995](https://arxiv.org/abs/2402.17995); [OpenAI intro](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex).
- [UNVERIFIED] The individual exponents for Heath-Brown and Szemerédi; I did not check the primary papers.
- [PROVEN] Roth: the Comptes Rendus note is C. R. Acad. Sci. Paris 234 (1952) 388–390, and the full paper is J. London Math. Soc. 28 (1953) 104–109. Wikipedia's Salem–Spencer page and Erdős-conjecture page say 1952; its Roth and Szemerédi pages say 1953 (raw wikitext of the same four pages).
- [PROVEN] Rankin, Proc. Roy. Soc. Edinburgh Sect. A 65: Wikipedia gives the year as 1962, O'Bryant as 1961. — [Szemerédi's theorem](https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem); [O'Bryant abstract](https://arxiv.org/abs/0811.3057).
- [PROVEN] Bourgain variants: 1999, GAFA 9, 968–984; 2008, J. Anal. Math. 104, 155–192, "Roth's theorem on progressions revisited" (Wikipedia citations).
- [PROVEN] The same ENT article is dated two ways on Wikipedia: "2023-02-14" (the arXiv date) on the Erdős-conjecture page and "2023-12-31" on the Salem–Spencer page.

### Inferences
- [HEURISTIC] Two mechanisms explain most of the 1/11 vs 1/12 confusion. One is the arXiv v1/v2 abstract of the exposition that everyone read in 2023. The other is that KM's headline theorem has no number. The "1/9" is real but only exists as a preprint. A reliable 2026 summary should say: "β = 1/12 (KM 2023, via Theorem 1.2; ENT exposition); 1/9 (BS 2023 preprint); 5/41 (announced, never written out); 1/6 up to a loglog factor (Raghavan 2026 preprint)".
- [HEURISTIC] The refereed record and the preprint record have come apart. For k = 3 the best journal-refereed bound is the 1/12 exposition (ENT 2023) or the KM FOCS paper. 1/9 and 1/6 are arXiv-only.
- [HEURISTIC] For k ≥ 4 the layers are:
  - human-refereed: Green–Tao (k=4) and LSS (k≥5; LSS is apparently still a preprint — journal status unverified);
  - Lean-checked but unrefereed: exp(−c(log log N)^{1+η});
  - paper-only: exp(−c(log N)^{ε_k}).
  - Any sentence beginning "the best known bound is" has to say which layer it means.
- [PROVEN implication] The Lean-checked bound exp(−c(log log N)^{1+η}) is o((log N)^{−C}) for every C. If its statement is accepted, it already gives (a) Erdős #3, (b) r_k = o(N/log N), and (c) the Er81 conjecture r_k ≪_C N/(log N)^C, for all k ≥ 3. None of these needs the paper-only quasipolynomial claim.

### Gaps
- Whether KM's arXiv v1 stated d^{11} or d^{12} in Theorem 1.2, which would explain BS v1's 1/11. I could not read KM v1: arXiv has no HTML for it and I had no PDF tooling.
- Why BS changed 1/11 to 1/12. Neither the arXiv comments nor the ENT page say.
- Whether BS 2020 (arXiv:2007.03528), BS 2023 (1/9) and LSS 2024 have been published in journals.
- The exponents in Heath-Brown 1987 and Szemerédi 1990, and whether Szemerédi's work predates Heath-Brown's (the priority question). Not checked.
- No expert refereeing of Raghavan 2026 or OpenAI 2026 was found.

---

## Q2. The #142 page itself: prize handling, relation to #3, "far out of reach", references, 2026 edits

### Takeaway
The page is cautious and mostly correct, but several things on it are imprecise or out of date:
- the "(essentially) o_k(N/log N)" gloss for #3 hides a log-log gap;
- "For the current upper bounds see [3]" sends readers to a page that credits KM for k = 3, missing 1/9 and 1/6, and never states the Lean-checked k ≥ 4 bound;
- no lower bound is mentioned anywhere;
- "$10000" is the site's highest-amount display policy, not a payable commitment;
- "far out of reach" can be quantified, and the quantification is severe.

The site itself changed on 6 Oct 2026. It shows no statuses any more, problem comments and proof claims are frozen, and credit language is avoided.

### Cited Findings
- [PROVEN] Current text: "$10000. Let r_k(N) be the largest possible size of a subset of {1,…,N} that does not contain any non-trivial k-term arithmetic progression. Prove an asymptotic formula for r_k(N)." References: [Er80] Ann. Discrete Math. (1980) 89–115; [Er81] Combinatorica (1981) 25–42; [Er97c] "Some of my favorite problems and results", The mathematics of Paul Erdős I (1997) 47–67; [Va99] the 1999 Budapest booklet "Some of Paul's favorite problems". Last edited 27 Nov 2026. — [erdosproblems.com/142](https://www.erdosproblems.com/142); [LaTeX source](https://www.erdosproblems.com/latex/142).
- [PROVEN] Edit history: until 27 Nov 2026 the page said "The best known upper bounds for r_k(N) are due to Kelley and Meka [KeMe23] for k=3, Green and Tao [GrTa17] for k=4, and Leng, Sah, and Sawhney [LSS24] for k≥5". That sentence omitted BS 1/9 (Sept 2023) and, from March 2026, Raghavan 1/6. On 27 Nov 2026 it was replaced by "For the current upper bounds on r_k(N), see [3]". — [history/142](https://www.erdosproblems.com/history/142).
- [PROVEN] The #3 page now says:
  - "Much better bounds for r₃(N) were subsequently proved by Kelley and Meka" — no BS 1/9, no Raghavan;
  - "Leng, Sah, and Sawhney [LSS24] improved this to r_k(N) ≪ N/exp((log log N)^{c_k})" — without saying k ≥ 5;
  - "In [Er81] Erdős makes the stronger conjecture that r_k(N) ≪_C N/(log N)^C for every C>0 (now known for all k≥3)";
  - "A formalised proof of the original conjecture of Erdős is available here" — the link goes to the comparator challenge file, whose body is `sorry`;
  - "A companion PDF claims a proof of a stronger quantitative bound". The OpenAI paragraphs were added on 16 Oct 2026.
  - Sources: [erdosproblems.com/3](https://www.erdosproblems.com/3); [latex/3](https://www.erdosproblems.com/latex/3); [history/3](https://www.erdosproblems.com/history/3); [ErdosReciprocal.lean](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/ErdosReciprocal.lean).
- [PROVEN] #140 ($500, last edited 20 Dec 2025) still reads "Proved by Kelley and Meka [KeMe23]. In [ErGr80] and [Er81] it is conjectured that this holds for every k-term arithmetic progression." This contradicts #3's "(now known for all k≥3)". — [erdosproblems.com/140](https://www.erdosproblems.com/140).
- [PROVEN] #139 ($1000) is r_k(N) = o(N), "A conjecture of Erdős and Turán. Proved by Szemerédi [Sz75]". It quotes Erdős: "perhaps Schur conjectured r_k(N)=o(N) before Turán and myself". — [erdosproblems.com/139](https://www.erdosproblems.com/139).
- [PROVEN] Prize policy, from the FAQ:
  - "He was not always consistent with the value of the prizes – where there is ambiguity I have chosen to show the highest prize value that Erdős is on record as offering for that problem."
  - "Erdős prizes are now awarded by the Combinatorics Foundation, administered by Steve Butler. Prizes will only be awarded after the publication of a solution in a reputable journal, with accompanying documentation verifying that Erdős offered that amount."
  - Source: [FAQ](https://www.erdosproblems.com/faq).
  - The prizes page lists "$10000: 2 problems; $5000: 1 problems; $1000: 10 problems … total value … 59733 dollars" — [prizes](https://www.erdosproblems.com/prizes).
- [UNVERIFIED, secondary quote] Er97c pp. 50–51 reportedly reads: "I offer $500 for a proof that r₃(n) < n/(log n)^c for every c, and $1000 for any asymptotic formula for r_k(n)". There r_k(n) is defined as the smallest size that forces a k-AP, i.e. the modern r_k(n)+1. — [erdosproblems.ai wiki E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142). I did not see Er97c.
- [PROVEN] Wikipedia records that Erdős offered US$3000 for #3 in a 1976 talk and "In 1996, he raised the prize to US$5000" (citing Soifer 2008, p. 354) — [Erdős conjecture on arithmetic progressions](https://en.wikipedia.org/wiki/Erd%C5%91s_conjecture_on_arithmetic_progressions).
- [PROVEN] Site changes of 6 Oct 2026, from Bloom's guest post: "A hiatus on problem comments and proof claims"; "No problem statuses … The count of currently solved problems and the solved percentage will no longer be shown"; "No credit/ownership language to describe future solutions"; "An emphasis on high-quality expositions". The post's motivation: "The main way that people publicly interact with the site now is to advertise their AI-generated proofs … to record a (increasingly meaningless) priority claim". — [Tao's blog, guest post by T. Bloom, 6 Oct 2026](https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site/).
- [PROVEN] The FAQ still warns: "Do not assume that an 'unsolved' problem is in fact unsolved" — [FAQ](https://www.erdosproblems.com/faq).
- [PROVEN] The only #142 forum comment, from jleng01 at 20:35 on 09 Aug 2026: "Is there a good reason why we should expect an asymptotic at all (and not merely one on a subsequence of N's)?" Commenting is suspended. — [forum/thread/142](https://www.erdosproblems.com/forum/thread/142).

**What #3 exactly requires (correcting the "(essentially)" gloss)**
- [PROVEN, elementary] For fixed k, #3 holds for k if and only if Σ_{m≥0} r_k(2^m)/2^m < ∞.
  - *Sufficiency.* A ∩ [2^m, 2^{m+1}) is a translate of a subset of [2^m], so it has at most r_k(2^m) elements and contributes at most r_k(2^m)/2^m to the reciprocal sum. This is exactly the proof of Corollary 1.2 in the [OpenAI intro](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex), which also says "the qualitative estimate r_k(N)=o(N) does not by itself settle Erdős's question".
  - *Necessity (my derivation).* Put a_m = r_k(2^m)/2^m. Subadditivity r_k(2N) ≤ 2r_k(N) gives a_{m+1} ≤ a_m. If Σ a_m diverges, place shifted extremal sets B_i ⊆ [2^{m_i}, (1+δ)2^{m_i}], with δ ≤ 1/2 and m_{i+1} − m_i = s ≥ 2. A case check on x < y < z shows no 3-AP, and hence no k-AP, can meet two blocks. Because a_m is monotone, Σ_i |B_i|/max B_i still diverges. So the union is a counterexample.
  - [erdosproblemaday](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed) states the same equivalence: "summable over dyadic scales … which N/(log N)^{1+c} gives and N/log N does not".
- [PROVEN, elementary] Summability implies r_k(N) = o(N/log N). Since a_m is nonincreasing and summable, m·a_m → 0. For 2^m ≤ N < 2^{m+1}, r_k(N)/N ≤ 2a_{m+1}.
- [PROVEN, elementary] The converse fails as a logical implication. A growth like N/(log N·log log N) is o(N/log N) but not dyadically summable.
- [PROVEN] Sufficient conditions are N/((log N)(log log N)^{1+ε}) (the #3 page uses exponent 2) or N/(log N)^{1+c}.
- [HEURISTIC, numeric] Partial dyadic sums show why numerics cannot locate this threshold. For N/(log N·log log N), the sum over m < 10⁶ is 4.57 and over m < 10⁷ is 4.80: it diverges, but like log log m. For N/(log N(log log N)²) the figures are 2.40 and 2.42. For N·exp(−(log log N)^{0.9}): 106.9 and 212.2. For N·exp(−(log log N)^{1.1}): 6.44 and 6.48. My computation, calc.py in the scratchpad.

**Quantifying "far out of reach" (k=3)**
- [PROVEN from cited bounds; Raghavan is a preprint]
  - c(ln N)^{1/6}(ln ln N)^{−1/6} ≤ F(N) ≤ (2√(ln(24/7)) + o(1))√(ln N) ≈ 2.22√(ln N).
  - Here F(N) = ln(N/r₃(N)). The upper estimate comes from EHPS, the lower from Raghavan v3 Theorem 1.4 with an unknown c.
- [HEURISTIC] The ratio of the two shapes, √(ln N) over (ln N)^{1/6}(ln ln N)^{−1/6}, ignoring constants, is ≈3.4 at N = 10^{10}, ≈8.1 at 10^{100}, ≈18.6 at 10^{1000} and ≈207 at 10^{10⁶}. My computation.
- [PROVEN, logical] An asymptotic formula r₃ ~ f needs F(N) to additive o(1) accuracy. Order of magnitude (r₃ ≍ f) needs O(1) additive accuracy. Today even the existence of θ = lim ln F(N)/ln ln N is unknown; if it exists, θ ∈ [1/6, 1/2].
  - So an asymptotic formula needs at least three steps: (i) existence and value of θ; (ii) the leading constant; (iii) every lower-order term of F down to o(1). Behrend versus Elkin already differs at the log log level, by a factor √(log N) in r₃.
- [PROVEN from cited bounds] k ≥ 5, refereed layer: (log log N)^{c_k} ≲ F_k(N) ≲ C(log N)^{1/⌈log₂k⌉}, from LSS and Rankin/O'Bryant. The exponent is uncertain even at the level of "log log versus power of log".

### Inferences
- [HEURISTIC] The site's own comment that the $1000 in Er97c "seems odd" assumes an asymptotic formula is "worth more" than #3. Logically the two are independent. A true formula could in principle disprove #3: if r_k ~ N/(log N log log N) then #3 fails for that k. Erdős's amounts look like enthusiasm rather than a consistent difficulty scale (the FAQ admits the inconsistency). Within Er97c itself the reported ordering, $500 for #140 below $1000 for a formula, is internally consistent.
- [HEURISTIC] Which amount would actually be paid, $1000 or $10000, is undetermined. The Combinatorics Foundation requires "documentation verifying that Erdős offered that amount", and both offers are documented. Also unclear: whether a formula for a single k (say k = 3) qualifies. Erdős wrote "r_k(n)".
- [HEURISTIC] The #142 page now relies on #3 for the state of the art, and #3 is (i) silent about lower bounds, (ii) stale for k = 3, (iii) internally layered ("claims" next to "now known"). A reader of #142 alone cannot reconstruct the current window of bounds.
- [PROVEN reading] "Er81, p.4" cannot be a journal page, since the article occupies pp. 25–42. It is presumably a page of an offprint or scan. [UNVERIFIED]
- [PROVEN reading] [Va99] is a posthumous 1999 compilation by "Various", and Er97c appeared in 1997, after Erdős died in September 1996. "Erdős asked in [Va99]" reports Erdős second-hand.

### Gaps
- I did not see the text of Er81 p.4, Er80 p.92 or Er97c pp. 50–51, so the exact quotations ("probably unattackable", "probably enormously difficult", "$10000", "$1000") and the scope of k in each offer are unconfirmed.
- The source of "probably unattackable at present" is not named on the page.
- Whether the Combinatorics Foundation has a written policy for conflicting amounts.
- Which other problem shares the $10000 tier. The prizes page shows only counts in my scrape.

---

## Q3. Hidden assumptions in the problem and in the narrative

### Takeaway
"Prove an asymptotic formula" assumes several things nobody has shown:
- r_k(N) has a regular asymptotic shape at all;
- "formula" has a meaning;
- the shape is the same for every N, not only along a subsequence;
- k = 3 is representative;
- the extremal objects are sphere-like.

Each assumption is undermined by something already in the literature. EHPS beat Behrend with a non-spherical idea. Rankin's exponent jumps with ⌈log₂k⌉. A leading expert's only forum comment questions whether an asymptotic exists.

### Cited Findings
- [PROVEN] Existence is openly questioned: jleng01 (9 Aug 2026), "Is there a good reason why we should expect an asymptotic at all (and not merely one on a subsequence of N's)?" — [forum/thread/142](https://www.erdosproblems.com/forum/thread/142).
- [PROVEN] The "Behrend is the truth" assumption is held with hedges:
  - BS 2020: "We believe that the lower bound … is much closer to the truth … whether c=1/2 is permissible is much more uncertain" ([arXiv:2007.03528v2](https://arxiv.org/html/2007.03528v2));
  - BS v3: the KM bound is "tantalisingly close to the best possible" ([arXiv:2302.07211v3](https://arxiv.org/html/2302.07211v3));
  - Quanta: "Mathematicians began to think that Behrend might not have been far from the true answer, Bloom said" ([Quanta, 21 Mar 2023](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321/));
  - EHPS proved "the classical bound (1.2) is not tight" in its constant ([arXiv:2406.12290](https://arxiv.org/abs/2406.12290)).
- [PROVEN] The sphere-shape assumption is broken at the constant level. EHPS's construction is "motivated by studying three-term progression free sets in F_pⁿ". Wikipedia notes that Elkin used "the convex hull of points inside a sphere, rather than the set of points on a sphere". — [EHPS](https://arxiv.org/html/2406.12290v1); [Salem–Spencer set](https://en.wikipedia.org/wiki/Salem%E2%80%93Spencer_set).
- [PROVEN] The "k = 3 is like larger k" assumption: the lower-bound exponent is 1/n with n = ⌈log₂k⌉ (O'Bryant; Rankin). It is 1/2 for k = 3, 4; 1/3 for k = 5–8; 1/4 for k = 9–16. — [O'Bryant](https://arxiv.org/abs/0811.3057).
- [PROVEN, implication] Any bound of the form r_k(N) ≤ CN·exp(−c(log N)^ε) must have ε ≤ 1/⌈log₂k⌉, by Rankin. The OpenAI paper never says this about its ε_k ([intro TeX](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)).
- [PROVEN] Method limits keep being predicted and passed:
  - GT 2017: polylog "appears to be the limit of our methods" ([arXiv:1705.01703](https://arxiv.org/abs/1705.01703)), passed by the Lean-checked loglog^{1+η} bound if that is accepted;
  - BS 2023: 1/7 "natural limit of these methods", passed by Raghavan's 1/6 (preprint).
- [PROVEN] The formal statement does not encode "formula". formal-conjectures uses `def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry` together with `(fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k`. Defining the answer as r itself makes the theorem true by reflexivity. The docstring reads "That is, find f_k with r_k(N)/f_k(N) → 1". — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean).

### Inferences
- [HEURISTIC] First hidden fork: "asymptotic formula" can mean r ~ f with f elementary, or only ln(N/r) ~ g. The second is a much weaker kind of formula. Popular accounts slip between the two; a "formula" like N·exp(−(c+o(1))√(ln N)) does not determine r up to 1+o(1).
- [HEURISTIC, derived] On r_k/r_{k+1} → 0, which [Er80] says was unknown and still is: k = 3 is the worst test case, because r₃ and r₄ share Rankin exponent 1/2. Compare k = 4 with k = 5. A bound r₄ ≤ N·exp(−c(log N)^{ε₄}) with ε₄ > 1/3 would give r₄/r₅ → 0 against Rankin's r₅ ≥ N·exp(−C(log N)^{1/3}). In general, k = 2^m against 2^m + 1 is the natural first target. [PROVEN as a conditional implication; HEURISTIC as strategy.]
- [PROVEN, derived] For k = 4, O'Bryant's bound (n = 2) has Behrend's main term 2√2. By monotonicity r₄ ≥ r₃, the best known lower bound for r₄ is now EHPS's 3-AP-free construction with constant ≈2.667. As far as constructions go, allowing 3-APs has never been exploited at the leading-constant level for k = 4. [UNVERIFIED] Unless some 2024–26 work improved r₄ lower bounds directly; I found none.
- [SPECULATION] If the extremal sets come from a "phase diagram" of competing constructions (spherical, F_pⁿ-type, product mixtures), r₃(N) may switch construction type along sparse sets of N. That is exactly the "asymptotic only on a subsequence" scenario jleng01 raises.
- [HEURISTIC] One assumption in the narrative is not hidden but has never been tested: that upper bounds are the hard side. Since 2024 both sides have moved (EHPS on the lower side, Raghavan on the upper). Neither has moved the other's exponent.

### Gaps
- No primary source establishes or refutes regular variation of r₃(N)/N, or the existence of θ.
- No literature check was made for Rankin-type improvements for k ≥ 4 after O'Bryant 2011, or for whether EHPS ideas extend to k ≥ 4.
- No source was found defining what would count as a "formula" (closed form, special function, variational expression) for prize purposes.

---

## Q4. Errors in popular, secondary and AI-generated sources

### Takeaway
I found concrete errors in each source type:
- Wikipedia: misquoted formula bases, a misframed "conjecture", a wrong journal, stale "current best" claims, no mention of EHPS 2024;
- Quanta: correct but misleading finite-N illustrations;
- blogs: naming conflations;
- AI-built tracker and wiki sites: false "largest prize" claims, wrong k = 4 records, misuse of "refereed", stale statuses;
- OpenAI's own release documents: a "Lean" link placed beside the claim the Lean does not prove, and a survey that adds "0<c_k<1" and omits all k ≥ 4 lower bounds.

### Cited Findings

**Wikipedia (raw wikitext fetched 2026-11-29/30)**
- [PROVEN] *Szemerédi's theorem* gives "the best known general bounds" as C N exp(−n2^{(n−1)/2}(log N)^{1/n} + (1/(2n)) log log N) ≤ r_k(N) ≤ N/(log log N)^{2^{−2^{k+9}}} with n = ⌈log k⌉.
  - O'Bryant's original uses log = log₂ and the base 2^{…}, not exp ([arXiv:0811.3057](https://arxiv.org/abs/0811.3057)). Wikipedia's formula therefore understates O'Bryant's lower bound, or, read with natural logs, carries the wrong constant 2.828 instead of 2.355.
  - The page later mentions LSS, yet still calls Gowers' bound the best general bound — an internal inconsistency.
  - Source: [Szemerédi's theorem](https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem).
- [PROVEN] The same page states "The current best bounds are N 2^{−√(8 log N)} ≤ r₃(N) ≤ N e^{−c(log N)^{1/9}} … due to O'Bryant, and Bloom and Sisask". This is stale on both sides: EHPS 2024 for the lower bound, Raghavan 2026 (preprint) for the upper. The log base is unstated; it must be log₂ for the formula to be Behrend's. — [Szemerédi's theorem](https://en.wikipedia.org/wiki/Szemer%C3%A9di%27s_theorem).
- [PROVEN] *Erdős conjecture on APs* says BS "improved the exponent of the Kelly–Meka bound to β=1/9 and conjectured that β=5/41". *Salem–Spencer set* says "(and conjectured β=5/41)". Both misframe BS, who say a "tedious lengthy technical optimisation allows for" 5/41 — a claimed but unwritten proof, not a conjecture. Both misspell "Kelly". The *Roth* page has it right: "stated (without proof) that their techniques can be used to show … 5/41". — [Erdős conjecture on APs](https://en.wikipedia.org/wiki/Erd%C5%91s_conjecture_on_arithmetic_progressions); [Salem–Spencer set](https://en.wikipedia.org/wiki/Salem%E2%80%93Spencer_set); [Roth's theorem](https://en.wikipedia.org/wiki/Roth%27s_theorem_on_arithmetic_progressions); [arXiv:2302.07211v3](https://arxiv.org/html/2302.07211v3).
- [PROVEN] *Roth's theorem* reports Raghavan's bound as exp(−c log(N)^{1/6}·loglog(N)^{−1/6})N. That matches v3's Theorem 1.4 but not the arXiv abstract (loglog^{−1}), and dates the preprint 2026-05-15 (v3) instead of 2026-03-27. The page also keeps the stale phrase "The current (July 2020) best bound is due to Bloom and Sisask". — [Roth's theorem](https://en.wikipedia.org/wiki/Roth%27s_theorem_on_arithmetic_progressions).
- [PROVEN] *Roth's theorem* cites Sanders, "On certain other sets of integers", as "Annals of Mathematics, volume 185, 2012, pp. 53–82" with a DOI beginning 10.1007/s11854. That DOI prefix belongs to J. Anal. Math., the same prefix the page uses for Bourgain 2008 in J. Anal. Math. The journal and volume are wrong. [UNVERIFIED] The correct citation is believed to be J. Anal. Math. 116 (2012); I did not confirm the volume.
- [PROVEN] None of the four pages contains "Elsholtz" or "24/7", so the first improvement of Behrend's constant in 78 years is absent from Wikipedia's AP articles. Only the *Roth* page mentions Raghavan, and only the *Erdős conjecture* page mentions OpenAI (citing Gasarch). I searched the raw wikitext of all four pages.
- [PROVEN, contested] *Salem–Spencer set* says Salem–Spencer's bound "disproved a conjecture of Paul Erdős and Pál Turán that the size of such a set could be at most n^{1−δ}". Elsewhere the 1936 conjecture is attributed to Szekeres: OEIS A003278 is "Szekeres's sequence" ([OEIS A003002 crossrefs](https://oeis.org/A003002)), and the AI write-up on erdosproblemaday says "Szekeres's 1936 conjectured formula". Elkin's abstract credits Erdős–Turán with the n^{log₃2} construction ([arXiv:0801.4310](https://arxiv.org/abs/0801.4310)).
- [PROVEN] *Erdős conjecture on APs* opens: "often referred to as the Erdős–Turán conjecture". It notes the clash with the additive-bases conjecture, but the alias propagates. Gasarch, for example, calls #3 "The Erdős-Turán Conjecture" ([Gasarch, 11 Oct 2026](https://blog.computationalcomplexity.org/2026/10/conjecture-that-i-thought-would-not-be.html)). Turán co-authored the 1936 density question, not the reciprocal-sum question. The 1976 talk in which Erdős offered $3000 was dedicated to Turán's memory (per Wikipedia).

**Quanta**
- [PROVEN] Quanta (Leila Sloman, 21 Mar 2023): "When N is 100,000, Behrend's set contains just 171 elements. When N is 1 million, his set has 586 numbers — less than 0.06%" and "Behrend had shown that 0.06% … could fit". — [Quanta](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321/).
- [PROVEN, my computation] The 1936-era ternary set {1 + n : n has base-3 digits in {0,1}} is AP-free and has 2048 elements in [1, 10⁵] and 8192 in [1, 10⁶] (0.82%), i.e. 12–14 times Quanta's "Behrend" figures.
- [HEURISTIC, my computation] Behrend's main term N·2^{−2√2√L} is ≈34 at 10⁵ and ≈158 at 10⁶; with Elkin's factor L^{1/4}, ≈68 and ≈334. Quanta's numbers must come from a specific parameter choice I could not reproduce. Ignoring o(1) terms, Behrend's main term overtakes N^{log₃2} only around N ≈ 10^{17.7}, and EHPS's around 10^{15.7}. The asymptotic champion is the wrong construction at every N anyone can compute.
- [PROVEN] A reader comment under the article makes the finite-versus-asymptotic point ("past a certain point constructions based on Behrend's work are the best that can be done") — same Quanta page.

**Blogs and commentary**
- [PROVEN] Gasarch (11 Oct 2026): "OpenAI proved the entire conjecture … Lean-formalized … But it has been proven and Lean-formalized". This is defensible for the qualitative statement. Bloom's stance is "claims". Gasarch also observes that OpenAI's companion van der Waerden paper "misquotes the prior result as W(k,r)≥βr^k" instead of βr^{k−1} — evidence that AI-written manuscripts misquote literature. He cites Peter Woit's "Slopocalypse" post ("Lean-formalized does not necessarily mean that a proof is correct") and arXiv:2610.08144 as a "skeptical-of-Lean viewpoint". — [Gasarch](https://blog.computationalcomplexity.org/2026/10/conjecture-that-i-thought-would-not-be.html).
- [PROVEN, secondary] Bloom on 8 Oct 2026, as reported by others: 372 claims, 25 relevant to Erdős problems, 21 of those 25 formalized in Lean, 1,347 pages of PDF. He had not checked them; they "should be read as claims"; there were plagiarism accusations. On family 159, the Lean "appears to prove the weaker bound exp(−(log log N)^{1+c_k})N". — [FourWeekMBA](https://fourweekmba.com/ai-tao-math-now-hides-its-problems-after-openais-372-proofs); [Vllasa](https://qendrimvllasa.com/en/blog/wer-liest-das-noch); [erdosproblemaday #3 entry](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed); [postcutoff](https://postcutoff.com/e/2026-10-06-openai-erdos-arithmetic-progressions-conjecture-claim). I did not read Bloom's post directly.

**AI-built secondary sites (the concrete "AI-generated material" in this scope)**
- erdosproblemaday.com, which states it is "Built and kept by Patrick White with Claude (Anthropic)":
  - [PROVEN error] Its #3 entry says "$5000, the largest prize on the site". The prizes page lists two $10000 problems, #142 among them ([erdosproblemaday #3](https://erdosproblemaday.com/day/3-openai-reciprocal-sum-conjecture-refereed); [prizes](https://www.erdosproblems.com/prizes)). The same site calls #142 "Erdős's largest bounty ($10,000)" ([#142 write-up](https://erdosproblemaday.com/day/142-white-whale)), contradicting itself.
  - [PROVEN error] "for every k ≥ 4 the record before this release was Leng, Sah and Sawhney (2024) … with c_k<1". For k = 4 the record was Green–Tao's N(log N)^{−c}, and LSS covers only k ≥ 5 ([arXiv:2402.17995](https://arxiv.org/abs/2402.17995); [arXiv:1705.01703](https://arxiv.org/abs/1705.01703)). The "c_k<1" is not in LSS's statement; it appears in OpenAI's intro.
  - [PROVEN misuse] The #3 entry is titled "OpenAI's reciprocal-sum proof refereed". Its "refereeing" is an internal adversarial reading ("seven hostile seats"), not peer review.
  - [PROVEN] The #142 "white whale" page treats "Four models, zero cross-talk, identical literature map" as verification. Models with overlapping training and search are not independent witnesses. It also says one model "proved directly that … Fekete's subadditivity lemma is provably useless at the actual scale √(log N)". Fekete simply does not apply to F(N)/√(log N); "provably useless" overstates. The page does correctly report EHPS (2.828 → ≈2.667) and Raghavan (1/6). — [erdosproblemaday #142](https://erdosproblemaday.com/day/142-white-whale).
- erdosproblems.ai (Plasma AI):
  - [PROVEN stale] It says "Status. Open. The erdosproblems.com label was OPEN (page last edited 4 April 2026)". That is stale after the 6 Oct 2026 status removal and the 27 Nov edit.
  - [PROVEN incomplete] It says the OpenAI paper bound "would also give r_k(N) = o(N/log N)" without noting that #3 itself, Lean-checked, already implies it (Q2 derivation).
  - Source: [E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142).
- OpenAI's own release documents:
  - [PROVEN] The catalogue entry for family 159 lists the quantitative bound C_kN·exp[−c_k(log N)^{ε_k}] and then a "([Lean](lean/docs/159.md))" link. The linked doc says that bound is "outside this statement". — [CONTENTS.md](https://github.com/openai/math/blob/main/CONTENTS.md); [docs/159.md](https://github.com/openai/math/blob/main/lean/docs/159.md).
  - [PROVEN] erdosproblemaday reports that formalization.yaml ("papers with a formalized main result") does not list 159. That is consistent with the docs and inconsistent with the catalogue's link placement.
  - [PROVEN] The release README states "Some of the unformalized results could have issues". history.md records the withdrawal of three manuscripts on 7 Oct 2026 after "a sign error invalidates a stabilization-trace cancellation argument". — [README](https://github.com/openai/math/blob/main/README.md); [history.md](https://github.com/openai/math/blob/main/history.md).
- The OpenAI paper's introduction, an AI-written survey ([00-introduction.tex](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex)):
  - [PROVEN] It is accurate on KM (1/12), BS (1/9) and Raghavan (1/6−o(1)).
  - [PROVEN] It adds "0<c_k<1" to the LSS bound, which LSS do not state.
  - [PROVEN] Its only lower bound is "Behrend's construction already gives r₃(N) ≥ N exp(−C√log N)". It omits Elkin, EHPS, Rankin and O'Bryant, so the cap ε_k ≤ 1/⌈log₂k⌉ on its own ε_k goes unmentioned.
  - [CONSENSUS] It says Erdős–Turán 1936 "explicitly conjectured that r₃(N)=o(N)"; not checked against the 1936 paper.
- formal-conjectures (Google DeepMind):
  - [PROVEN] 3.lean says "Yes. This was proved by an internal OpenAI model in September 2026", tagged "research solved" (credit language the site no longer uses) ([3.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean)).
  - [PROVEN] 142.lean's `erdos_142.variants.lower` (r_k = o(N/log N), k > 1) is still tagged "research open". It follows for k = 3 from BS 2020, and for all k from the Lean-checked results and from 3.lean's own "solved" #3. The variant formalizes the site's paraphrase "(essentially) o_k(N/log N)", not anything Erdős posed under #142, and is oddly named "lower" for an upper bound. The erdosproblems.ai page also notes that the site attaches this statement to #3. — [142.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean); [E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142).

**OEIS**
- [PROVEN] A003002's FORMULA section contains only "Sanders proves that a(n) << n*(log log n)^5/log n" (2016) and "Bloom & Sisask prove that a(n) << n/(log n)^c for some c > 1" (2022). There is no KM, BS 1/9, Raghavan, or any lower bound; KM appears only under LINKS. The b-file runs to n = 211. CROSSREFS calls A104406 (the ternary construction) "the classical lower bound". The LINKS include a 2026 arXiv paper by M. Ergezer (arXiv:2606.04016, cs.LO) on r₃ computation. — [OEIS A003002](https://oeis.org/A003002).
- [UNVERIFIED] The Sanders (log log n)^5 exponent; I did not check Sanders 2011's theorem.

### Inferences
- [HEURISTIC] The common failure mode is temporal, not mathematical. Statements that were correct when written ("current best … 1/9", "best general bounds … Gowers", "label OPEN", "record for k≥4 was LSS") get copied after they go stale. AI-built sites amplify this by re-deriving "state of the art" from each other and from Wikipedia. The white-whale page admits Raghavan was "originally confirmed only indirectly, via Wikipedia".
- [HEURISTIC] The second failure mode is unit and base drift: log₂ versus ln, 2^x versus e^x, density versus counting theorem.
- [HEURISTIC] The third is category drift: "claimed" becomes "Lean-formalized" becomes "proved". "Lean-formalized qualitative corollary" turns into "proved quasipolynomial Szemerédi".

### Gaps
- I did not test live LLM outputs. Apart from the AI-built pages above, "typical LLM statements" are not documented here with transcripts.
- Quanta's 2020 article on BS and any 2024–25 Quanta coverage of LSS or EHPS were not read.
- MathOverflow threads and Gil Kalai's posts were not read (see Leads).
- Bloom's 8 Oct 2026 post was read only through secondary quotations.

---

## Q5. Contested or subtle points: Z_N vs [N]; "non-trivial"; effective vs explicit constants; "order of magnitude"; formal conventions

### Takeaway
Several choices are invisible at the level of the leading exponent but decisive for an asymptotic formula:
- the model ([N] vs Z_N);
- the meaning of "non-trivial" in edge cases;
- whether constants are explicit;
- what "order of magnitude" means.

Most of these choices currently go unstated.

### Cited Findings
- [PROVEN, elementary] Model sensitivity, r₃([N]) ≤ r₃(Z_{2N}) ≤ r₃([2N]) ≤ 2r₃([N]).
  - First inequality: if x+z ≡ 2y mod M with x, y, z ∈ [1,N] and M ≥ 2N−1, then x+z = 2y, so an AP-free subset of [N] stays AP-free in Z_M.
  - Second: a mod-M AP-free set is integer-AP-free.
  - Third: subadditivity.
  - Consequence: the two models can differ asymptotically by a bounded factor. [HEURISTIC] If r₃ is regularly varying, r₃(Z_M)/r₃([M]) lies in [1/2+o(1), 1]. So "the asymptotic formula" depends on the model, while Θ and exponent statements do not.
- [PROVEN] Raghavan v1 stated his theorem for A ⊆ Z/NZ with N odd; v3 states it for {1,…,N} — [v1](https://arxiv.org/html/2603.27045v1), [v3](https://arxiv.org/html/2603.27045v3). With N even, d = N/2 turns 3-APs into degenerate patterns.
- [PROVEN] "Non-trivial" is defined in several ways:
  - EHPS: "distinct x,y,z with x+z=2y" ([arXiv:2406.12290](https://arxiv.org/html/2406.12290v1));
  - OpenAI paper: "nonconstant … d>0" ([intro](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex));
  - OpenAI Lean: HasAP A k := ∃ a d, 0<d ∧ ∀ i<k, a+i·d ∈ A ([Model.lean](https://github.com/openai/math/blob/main/lean/OAI/Combinatorics/Progressions/Model.lean));
  - formal-conjectures: an AP of length l is a *set* of cardinality l of the form {a+n·d : n<l}, and IsAPOfLengthFree s l := ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1. Theorems `maxCard_zero : maxCard 0 N = N` and `maxCard_one : maxCard 1 N = N` ([AP/Basic.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean)).
  - For k ≥ 3 all four agree. For k ≤ 1 they disagree: formal-conjectures gives r₀ = r₁ = N, while OpenAI's extremalNumber gives r₀ = r₁ = 0 (k = 0 has no AP-free sets; k = 1 means A = ∅). This matters because `erdos_142 (k : ℕ)` has no k ≥ 3 hypothesis, so the formal problem contains the trivial "formulas" r₀ = r₁ = N and r₂ = 1.
- Effective versus explicit constants:
  - [PROVEN] Gowers's c_k = 2^{−2^{k+9}} is explicit (Wikipedia). EHPS's C and O'Bryant's √360/(eπ^{3/2}) are explicit.
  - [PROVEN] KM's c, BS's c (1/9), Raghavan's c, GT's c, LSS's c_k and OpenAI's C_k, c_k, ε_k are not given. OpenAI says "the exponent is not optimized".
  - [PROVEN] The OpenAI Lean proves ∃ C c η classically (permitted axioms include Classical.choice). A kernel check therefore yields no numeric constants unless someone extracts them.
  - [HEURISTIC] Any claim to evaluate a modern upper bound at a concrete N, such as "at N = 10^{100} r₃ < …", is fabricated unless the author computed the constants.
- [PROVEN, logical] "Order of magnitude" in Erdős's sense (r ≍ f) needs the deficiency F(N) to within O(1). Since even the exponent θ is unknown (θ ∈ [1/6, 1/2] if it exists, for k = 3), "order of magnitude" is not the "much more reasonable" problem the site suggests in any near-term sense. It sits two levels beyond the current state: (θ, then leading constant, then O(1)). The weaker reading, "order of magnitude of log(N/r)", would mean determining θ and the constant up to a bounded factor, which is itself open.
- [PROVEN] Off-by-one convention: Er97c's r_k(n) reportedly means "smallest size forcing a k-AP" (modern r_k+1) ([erdosproblems.ai E0142](https://erdosproblems.ai/wiki/problems/additive_combinatorics/E0142); UNVERIFIED primary). This is harmless asymptotically, but it is a definitional mismatch between the site and its source.

### Inferences
- [HEURISTIC] A serious statement of #142 should fix: the model ([N]); k ≥ 3; non-triviality (d ≥ 1); the target (r ~ f with f "explicit" in a specified function class, or ln(N/r) ~ g). Neither the site nor any formalization does.
- [HEURISTIC] The Lean ecosystem now contains two different "r_k" functions with different edge-case values. A future proof transported between libraries could silently prove different statements for k ≤ 1. That is harmless for #142's real content and a trap for automated claim-matching.

### Gaps
- No source discusses asymptotic formulas in Z_N versus [N] for r₃, or regular variation.
- I did not check whether formal-conjectures' maxCard (an sSup over a set of naturals) behaves as intended at N = 0 or for degenerate k beyond the two theorems shown.

---

## Gaps, holes and blindspots
- KM arXiv v1 text was not inspected, so whether the "1/11" in BS v1 mirrored a d^{11} in KM v1 is unresolved.
- The cause of BS's 1/11 → 1/12 change is undocumented: no erratum and no arXiv comment.
- Journal status is unknown for BS 2020 (2007.03528), BS 2023 (2309.02353), LSS 2024 (2402.17995) and EHPS 2024 (2406.12290).
- Raghavan 2026 is unrefereed, and its abstract and main theorem disagree (loglog^{−1} vs loglog^{−1/6}). Which is intended?
- The OpenAI family-159 paper (198 pp.) has no human expert check of its quantitative Theorem 1.1. Only the qualitative #3 and the weaker loglog^{1+η} bound are kernel-checked, and only by third parties (I did not build it).
- The Lean QuantitativeDensityTheorem statement is not comparator-matched to any external specification. I read it and it looks faithful, but faithfulness was not independently audited.
- The expert-community reaction to family 159 beyond Bloom's "claims" framing is unknown. Bloom's 8 Oct post was read only via secondary sources.
- Er80 p.92, Er81 p.4 and Er97c pp. 50–51 were not seen, so the exact wording, the k-scope of each prize, and the quotation sources are unconfirmed.
- "Er81, p.4" does not fit the journal pagination 25–42.
- Which amount ($1000 or $10000) the Combinatorics Foundation would honour, and whether a solution for one k qualifies.
- The second $10000 problem on the site was not identified.
- The individual exponents of Heath-Brown 1987 and Szemerédi 1990, and their actual priority order.
- Rankin's year (1961 vs 1962) needs a primary check.
- The Erdős–Turán 1936 text was not consulted: did it "explicitly conjecture r₃ = o(N)"? Did it state an n^{1−δ} conjecture, and was that Szekeres's?
- No search was made for post-2011 improvements to Rankin/O'Bryant lower bounds for k ≥ 4 (including whether EHPS-type ideas extend). The claim that r₄'s best lower bound is inherited from r₃ rests on that absence.
- Whether r_{k+1}(N) ≥ (1+δ)·r_k(N) is known for any δ > 0, a weaker cousin of the r_k/r_{k+1} → 0 question.
- The existence of θ = lim ln ln(N/r₃)/ln ln N and the regular variation of r₃ are untouched in the literature I found.
- Quanta's 171/586 numbers could not be reproduced; the parameter choice behind them is unknown.
- OEIS A003002's Sanders exponent ((log log n)^5) is unchecked against Sanders 2011.
- The Sanders "On certain other sets of integers" volume (believed J. Anal. Math. 116) is unconfirmed.
- No live LLM probing was done. "Typical LLM errors" are documented only through AI-built sites and OpenAI's AI-written documents.
- The other models' files in the project folder (e.g. erdos142-codex-computation/, half_extension.*) were not audited. That belongs to another agent and is a cross-link only.
- The stance of the teorth/erdosproblems GitHub database on #142 after October 2026 was not read directly. A secondary report says it still publishes counts (579 solved / 642 open at an October update).
- The erdosproblems "Proof claims (0)" and "comments suspended" state means AI or other claims about #142 may exist off-site, unrecorded. Such off-site claims were not searched.

## Contradictions / disputed points
- **KM exponent.**
  - BS 2302.07211 v1/v2 abstracts say 1/11.
  - BS v3, ENT 2023, EHPS, Raghavan, the OpenAI intro and Wikipedia say 1/12.
  - KM's headline theorem says only "β>0".
- **Raghavan's bound.** His abstract says exp(−c(log N)^{1/6}(loglog N)^{−1}); his v3 Theorem 1.4 says exp(−Ω((log N)^{1/6}(loglog N)^{−1/6})). Wikipedia follows the theorem; the AI-built pages follow the abstract or write "up to a log-log factor".
- **Method-limit predictions versus results.** BS (2023) predicted 1/7 as "the natural limit of these methods", and Raghavan (2026) claims 1/6. GT (2017) called polylog "the limit of our methods", and OpenAI's Lean-checked bound exceeds it, if accepted.
- **"Now known" versus "claims".**
  - erdosproblems #3 says the r_k ≪_C N/(log N)^C bound is "now known for all k≥3" and in the next paragraph says a PDF "claims" a quantitative bound.
  - #140 still restricts it to k = 3.
  - The claim is justifiable only through the Lean-checked loglog^{1+η} bound, which the site never states.
- **formal-conjectures against itself.** 3.lean marks #3 "research solved"; 142.lean keeps `variants.lower` (o(N/log N)), which #3 implies, as "research open".
- **OpenAI against itself.** CONTENTS.md attaches a "Lean" link to the quasipolynomial bound; docs/159.md says that bound is outside the Lean statement.
- **Largest prize.** erdosproblemaday says "$5000, the largest prize on the site" (#3) and also "Erdős's largest bounty ($10,000)" (#142). The site's prizes page has two $10000 problems.
- **The k = 4 record before Oct 2026.** erdosproblemaday says LSS; the literature says Green–Tao (LSS covers k ≥ 5).
- **Prize for #142.** Er81 offers $10000 and Er97c offers $1000; the site shows $10000 by its "highest" policy. Within Er97c, $1000 for a formula against $500 for #140 is internally consistent; the site calls the $1000 "odd".
- **Elkin's date** appears as 2008, 2010 and 2011.
- **Roth's date** appears as 1952 and 1953.
- **Rankin's date** appears as 1961 and 1962.
- **ENT exposition date** on Wikipedia: 2023-02-14 versus 2023-12-31.
- **Heath-Brown versus Szemerédi ordering** differs by source; their papers share an identical title.
- **The 1936 conjecture's owner** is given as Erdős–Turán (Wikipedia) or Szekeres (OEIS, erdosproblemaday). The ternary construction is credited to Erdős–Turán by Elkin and to Szekeres's sequence by OEIS.
- **Naming of #3.** "Erdős–Turán conjecture" (Wikipedia alias, Gasarch) against "Erdős's conjecture" (erdosproblems, BS 2020). #139, r_k = o(N), is the real "conjecture of Erdős and Turán" per the site.
- **Status of #142 in secondary sources.** erdosproblems.ai reports "label OPEN" from April 2026; erdosproblems.com has shown no statuses since 6 Oct 2026.
- **"Lean-formalized means proven."** Gasarch takes it that way. Woit and arXiv:2610.08144 dispute it in general, as cited by Gasarch. Bloom treats all of it as "claims".
- **What the illustration shows.** Quanta's "0.06% at N = 10⁶" (Behrend) against the 0.82% from the 1936 ternary set. Both are true statements, but they imply opposite things about which construction matters at accessible N.

## Weird, opposite and distorted angles in this scope
- **The asymptotic champion loses at every computable size.** Behrend-type sets beat the trivial 1936 ternary set only beyond N ≈ 10^{16}–10^{18} (main terms, my computation). OEIS calls the ternary set "the classical lower bound", the literature calls Behrend's. Both are right, in different regimes, and #142 lives entirely in the regime no one can see.
- **The best 4-AP-free sets known are 3-AP-free sets.** Rankin/O'Bryant's k = 4 bound shares Behrend's main term (2√2), and EHPS beat it for k = 3, so via r₄ ≥ r₃ the k = 4 record is a k = 3 construction. Being allowed to have 3-APs has never been exploited at the leading constant (derived; see Gaps).
- **A formula that could refute #3.** The site treats the $10000 formula as harder than the $5000 #3, but a formula could in principle disprove #3. The two are logically independent, and only the known bounds make the formula consistent with #3.
- **A formal statement solvable by tautology.** formal-conjectures' #142 is satisfiable by answer := r, and its convention makes r₀(N) = r₁(N) = N: an "open $10000 problem" containing trivially solvable instances.
- **A link to `sorry`.** The erdosproblems #3 link to "a formalised proof" opens a file whose proof is `sorry`; the comparator challenge stores only the statement.
- **A paraphrase of a paraphrase becomes an "open problem".** The site's "(essentially) o_k(N/log N)" became formal-conjectures' `erdos_142.variants.lower`, tagged "research open", even though it is not equivalent to #3, was already known for k = 3, and is now implied by Lean-checked results.
- **The record is ahead of its own abstract.** Raghavan's stronger v3 theorem (loglog^{−1/6}) outruns his abstract (loglog^{−1}). Copy the abstract and you understate the record; copy Wikipedia and you can't match the abstract.
- **Contradictory reactions.** On #142, the same users (RaziqStark, satsun93) clicked both "Looks difficult" and "Looks tractable". Eleven users are "Currently working on" a problem that Tao, Sawhney, Bloom and the forum user jleng01 (inferred name redacted 2026-11-30) marked "Looks difficult". The reactions are a noisy, gameable signal. The site responded to AI-claim inflation by removing statuses entirely ([Bloom guest post](https://terrytao.wordpress.com/2026/10/06/changes-to-the-erdos-problems-web-site/)).
- **Posthumous prize offers.** The $1000 offer appears in Er97c (1997) and the "order of magnitude" question in Va99 (1999); Erdős died in 1996. Wikipedia says #3's prize was "raised to US$5000" in 1996, the year he died.
- **Non-independent "independent" models.** erdosproblemaday treats four LLMs agreeing on a literature map as verification. Correlated retrieval is not independence, and their own admission is that one finding was first confirmed "only indirectly, via Wikipedia". That is Wikipedia-as-oracle laundering through several models.
- **An AI-converted human protest.** Bloom's post announcing the AI-motivated policy change "was initially written in a different file format and converted using AI" (Tao's note on the guest post).
- **Numerics cannot see the threshold.** The partial dyadic sums for N/(log N·log log N) (divergent) and N/(log N(log log N)²) (convergent) look alike to 10⁷ terms (4.80 vs 2.42, both creeping). The #3 threshold, and hence #142's "(essentially)", is numerically invisible.
- **Classical proof, no constants.** The Lean proof uses Classical.choice, so the formally verified record bound for k ≥ 4 comes with no extractable numbers. The most certain new bound is also the least usable at any finite N.
- **Opposite view of the problem.** If extremal r₃-sets switch construction family along sparse N (Behrend spheres, F_pⁿ-type blocks, hybrids), "an asymptotic formula" may be false while "an asymptotic formula along a subsequence" is true. Szekeres's 1936 conjecture was a subsequence formula ((3^k+1)/2 ↦ 2^k), and it was wrong. [SPECULATION]

## Leads not followed (and why)
- **KM arXiv v1–v5 texts and BS v1 PDF** (exponent provenance). arXiv serves no HTML for pre-Dec-2023 versions and no PDF-text tooling was available (pypdf, fitz and pdfminer were all absent). Next step: install a PDF parser in an isolated venv, or use alphaXiv's PDF Q&A.
- **Bloom's 8 Oct 2026 forum/blog post** (direct wording on family 159). Only secondary quotes were obtained, because of the tool-call budget.
- **Quanta 2020 (BS) and any 2024–25 Quanta pieces on LSS or EHPS.** Budget; the 2023 KM article was checked instead.
- **MathOverflow threads** on Behrend optimality and the existence of an asymptotic, and **Gil Kalai's blog** posts on BS 2020 and KM 2023 (a Kalai URL appears in a Wikipedia reference list). Budget.
- **Sanders 2011/2012 papers** (to check OEIS's (log log n)^5 and the J. Anal. Math. volume). Budget.
- **Heath-Brown 1987 and Szemerédi 1990 primary texts** (exponents, priority). Not online-accessible in the time available.
- **Erdős–Turán 1936** (renyi.hu PDF linked on Wikipedia), for the "explicitly conjectured o(N)", n^{1−δ} and Szekeres attributions. Budget. It is the highest-value next read for the attribution disputes.
- **Er80, Er81, Er97c, Va99 scans** (exact prize wording and k-scope). The erdosproblems.ai "library" pages that paginate Er97c pp. 50–51 could be read next.
- **Full OpenAI paper (198 pp.) and the reasoning summary PDF.** Only the introduction TeX was audited. A full read is out of scope and beyond my ability to referee here.
- **Running the OpenAI comparator build myself.** It needs about 14 GiB RAM and 14 hours per third-party reports, and would mean executing untrusted code. Not done.
- **arXiv:2606.04016 (Ergezer, r₃ computation, 2026) and the 2026 r₃ exact-value literature.** Scope 05.
- **Other models' project files** (erdos142-codex-computation/, half_extension.*). Assigned to a separate audit agent; not touched.
- **teorth/erdosproblems GitHub database entry for #142.** Budget; secondary report only.
- **Lance Fortnow's TCS list and Scott Aaronson's "Mathocalypse" post** (secondary commentary on the release). Low expected yield for #142 specifically.
