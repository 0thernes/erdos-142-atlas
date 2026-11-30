# 08b: Expert beliefs, heuristics, abduction and game theory for Erdős #142 (is Behrend essentially sharp?)

> **Scope:** researcher 08b (Opus 5.5 subagent). Compiled 2026-11-29; all web sources fetched 2026-11-29 unless stated otherwise.
> **Tags:** [PROVEN] = theorem in the cited source, or an elementary fact proved here in one line. [CONSENSUS] = stated by several sources. [HEURISTIC] = argument without proof. [SPECULATION] = my own framing, conjecture or credence. [UNVERIFIED] = from memory, or from a source I could not open.
> **Quotation policy:** copyright limits allow only one short verbatim quote, so expert statements below are **paraphrased** (marked "paraphrase") and give exact locations. The dossier contains exactly one verbatim quote (Green, 2024). Report writers who need exact wording should open the cited location.
> **Log-base hazard, the main source of fake "contradictions" between models.** A constant c in exp(−c·√(ln N)) equals √(ln 2) ≈ 0.8326 times the constant C in 2^(−C·√(log₂N)).
> - Behrend: C = 2√2 ≈ 2.8284, which is c = 2√(2 ln 2) ≈ 2.3548.
> - Elsholtz–Hunter–Proske–Sauermann (EHPS): C = 2√(log₂(24/7)) ≈ 2.6665, which is c = 2√(ln(24/7)) ≈ 2.2200.
>
> These values were computed with the scratch script numerology.py (see §5).
> **Problem (paraphrase of erdosproblems.com/142 as relayed in the brief):** prove an asymptotic formula for r_k(N), the largest size of a subset of {1,…,N} with no nontrivial k-term AP. The listed prize is $10,000. Erdős elsewhere asked only for the order of magnitude.
> **Cross-links:** (02) upper bounds, (03) constructions, (04) k ≥ 4, (05) exact values, (06) analogues, (07) connections, (08a) the meaning of "asymptotic formula", (10) AI/formalization, (13) adversarial critique.

---

## 1. What have leading experts actually said about where the truth lies between the bounds?

### Takeaway
From 2009 to 2026 the most common expert view is that the k = 3 truth has "Behrend shape": log(N/r₃(N)) = (log N)^{1/2+o(1)}. Every careful statement of this view is hedged.
- Green (2011) called the case for sharpness tenuous.
- Gowers (2015) called the evidence weak.
- Kalai (2024) reports exponent 1/2 as a common belief, but doubts anyone took Behrend's *constant* to be the truth.
- Green (2024 and 2026) disputes that Kelley–Meka settled r₃. He also says he would have guessed, wrongly, that Behrend's constant was sharp.
- Bloom–Sisask and Jaber–Liu–Lovett–Ostuni–Sawhney say no current method can approach exponent 1/2.
- The only measured belief distribution found is Kalai's 2009 blog poll. It was split, and its plurality answer for Roth's theorem has since been refuted.

### Cited Findings

**Evidence base: the exact current bounds (k = 3)**

Lower bounds:
- [PROVEN] r₃(N) ≥ N·2^(−(C+o(1))√(log₂N)) with C = 2√(log₂(24/7)) < 2√2. This is the first improvement on Behrend beyond lower-order factors. The paper replaces arXiv:2401.12802 and arXiv:2401.16106. EHPS §3 also gives the explicit form r₃(N) ≥ N·2^(−2√(log₂(24/7))·√(log₂N)) / (10⁹(log₂N)^{3/2}) for large N. — [EHPS, arXiv:2406.12290 (18 Jun 2024)](https://arxiv.org/abs/2406.12290)
- [PROVEN] Earlier history, as summarized in EHPS §1:
  - Behrend 1946 (PNAS 32, 331–332) gave C = 2√2, with a (log₂N)^{−1/4} factor hidden in the o(1).
  - Elkin turned that factor into (log₂N)^{+1/4} (arXiv:0801.4310; Israel J. Math. 184 (2011) 93–128).
  - Green–Wolf gave another proof (arXiv:0810.0732; *Additive Number Theory*, Springer 2010, 141–144).

  — [EHPS](https://arxiv.org/abs/2406.12290)

Upper bounds:
- [PROVEN] Kelley–Meka, Thm 1.2: if A has density at least 2^{−d}, it contains at least 2^{−O(d^{12})}·N² three-term APs. Hence r₃(N) ≤ N·exp(−c(log N)^{1/12}). — [Kelley–Meka, arXiv:2302.05537 v6 (28 Oct 2024); FOCS 2023 pp. 933–973](https://arxiv.org/abs/2302.05537)
- [PROVEN] Bloom–Sisask improve this to r₃(N) ≤ N·exp(−c(log N)^{1/9}). They also say, without proof, that a longer optimisation gives exponent 5/41. In F_qⁿ they get q^{n−cn^{1/7}}. — [Bloom–Sisask, arXiv:2309.02353 (5 Sep 2023)](https://arxiv.org/abs/2309.02353)
- [PROVEN in a preprint; refereeing not verified] Raghavan: r₃(N) ≤ N·exp(−(log N)^{1/6−o(1)}). The log log factor is stated inconsistently:
  - The abstract (all versions) has exp(−c(log N)^{1/6}(log log N)^{−1})·N.
  - Theorem 1.4 in the v3 PDF (15 May 2026) has the sharper (log log N)^{−1/6}.
  - The v2 HTML Theorem 1.4 has (log log N)^{−1}.
  - v1 (27 Mar 2026) stated the result for Z/NZ with N odd.

  The method is an iterated Kelley–Meka sifting argument combined with Bloom–Sisask's improved bootstrapping. — [Raghavan, arXiv:2603.27045](https://arxiv.org/abs/2603.27045); [v3 PDF](https://arxiv.org/pdf/2603.27045v3); [v2 HTML](https://arxiv.org/html/2603.27045v2)
- [PROVEN, combining the above] Define the exponent θ(N) := log log(N/r₃(N)) / log log N. Asymptotically θ lies in [1/6, 1/2] if Raghavan is correct, and in [1/9, 1/2] otherwise.

**Expert statements, in date order (paraphrased)**

2009
- **Kalai, blog post (25 Mar 2009).** He asked whether the robustness of Behrend's bound indicates the truth, invited heuristic and probabilistic discussion, and ran polls on Roth's theorem, cap sets and density Hales–Jewett. — [Kalai 2009](https://gilkalai.wordpress.com/2009/03/25/an-open-discussion-and-polls-around-roths-theorem/)
- **Kalai's interim poll tally (comment, 4 Apr 2009).**
  - Roth: 7 of 17 respondents put the answer near the Behrend bound. 8 of 17 chose N/(log N)^c, and 3 of those chose c < 1.
  - Cap sets: 8 of 11 chose (3−a)ⁿ, and nobody chose 3ⁿ/exp(n^c).
  - Kalai himself had no strong beliefs, and said any prior he had was overshadowed by recent assertions from Gowers (that content was not located). He did believe the Roth and cap-set answers would turn out to be linked.

  The tally is [PROVEN] as a record of what was posted. As evidence about the truth it is only [HEURISTIC], because the sample was tiny, anonymous and self-selected. — same source
- **Julia (presumably Julia Wolf), in the same thread (as relayed by Kalai, 12 Apr 2009).** Paraphrase: even someone sure that Behrend cannot be improved should want to understand why, because that would shape upper-bound approaches. — same source

2011
- **Ben Green, MathOverflow answer (7 May 2011).** Paraphrase:
  - The lack of any better example is a main reason to think Behrend is correct.
  - The Green–Wolf reformulation makes the construction look natural and hard to improve.
  - Equations like x₁+x₂+x₃ = 3x₄ give hints.
  - But better Roth bounds are not known to follow from any more natural conjecture, such as PFR, so claims of sharpness are tenuous, and he believes some people think Behrend is not sharp.

  Kalai replied that matching bounds for related equations would strongly support the experts' belief. Bloom noted that Schoen et al.'s bounds then held only for six or more variables. — [MathOverflow 64211](https://mathoverflow.net/questions/64211/roths-theorem-and-behrends-lower-bound)

2015
- **Gowers, "Erdős and arithmetic progressions", §§2.2.1–2.2.2.** Paraphrase:
  - Nobody knows whether Behrend or Sanders is closer to the truth.
  - Two 2011 results give weak evidence for Behrend:
    1. Bateman–Katz broke the logarithmic barrier for cap sets, so there is no good reason for the log barrier to be right in Z.
    2. Schoen–Shkredov: density exp(−c(log n)^{1/6−ε}) forces a solution of x₁+…+x₅ = 5y. Behrend-type sets adapt to this equation, so the result is near-optimal for it.
  - Caveat: convolutions of three or more functions are smoother than convolutions of two, so this is not conclusive.
  - Random constructions are far worse than Behrend. The deletion method gives only δ ≈ c·n^{−2/3}, so the natural first guess that extremal sets are random is wrong.
  - He thought there was a fair chance that the k = 3 case of Erdős's reciprocal-sum conjecture would be proved within ten years. It was proved within five, by Bloom–Sisask in 2020.

  — [Gowers, arXiv:1509.03421 (11 Sep 2015)](https://arxiv.org/abs/1509.03421)
- **David Conlon, MathOverflow (25 Feb 2015).** Paraphrase: there is some evidence that the lower bound is closer to the truth; he linked arXiv:1408.2568, which I did not open. Kevin O'Bryant pointed to his refinement using concentric spherical annuli (EJC 18 (2011) P59). — [MathOverflow 198387](https://mathoverflow.net/questions/198387/most-dense-subset-of-numbers-that-avoids-arbitrarily-long-arithmetic-progression)

2023
- **Quanta article (Leila Sloman, 21 Mar 2023).** Paraphrase:
  - Green: Bloom–Sisask 2020 had looked extremely hard to improve.
  - Sisask: Kelley–Meka is the most important result in the area in two decades.
  - Bloom (as Quanta reports it): mathematicians had begun to think Behrend might be near the truth; a bound of Kelley–Meka's shape had seemed unattainable; the overlooked tools proved much stronger than expected, so earlier work needs re-examining.
  - Tao: Kelley–Meka jumped past the incremental progress.
  - Quanta's figures: Behrend's set has 171 elements at N = 10⁵ and 586 at N = 10⁶.

  — [Quanta 2023](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321)
- **Kelley–Meka, §6, Question 6.2.** They ask whether density increments onto Bohr sets can be proven with rank growth poly(d). They think it likely works, and regard a positive answer as giving the proper form of their argument. They state no belief about the true size of r₃. They note uses of Behrend in computer science: the Chandra–Furst–Lipton 1983 protocol, and Braverman–Khot–Minzer, "Parallel repetition for the GHZ game: exponential decay" (CoRR abs/2211.13741). — [Kelley–Meka](https://arxiv.org/abs/2302.05537)

2023 to 2025
- **Bloom–Sisask exposition of Kelley–Meka.** The v1 abstract (14 Feb 2023) claims exponent 1/11. The v3 abstract (13 May 2025) states 1/12. The v3 "Improvements" paragraph, paraphrased:
  - Kelley–Meka comes very close to optimal, and getting near Behrend-type bounds had long been a goal of the area.
  - They expect exponent 1/7 to be roughly as far as these methods can go; going further needs substantially new ideas.
  - Exponent 1/2 is the ultimate goal but looks distant.
  - Exponent 1/3, or perhaps only 1/4, seems to be the limit of *any* density-increment argument using Bohr sets, whether in the Kelley–Meka style or the classical Fourier style.

  The exposition also answers Kelley–Meka's Question 6.2 positively. — [Bloom–Sisask, arXiv:2302.07211 v3](https://arxiv.org/abs/2302.07211); [v1 abstract](https://arxiv.org/abs/2302.07211v1)

2024
- **Kalai, "Pushing Behrend Around II" (22 Jul 2024).** Paraphrase:
  - Many believe the true exponent is 1/2 (or 1/2 − o(1)).
  - He does not know whether anyone took Behrend's constant 2√2 as the truth, and invited readers to report their beliefs.
  - Sanders' 2010 theorem eliminated the first 2009 poll option, and Kelley–Meka left only the last two. The final poll results appear only as an image.

  — [Kalai 2024](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii)
- **Zach Hunter, comment on that post (25 Jul 2024).** Paraphrase:
  - EHPS-type ideas improve O'Bryant's k-AP constants c_k to 0.99·c_k.
  - A different argument improves c_k to O(c_k/k^{1/5}).
  - The methods of what he calls the Behrend paper (presumably EHPS) cannot be pushed even to 0.1·c_k.
  - The exponent is p_k = 1/⌈log₂k⌉. This corrects an earlier comment relayed from Elkin, which had 1/(k(k−1)).

  — same source
- **Green, *100 Open Problems*, comment on Problem 9 (update 2024; the document's latest update is Dec 2025).** He records Kelley–Meka, Bloom–Sisask's β = 1/9 and EHPS's smaller c. He then writes that several commentators think Kelley–Meka essentially resolved r₃(N): **"I respectfully disagree"** (the one verbatim quote in this dossier). His reasons, paraphrased: the bound's impact is partly an artefact of the problem's numerology, and over finite fields Kelley–Meka-type methods give only r₃(F₃ⁿ) ≪ 3ⁿ·e^{−n^c}, far from the (3−ε)ⁿ truth established by Croot–Lev–Pach and Ellenberg–Gijswijt. — [Green, 100 Open Problems, §2, Problem 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- **EHPS on their own work.** Paraphrase: this is the first improvement on Behrend beyond lower-order factors; c = 1/2 in F_pⁿ had been a major barrier, so beating it was unexpected; better two-dimensional building blocks would carry over to numerical gains. — [EHPS](https://arxiv.org/abs/2406.12290)
- **Croot–Lev–Pach survey, "Past and future of the cap set problem" (2024).** Paraphrase: the Kelley–Meka and Bloom–Sisask bounds are close to optimal. — [CLP survey](https://math.haifa.ac.il/seva/Papers/CapsetSurvey.pdf)
- **Hambardzumyan–Pitassi–Sherif–Shirley–Shraibman (ITCS 2024, LIPIcs vol. 287, paper 58).** Paraphrase:
  - They suspect large improvements to 3-player number-on-forehead (NOF) protocols for Exactly-N may be possible. Equivalently, corner-free sets larger than Behrend-type ones might exist.
  - If not, strong lower bounds would give a breakthrough separation between randomized and deterministic NOF protocols.
  - Linial–Shraibman (2021) and Green (2021) gave the first improvements to the leading term for 3-player Exactly-N and corner-free sets since Behrend.
  - They describe Kelley–Meka as pinning down the 3-AP exponent up to polynomial factors (paraphrase).

  — [ITCS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.58)

2025
- **Jaber–Liu–Lovett–Ostuni–Sawhney, corners (arXiv:2504.07006; FOCS 2025 pp. 2027–2036).** Paraphrase: their methods do not seem capable of getting near Behrend's exponent 1/2, so they do not optimise their constants (for example 1/600). In the ECCC version they say they know no counterexample to density increments with only polylogarithmic codimension cost. — [JLLOS, arXiv HTML v2](https://arxiv.org/html/2504.07006v2); [ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047/download/)

2026
- **Green, "Arithmetic progressions at the Journal of the LMS"** (J. London Math. Soc. (2) 113 (2026) e70483, DOI 10.1112/jlms.70483; received 28 Nov 2025, accepted 9 Jan 2026). Paraphrase:
  - Behrend's construction allows any c < 2√(2 ln 2) ≈ 2.355.
  - Until recently only lower-order terms had improved, and he might personally have guessed that this constant was the truth.
  - So EHPS's 2√(ln(24/7)) ≈ 2.218 came as a real surprise to him.
  - The Jaber–Liu–Lovett–Ostuni–Sawhney corners bound is comparable in strength to Kelley–Meka.

  — [Green, JLMS 2026, Oxford repository PDF](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j)
- **Raghavan, §1.** Paraphrase: Kelley–Meka matters because its quasipolynomial shape matches Behrend's; the work now is to raise the exponent. — [Raghavan](https://arxiv.org/abs/2603.27045)
- **Lovett, MIT Theory of Computation seminar abstract (17 Mar 2026).** Paraphrase:
  - The trivial Exactly-N protocol uses log n bits; Behrend gives a protocol with (log n)^{1/2} bits.
  - The previous lower bound was of order log log log n; their corners work gives (log n)^c.
  - Spreadness methods beat classical Fourier analysis.

  — [MIT TOC seminar](https://toc.csail.mit.edu/node/1821)
- **erdosproblems.com/142 forum** [UNVERIFIED by me]. The coordinator's brief says the page has 1 comment, 0 proof claims, and "Looks difficult" reactions from TerenceTao, msawhney, TFBloom and jleng01. My fetch of the forum returned HTTP 403.

**Searched for, not found.** No explicit statement of belief about whether Behrend is sharp was found from:
- Sanders, Sah or Peluse;
- Sauermann, beyond the EHPS paper;
- Kelley or Meka, beyond the paper;
- Tao, beyond the Quanta quote.

No talk slides or interviews giving explicit credences were found either.

### Inferences
- [HEURISTIC] Expert belief has shifted toward "Behrend shape is the truth". In 2009, 8 of 17 poll respondents preferred N/(log N)^c. By 2024, Kalai describes exponent 1/2 as a common belief. The shift came mostly from *refuting the alternatives* (Sanders 2010–11, Bloom–Sisask 2020, Kelley–Meka 2023), not from positive evidence for exponent 1/2.
- [HEURISTIC] Green, the most authoritative sceptic, is sceptical of overconfidence rather than of the 1/2 hypothesis itself. His three points:
  1. log-scale numerology makes the bounds look closer than they are;
  2. Kelley–Meka-type methods are far from the truth in the finite-field model;
  3. his own guess about Behrend's constant was wrong.
- [HEURISTIC] Beliefs that a field is "stuck" keep being falsified:
  - Bourgain's exponent 1/2 was once seen as a limit (Gowers 2015);
  - Bloom–Sisask 2020 looked stuck (Green, Quanta 2023);
  - Behrend's constant looked sharp (Green, JLMS 2026);
  - Bloom–Sisask's expected ceiling of 1/7 for the methods was passed by Raghavan's 1/6 − o(1), within about a year of v3 of their exposition.

  "Behrend is sharp" is itself a belief that constructions are stuck, so this record should widen error bars in both directions.
- [HEURISTIC] Researchers in theoretical computer science (the Exactly-N/corners community) are, if anything, more open than combinatorialists to constructions beating Behrend, at least for corners.
- [HEURISTIC] The only belief data with a quantified track record is the 2009 poll:
  - Its majority cap-set answer, (3−a)ⁿ, was proved correct (Ellenberg–Gijswijt).
  - Its Roth plurality, N/(log N)^c, was refuted by Kelley–Meka.
  - Its Roth minority (an answer near the Behrend bound) survives.

### Gaps
- The final results of Kalai's 2009 polls exist only as an image in the 2024 post and were not machine-read.
- The Gowers assertions Kalai mentioned in 2009 were not located.
- arXiv:1408.2568 (Conlon's evidence link) was not identified or read.
- Peluse's "Finite field models in arithmetic combinatorics – twenty years on" (arXiv:2312.08100) was not read.
- No explicit statement of belief was found from Sanders, Sah, Peluse, Sauermann, Kelley or Meka, or Tao beyond the Quanta quote.
- The erdosproblems forum content could not be fetched (HTTP 403).
- Raghavan's refereeing or verification status as of 2026-11-29 is unknown.

---

## 2. Heuristic arguments for and against Behrend-type optimality

### Takeaway
No heuristic argument distinguishes exponent 1/2 from an exponent strictly between 1/6 and 1/2.
- **For 1/2:** the construction is robust and natural; a numerical coincidence (Behrend's dimension ≈ log(1/δ) ≈ an "ideal" density-increment budget, below); related equations and corners show bounds of the same shape; the cap-set lesson that construction *shape* predicted the truth.
- **Against, or neutral:** the 2024 surprise improvement in the constant; Green's numerology warning; theorems saying current proof paradigms cannot reach 1/2; a dissent from the computer-science side on corners; a recurring failure of "stuck" intuitions.
- The cap-set analogy is double-edged. The finite-field truth has a power saving, which Z cannot have. And the finite-field truth was reached by an algebraic method with no analogue over Z.

### Cited Findings
**For Behrend-type optimality**

- **F1. Robustness and naturalness** [HEURISTIC].
  - Behrend's lower bound did not move in shape for about 78 years: 1946 to EHPS in 2024. EHPS changed only the constant, and Elkin and Green–Wolf only lower-order factors. — [EHPS](https://arxiv.org/abs/2406.12290)
  - Green: in the Green–Wolf formulation the construction looks natural and hard to improve. — [MathOverflow 64211](https://mathoverflow.net/questions/64211/roths-theorem-and-behrends-lower-bound)
  - Kalai's first 2009 discussion question asked exactly whether this robustness is evidence. — [Kalai 2009](https://gilkalai.wordpress.com/2009/03/25/an-open-discussion-and-polls-around-roths-theorem/)
- **F2. Why the sphere works, and why the exponent is locked at 1/2 in this paradigm** [PROVEN within the paradigm].
  - Behrend takes lattice points on a sphere in a d-dimensional box and embeds them into the integers in base 2m (no carries, so no new APs). A strictly convex surface contains no midpoint triples. Optimising over d gives exp(−c√log N). — [Gowers 2015, §2.2.1](https://arxiv.org/abs/1509.03421)
  - In EHPS's torus form (their Prop. 2.1 → Thm 1.1), a two-dimensional building block T ⊂ [0,1)² of area μ(T), paired with a "mod-1 convexity" function f, yields
    > r₃(N) ≳ N · N^{−2/n} · μ(T)^{n/2}.
  - Optimising over n gives C = 2√(log₂(1/μ(T))). The classical block (area 1/4) gives C = 2√2. Their block has area 7/24, giving C = 2√(log₂(24/7)). — [EHPS §2–3](https://arxiv.org/abs/2406.12290)
  - [HEURISTIC, my inference] In any product-of-fixed-block construction the exponent stays at exactly 1/2; only the constant can move. Beating exponent 1/2 needs non-product high-dimensional structure whose density per dimension tends to 1.
- **F3. Related equations** [PROVEN results; their bearing is HEURISTIC].
  - Schoen–Shkredov (x₁+…+x₅ = 5y): density exp(−c(log n)^{1/6−ε}) suffices, close to the Behrend-type lower bound for that equation. Gowers adds the convolution-smoothness caveat. — [Gowers 2015](https://arxiv.org/abs/1509.03421)
  - Schoen–Sisask (x+y+z = 3w): |A| ≤ N/exp(c(log N)^{1/7}) (Forum Math. Sigma 4 (2016) e5). — [Semantic Scholar record listed on the Raghavan page](https://www.semanticscholar.org/paper/Improved-Bounds-for-3-Progressions-Raghavan/6bfacf2125ea2e3f68f20f4dfe2f6a1d60604c70)
  - Ruzsa's equation x+3y = 2z+2w: N^{1/2} ≪ f(N) ≪ N·e^{−c(log N)^{1/7}}. — [Green, Problem 16](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- **F4. Shape matching** [CONSENSUS].
  - Kelley–Meka-type upper bounds have Behrend's quasipolynomial shape. — [Quanta 2023](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321); [Raghavan §1](https://arxiv.org/abs/2603.27045)
  - Corners now match too: |A| ≤ |G|²·exp(−(log|G|)^{Ω(1)}), against N²·e^{−c√log N}-type constructions. Green says this nearly matches the known constructions (paraphrase). — [JLLOS](https://eccc.weizmann.ac.il/report/2025/047/); [Green, Problem 20, update 2025](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- **F5. Cap sets: construction shape predicted the truth** [PROVEN facts; their bearing is HEURISTIC].
  - In 2009, 8 of 11 poll respondents predicted (3−a)ⁿ. Ellenberg–Gijswijt proved it: r₃(F_pⁿ) ≤ (c_p·p)ⁿ with c_p → 0.841… as p → ∞. — [EHPS §1](https://arxiv.org/abs/2406.12290); [Kalai 2009](https://gilkalai.wordpress.com/2009/03/25/an-open-discussion-and-polls-around-roths-theorem/)
  - The specific value 2.756ⁿ for F₃ⁿ is [CONSENSUS, not re-verified this session].
- **F6. The "ideal density increment" coincidence** [HEURISTIC; my reconstruction, possibly folklore, not sourced].
  - In F_qⁿ: if each density increment by a constant factor cost only O(1) codimension, then L = log(1/δ) steps would force codim O(L) ≤ n, i.e. δ ≤ e^{−cn}. That is a power saving, the true shape.
  - In Z, the same ideal argument with Bohr sets (rank +O(1) per step, radius δ^{O(1)}) ends on a Bohr set of size about δ^{O(L)}·N = e^{−O(L²)}·N. This forces L ≲ √(log N), which is exactly Behrend's exponent 1/2.
  - Behrend's construction uses dimension d ≈ √(log N) ≈ log(1/δ), the same budget. So H1 "explains" why the extremal example saturates an idealised proof.
  - This is numerology, not a theorem. In F_qⁿ the truth was proved by the polynomial method, not by an ideal increment.
- **F7. Where the 1/3 barrier comes from** [HEURISTIC; my reconstruction].
  - Bloom–Sisask (2309.02353 §1.2) say the integer case loses an extra factor of about exp(−d·L(α)) in Bohr-set size, which they say explains why the integer case loses two logarithms relative to F_pⁿ.
  - Even an ideal increment (rank O(L)) repeated over L steps then loses exp(−O(L³)), which caps the exponent at 1/3. This matches their stated barrier for Bohr-set density increments (1/3, perhaps 1/4). — [Bloom–Sisask 2023 improvement](https://arxiv.org/abs/2309.02353); [exposition v3](https://arxiv.org/abs/2302.07211)

**Against Behrend-type optimality, or neutral**

- **A1. Green (2011): the case is tenuous** [HEURISTIC]. No natural conjecture such as PFR is known to imply better Roth bounds, and some people think Behrend is not sharp. — [MathOverflow 64211](https://mathoverflow.net/questions/64211/roths-theorem-and-behrends-lower-bound)
- **A2. The 2024 surprise** [PROVEN fact + HEURISTIC].
  - EHPS beat Behrend's constant in Z, and the c = 1/2 barrier in F_pⁿ with c > 1/2 (any c < √(7/24) ≈ 0.540). The key was exploiting "wrap-around" mod 1, which the classical constructions avoided by using only half the residues. — [EHPS](https://arxiv.org/abs/2406.12290)
  - Green had considered Behrend's constant possibly sharp. — [Green JLMS 2026](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j)
  - Lesson: a restriction everyone assumed was natural (no wrap-around, or convexity) turned out to be optional. The sphere might be optional at the level of the exponent too.
- **A3. Numerology and model-mismatch warning** [HEURISTIC]. Green: the apparent strength of Kelley–Meka owes something to numerology, and their method is far from the truth over F₃ⁿ. So the exponent a method reaches in Z says little about the true exponent. — [Green, Problem 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- **A4. Paradigm barriers** [HEURISTIC claims by experts].
  - Bloom–Sisask: about 1/7 is the ceiling of current methods, and 1/3 (perhaps 1/4) the ceiling of any Bohr-set density increment. — [Bloom–Sisask exposition v3](https://arxiv.org/abs/2302.07211)
  - JLLOS: their methods cannot approach 1/2 for corners. — [JLLOS](https://arxiv.org/html/2504.07006v2)
  - So **no known proof strategy can certify exponent 1/2**. This is not evidence against 1/2 being true, but it means 1/2 has no constructive proof route.
- **A5. Dissent from the computer-science side (corners and Exactly-N)** [HEURISTIC]. Hambardzumyan et al. suspect better protocols exist, i.e. corner-free sets beyond Behrend type. Linial–Shraibman and Green (2021) had already improved the corners leading constant, three years before EHPS did so for 3-APs. — [ITCS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.58)
- **A6. Random and greedy models: structure beats randomness** [PROVEN facts + HEURISTIC].
  - Random deletion gives only δ ≈ n^{−2/3}, i.e. sets of size n^{1/3}. — [Gowers 2015](https://arxiv.org/abs/1509.03421)
  - The base-3 digit (Szekeres/Stanley) set has size N^{log 2/log 3} ≈ N^{0.6309} (OEIS A003278).
  - Salem–Spencer (1942) give density e^{−c·log n/log log n}, per Kalai's 2009 summary.
  - Behrend gives N·e^{−c√log N}.
  - So extremal sets are highly structured, and every improvement has come from more clever structure, never from randomness.
  - In F₃ⁿ, AI-assisted program search (FunSearch) found structured cap sets of size 2.2202^{n−o(n)}. Romera-Paredes et al., Nature 625 (2024) 468–475; Naslund's forthcoming 2.2208^{n−o(n)} is cited in EHPS. — [EHPS §1](https://arxiv.org/abs/2406.12290)
  - This suggests the space of structured constructions is under-explored. It does not show that the exponent can be improved.
- **A7. Track record of "stuck" intuitions** [HEURISTIC]. See §1, Inferences. The same intuition that "constructions are optimal" was wrong about Behrend's constant.
- **A8. The cap-set analogy cuts both ways** [HEURISTIC]. Kalai's 2009 hope that the Roth and cap-set answers would be linked held at the level of shape: the construction shape was the truth in both. But in F_qⁿ the truth has a power saving, and in Z any power saving is impossible (Salem–Spencer, Behrend). EHPS note that finite-field upper bounds turned out much stronger than integer ones. So the analogy fixes the *shape* "construction-like" but not the exponent. — [EHPS §1](https://arxiv.org/abs/2406.12290)
- **A9. The finite-field model has its own unresolved "Behrend-constant problem"** [PROVEN bounds]. For large fixed p, (0.54p)ⁿ ≲ r₃(F_pⁿ) ≲ (0.841p)ⁿ, and nobody knows which side is near the truth. — [EHPS](https://arxiv.org/abs/2406.12290)
- **A10. W(3,r) offers a parallel structure** [PROVEN bounds; HEURISTIC bearing].
  - Hunter: W(3,r) ≫ e^{c(log r)^{2−o(1)}}, which Green calls plausibly close to the truth (Combinatorica 42 (2022) 1231–1252).
  - Kelley–Meka imply W(3,r) ≪ e^{C(log r)^C}.
  - In both the density and colouring versions, belief clusters on "the construction is the truth". — [Green, list entry on W(3,r)](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

### Inferences
- [HEURISTIC] The strongest pro-1/2 consideration is F6: the extremal construction exactly saturates an idealised density-increment proof, in both Z and F_qⁿ. The strongest anti-overconfidence considerations are A2 (the constant fell) and A4 (no proof paradigm reaches 1/2).
- [HEURISTIC] If the truth is 1/2, a proof must leave the Bohr-set density-increment paradigm (A4/F7), much as the cap-set proof left Fourier analysis. If the truth is below 1/2, the new construction must be "non-product" (F2) and still pass the structural tests that Kelley–Meka-type theorems impose on any 3-AP-free set: it must have density increments on low-rank Bohr sets.
- [SPECULATION] Search for beyond-Behrend constructions is likely under-resourced compared with work on upper bounds: EHPS was the first quasipolynomial improvement in about 80 years. Program-search tools (FunSearch-style) have improved finite-field constructions but cannot test exponents at feasible N (see §5).

### Gaps
- I found no proven "anti-improvement" theorem, such as one showing that all constructions from convex bodies or tori, or Freiman-isomorphic lifts of lattice sets, have exponent ≥ 1/2.
- The F6/F7 reconstructions are mine. I found no published source stating them, so whether they are folklore is unverified.
- Random-greedy 3-AP-free process sizes were not verified.
- Linial–Shraibman (2021) and Green (2021) corner-construction constants were not looked up.

---

## 3. Abduction: a structured Bayesian comparison of competing hypotheses

### Takeaway
The hypotheses are defined in terms of L(N) := log(N/r₃(N)) and the limits θ_lo := liminf and θ_hi := limsup of log L(N) / log log N. Current theorems give 1/6 ≤ θ_lo ≤ θ_hi ≤ 1/2, conditional on Raghavan; otherwise the lower end is 1/9.

My clearly subjective credences: about 0.60 for exponent 1/2 (H1), about 0.28 for an exponent strictly between (H2), and small for the rest. The useful output here is the map of predictions and falsifiers, not the numbers. The numbers come from a model trained on the same expert literature, so they are not independent evidence.

### Cited Findings
**Facts that constrain the hypothesis space**
- [PROVEN] θ_lo ≥ 1/6 (Raghavan preprint) or ≥ 1/9 (Bloom–Sisask). θ_hi ≤ 1/2 (Behrend; EHPS). Sources are in §1.
- [PROVEN, elementary] Three structural inequalities:
  1. **Subadditivity:** r₃(M+N) ≤ r₃(M) + r₃(N).
  2. **Quasi-monotone density:** for M ≤ N, d(N) := r₃(N)/N ≤ 2·d(M). Proof: r₃(N) ≤ ⌈N/M⌉·r₃(M) and ⌈N/M⌉·M < 2N.
  3. **Product inequality:** r₃((2M−1)·N′) ≥ r₃(M)·r₃(N′). Proof: write x = a + (2M−1)·b with digit a < M. Then x+z = 2y has no carries, so each coordinate forms an AP.

  All three hold with zero violations on the OEIS A003002 values for n ≤ 77; the largest observed ratio d(N)/d(M) was 1.2 (numerology.py, §5).
- Expert opinion is in §1.

**Hypotheses**

| # | Statement | Evidence for | Evidence against | Predictions | Falsifier / test |
|---|---|---|---|---|---|
| **H1** | θ_lo = θ_hi = 1/2 (Behrend exponent) | F1, F2, F4, F5, F6; modal expert view (Kalai 2024); 2009 minority view survives | A1, A2, A3, A5, A7; no proof paradigm (A4) | Constructions improve only constants; eventually an upper bound N·exp(−(log N)^{1/2−o(1)}) via a new non-Bohr-set paradigm; corners/Exactly-N NOF complexity (log N)^{1/2±o(1)} | **Killed by** a 3-AP-free family of density ≥ exp(−(log N)^θ), θ < 1/2, for infinitely many N (gives θ_lo < 1/2). **Confirmed by** an upper bound with exponent 1/2 − o(1). |
| H1a\* | L(N) ~ c*·√(ln N): a limiting constant exists, with c* ≤ 2.2200 (natural log) by EHPS | Behrend/EHPS paradigm gives a clean constant | No mechanism forces convergence; EHPS say their constant 7/24 is ad hoc, improvements plausible | Further constant improvements, converging | Only a full matching proof would show it |
| H1a° | L(N) ≍ √(log N) but L(N)/√(log N) oscillates | Bounds could leave constants that never match | No positive evidence | — | — |
| H1b | Exponent 1/2 with lower-order deviation, e.g. L(N) = √(log N)·(log log N)^β, β ≠ 0 | Lower-order factors have historically moved (Elkin's (log N)^{±1/4}) | — | — | Needs bounds sharp to lower order |
| **H2** | θ* ∈ (1/6, 1/2): constructions beyond Behrend exist | A2, A5, A6, A7, A9 | F1, F5, F6 | A non-product, high-dimensional or non-convex construction will appear; upper bounds will stall below 1/2 (a stall is not a falsifier) | **Killed by** an exponent-1/2 upper bound. **Confirmed by** a construction with exponent < 1/2. |
| H3 | θ_lo < θ_hi: no exponent exists | Logically consistent with all known inequalities (see Inferences) | No known mechanism; extremal problems usually behave regularly | Different scales show different exponents | Matching-shape bounds (any H1 or H2 proof) kill it |
| H4 | θ* = 1/6 (or the current method exponent): today's upper bound is essentially sharp | Methods sometimes are sharp | Bloom–Sisask and JLLOS treat their exponents as method artefacts; Green's F₃ⁿ point (method far from truth); A9 | Constructions dramatically beyond Behrend, near exp(−(log N)^{1/6}) | Any upper bound with exponent > 1/6 + ε |
| H5 | Raghavan's proof has a gap; truth in [1/9, 1/6) | Preprint, recent, revised twice (v2, v3); abstract and theorem disagree on the log log factor | Builds on two published, verified methods | — | Refereeing, independent checks, Lean formalization (cross-link 10) |
| H6 | Exotic: the asymptotic statement is independent of formal arithmetic, or "no closed-form asymptotic formula" even if θ* = 1/2 | Each r₃(N) is computable, but θ* = 1/2 is a complicated arithmetical statement, so independence is not logically excluded | No evidence at all | — | Cross-link 08a |

**Credences** [SPECULATION; this agent's subjective probabilities, 2026-11-29]

| Hypothesis | P |
|---|---|
| H1 total | **0.60** |
| ↳ H1a\* (limiting constant exists) | 0.27 |
| ↳ H1a° (Θ(√log N), oscillating constant) | 0.15 |
| ↳ H1b (exponent 1/2 with lower-order deviation) | 0.18 |
| H2 (strictly between) | **0.28** (most mass on θ* ∈ [1/3, 1/2)) |
| H3 (no exponent) | 0.04 |
| H4 (current upper bound sharp) | 0.03 |
| H5 (Raghavan flawed) | 0.02 |
| H6 / other | 0.03 |

Conditional on H1a\*, I put about 0.1 on c* being exactly EHPS's 2.2200. Behrend's 2.3548 has probability 0: it is refuted.

**Forecasts** [SPECULATION]
- P(an upper bound with exponent ≥ 1/4 proven by end of 2031) ≈ 0.35.
- P(an exponent-1/2 upper bound by 2036) ≈ 0.07.
- P(a construction with exponent < 1/2 by 2036) ≈ 0.05.
- P(a further EHPS-type improvement in the constant by 2031) ≈ 0.5.

**Evidence ledger: rough Bayes factors, H1 vs H2** [SPECULATION]

| Evidence | Factor |
|---|---|
| E1: ~78 years with no construction improving the exponent | 1.5 |
| E2: EHPS improved the constant and surprised experts | 0.8 |
| E3: upper bounds reached Behrend's shape | 1.3 |
| E4: ideal-increment coincidence (F6) | 1.5 |
| E5: related equations | 1.1 |
| E6: cap-set shape lesson | 1.3 |
| E7: "stuck" beliefs repeatedly falsified | 0.85 |
| E8: computer-science dissent on corners | 0.9 |
| E9: expert modal opinion | 1.3 |
| E10: no proven barrier against super-Behrend constructions | 1.0 |

- Naive product ≈ 3.3 : 1, which would give P(H1 | H1 or H2) ≈ 0.77.
- I **shade down** to about 0.68 within H1 or H2, i.e. 0.60 : 0.28 overall, because E3, E5 and E9 share one root (the same upper-bound progress and the same experts). Multiplying correlated weak factors double-counts.

### Inferences
- [HEURISTIC] Inference to the best explanation:
  - H1 best explains: the robustness of the Behrend shape; the ideal-increment coincidence; upper bounds converging to the same shape; and the cap-set lesson.
  - H2 best explains: the repeated failure of "stuck" beliefs, and the EHPS surprise.
  - Neither explains why proofs stall well below 1/2. That is a fact about methods, and both hypotheses predict it.
- [HEURISTIC, elementary check] Known structural inequalities do **not** exclude H3. Write Φ(x) := L(eˣ). Then Φ is roughly non-decreasing (by quasi-monotonicity) and roughly subadditive (by the product inequality). A function with those two properties could stay flat on [a, a³], where it is about a^{1/2} ≥ x^{1/6}, then grow linearly until it meets x^{1/2} near a⁵, and repeat. The flat-then-linear pattern is compatible with subadditivity. Excluding H3 therefore needs genuinely new structure.
- [HEURISTIC] Even H1a\* would not answer Erdős's literal question. An asymptotic formula r₃(N) ~ F(N) needs full second-order control (cross-link 08a). So the $10,000 question is strictly harder than "is Behrend sharp?".
- [SPECULATION] Value of information: one decisive event would move credences much more than any amount of upper-bound progress below 1/2. Either an exponent-1/2 upper bound (H1 to about 0.98) or an exponent-below-1/2 construction (H2 to about 0.95). Progress like Raghavan's 1/9 → 1/6 moves H1 vs H2 only slightly.

### Gaps
- No published Bayesian or quantitative elicitation of expert credences exists beyond the 2009 poll, whose final numbers I could not read.
- No source states a reference-class base rate (how often long-standing constructions in extremal combinatorics proved sharp in exponent).
- Whether Raghavan's preprint has been independently checked is unknown.

---

## 4. Game-theoretic perspectives on #142

### Takeaway
Positional games on arithmetic progressions are well understood:
- Beck's van der Waerden game threshold is 2^{k(1+o(1))}.
- The Maker–Breaker achievement number on [N] is (1+o(1))·log₂N.

These thresholds sit at the random-colouring scale, whereas r₃ is decisively non-random. That contrast is itself informative.

The deepest game-theoretic link is the **number-on-forehead (NOF) communication game Exactly-N**. Its 3-player complexity lies between (log N)^{Ω(1)} (Jaber–Liu–Lovett–Ostuni–Sawhney 2025) and O((log N)^{1/2}) (via Behrend, Chandra–Furst–Lipton 1983). "Is Behrend sharp for corners?" is the same question as "is Exactly-N Θ(√log N)?".

The minimax and Hahn–Banach duality used in dense model theorems is the logical form of structure-versus-randomness decompositions.

Prize economics and the incentives facing multiple AI agents are analysed below, along with concrete hazards found in this scope.

### Cited Findings
**4.1 Maker–Breaker van der Waerden games**
- [PROVEN] **Beck (1981), Combinatorica 1, 103–116, DOI 10.1007/BF02579267.** Players alternately pick integers from {1,…,N}. The first player wins by owning an n-term AP. W*(n) is the least N for which the first player has a winning strategy. Beck proved (W*(n))^{1/n} → 2, and for Ramsey games R₂*(n) < (2+ε)ⁿ and R_k*(n) < 2^{n^k/k!}. — [Springer abstract](https://link.springer.com/content/pdf/10.1007/BF02579267.pdf)
- [PROVEN per secondary sources; primary text not read] Finer bounds: 2^{k−7k^{7/8}} < W*(k) < k³·2^{k−4}. — [Wikipedia, "Arithmetic progression game"](https://en.wikipedia.org/wiki/Arithmetic_progression_game); [Horn et al., Maker–Breaker Rado games](https://cs.du.edu/~paulhorn/pap/radogames.pdf)
- [PROVEN] **Achievement number.** Let s(n) be the largest s for which Maker can claim an s-AP in [n]. Then s(n) = (1+o(1))·log₂n (Beck).
  - Lower bound: Beck's criterion says that if a hypergraph H on vertex set X with all edges of size r satisfies |H| > 2^{r−3}·Δ₂(H)·|X|, Maker wins. This gives s(n) ≥ (1−o(1))·log₂n.
  - Upper bound: Erdős–Selfridge (JCTA 14 (1973) 298–301) gives s(n) < 2·log₂n + 1.

  — [Krivelevich, "Positional Games", ICM 2014](https://www.math.tau.ac.il/~krivelev/ICM14.pdf)
- [PROVEN, my derivation from Erdős–Selfridge] [N] contains about N²/(2(k−1)) k-APs. So Breaker wins whenever N² < (k−1)·2^k, which gives W*(k) ≳ √(k−1)·2^{k/2}. Beck's 2^{k−o(k)} doubles that exponent.
- [PROVEN] **Biased (1:t) version.** If Player 2 takes t integers per turn, W_t(k)^{1/k} → t+1, with (t+1)^{k−7k^{8/9}} < W_t(k) ≤ 4k³(t+1)^{k−2}. — [Sim–Wan Ruzali–Wong–Ho, Indian J. Pure Appl. Math. 57 (2026) 1282–1302](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol57_2026_4_ART07.pdf)
- [PROVEN] **Generalized van der Waerden game** with fast winning strategies. — [Alpert et al., INTEGERS 26 (2026) #A40; arXiv:2309.11367](https://math.colgate.edu/~integers/aa40/aa40.pdf)
- [PROVEN] **Avoider–Enforcer games** (the misère form of Maker–Breaker) have a threshold-bias theory with non-monotone pathologies. Taking more elements can help a player, contrary to intuition. — [Hefetz–Krivelevich–Szabó, JCTA 114 (2007) 840–853](http://page.mi.fu-berlin.de/szabo/positional.html)
- I found no AP-specific Avoider–Enforcer results (gap).
- [HEURISTIC] Beck's probabilistic-intuition paradigm (Beck 1994, CPC 3, 13–26, as listed in Krivelevich's references) is that strategic game outcomes mimic random play. Here the game thresholds (log₂N; 2^k) are at the random scale, while the adversarial extremal problem r₃ is far from random (A6). #142 belongs to the regime where clever structure, not randomness or strategy, is extremal.
- [SPECULATION, no literature found] A game that encodes r₃ directly: a **biased (1:b) Avoider–Enforcer 3-AP game** on [N], with Avoider taking 1 element per turn and Enforcer b. Avoider ends with about N/(b+1) elements. If that exceeds r₃(N), she must contain a 3-AP whatever she does. So the threshold bias satisfies b* ≥ N/r₃(N) − 1 ≈ exp((log N)^{θ*}).
  - Whether Avoider can survive at bias C·N/r₃(N) is a "strategic r₃" question. It asks whether near-extremal 3-AP-free sets can be built online against interference.
  - The answer would separate "rigid" extremal structures (Behrend spheres need global coordination) from "robust" ones.
  - Caution: Avoider–Enforcer monotonicity pathologies apply, so strict and monotone rules must be distinguished.

**4.2 Communication and nonlocal games**
- [PROVEN] **Chandra–Furst–Lipton (STOC 1983).**
  - In the 3-player NOF Exactly-N problem, each player sees the other players' numbers in [N] but not their own. They must decide whether the three numbers sum to N.
  - Behrend's construction gives an O(√log N)-bit protocol; the trivial protocol uses log N bits.
  - CFL observed that Exactly-N is nearly equivalent to the corner-free set problem in [N]².

  — [JLLOS, ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047/download/)
- [PROVEN] **Jaber–Liu–Lovett–Ostuni–Sawhney (arXiv:2504.07006; FOCS 2025).** Corner-free sets satisfy |A| ≤ |G|²·exp(−(log|G|)^{Ω(1)}). Hence any nondeterministic 3-NOF protocol for Exactly-N needs Ω((log N)^{Ω(1)}) bits, up from the previous Ω(log log log N) (Shkredov's corners bound via CFL). They also get the first reasonable bounds for 3-dimensional corner colourings and 4-player Exactly-N. — [ECCC TR25-047](https://eccc.weizmann.ac.il/report/2025/047/); [FOCS 2025](https://www.computer.org/csdl/proceedings-article/focs/2025/713200c027/2dXXZ9CRDBm); [Jaber–Lovett–Ostuni, ECCC TR24-170](https://eccc.weizmann.ac.il/report/2024/170/download/)
- [PROVEN] **Explicit randomized-versus-deterministic separations** built on Kelley–Meka ideas:
  - Kelley–Lovett–Meka (STOC 2024): Ω(n^{1/3}) for an explicit 3-player function with constant randomized cost.
  - Kelley–Lyu improved this to Ω(n^{1/2}).
  - Neither applies to Exactly-N itself.

  — [JLLOS HTML](https://arxiv.org/html/2504.07006v2)
- [PROVEN] Leading-term improvements for Exactly-N and corners: Linial–Shraibman (2021), Green (2021), and Hambardzumyan et al. for k > 3 (the first improvement since Rankin 1961). These came from viewing the problem through explicit protocols. — [ITCS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2024.58)
- [HEURISTIC] The "is Behrend sharp?" family of questions is now literally a question about a 3-player game's information complexity: (log N)^{c} ≤ D(Exactly-N) ≤ O((log N)^{1/2}). This lets protocol-design intuition (shared information, explicit strategies) attack the *lower-bound construction* side. That is how Linial–Shraibman improved the corners constant.
- [UNVERIFIED details] Kelley–Meka cite Braverman–Khot–Minzer, "Parallel repetition for the GHZ game: exponential decay" (CoRR abs/2211.13741), as a computer-science use of additive combinatorics. The GHZ game is a nonlocal game; the precise link to 3-AP-type structure was not read. — [Kelley–Meka bibliography](https://arxiv.org/abs/2302.05537)

**4.3 Minimax, Hahn–Banach, dense models and transference**
- [PROVEN] **Gowers, "Decompositions, approximate structure, transference, and the Hahn–Banach theorem"** (arXiv:0811.3103, 2008; DOI 10.1112/blms/bdq018). The finite-dimensional Hahn–Banach theorem gives short proofs of decomposition, structure and transference theorems, including a key step of Green–Tao. Reingold–Trevisan–Tulsiani–Vadhan found a similar proof independently. — [arXiv:0811.3103](https://arxiv.org/abs/0811.3103)
- [PROVEN] **Reingold–Trevisan–Tulsiani–Vadhan, "Dense subsets of pseudorandom sets"**, FOCS 2008 pp. 76–85, DOI 10.1109/FOCS.2008.38; ECCC TR08-045. — [IEEE](https://www.computer.org/csdl/proceedings-article/focs/2008/3436a076/12OmNBqdr6s); [PDF](https://people.seas.harvard.edu/~salil/research/pseudodense-focs.pdf)
- [UNVERIFIED wording] The common description of the RTTV proof as proceeding via von Neumann's min-max theorem is from memory; the fetched abstract does not say it.
- [PROVEN] Hahn–Banach separation also appears in Gowers' 2015 survey (Prop. 3.8): a quadratic-form certificate exists exactly when the Hilbert-space version of Erdős's discrepancy problem holds. This is a duality between "no counterexample" and "a certificate exists". — [Gowers 2015 §3](https://arxiv.org/abs/1509.03421)
- [UNVERIFIED, from memory] Yao's minimax principle plus Behrend-type graphs gives super-polynomial query lower bounds for testing triangle-freeness (Alon 2002). This is a minimax use of Behrend's construction. Cross-link 07.
- [HEURISTIC] For r₃ in [N] (the dense setting) transference is not needed. But Kelley–Meka's "spreadness" is literally a no-profitable-deviation condition: no density increment onto any large structured container. Duality then says either a structured witness exists (an increment) or the set behaves randomly (many 3-APs). This is the minimax shape of every density-increment proof.

**4.4 A "Constructor vs Prover" zero-sum framing** [SPECULATION, my framing]
- Constructor picks a 3-AP-free A ⊆ [N]. Prover picks a certificate strategy from a class 𝒞, for example Bohr-set density increments with given rank and size losses. Prover's guarantee is the bound on |A| his strategy certifies.
- The true value is r₃(N), and the unrestricted game is "solved" only by an exact computation (cross-link 05).
- The barriers in §2 (F7, A4) say the *restricted* game with 𝒞 = Bohr-set increments has value at most exponent 1/3, perhaps 1/4. Raising Prover's value to 1/2 needs a richer strategy class.
- Behrend's sphere is Constructor's best known pure strategy. EHPS showed Constructor's "no wrap-around" restriction was self-imposed.
- The minimax theorem implies dual certificates exist for each fixed N. Linear programming over the 3-AP hypergraph is useless here: x ≡ 2/3 is feasible, with value 2N/3. Hierarchy certificates (SDP, Lasserre, flag-algebra style) are exponentially large. **The proof-complexity version of #142 is itself unexplored, as far as I found.**

**4.5 Prize economics and research attention**
- [PROVEN] erdosproblems.com/prizes lists: 2 problems at $10,000, 1 at $5,000, 10 at $1,000, 32 at $500 … and 1,107 problems at $0, with total prize value $59,733. #142 shows $10,000, so it is in the top tier. — [erdosproblems prizes](https://www.erdosproblems.com/prizes)
- [UNVERIFIED] The identity of the other $10,000 problem was not checked.
- [UNVERIFIED by me] Per the coordinator's brief, Erdős offered $1,000 in [Er97c] but $10,000 in [Er81]; in 1997 the amount was lower. Either the problem varied (order of magnitude versus asymptotic formula) or the amounts are inconsistent. Cross-link 01.
- [UNVERIFIED] Who currently honours Erdős prizes was not established.
- [HEURISTIC] $10,000 is negligible next to the expert-years such a proof would take. The real currencies are priority and prestige. The 2023 breakthrough came from computer scientists, whom Quanta presented as intellectual outsiders to additive combinatorics. — [Quanta 2023](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321)
  - Attention flows to tools with spillovers: Kelley–Meka methods quickly reached corners, skew corners, NOF complexity and Ramsey problems over F₂ⁿ (Bloom–Sisask mention Hunter–Pohoata).
  - Semantic Scholar shows: Kelley–Meka 103 citations, Bloom–Sisask exposition 38, Bloom–Sisask improvement 44, EHPS 24, Raghavan 9 (snapshot date unclear). — [Semantic Scholar](https://www.semanticscholar.org/paper/Improved-Bounds-for-3-Progressions-Raghavan/6bfacf2125ea2e3f68f20f4dfe2f6a1d60604c70)
- [PROVEN facts] **AI attention case study, Oct 2025.**
  - OpenAI staff claimed that GPT-5 had found solutions to 10 previously unsolved Erdős problems (paraphrase).
  - Bloom, the site's maintainer, said this badly misrepresented what happened. GPT-5 had found existing papers he was unaware of; "open" on the site only means he knows of no solution.
  - The posts were deleted or edited.

  — [TechCrunch, 19 Oct 2025](https://techcrunch.com/2025/10/19/openais-embarrassing-math/); [Bloom on X, 17 Oct 2025](https://x.com/thomasfbloom/status/1979254235075059732); [r/math summary](https://www.reddit.com/r/math/comments/1ob2v7t/ai_misinformation_and_erdos_problems)
- [HEURISTIC] For #142, being "open" is robust: nobody claims an asymptotic formula. The incentive hazard is in *partial-progress* claims, with AI agents rewarded for novelty and humans for priority. The bottleneck has shifted from search to verification.

**4.6 Parallel multi-AI research as a coordination game ("corecursive deduplication")** [HEURISTIC/SPECULATION; cited theory is PROVEN only within its own models]
- **Players and payoffs.** The players are Astra/GPT, Fable/Opus/Claude subagents, Neon/Gemini and OpenCode open-weight models. The team's payoff is roughly the coverage of *distinct true* findings, plus verification value, minus cost. Duplicating work adds verification value only if errors are independent.
- **Correlation.** Shared training corpora and the same retrieval tools (Firecrawl, Tavily, Parallel, Wikipedia) correlate errors. Kleinberg–Raghavan show that "algorithmic monoculture" can lower welfare even when each shared algorithm is individually more accurate. — [PNAS 118(22) e2018340118 (2021)](https://www.pnas.org/doi/full/10.1073/pnas.2018340118)
- **Diversity.** Hong–Page: in their model, teams of diverse problem solvers beat teams of the best individuals. — [PNAS 101(46):16385–16389 (2004)](https://pnas.org/content/101/46/16385). Critiques of the generalisation exist; I did not fetch them (Thompson 2014 is from memory).
- **Herding equilibrium.** Without coordination, every agent's best response is the most salient sources (Kalai, Green, Quanta, Wikipedia). That causes herding and duplicated, correlated errors. The fixed scope assignment in this workflow is the correct remedy.
- **A deduplication protocol consistent with "keep all gaps":**
  1. Key each claim by a canonical ID: arXiv ID, *version*, theorem number, DOI.
  2. Normalise mathematical forms: log base, whether constants are natural-log, the exact log log power.
  3. Deduplicate equal claims; **never merge contradictory claims**. Keep each contradiction as its own record.
  4. Count only *independent* provenance. A claim repeated by five agents from one Wikipedia sentence counts as one source. This blocks "citation laundering" (the Woozle effect).
- **Recursion hazard ("corecursive").** Each agent consumes others' outputs, so one hallucination can become a fixed point. Each agent should therefore reverify primary sources at least once.
- **Concrete hazards found in this scope** (all listed under Contradictions):
  - version drift in Bloom–Sisask (1/11 in v1, 1/12 in v3);
  - Raghavan's abstract and theorem disagreeing on the log log power;
  - constants stated in different log bases;
  - a garbled Wikipedia sentence;
  - an AI-written digest turning Bloom–Sisask's statement of a target (exponent 1/2) into a claim about the prevailing expectation;
  - Kalai attributing exponent 1/11 to Kelley–Meka;
  - the Rankin exponent 1/(k(k−1)) versus 1/⌈log₂k⌉.

### Inferences
- [HEURISTIC] Game theory contributes the clearest reformulation (the Exactly-N gap from (log N)^{c} to (log N)^{1/2}) and a conceptual contrast (strategic and random thresholds versus non-random extremal sets). It gives no evidence about the truth of H1 versus H2.
- [SPECULATION] The biased Avoider–Enforcer 3-AP game is an unexplored, testable "strategic r₃" whose threshold is at least N/r₃(N). It could be studied computationally for small N, with the inductive caveats of §5.
- [HEURISTIC] For the multi-AI effort, the efficient equilibrium is: diverse scopes, shared canonical claim keys, contradictions preserved, independence-weighted provenance. The inefficient one is herding on the same five web pages.

### Gaps
- Beck's book (*Combinatorial Games: Tic-Tac-Toe Theory*, CUP 2008) was not accessed.
- No AP-specific Avoider–Enforcer achievement numbers were found.
- The primary text of Beck 1981 (beyond the abstract) was not read.
- The details of the link to the GHZ game are unverified.
- The current payer of Erdős prizes is unknown.
- The other $10,000 problem was not identified.
- Thompson's critique of Hong–Page was not fetched.
- No literature was found on proof complexity or certificate hierarchies for r₃.

---

## 5. Inductive-reasoning risks: what small-N data can and cannot support

### Takeaway
Small-N data cannot discriminate any of the hypotheses in §3.
- Exact values of r₃(N) are known only for N ≤ 211.
- At feasible N the competing forms differ by a factor of order 1.
- The upper-bound constants are unspecified (some c > 0), so the upper bounds cannot even be evaluated numerically.
- Behrend's construction loses to the trivial base-3 set until roughly N ≈ 10^{16}–10^{18}.
- The best-fitting simple model on small N is a power law, which is *provably wrong* asymptotically.

### Cited Findings
- [PROVEN] OEIS A003002 has a b-file for n = 0…211 (Fausto A. C. Cariboni); Dybizbański (2012) computed the first 120 terms. A 2026 cs.LO preprint on computing r₃(N) is listed there: Ergezer, arXiv:2606.04016 (not read). — [OEIS A003002](https://oeis.org/A003002)
- [PROVEN] Gasarch–Glenn–Kruskal's empirical survey computed sz(n) for n ≤ 186. It also studied *when* the asymptotically better constructions actually produce larger sets. — [Gasarch et al., survey II](http://www.cs.umd.edu/~gasarch/BLOGPAPERS/3apsurvey.pdf)
- [PROVEN] Quanta reports that Behrend's set has 171 elements at N = 10⁵ and 586 at N = 10⁶. — [Quanta 2023](https://www.quantamagazine.org/surprise-computer-science-proof-stuns-mathematicians-20230321)
- [PROVEN, my count] The base-3 digit set ({0,1} ternary digits) beats this by a wide margin. All 2¹¹ = 2048 such numbers are at most 88,573 < 10⁵, and all 2¹³ = 8192 are at most 797,161 < 10⁶. That is roughly 12× and 14× Behrend's sizes.
- [HEURISTIC computation, leading terms only, numerology.py] The Behrend shape N·e^{−2.3548√(ln N)} overtakes N^{0.6309} only near ln N ≈ 40.7, i.e. N ≈ 10^{17.7}. EHPS's 2.2200 moves this to N ≈ 10^{15.7}. Lower-order factors shift these points.
- [HEURISTIC computation, numerology.py] Fits to the A003002 values for 10 ≤ n ≤ 77 (78 terms as displayed on OEIS):

  | Model for ln d(N) | RMSE in ln d |
  |---|---|
  | b − c·(ln N)^{1/2} | 0.0426 |
  | b − c·(ln N)^{1/6} | 0.0446 |
  | b − c·(ln N)^{1/9} | 0.0450 |
  | b − c·ln ln N | 0.0458 |
  | power law, d ∝ N^{α−1} with α ≈ 0.68 | **0.0406 (best)** |

  - The best fit is the power law, which is impossible asymptotically: Behrend gives r₃(N) = N^{1−o(1)}.
  - Extrapolated to N = 10^{100}, the models predict log₁₀ d(N) of −7.2, −3.3, −2.9, −2.4 and −31.9 respectively. They are indistinguishable on the data and differ by nearly 30 orders of magnitude when extrapolated.
- [PROVEN arithmetic] Size of the competing quantities, natural logs:

  | N | ln N | (ln N)^{1/2} | (ln N)^{1/6} | (ln N)^{1/9} | (ln N)^{1/12} |
  |---|---|---|---|---|---|
  | 10² | 4.6 | 2.15 | 1.29 | 1.18 | 1.14 |
  | 10^{100} | 230 | 15.2 | 2.48 | 1.83 | 1.57 |
  | 10^{10⁶} | 2.3×10⁶ | 1517 | 11.5 | 5.1 | 3.4 |

  With unknown constants c, all of these are compatible with any finite data set.
- [PROVEN] Two cautionary examples from close relatives of the problem:
  - Gowers 2015: sequences of length 1124 with discrepancy 2 exist. It is hard to imagine a proof that discrepancy grows that does not also "prove" the false claim that length-1000 sequences have discrepancy at least 3. — [Gowers 2015 §3.1](https://arxiv.org/abs/1509.03421)
  - Green's list: the guess W(3,r) ≤ r² first fails at r = 24. — [Green, 100 Open Problems](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)

### Inferences
- [HEURISTIC] What small-N data **can** support:
  - sanity checks of elementary inequalities (all passed: subadditivity, quasi-monotonicity, product inequality);
  - discovery of *structural motifs* in exact extremal sets (cross-link 09);
  - finite-field analogues where the exponent is visible at small n.
- [HEURISTIC] What small-N data **cannot** support: any claim about θ*, any claim about c*, or the "trend" of r₃(N)/N.
- [HEURISTIC] Upper-bound theorems with unspecified constants give no numerical information at any computable N. Even the claim "the Kelley–Meka bound beats N/log N at N = 10^{100}" cannot be checked without explicit constants.
- [HEURISTIC] Extrapolating the *sequence of exponents* (1/12 → 1/9 → 5/41 claimed → 1/6) toward 1/2 is another inductive trap. Each step came from a different technical idea, and experts predict a paradigm barrier at 1/3 (§2 F7).

### Gaps
- No explicit-constant version of any quasipolynomial upper bound was found. Whether one exists is unknown.
- I did not fetch the A003002 b-file for n = 78…211, and I did not repeat the fits on the full data.
- I did not check best-known lower bounds for N between 10³ and 10¹⁸ (cross-link 05).

---

## Gaps, holes and blindspots
1. **Final 2009 poll numbers.** They exist only as an image in Kalai's 2024 post. Only the 4 Apr 2009 interim tally was read.
2. **Gowers' 2009 assertions** referred to by Kalai were not located.
3. **Missing expert statements.** No explicit statement of belief about Behrend's sharpness was found from Sanders, Sah, Peluse, Sauermann (beyond EHPS), Kelley or Meka (beyond the paper), or Tao (beyond Quanta). No talk slides or interviews were found.
4. **erdosproblems.com/142 forum** returned HTTP 403. Its comment and "Looks difficult" reactions are unverified by me.
5. **Raghavan arXiv:2603.27045** has not been confirmed as refereed or independently verified. The power of log log N in the statement is inconsistent between abstract and theorem.
6. **Bloom–Sisask exposition.** The reason the exponent changed from 1/11 (v1, Feb 2023) to 1/12 (v3, May 2025) is unknown: a withdrawn improvement or a correction.
7. **arXiv:1408.2568** (Conlon's evidence link) was not identified or read.
8. **Peluse's "twenty years on" survey** (arXiv:2312.08100) was not read. It may contain views on how well finite-field models predict the integer case.
9. **No theorem** bounds the exponent of Behrend-type or torus-product constructions from below over *all* such constructions, i.e. there is no "anti-super-Behrend" barrier. Its absence is itself a blindspot.
10. **The "ideal increment" heuristic (F6) and the 1/3-barrier reconstruction (F7)** are my own. Whether they are folklore is unverified. They are numerology, not proofs.
11. **Game literature.** Beck's book was not read. There are no AP-specific Avoider–Enforcer results, and the biased Avoider–Enforcer 3-AP game (threshold ≥ N/r₃(N)) is, as far as I found, unexplored.
12. **The GHZ-game link** (Braverman–Khot–Minzer) and the RTTV "min-max" wording are unverified.
13. **The Yao-minimax / property-testing lower bound** via Behrend (Alon 2002) is unverified (from memory).
14. **Prize questions.** The current payer is unknown. The other $10,000 problem is unidentified. Erdős's $1,000 ([Er97c]) versus $10,000 ([Er81]) is unexplained.
15. **No explicit-constant upper bound** was found, so upper bounds are numerically vacuous at feasible N.
16. **Small-N fits** used only n ≤ 77, not the full b-file (n ≤ 211).
17. **No reference-class base rate** was found for "long-standing constructions sharp in exponent".
18. **Proof complexity and certificate hierarchies** for r₃(N), as a minimax or duality lens, are unexplored in what I found.
19. **Self-referential blindspot.** My credences come from a model trained on the same expert literature they summarise. They are not independent evidence. Retrieval also favours highly cited, mainstream statements: people rarely publish "I think the conjecture is false" without a construction, which biases the visible opinion record toward consensus.
20. **H3 is not excluded.** No known inequality rules out an oscillating exponent (§3 Inferences). Exploring whether finer structure (e.g. self-similarity of extremal sets) could rule it out was not attempted.
21. **The k ≥ 4 analogue of the belief question** (is Rankin sharp?) was only glimpsed via Kalai's comments (cross-link 04). In particular, Rankin's exponent is 1/2 for *both* k = 3 and k = 4, since ⌈log₂3⌉ = ⌈log₂4⌉ = 2. So at the exponent level, belief in "sharp constructions" says nothing about Erdős's r₃/r₄ → 0 question.
22. **Quanta-type coverage of EHPS (2024) or Raghavan (2026)** was not searched.
23. **Linial–Shraibman 2021 and Green 2021 corner constructions**: exact constants not looked up.

## Contradictions / disputed points
1. **Kelley–Meka exponent quoted as 1/11 or 1/12.**
   - The Kelley–Meka paper (Thm 1.2), Bloom–Sisask v3, EHPS and Raghavan all give 1/12.
   - Kalai (2024) says the Kelley–Meka proof gave 1/11, and Guo's notes attribute 1/11 to the Bloom–Sisask exposition.
   - The source is the **Bloom–Sisask exposition v1 abstract (14 Feb 2023), which claims 1/11**, while v3 (13 May 2025) claims 1/12. This is version drift, reason unknown. — [v1](https://arxiv.org/abs/2302.07211v1); [v3](https://arxiv.org/abs/2302.07211); [Kalai 2024](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii); [Guo notes](https://guoj.org/research/roth-theorem.pdf)
2. **Raghavan's log log factor.** The abstract has (log log N)^{−1}; Theorem 1.4 in the v3 PDF has (log log N)^{−1/6}; the v2 HTML Theorem 1.4 has (log log N)^{−1}. Wikipedia quotes −1/6 and the GEWU page quotes −1. Both forms give exponent 1/6 − o(1). — [Raghavan](https://arxiv.org/abs/2603.27045); [Wikipedia](https://en.wikipedia.org/wiki/Roth%27s_Theorem_on_Arithmetic_Progressions)
3. **The expected 1/7 ceiling versus 1/6.** Bloom–Sisask (v3, May 2025) expect 1/7 to be about as far as the Kelley–Meka methods go. Raghavan (Mar 2026) reached 1/6 − o(1) with an iterated variant of the same sifting. The prediction was either falsified, or iterated sifting counts as the kind of substantially new idea they said would be needed. This is disputed by interpretation.
4. **Was Behrend's constant believed sharp?**
   - Green (JLMS 2026) says he might have speculated that it was.
   - Kalai (2024) doubts anyone regarded 2√2 as the truth.
   - Wikipedia says that, after 70 years without improvement, Behrend's set is *conjectured* asymptotically close to optimal.

   These are different claims: one about the constant, one about the shape.
5. **The Rankin exponent.** Elkin's remark relayed by Kalai has 1/(k(k−1)). Hunter's correction, consistent with Hambardzumyan et al. and Green JLMS 2026, has 1/⌈log₂k⌉. — [Kalai 2024 comments](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii); [ITCS 2024](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.58/LIPIcs.ITCS.2024.58.pdf)
6. **Constants in different log bases.** The constant "2.667" (Kalai, base 2) is EHPS's C = 2√(log₂(24/7)) and equals Green's "2.218" (natural log). "2.828" (base 2) equals "2.355" (natural log, written 2√(log 4) by Croot–Lev–Pach). The Croot–Lev–Pach survey's rendering of the EHPS constant, "2√(log(24/7)·log 2)", is correct only if the first log is base 2 (possibly a subscript lost in extraction). Read with both logs natural, it gives 1.85, which is wrong. — [CLP survey](https://math.haifa.ac.il/seva/Papers/CapsetSurvey.pdf); [Green JLMS](https://ora.ox.ac.uk/objects/uuid:6a36bf38-fd56-449e-b21a-6fd36bb4e6a4/files/r8p58pg48j)
7. **A garbled Wikipedia sentence.** The Roth's theorem article adds that, if Behrend's set is close to optimal, the Kelley–Meka bound would prove this (paraphrase). Kelley–Meka gives exponent 1/12 and cannot prove that exponent 1/2 is optimal. — [Wikipedia](https://en.wikipedia.org/wiki/Roth%27s_Theorem_on_Arithmetic_Progressions)
8. **An AI-written digest's misattribution.** The GEWU magazine page presents Bloom–Sisask as stating the prevailing expectation that the truth is Behrend-shaped. What Bloom–Sisask actually said is that exponent 1/2 is the ultimate goal, and that it looks distant. A target is not a belief about the truth. This is drift from a likely AI-written secondary source. — [GEWU page](https://magazine.gewu-lab.ai/problems/math-auth-ee3a54941d91f38d37aa); [Bloom–Sisask v3](https://arxiv.org/abs/2302.07211)
9. **Whether Kelley–Meka resolved r₃.** Some commentators say yes; Green explicitly disagrees. — [Green, Problem 9](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
10. **What the related equations show.** Kalai (2011) said matching bounds for related equations would strongly support Behrend. Gowers (2015) says this is weak evidence, because convolutions of more functions are smoother. Bloom (2011) says the then-known results needed six or more variables. — [MathOverflow 64211](https://mathoverflow.net/questions/64211/roths-theorem-and-behrends-lower-bound); [Gowers 2015](https://arxiv.org/abs/1509.03421)
11. **Erdős's prize amount** for this problem: $1,000 in [Er97c] versus $10,000 in [Er81], per the brief (cross-link 01).
12. **My own caught error, recorded as an instructive false inference.** I first reasoned that the Ellenberg–Gijswijt bound (c_p ≈ 0.841) would cap the EHPS/Behrend paradigm's constant, because EHPS work in products of cyclic groups. This is **false**. Products of cyclic groups of distinct prime-power orders are cyclic (Chinese remainder theorem), and in Z/MZ Behrend shows there is no power saving. A uniform finite-field-type cap would contradict Behrend for highly composite M. Finite-field intuition can mislead in exactly this way.

## Weird, opposite and distorted angles in this scope
- **The numerology works in reverse.** The closer the bounds look on a log log scale, the more deceptive they are. At N = 10^{100}, exponents 1/2 and 1/6 differ by a factor of about e^{12}, and the unspecified constants could swamp even that. Green's remark about the problem's numerology is the authoritative version of this point.
- **The "best" construction is the worst at every humanly reachable N.** Behrend's set loses to the trivial base-3 set by a factor of 12–14 at N = 10⁵–10⁶, and only wins beyond roughly 10^{16}–10^{18}.
- **The best-fitting small-N model is provably false.** A power law fits n ≤ 77 best, yet r₃(N) = N^{1−o(1)}.
- **Both sides are "ideal".** Behrend's dimension √(log N) ≈ log(1/δ) is exactly the budget of an idealised density-increment proof (F6). The extremal example and the perfect proof would meet at exponent 1/2. That is either deep or a coincidence of numerology.
- **Stuckness is unreliable on both sides.** Every recent "stuck" belief was falsified: Bourgain's 1/2, Bloom–Sisask 2020, Behrend's constant, the 1/7 limit. "Behrend is sharp" is the one stuckness belief still standing.
- **Theorems about methods, not about the truth.** The strongest negative statements in the field are barriers to *proof methods* (1/3 or 1/4 for Bohr-set increments; JLLOS's techniques cannot approach 1/2). They constrain how H1 could be proved, not whether it is true.
- **The question has become a communication-game question.** "Is Behrend sharp?" for corners is the same as asking how many bits three players with numbers on their foreheads need to check whether their numbers sum to N. Computer scientists suspect the protocol can be improved, i.e. that Behrend is not sharp for corners.
- **Positional games versus extremal sets.** Strategic play mimics random play (Beck's thresholds sit at the random scale), but extremal 3-AP-free sets are as far from random as anything in combinatorics.
- **Strategic r₃ (unexplored).** In the biased Avoider–Enforcer 3-AP game the threshold bias is at least N/r₃(N). The open question is whether Behrend-like rigidity survives an adversary who takes elements away.
- **Exponent-blindness for k = 3 versus k = 4.** Rankin's construction gives exponent 1/2 for both k = 3 and k = 4. Before EHPS it even gave the same constant 2√2. So the best known lower bounds for r₄ are just those for r₃. Erdős's question whether r_k/r_{k+1} → 0 is invisible to "sharp-construction" beliefs at k = 3.
- **The history of the bounds looks like a density increment.** Each paper raises the previous exponent by a constant factor at some cost in technique: 1/12 → 1/9 (×4/3) → 1/6 (×3/2). By the field's own barrier heuristics, this "iteration" should stop near 1/3 unless the container class changes.
- **Version drift as an "uncanny valley".** The same paper (Bloom–Sisask's exposition) claims 1/11 in v1 and 1/12 in v3, and blogs and notes still carry 1/11. AI-written digests (GEWU) produce fluent, almost-right paraphrases that turn targets into beliefs. These are near-truths that slip past casual checks.
- **The meaning of "open".** erdosproblems "open" means the maintainer knows no solution, not that none exists. For #142 this is robust, but the October 2025 GPT-5 episode shows how literature search can be relabelled as problem-solving.
- **The prize was lowered over time** ($10,000 in [Er81] versus $1,000 in [Er97c], per the brief). Read naively as a price signal, Erdős judged the problem *easier* or *less valuable* later, the opposite of what one would expect. More likely the amounts refer to different formulations.
- **Independence** [SPECULATION]. θ* = 1/2 is an arithmetical statement about a computable function. Nothing suggests it is independent of standard axioms, but nothing rules it out either (cross-link 08a).
- **The opposite question.** Instead of asking whether Behrend is optimal, ask which *upper-bound* proof is optimal. Bloom–Sisask and JLLOS both effectively say their own methods are not it, and Kelley–Meka regard a Bohr-set version as the proper proof. The field has a theory of which proofs are right before it has a theory of which answer is right.

## Leads not followed (and why)
- **Beck, *Combinatorial Games: Tic-Tac-Toe Theory* (CUP 2008)**: no accessible full text within the tool budget. It might hold Avoider–Enforcer AP results and finer W*(k) asymptotics.
- **Kalai 2009 and 2024 poll images**: images cannot be machine-read here. A human or vision pass on the "roth-poll" image in the 2024 post would give final vote counts.
- **Peluse, arXiv:2312.08100; Wolf, "Finite field models… ten years on"**: likely relevant to how well finite-field analogies predict the integers. Not read for budget reasons.
- **arXiv:1408.2568** (Conlon's link): identification is cheap, but it was skipped once its bearing looked like "related equations" (F3), already covered via Gowers and Green.
- **Linial–Shraibman 2021; Green 2021 (corners/Exactly-N constants); Kelley–Lyu**: belong mostly to scopes 06/07. Their exact constants would help quantify how far "Behrend for corners" has moved.
- **Braverman–Khot–Minzer, GHZ parallel repetition (arXiv:2211.13741)**: possibly a genuine game-theoretic link to 3-AP-type structure. Not read.
- **Alon (2002), property-testing lower bounds via Behrend and Yao's minimax**: from memory only. Cross-link 07.
- **Tao's Mathstodon post** on the AI and Erdős-problems episode (mathstodon.xyz/@tao/115385022005130505): seen only via a Reddit summary.
- **Refereeing status of Raghavan's paper and any follow-ups citing it** (Semantic Scholar shows 9 citations): needs a citation crawl. Scope 02.
- **Ergezer, arXiv:2606.04016** (computing r₃(N), cs.LO): scope 05.
- **erdosproblems forum for #142 and #3** (blocked, HTTP 403): a browser-based or authenticated fetch might work. Scope 10.
- **Statements by Sanders, Sah, Sawhney, Peluse or Tao** in paper introductions, talks or blogs: would need many targeted fetches. Partly covered via JLLOS (Sawhney co-author) and Quanta (Tao).
- **Erdős prize administration after 2020**: scope 01 or 10.
- **Thompson's 2014 critique of Hong–Page; Bikhchandani–Hirshleifer–Welch on information cascades**: relevant to the coordination-game section. From memory only, not fetched.

---
*Scratch computations (ephemeral, session scratchpad): `numerology.py` (fits, numerology table, base-3 crossover, inequality checks) and `probe_poll2.py` (extraction of the 2009 poll text). Their outputs are reproduced above; the scripts are not part of the project folder.*
