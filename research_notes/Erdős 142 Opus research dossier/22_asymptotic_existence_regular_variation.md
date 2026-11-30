# 22 · Does an asymptotic for r_k(N) exist at all? Regular variation, existence of θ_k, and subsequence-only behaviour

Researcher 22 (Opus 5.5). Written 2026-11-30, task date 2026-11-29. Scope: the sub-problem that decides whether #142 can have a positive answer at all, and a novelty and strengthening check of the dossier's log-density results. Cross-links: 08a (levels H1–H7), 08b (beliefs), 06 (analogues), 09 (structure), 91 (SP-33, SP-34, SP-48), X_other (O1, O1′, N02), C2 (Prop G), 90 (R2 Q4), SCALE_COMPARISON.md, Pollard–Codex manuscript.

**Tags.**
- [PROVEN]: a cited theorem, or a short proof written out here and marked "derived here". Derived proofs are unrefereed and need an independent check.
- [CONSENSUS], [HEURISTIC], [SPECULATION], [UNVERIFIED]: as in the dossier.
- [COMPUTED here]: numerics run in this lane, with parameters given.
- [OBSERVED]: read off data.

**Notation.** Logs are natural unless stated otherwise.
- r = r_k, with k ≥ 3 fixed.
- ρ(N) = r(N)/N is the density.
- h(N) = log(N/r(N)) is the log-saving.
- θ_k = lim log h(N)/log log N, if the limit exists (08a).
- D(N) = log(2r(N)/r(2N)) = h(2N) − h(N) ∈ [0, log 2] is the doubling defect.
- B_ε = {N : r(2N) ≤ (2−ε)r(N)} = {N : D(N) ≥ −log(1−ε/2)} is the dossier's set of "bad doubling scales". Also B′_η = {N : D(N) > η}.
- RV means regular variation of index 1: r(λN)/r(N) → λ for every fixed λ > 0. This is 08a's intermediate level and X_other's "H1".
- α_k = 1/⌈log₂ k⌉ is the Rankin exponent.

**Exact properties used throughout.** All are [PROVEN] and hold for every k ≥ 3.
- (P1) r(N) ≤ r(N+1) ≤ r(N)+1.
- (P2) r(M+N) ≤ r(M)+r(N). Hence r(aN) ≤ a·r(N) for integer a, and ρ(2^j N) ≤ ρ(N) exactly.
- (P3) The digit product r((2M−1)N) ≥ r(M)·r(N) (08a Q6 (c); Pollard–Codex appendix; MOR Lemma 5.1 gives the general form r(m)r(n) ≲ r(mn)).
- (P4) The Behrend–Rankin–O'Bryant lower bound h(N) ≤ C_k(log N)^{α_k}. O'Bryant (arXiv:0811.3057), with log = log₂ and n = ⌈log₂ k⌉: r_k(N) > C·N·2^{−n·2^{(n−1)/2}(log N)^{1/n} + (1/(2n)) log log N}; for k = 3, r_3(N) > N(√360/(eπ^{3/2}) − ε)(2 log N)^{1/4}·4^{−√(2 log N)}. MOR eq. (2) uses the same exponent.

**Fetch and compute log** (2026-11-29/30).
- Read from local copies made by earlier lanes:
  - MOR arXiv:2607.17746v1, `opus-dossier/round2/sources/mor_2607.17746v1.pdf.txt`. The live arXiv page, checked by search on 2026-11-30, still shows only v1 (20 Jul 2026, 30 pages).
  - BLS arXiv:1605.03172 (`bls_1605.03172.pdf.txt`).
  - Pollard–Codex manuscript (`pollard_codex_progression-free-counting.tex`, dated 27 Nov 2026, author line "OpenAI Codex with collaborating AI agents").
  - SCALE_COMPARISON.md.
- Fetched live:
  - Croot–Sisask arXiv:0801.2577 (alphaXiv);
  - Green's "100 open problems" PDF (version dated 2026-01-30);
  - formal-conjectures `ErdosProblems/765.lean` (raw GitHub);
  - search excerpts for FNV, Füredi–Simonovits, Morris–Saxton, FMS, Green 2004, MO 35106, MO 64211, Halburd–Korhonen, Eremenko's survey, Galambos–Seneta, Bingham, Feller and lecture notes.
- Not fetched: the erdosproblems.com forum, because of robots.txt. Its content is taken from lanes 01, 10 and 13, which recorded it from a browser.
- Computation: three Python runs (py 3.12, numpy, piped on stdin, no files written). They are documented in Q4 and use the local b-file `opus-dossier/data/b003002.txt` (r_3 for n ≤ 211).

---

## Q1. Is anything proved, conjectured or remarked about lim r_3(λN)/(λ r_3(N)), or about irregular behaviour of r_k(N) along subsequences?

### Takeaway
I found nothing proved and no published conjecture about the existence of lim r_k(λN)/(λ r_k(N)), i.e. about regular variation of r_k. The only remarks are indirect:
- the counting papers need r_k to be "smooth" and so settle for infinitely many n (BLS 2016/17; MOR 2026);
- an AI manuscript names an explicit regularity hypothesis that would give its result at all lengths (Pollard–Codex, 27 Nov 2026);
- two forum posts doubt that an asymptotic exists at all (Bloom, 17 Jul 2026; user jleng01, 9 Aug 2026).

Unconditionally, the elementary structure gives four facts:
- the limit superior is at most 1 for every integer λ;
- both Matuszewska indices equal 1 (derived here);
- regular variation holds outside a set of scales of logarithmic density 0 (Q4);
- the only possible form of irregularity is a downward "cliff" in the density, never a sustained upward bump (derived here).

### Cited Findings
- [PROVEN] BLS need r to be "smooth" (their quotation marks) to apply their supersaturation Lemma 2.4. They prove the needed condition only for an infinite sequence (Lemma 3.2). They also write that one reason good upper bounds on the count are hard is "our limited understanding of r_k(n)". — [BLS arXiv:1605.03172](https://arxiv.org/abs/1605.03172), local text lines 80–81 and 530–535; IMRN 2017, 6168–6186.
- [PROVEN] MOR, after Proposition 4.1, say the smoothness condition (9) can be guaranteed only for an infinite sequence of n. Since any sampling argument must relate r_A(n) at different values of n, such a hypothesis "seems fundamentally necessary" for their approach. — [MOR arXiv:2607.17746](https://arxiv.org/abs/2607.17746), local lines 672–677.
- [PROVEN] MOR Question 7.1 asks whether Theorem 2.6 holds for k = 3, 4 and whether it holds for all n. The authors believe both answers are positive and say Theorem 2.6 gives ample evidence for the second. They add that the k = 3, 4 obstruction is not only smoothness. Even if r_3(n) = n·exp(−√log n) exactly, hypothesis (9) cannot be guaranteed. — [MOR §7](https://arxiv.org/abs/2607.17746), local lines 1118–1129.
- [UNVERIFIED: AI-written and unreviewed] Pollard–Codex state a sufficient condition for sharp counting at every length: ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1. They add that their average estimate allows sparse upward jumps of f(s) = log(2^s/r_k(2^s)), i.e. downward density cliffs, and so does not establish the condition. — local tex, line 118.
- [UNVERIFIED: AI-written, in-repo] SCALE_COMPARISON.md names "δ(⌊cn⌋)/δ(n) → 1 for every fixed c > 0" (slow variation of the density) as the hypothesis for its all-length comparison, and says establishing it is a further problem. — `SCALE_COMPARISON.md`, line 60.
- [PROVEN] Croot and Sisask prove r_3(N)/N ≤ (3/4)·r_3(M)/M + O((log log N/log N)^{1/4}) with M = ⌊(log p/log log p)^{1/16}⌋, where 2N < p < 4N, and call r_3(N)/N "asymptotically decreasing". This is a *forced decrement* between vastly separated scales. It says nothing about smoothness between nearby scales. They use κ := lim sup r_3(N)/N, not a limit. — [arXiv:0801.2577](https://arxiv.org/abs/0801.2577), §3.
- [PROVEN] Green's "100 open problems" (2026-01-30), Problem 9, lists open questions on r_k: (i) r_3 ≪ N(log N)^{−10} (solved); (ii) r_5 ≪ N(log N)^{−c}; (iii) r_4(F_5^n) ≪ N^{1−c}. None of the excerpted items asks about regularity or existence of an asymptotic. — [Green PDF](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf). The fetch returned excerpts only, so this is not a full-text check.
- [PROVEN] erdosproblems lists one forum comment on #142, from jleng01 at 20:35 on 9 Aug 2026. It asks whether there is good reason to expect an asymptotic at all, rather than "merely one on a subsequence" of N. Posting is now suspended. — [forum/thread/142](https://www.erdosproblems.com/forum/thread/142), as recorded in lanes 01 (line 130), 10 (line 310) and 13 (line 139); not re-fetched here.
- [PROVEN] Bloom posted on #142 on 17 Jul 2026 (Miscellaneous thread), as summarized by lane 10:
  - "basically impossible, for man or machine";
  - no reason to expect such an asymptotic to exist;
  - the order of magnitude is probably what Erdős meant;
  - $10,000 will remain unclaimed.

  — [TFBloom posts](https://www.erdosproblems.com/forum/user/TFBloom?all_posts=1), via 10_formalization_ai_and_database.md lines 340–346; not re-fetched.
- [PROVEN] Classical regular-variation criteria:
  - Feller, Vol. II §VIII.8: a monotone U is regularly varying iff U(tx)/U(t) converges on a dense set to a limit that is finite and positive on some interval.
  - The companion lemma: if a_n → ∞, b_{n+1}/b_n → 1 and b_n·U(a_n x) → h(x) on a dense set, then h is a power.
  - Kendall's theorem (BGT Th. 1.9.2): convergence along a sequence x_n with x_{n+1}/x_n → 1 suffices, for measurable or Baire f.
  - BGT §1.9: for *non-monotone* sequences, c_{kn}/c_n → 1 for all integers k does **not** imply slow variation (Galambos–Seneta 1973 example). For monotone c_n it does (de Haan 1970; BGT §1.10). BGT Prop. 1.10.1 (Landau 1911): a monotone ℓ with ℓ(cx)/ℓ(x) → 1 for a single c ≠ 1 is slowly varying.

  — [Feller VIII.8 scan](https://gwern.net/doc/statistics/probability/1966-feller-anintroductiontoprobabilitytheoryanditsapplications-2.pdf); [lecture notes, Lemma 1](https://www.math.u-szeged.hu/~kevei/tanitas/1819regvar/RegVar_notes.pdf); [Bingham 2015, Kendall's theorem](http://www.emis.mi.sanu.ac.rs/EMIS/journals/PIMB/111/n111p161.pdf); [BGT excerpt (online scan)](https://djvu.online/file/Huuf4yjbatLuP); [Galambos–Seneta, PAMS 41 (1973)](https://www.ams.org/journals/proc/1973-041-01/S0002-9939-1973-0323963-5/S0002-9939-1973-0323963-5.pdf).

### Inferences
- [PROVEN, derived here] **Both Matuszewska indices of r_k equal 1, so r_k is O-regularly varying.**
  - By (P2), r(λx)/r(x) ≤ ⌈λ⌉ for λ ≥ 1, so the upper index is ≤ 1.
  - By (P3), with M = ⌊(λ+1)/2⌋, r(λx) ≥ r(M)·r(x). Since r(M) = M^{1−o(1)}, the lower index is ≥ 1.
  - Equal indices do **not** imply RV; x(2 + sin log x) is the standard counterexample.
  - So "regularity up to constant factors" is free, and the open content of RV is entirely at precision 1 + o(1).
- [PROVEN, derived here] **Doubling regularity is equivalent to full regular variation.** Suppose r(2N)/r(N) → 2 along all N. Fix an integer q.
  - By (P2), r(2^j N) ≤ ⌈2^j/q⌉·r(qN), so lim inf r(qN)/r(N) ≥ 2^j/⌈2^j/q⌉, which tends to q as j → ∞. Also r(qN) ≤ q·r(N). Hence r(qN) ~ q·r(N) for every integer q.
  - Rationals follow, with rounding handled by (P1).
  - Irrational λ follow by monotone sandwiching.

  This is the de Haan/Landau monotone criterion, specialised by subadditivity. Consequence: "is r_k(2N) ~ 2r_k(N)?" *is* the RV question. There is no weaker doubling-only version.
- [PROVEN, derived here] **Any Hardy-field asymptotic forces RV.** Suppose f lies in a Hardy field closed under log/exp composition (e.g. Hardy's L-functions) and r_k ~ f. Then g(t) = log f(e^t) has g′(t) → ρ ∈ [−∞, ∞]. Since r = N^{1−o(1)}, ρ = 1, so f ∈ R_1 and hence r_k ∈ R_1. Contrapositive: exhibiting infinitely many cliffs would refute every Hardy-field answer to #142 at once. This is 08a's "maximally informative negative answer".
- [PROVEN, derived here] **RV, existence of θ_k, and a "nice" formula are logically independent.** Each example below is a hypothetical h within the known window of bounds.
  - RV without θ: h = (log N)^{0.3 + 0.15 sin(log log log N)}. Here dh/d log N → 0, but the exponent oscillates in [0.15, 0.45].
  - θ without RV: the cliff model of Q4, with θ = 1/2 and cliffs at every log₂-scale i².
  - RV and θ = 1/2 but no asymptotic of the form N·e^{−c√log N}: h = √log N·(1 + 0.2 sin log log N).

  All three are implied by a formula N·exp(−c(log N)^θ).
- [PROVEN, derived here] **Irregularity is one-sided.**
  - Along every doubling chain ρ(2^j N) ≤ ρ(N) exactly (P2). So log-periodic oscillation with up-swings, of the kind the greedy base-3 set has (ratio 1 at 3^j, ≈1.29 at 2·3^j; 08a Q6), is impossible for the maximum r_k.
  - For non-dyadic ratios, subadditivity still allows a transient partial rebound after a drop. For example, ρ(1.5N) ≤ (2ρ(N) + ρ(N/2))/3.
  - So the only failure mode of RV is a downward cliff: D(N) ≥ η > 0 for infinitely many N.
- [OBSERVED, COMPUTED here] **Pre-asymptotic regime.** From the exact r_3 b-file (n ≤ 211):
  - r_3(2N)/r_3(N) lies between 1.52 and 1.69 for N = 50, 55, …, 105, so D(N) ≈ 0.17–0.29.
  - 94 of the 105 values N ≤ 105 lie in B_{0.3}, and 101 of 105 lie in B_{0.1}.
  - Locally r_3 behaves like N^{0.68}. This is "regular variation with the wrong index". Small-N data say nothing about RV, and support the heuristic that accessible scales are far from the regime where Prop G bites (C2; V_cross).

### Gaps
- No search engine I could use covers full text of the closed literature (MathSciNet, zbMATH, journal full text). "No statement found" is absence of evidence, not evidence of absence.
- I did not read Bloom's or jleng01's posts myself (robots.txt), and I did not confirm whether either says more about subsequences.
- Green's list was seen only through an excerpting fetch; a regularity question could sit in an unexcerpted part.
- BGT was read through an online scan excerpt plus Bingham's survey, not the book. The theorem numbers 1.9.2 (Kendall) and 1.10.1 (Landau) come from those excerpts.

---

## Q2. What forces MOR's Lemma 4.2 to assume smoothness only along a sequence ("seems fundamentally necessary"), and do BLS or other container and counting papers discuss the irregularity of r_k?

### Takeaway
MOR prove supersaturation by sampling a sparse random grid of size ℓ^d ≪ n^d inside [n]^d. The sample has expected size (ℓ/n)^d·|B| and must beat the extremal number r_A(ℓ) at the smaller scale. That is only possible if the density at scale n is at least (1 − δ/8) times the density at scale ℓ = n·e^{−√log n}, with δ → 0 (condition (9)).

Lemma 4.2 obtains (9) for infinitely many n by a Pólya-peak-type pigeonhole. If the density dropped by a factor (1 − 1/log log n) at every scale, iterating about √log n/3 times would push r_A below the Rankin lower bound. This works only if that lower bound has exponent α < 1/2, so k ≥ 5.

The phrase "infinitely many n" therefore has three separate causes:
1. unknown regularity (cliffs);
2. a window ratio e^{√log n} too large for θ = 1/2, so even a perfectly regular Behrend-shaped r_3 fails (9);
3. for k = 3, 4, a weakness of the sampling argument itself.

BLS use the same pigeonhole at constant-factor precision. Ferber–McKinley–Samotij (FMS) and MOR Theorem 1.4 escape regularity for 2^{O(·)} bounds at all n, by using an upper bound n^α or supermultiplicativity instead.

### Cited Findings
- [PROVEN] **MOR Proposition 4.1** — [MOR](https://arxiv.org/abs/2607.17746), local lines 526–671.
  - Setting: n ≫ ℓ ≫ 1/δ ≫ 1.
  - Condition (9): r_A(n)/n^d ≥ (1 − δ/8)·r_A(ℓ)/ℓ^d.
  - Conclusion: any B ⊂ [n]^d with |B| ≥ (1+δ)·r_A(n) has no cover 𝒢 of S_A[B] with w_q(𝒢) ≤ q|B|, for (log n/δ²)(ℓ/n)^{1/(2k)} ≪ q ≤ 1 (10).
  - Proof: a random grid b + p·[ℓ]^d, with p a random prime ≤ t/ℓ and t = √(ℓn).
  - The pair bound (13) carries a factor log(n)²·(ℓ/n)^{d+1/2}. The final step needs |Z′| > (1 + δ/16)·r_A(ℓ), which uses (9).
- [PROVEN] **MOR Lemma 4.2.**
  - Hypothesis: r_A(n) ≥ n^d·exp(−O((log n)^α)) with 0 < α < 1/2.
  - Conclusion: there are infinitely many n_i with r_A(n_i)/n_i^d ≥ (1 − 1/log log n_i)·r_A(ℓ_i)/ℓ_i^d, where ℓ_i = n_i·e^{−(log n_i)^{1/2}}.
  - Proof by contradiction: iterate m_{i+1} = m_i·e^{−(log m_i)^{1/2}} from m down to √m, which takes t ≥ (log m)^{1/2}/3 steps. This yields r_A(m) ≤ m^d·exp(−(log m)^{1/2}/(3 log log m)), contradicting α < 1/2.
  - Corollary 4.3 takes δ = 8/log log n_i and q ≥ exp(−(log n_i)^{1/2}/(4k)).
  - The proof of Theorem 2.6 uses q = exp(−(log n)^{1/2}/(4k)), so log|𝒞| ≲ q·n^d·log n = o(r_A(n)).

  — [MOR](https://arxiv.org/abs/2607.17746), local lines 678–793.
- [PROVEN] **MOR Theorems 2.6 and 2.7, and Lemma 5.1** — [MOR](https://arxiv.org/abs/2607.17746), local lines 370–385 and 799–823.
  - Theorem 2.6 (α < 1/2): at most 2^{(1+o(1))r_A(n)} A-free sets, for infinitely many n.
  - Theorem 2.7 (α < 1): 2^{O(r_A(n))} for all n.
  - Theorem 1.3 (k ≥ 5) follows from Rankin; Theorem 1.4 (k ≥ 3) holds for all n.
  - §5 says explicitly that without passing to a subsequence they cannot control the growth of r_A(n)/n^d as in Lemma 4.2. They use supermultiplicativity r_A(m)r_A(n) ≲ r_A(mn) instead (Lemma 5.1, generalising Ruzsa, Theorem 6.3), which gives "significantly weaker control".
- [PROVEN] **BLS (arXiv:1605.03172).** They also derive Theorem 1.6, a supersaturation of log^{3k−2} n·(n/r_k(n))^{k−1}·n k-APs along an infinite sequence. — [BLS](https://arxiv.org/abs/1605.03172), local lines 136–145, 514–607 and 638–653.
  - Fact 3.1: f(n) < 2f(m) for m < n, where f = r/n.
  - Scale (12): M(n) = n·log^{3k} n·(r(n)/n)^{k+2}.
  - Lemma 3.2: there are C(k) > 4 and infinitely many n_i with C·r(n_i)/n_i ≥ r(M(n_i))/M(n_i).
  - The proof uses the Behrend bound f(n) > 2^{−5√log n}, the function g(x) = 2^{−(5k+11)√log x}, and t = ⌊½·√log n/(5k+11)⌋ iterations, giving the contradiction f(n) < 2(C/4)^{−t} < 2^{−5√log n}.
  - Theorem 1.2: 2^{O(r_k(n))} for infinitely many n.
  - Corollary 1.3: for every ε there is b such that {n : count ≤ 2^{b·r_k(n)}} has upper density ≥ 1 − ε. The proof uses r(n_i) ≤ ⌈1/ε⌉·r(m) for m ∈ [εn_i, n_i].
  - Theorem 1.4: if r_k(n) ≤ n/h(n) with h(n) ≤ (log n)^c, then the count is 2^{O(n/h(n))} for all n.
- [PROVEN] **FMS** (arXiv:1710.04517; IMRN 2020, no. 2, 378ff.) prove 2^{O(ex(n,H))}-type bounds from "a rather natural assumption on the growth rate" of ex(n, H). Theorem 2 takes ex(n,H) ≤ A·n^α and gives at most 2^{C·n^α} H-free graphs for all n. The Balogh–Morris–Samotij (BMS) survey says FMS was inspired by BLS. — [FMS](https://arxiv.org/abs/1710.04517); [BMS survey](https://arxiv.org/pdf/1801.04584v1). The survey's identity comes from the search excerpt (ICM-style survey on containers).
- [PROVEN] **Morris–Saxton** (arXiv:1309.2927; Adv. Math. 2016) show there are at least 2^{(1+c)·ex(n,C6)} C6-free graphs for some c > 0 and **infinitely many n**. The proof uses the FNV bounds 0.5338·n^{4/3} (for infinitely many n) and 0.6272·n^{4/3}. They remark on the "incredible coincidence" that 0.6272/0.5338 ≈ 1.17497 < 1.1758 is just what they need. — [arXiv:1309.2927](https://arxiv.org/abs/1309.2927).
- [PROVEN] **Behague–Hyde–Morrison–Noel–Wright** (Combinatorica 45 (2025), no. 4, Paper 42) give a 2^{O(r_X(n))} count for subsets of [n]^d free of positive copies of X (|X| ≥ 3), for infinitely many n. MOR Theorem 1.9 extends this to all n. — cited in [MOR §1.3](https://arxiv.org/abs/2607.17746). Not read directly.
- [UNVERIFIED: AI-written and unreviewed] **Pollard–Codex Theorem 1.** The mean excess satisfies (1/log X)·Σ_{n≤X} (1/n)(log₂ I_k(n)/r_k(n) − 1) ≪_k log log X/(log X)^{1−α}. Hence log₂ I_k(n) = (1+o(1))·r_k(n) on a set of logarithmic density one, k = 3, 4 included.
  - Engine: telescoping D_t = f(t+h) − f(t−h) with h = ⌈20k·log₂ T⌉, i.e. a polylog window.
  - Remaining gap: the condition ρ(⌊n/(log n)^{20k}⌋)/ρ(n) → 1.

  — local tex, lines 18–24 and 84–118.

### Inferences
- [PROVEN, derived here] **Why θ = 1/2 kills (9) even under perfect regularity.** If h(n) = c(log n)^θ smoothly, then h(n) − h(n·e^{−√log n}) ≈ cθ·(log n)^{θ−1/2}.
  - This tends to 0 iff θ < 1/2.
  - At θ = 1/2 it tends to c/2 > 0, so ρ(ℓ)/ρ(n) → e^{c/2} > 1 + δ/8. This is MOR's §7 remark, quantified.
  - Rankin–O'Bryant gives α_k = 1/⌈log₂ k⌉ ≤ 1/3 for k ≥ 5, which is why Theorem 1.3 starts at k = 5. Extending to k = 3 this way would require beating Behrend's exponent 1/2, which experts consider unlikely (Q5).
- [HEURISTIC] **A ladder of regularity conditions, from weakest to strongest.**
  - (R0) Constant-factor control (ORV) is free via (P2) and (P3). It suffices for 2^{O(r_k)} at all n (MOR Th. 1.4; FMS).
  - (R1) RV, i.e. ρ(2n)/ρ(n) → 1.
  - (R2) Polylog-window slow variation, ρ(n/(log n)^C)/ρ(n) → 1. This is Pollard–Codex's all-length condition. It is implied by h ~ c(log n)^θ with θ < 1, but not by RV alone, which needs a rate o(1/log log n) per doubling.
  - (R3) MOR's window, h(n) − h(n·e^{−√log n}) ≤ 1/log log n. This needs θ < 1/2 as well as regularity.

  Sharp counting for all n via MOR needs R3. Via Pollard–Codex it needs R2. Each condition holds along infinitely many n by pigeonhole, and R1 and R2 hold off a log-null set.
- [HEURISTIC] **Pólya-peak reading.** BLS Lemma 3.2 and MOR Lemma 4.2 are quantitative Pólya-peak lemmas for the density: they find scales where r is locally "maximally power-1-like" from below over a growing window. Pólya peaks of order μ exist along a sequence for every μ in [λ*, ρ*], and for r_k both Pólya orders equal 1. — Definition in [Eremenko's survey, Ch. II](https://arxiv.org/abs/0801.0692); Drasin–Shea, PAMS 34 (1972) 403–411. Peaks always come on sequences. Nothing in that theory gives all scales, so "infinitely many n" is the native output of such arguments.
- [HEURISTIC] **The same irregularity recurs in sister problems for a different reason.** In C6- and C10-free graphs the "infinitely many n" comes from constructions that exist only at special n (polarity graphs of generalized polygons; Füredi–Simonovits Construction 4.27, "for infinitely many n"). For r_k the known constructions (Behrend, Elkin, EHPS, Hunter) exist at every N with smooth size. So any irregularity of r_k would have to come from the unknown extremizers, not from the constructions.

### Gaps
- I did not read BHMNW or Kim (corners) to see whether they use exactly the BLS pigeonhole.
- I did not check whether FMS discuss smoothness of ex(n, H) beyond "natural assumption on the growth rate".
- I did not verify that the special-n set of the C6/C10 polarity constructions is lacunary (q of the form 2^{2a+1} for generalized-quadrangle polarities is my recollection) [UNVERIFIED].
- Pollard–Codex has had no independent mathematical review that I know of. Lane V9 (Neon N111) found no public record of the manuscript.

---

## Q3. For which comparable extremal functions has regular variation or the existence of an asymptotic been proved or refuted, and do the techniques transfer?

### Takeaway
Existence of a first-order limit is proved only where there is an exact structure:
- Fekete or tensor powers (cap-set capacity, Stanley–Wilf limits);
- monotone averaging (hypergraph Turán densities);
- a construction matching the upper bound on a set of n with ratio → 1, plus monotone sandwiching (Sidon sets via primes; ex(n, C4) via prime powers q).

Where only special-n constructions and a non-matching upper bound exist, existence is open, and the "for infinitely many n" phenomenon appears:
- ex(n, C6)/n^{4/3} has an open limit. FNV say there is not much evidence whether it exists; Erdős–Simonovits conjectured it does.
- Ramsey's lim R(k)^{1/k} is open.

Several solved problems show asymptotics that depend genuinely on the arithmetic of n:
- the sum-free count has two constants by parity;
- maximal sum-free sets have four constants by n mod 4;
- the second-order term of ex(n, C4) is n/4 on q²+q+1 but ≤ (1/4 − c)n on a positive-density set (Ma–Yang).

None of these techniques transfers to RV of r_k. Fekete pins only the trivial exponent 1. The prime sandwich needs matching upper and lower bounds. The sequential criteria (Feller, Kendall) would turn a subsequence asymptotic into a full one only along ratio → 1 sequences.

### Cited Findings
- [PROVEN] **ex(n; C4), Erdős #765** — [765.lean](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/765.lean).
  - The formal-conjectures (FC) statement `erdos_765` is `extremalNumber n C4 ~[atTop] n^{3/2}/2`, tagged research solved, with a Lean proof link (plby/lean-proofs).
  - The docstring credits Erdős–Rényi–Sós and Brown (1966) for the construction at n = q²+q+1 (q a prime power), Reiman (1958) for the upper bound, and Füredi for ex = ½q(q+1)² when q > 13.
  - Variant `erdos_765.variants.second_term` (research solved): Erdős's conjecture ex(n;C4) = n^{3/2}/2 + n/4 + O(n^{1/2}) for all n is **false**. Ma–Yang (Bull. LMS 2023, 1655–1667) show ex(n;C4) ≤ n^{3/2}/2 + (1/4 − c)n for a positive-density set of n.
- [PROVEN] **ex(n, C6).** FNV prove, for infinitely many n, ex(n, C6) > [3(√5−2)/(√5−1)^{4/3}]·n^{4/3} + O(n) > 0.5338·n^{4/3}. For all large n they prove ex(n,C6) ≤ λn^{4/3} + O(n) < 0.6272·n^{4/3}, where λ is the real root of 16λ³ − 4λ² + λ − 3 = 0. They write that there is not much evidence to suggest whether lim ex(n,C6)/n^{4/3} exists. — [FNV preprint](https://web.math.princeton.edu/~naor/homepage%20files/final-hexagons.pdf); Adv. Math. 203 (2006) 476–496.
- [PROVEN] **Erdős–Simonovits conjecture** (Füredi–Simonovits survey, Conjecture 4.10): ex(n, C_{2k}) ≥ c_k·n^{1+1/k}, and ex(n,C_{2k})/n^{1+1/k} converges to a positive limit. The stronger "½·n^{1+1/k}" form holds for C4 but was disproved for C10 (≥ 0.5798·n^{6/5} for infinitely many n; Lazebnik–Ustimenko–Woldar) and for C6 (FNV). — [arXiv:1306.5167](https://arxiv.org/abs/1306.5167); [survey PDF](https://www.renyi.hu/~miki/FurediSimW.pdf).
- [PROVEN] **Sum-free sets.** The maximum is ⌈N/2⌉ (classical). Green's Theorem 2: the number of sum-free subsets of [N] is asymptotically c(N)·2^{N/2}, where c(N) takes two different constant values according to the parity of N (Sapozhenko independently). — [Green, arXiv:math/0304058](https://arxiv.org/abs/math/0304058); Bull. LMS 36 (2004) 769–778; [OEIS A007865](https://oeis.org/A007865); [Alon–Balogh–Morris–Samotij, arXiv:1202.5200](https://arxiv.org/abs/1202.5200).
- [PROVEN] **Maximal sum-free sets.** For n ≡ i (mod 4) there are (D_i + o(1))·2^{n/4} of them, with four constants. The excerpt attributes this to "Balogh, Liu, Sharifzadeh and the second author" of the citing paper; the fourth name (Treglown) is from memory [UNVERIFIED]. — [arXiv:2108.04615](https://arxiv.org/html/2108.04615v2).
- [UNVERIFIED, conflicting] **Sum-free constants.** The MathSciNet review of Sapozhenko gives s(n) ~ (c₀+1)·2^{⌈n/2⌉} with 4.036 ≤ c₀ ≤ 4.079 for n even, and (c₁+1)·2^{⌈n/2⌉} with 3.086 ≤ c₁ ≤ 3.095 for n odd. Omel'yanov (2006) gives 5.0709 ≤ c₀ ≤ 5.0995 and 3.8103 ≤ c₁ ≤ 3.8336. The MO answerer could not tell which is right. — [MO 35106](https://mathoverflow.net/questions/35106).
- [PROVEN] **Sidon sets.** The maximum is ~ √N (Erdős–Turán upper bound; Singer construction plus density of primes), with second-order constants still open (Erdős #30). — dossier 06 §5 and [Tao 5a](https://teorth.github.io/optimizationproblems/constants/5a.html).
- [PROVEN] **Cap sets.** The capacity lim r(F_3^n)^{1/n} exists by products and Fekete, with value unknown (dossier 06: 2.2292… ≤ C ≤ 2.7551…). Diagonal Ramsey's lim R(k)^{1/k} has open existence. — dossier 06 §1 and lines 385–386, citing [Tao 4a](https://teorth.github.io/optimizationproblems/constants/4a.html) and [Tao 17a](https://teorth.github.io/optimizationproblems/constants/17a.html).
- [PROVEN] **Borel lemma** (Nevanlinna theory). Any continuous nondecreasing T with T(r₀) ≥ 1 satisfies T(r + 1/T(r)) ≤ 2T(r) outside a set of linear measure at most 2. Halburd–Korhonen study generalisations and when such exceptional sets can be removed. — [J. Aust. Math. Soc. 88 (2010) 353–361](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/213030B2286E18C362D91D948EFF9843/S1446788710000212a.pdf/nondecreasing-functions-exceptional-sets-and-generalized-borel-lemmas.pdf).
- [CONSENSUS; not fetched]
  - Hypergraph Turán densities exist because ex(n,F)/C(n,r) is non-increasing (Katona–Nemetz–Simonovits).
  - Stanley–Wilf limits exist by supermultiplicativity (Arratia).
  - For r_k the analogous monotone quantity ρ along doubling chains converges to 0 (Szemerédi), which is trivial.

### Inferences
- [HEURISTIC] **Transfer table.**

  | Mechanism | Gives | Status for RV of r_k |
  |---|---|---|
  | Fekete / tensor product | first-order exponent or capacity | pins only exponent 1; the "capacity of [N]" is 1 (06) |
  | monotone averaging | first-order density limit | ρ → 0, trivial |
  | matching construction on a ratio → 1 set plus monotone sandwich | full asymptotic (Sidon, C4) | needs matching bounds, absent here (gap of factor e^{C√log N}) |
  | Feller/Kendall sequential criterion | upgrades a subsequence asymptotic to all n | conditional only: needs an asymptotic on a ratio → 1 sequence |
  | Pólya peaks / Borel lemma | good scales on sparse or dense sets | intrinsically exceptional-set results (Q4) |
  | containers / supersaturation | counts | *consume* smoothness, never produce it (Q2) |

- [HEURISTIC] **The #765 precedent is the sharpest analogue of jleng01's worry.** Even in a solved Erdős "asymptotic formula" problem, the next-order term depends on n's arithmetic: it equals n/4 along q²+q+1 but is smaller on a positive-density set. A "subsequence-only" refined formula is real there, while the first order is clean.
- [HEURISTIC] **Residue-class answers are impossible for r_k itself.** By (P1), r(N+1)/r(N) → 1, so first-order constants cannot depend on N mod q. Counts I_k(N) are different: a parity-type oscillation of I_k(N)/2^{r_k(N)} is not excluded, and Cameron–Erdős proved lim sup I_k(N)/2^{r_k(N)} = ∞ (BLS eq. (1)).
- [SPECULATION] Cap sets have Fekete existence of θ but, to my knowledge, no theorem that r(F_3^{n+1})/r(F_3^n) → θ ("ratio regularity"). If so, the finite-field model has the same open "RV-type" question one level up.

### Gaps
- I did not establish whether "ratio regularity" for cap sets, or existence of lim log W(3,r)/(log r)² (van der Waerden), has been studied. I did not research van der Waerden numbers beyond Green's Problem 14 remark (Kelley–Meka gives W(3,r) ≪ e^{C(log r)^C}).
- I did not check the state of the Erdős–Simonovits existence conjecture after 2013.
- I did not confirm whether Füredi's "q > 13" result is from 1983 (as the FC docstring says) or 1996.
- KNS and Arratia were not fetched.

---

## Q4. Is "bad doubling scales have logarithmic density 0" known? Can it be upgraded to natural density, or does a counterexample model exist?

### Takeaway
The result is correct but **not new in substance**:
- it is the averaged, counting form of the contradiction argument in BLS Lemma 3.2 (2016/17) and MOR Lemma 4.2 (2026);
- it appears as the explicit engine of the AI-written Pollard–Codex manuscript (§4, 27 Nov 2026);
- it is an instance of the Borel-lemma principle for nondecreasing functions.

The dossier's three derivations (08a P4, X_other O1, C2 Prop G) are one result, not three confirmations (cf. 91 T-16).

The decisive new observation (derived here) is that **no upgrade is intermediate**. For B_ε, the following are equivalent:
- natural density 0 for every ε;
- finite logarithmic measure for every ε;
- finiteness for every ε;
- full regular variation.

What *can* be proved unconditionally is:
- log density 0 with rate (log X)^{α_k}/ε;
- uniform sparsity in every window of K doublings, at most (log 2 + C_k K^{α_k})/ε;
- upper natural density ≤ 1 − κ(ε) < 1 (new here).

An elementary counter-model satisfies every listed exact inequality, including the digit product (P3), checked numerically to 1.2·10⁷. In it, B_{0.3} has natural density about 0.41–0.56 at every cliff. So elementary tools cannot decide natural density, and genuinely AP-specific input at relative precision 1 + o(1) is needed.

### Cited Findings
- [PROVEN, as derived in the dossier]
  - 08a Q6: telescoping along N_j = 2^j·N₀ gives Σ_{j<J} D(N_j) = h(2^J N₀) − h(N₀) = O(J^{α_k}), so #{j < J : D(N_j) > ε} = o(J).
  - V_meaning-logic P4: a block-average version giving logarithmic density 0 for all N.
  - X_other O1: #bad doublings ≤ 2θ_k(2^J)/ε ≪ J^{1/⌈log₂k⌉}/ε, and Σ_{N≤X, N∈B_ε} 1/N ≪ ε^{−1}(log X)^{1/n}.
  - X_other O1′: monotone, 1-Lipschitz and subadditive with s = N^{1−o(1)} gives uniform RV on compacts off a log-null set.
  - C2 Prop G: the same telescoping over powers of 2.

  Lane W-02 notes that the chain argument alone does not control all N.

  — 08a_meaning_wellposedness_logic.md lines 356–361; V_meaning-logic.md lines 159 and 266–269; X_other_opus_dossier.md rows C054, C055, D006–D010; C2_cross_model_audit.md line 398.
- [UNVERIFIED: AI-written] **Pollard–Codex §4 and "uniform control on shorter ranges".**
  - f(s) = log(2^s/r_k(2^s)) is nondecreasing.
  - Each increment is counted at most 2h times, so Σ_{T≤t<2T} D_t ≤ 2h·f(2T+h) ≪ T^α log T.
  - With the digit product r_k(2^b) ≥ r_k(2^a)·r_k(2^{b−a−1}), the window bound Σ_{t=T}^{T+H−1} D_t ≪ h(H+2h)^α holds uniformly in the start.

  — local tex, lines 84–112.
- [PROVEN] BLS Corollary 1.3 already uses the "one good scale gives a whole good interval [εn_i, n_i] at a worse constant" trick to get upper density ≥ 1 − ε for the counting problem. — [BLS](https://arxiv.org/abs/1605.03172), local lines 638–648.
- [PROVEN] X_other's N02 ramp model is U(n) = ⌈n·e^{−Φ(log n)}⌉ with Φ(t) = a((1+t)^γ − 1) + b·Σ_i min(1, max(0, t − 2^i)), where a = 0.3, γ = 0.5, b = 0.5 and ε = 0.3. Its reported bad-set upper natural density is ≥ 0.648. The audit (rows D010 and R011, item 9) notes that the "elementary class" omitted the digit product inequality and that this was never checked. — X_other_opus_dossier.md lines 309–310, 536 and 763–764.
- [PROVEN] Exceptional sets of finite measure are intrinsic to Borel-type lemmas, and their removal needs extra structure. — [Halburd–Korhonen](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/213030B2286E18C362D91D948EFF9843/S1446788710000212a.pdf/nondecreasing-functions-exceptional-sets-and-generalized-borel-lemmas.pdf).

### Inferences
**D1. Log-uniform continuity of D** [PROVEN, derived here].
- Statement. Fix M ≥ 2, put c_M = 1/(2M−1) and τ_M = −log(1 − 1/r(M)). For (1 − c_M)·N ≤ N′ ≤ N:
  - r(N′) ≥ r(N) − r(N−N′) ≥ r(N)(1 − 1/r(M)), using (P2), then (P3) in the form r(N−N′) ≤ r(N)/r(M) since (2M−1)(N−N′) ≤ N;
  - likewise r(2N′) ≥ r(2N)(1 − 1/r(M));
  - hence |D(N) − D(N′)| ≤ τ_M.
- Meaning. D is uniformly continuous in t = log N, with modulus Δt ≈ 1/(2M) giving ΔD ≈ 1/r_k(M). A single bad scale therefore forces a whole log-interval of nearly bad scales.
- This also resolves W-02 without block averages.

**D2. Window bound** [PROVEN, derived here; elementary twin of the Pollard–Codex and X_codex window theorems].
- For every N₀ and K: Σ_{j<K} D(2^j N₀) = log(2^K·r(N₀)/r(2^K N₀)) ≤ log 2 + h(2^{K−1}) ≤ log 2 + C_k(K log 2)^{α_k}.
- This uses r(2^K N₀) ≥ r((2^K−1)N₀) ≥ r(2^{K−1})·r(N₀), from (P1) and (P3).
- So any K consecutive doublings, anywhere, contain at most (log 2 + C_k K^{α_k})/ε links with D > ε.

**D3. Logarithmic density with rate** [PROVEN, derived here].
- Cover log-scale by about log 2/c_M chains N₀·2^j whose starting points are spaced by factor (1 + c_M) in [A, 2A).
- By D1 every N ∈ B′_ε lies within log-distance c_M of a chain point with D > ε − τ_M.
- By D2 the harmonic mass satisfies Σ_{N≤X, N∈B′_ε} 1/N ≪_k (log X)^{α_k}/ε + O(1). This is O(√log X/ε) for k = 3, 4, and reproduces O1's rate.

**D4. Upper natural density is strictly below 1** [PROVEN, derived here; new relative to the dossier, where SP-33 checkpoint 2 is listed as open].
- Let K_ε be the largest K with Kε ≤ log 2 + C_k(K log 2)^{α_k}. It is finite because α_k < 1, and is about (C_k/ε)² for k = 3, 4.
- By D2, every chain of K_ε + 1 doublings contains a link N* with D(N*) ≤ ε.
- For large Y, take N₀ ∈ (Y/2^{K_ε+2}, Y/2^{K_ε+1}]. Its chain inside (Y/2^{K_ε+2}, Y/2] contains such an N*.
- By D1 every N in [(1−c_M)N*, N*] has D ≤ ε + τ_M.
- So for every ε′ > 0, d̄(B′_{ε′}) ≤ 1 − κ(ε′), where κ(ε′) ≥ c_M·2^{−K_{ε′/2}−2} and M is chosen with τ_M ≤ ε′/2.
- The bound is positive but tiny, of order ε^{1+o(1)}·2^{−O(1/ε²)} for k = 3.
- Inputs: (P1)–(P4) only.

**D5. The equivalence ladder** [PROVEN, derived here].
- Suppose B′_{2η} is infinite. For each large N* ∈ B′_{2η}, D1 with τ_M ≤ η makes the whole interval [(1−c_M)N*, N*] lie in B′_η.
- Each such interval gives |B′_η ∩ [1, N*]| ≥ c_M·N* − 1 and log-measure ≥ c_M. Infinitely many disjoint ones exist.
- Hence d̄(B′_η) ≥ c_M > 0 and Σ_{N∈B′_η} 1/N = ∞.
- Therefore the following are equivalent:
  - (a) RV, i.e. D(N) → 0;
  - (b) B′_η is finite for every η;
  - (c) B′_η has natural density 0 for every η;
  - (d) Σ_{N∈B′_η} 1/N < ∞ for every η (a finite-log-measure exceptional set).
- Unconditionally (e) log density is 0 (D3), (f) d̄ ≤ 1 − κ (D4), and (g) windows are uniformly sparse (D2).
- So SP-33's target "natural density 0" is not "a step toward H1"; it **is** H1. Its tractability rating of 3 is too optimistic.

**D6. Counter-model inside the full elementary class** [COMPUTED here; asymptotic validity HEURISTIC].
- Model: U(n) = ⌈n·exp(−Φ(log n))⌉ with Φ(t) = 0.3((1+t)^{1/2} − 1) + Σ_i min(0.25, max(0, 0.85(t − t_i))). The cliffs sit at t_i = 4, 8, 15.5, so they are plateau-like with slope 0.85 < 1. Ad infinitum one would take gaps that grow, e.g. t_i = 4·2^i.
- Range: n ≤ X = 1.2·10⁷. Results:
  - monotone ✓; 1-Lipschitz ✓;
  - ρ non-increasing, which implies exact subadditivity of ⌈n·ρ(n)⌉ ✓ (a 2·10⁵-pair spot-check in an earlier run also found 0 violations);
  - the block-gap inequality U(3m−1) ≥ 2U(m): 0 violations;
  - the exact digit product U((2M−1)N) ≥ U(M)·U(N) for **all** (M, N) with (2M−1)N ≤ X: 0 violations.
- Bad set B_{0.3}:
  - near the e⁴ cliff it is all N ∈ [31, 64], and at Y = 64 the natural fraction is 0.562;
  - near e⁸ it is N ∈ [1733, 3439], with fraction 0.507 at Y = 3439;
  - near e^{15.5} it is N ∈ [3,165,325, 6,000,000], with fraction 0.473 at Y = 6·10⁶;
  - the log-density at Y = 5.39·10⁶ is 0.161 and falling, and it tends to 0 because cliffs thin out.
- Two calibration failures show that (P3) has teeth at small n:
  - with a cliff at t = 2, U(15) = 9 < U(2)·U(5) = 10;
  - with a steeper smooth part (a = 0.5), U(12) = 7 < 2·U(4) = 8.
- Caps implied by (P3):
  - M = 2 gives r(3N) ≥ 2r(N), so any cliff inside a factor-3 window has height ≤ log(3/2) ≈ 0.405;
  - larger M force the number of cliffs in a log-window of length u to be at most the number in [0, u] + O(1).
- Caveats:
  - The model's small values exceed the true r_3 (U(16) = 13 against r_3(16) = 8). It is a member of the inequality class, not a fit.
  - The asymptotic claim (all n) rests on the argument above, not on computation.
  - It is not checked for k ≥ 4, where M = 3 gives r_k(5N) ≥ 3r_k(N) and caps a cliff inside a factor-5 window at log(5/3) ≈ 0.51.
- [HEURISTIC, derived from X_other's stated formula; not re-run] The N02 model as parametrized (b = 0.5, unit-width ramps) seems to **violate** r(3N) ≥ 2r(N): a full ramp of height 0.5 > log 1.5 fits inside a window of length log 3. Its conclusion survives with smaller ramps, as in the cliff model above.

**D7. Sharpness of the rate** [HEURISTIC]. Cliffs at log-positions t_i ≍ i^{1/α_k} satisfy the window constraint and realise about (log X)^{α_k}/ε bad scales. So D3's rate cannot be improved inside the elementary class.

**Novelty verdict** [HEURISTIC]:
- (i) The log-density statement is a direct quantification of BLS 2016 Lemma 3.2. It is not stated as such there, and it is explicit in Pollard–Codex (AI, Nov 2026). Credit should go to that lineage.
- (ii) O1′ (uniform RV off a log-null set) is the natural Borel/Pólya-type corollary. It is probably folklore, but I found no printed statement.
- (iii) D4 and D5 do not appear in any dossier file I checked or in the papers read here. They may still be folklore.

### Gaps
- D1–D5 are unrefereed, hand-derived proofs. They need an independent check and ideally a Lean formalization (cross-link: formalization lane).
- The counter-model is verified only to 1.2·10⁷, only for k = 3-type inequalities, and only for the listed inequalities. Other true properties of r_k (exact small values, k-specific products, other block-gap inequalities) are not encoded.
- κ(ε) in D4 is astronomically small, and I made no attempt to optimise it.
- Whether any AP-specific inequality (a near-lossless "gluing" r(λN) ≥ (λ − o(1))·r(N); X_other G50/G65) exists is the real open question. No candidate is known.

---

## Q5. What have Bloom (17 Jul 2026) and jleng01 (9 Aug 2026) said about whether the asymptotic exists, and has any expert published an expectation?

### Takeaway
There are two on-record public doubts, both recorded in browser reads by lanes 01, 10 and 13; this lane did not re-read them because of robots.txt:
- Bloom sees no reason to expect an asymptotic to exist at all and thinks Erdős probably meant the order of magnitude;
- jleng01 asks why one should expect an asymptotic beyond one on a subsequence.

MOR (2026) publish an optimistic expectation about *counting* for all n, which is implicitly mildly optimistic about regularity. Green (2011) and Kalai (2024) discuss beliefs about Behrend's exponent, not about existence. In the sister problem, FNV (2005) say there is not much evidence whether lim ex(n,C6)/n^{4/3} exists, while Erdős–Simonovits conjectured it does.

I found no published expert expectation specifically about regular variation of r_k.

### Cited Findings
- [PROVEN per lane 10; not re-fetched] Bloom, 17 Jul 2026, Miscellaneous thread — [TFBloom posts](https://www.erdosproblems.com/forum/user/TFBloom?all_posts=1):
  - #142 is "basically impossible, for man or machine";
  - no reason to expect such an asymptotic exists;
  - the order of magnitude is probably what Erdős had in mind, and is already much harder than #3;
  - at least $10,000 will stay unclaimed.
- [PROVEN per lanes 01, 10 and 13; not re-fetched] jleng01, 20:35 on 9 Aug 2026, post 8408 with 👍1. It is the only comment on #142 and asks whether there is good reason to expect an asymptotic at all rather than one on a subsequence. Comments are now suspended. Identification with a named researcher is [UNVERIFIED] (inferred name redacted 2026-11-30). — [forum/thread/142](https://www.erdosproblems.com/forum/thread/142).
- [PROVEN] MOR Q7.1 express the belief that sharp counting holds for k = 3, 4 and for all n. — [MOR §7](https://arxiv.org/abs/2607.17746).
- [PROVEN] Ben Green (MathOverflow, 2011) gives "our inability to find a better example" as a big reason for believing Behrend's bound is correct. He calls any suggestion that Behrend is sharp "somewhat tenuous" and notes that some others think differently. — [MO 64211](https://mathoverflow.net/questions/64211/roths-theorem-and-behrends-lower-bound).
- [PROVEN] Gil Kalai (2024) reports a common belief that the true exponent is 1/2 (or 1/2 − o(1)) and mentions a 2009 poll. — [Pushing Behrend Around II](https://gilkalai.wordpress.com/2024/07/22/pushing-behrend-around-ii).
- [PROVEN] FNV (2005) on C6: not much evidence whether the limit exists; they believe the value is closer to 0.5338 than to 0.6272 but have no conjecture. — [FNV](https://web.math.princeton.edu/~naor/homepage%20files/final-hexagons.pdf).

### Inferences
- [HEURISTIC] Read through the D5 ladder, the skeptics' position is that a positive answer needs at least RV, which is equivalent to "B_ε eventually empty". No tool known can prove that at relative precision 1 + o(1). The most natural negative answer would come from infinitely many cliffs (Hardy-field refutation, Q1), which would need knowledge of r_k to relative precision ε at astronomical scales. So both directions are currently out of reach, consistent with Bloom's verdict.
- [SPECULATION] **Abductive bet.** RV is probably true:
  - every known construction is smooth;
  - log-a.e. RV is proved;
  - cliffs would need extremizers with a natural scale that is lost under doubling, a rigidity nobody has seen.

  The sister-problem record (C6, C10, C4 second order) shows that special-scale rigidity does occur in extremal problems with algebraic extremizers. So "no asymptotic, only a subsequence one" is a live possibility, not a pedantic one.
- [HEURISTIC] **Game-theoretic note.** RV is an existence-without-value statement (scale-free, about ratios). Such statements are usually proved by an exact structural identity, like Fekete. The absence of any exact superadditivity for r_k is why the problem's precision barrier sits exactly here.

### Gaps
- Neither post was read directly. Further posts by either author (e.g. in the AI-preprint thread blog:10, per lane 14) were not checked for remarks on #142's well-posedness.
- Gowers' musings (Kalai 2008 post) and the 2009 poll were not fetched.
- I did not check whether Zach Hunter (thanked on #142) has written on the existence question.

---

## Gaps, holes and blindspots

**Literature coverage**
1. There was no access to MathSciNet, zbMATH or journal full text, so "no published conjecture on RV of r_k" is absence of evidence. alphaXiv discovery searches abstracts only.
2. The erdosproblems forum was not read by this lane (robots.txt). The Bloom and jleng01 content is second-hand from lanes 01, 10 and 13.
3. BGT was read only via an online scan excerpt and Bingham's survey and talk, not the book. Theorem numbering (1.9.2, 1.10.1) is taken from those excerpts.
4. Drasin–Shea (Pólya peaks) was not read, only Eremenko's survey summary.
5. Green's "100 open problems" was seen only as excerpts.

**Unchecked details**
6. That the C6/C10 polarity special-n are lacunary (q = 2^{2a+1}) is from memory [UNVERIFIED].
7. The Füredi 1983 vs 1996 attribution of the "q > 13" C4 result was not checked.
8. The conflict between the Sapozhenko and Omel'yanov constants (sum-free) is unresolved.
9. KNS hypergraph Turán and Arratia's Stanley–Wilf limit are cited as CONSENSUS without fetching.
10. Cap-set "ratio regularity" and van der Waerden existence-of-limit questions were not researched.
11. The status of the Erdős–Simonovits existence conjecture after 2013 is unknown.
12. Behague–Hyde–Morrison–Noel–Wright and Kim (corners) were not read to confirm the same pigeonhole mechanism.
13. The origin of BLS's 1/(k−1) Rankin exponent (possibly the erroneous Łaba–Lacey claim) is [UNVERIFIED].
14. Erdős–Turán 1936 as the source of "lim r(N)/N exists via subadditivity" was not verified. The Fekete fact itself is standard (Mathlib's `rothNumberNat_add_le`, per 08a).

**Derivations and computations of this lane**
15. D1–D7 are unrefereed derivations of this lane, with no Lean check.
16. The counter-model was checked only to 1.2·10⁷ and only for k = 3-type inequalities. Its small values exceed the true r_3. It encodes only (P1)–(P3), the 3m−1 block-gap inequality and the growth window. No k ≥ 4 check was run.
17. The diagnosis that the N02 model violates (P3) was inferred from its stated formula, not by running X_other's code.
18. κ(ε) in D4 was not optimised. Whether d̄(B_ε) can be bounded by something like 1/2 is unknown.

**Open mathematics**
19. Whether RV (equivalently "B_ε finite for every ε") is true is open. No AP-specific near-lossless gluing inequality is known.
20. Whether θ_k exists is open, and independent of RV.
21. Pollard–Codex's polylog-window condition (R2) is open and strictly stronger than RV (it needs a rate). Pollard–Codex itself is unreviewed AI work.
22. Whether sharp counting for all n follows from RV alone, without a rate, is unknown.
23. I did not study whether irregularity of r_k could be detected through the record-position sequence A065825 (r_3 is its counting function), e.g. as "is #records in (N, 2N] ~ #records in [1, N]?".
24. No tangent-profile ("blow-up limit") theory for r_k was looked for in the literature.

**Blindspots**
25. My equivalence ladder uses (P3) with exact constant 1. With MOR's ≲ constant it still works but with worse constants. I did not re-derive that.
26. The pre-asymptotic data (n ≤ 211) are useless for RV. I used them only to show "all bad" at small N.
27. Correlated-derivation risk: my D3 overlaps O1 and Pollard–Codex. D4 and D5 were derived independently but by the same model family.

## Contradictions / disputed points

1. **91 SP-33 framing vs D5.** SP-33 calls natural density 0 "a strictly stronger regularity result, and a step toward H1" and lists "upper natural density ≤ c < 1" as an open checkpoint. D5 shows that natural density 0 for all ε is *equivalent* to H1 (RV). D4 proves the checkpoint d̄ ≤ 1 − κ(ε) < 1 unconditionally.
2. **The "three independent derivations" claim** (08a P4, O1, Prop G; 90; 91). These are one argument, already present in BLS Lemma 3.2 (2016) and MOR Lemma 4.2 (2026) in contrapositive form, and explicit in Pollard–Codex §4. This agrees with 91 T-16 and X_other D006.
3. **X_other N02 and the product inequality.** As parametrized (b = 0.5), the ramp model appears to violate r(3N) ≥ 2r(N), so it was not in the full elementary class. The no-go conclusion survives with the smaller-cliff model (D6). This settles R011 and item 9 in favour of N02's conclusion but not its specific model.
4. **BLS eq. (3) vs O'Bryant and MOR.** BLS state Rankin's bound for k ≥ 4 as n/2^{c_k(log n)^{1/(k−1)}}. O'Bryant 2011 and MOR 2026 use exponent 1/⌈log₂ k⌉. For k = 4 the BLS form would beat every known construction, and with it MOR's Theorem 2.6 would cover k = 4, whereas MOR restrict to k ≥ 5. This is likely a misstatement in BLS v1, harmless to BLS's proofs, which use only Behrend.
5. **Croot–Sisask "asymptotically decreasing"** is sometimes read as smoothness. It is a forced decrement between scales N and (log N)^{1/16}, compatible with cliffs and irrelevant to RV.
6. **Sum-free constants.** The Sapozhenko-review bounds (4.036–4.079 and 3.086–3.095) and Omel'yanov's (5.0709–5.0995 and 3.8103–3.8336) disagree. The normalisation (c+1)·2^{⌈n/2⌉} vs C·2^{n/2} may explain part of it [UNVERIFIED].
7. **FC #765 docstring.** It writes "lim" for Reiman's bounds before existence was known, and credits the q > 13 result to Fu83 rather than, possibly, Füredi 1996 [UNVERIFIED]. These are cosmetic but show how "lim" is used loosely around existence questions.
8. **Expert tension (not a logical contradiction).** Bloom doubts existence, while MOR believe all-n sharp counting. They concern different statements: counting can be sharp at n even if r_k has cliffs, though current methods would fail there. Green (2011) calls belief in Behrend's sharpness tenuous, while Kalai (2024) reports a "common belief" in exponent 1/2. This bears on θ_3, not on RV (cross-link 08b).
9. **C2 vs V_cross on the tag** "accessible scales far from the Prop G regime" ([OBSERVED] vs [HEURISTIC]). The b-file data (D ≈ 0.17–0.29 for all N ∈ [50, 105]) support the observation. Where the asymptotic regime starts remains heuristic. I side with V_cross on the tag.

## Weird, opposite and distorted angles in this scope

1. **One-sided irregularity.** r_k can fail RV only through *downward* density cliffs. Upward log-periodic bumps, which natural AP-free objects like the greedy base-3 set have, are forbidden for the maximum by exact dyadic monotonicity of ρ. The maximum is provably "smoother" than many near-extremal objects.
2. **An uncanny-valley ladder.** Every natural strengthening of the free statement "log density 0" (natural density 0, finite log-measure, finiteness) is already the whole RV problem. The only free intermediates are weird: "upper natural density < 1 − κ(ε)" with κ ~ 2^{−O(1/ε²)}, and uniform window sparsity.
3. **The wrong index.** At every computed scale r_3 looks like N^{0.68}, regularly varying with index about 0.68 instead of 1. Numerics would "confirm" a false asymptotic.
4. **Tangent cone at infinity.** Consider the set 𝒯 of subsequential limit profiles g(λ) = lim r(λt_j)/r(t_j).
   - Every g is nondecreasing and subadditive, with g(qλ) ≤ q·g(λ), g(1) = 1 and g((2M−1)λ) ≥ r_k(M)·g(λ).
   - RV ⇔ 𝒯 = {λ ↦ λ}. Log-a.e. scale has profile λ (O1′).
   - A cliff profile is λ for λ < λ₀ and drops by a factor (1−η) beyond λ₀.
   - This is a blow-up or Pólya-peak picture of #142 [HEURISTIC].
5. **A Nevanlinna portal.** h(N) behaves like a Nevanlinna characteristic. B_ε is a Borel-type exceptional set of infinite but o(log X) log-measure. Whether it is finite is the whole problem. Halburd–Korhonen-style removal of exceptional sets would need an extra AP-specific inequality.
6. **Lacunary special scales absent.** The usual source of "subsequence-only" behaviour in sister problems (C6, C10: constructions only at special n) is absent for r_k's lower bounds, which are smooth at every N. Irregularity could only come from the unknown extremizers, an "invisible" source.
7. **Opposite inequalities coexist.** Croot–Sisask force a definite density *drop* (factor 3/4) between scales N and polylog N. RV forbids drops between N and 2N. Both hold if the drops are spread smoothly over the √log N "budget".
8. **Distorted Fekete.** Fekete gives the cap-set capacity but returns "capacity 1" for [N]. The RV question is the integer analogue of the (apparently open) ratio regularity r(F_3^{n+1})/r(F_3^n) → θ.
9. **Nonsense but instructive (discrete RV).** There are sequences with c_{kn}/c_n → 1 for every integer k that are not slowly varying (Galambos–Seneta). Only monotonicity of r_k makes "integer-ratio regularity ⇔ RV" valid. A non-monotone extremal function, such as a count, would not enjoy this.
10. **A Hardy-field kill shot.** A single proof of infinitely many cliffs would refute every Hardy-field answer to #142 simultaneously. It would be a negative answer stronger than any bound improvement, and also the least likely kind of theorem.
11. **Residue-class asymptotics.** These are legitimate answers elsewhere (sum-free counts by parity; maximal sum-free by n mod 4; ex(n,C4) second order). They are provably impossible at first order for r_k (1-Lipschitz), but possible for the count I_k(N).
12. **Counting as a detector, one-way only.** Sharp counting at all n would follow from polylog regular variation (Pollard–Codex). A failure of sharp counting at some n would *not* prove irregularity of r_k, because the method could fail while the truth is sharp.
13. **Existence without value, value without existence.** For cap sets we have existence (Fekete) without value. For r_k we have neither. For #765 we have both at first order and neither at second order, as a uniform formula.

## Leads not followed (and why)

**Literature and sources**
- **MathSciNet or zbMATH full text** for "regularly varying" together with "arithmetic progression"/"Roth"/"Szemerédi": no access.
- **Direct reading of the erdosproblems forum posts** (Bloom 17 Jul, jleng01 9 Aug; also blog:10): robots.txt; left to a human.
- **BHMNW (Combinatorica 2025) and Kim (corners)**: their "infinitely many n" mechanism is probably the BLS pigeonhole. Low marginal value under the tool budget.
- **Ferber–McKinley–Samotij full text**: to see whether they discuss irregularity of ex(n, H) beyond the growth assumption. The budget was spent on MOR and BLS primaries instead.
- **Füredi 1996, Lazebnik–Ustimenko–Woldar polarity conditions, Ma–Yang 2023 details**: sister-problem specifics. They would sharpen the C4, C6 and C10 analogies but are outside the core scope.
- **Halburd–Korhonen §3** (removing exceptional sets under extra structure): possibly a template for an AP-specific removal argument. Not pursued for lack of a candidate AP inequality.
- **Pólya-peak theory** (Drasin–Shea; Edrei): whether the "two-sided peaks with growing windows" theory gives anything beyond sequences for functions with equal Pólya orders. Read only via survey.
- **Gowers' "Pushing Behrend around" (2008) and Kalai's 2009 poll**: expert beliefs about Behrend sharpness (θ_3), adjacent to scope 08b.
- **Łaba–Lacey 2001 and the BLS 1/(k−1) misstatement**: would confirm the error's origin. Low priority.

**Computation and formalization**
- **Running X_other's exact N02 code** against (P3) to confirm the suspected violation: the code was not located in my scope. I did not create files outside my notes path.
- **k ≥ 4 versions of the counter-model**: (P3) with r_k(3) = 3 gives tighter cliff caps. A quick extension, left for the computation lanes.
- **The record-position sequence A065825**: computing the statistics of #records in (N, 2N] vs [1, N] up to 211 would only reproduce the pre-asymptotic "all bad" picture.
- **Formalizing D1–D5 in Lean** (Mathlib has `rothNumberNat` subadditivity and the product lemma): the proofs are short and checkable. Handed to the formalization lane.
