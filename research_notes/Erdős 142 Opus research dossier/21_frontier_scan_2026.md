# 21 · Frontier scan 2026: r_k(N) bounds, venue status and citation graph (Jan 2024 to 30 Nov 2026)

Brief R1 (`frontier-scan-2026`) from `90_completeness_critique.md` §9. Run on 2026-11-30 (machine date; the coordinator's brief says 2026-11-29). Every fetch below took place on 2026-11-30 UTC unless a row says otherwise.

**Method.**
- Two keyword sweeps through the arXiv API (`export.arxiv.org/api/query`), sorted by submission date. The query was `(abs:"arithmetic progression" OR abs:"arithmetic progressions" OR abs:"progression-free" OR abs:"progression free" OR abs:Szemeredi OR abs:Behrend OR abs:"cap set" OR abs:"cap sets" OR abs:"Roth's theorem" OR abs:"Kelley" OR abs:"van der Waerden" OR abs:"3-AP" OR abs:"3-APs" OR ti:progressions) AND submittedDate:[…]`.
  - 1 Jun to 1 Dec 2026: **708 hits**, 338 in math/CS categories.
  - 1 Jan 2024 to 31 May 2026: **1,935 hits**, 731 in math/CS categories.
  - I filtered both by regex and read the strong hits.
- A complete listing of the 23–24 Nov window, not filtered by keyword: `(cat:math.CO OR cat:math.NT) AND submittedDate:[202611181900 TO 202611241900]`. That gives **441 submissions including cross-lists**, and I read every title.
- Zenodo API phrase searches, plus Zenodo record metadata.
- Crossref and OpenAlex APIs. OpenAlex citation listing failed with HTTP 429 (see Gaps).
- arXiv abstract pages and arXiv HTML, version by version.
- Author pages: Sauermann (Bonn), Hunter, and Sawhney's CV.
- msp.org (ENT), the teorth constants pages, OEIS (published entry, draft, history and attached file), and the GitHub API for the LaVerdi, Strjker, 555tery and openai/math repositories.
- The Kıral PDF was read through Tavily extract. Firecrawl credits ran out, see Gaps.

**Tags.**
- [PROVEN] is used only for refereed results, for documentary facts (a page or file says X, read by me), and for elementary facts I checked myself.
- Unrefereed preprints are [UNVERIFIED] even when plausible.
- [CONSENSUS] marks an unrefereed result that experts cite as the record.
- [HEURISTIC] covers negative claims that rest on searches ("nothing found") and my own plausibility judgements.

Logs are natural unless the text says otherwise. EHPS's constant is written as 2√log₂(24/7) ≈ 2.666539 in base 2, which equals 2√ln(24/7) ≈ 2.220039 in natural logs.

---

## Q0 (objective deliverable). Dated master table of every bound and status claim in scope

### Takeaway
As of 30 Nov 2026 the frontier is as follows.
- **Refereed or accepted records:**
  - Kelley–Meka (FOCS 2023);
  - EHPS (lower bound; "Duke Math. J., to appear" per Sauermann's page, no DOI yet);
  - Green–Tao for k=4;
  - LSS for k=5 (MPCPS 2024).
- **Unrefereed records that experts cite as such:**
  - Raghavan v3 for k=3 (upper bound);
  - Bloom–Sisask 1/9 (superseded);
  - LSS for k≥5.
- **Unrefereed or AI-generated claims beyond the record:** Kıral (k=3 upper), OpenAI family 159 (all k), and 555tery and Strjker (k=3 lower constant).

None of the last group is refereed. Two of them were posted on 29 Nov 2026, and one (Strjker) was missing from all project notes.

### Cited Findings

**A. Upper bounds for r_3 (k=3)**

| ID | Exact claim | Authors / venue status (30 Nov 2026) | Dates | Tag | Primary source |
|---|---|---|---|---|---|
| U1 | \|A\| ≤ exp(−c(log N)^{1/12})·N | Kelley–Meka. FOCS 2023, pp. 933–973, DOI 10.1109/FOCS57990.2023.00059 (Crossref) | arXiv v1 10 Feb 2023, v6 28 Oct 2024 | [PROVEN] | [arXiv 2302.05537](https://arxiv.org/abs/2302.05537); [Crossref](https://api.crossref.org/works/10.1109/focs57990.2023.00059) |
| U2 | Exposition of KM. The abstract exponent **drifts by version**: v1 (14 Feb 2023) says 1/11; the published ENT version (31 Dec 2023) says 1/12; v2 (1 Apr 2025) says 1/11; v3 (13 May 2025) says 1/12 | Bloom–Sisask, Ess. Number Th. 2 (2023) 15–44, DOI 10.2140/ent.2023.2.15. ENT milestones: received 20 Feb 2023, revised 21 Nov 2023, accepted 26 Nov 2023, published 31 Dec 2023 | as stated | [PROVEN] for 1/12 (published) | [v1](https://arxiv.org/abs/2302.07211v1), [v2](https://arxiv.org/abs/2302.07211v2), [v3](https://arxiv.org/abs/2302.07211v3), [ENT page](https://msp.org/ent/2023/2-1/p02.xhtml) |
| U3 | \|A\| ≤ exp(−c(log N)^{1/9})·N | Bloom–Sisask. **arXiv only**: v1 is the sole version, with no journal-ref. No Crossref or OpenAlex journal record; a web search found none | 5 Sep 2023 | [CONSENSUS] (superseded) | [arXiv 2309.02353](https://arxiv.org/abs/2309.02353) |
| U4 | v3 Thm 1.4: \|A\| ≤ exp(−Ω((log N)^{1/6}(log log N)^{−1/6}))·N for A ⊆ {1..N}. All three abstracts state the weaker (log log N)^{−1} form. The version history is in Q4 | Rushil Raghavan (UCLA). **arXiv only**, no journal-ref. Semantic Scholar venue empty; OpenAlex location is arXiv only | v1 27 Mar 2026 23:21 UTC; v2 1 May 2026; v3 15 May 2026 00:46 UTC | [CONSENSUS] (Krause–Mousavi–Tao–Teräväinen cite it as "the best result for k=3"), unrefereed | [abs v3](https://arxiv.org/abs/2603.27045v3), [HTML v1](https://arxiv.org/html/2603.27045v1), [v2](https://arxiv.org/html/2603.27045v2), [v3](https://arxiv.org/html/2603.27045v3) |
| U5 | \|A\| ≤ C·N·exp(−c(log N)^{1/6}); removes Raghavan v3's (log log N)^{−1/6} | Berke Can Kıral, "compiled". The manuscript is labelled "AI-generated and AI-reviewed"; Zenodo preprint, CC-BY-4.0, one PDF of 464,255 bytes, md5 e5b77ae3…1517 | created 2026-11-29 05:31 UTC; 6 downloads, 9 views at fetch | [UNVERIFIED] | [Zenodo 24643030](https://doi.org/10.5281/zenodo.24643030) |
| U6 | "A note on Roth's theorem via PFR" (no description on record) | Kohei Okawa, Zenodo preprint | 8 Sep 2026 | [UNVERIFIED], not read | [Zenodo 22653627](https://doi.org/10.5281/zenodo.22653627) |
| U7 | r_3(G) ≪ \|G\|·exp(−c(log\|G\|)^{1/6}/(log log\|G\|)^{1/3}) for every finite group G | Luca Sabatini. arXiv v1 only (math.GR) | 10 Nov 2026 | [UNVERIFIED] (preprint; consistent with Raghavan v3's form) | [arXiv 2611.14464](https://arxiv.org/abs/2611.14464) |

**B. Lower bounds for r_3 (the constant C in exp(−C√ln N))**

| ID | Claim (natural-log constant; base-2 value in brackets) | Authors / status | Dates | Tag | Source |
|---|---|---|---|---|---|
| L0 | Behrend: 2√(2 ln 2) = 2.354820 [2√2 = 2.8284] | classical (PNAS 1946) | 1946 | [PROVEN] | (classical) |
| L1 | EHPS: 2√ln(24/7) = 2.220039 [2√log₂(24/7) = 2.666539]. Also r_3(F_p^n) ≥ (cp)^n with c > 1/2 | Elsholtz–Hunter–Proske–Sauermann. **"Duke Mathematical Journal, to appear"** on Sauermann's Bonn page. Hunter's homepage still lists "Arxiv" only. There is no journal-ref, no Crossref DOI and no OpenAlex journal location. The paper replaced arXiv 2401.12802 and 2401.16106 | arXiv v1 18 Jun 2024 (only version) | [CONSENSUS] (accepted, unpublished) | [arXiv 2406.12290](https://arxiv.org/abs/2406.12290); [Sauermann publications](https://www.iam.uni-bonn.de/probabilistic-combinatorics/research); [Hunter homepage](https://zachhunter.xyz/) |
| L2 | 2√ln(250/73) = 2.219010 [2√log₂(250/73) = 2.665303] | 555tery, GitHub `555tery/quandle-orbit-series` at b5741cbf. The project's B050 is a local Lean kernel replay by Astra. The repository was created 6 Oct 2026 and pushed 30 Nov 2026 09:37 UTC | (project rows dated 2026-11-30) | [UNVERIFIED] externally; proof-checked inside the project | [repo](https://github.com/555tery/quandle-orbit-series); project `seats/astra-constant-replay.md` |
| L3 | **Not in the project notes.** A 4-D torus block T′ with μ(T′) = 44111015246018168349116613089 / 518400000000000000000000000000 ≈ 0.0850906930 > 49/576 ≈ 0.0850694444. Hence ρ = μ^{1/4} ≈ 0.54009545 > √(7/24) ≈ 0.54006172. The constant becomes **2.219927** [2.666404], and r_3(F_p^n) ≥ (cp)^n for any c < 0.540095 | Dylan Strjker (GitHub `dhrstrijker/erdos-142-d4-block`, MIT, one commit 46106fa0). Zenodo "Software" record v1.0.0 with a Python-stdlib exact verifier. I did not run it: it is untrusted code | GitHub repo created 2026-11-29 21:56 UTC; Zenodo created 2026-11-29 22:00 UTC; 4 unique views, 0 downloads | [UNVERIFIED] | [Zenodo 24664164](https://doi.org/10.5281/zenodo.24664164); [repo](https://github.com/dhrstrijker/erdos-142-d4-block) |
| L4 | "+250% to +402.9% beyond Behrend's single-sphere bound" from unions of concentric shells S(R²) ∪ S(R²+1) and "multi-sphere families" computed on a GPU | Hussam Gad-Allah, Zenodo preprint with code | 2 Nov 2026 | [HEURISTIC]: a constant-factor gain, so the constant C is unchanged (see Inferences) | [Zenodo 23898176](https://doi.org/10.5281/zenodo.23898176) |
| L5 | Korsky transports the EHPS constant to harmonic triples: f(N) ≫ N·exp(−(2√log(24/7)+o(1))√(log log N)) | Samuel Korsky, arXiv | 7 Jul 2026 | [UNVERIFIED] (preprint) | [arXiv 2607.05823](https://arxiv.org/abs/2607.05823) |

**C. Bounds for k ≥ 4**

| ID | Claim | Status | Dates | Tag | Source |
|---|---|---|---|---|---|
| K1 | r_4(N) ≪ N(log N)^{−c} | Green–Tao, Mathematika 63 (2017), DOI 10.1112/S0025579317000316 | 2017 | [PROVEN] | [DOI](https://doi.org/10.1112/S0025579317000316) |
| K2 | r_5(N) ≪ N/exp((log log N)^c), c ∈ (0,1) | Leng–Sah–Sawhney, Math. Proc. Camb. Phil. Soc. 177(3) (Nov 2024) 371–413, DOI 10.1017/S0305004124000264 | arXiv 2312.10776 v1 17 Dec 2023, v2 10 Apr 2024 | [PROVEN] | [Crossref](https://api.crossref.org/works/10.1017/s0305004124000264); [arXiv](https://arxiv.org/abs/2312.10776) |
| K3 | r_k(N) ≪ N·exp(−(log log N)^{c_k}) for every k ≥ 5 | Leng–Sah–Sawhney. **arXiv only** (v1 28 Feb 2024, v2 29 Feb 2024). Sawhney's Columbia CV lists it as "preprint 2024" | as stated | [CONSENSUS] (Peluse's Bull. AMS survey states it as Thm 1.4) | [arXiv 2402.17995](https://arxiv.org/abs/2402.17995); [Sawhney CV](https://www.math.columbia.edu/~msawhney/Academic_CV.pdf) |
| K4 | Quasipolynomial U^{s+1}[N] inverse theorem (input to K3) | LSS, arXiv only (v3 10 Aug 2024); CV says "preprint 2024" | — | [CONSENSUS] | [arXiv 2402.17994](https://arxiv.org/abs/2402.17994) |
| K5 | r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}) for every fixed k ≥ 3 | OpenAI, AI-written manuscript dated 23 Sep 2026. Released in `openai/math` as part of the single **initial commit adc7f124 at 2026-10-06T21:58:50Z**; no later commit touches that folder or `lean/docs/159.md`. Per the dossier, the Lean model proves only C_k·exp(−c_k(log log N)^{1+η}) | — | [UNVERIFIED] (paper-only) | [openai/math tree at adc7f124](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026) |
| K6 | r_k(N) ≥ N·exp(−C_k(log N)^{1/⌈log₂k⌉}) (with log factors) | Rankin 1961 and O'Bryant, EJC 18 (2011) P59 | — | [PROVEN] | [O'Bryant](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p59) |

**D. Counting, exact values and adjacent status claims**

| ID | Claim | Status | Dates | Tag | Source |
|---|---|---|---|---|---|
| D1 | log₂ I_k(n) = O(r_k(n)) for all n and all k ≥ 3; I_k(n) = 2^{r_k(n)(1+o(1))} for infinitely many n when k ≥ 5 | Morris–Ortega–Rué, arXiv v1 only, no venue | 20 Jul 2026 | [UNVERIFIED] | [arXiv 2607.17746](https://arxiv.org/abs/2607.17746) |
| D2 | w(k;3) > 2^{k·log* k/4} for large k; resolves an Erdős–Graham problem on canonical vdW numbers | Fox–Hunter, arXiv v1 only. Hunter's homepage lists it as "Arxiv" | 1 Jun 2026 | [UNVERIFIED] | [arXiv 2606.02541](https://arxiv.org/abs/2606.02541) |
| D3 | f(n²,n) ≥ n + n^{1−o(1)}; f(p²,p) ≤ 2p − (√2−o(1))√(p/log p). Here f(N,k) = N − r_k(N) | Korsky, arXiv v2 ("Improved bounds over the v1"), no venue | v1 1 Jun 2026, v2 8 Oct 2026 | [UNVERIFIED] | [arXiv 2606.01780](https://arxiv.org/abs/2606.01780) |
| D4 | r_3(212) ∈ {43, 44}. The 44-set is unrefuted, and the paper calls its evidence "supporting but not proving" | Mehmet Ergezer, arXiv cs.LO, v1 only. Zenodo artifacts total about 108 GB | arXiv v1 31 May 2026; Zenodo created 31 May 2026, updated 10 Jun 2026 | [PROVEN] for the 43-witness; the upper bound is open | [arXiv 2606.04016](https://arxiv.org/abs/2606.04016); [Zenodo 20463334](https://doi.org/10.5281/zenodo.20463334) |
| D5 | A003004: a(116) = 68 (draft) | Shinichi Jo. Draft edits #54–#57 on 28 Nov 2026 21:52–22:17 EST; Michel Marcus edits #58–#59 on 29 Nov 03:02 EST; **STATUS "proposed"**, not yet approved | — | [PROVEN] from the witness plus a(115) = 67 (see Q6) | [draft](https://oeis.org/draft/A003004); [history](https://oeis.org/history?seq=A003004); [witness file](https://oeis.org/A003004/a003004_1.txt) |
| D6 | Cap-set growth constant Λ > 2.22920646813 | ZeHua Lu, arXiv v1 (29 pp., ancillary code). Unstarred on the teorth page | 23 Nov 2026 | [UNVERIFIED] | [arXiv 2611.30110](https://arxiv.org/abs/2611.30110); [teorth 4a](https://teorth.github.io/optimizationproblems/constants/4a.html) |
| D7 | Λ > 2.2296357841 | Alexander LaVerdi, GitHub certificates (commit aa3817c at 2026-11-26 02:04 UTC); **starred** on teorth. The README says "Nothing here has been posted or submitted anywhere" | 25–26 Nov 2026 | [UNVERIFIED] | [repo @aa3817c](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c) |
| D8 | Caps of 1104 points in F_3^9 and 5744 points in F_3^{11}. These give 1104^{1/9} ≈ 2.178 and 5744^{1/11} ≈ 2.197, below the FunSearch 2.2202, so the constant is unchanged | Matthew Holden, arXiv | 14 Nov 2026 | [UNVERIFIED] | [arXiv 2611.19543](https://arxiv.org/abs/2611.19543) |
| D9 | Survey of the frontier as of Sep 2025: gives BS 1/9 as the k=3 record, LSS for k≥5 and Green–Tao for k=4 | Sarah Peluse, **Bull. AMS 63(4) (2026) 531–557, DOI 10.1090/bull/1883, published 12 Aug 2026**. arXiv 2509.22962, 26 Sep 2025 (JMM 2025 Current Events Bulletin) | — | [PROVEN] (documentary) | [Crossref](https://api.crossref.org/works/10.1090/bull/1883); [arXiv](https://arxiv.org/abs/2509.22962) |
| D10 | Bourbaki exposé, written before Kelley–Meka. Its record table ends at Schoen (2021), N(log log N)^{3+o(1)}/log N, and it calls Behrend "still essentially the best known lower bound" | Peluse, Séminaire Bourbaki no. 1196 (2021–22), Astérisque 438 | — | [PROVEN] (documentary) | [SMF sample PDF](https://smf.emath.fr/sites/default/files/2023-05/Exp1196-Peluse__sample.pdf) |

### Inferences
- The refereed frontier differs from the cited frontier.
  - **Refereed:** KM 1/12 and the EHPS constant (Duke, to appear) for k=3; Green–Tao for k=4; LSS for k=5; and only Gowers-type bounds for k ≥ 6, since LSS 2402.17995 is still a preprint.
  - **Cited (expert consensus):** Raghavan v3 and LSS for all k ≥ 5.
  - **Claimed:** Kıral, OpenAI 159, 555tery and Strjker.

  [HEURISTIC]
- The three "beyond the record" lower-constant claims are ordered: 555tery (2.219010) < Strjker (2.219927) < EHPS (2.220039). Strjker does not beat 555tery even if both are correct. [PROVEN] arithmetic, computed with `py -3.12`.
- The last-week cluster of 23–29 Nov 2026 (Lu, LaVerdi, A003004, Kıral, Strjker, 555tery) is driven by AI tooling.
  - Kıral's manuscript says "Claude Code (Anthropic) developed the two-case argument".
  - LaVerdi's README says "Computations assisted by AI tools (Claude)".

  [PROVEN] (documentary). This raises the risk of correlated verification, because this researcher is also a Claude-family model.

### Gaps
- I could not confirm "to appear" on the Duke or Project Euclid site; the only evidence is Sauermann's page. Hunter's page has not been updated.
- I did not read the 555tery and Strjker proofs or run their checkers. Running untrusted downloaded code is outside policy.
- I did not read OpenAI 159 or Okawa's PDF.

---

## Q1. Did any paper posted 1 Jun–30 Nov 2026 improve the r_3 upper bound (Raghavan 1/6−o(1)), the r_3 lower constant (EHPS 2.2200), r_4 or r_k (k≥5), or claim regular variation or an asymptotic? (Kıral included)

### Takeaway
**No arXiv paper** posted from 1 Jun to 30 Nov 2026 improves any r_k(N) bound, and none claims regular variation or an asymptotic. Every improvement claim in the window sits **outside arXiv, is unrefereed and is mostly AI-generated**:
- Kıral (r_3 upper; Zenodo, 29 Nov);
- OpenAI family 159 (all k including k=4; GitHub, 23 Sep / 6 Oct);
- 555tery (r_3 lower constant 2.219010; GitHub);
- **Strjker** (r_3 lower constant 2.219927; Zenodo and GitHub, 29 Nov 22:00 UTC, **missed by all project notes**);
- Gad-Allah (constant-factor "beyond Behrend"; Zenodo, 2 Nov; irrelevant to C).

The 23–24 Nov arXiv window, previously unchecked, is now fully listed. It contains nothing that moves a bound.

### Cited Findings
- **The keyword sweep, 1 Jun–1 Dec 2026.**
  - 708 hits, of which 338 are in math or CS categories and 69 pass a strong regex filter.
  - None of those 69 states an improved bound for r_3, r_4 or r_k on [N].
  - The r_k-adjacent items are:
    - Hametner–Tyrrell 2606.12194 (products of cap sets are never optimal);
    - Korsky 2606.24139 (subset sums free of k-APs) and 2607.05823 (harmonic triples, EHPS constant);
    - Sawin 2607.15419 (unit fractions; "best known lower bounds" for sets of unit fractions without 3-APs);
    - MOR 2607.17746;
    - Shi–Dong 2607.20752;
    - Krause–Mousavi–Tao–Teräväinen 2608.19525 (polynomial progressions with shifted prime difference);
    - Costa 2609.06303 (Erdős–Sárközy question, which uses "a consequence of an OpenAI construction");
    - Karingula–Lovett 2609.27044 (the slice rank method gives **no** exponential savings for k ≥ 4 APs);
    - Cao 2609.31798 (w(3,k) ≥ k^{Ω(log k)});
    - Yao Zhi 2610.03750 (k-configurations; Erdős–Moser exponent improved from 1/68 to c < 1/36);
    - Hegyvári–Pham–Xue 2609.33067;
    - Bychawski–Głowacki–Spyrydonov 2610.12032 (polynomial Szemerédi);
    - Dahia 2610.18859 (random differences, arithmetic Kakeya);
    - **Bucić–He–Lee 2610.26686 ("Proof of the Erdős–Szemerédi sunflower conjecture", all k ≥ 3)**;
    - Sabatini 2611.14464;
    - Shao 2611.23488 and 2611.29676;
    - Lu 2611.30110.

  Sources: arXiv API sweep (query in the header); for example [2606.12194](https://arxiv.org/abs/2606.12194), [2607.15419](https://arxiv.org/abs/2607.15419), [2609.27044](https://arxiv.org/abs/2609.27044), [2610.03750](https://arxiv.org/abs/2610.03750), [2610.26686](https://arxiv.org/abs/2610.26686), [2609.06303](https://arxiv.org/abs/2609.06303).
- **The 23–24 Nov window.** I listed every math.CO or math.NT submission from 18 Nov 19:00 GMT to 24 Nov 19:00 GMT, cross-lists included: 441 papers.
  - 63 match a broad additive-combinatorics regex. Those relevant to #142 are:
    - Shao 2611.29676, "Gowers-uniform sets with few arithmetic progressions" (22 Nov);
    - Lu 2611.30110, cap sets (23 Nov);
    - Zhang 2611.31828, "A logarithmic saving in the sum-free subset problem" (24 Nov; n/3 + O(n/log n));
    - Yan 2611.30890 (optimal exponent in Erdős–Fuchs for k-fold sums);
    - Guo–Yan 2611.28733;
    - Hegyvári–Pach et al. 2611.30462 (consecutive sums and Sidon sets);
    - Li–Yan et al. 2611.30718 (an Erdős–Gyárfás variant; graph codes of density exp(−O((log n)^{2/3})));
    - Ágoston–Bhowmick 2611.25148;
    - Han–Zhang 2611.25050 (Erdős–Ginzburg–Ziv for Z_n^3).
  - **None improves an r_k bound.** [HEURISTIC]

  Source: arXiv API, [2611.29676](https://arxiv.org/abs/2611.29676), [2611.31828](https://arxiv.org/abs/2611.31828).
- **The Kıral manuscript.** It is titled "Removing a Logarithmic Loss in a Bound for Roth's Theorem".
  - The header says it is an "AI-generated and AI-reviewed mathematical manuscript", "compiled by Berke Can Kıral, MSc student in Mathematics, United Arab Emirates University", and "not peer reviewed".
  - Theorem 1.2 claims |A| ≤ C·N·exp(−c(log N)^{1/6}).
  - Mechanism:
    - It modifies the last step of Raghavan's density-increment proposition, splitting on Q = Σ_{γ∈Δ}|μ̂_{A′}(γ)|² with threshold K ≍ L²/log L.
    - Case (a) uses a local Chang lemma on the sifted set A₁ at threshold ≍ K^{−1/2}, at rank cost O(L⁴/log L).
    - Case (b) gives a density increment by a factor ≫ K at rank cost O(L⁴). Only O(L/log L) such steps occur.
    - The total rank is O(L⁵/log L) instead of O(L⁵), and log(1/radius) stays O(L log L). The final Bohr density is exp(−O(L⁶)) instead of exp(−O(L⁶ log L)).
  - Its AI disclosure: Claude Code developed the argument and drafted the manuscript, ChatGPT and Codex assisted, and the compiler "did not contribute to the mathematical argument … or independently verify the proof".
  - It names two statement-level defects in Raghavan v3:
    - the regularity mismatch in the local Chang lemma (Example 3.1);
    - Raghavan's Theorem 4.9 "Taken literally … fails" (Remark 4.6).

  Source: [Zenodo 24643030 PDF](https://zenodo.org/records/24643030/files/Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf). [UNVERIFIED]
- **I checked Kıral's Remark 4.6 against Raghavan v3's printed Theorem 4.9.** As printed, the theorem gives X ⊆ S with ‖μ_X^{(k)} ∗ μ_A ∗ μ_M ∗ 1_L − μ_A ∗ μ_M ∗ 1_L‖_∞ ≤ ε.
  - Take A = M = L = {0}, S = {s} with s ≠ 0, k = 1, and expectation-normalised convolutions. Then K = 1 and η = 1, X must be {s}, g = 1_{0}, and ‖τ_s g − g‖_∞ = 1.
  - So the literal statement is false. Standard Croot–Sisask almost-periods (translates in kT − kT) repair it, as Kıral does.
  - This is a statement-level slip, very likely harmless to Raghavan's Theorem 1.4. That assessment is [HEURISTIC].

  Source: [Raghavan v3 HTML, §4](https://arxiv.org/html/2603.27045v3). [PROVEN] (the literal statement fails); impact [HEURISTIC]
- **The Strjker D4 block.**
  - Theorem D4 says (7/24)^{d/2} "is not the ceiling in dimension 4".
  - Inside T_EHPS × T_EHPS, the "flat × flat" zone s₁, s₂ ∈ [13/12, 7/6] has a 2-D fibre inside a box of side 7/12. A 3-cell 2-D block G of limit area 73/288 = 1/4 + 1/288 fits there.
  - The certificate has 18 rational cells and a piecewise-quadratic f′, and it satisfies EHPS's strong block condition (⋆).
  - The README calls the gain small (+0.025% in 4-D volume), "overtaking the 2024 bound asymptotically for very large N".

  Sources: [Zenodo 24664164](https://doi.org/10.5281/zenodo.24664164), [GitHub README](https://github.com/dhrstrijker/erdos-142-d4-block). [UNVERIFIED]
- **Zenodo phrase searches** (title:"Roth's theorem", title:"progression-free", title:"Szemerédi", description:"r_3(N)", title:"Erdős problem", and others) surfaced the following non-arXiv items besides those above:
  - Tantisukarom, "Prefix Viability, Branch-Point Splitting, and Independently Checkable Refutation Certificates for Exact Values of r_3(N)": a checker accepts a certificate for n ≤ 62, with about 1.5×10⁷ closed branches.
  - Tantisukarom, "Exclusion-Budget Inequalities… for 3-Progression-Free Sets". Both Tantisukarom preprints are dated 24 Nov 2026.
  - Ferudun, "A Finite Gap Bound for Local Progression-Free Density" (29 Sep 2026; AI-assisted; the density is rational and computable for each window length s).
  - Mills, "Progression-Free Subset Sums Force Distinct Subset Sums" (21 Sep 2026; with a Lean file).
  - Cheng, "Additive collisions in the group generated by a three-term progression" (23 Nov 2026).
  - Tilley, three-sunflower-free capacity ≥ 1.56786638820… (20 Nov 2026; Lean).
  - Shao Heng, f(7,3) ≤ 274 for caps in AG(7,3) (7 Sep 2026).
  - Liu, "The Cap Set Constant Is the Next Value of the Asymptotic Subrank" (record created 13 Oct 2026).
  - None states an improved r_k(N) bound.

  Sources: [24502193](https://doi.org/10.5281/zenodo.24502193), [24489440](https://doi.org/10.5281/zenodo.24489440), [23032134](https://doi.org/10.5281/zenodo.23032134), [22883501](https://doi.org/10.5281/zenodo.22883501), [24466184](https://doi.org/10.5281/zenodo.24466184), [24405687](https://doi.org/10.5281/zenodo.24405687), [22558919](https://doi.org/10.5281/zenodo.22558919), [23331318](https://doi.org/10.5281/zenodo.23331318). [UNVERIFIED] (all unrefereed)
- **Regular variation and asymptotics.** Regexes for "regularly varying", "regular variation" and "asymptotic formula for r_" over all 2,643 sweep abstracts returned **0** hits. Zenodo searches found no such claim either. [HEURISTIC]
- **r_4.** Between Jan 2025 and Nov 2026 no arXiv abstract claims an improvement on Green–Tao for k=4. The only claim is OpenAI 159's all-k statement (row K5). 2609.13350 and 2609.12780 are 4-AP-free *permutations*, a different problem. [HEURISTIC] Sources: [2609.12780](https://arxiv.org/abs/2609.12780), [2609.13350](https://arxiv.org/abs/2609.13350).

### Inferences
- **What Kıral's claim would mean.**
  - The bookkeeping is internally coherent at the level I traced: rank × log(1/radius) = (L⁵/log L)·(L log L) = L⁶, the case-(a) phase error is O(η₀K^{1/2}), and large steps number O(L/log L).
  - If correct, it gives r_3(N) ≤ C·N·exp(−c(log N)^{1/6}), a clean power, with the exponent gap 1/6 versus 1/2 unchanged.
  - Plausibility as a bookkeeping refinement is medium-high. Correctness depends on lemmas used as black boxes, two of which Kıral says are misstated.

  [HEURISTIC]
- **Gad-Allah's two-shell set (derived here, elementary).** For x + z = 2y with all three points on S(R²) ∪ S(R²+1) in Z^m, 2|x−y|² = |x|² + |z|² − 2|y|² lies in {0, 1, 2}.
  - The value 1 is impossible.
  - The value 2 forces x − y = ±e_i with y_i = 0, which pushes the third point to coordinate −1, outside a nonnegative digit box.
  - So the two-shell union is 3-AP-free. But the gain is a bounded factor, so C is unchanged. Elkin's √log N-factor improvement is already larger.

  The derivation is [PROVEN], elementary and my own. Its irrelevance to C is [HEURISTIC].
- **The scale at which constants matter.** At the density scale exp(−C√ln N):
  - Strjker's gain over EHPS, ΔC = 0.000112, yields a factor of 2 only when √ln N ≈ 6,190, i.e. N ≈ 10^{1.66×10⁷}.
  - 555tery's ΔC = 0.001029 needs N ≈ 10^{1.97×10⁵}.

  The o(1) terms dominate at every computable N. [PROVEN] arithmetic.

### Gaps
- arXiv: the sweeps are keyword-based. Holden's "caps" paper is an example of what they miss. The complete window listing covers only math.CO and math.NT plus cross-lists, so math.CA, math.DS, cs.CC and cs.DM primaries without cross-list are unscanned for 23–24 Nov.
- Other preprint servers: viXra, HAL, OSF, SSRN, Preprints.org, ResearchGate, CNKI and eLibrary.ru were not searched. projectdiderot.com (the Pollard–Codex venue) was not scanned.
- Zenodo: the search used phrases only, and its ranking can hide items.
- Two May 2026 arXiv papers were not read: Lewko 2605.19310 ("A Fourier-Free Density-Increment Proof of Roth's Theorem") and Conlon–Fox–Pham 2605.13628.

---

## Q2. Venue status (accepted, published, DOI) of EHPS, Raghavan, Bloom–Sisask 2309.02353, LSS 2402.17995, MOR 2607.17746, Fox–Hunter 2606.02541 and Korsky 2606.01780

### Takeaway
- **EHPS is reported "to appear" in Duke Math. J.** (Sauermann's page), but no DOI, journal-ref or Crossref record exists yet.
- The other six have **no journal record anywhere I checked**: arXiv journal-ref, Crossref, OpenAlex, Semantic Scholar, author pages and web search. Treat them as preprints.
- Related published items: LSS's **k=5** paper (MPCPS 2024), Kelley–Meka (FOCS 2023), the Bloom–Sisask exposition (ENT 2023), and Peluse's survey (Bull. AMS, Aug 2026).

### Cited Findings
- EHPS (2406.12290):
  - Sauermann's publication list says "Duke Mathematical Journal, to appear. (arxiv)" — [Sauermann, Bonn](https://www.iam.uni-bonn.de/probabilistic-combinatorics/research).
  - Hunter's homepage lists it as item 24 with venue "Arxiv"; item 26, "New lower bounds for r_3(N)", says "later merged into paper 21" — [zachhunter.xyz](https://zachhunter.xyz/).
  - The arXiv API shows v1 only, no journal-ref or DOI — [arXiv 2406.12290](https://arxiv.org/abs/2406.12290).
  - OpenAlex locates it on arXiv only, with 28 citing works — [OpenAlex](https://api.openalex.org/works/doi:10.48550/arXiv.2406.12290).
  - Sauermann's June 2024 publication list still called it a "preprint" — [Collège de France PDF](https://www.college-de-france.fr/sites/default/files/media/document/2024-07/Sauermann-Lisa_publication-list-06-2024.pdf).
- Raghavan (2603.27045): v3 of 15 May 2026, no journal-ref; Semantic Scholar venue empty (9 citations); OpenAlex arXiv only (14 citing) — [arXiv](https://arxiv.org/abs/2603.27045v3), [OpenAlex](https://api.openalex.org/works/doi:10.48550/arXiv.2603.27045).
- Bloom–Sisask 1/9 (2309.02353): v1 only; OpenAlex arXiv only (57 citing); no Crossref match; web search found no journal — [arXiv](https://arxiv.org/abs/2309.02353). Kıral cites it as "preprint (2023), arXiv:2309.02353v1".
- LSS k≥5 (2402.17995): v2 of 29 Feb 2024, no journal-ref; OpenAlex arXiv only (50 citing); Sawhney's CV says "preprint 2024" — [arXiv](https://arxiv.org/abs/2402.17995), [CV](https://www.math.columbia.edu/~msawhney/Academic_CV.pdf). The CV's date is unknown, so it may be stale.
- LSS k=5 (2312.10776): MPCPS 177(3), Nov 2024, pp. 371–413, DOI 10.1017/S0305004124000264 — [Crossref](https://api.crossref.org/works/10.1017/s0305004124000264).
- MOR (2607.17746): v1 of 20 Jul 2026; OpenAlex arXiv only (1 citing) — [arXiv](https://arxiv.org/abs/2607.17746).
- Fox–Hunter (2606.02541): v1 of 1 Jun 2026; Hunter lists "Arxiv"; OpenAlex arXiv only (3 citing) — [arXiv](https://arxiv.org/abs/2606.02541), [Hunter](https://zachhunter.xyz/).
- Korsky (2606.01780): v2 of 8 Oct 2026, no journal-ref — [arXiv](https://arxiv.org/abs/2606.01780).
- Peluse survey: Bull. AMS 63(4) 531–557, published 12 Aug 2026, DOI 10.1090/bull/1883 — [Crossref](https://api.crossref.org/works/10.1090/bull/1883).
- Other related venues:
  - Jaber–Liu–Lovett–Ostuni, quasipolynomial corners: FOCS 2025, DOI 10.1109/FOCS63196.2025.00108 — [Crossref search](https://api.crossref.org/works?query.bibliographic=Quasipolynomial+bounds+for+the+corners+theorem).
  - Milićević, skew corners: Combinatorica 2026, DOI 10.1007/s00493-025-00196-6.
  - Hunter, multicolour vdW: Israel J. Math. 2025, DOI 10.1007/s11856-025-2735-0.

### Inferences
- The project's "verified" labels on BOUND_ZOO rows B003 (BS 1/9) and B012 (LSS) mean "the preprint says so", not "refereed". The register should carry a venue column. [HEURISTIC]
- EHPS's acceptance makes the k=3 lower-bound constant 2.220039 the only post-1946 r_3 constant on a refereed track. [HEURISTIC]

### Gaps
- I did not access the Duke Math. J. or Project Euclid "advance publication" list.
- MathSciNet (subscription) and zbMATH Open were not queried.
- I did not check homepages for Raghavan, Morris, Ortega, Rué or Korsky.
- I cannot see submission status (under review or not) for any of these.

---

## Q3. Who cites Kelley–Meka, Raghavan, EHPS and OpenAI family 159 in 2025–26, and does any citing paper state a new bound or misquote one?

### Takeaway
The full citation graphs could not be retrieved: OpenAlex and Semantic Scholar returned HTTP 429, and scite requires a subscription. Targeted reading found no citing paper with a new r_k(N) bound, but **two misquote patterns**:
- **Krause–Mousavi–Tao–Teräväinen cite "Raghavan [Theorem 1.4]" with the abstract's weaker (log log N)^{−1}**, whereas v3's Theorem 1.4 has (log log N)^{−1/6}.
- **Cao uses the abstract form**, which gives w(3,k) ≤ exp(O((log k)⁶(log log k)⁶)).

Sabatini uses the correct v3 form and also cites OpenAI 159 ("claimed"). Xie catalogues OpenAI 159 without stating a bound. Peluse's Aug 2026 Bull. AMS survey is stale on arrival: it gives 1/9 as the record.

### Cited Findings
- **Citation counts, as of 30 Nov 2026:**
  - OpenAlex citing works: KM 135; BS 1/9 57; BS exposition 44; LSS k≥5 50; EHPS 28; Raghavan 14; Fox–Hunter 3; MOR 1.
  - Semantic Scholar: Raghavan 9; LSS inverse theorem 22.

  Sources: [OpenAlex KM](https://api.openalex.org/works/doi:10.48550/arXiv.2302.05537), [OpenAlex Raghavan](https://api.openalex.org/works/doi:10.48550/arXiv.2603.27045).
- **KMTT 2608.19525** (Krause, Mousavi, Tao, Teräväinen; 20 Aug 2026). The text says "the best result for k=3 is due to Raghavan [24, Theorem 1.4]", then lists |A| ≪ N·exp(−c₃(log N)^{1/6}(log log N)^{−1}). v3's Theorem 1.4 has exponent −1/6. The statement is weaker but still true, so this is a mis-transcription. Source: [arXiv HTML 2608.19525v1](https://arxiv.org/html/2608.19525v1). [PROVEN] (documentary)
- **Cao 2609.31798** (25 Sep 2026). Cao quotes Raghavan as (log n)^{1/6}/log log n and derives w(3,k) ≤ exp(O((log k)⁶(log log k)⁶)). The paper contains only **Theorem 1.1 and Theorem 2.1**: there is no "Theorem 1.4" in it. Source: [arXiv HTML 2609.31798v1](https://arxiv.org/html/2609.31798v1). [PROVEN] (documentary)
- **Sabatini 2611.14464** (10 Nov 2026).
  - Quotes Raghavan as r_3(N) ≪ N·exp(−c(log N/log log N)^{1/6}), which is correct for v3.
  - Cites EHPS24, and says "it seems a common belief" that Behrend is the right order.
  - Writes "In a preprint dated 23 September 2026, OpenAI … claimed a proof that … r_k(N) ≪_k N·exp(−c_k(log N)^{α_k})".
  - Gives Gowers as the k ≥ 4 bound, omitting Green–Tao and LSS.

  Source: [arXiv HTML 2611.14464v1](https://arxiv.org/html/2611.14464v1). [PROVEN] (documentary)
- **Xie 2610.17090** (12 Oct 2026, math.HO, also Zenodo DOI 10.5281/zenodo.23319145). A catalogue of 38 of the 372 OpenAI families. Family 159's row reads "Erdős reciprocal-sum conjecture; quasipolynomial Szemerédi", with the instrument "Triangular polynomial cells … density increment that never resets to a sub-progression … turning log log N into log N", marked "new architecture". Novelty is labelled provisional and no Lean was compiled. Source: [arXiv 2610.17090](https://arxiv.org/abs/2610.17090), [HTML](https://arxiv.org/html/2610.17090v1). [PROVEN] (documentary)
- **Peluse, Bull. AMS (published 12 Aug 2026).**
  - Gives Bloom–Sisask's 1/9 as the record, LSS k ≥ 5 as Theorem 1.4 and Green–Tao for k = 4.
  - Writes Rankin's exponent as 1/⌈log k⌉ without the base-2 subscript.

  Source: [arXiv HTML 2509.22962v1](https://arxiv.org/html/2509.22962v1), [DOI](https://doi.org/10.1090/bull/1883). [PROVEN] (documentary)
- **Kıral** distinguishes Raghavan's abstract (−1) from Theorem 1.4 (−1/6) correctly — [Zenodo PDF](https://zenodo.org/records/24643030/files/Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf).
- **Abstracts that cite KM (2025–26) and use the method elsewhere, without new r_3 bounds:**
  - Yao Zhi 2610.03750 ("local Kelley–Meka mechanism");
  - Wang–Wu–Yang 2609.40273 (quantum NOF);
  - Liu–Lovett–Mittal 2602.09290 (parallel repetition);
  - Schildkraut 2512.15125;
  - Kelley–Lyu 2505.01587;
  - Beker 2501.10203;
  - Cui–Liu–Woodruff 2611.06717 (combinatorial BMM in n³/2^{Ω(√log n)}).

  Source: arXiv API sweep abstracts, e.g. [2611.06717](https://arxiv.org/abs/2611.06717). [PROVEN] (documentary)
- **Costa 2609.06303** uses "a consequence of an OpenAI construction". The abstract does not name the family. Source: [arXiv 2609.06303](https://arxiv.org/abs/2609.06303). [UNVERIFIED] (which family)

### Inferences
- Abstract-versus-theorem drift spreads: abstracts are what citers copy. Raghavan's abstract was never updated to −1/6, so at least two 2026 papers (KMTT and Cao) and one project ledger (V_connections V27) carry the −1 form. [HEURISTIC]
- The Grok seat's R16 is muddled. It says Cao's "abstract-level upper bound … is weaker than the paper's Theorem 1.4". Cao's abstract contains no upper bound and Cao has no Theorem 1.4. The sharper exp(O((log k)⁶ log log k)) follows from **Raghavan v3's** Theorem 1.4, not from Cao. [PROVEN] (documentary)
- Note also that Raghavan's abstract was stronger than his Theorem 1.4 in v1 and v2, and weaker in v3. "Raghavan's bound" therefore has no single version-free meaning. [PROVEN] (documentary)

### Gaps
- OpenAlex `cites:` listings returned HTTP 429 even with backoff, so complete 2025–26 citing lists for KM, Raghavan and EHPS are missing.
- Semantic Scholar returned 429 and scite is paywalled.
- Nobody tracks citations to OpenAI family 159: it has no DOI. Only full-text hits found by hand exist (Sabatini, Xie).
- I did not read the full text of every 2025–26 KM citer, nor every EHPS citer (28 per OpenAlex).

---

## Q4. What exactly does Raghavan's Theorem 1.4 say in v1, v2 and v3 (domain, log log power)?

### Takeaway
- **v1 (27 Mar 2026):** domain **Z/NZ with N > 1 odd**; (log log N)^{**−1**}.
- **v2 (1 May 2026):** domain **{1,…,N}**, keeping the vestigial hypothesis "N > 1 odd"; (log log N)^{**−1**}.
- **v3 (15 May 2026):** domain **{1,…,N}**, no parity hypothesis; (log log N)^{**−1/6**}, equivalently exp(−c(log N/log log N)^{1/6}).
- In every version the coarse form is exp(−(log N)^{1/6−o(1)}), the abstract keeps (log log N)^{−1}, and v2 and v3 describe themselves as "Revised to fix a couple of typos".

### Cited Findings
- **v1 Theorem 1.4:** "Let N>1 be an odd positive integer. Let A ⊆ Z/NZ have no nontrivial three-term arithmetic progressions." Then |A| ≤ exp(−log(N)^{1/6−o(1)})N, and more specifically ≤ exp(−Ω(log(N)^{1/6} log log(N)^{−1}))N. The abstract states the {1,…,N} result with log log(N)^{−1}. Source: [HTML v1](https://arxiv.org/html/2603.27045v1). [PROVEN] (documentary)
- **v2 Theorem 1.4:** "Let N>1 be an odd positive integer. Let A ⊆ {1,…,N} …", with the same bounds as v1 (log log^{−1}). Source: [HTML v2](https://arxiv.org/html/2603.27045v2). [PROVEN] (documentary)
- **v3 Theorem 1.4:** "Let A ⊆ {1,…,N} have no nontrivial three-term arithmetic progressions." Then |A| ≤ exp(−log(N)^{1/6−o(1)})N, and more specifically ≤ exp(−Ω(log(N)^{1/6} log log(N)^{−1/6}))N. Source: [HTML v3](https://arxiv.org/html/2603.27045v3). [PROVEN] (documentary)
- **Shared and changed text across versions:**
  - All three state Theorem 1.5 identically: for A ⊆ F_q^n, |A| ≤ exp(−Ω(log(N)^{1/5}))N with N = q^n. Raghavan calls this "not a new result".
  - The Behrend comparison reads exp(−log(N)^{1/2+o(1)}) in v1 and exp(−log(N)^{1/2−o(1)}) in v2 and v3, so the sign of the o(1) was corrected.
  - The acknowledgements add Fred Tyrrell in v2 and Fred Tyrrell and Mark Lewko in v3.

  Source: HTML v1–v3 (links above). [PROVEN] (documentary)
- **Submission history:** v1 Fri 27 Mar 2026 23:21:02 UTC; v2 Fri 1 May 2026 22:45:48 UTC; v3 Fri 15 May 2026 00:46:03 UTC; each 19 KB. Comments: v1 "24 pages. Comments welcome!"; v2 and v3 add "Revised to fix a couple of typos". Source: [abs v3](https://arxiv.org/abs/2603.27045v3). [PROVEN] (documentary)

### Inferences
- The v3 change from (log log)^{−1} to (log log)^{−1/6} is a substantive strengthening presented as a typo fix. It is consistent with the proof's final inequality log N ≪ L⁶ log L, which gives L ≫ (log N/log log N)^{1/6}. [HEURISTIC]
- The v1 domain Z/NZ (N odd) transfers to {1,…,N} by the standard embedding [N] ⊂ Z/(2N+1)Z, the same embedding Kıral uses. The domain change is harmless. The "N odd" left in v2 is vestigial. [HEURISTIC]
- FRONTIER.md calls Raghavan "May 2026 preprint". v1 dates from March; v3 is from May. [PROVEN] (documentary)

### Gaps
- I did not diff the PDFs line by line. I could not determine whether other quantitative statements changed between versions, for example Proposition 4.2 or the Bohr-radius lemmas.

---

## Q5. How do Ergezer's 45 chunks relate to "12.58M chunks / millions of CP-SAT subproblems", and what certifies each closed chunk?

### Takeaway
**The 45 are not top-level chunks.** The funnel runs as follows.
1. The full depth-24 AP-pruned chunk space has **12,582,912** chunks (tier T3). Only about 111,000 chunk IDs were ever run.
2. The 100k expansion batch (IDs [11575, 111575)) gave **93,929 INFEASIBLE and 6,071 UNKNOWN** (tier T2) by CP-SAT at a 60-s wall.
3. A **uniform random sample of 100** of the 6,071 was recapped at 300 s, leaving **45 survivors** (tier T1).
4. The 8-hour **HiGHS MIP** audit closed **25** (T1a).
5. **CDCL closed 18 of the remaining 20 with DRAT proofs verified by drat-trim** (T1b∖T1c; LRAT for chunks 32735 and 63231).
6. **2 remain open** (T1c = {40959, 48895}).

Certification by layer:
- CP-SAT infeasibility verdicts carry **no certificates**.
- HiGHS closures carry **no certificates** (they are solver claims).
- Only the 18 T1b∖T1c chunks have checked DRAT.
- All of them, the DRAT proofs included, sit **conditionally on OEIS-derived window-cardinality constraints**.

### Cited Findings
- Broad-pass table (§3.1):
  - [575, 1575): 1,000 chunks, 799 INF, 201 UNK, with no window bounds.
  - [1575, 11575): 10,000 chunks, 6,967 INF, 3,033 UNK with no window bounds; and 9,835 INF, 165 UNK with window bounds.
  - [11575, 111575): 100,000 chunks, 93,929 INF, 6,071 UNK.

  "The surviving chunk count for N = 212, K = 44 at depth 24 is 12,582,912, roughly 75% of the raw 2^24 count." Source: [arXiv HTML 2606.04016v1](https://arxiv.org/html/2606.04016v1). [PROVEN] (documentary)
- Tier definitions:
  - T1 is "the 45 chunks that survived the 300-s recap of a random 100-chunk sample from the 6,071 broad UNKNOWNs".
  - T1a is "25 … closed by the full 8-h HiGHS audit".
  - T1b is "20 … left UNKNOWN … all with dual bound 0.0".
  - T1b∖T1c is "18 … closed by CDCL and independently verified by DRAT checking".
  - T1c is {40959, 48895}.
  - T2 is "the 6,071 UNKNOWN chunks"; T3 is "the full 12,582,912-chunk AP-pruned depth-24 sweep".

  Source: same. [PROVEN] (documentary)
- Refinement: the Sample-100 and Sample-500 refinement streams emitted 299,375 and 2,076,105 subchunk rows. These rows are the "millions of CP-SAT subproblems", with "zero FEASIBLE". The paper states that "The 6,071 UNKNOWN chunks of the expansion batch were not fully refined", and that the campaign "did not produce a formal proof of r_3(212) = 43". Source: same. [PROVEN] (documentary)
- The model has "212 Boolean variables and 11,130 3-AP triple inequalities", a lex symmetry break, and window-cardinality inequalities "derived from the known values of r_3(L) for L ≤ 211" (OEIS A003002). The solver is OR-Tools CP-SAT with 8 workers. Compute is about 2,276 + 375 + 1,978 + 598 + 360 + … worker-hours (retained-log estimates). Source: same. [PROVEN] (documentary)
- The Zenodo bundle (10.5281/zenodo.20463334; created 31 May 2026, updated 10 Jun 2026; 460 unique downloads):
  - DRAT tar parts of about 20.6 GB and 36.6 GB; LRAT tars of about 19.5 GB (chunk 63231) and 31.2 GB (chunk 32735); a 42 MB core. About 108 GB in total.
  - verification_summary_final.json expects 18 of 18 "VERIFIED".
  - A note says earlier `lrat_4h` and `lrat_12h` directories were produced with the wrong `drat-trim -l` flag.

  Source: [Zenodo API record](https://zenodo.org/api/records/20463334). [PROVEN] (documentary)

### Inferences
- The project rows "45 chunks: 25 MIP, 18 DRAT, 2 open" (V_structure-variants V13) are accurate about T1. Read as a measure of how far the search got, they understate the open space by about five orders of magnitude.
  - About 12.47M depth-24 chunks were never attempted.
  - 5,971 broad UNKNOWNs of T2 were never recapped.
  - 55 of the 100-sample were closed only by CP-SAT, without certificates.

  [PROVEN] arithmetic from the paper's numbers.
- **The DRAT certificates are conditional.** They certify unsatisfiability of a CNF that includes window constraints from OEIS values for L ≤ 211, which rest on the Cariboni b-file and earlier work. A wrong small value in A003002 would make the pruning unsound. [HEURISTIC]
- **Date conflict.** The Grok seat (G-S22, R56, R69) dates Ergezer as "2026-08-24". The arXiv API shows v1 only (31 May 2026), and the Zenodo record was created 31 May 2026. I found no source for "2026-08-24". [PROVEN] (documentary)
- The paper is filed under **cs.LO** (logic in CS), which hides it from math.CO and math.NT listings. [PROVEN] (documentary)

### Gaps
- I did not download or replay the 108 GB of artifacts or the 18 DRAT proofs.
- I did not check whether HiGHS's T1a infeasibility claims are exact. MIP solvers can be numerically unsound.
- I did not check whether the chunk-ID ranges sampled are representative. The paper itself reports structural non-uniformity across chunk IDs.

---

## Q6. Status of the late-Nov 2026 cap-set entries (Lu 2611.30110; LaVerdi 2.2296) and of the A003004 draft a(116) = 68

### Takeaway
- **Lu's Λ > 2.22920646813** is an unrefereed arXiv v1 (23 Nov 2026) with ancillary code. Tao's constants page lists it as the **unstarred** best lower bound.
- **LaVerdi's Λ > 2.2296357841** is a GitHub certificate package (commit aa3817c, 26 Nov 2026 02:04 UTC). It is **starred**, meaning "minimal verification". It depends on Lu's unchecked lemmas, and the README says it was not posted or submitted.
- **A003004 a(116) = 68** is a *proposed* OEIS draft (Shinichi Jo, 28 Nov 2026), not yet approved. I checked the witness: it is valid.

### Cited Findings
- **Teorth page 4a.**
  - Lower bounds listed: 2 (trivial), 2.1146 (P1970), 2.2101 (CF1994), 2.2173 (E2004), 2.2180 (T2023), 2.2202 (FunSearch), 2.2203 (X-evolve 2025), 2.2292 [L2026] and 2.2296* [LaV2026]. Upper bound 2.756 (EG2016).
  - Lu's construction is described as a two-colour recursion over 7-dimensional slot alphabets from a reflection-symmetric 512-cap in F_3^8, synchronised by closed walks on a 352-row family on 14 points, and "certified Λ > 2.229206468135 by exact spectral certificates".
  - LaVerdi's entry: a new 372-row synchroniser family, walk length L = 17, "two independent referee checkers and 43 negative controls at commit aa3817c"; "prepared with AI assistance (Claude, Anthropic; OpenCode)".

  Source: [teorth 4a](https://teorth.github.io/optimizationproblems/constants/4a.html). [PROVEN] (documentary)
- **Meaning of the asterisk:** "Bounds for which the level of available verification is currently at minimal levels will be marked with an asterisk". The main table shows "4a Cap set constant 2.2292 (2.2296*) 2.756". Source: [teorth index](https://teorth.github.io/optimizationproblems/). [PROVEN] (documentary)
- **Lu's abstract:** "the exponential growth constant Λ = lim r_3(d)^{1/d} is strictly greater than 2.22920646813". It mentions a 2×2 transfer matrix, spectral dominance, iterative amplification, and "certified by finite enumeration and exact integer comparisons". The paper has 29 pages with ancillary files. Source: [arXiv 2611.30110](https://arxiv.org/abs/2611.30110). [UNVERIFIED]
- **LaVerdi's README.**
  - It says the work takes from Lu, without re-derivation, Lemma 5.1/Appendix C, Proposition 5.2/Appendix B, Proposition 2.3, Theorem 4.1 and A.5.
  - It also assumes, for the headline L = 17 chain, "the validity of his construction at walk length L = 17 instead of 14". A reader who stays within Lu's L = 14 setting should use the `cb_*` chain, which gives > 2.2296193028.
  - "None of Lu's code was run."
  - An optional seed-free chain from z = 2 certifies > 2.229635784112 "without Lu's seed".
  - The repository was created 2026-11-26 02:03:44 UTC. The last commit, c700304 on 27 Nov ("Rename verification section"), was pushed after the cited commit aa3817c. There is no licence and there are 0 stars.

  Sources: [README via GitHub API](https://github.com/alexanderlvdi/capset-lower-bound-), [tree @aa3817c](https://github.com/alexanderlvdi/capset-lower-bound-/tree/aa3817c). [PROVEN] (documentary)
- **A003004 draft.**
  - Edit #54 (Sat 28 Nov 2026 21:52:56 EST) adds the b-file b003004_1.txt for n = 1..116 and the link "A 68-element 5-term-progression-free subset of {1,...,116}".
  - Andrew Howroyd comments "All this for 1 term?" and corrects the alphabetical order of the links.
  - Jo replies: "The only item added is a(116) = 68 … Combined with the known result that the maximum value for 1 through 115 is 67, this proves that 68 is the maximum".
  - Michel Marcus edits the link text (#58) and the status (#59) at Sun 29 Nov 03:02 EST. The draft's STATUS is "proposed". The published entry still reads "n = 1..115", last modified 30 Nov 2026 04:19 EST.

  Sources: [draft](https://oeis.org/draft/A003004), [history](https://oeis.org/history?seq=A003004), [published](https://oeis.org/A003004). [PROVEN] (documentary)
- **Witness check (my code).**
  - The attached witness lists exactly 68 distinct integers in [1, 116], beginning 1, 2, 3, 4, 6, 7, 8, 9, 11 and ending 113, 114, 115, 116.
  - An exhaustive search over all starts a and differences d ≥ 1 found **no 5-term AP**.
  - The draft b-file ends with "115 67, 116 68".

  So a(116) ≥ 68. Since a(116) ≤ a(115) + 1 = 68, a(116) = 68, conditional on a(115) = 67 (Cariboni 2018). Source: [a003004_1.txt](https://oeis.org/A003004/a003004_1.txt). [PROVEN] (conditional on the b-file)
- **Holden (14 Nov 2026):** caps of 1104 points in F_3^9 and 5744 in F_3^{11}, from a reflection lift of Calderbank–Fishburn's 236-cap and substitution in Hill's 112-cap. These are finite-dimensional records with per-dimension rates (about 2.178 and 2.197) below 2.2202. Source: [arXiv 2611.19543](https://arxiv.org/abs/2611.19543). [UNVERIFIED]

### Inferences
- LaVerdi does not independently confirm Lu. It reuses Lu's construction lemmas and extrapolates them to L = 17. The z = 2 chain removes only Lu's *seed*, not his lemmas. The key open audit is still an independent replay of Lu's certificates and proofs. [HEURISTIC] (agrees with V_analogues)
- Tao's page marks Lu unstarred and LaVerdi starred, although both are unrefereed. The asterisk reflects how much verification was available, not refereeing, so "unstarred" does not mean "published". [PROVEN] (documentary)
- The a(116) value is mathematically trivial given a(115): Lipschitz plus a witness. Its significance is that the r_5 frontier had not moved past n = 115 since Cariboni's 2018 work. [PROVEN] (documentary)

### Gaps
- I did not run Lu's ancillary code or LaVerdi's checkers (policy and time).
- I could not determine whether OEIS editors will approve the draft, or when.
- I did not check whether a(115) = 67 has an independent certificate. The Grok seat's G2 DRUP runs may cover part of the range: see `grok-dossier/lab`.

---

## Gaps, holes and blindspots

1. **The citation graph is incomplete.** OpenAlex `cites:` returned HTTP 429 after the first batch, Semantic Scholar returned 429, and scite requires a paid plan. The 2025–26 citing lists for KM (135), BS (57), LSS (50), EHPS (28) and Raghavan (14) were not enumerated. The only reliable data are counts.
2. **The arXiv sweep is keyword-limited.** It missed Holden's "caps" title, and it can miss abstracts that say "Salem–Spencer", "corner-free", "AP-free" or "4-AP" without the listed phrases.
3. **The 23–24 Nov window is complete for math.CO and math.NT only.** That covers primaries and cross-lists; primaries in math.CA, math.DS, cs.CC, cs.DM and cs.IT without a cross-list are unchecked.
4. **Non-arXiv venues are only partly covered.** viXra, HAL, OSF, SSRN, Preprints.org, ResearchGate, ScienceOpen, CNKI and eLibrary.ru were not searched, nor were Chinese, Russian or Japanese literatures. projectdiderot.com (Pollard–Codex) was not scanned for other r_k claims.
5. **MathSciNet and zbMATH Open** were not queried.
6. **Duke's advance-publication list** was not accessed. "To appear" rests on one author page, and Hunter's page disagrees by omission.
7. **Proofs not read or checked:**
   - OpenAI family 159;
   - Okawa's PFR note;
   - Tantisukarom's B36 and B37;
   - Ferudun;
   - Gad-Allah (full text);
   - Lewko 2605.19310;
   - Conlon–Fox–Pham 2605.13628.
8. **Certificates not replayed:** Lu, LaVerdi, Strjker, 555tery (the project replay exists, but there is no external one), Ergezer DRAT/LRAT (about 108 GB), and Tantisukarom's n ≤ 62 certificate.
9. **Kıral's two errata and the main argument** (Raghavan's Example 3.1 regularity mismatch and the repaired Lemma 4.4): I verified only the Theorem 4.9 counterexample. Nobody outside AI tooling has checked Kıral's main argument.
10. **Raghavan's PDFs were not diffed** beyond Theorem 1.4, the Behrend sentence and the acknowledgements.
11. **The 2,071 sweep hits outside math/CS were discarded by category.** Physics or q-bio papers using "arithmetic progression" in a different sense are a minor risk.
12. **erdosproblems.com** (page and forum) was not re-fetched, per the crawler policy noted in 90 §G1. I relied on the coordinator's verbatim text of 27 Nov.
13. **Tool failures:**
    - Firecrawl credits were exhausted (daily allowance), so the Kıral PDF was read through Tavily.
    - One OpenAlex job and one Zenodo job were stopped after repeated 429s or timeouts.
    - Zenodo's `sort=newest` with OR semantics produced junk, so phrase queries were used instead.
14. **No human expert checked anything here** (P10 in 90 is still outstanding). This pass also runs on a Claude-family model, which grades Claude-generated proofs (Kıral, LaVerdi).
15. **Kıral's other manuscripts:** the same compiler posted "An Exceptional-Set Bound for Erdős Problem 1181" (Zenodo 24644402) on the same day. Whether it signals a pattern of unreviewed AI output was not assessed.
16. **The meaning of "verified" in BOUND_ZOO.** It is applied to arXiv-only results (B003, B012). The register has no venue column.

## Contradictions / disputed points

1. **Bloom–Sisask exposition exponent (C-01 in 90).** 90 §1 "settled" the point with "arXiv:2302.07211v2 abstract says 1/11. Two ledgers are wrong to say 1/12". In fact:
   - v1 (Feb 2023) says 1/11;
   - the **published ENT version (31 Dec 2023) says 1/12**;
   - v2 (Apr 2025) says 1/11;
   - **v3 (13 May 2025, current) says 1/12**.

   So 1/12 is the current and published statement, and 90's resolution reversed the truth. Sources: [v1](https://arxiv.org/abs/2302.07211v1), [v2](https://arxiv.org/abs/2302.07211v2), [v3](https://arxiv.org/abs/2302.07211v3), [ENT](https://msp.org/ent/2023/2-1/p02.xhtml).
2. **Raghavan's abstract versus his theorem.** The abstract (all versions) gives (log log)^{−1}. Theorem 1.4 gives −1 in v1 and v2 and −1/6 in v3. Citing papers split: KMTT and Cao use −1; Sabatini and Kıral use −1/6.
3. **KMTT cite "Theorem 1.4" but transcribe −1,** which disagrees with the v3 Theorem 1.4 they reference.
4. **Grok R16 versus Cao's text.** Cao has no Theorem 1.4 and no upper bound in the abstract. R16's attribution is wrong.
5. **Ergezer's date.** The Grok seat says 2026-08-24 (G-S22, R56, R69). arXiv v1 (the only version) and Zenodo both say 31 May 2026.
6. **EHPS venue.**
   - Sauermann's page: "Duke Math. J., to appear".
   - Hunter's page: "Arxiv".
   - arXiv, Crossref and OpenAlex: no journal.
   - 90 §7: "No journal record found".
7. **An internal reference on Hunter's homepage.** "New lower bounds for r_3(N) … later merged into paper 21", while EHPS is item 24 in the current list. The numbering has probably drifted.
8. **Ergezer's "45 top-level chunks" versus "12.58M chunks / millions of subproblems"** (C-10 in 90). Resolved in Q5: the 45 are survivors of a sample of a sample, and "12.58M" is the size of the unrun T3 space.
9. **ATLAS.md line 200** writes "555tery 2026 | 2√(log₂(250/73)) | 2.219010…". But 2√log₂(250/73) = 2.665303; 2.219010 is the natural-log form 2√ln(250/73). The base label and the value disagree.
10. **FRONTIER.md's "Raghavan's May 2026 preprint".** v1 is from 27 Mar 2026; only v3 is from May.
11. **The Bull. AMS survey (published 12 Aug 2026) presents 1/9 as the k=3 record,** five months after Raghavan's v1. Being refereed does not make it current.
12. **Teorth starring is asymmetric.** Lu (unrefereed arXiv) is unstarred; LaVerdi (unrefereed GitHub) is starred.
13. **"Cap set constant" has two meanings.** On Tao's page it is C₄ = lim r(n)^{1/n} ∈ [2.2292, 2.756]. In Liu's subrank manuscript and the tensor literature it is c₃ = (3/8)(207+33√33)^{1/3} ≈ 2.7551, the slice-rank bound. Source: [Zenodo 23331318](https://doi.org/10.5281/zenodo.23331318).
14. **Liu's Zenodo record** has publication_date 2025-02-13 but was created on 2026-10-13: the metadata is backdated.
15. **The OpenAI 159 bound in the paper versus in Lean** (from the dossier, not re-checked). The paper claims exp(−c_k(log N)^{ε_k}); the Lean predicate proves exp(−c_k(log log N)^{1+η_k}). Sabatini cites only the paper's claim.
16. **Peluse's Bull. AMS text** writes Rankin's exponent as 1/⌈log k⌉ without a base. The correct base is 2, and the bare log reads as natural. This is a notational hazard.

## Weird, opposite and distorted angles in this scope

- **The abstract as an attractor.** Abstracts are the most-read and least-updated part of a paper. Raghavan's abstract undersells his theorem, and Bloom–Sisask's v1/v2 abstract oversold theirs (1/11 against the published 1/12). Citers inherit whichever version they read. A "bound" in the literature is a distribution over versions, not a single number.
- **Uncanny-valley verification.** In the final week (23–29 Nov 2026) the frontier claims were the following:
  - Lu (human, with code);
  - LaVerdi (Claude/OpenCode-assisted);
  - Kıral (written by Claude Code and reviewed by ChatGPT and Codex);
  - Strjker (provenance undisclosed in the README);
  - 555tery (Lean-checked);
  - A003004 (a human witness).

  This dossier is written by a Claude-family model, so the evaluator shares training lineage with the authors of two of these claims. Agreement here is weak evidence.
- **A sample of a sample.** Ergezer's "hard pocket" of 2 chunks is the residue of a 100-chunk random sample drawn from 6,071 unknowns in one 100k batch of a 12.58M space. "Only 2 chunks remain" can be misread as "nearly proved".
- **A certificate of a conditional.** The DRAT proofs certify UNSAT *given* window inequalities derived from earlier, unchecked values for L ≤ 211. The certificate is only as strong as the oldest link in the chain.
- **Gains that never show at any computable N.** Moving the constant C in the third decimal place (EHPS to Strjker, or EHPS to 555tery) changes densities by a factor of 2 only beyond N ≈ 10^{1.66×10⁷} (Strjker) or N ≈ 10^{1.97×10⁵} (555tery). Kıral's removal of (log log N)^{−1/6} is similarly asymptotic. The frontier moves in quantities that no computation can see, while #142 demands an exact asymptotic.
- **The opposite direction.** Every 2026 movement on r_3 (Raghavan, Kıral, EHPS, 555tery, Strjker) tightens one side within the same exponents, 1/6 and 1/2. Nobody claims to change the exponent gap. For cap sets, all movement since 2022 is on the lower side (Tyrrell through LaVerdi), and Karingula–Lovett (Sep 2026) proves the slice-rank method cannot give exponential savings for k ≥ 4 APs. One upper-bound engine is formally closed for longer progressions.
- **Products never suffice.** Hametner–Tyrrell (Jun 2026) prove that no fixed cap set gives the optimal constant through products. Strjker's D4 block is an integer-setting echo: EHPS's 2-D block, squared, is beaten in 4-D. This suggests the EHPS-type constant is a supremum that is never attained, the same "Fekete" shape as the cap-set constant. [SPECULATION]
- **The recurring number 73.** Strjker's 2-D fibre block has limit area 73/288, and 555tery's constant is 2√ln(250/73). Is the 73 shared structure or a coincidence? [SPECULATION; not followed]
- **Notation collisions that confuse keyword sweeps.**
  - r_3(n) is also the number of representations as a sum of three squares (Filaseta–Klein–Sabuncu, [2412.01988](https://arxiv.org/abs/2412.01988)).
  - "Roth's theorem" is also the Diophantine approximation theorem (2603.10561, 2601.11376, 2610.17589).
  - The "Behrend function" belongs to enumerative geometry (2611.18432, 2608.04713).
  - "Kelley" also names Kelley–Morse set theory and Kelley's cutting-plane method.
  - "Progression-free survival" is an oncology term (several Zenodo hits).
  - These can hide relevant hits behind noise. Ergezer's #142-relevant paper was filed in cs.LO.
- **An identifier collision.** The aiXiv identifier 2611.03316 is on arXiv the graphene paper "Electron–phonon cooling noise in monolayer and bilayer graphene" (2 Nov 2026). This confirms FRONTIER. Source: [arXiv 2611.03316](https://arxiv.org/abs/2611.03316).
- **Distorted provenance metadata.** Liu's Zenodo record is backdated (pubdate 2025-02-13, created 2026-10-13). Kıral's record lists a "compiler" who disclaims mathematical contribution. OpenAI's 722 manuscripts arrived in one initial commit with "authors" that are models.
- **One term, a whole protocol.** "All this for 1 term?" (an OEIS editor on the a(116) draft) captures a different problem: the exact-value frontier advances one term at a time, under heavy review, while the asymptotic question is about N → ∞.
- **The literal-statement trap.** Raghavan v3's Theorem 4.9, read literally, is false: take a one-point S and k = 1. This happens even in the current best paper. Statement-level slips survive three versions and expert acknowledgements, and an AI pipeline caught this one.

## Leads not followed (and why)

- **OpenAlex `cites:` listings for KM, BS, LSS, EHPS and Raghavan.** HTTP 429 persisted. Rerun later from another IP or with an API key.
- **Reading OpenAI family 159 and scanning the 371 other families for r_k claims.** Out of scope for time. Families that cite Kelley–Meka or Szemerédi would be relevant to scope 10.
- **Replaying the Strjker verifier, LaVerdi checkers, Lu's ancillary code and Ergezer's DRAT.** Executing untrusted downloaded code is prohibited under this agent's rules. Ergezer's archive is also about 108 GB.
- **Duke Math. J. advance-publication listing and MathSciNet/zbMATH.** Not accessed (subscription, or no API call made). This would settle EHPS.
- **Reading Okawa's "Roth's theorem via PFR" and Lewko's 2605.19310 for their actual bounds.** Not read; the Zenodo record has no description. A PFR route to Roth is conceptually interesting (scope 02).
- **Costa 2609.06303: which OpenAI construction?** Not read. It could show that OpenAI families are already being cited for Erdős–Sárközy-type problems.
- **The provenance of 555tery's and Strjker's constructions, and the shared 73.** Not compared.
- **Tantisukarom's n ≤ 62 certificate.** It is a re-derivation far below the frontier (211). Low priority.
- **Non-English literature (CNKI, eLibrary) and Lean Zulip/Mathstodon discussion of Kıral and Strjker.** No time. Scope R6.
- **Whether OEIS editors will accept a(116) = 68, and whether a(117) is next.** Leave for a later check.
- **Whether teorth will star or unstar Lu after review.** Leave for a later check.
- **Full-text check of all 28 EHPS citers for misquoted constants.** Base-2 versus natural is a likely confusion, as in the ATLAS line 200 case. Not done.
