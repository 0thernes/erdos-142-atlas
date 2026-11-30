AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, k4plus-ratio-sources reconciler), 2026-11-30 PT.

# R · k ≥ 4 bounds, the ratio question r_k/r_{k+1}, and the Erdős primary sources — reconciled digest

## 1. Scope, inputs, outputs

**Scope.** Upper and lower bounds for r_k(N) with k ≥ 4 (human, preprint and AI-claimed), exact values for k = 4, 5, 6, Erdős's question whether r_k(N)/r_{k+1}(N) → 0 and every derived result on it, and the Erdős primary sources, prizes, page history and formal statement history of #142.

**Inputs read in full:** notes 04, 23, 01; ledgers V_k4plus (25 rows), V_extra-ratio-question-and-erdos-sources (25), V_sources (25); 00 §0 and §(a). Read by keyword: 90 (§0, §4 A/B/D/E/F/G, §5, §6, §7, R3), 91 (index and SP-01–06, 21, 22, 35, 36, 49, 50). Consulted for consistency only: note 21 (frontier and venue table), `reconciled/XM_post-snapshot-delta.md`, and GLM `FINDINGS.tsv` (read-only, for ID cross-links).

**Outputs (all in `research_notes/Erdős 142 Opus research dossier/reconciled/`):** `KR_claims.csv` (161 rows), `KR_gaps.csv` (136), `KR_conflicts.csv` (56), `KR_nulls.csv` (33), and this digest. Claims by verify_status: 104 confirmed, 31 corrected, 4 refuted (kept with their original statements), 5 unverified, 17 not-checked.

**Method.** Every ledger row (75) was mapped to a claim with the ledger's verdict applied; duplicates within the cluster were merged under one ASCII dedup key with all origins listed. Notes' headline claims that no ledger checked were added as not-checked, or as confirmed where I re-derived or recomputed them (said so in each row). Six high-stakes claims were re-checked against primary sources today (§6). I recomputed every small-N ratio, threshold and constant in this cluster from the project's OEIS b-file copies (`erdos142-opus-computation/data/oeis/b003002..b003005.txt`, SHA-256 prefixes c9533376, d6c2fd25, 4411f3d8, 40494313) with `py -3.12`, using exact rationals; the script lives in the session scratchpad, not in the project. I did not fetch erdosproblems.com (robots.txt); site facts come from the fetches recorded in 01, 23 and the ledgers.

**Deviations from 00 §(a)** (recorded here as required):
- `claim_tag = documentary` is used for claims about what a source says, when something happened, or the state of a page or database.
- `glm_label` mapping: refereed theorem or primary-read document → `verified`; human preprint or AI manuscript claim → `paper-only`; third-party kernel run → `proof-checked`/`reported`; exact data → `computer-assisted`; dossier derivation → `derived`; heuristic → `speculation`.
- In `KR_gaps.csv` the `status` column holds the bare token; the fix and date of a closed finding sit in `detail` after "Status note:".
- Dedup keys strip diacritics to stay ASCII.
- Reaction handles on the #142 page are not listed (privacy; 90 G4).
- "Confirmed" on a derivation that I re-derived means a same-family re-derivation, not independent confirmation.

## 2. Canonical corrected picture

### 2.1 Upper bounds for k ≥ 4 (as of 2026-11-30)

| k | Best bound | Source and status | Tag |
|---|---|---|---|
| 4 | N(log log log N)^(−c) | Gowers, GAFA 8 (1998): proves **triple** log only; double log announced (ICM 1998) | paper proof, peer-reviewed |
| all k | N(log log N)^(−c_k), c_k = 2^(−2^(k+9)) | Gowers, GAFA 11 (2001), Thm 18.2; includes the double-log k = 4 bound; **best refereed for k ≥ 6** | paper proof, peer-reviewed |
| 4 | N·exp(−c√(log log N)) | Green–Tao, CUP 2009, 180–204 | paper proof, peer-reviewed |
| 4 | **N(log N)^(−c)** | Green–Tao, Mathematika 63 (2017) 944–1040; "appears to be the limit of our methods" | paper proof, peer-reviewed |
| 5 | **N/exp((log log N)^c)**, c ∈ (0,1) | Leng–Sah–Sawhney, MPCPS 177 (2024) 371–413 | paper proof, peer-reviewed |
| ≥ 5 | N·exp(−(log log N)^(c_k)) | LSS arXiv:2402.17995v2 (and inverse theorem 2402.17994v3): **unrefereed, "Submitted"** (re-checked today) | paper proof, preprint |
| ≥ 3 | C_k·N·exp(−c_k(log N)^(ε_k)) | OpenAI family 159, Thm 1.1 (198 pp., dated 23 Sep 2026, released 6 Oct 2026): AI manuscript, ε_k unspecified, Rankin caps ε_k ≤ 1/⌈log₂k⌉; no human has checked §§3–10 | paper-only, **unverified** |
| ≥ 3 | C·N·exp(−c(log log N)^(1+η)), η ≤ ≈0.0856 | OpenAI Lean `QuantitativeDensityTheorem` (L2): built by third parties only, **not** a Comparator target; if sound it beats Green–Tao (k = 4) and LSS (k ≥ 5) in strength class, but α_k = 0 | kernel-checked (third-party), reported |

Erdős #3 (reciprocal sums) is kernel-checked as a Comparator statement (L3) in third-party runs (McBurnett, 2026-10-10, nanoda off; MathVet pass). No run by this team. Its status is **source-dependent**: teorth says "open (Lean)", formal-conjectures says "research solved" (PR #6898), the site shows no status, and AI sites say "closed". The two formal statements differ in shape (FC: frequently k; OpenAI: all k). #3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞ (C7), so formal-conjectures' `variants.lower` (still tagged "open") follows from its own solved `erdos_3`: an internal inconsistency (KR-X-014).

**No human result gives log(N/r_k) ≥ (log N)^c for any k ≥ 4** (negative, corroborated by V09 and note 21). The human exponent α_k is only known to lie in [0, 1/⌈log₂k⌉]; for k = 3 it lies in [1/12 refereed, or 1/6 − o(1) preprint, 1/2].

### 2.2 Lower bounds for k ≥ 4

- **Rankin** (Proc. Roy. Soc. Edinburgh A 65(4) (**1961**) 332–344, DOI 10.1017/S0080454100017726; re-checked today), **Łaba–Lacey** (arXiv math/0108155v1) and **O'Bryant** (EJC 18 (2011) P59, DOI 10.37236/546) give r_k(N) > C·N·2^(−n·2^((n−1)/2)(log₂N)^(1/n) + (1/(2n))log₂log₂N) with n = ⌈log₂k⌉. Rankin's own paper is unread.
- Natural-log leading coefficients a_n = n·2^((n−1)/2)(ln 2)^(1−1/n): **2.35482** (k = 3, 4), **4.69932** (5–8), **8.59457** (9–16), **14.9173**, **25.0081**, **40.9028** (recomputed).
- **Best r_4 lower bound is a 3-AP-free set:** r_4 ≥ r_3 ≥ N·exp(−(2.220039 + o(1))√ln N) (EHPS, arXiv 2406.12290v1; base-2 C = 2.666539). Unrefereed 555tery (2.219010) and Strjker (2.219927) transfer the same way (C5).
- Published lower bounds are flat inside dyadic blocks of k. Hunter's §5.2 remark claims (1 − η)c_k for all k ≥ 3 without proof, and his Kalai-blog comment claims O(c_k/k^(1/5)). The announced paper was **not found** (re-checked today).
- Leading-term crossovers: n = 2 → 3 at ln N ≈ 89.96 (N ≈ 10^39.1); n = 3 → 4 at ln N ≈ 1400 (N ≈ 10^608).
- Cubic level sets are 4-AP-free but worse (constant 2√(3 ln 2) = 2.884). Base-5 digits {0,1,2} give N^0.6826 against N^0.6309 for 3-APs, a toy separation that vanishes for optimised sets. Both are own derivations; I re-derived them.

### 2.3 Exact values and small-N data (OEIS; recomputed today)

| Quantity | Value |
|---|---|
| r_4(142), r_5(115), r_6(147) | 58, 67, 95. Our C1 solver recomputed r_4 ≤ 109 and r_5 ≤ 107; **r_4(110..142), r_5(108..115) and all of r_6 rest on OEIS alone**. A003004 draft a(116) = 68 is "proposed" (witness valid per note 21) |
| r_3/r_4 | 0.625 … 0.569 at N = 10 … 142; in **[0.569, 0.75] only for 17 ≤ N ≤ 142**; equals 1 at N = 1, 2, 4, 5 |
| r_4/r_5, 20 ≤ N ≤ 115 | **[0.656 (N = 94–96), 0.875 (N = 23)]**; 0.746 at N = 115 |
| r_5/r_6, 10 ≤ N ≤ 115 | **[0.818 (N = 26), 1]**; r_5 = r_6 at N = 1–4, 6–9, 11–14, 16–19, 43, 44, 69, 92, 93, 94 |
| Additive gaps | r_4 − r_3 ≥ 3 on 20 ≤ N ≤ 142 (25 at 142); r_5 − r_4 ≥ 2 on 20 ≤ N ≤ 115 |
| Szekeres | r_3((3^k+1)/2) = 2^k true for k ≤ 5; p = 5 case true for k ≤ 3; asymptotically false; first failure unknown |

### 2.4 The ratio question

**Status: open for every fixed k, including r_3 = o(r_4).** The question has essentially no literature (KR-N-004, KR-N-006). It is formalised nowhere: none of the 10 commits of `142.lean` contains it.

| Derived result (dossier; unreviewed; novelty unverified) | Input | Conclusion |
|---|---|---|
| Telescoping corollary: if r_3 ≤ N·exp(−c(log N)^θ) and ⌈log₂k⌉ > 1/θ, then r_3 = o(r_k), so some j < k has liminf r_j/r_{j+1} = 0 | θ = 1/12 (**refereed**: KM FOCS 2023, ENT 2023) | k ≥ **4097**, j ∈ [3, **4096**], upper density ≥ **1/4094** |
| same | θ = 1/9 (BS 2309.02353, preprint) | k ≥ 513, j ≤ 512, density ≥ 1/510 |
| same | θ = 5/41 (announced, unwritten) | k ≥ 257 |
| same | Raghavan v3 Thm 1.4, (log N/log log N)^(1/6) (preprint) | k ≥ 65, j ≤ 64, density ≥ 1/62; removing the log log loss (Kıral) does **not** reach 33 (needs c > a_6 = 33.94 in base-2 units) |
| Uniform form | Raghavan | min over 3 ≤ j ≤ 64 of r_j/r_{j+1} ≤ (r_3/r_65)^(1/62) → 0 |
| Conditional on OpenAI L1 | ε_k | infinitely many j with liminf r_j/r_{j+1} = 0 |
| Additive gap, derived twice (23 D4; 91 SP-06 Lemma G: r_{k+1}(N) ≥ r_k(M) + r_{k+1}(L) for M + 2L ≤ N) | Szemerédi only | r_{k+1} − r_k → ∞ on a natural-density-1 set of N (gain N^(o(1)); says nothing about the ratio) |
| Dichotomy (23 D6) | elementary | r_{k+1}(3N) ≥ 2r_k(N): either r_3 has flat stretches (then limsup r_4/r_3 > 1) or r_3(3N) ≥ (2 − o(1))r_3(N) |
| Block-boundary criterion | O'Bryant | r_{2^n} ≤ N·exp(−c(log N)^θ) with θ > 1/(n+1) gives r_{2^n} = o(r_{2^n+1}); k = 4 needs θ > 1/3 |

Note 23's "refereed j ≤ 2048" is **refuted** (input 1/11 was wrong). **Obstructions:** no comparison of current bounds can separate r_3 from r_4, or any pair inside a dyadic block, and every telescoping chain must start at r_3. Not known: liminf r_{k+1}/r_k > 1 for any specified k; even limsup r_4/r_3 > 1. Nothing excludes r_4 = (1 + o(1))r_3.

Shadows and analogues:
- Hereditary version: PRN (RSA 60, 2022; v2/journal exponent 1 + c).
- Counting version: Fox–Pohoata (RSA 58, 2021, C = 1/25; also answers Er73's f_4(n) = o(n²)).
- Subset sums: Korsky's g_k separates k = 3 from k ≥ 4 at exponential scale.
- F_p^n: 91 SP-36 derives a full-limit ratio result for large p (EKL's p-range unverified). The baseline r_4(F_5^n) ≥ 3.271^n stands against Ellenberg–Gijswijt's 4.4616^n.

### 2.5 Erdős primary sources, prizes, page and formal history

**Origin chain of the ratio question (corrected):**
1. **Er75b** (Journées Arithmétiques de Bordeaux 1974; Astérisque 24–25 (1975) 295–310), p. 307, IV(iii): a **joint Erdős–Szemerédi conjecture** in a generalised form, implying r_{k+1}/r_k → ∞ for every k ≥ 3, i.e. the answer "yes".
2. **Er76g** (lecture, Powai, Dec 1974; J. Indian Math. Soc. 40 (1976), printed 1977) p. 288: "Szemerédi pointed out to me that we cannot even prove" lim r_k/r_{k+1} = 0.
3. **Er80** p. 92 (1978 Fort Collins symposium; Ann. Discrete Math. 6): Szemerédi's remark, plus "not proved even for k = 3".
4. **Site** (since the 2026-04-04 edit): "Erdős remarks … for any k ≥ 3", citing Er80 only. Attribution is a conflation; the scope is fair.

**Prize chronology for #142:**
- Er76g: wish, no prize ("hopeless at present").
- Er80: no prize.
- **Er81 (received 15 Sep 1979): 10 000 dollars** ("probably enormously difficult").
- Er97c: **$1000** (per the site; the text was read only in an unofficial scan, so it is unverified).
- Va99 1.27: order of magnitude, no prize (confirmed from page images).

The site shows $10000 under its highest-on-record policy. Payment runs through the Combinatorics Foundation (Steve Butler) after journal publication. The other $10000 problem is #4. #3 rose from $2500 (Er75b, Er76g) to $3000 (ErGr79, Er80, Er81) to $5000 (Er97c).

**Conventions:** r_k is the maximum size in ET36, Er73, Er76g, Va99, the site and FC; it is the smallest forcing size (max + 1) in Er75b, ErGr79, Er80 and Er81. The difference is irrelevant asymptotically.

**Site state:**
- Last edited 27 Nov 2026 (15:46:41 and 15:46:56; #139 followed 31 s later).
- No statuses shown since the 6 Oct 2026 freeze.
- `/prizes/10000` is a stale mirror of the April text.
- teorth: #142 "open" (2025-08-31).
- One forum comment (jleng01, 9 Aug 2026; identity unverified) asks whether an asymptotic exists at all, rather than one along a subsequence.

**Formal statement (formal-conjectures `142.lean`):**
- It stated Θ (order of magnitude) until 2026-09-12 (PR #5810).
- `variants.lower` was false for k ≤ 1 until 2025-11-11.
- The headline `answer := sorry` is trivially satisfiable by `answer := r`; whether to call this "vacuous" is an equivocation (KR-X-025).
- Convention clash: FC sets maxCard_one = N, OpenAI sets r_1 = 0. The two agree for k ≥ 2.

**Rankin's exponent** appears in four renderings: 1/(k−1) (Er73 p. 119, note 10, BLS per 90), "1/k(k−1)" (a 2024 Kalai-blog comment relaying Elkin, corrected in-thread by Hunter), 1/⌈log k⌉ without base (Peluse, Bull. AMS 2026), and the correct 1/⌈log₂k⌉.

## 3. Corrections table (note claim → corrected claim → ledger)

| Note claim | Corrected claim | Ledger |
|---|---|---|
| 04: Gowers 1998 proves N(log log N)^(−c) | GAFA 8 proves triple log; double log is Gowers 2001 | V_k4plus V01 (re-checked today) |
| 04: Gowers 2001 constant unverified in primary | c_k = 2^(−2^(k+9)), Thm 18.2 | V02 |
| 04: nobody built the OpenAI Lean / ran Comparator | third-party Comparator runs exist (nanoda off); no team replay | V12 (refuted) |
| 04: Green 2026 strings are extraction artefacts | real text, consistent with exponent 1/n | V20 (refuted) |
| 04: Rankin 1960/61 vs 1962 unresolved | 65(4), 1961 | V16 (re-checked today) |
| 04: flat lower bounds "never" exploit shorter APs [PROVEN] | published bounds only; Hunter's claims pending | V19 |
| 04: r_4/r_5 0.69–0.86; r_5/r_6 0.87–0.95 | 0.656–0.875; 0.818–1 (22 equalities) | V24 (recomputed) |
| 04: LSS general-k "accepted" | unrefereed, "Submitted" | V_k4plus overclaim 4 (re-checked today) |
| 04: Er80 sentence quoted as Erdős's | site paraphrase; Er80 credits Szemerédi | V22 |
| 23: BS exposition exponent 1/11 (ENT) [PROVEN] | ENT and arXiv v3: 1/12; v1/v2 abstracts 1/11 | V23-03 (refuted; re-checked today) |
| 23: refereed corollary j ≤ 2048, density ≥ 1/2046 | j ≤ 4096, k ≥ 4097, density ≥ 1/4094 | V23-04 (refuted; recomputed) |
| 23: earliest print is Er76g; attribution Szemerédi | Er75b (1975) joint conjecture; Er76g = earliest "cannot prove" remark | V23-16 (re-checked today) |
| 23: none of KM/BS/Raghavan/Green/FP/Hunter cites Rankin or O'Bryant | KM v6 cites O'Bryant; Green, FP, Hunter cite Rankin; none compares r_3 with r_k | V23-08 |
| 23: EHPS ≈ 2.218 (×3) | 2.220039 (Green's slip) | V23-09 |
| 23: PRN, FP preprints | RSA 60 (2022); RSA 58 (2021) | V23-21 |
| 23: r_3/r_4 ∈ [0.57, 0.75] for N ≤ 142 | only for 17 ≤ N ≤ 142 | V23-25 (recomputed) |
| 23: additive statement "now proved" | unreviewed derivation (one range slip) | V_extra overclaims |
| 23: scans have no text layer; growing-k regime unexplored; F_5^n baseline 3^n | OCR layers exist; Fox–Hunter Cor 2.1; 3.271^n | V_extra omissions |
| 01: V1 added the Er80/Va99 sentence | V1 cited Va99 only; Er80 added 2026-04-04 15:53:42 | V_sources S06 |
| 01: #139 41 s later | 31 s; April batch too | S07 |
| 01: site widened the remark's scope | only the attribution is lost | S11 |
| 01: nobody asserted Behrend sharp | Green 2026's stated prior | S19 |
| 01: `142.lean` "Match (statement-level only)" | Θ until 2026-09-12; trivially satisfiable upper variant | S24 |
| 01: Er81 asks o(n/(log n)^t) | letter c ("for every k and c") | S09 |
| 01 and 23: Er80 venue unverified | 1978 Colorado State symposium, DOI 10.1016/S0167-5060(08)70697-6 | V23-17 |
| 01: Er97c p. 51/52 [PROVEN, P] | unofficial scan, tier W, unverified | S13 |

## 4. Spot checks run today (2026-11-30 PT)

1. **Bloom–Sisask ENT exponent.** MSP abstract (WebFetch, live; MathML) shows **1/12**, published 31 Dec 2023. arXiv 2302.07211 abs pages (Parallel, cache acquired 2026-10-21/26): v1 and v2 say 1/11, v3 says 1/12; all carry the journal reference. Confirms C1 and refutes 90 C-01's reading.
2. **Er75b joint conjecture.** Two OCR extractions of `renyi.hu/~p_erdos/1975-30.pdf` (Tavily, Parallel) contain "Szemerédi and I conjectured that for 3 ≤ k₁ ≤ k₂ … (1)", r^(k)_k = r_k, and the follow-up on r_3/r^(5)_4. Display (1)'s right side and the page number are illegible in OCR, so "= ∞" and "p. 307" rest on V23-16's page-image read. The same text layer confirms "In 1967, Szemerédi proved that r_4(n) = o(n)" and the hypergraph question (8) behind #1178.
3. **LSS venue.** arXiv 2402.17995 v2 and 2402.17994 v3 show no journal reference. Sawhney's publications page (live) lists both as "Submitted" and the k = 5 paper as MPCPS 177(3) 371–413.
4. **Gowers 1998.** The GAFA 8 p. 529 text (mirror PDF, Tavily) says the paper obtains exp exp exp((1/δ)^C) and defers the improved bound. Triple log confirmed.
5. **Rankin.** The Cambridge page (WebFetch) gives Volume 65, Issue 4, 1961, pp. 332–344, DOI 10.1017/S0080454100017726, online 14 Feb 2012.
6. **Hunter's announced k-general paper.** Parallel search plus Hunter's homepage (cache acquired 2026-10-22) found nothing new. The §5.2 text and reference [9] "(in preparation)" are confirmed. The Kalai thread also shows the "1/k(k−1)" rendering of Rankin and Hunter's correction to 1/⌈log₂k⌉.

## 5. Falsifiers for the headline claims

| Headline claim | Observation that would refute it | How to look |
|---|---|---|
| H1. No human bound with α_k > 0 for any k ≥ 4; refereed k ≥ 6 is Gowers 2001 | A human paper (on or before 30 Nov 2026) with S_k ≥ (log N)^c for some k ≥ 4, or a journal version of LSS 2402.17995 | arXiv math.CO/NT listings; citers of LSS and Green–Tao 2017; Sawhney's page |
| H2. OpenAI 159: L1 paper-only; L2 weaker and not a Comparator target; L3 third-party kernel-checked | A strict replay rejecting the solution or showing extra axioms; an error in the paper; a history.md withdrawal | SP-03 replay with nanoda; SP-49 reading; watch `openai/math/history.md` |
| H3. Best r_4 lower bound is inherited from r_3 (2.220039); k ≥ 4 lower bounds have exponent 1/⌈log₂k⌉ | A published 4-AP-specific construction with constant < 2.220039; Rankin 1961 showing another exponent | Hunter's announced paper; AG(m,5) block search; read Rankin 1961 |
| H4. Some j ≤ 4096 (refereed) / 512 / 64 has liminf r_j/r_{j+1} = 0 | An error in Kelley–Meka or O'Bryant (unlikely); a refereed exponent > 1/12 would lower 4097 | Venue watch on 2309.02353 and Raghavan; novelty: MathSciNet |
| H5. r_{k+1} − r_k → ∞ on a density-1 set (derived) | A different-family review finding an error in Lemma G or its counting | SP-06 review and Lean proof |
| H6. Earliest print of the ratio question is Er75b (joint conjecture), then Er76g (remark), then Er80 | An earlier print, or a page image of Er75b p. 307 showing a different display (1) | Read Er77c (LNM 626), ErGr80, Er75b images |
| H7. #142 prize: $10000 (Er81), $1000 (Er97c, unverified) | A licensed Er97c with other wording or amounts | Human reads Er97c pp. 50–52 |
| H8. `142.lean` never contained a ratio statement; Θ until 2026-09-12 | Any commit with such content or other dates | `git log -p` on the file |

## 6. Weird, opposite and distorted angles (kept)

- **Best 4-AP-free sets are 3-AP-free** [documentary]. Lower-bound theory never uses the permission to contain 3-APs, at least for published bounds.
- **Inverted hierarchy at real scales** [numerical_approximation]. The 9-AP-free construction overtakes the 5-AP-free one only near 10^608; at 10^100 the savings are 33.7 / 28.8 / 33.5.
- **The existential ghost** [derived]. A j ≤ 4096 with liminf r_j/r_{j+1} = 0 exists, yet nobody can name it.
- **The opposite conjecture is alive** [documentary]. Nothing excludes r_4 = (1 + o(1))r_3, which is the exact negation of Erdős and Szemerédi's own 1975 conjecture (r_{k+1}/r_k → ∞). The small-N data (r_3/r_4 ≈ 0.57) say the opposite of what theory can prove.
- **Additive, not multiplicative** [derived]. The gap r_{k+1} − r_k is unbounded on almost all N but is N^(o(1)).
- **The ratio question inverts difficulty** [derived]. k = 3 is structurally the hardest pair. k = 64 needs a smaller exponent than today's k = 3 record, but for 64-APs.
- **Erdős's phantom construction** [documentary]. Er73's misprint 1/(k−1) describes a 4-AP construction that would have settled r_3 = o(r_8) with Raghavan's bound.
- **Rankin's exponent mutates in transmission** [documentary]. There are four renderings, and the correction sits in a blog comment.
- **Method limits already beaten** [documentary/speculation]. Bloom–Sisask's stated "natural limit" of 1/7 for the Kelley–Meka method is already passed by Raghavan's 1/6. The bound-comparison route to r_3 = o(r_5) needs θ > 1/3, which they place beyond Bohr-set increments.
- **Machine-verified but humanly open** [documentary]. #3 is "open (Lean)". The "formal proof" link opens a `sorry` challenge file.
- **"Limit of our methods" versus AI leapfrog** [speculation]. Green–Tao 2017 is followed by an AI claim of (log N)^ε for all k with no intermediate human step.
- **Prize inversion** [documentary]. #142 fell from $10000 to $1000 while #3 rose from $2500 to $5000; the "odd" pairing is on adjacent pages of Er97c.
- **Szekeres's formulas** [numerical]. They hold on every computed case and are false asymptotically. ET36 got r(41) = 16 right from a wrong r(20) = 8.
- **Archives and machines that lie** [documentary].
  - The Rényi index serves the wrong paper for Er77c.
  - A rendered page lost fraction bars, so LSS's bound looked like growth.
  - Crossref drops "no" from Szemerédi's 1975 title.
  - A curly apostrophe hid an O'Bryant citation.
  - A search snippet's "1/11" was tagged PROVEN.
  - Note 04 called correct survey text an "artefact".
- **The coloring mirror** [derived]. w(3;r) = o(w(k;r)) follows from two facts Fox–Hunter state side by side; nobody draws it.
- **Is "→ 0" even the right shape?** [speculation]. The only #142 forum comment asks whether asymptotics hold only along subsequences, and r_k/r_{k+1} could oscillate. The OEIS ratios are visibly non-monotone in N.
- **Nonsense-but-instructive** [documentary]. "Uniform in k" is meaningless, since both sides equal N when k > N. The k = Θ(log N) regime has density 1 − o(1) (Fox–Hunter).

## 7. Conflicts summary (56)

Status counts: 41 resolved, 6 source-dependent, 6 open, 2 equivocation, 1 moving-target.

**Open conflicts:**
- **X-014:** formal-conjectures marks `erdos_3` solved but `variants.lower` open.
- **X-020:** the tier of Er97c's content.
- **X-031:** Hongze Li's claimed exponential bound for 4-APs in Z_q^n against Green's list, Karingula–Lovett, and (read literally) Elsholtz–Klahn–Lipnik.
- **X-052:** a possible internal slip in Er75b IV(iii).
- **X-053:** the scope of "probably unattackable" in Er97c.
- **X-054:** Er97c's definition of r_k.

**Source-dependent:**
- #3 status (X-013).
- Er75b, Szemerédi and Schur–Ille dates (X-032 to X-034).
- Prize amount (X-037).
- Threshold statements across lanes (X-047).

**Key resolutions:**
- The ENT exponent is 1/12, and the refereed threshold is 4097 (X-001, X-002).
- The origin chain runs Er75b → Er76g → Er80 → site (X-003, X-004).
- Gowers 1998 is triple log (X-006).
- The Rankin year is 1961 and the exponent is 1/⌈log₂k⌉ (X-008, X-009).
- Third-party OpenAI builds exist (X-012).
- GLM FINDINGS B15 ("Gowers c_k not explicit") is contradicted by Thm 18.2 (X-041).

## 8. Gaps by class (136)

**By class:** gap 68, error 22 (all fixed in this picture), issue 16, concern 10, blindspot 7, hole 6, problem 4, dilemma 3. **By status:** 93 open, 38 fixed, 4 accepted, 1 refuted.

**Ten most important:**
1. **KR-G-030** (problem): the ratio question is open for every k (SP-55, SP-50).
2. **KR-G-011, -012, -013** (holes): no team replay of the OpenAI Lean; nanoda off; QDT not a Comparator target (SP-03).
3. **KR-G-001 and KR-G-014** (gaps): ε_k unspecified, and the 198-page paper is unread by any human (SP-49).
4. **KR-G-033** (hole): Prop D / Lemma G, D3 and D6 are same-family derivations needing an independent check (SP-06).
5. **KR-G-037** (gap): the novelty of the telescoping corollary is unverified (SP-05).
6. **KR-G-050** (gap): Er97c pp. 50–52 have not been read in a licensed copy (a human task).
7. **KR-G-023** (gap): Rankin 1961 is unread (SP-31).
8. **KR-G-028** (gap): Hunter's (1 − η)c_k claim and his announced paper (SP-21).
9. **KR-G-019** (gap): exact values for k ≥ 4 beyond N = 109/107 rest on OEIS alone (SP-09).
10. **KR-G-086 and KR-G-085** (concerns): a local absolute path sits in a ledger's method text, and crawler-policy workarounds were used. Both are decisions for the user.

## 9. Cross-links to other clusters

- **k = 3 upper bounds:** cross-cutting C1–C4 (Kelley–Meka, Bloom–Sisask, Raghavan, Kıral); they set every telescoping threshold.
- **k = 3 lower bounds and constructions:** C5 and C19 (EHPS, 555tery, Strjker; the 4-AP block search in SP-22 and R4).
- **Formal and AI:** C12 and C13 (FC `142.lean`, OpenAI 159; SP-01 to SP-04).
- **Exact values:** C14 and C15 (OEIS, Ergezer; SP-09).
- **Asymptotic existence:** C18 (jleng01's subsequence question; possible oscillation of the ratio).
- **Analogues:** F_p^n, cap sets and C21 (SP-36; Karingula–Lovett).
- **Process:** the X_* inventories and `XM_post-snapshot-delta.md` (BOUND_ZOO B028 states the j ≤ 64 corollary; the Grok seat is uninventoried).

## 10. What nobody checked

- Rankin 1961.
- Er97c's text.
- Er77c, ErGr80, and Er75b pp. 299–305 and 309–310.
- Szemerédi's own papers of 1974–1990.
- The date of the Bordeaux meeting.
- OpenAI §§3–10, ε_k, and a strict multi-kernel replay of the Lean.
- The bodies of Green–Tao 2017 and LSS, for explicit constants.
- Łaba–Lacey's venue.
- Hongze Li's argument.
- Elsholtz–Klahn–Lipnik's p-range.
- A different-family review of Lemma G, D3 and D6.
- MathSciNet and Google Scholar novelty searches.
- Non-English and older literature.
- The #1178 upper-bound literature.
- Exact r_6 values beyond the OEIS b-file.
- Any human specialist pass (P10).
