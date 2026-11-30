AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler formal-ai), 2026-11-30 PT.

# R · formal-ai digest: formalization, the erdosproblems database, AI activity and OpenAI family 159

This digest also serves as the README for the four CSV files of this cluster, which carry no banner of their own.

## 1. Scope, inputs, outputs and method

**Scope.** Lean and Mathlib formalization of r_k(N) (google-deepmind/formal-conjectures, Mathlib, LeanAPAP, plby/lean-proofs, openai/math), the teorth/erdosproblems database and the erdosproblems.com pages, AI activity around #142 and its neighbours, and OpenAI's preprint "Quasipolynomial Bounds for Arithmetic Progressions" (family 159).

**Inputs, read in full** (paths relative to `research_notes/Erdős 142 Opus research dossier/`): `10_formalization_ai_and_database.md`, `14_openai_2026_quasipolynomial_preprint.md`, `V_formal-ai.md` (36 rows), `V_openai-2026-preprint.md` (95 rows), `00_user_playbook_standards.md` §0 and §(a). Read in the parts on these topics: `90_completeness_critique.md` (§§0–8 in full, §9 briefs R5–R6) and `91_subproblems_attack_plans.md` (SP-01 to SP-04, SP-07, SP-31, SP-45, SP-49, §5, §6). Consulted by keyword, to catch conflicts: notes 08a, 21–23, `V_extra-frontier-scan-2026.md`, `X_other_opus_dossier.md`, `reconciled/XM_post-snapshot-delta.md`, and the root `FINDINGS.tsv` (another model's file, read only for finding IDs).

**Outputs** (in `reconciled/`):

| File | Rows | Content |
|---|---|---|
| `FA_claims.csv` | 154 | 114 confirmed, 22 corrected, 1 refuted, 5 unverified, 12 not-checked. Tags: 118 documentary, 21 paper proof, 8 conjecture, 4 kernel-checked, 3 numerical |
| `FA_gaps.csv` | 105 | 38 gap, 18 issue, 16 error, 12 concern, 10 blindspot, 5 hole, 3 dilemma, 2 problem, 1 conflict; 72 open, 30 fixed, 3 accepted |
| `FA_conflicts.csv` | 54 | 35 resolved, 7 open, 7 source-dependent, 3 equivocation, 2 moving-target |
| `FA_nulls.csv` | 44 | dated "searched, found nothing" records |

**Method.** Every one of the 131 ledger rows (V01–V36; P1–P14, T1–T7, L1–L27, Q1–Q10, R1–R20, M1–M5, E1–E9, X1–X3) maps to a claim row, with the ledger verdict applied. Rows that state the same fact in both ledgers are merged under one dedup key, with every origin listed. Corrected statements are canonical. The one refuted claim keeps its original wording. Headline claims that no ledger checked carry `not-checked`. All cross-cutting resolutions C1–C22 were applied. Spot checks against primary sources today: 6, plus 3 checks to settle conflicts (§4).

**Conventions.** Dates are PT. GitHub and arXiv timestamps are UTC and are converted where the time is known. The claim tags follow 00 §(a), plus `documentary` for claims about what a source says or the state of a page or database (a deviation from 00). Every CSV row has `cluster = formal-ai`.

**Not done.** No Lean was built or run: installing toolchains is not allowed, so every kernel statement here is third-party. erdosproblems.com was not fetched, because its robots.txt disallows AI crawlers; site facts come from the caches the ledgers used (2026-11-16 to 11-29).

## 2. The canonical corrected picture

### 2.1 formal-conjectures (FC)

| Fact (as of 2026-11-30) | Tag / status | Rows |
|---|---|---|
| `142.lean` last changed at c55b4a316a (2026-11-23), unchanged at main d0fda09 (2026-11-29 14:20 PT). It holds four sorry'd statements, all `research open`: `erdos_142` (r k ~ answer k), `variants.lower` (hk : 1 < k; r k = o(N/log N)), `variants.isTheta` (Θ) and `variants.three` (k = 3, ~). Answers take k. | documentary; confirmed, re-checked S1 | FA-C-001 |
| The headline is vacuous: `answer := r` closes `erdos_142`, `three` and `isTheta` by reflexivity. FC treats tautological answers as out of scope (policy, not a guard). | derived; confirmed (C12) | FA-C-011 |
| No `3 ≤ k` in `erdos_142` or `isTheta` (k ≤ 2 is degenerate). Issue #8176 proposes `2 < k`. | documentary; re-checked S1 | FA-C-012 |
| False windows: `erdos_142` was false from 2026-10-14 to 2026-11-23 (answer did not depend on k); `lower` was false at k = 0, 1 from 2025-08-27 to 2025-11-11; `upper` could be closed by the answer N until 2026-09-12. The arity defect was **first reported in #7590 (2026-10-24)**, then in #7977 and #8176. | derived; corrected | FA-C-004 |
| History: 10 commits; 4 meaning-changing after creation (#1187, #5810, #7327, #7990). | corrected | FA-C-003, 007 |
| `bench-v1` (7a41db3d, 2026-05-06) froze the Θ main statement and the trivially closable `upper`. #142 is in none of the FC100 subsets. | confirmed | FA-C-008 |
| `erdos_3` is `research solved` (OpenAI link @adc7f124, Palomar linter off), while `lower`, which follows from #3, stays `research open`. **Internal inconsistency, still present.** | documentary; re-checked S1 | FA-C-009, 013 |
| `lower` states an upper bound (misnomer). It was turned into a variant from the page's remark on #3's prize. Issue #8740 (2026-11-29 23:56 PT; open) proposes the [Er80] ratio variant and a rename. No commit ever held a ratio statement. | confirmed | FA-C-016, 020 |
| Audits: #5628 (Epoch, gpt-6-astra; 1,268 files, 139 flagged; not human-reviewed; **missed the trivial upper answer**); #7977 (Claude; 11 rows: 2 for 142 and 9 statements in 7 other files); Bailey's tracker (claude-opus-5-5; severity 4 for missing k; one false positive elsewhere); #8176 (AI-generated; asserts r₁ = 0). | confirmed / corrected | FA-C-005, 006, 015, 024 |
| `variants.bloom_sisask` never existed on main. PRs #2834 and #3350 ("loophole pattern", Claude Sonnet 4.6 in OpenCode) were closed unmerged on 2026-03-03. | confirmed (V_meaning-logic) | FA-C-014 |
| Conventions: FC r₀ = r₁ = N and r₂ = 1 on {1..N}; OpenAI `extremalNumber` gives 0 at k ≤ 1; Mathlib `rothNumberNat` counts {0..N−1}; [Er97c] uses "smallest size forcing a k-AP" (off by one). Any bridge must assume k ≥ 2. | confirmed | FA-C-002, 049 |

### 2.2 Databases and the site

| Fact | Tag / status | Rows |
|---|---|---|
| teorth #142: prize $10000; informal and status "open"; formal_status `unformalized`; `formalized: yes`; all timestamps 2025-08-31. Checked at main 9ccd48d (2026-11-29 17:24 PT). The fields are independent (proof versus statement). | documentary; re-checked S2 | FA-C-026, 027, 042 |
| teorth #3: "open (Lean)", formal_status Lean (2026-10-16), linking Conclusions.lean#L38; "not yet digested by a human reader". #139 and #140: proved (Lean); #140 `formalized: no`. | re-checked S2 | FA-C-028, 029 |
| /142 (cache): last edited 27 Nov 2026; $10000; **no status label** since the 6 Oct freeze; Comments 1, Proof claims 0; upper bounds "see [3]". Erdős's words were "probably unattackable at present". | documentary (cache) | FA-C-030, 031 |
| /3 (cache; last edited 16 Oct 2026): links ErdosReciprocal.lean as a formalised proof (on GitHub, not Palomar); calls the PDF's bound a claim; says [Er81] is "now known for all k ≥ 3" (basis unconfirmed). | corrected (Q5) | FA-C-037 |
| Bloom on 17 Jul 2026: #142 is "basically impossible, for man or machine". His 6 Oct "Changes": comments and proof claims paused, no statuses, no credit language; he will *try* to link Palomar-verified Lean. His 8 Oct blog:10: 25 problems are touched, **#142 not among them**; the Lean "appears to prove" only the log log bound. | documentary | FA-C-034, 035, 038–040 |
| Prize: $10000 ([Er81]); [Er97c] offered $1000. The payer is the Combinatorics Foundation (Steve Butler); #4 is the other $10000 problem. | confirmed (C10) | FA-C-041 |

### 2.3 What is formal for r_k(N)

| Formal (kernel-checked, or reported so) | Not formal |
|---|---|
| Behrend lower bound N·exp(−4√log N) ≤ rothNumberNat N (Mathlib) | Kelley–Meka 1/12: apap `int` is sorry (re-checked S6); FC `kelley_meka` has no link |
| Qualitative Roth via corners (Mathlib) | Bloom–Sisask 1/9; Raghavan's 1/6; Green–Tao for k = 4; LSS |
| Szemerédi for all k; r₃ ≪ N/(log N)^C (plby; Codex + "GPT-5.6 Sol"; not built by us) | Rankin/O'Bryant for k ≥ 4; EHPS |
| r_k ≤ C·N·exp(−c(log log N)^{1+η}) for all k ≥ 3 (OpenAI; third-party runs) | OpenAI Theorem 1.1; any asymptotic formula; r_k/r_{k+1} |

apap's finite-field file has no local `sorry`, but it imports `DummyPositivity.lean` (14 sorry'd dummy lemmas) through `Convolution/Order.lean`, so its axiom status is unknown (checked 2026-11-30; FA-C-048). Lean trust context: Hales's guest post describes the 2026 "Summer of Soundness Bugs" (FA-C-051).

### 2.4 OpenAI family 159: three layers (never conflate them)

| Layer | Statement | Evidence | Tag |
|---|---|---|---|
| L1, paper Theorem 1.1 | r_k(N) ≤ C_k·N·exp(−c_k(log N)^{ε_k}) for fixed k ≥ 3 and N ≥ 2. ε_k = 1/A_k is not explicit and not uniform in k. "No improvement of the three-term exponent is claimed". | 198 pp., one version (adc7f12, unchanged at HEAD 3344da5, re-checked S3); no arXiv, no journal, no human referee | paper proof, preprint; paper-only (FA-C-069, 099, 101) |
| L2, Lean `QuantitativeDensityTheorem` | ∀ k ≥ 3: r_k ≤ C·N·exp(−c(log log N)^{1+η}) for N ≥ 3. **η = log 2/(8 log K − log 2) ≤ 0.0856 for the proof's witness** (K = E + 1, E ≥ 2; re-checked S4). `logarithmic`: ≪ N/(log N)^B for every B. | replayed only as a subterm of L3; not a comparator target | kernel-checked per third parties (FA-C-078, 080, 082, 096) |
| L3, Comparator target | Erdős #3 (`ReciprocalProgressionTheorem`) only. Lean v4.34.1, Mathlib d13f23b; axioms propext, Quot.sound, Classical.choice; `enable_nanoda: false` | oai-math-revised log; McBurnett and MathVet CSVs | kernel-checked per third parties (FA-C-074, 087, 088) |

- The Lean follows a Part-I-style amplification route (H_{j+1} = κH_j²), **not** the paper's triangular-cell iteration (FA-C-094). The proof that is certified is unreadable; the argument that is readable is uncertified.
- OpenAI's own labeling conflicts: CONTENTS.md puts "(Lean)" next to the L1 bound, lean/docs/159.md excludes it, and formalization.yaml omits the family (FA-C-060, 083, 084). [Finalize pass 2026-11-30 PT (QA-A-24): the path is lean/docs/159.md in openai/math, corrected here and in §7.]
- Static audit: 4,774 files and 1,122,983 lines, with zero escape hatches (FA-C-085, 086).
- Trust base: a single kernel. No team replay. No run in comparator's strictest setting (every run prebuilt the solution). No lean4checker or nanoda run with a primary log (FA-C-090).

### 2.5 Reception and the AI ecosystem (all documentary)

- No errata, correctness dispute or journal submission was found. openai/math has **issues disabled** (re-checked S3), so an absence of reports is weak evidence (FA-C-119, 120).
- Human expositions exist of the *claim* (Grechuk, Gasarch) but not of the proof (FA-C-119).
- Readings so far come from AI seats (erdosproblemaday), an AI digest (Iwai), aggregators (Plectis: MathVet "partial", cert-machine "NARROWER") and two short expert remarks: "largely a synthesis" (jleng01) and "a simpler proof is more appealing" (Bloom). Xie's catalogue calls the method a "new architecture" (FA-C-113 to 118, 123).
- Release counts differ by source and date: 722/372, 730/375, 721, 772, 25 versus 40 Erdős problems (FA-C-121).
- AI history: the Oct 2025 GPT-5 episode was literature search; DeepMind's AlphaEvolve, Aletheia and formal proof search (9 of 353 open Erdős problems); #728 (Aristotle); Tao's wiki, frozen at 2026-06-30 with no row for #139, #140 or #142; FrontierMath Erdős (17 solved, #142 not among them, membership in the 68 unknown) (FA-C-141 to 147).
- On #142 itself, Codex, Claude Opus 5, Fable 5 and Grok all declined in July 2026 (FA-C-137).
- Cap sets, a moving target: 2.2292 (Lu, 23 Nov) and 2.2296* (LaVerdi, AI-assisted, starred, unposted) (FA-C-140).

### 2.6 Consequences for #142

- **Nothing verified moves the main question, the order of magnitude or the ratio question** (FA-C-132). Only FC's `variants.lower` becomes reachable, through a version-aligned bridge (FA-C-018) or through dyadic gluing from #3, since #3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞ (FA-C-017, C7).
- E_k(N) = log(N/r_k(N)) (FA-C-127, corrected):
  - k = 3: from (log N)^{1/6}/log log N (Raghavan, abstract form of an arXiv preprint; v3 Thm 1.4 is stronger per C3) up to (log N)^{1/2}. The **refereed** exponent is 1/12. Bloom–Sisask's 1/9 is a preprint (C2), not "refereed or older" as note 14's table had it.
  - k ≥ 4: the lower side was log log N (Green–Tao) or (log log N)^{c_k} (LSS) before the release; it is now (log log N)^{1+η} kernel-checked per third parties, and (log N)^{ε_k} paper-only.
  - Upper side for all k: (log N)^{1/⌈log₂ k⌉} (O'Bryant). The exponent is not 1/(k−1): note 10's claim is refuted (FA-C-139).
- Comparing bounds can prove r_k/r_{k+1} → 0 only across the power-of-two jumps of ⌈log₂ k⌉ (FA-C-128; thresholds in C17).

## 3. Corrections (note claim → corrected claim → ledger)

| # | Note claim | Corrected claim | Ledger / evidence | Row |
|---|---|---|---|---|
| 1 | 10 §4: lower bounds have Rankin shape exp(−C(log N)^{1/(k−1)}) | exponent 1/⌈log₂ k⌉ (O'Bryant 2011) | V_formal-ai V27 REFUTED; C9 | FA-C-139 |
| 2 | 10: the falsity was found by the AI audit #7977 | first reported in #7590 (2026-10-24) | GitHub API 2026-11-30; 08a | FA-C-004 |
| 3 | 10: "nine other files", "11+ real bugs" | 11 rows: 2 for 142 + 9 statements in 7 files; one false positive | V06 | FA-C-006 |
| 4 | 10: "changed 7 times semantically" | 4 meaning-changing commits, 8 declaration changes | V07 | FA-C-007 |
| 5 | 10: bridge "not formalized or submitted" | no *published or submitted* formalization (Astra scratch exists) | V35 | FA-C-018 |
| 6 | 10: cap-set record 2.2203 | 2.2292 (Lu) and 2.2296* (LaVerdi) | V28; C21 | FA-C-140 |
| 7 | 10: Lean post "possibly Hales" | explicit Hales guest post; Con-Leche and Nanoda nuances | V33 | FA-C-051 |
| 8 | V_formal-ai overclaim 2: dyadic summability "sufficient only" | equivalence; note 10 was right | 90 C-06; C7 | FA-C-017 |
| 9 | 10: Bloom "will only link" Palomar-verified Lean | "will try to link if verified on Palomar" | V15 | FA-C-035 |
| 10 | 10: linter disabled "for exactly these links" | all 1,096 pre-existing annotations (#7631) | overclaim 4 | FA-C-022 |
| 11 | 10: no evidence of AlphaProof use | one use (a golfed proof, 2025-05-06) | omission 9 | FA-C-023 |
| 12 | 10: FiniteField.lean has no sorry | true locally; imports 14 sorry'd dummy lemmas | check 2026-11-30; X_other R2-L03 | FA-C-048 |
| 13 | 10: "essentially unattackable" | "probably unattackable at present" | V12 | FA-C-031 |
| 14 | 10/V26: EHPS is "the first quasipolynomial improvement" | EHPS is the merged paper; the first posting was Hunter 2401.16106v1 (29 Jan 2024) | arXiv check 2026-11-30; C5 | FA-C-138 |
| 15 | 14: 1 + η ≤ 8/7, "margin perhaps 1/7" | η ≤ 0.0856 for the witness | L10, SF5, X1; S4 | FA-C-082 |
| 16 | 14: ∀ k HasAP is "stronger than arbitrarily long" | equivalent | L24 | FA-C-095 |
| 17 | 14: "two human-written prompts" | prompt authorship not stated | P4 | FA-C-057 |
| 18 | 14: $5M in the 6 Oct post | a 15 Oct update | P11 | FA-C-065 |
| 19 | 14: Cor 11.4 is the (log N)^{−B} bound; "a new proof" of dense primes | a remark after Cor 11.4; the paper "recovers" it | T4 | FA-C-071 |
| 20 | 14: "the same list appears on /3" | /3 shows a subset | Q5 | FA-C-102 |
| 21 | 14: no human expositions | expositions of the claim exist | R17 | FA-C-119 |
| 22 | 14: matweb attribution unverified | it is in Bloom's blog:10 | R19 REFUTED | FA-C-039 |
| 23 | 14: novelty is bookkeeping, "not a new analytic input" | the paper presents new theorems; Xie says "new architecture" | M2; V_extra S14 | FA-C-123 |
| 24 | 14: "a short bridging lemma" | needs Lean v4.33.1/v4.34.1 alignment | E8 | FA-C-018 |
| 25 | 14 table: 1/9 under "Refereed or older" | 1/9 is a preprint; the refereed exponent is 1/12 | C1, C2; E6 | FA-C-127 |
| 26 | 14: seats skipped some lemmas | other seats checked them; "refereed" without a human referee | R10 | FA-C-113 |
| 27 | 14: "57 triangular files" | not reproducible (45/39/81 files) | L27 | FA-C-098 |

## 4. Checks run today (2026-11-30 PT)

| # | Target | Primary source | Outcome |
|---|---|---|---|
| S1 | FC 142.lean and 3.lean; issues #7590, #8176, #8740 | GitHub API at d0fda09 | Confirmed. No commit since c55b4a3; no 3 ≤ k; `erdos_3` solved and `lower` open; #8176 open, #7590 closed 2026-11-25, #8740 open |
| S2 | teorth #142, #3, #4 | problems.yaml at 9ccd48d | Confirmed, unchanged |
| S3 | openai/math family 159 | path histories, JSON, Model.lean, history.md, repo API | Confirmed: single version; no errata entry; `has_issues: false` |
| S4 | η witness | Lean sources at 3344da5 | Confirmed V_openai's correction (η ≤ 0.0856) |
| S5 | Raghavan arXiv:2603.27045 | arXiv abstract page | Abstract has (log log N)^{−1}; v3 dated 15 May 2026 UTC; no journal-ref. Thm 1.4 not re-read |
| S6 | apap `int` | GitHub raw | Still sorry; statement last changed 2026-09-28 |
| K1 | EHPS versus Hunter | arXiv abstract pages | Both claim "first quasipolynomial"; EHPS replaces 2401.12802 and 2401.16106 |
| K2 | apap transitive sorry | code search and raw files | DummyPositivity.lean (14 sorry) is imported by Convolution/Order.lean, which FiniteField.lean imports |
| K3 | first report of the arity defect | issue #7590 metadata | #7590 opened 2026-10-24 06:36 PT, before #7977 |

## 5. Falsifiers for the headline claims

1. **The formal #142 is four research-open sorry statements, and the headline is vacuous** (FA-C-001, 011). Refuted by a commit after c55b4a3 that restates or retags 142.lean, or that constrains `answer` so `answer := r` no longer closes it. Check: the path history of 142.lean.
2. **OpenAI's Lean kernel-checks Erdős #3 with only the three standard axioms** (FA-C-074, 087). Refuted by a strict replay that rejects (fresh workspace, no prebuilt oleans, no `lake update`, nanoda on), by `#print axioms` showing a fourth axiom, or by a soundness bug in v4.34.1 or d13f23b. Check: SP-03 in a Linux sandbox.
3. **The Lean bound is the log log bound with η ≤ 0.0856, not Theorem 1.1** (FA-C-082, 097). Refuted by elaboration showing the final β ≠ potentialExponent (E + 1), or by a (log N)^ε statement in the library. Check: elaborate `quantitative_density_of_no_invariant` and grep the library.
4. **Theorem 1.1 is paper-only and unrefereed** (FA-C-069). Refuted by a human referee report, a journal acceptance or an arXiv version, or weakened by a gap found in §§3–10. Check: OpenAI's history.md, arXiv, specialists via the user.
5. **No verified result moves #142's main question, order of magnitude or ratio question** (FA-C-132). Refuted by any verified asymptotic, order-of-magnitude or ratio result. Check: an R1-style frontier sweep.
6. **#3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞, so `variants.lower` follows from #3** (FA-C-017). Refuted by a k-AP that crosses two glued blocks, or by a flaw in the monotonicity step. Check: SP-01 in Lean.
7. **teorth lists #142 as "open" and #3 as "open (Lean)"** (FA-C-026, 028). Refuted by a teorth commit changing either entry. Check: problems.yaml history.

## 6. Weird, opposite and distorted angles (kept and tagged)

- A $10,000 problem with a one-line formal "proof" (`answer := r`) [derived].
- A formally *false* #142 for 40 days: a kernel-checked "disproof of Erdős #142" was possible from 2026-10-14 to 2026-11-23 [derived].
- The variant named `lower` states an upper bound and was born from a remark about a prize [documentary].
- Mirror images: #3 is "proved formally, open informally"; #142 is "formalized but unformalized" [documentary].
- A status-less world: since 6 Oct the canonical site shows no "open" label, so #142's status lives in derivative databases [documentary].
- Unreadable certainty against readable uncertainty: 1.1M machine-named lines are kernel-checked; the 198 readable pages are not [derived].
- The certificate certifies a ghost: the Lean certifies the earlier Part-I-style route, not the paper's [derived].
- Barely over the line: Erdős #3 fell with a margin under 0.086 in an exponent of an iterated logarithm [derived].
- A weaker theorem is still new: the "weak" Lean bound beats Green–Tao and LSS asymptotically [derived].
- "Quasipolynomial" refers to the density threshold in 1/α, not to r_k(N) [documentary].
- If ε_k is astronomically small, the asymptotic win may be invisible in any finite universe [speculation].
- The prompt is a hidden co-author ("Use the previous bounds you have done") [documentary; authorship unverified].
- Portal to colourings: a window [2, A_k] for log log W_r(k)/log log r has the same shape as #142 [derived].
- Portal to finite fields: nothing in family 159 narrows the power-saving gap between F_q^n and [N] [speculation].
- Portal to primes: the dense-primes theorem falls out of r_k = o(N/log N) [derived].
- Game theory: once Lean settles truth, the payoff moves to a simpler proof and the incentive to referee falls toward zero [speculation].
- AI auditing AI auditing AI: Epoch's audit, Claude's table, Claude-built seats, AI-converted posts and this reconciliation form a loop with correlated error [documentary].
- Recursive self-reference: claude-opus-5-5 audited 142.lean in Bailey's tracker and also wrote these notes and this digest [documentary].
- The degenerate-k paradox: r₁ is N in FC and 0 in OpenAI's library; the off-by-one universe ({0..N−1} versus {1..N}; Er97c's "forcing" size) [documentary].
- Name hallucination inside a proof certificate ("Zachary Kelley") [documentary].
- Maintainer–evaluator entanglement (FC and DeepMind; Epoch's two roles) [documentary].
- Benchmark fossils: the trivially closable `upper` frozen in bench-v1. Softened: #142 is in no FC100 subset [corrected].
- Abliterated models may be more sycophantic [speculation; no evidence].
- A frozen conversation: the only human comment on #142 asks whether an asymptotic exists at all, and posting is suspended [documentary].

## 7. Conflicts summary (54 rows)

- **Open (7):**
  - OpenAI's labeling: CONTENTS.md versus lean/docs/159.md and formalization.yaml (FA-X-004).
  - The basis of /3's "[Er81] now known for all k ≥ 3" (FA-X-005).
  - apap's README (1/9) versus its Lean statement (1/12) (FA-X-006).
  - The missing Lean transport for #3 in PR #6898 (FA-X-010).
  - The norms dilemma: referee the 198 pages or seek a simpler proof (FA-X-021).
  - FC's `erdos_3` solved while `lower` is open (FA-X-039).
  - Crawler workarounds against robots.txt (FA-X-048).
- **Source-dependent (7):**
  - #3's status, given four ways; the wording is the user's decision (FA-X-002).
  - Release counts (FA-X-011).
  - r₁ = N or r₁ = 0 (FA-X-012).
  - Raghavan's bound in the abstract versus Thm 1.4 (FA-X-037).
  - #142's status by venue (FA-X-040).
  - The lean4checker claim (FA-X-043).
  - The novelty of family 159 (FA-X-047).
- **Equivocation (3):**
  - Con-Leche's consistency proof versus the consistency of Lean (FA-X-025).
  - V23 versus L17 on the erdosproblemaday replay (FA-X-044).
  - Whether the release "touches #142": the main question versus FC's variant (FA-X-045).
- **Moving target (2):** bench-v1 versus HEAD (FA-X-051); the cap-set record (FA-X-052).
- **Resolved (35)**, including:
  - the dyadic equivalence (FA-X-015);
  - Rankin's exponent (FA-X-016);
  - η (FA-X-017);
  - #7590 as the first report (FA-X-034);
  - EHPS versus Hunter (FA-X-036);
  - 1/9 is not refereed (FA-X-038);
  - apap's transitive sorry (FA-X-046).

## 8. Gaps

**Counts by class:** gap 38 · issue 18 · error 16 · concern 12 · blindspot 10 · hole 5 · dilemma 3 · problem 2 · conflict 1. By status: 72 open, 30 fixed (fixed in these reconciled files, not in the notes), 3 accepted.

**The ten most important:**

1. **FA-G-001 hole.** No team kernel replay of family 159 (SP-03).
2. **FA-G-002 hole.** A single kernel: nanoda is off, and there is no lean4checker or second-kernel log (SP-03).
3. **FA-G-023 gap.** Theorem 1.1 has been read by no human (SP-49).
4. **FA-G-006 gap.** No version-aligned bridge to `variants.lower` (SP-02). FA-G-007 is the dyadic-gluing route (SP-01).
5. **FA-G-008 conflict.** FC's internal inconsistency: #3 solved, `lower` open.
6. **FA-G-009 gap.** No non-vacuous formal variants (θ_k, liminf/limsup, ratio, a negated #765-style variant) (SP-04, SP-07). Related: FA-G-010, vacuity.
7. **FA-G-004 gap.** `QuantitativeDensityTheorem` has no comparator challenge, and `logarithmic` sits outside the replayed closure.
8. **FA-G-058 concern.** Correlated verifiers; nobody has counted independent checks (R6).
9. **FA-G-059 concern.** robots.txt: every site fact rests on caches, so the live pages need a human fetch.
10. **FA-G-078 dilemma.** Who decides what counts as "an asymptotic formula"; the formal statement cannot enforce a formula class.

Runners-up: FA-G-024 (no explicit constants; not uniform in k), FA-G-089 (no specialist, P10), FA-G-082 (model-authored outreach #8740), FA-G-015 (apap finite-field axiom status).

## 9. Null register (44 rows)

Notable nulls:
- no arXiv or journal version of family 159;
- no history.md entry, and no errata channel;
- no Lean, "formaliz" or acknowledgements in the paper;
- no (log N)^ε statement in the library;
- no escape hatches in 4,774 files;
- no documented second-kernel run;
- no row for #139, #140 or #142 in Tao's wiki;
- #142 absent from Bloom's 25, from the FC100 subsets and from FrontierMath's solved list;
- no ratio statement in any 142.lean commit;
- no non-OpenAI improvement for k ≥ 4 in 2025–26 (search not exhaustive);
- no journal reference on Raghavan's or EHPS's arXiv pages.

Two nulls were overturned: AlphaProof use (FA-N-008) and the matweb quote (FA-N-025).

## 10. Cross-links to other clusters

- **k = 3 upper bounds.** Raghavan's version forms (C3, FA-C-103), Bloom–Sisask 1/11, 1/12 and 1/9 (C1, C2), Kıral (C4; not in this cluster's notes).
- **k = 3 lower bounds.** EHPS and Hunter priority (C5, FA-C-138); Mathlib's Behrend constant 4 (FA-C-044).
- **k ≥ 4 and the ratio question.** Rankin (C9, FA-C-139), the ratio thresholds and the 2048-versus-4096 conflict (C17), the window bookkeeping (FA-C-127, 128).
- **Meaning and logic.** Vacuity, the r₁ convention, the dyadic equivalence (C7, C12); 08a's #7590, #8176 and #2834/#3350 (FA-C-014, 015).
- **Asymptotic existence.** jleng01's question and Bloom's "no reason to expect" (FA-C-032, 034; C18).
- **Sources and history.** Prize and payer (C10), Er97c's convention, the /142 edit dates (C8), Szemerédi's ratio remark (C17).
- **Analogues.** Cap sets (C21, FA-C-140).
- **Cross-model.** Other lanes' Lean artifacts: Opus142Vacuity.lean, the repository-local patch 0bdf2c9 adding 3 ≤ k, the b33be91 fork pin, and OpenAI builds moved to WSL (FA-C-025, 053; FA-G-083, 105; see `research_notes/Erdős 142 Opus research dossier/reconciled/XM_post-snapshot-delta.md`).

## 11. What nobody checked

- A kernel replay by anyone on this team.
- `#print axioms` for either OpenAI target, or for apap's `ff`.
- plby's builds.
- §§3–10 and Appendices A–I of the paper, by any human.
- ε_k and the constants.
- The companion family 160.
- Remark D.8.
- The live erdosproblems.com pages, the FAQ and the forum rules (robots.txt).
- Palomar entries.
- The Lean Zulip "AI Audits" thread.
- Non-English sources.
- Er97c's own text.
- Whether #142 is among FrontierMath's 68.
- Raghavan's Thm 1.4, re-read today.
- Whether the user wrote #8740.
- The identity of OpenAI's internal model.
- Whether any AI claimed a "proof" during the false windows.

## 12. Deviations and process notes

- The `documentary` claim tag is an addition to 00 §(a).
- How `glm_label` was set:
  - `not-checked` rows get `unverified`, except speculation and derived rows;
  - kernel-checked rows get `proof-checked`, with the third-party caveat in `correction_note`;
  - weak or secondary documentary rows get `reported`.
- "Fixed" gap rows mean the fix is in these reconciled files; the notes and ledgers were not edited.
- Notes 10 and `V_formal-ai.md` lack the 00 §0 banner and author line, and note 10 gives UTC dates (FA-G-088).
- Tool use: the GitHub API and raw files, and arXiv abstract pages. No failures today.
- Inherited coverage limits: Firecrawl credits, arXiv HTTP 429, the robots.txt policy, no PDF tool for note 10 (FA-G-087).
