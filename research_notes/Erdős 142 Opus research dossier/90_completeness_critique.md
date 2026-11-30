# 90 · Completeness critique of the Erdős #142 Opus research dossier

> **AI-assisted working document, not peer-reviewed.** Prepared for the user by `claude-opus-5-5` (Claude Opus 5.5, acting as the dossier's completeness critic in a Claude Code workflow). Written 2026-11-29/30 PT; the session crossed midnight PT. No human specialist has checked anything here. This critic belongs to the same model family as most authors and verifiers of this folder, so its agreement with them is **not** independent confirmation.

**Scope and rules.**
- I read all 35 files in this folder: notes 00–10 and 12–14, computations C1 and C2, the 16 ledgers `V_*.md`, and two cross-model reads.
  - `X_other_opus_dossier.md`: read in full.
  - `X_codex_astra_top_level.md`: it appeared at 00:30 PT while this pass was running. I read its §0 and §5–§7 in full, and its claim tables (§1–§4) by keyword search.
- Where a note and its ledger disagree, the ledger wins. Where two ledgers disagree, I say so and resolve the conflict only if a primary source settles it.
- I edited no other file. This file is my only write in the project.
- I did not fetch erdosproblems.com: its robots.txt disallows AI crawlers (see V_openai-2026-preprint, OD6).
- File names in this document are relative to this folder.

**What "covered" means here.** A facet counts as covered if some file has *real* content on it: a sourced fact, a derivation, a computation or a checked claim. A heading, an unsourced list of ideas or a one-line mention does not count.

---

## 0. Bottom line

1. **The dossier is broad and has been heavily audited, but it is not yet a single, consistent dossier.**
   - The 16 ledgers checked **887 claims**: 652 confirmed or reproduced (73.5%), 164 corrected (18.5%), 18 refuted, wrong or failed (2.0%), and 53 unverified or not checked (6.0%).
   - So about 1 claim in 5 needed a fix.
   - Nobody has merged those fixes back into the notes. No file reconciles the ledgers with one another, and there is no index, no CLAIMS.md and no synthesis.
2. **The ledgers contradict each other at least seven times.** I settled three with primary sources during this pass:
   - Bloom–Sisask exposition v2: the abstract of arXiv:2302.07211**v2** says **1/11**. Two ledgers are wrong to say 1/12.
   - Green–Sawhney barrier: §9 of arXiv:2411.17448v2 says density increment cannot beat **X·exp(−c(log X)^{3/4})**. The √log reading in V_beliefs-games is wrong.
   - Erdős #3: the dyadic criterion is an **equivalence**, proved in two ledgers. The "sufficient only" claim in V_formal-ai is wrong.
3. **The mathematical centre of #142 is the least researched part.**
   - *Does the asymptotic exist at all?* That means regular variation, the existence of θ_k, and subsequence-only behaviour.
   - *The ratio question r_k/r_{k+1}.* Only elementary results have been derived for it. Their novelty is unchecked, and they were derived independently twice, by 08a and opus-dossier O3.
   - *The construction side.* No numerical search for super-Behrend sets has been run, and the crossover numbers do not agree.
4. **The "dilemmas/conflicts" column of the coverage matrix is the weakest. The descriptors "psycho", "creepy", "irrational" and "strange" are the thinnest rows.**
5. **Several process holes need a decision from the user, not more research.**
   - Per X_other_opus_dossier §7, personal identifiers and third-party PDFs went into a public repository.
   - Some ledgers worked around the crawler policy of erdosproblems.com.
   - Internal absolute paths appear in the headers of several ledgers. Per X_codex_astra, this folder is tracked by git, so they will probably go public.
   - Agent rules hard-code an unrefereed preprint as the binding frontier.
6. **Six research briefs are proposed in §9.** Priority 1 is a sweep of the frontier and its venue status, including the unchecked 23–24 Nov 2026 window.

---

## 1. Files read, and ledger tallies

**Notes:**
- 00 standards
- 01 sources and history
- 02 k=3 upper bounds
- 03 k=3 lower bounds
- 04 k≥4 and the ratio question
- 05 exact values
- 06 analogues
- 07 portals
- 08a meaning and logic
- 08b beliefs and games
- 09 structure and variants
- 10 formal, AI and databases
- 12 blockbusting
- 13 adversarial critique
- 14 OpenAI preprint

**Other files:**
- Computations: C1 (Opus lab) and C2 (audit of Codex).
- Cross-model reads: X_other_opus_dossier (the opus-dossier corpus) and X_codex_astra_top_level (the Codex / "Astra 6.2" corpus; added during this pass).
- The series has no file 11, and nothing explains why (see the process holes).

| Ledger (target) | Claims | Confirmed / reproduced | Corrected (incl. mislabeled) | Refuted / wrong / failed | Unverified / not checked |
|---|---|---|---|---|---|
| V_sources (01) | 25 | 18 | 5 | 0 | 2 |
| V_k3-upper (02) | 25 | 21 | 3 | 0 | 1 |
| V_k3-lower (03) | 25 | 15 | 8 | 1 | 1 |
| V_k4plus (04) | 25 | 19 | 4 | 2 | 0 |
| V_computation-lit (05) | 25 | 16 | 8 | 0 | 1 |
| V_computation (C1) | 64 | 52 | 9 | 1 | 2 |
| V_analogues (06) | 76 | 60 | 14 | 1 | 1 |
| V_connections (07) | 50 | 44 | 4 | 1 | 1 |
| V_meaning-logic (08a) | 114 | 85 | 24 | 1 | 4 |
| V_beliefs-games (08b) | 111 | 64 | 30 | 5 | 12 |
| V_blockbusting (12) | 95 | 59 | 21 | 3 | 12 |
| V_critique (13) | 31 | 25 | 5 | 0 | 1 |
| V_cross-model-audit (C2) | 65 | 52 | 5 | 0 | 8 |
| V_formal-ai (10) | 36 | 29 | 5 | 1 | 1 |
| V_openai-2026-preprint (14) | 95 | 78 | 11 | 1 | 5 |
| V_structure-variants (09) | 25 | 15 | 8 | 1 | 1 |
| **Total** | **887** | **652** | **164** | **18** | **53** |

**Which files got which treatment.**
- The worst-performing notes, by share of claims corrected or wrong:
  - 08b: 27% corrected and 5 wrong.
  - 09: 32% corrected, and the "uncanny inequality" was refuted.
  - 12: 22% corrected and 3 wrong.
  - 03: 32% corrected and 1 refuted.
- **Neither X file has a ledger** (each is itself a reading, not research).
- **The ledgers have no ledger.** Each one was a single adversarial pass, and at least three of them used stale caches.

---

## 2. Coverage matrix: descriptor × facet

Key: ● substantial real content · ◐ partial or thin (some real content; important facets missing) · ○ essentially missing.

Columns:
- **Z:** zones and areas
- **A:** angles and views
- **C:** concerns and problems
- **D:** dilemmas and conflicts
- **E:** errors, bugs and issues
- **G:** gaps, holes and blindspots

| Descriptor | Z | A | C | D | E | G |
|---|---|---|---|---|---|---|
| everything | ● | ● | ● | ◐ | ● | ◐ |
| anything | ● | ● | ◐ | ◐ | ◐ | ◐ |
| all | ◐ | ◐ | ◐ | ○ | ◐ | ◐ |
| nothing | ◐ | ● | ◐ | ○ | ◐ | ○ |
| opposite | ● | ● | ◐ | ○ | ◐ | ◐ |
| distorted | ● | ● | ◐ | ◐ | ● | ◐ |
| weird | ● | ● | ◐ | ○ | ◐ | ◐ |
| unknown | ● | ◐ | ● | ○ | ◐ | ◐ |
| bizarre | ◐ | ◐ | ○ | ○ | ◐ | ◐ |
| strange | ◐ | ◐ | ○ | ○ | ◐ | ○ |
| insane | ● | ◐ | ○ | ○ | ◐ | ◐ |
| psycho | ◐ | ◐ | ◐ | ○ | ◐ | ○ |
| creepy | ◐ | ◐ | ◐ | ○ | ◐ | ○ |
| unusual | ◐ | ◐ | ◐ | ○ | ◐ | ◐ |
| uncanny valley | ● | ● | ◐ | ○ | ◐ | ◐ |
| nonsense | ● | ● | ● | ◐ | ◐ | ◐ |
| illogical | ◐ | ◐ | ◐ | ○ | ● | ◐ |
| irrational | ◐ | ◐ | ○ | ○ | ○ | ○ |
| unreasonable | ◐ | ◐ | ◐ | ◐ | ○ | ○ |

**Column verdicts.**
- **D (dilemmas and conflicts) is the weakest column.** 14 of 19 cells are ○.
  - The dossier records many *factual* conflicts.
  - It almost never analyses genuine *choices with costs on both sides*: who decides whether a formula is admissible, publishing versus verifying, credit for AI work, crawler policy versus evidence, release before replay.
- **G (gaps) is ◐ almost everywhere.** Gaps are listed in many places, often several times over, but no file deduplicates them or tracks them to closure. §4 is my deduplicated register.

**Per-descriptor notes.** Each note says what has real content and what is missing.

- **everything.**
  - Real content: every zone of the problem is mapped. That covers history (01) and bounds on both sides (02–04), plus computation (05, C1, C2), analogues and portals (06, 07), logic (08a), beliefs (08b), structure (09), formalization and AI (10, 14), blockbusting (12) and critique (13).
  - Missing:
    - a single synthesis or index;
    - MathSciNet/zbMATH and non-English literature;
    - human experts;
    - other models' artifacts (only Codex and opus-dossier were audited).
- **anything.**
  - Real content: the "any answer is admissible" vacuity (answer := r k; 08a, 12, X_other_opus_dossier), and the menus of formula notions (Wilf, Pak, Klazar, Hardy, o-minimal).
  - Missing:
    - an argued *recommendation* of an admissible class;
    - the #765 precedent of an explicit answer plus a negated variant. It was found only by a ledger and never developed.
- **all** (all k, all N, uniformity).
  - Real content: the regime k ≫ log N (12, I-36 to I-38), and the observation that the OpenAI bound is not uniform in k (V_openai SF4).
  - Missing:
    - "all N" versus "infinitely many n": MOR Lemma 4.2 says smoothness only along a sequence "seems fundamentally necessary";
    - joint (k, N) limits;
    - no dilemma analysis.
- **nothing.**
  - Real content: the vacuous Lean statement; "no asymptotic exists" as a possible answer (jleng01's forum question; Bloom's post of 17 Jul 2026); a 2^{o(N)} exact algorithm (V_meaning-logic P1).
  - Missing: a **dated register of null searches**, recording query, tool, date and coverage. Dozens of "found nothing" claims are scattered across the files with no record of what was searched or how. This critique found no new r_k bound in the arXiv pages it covered (§7), and that too is an absence claim.
- **opposite.**
  - Real content: hitting sets (f = N − r_k; Korsky), supersaturation, counting (MOR, BLS), maximal versus maximum sets, S-units, and Avoider–Enforcer games.
  - Missing, on the proof side:
    - a theorem that bounds what methods can achieve for 3-APs, comparable to Green–Sawhney §9;
    - a lower-bound analogue of Raghavan's iteration (opus G41);
    - the proof complexity of exact values.
- **distorted.**
  - Real content: Z_N, F_p^n, step-bounded APs (C2), restricted differences, convention tables, and the sandwich r_3([N]) ≤ r_3(Z_{2N−1}).
  - Missing:
    - literature on [N]^d;
    - even moduli and 2-torsion conventions;
    - the restricted-difference paper 2605.13628, which was mis-described (V_structure-variants V17).
- **weird / bizarre / strange / unusual.**
  - Every note has a "weird angles" section, but the files use the four words as **synonyms**. Nothing distinguishes a bizarre idea, such as complex k, k = ∞ or a lattice gas, from a strange coincidence (Rankin's ⌈log₂k⌉ jump at k = 5, popular differences, the 41/122 "echo") or an unusual source (AI sites, OCR scans, GitHub audit trails).
  - Several "weird" findings were refuted:
    - submultiplicativity fails already at N = 9;
    - "doubling ≍ 1/δ" is false;
    - the E8 "Behrend oscillation" is an artifact;
    - the transfer from EHPS to triangle removal does not hold.
  - Missing: any check against the look-elsewhere effect for the "strange coincidences".
- **unknown.**
  - The *known unknowns* are well catalogued: whether θ_k exists, regular variation, the ratio question, and the order of magnitude.
  - The *unknown unknowns* are not. The ledgers found 40+ omissions, including:
    - Hunter's January 2024 first break of Behrend;
    - the refereed LSS paper for k = 5;
    - the Green–Sawhney barrier;
    - the corners constants;
    - Peluse's surveys;
    - FrontierMath Erdős;
    - the Epoch audit and the Bolton Bailey tracker.
  - That record shows nobody ran a systematic sweep for unknowns.
- **insane.**
  - Real content: 12's ideas I-01 to I-52 and their six attractors.
  - Missing: **none of them was executed.** Two were feasible: EHPS-block optimisation (I-06, I-50) and a super-Behrend search.
- **psycho** (psychology of belief, sycophancy, adversarial actors).
  - Real content: the belief record (08b), and the Tao-wiki advice against sycophancy.
  - Missing:
    - base rates for beliefs that a field was "stuck", where 08b counted only hits;
    - Green's own reversal on W(3,r), a belief-reliability datum that was found only by a ledger;
    - sycophancy inside this dossier;
    - any model of adversarial actors such as proof-claim spam or benchmark gaming.
  - X also flags the dossier's own "psycho/creepy" labelling of identifiable users as reputationally risky.
- **creepy** (provenance, AI checking AI).
  - The material is scattered:
    - Claude credited in AI-produced results (the 3SUM refutation; "Claude Mythos" on #90);
    - claude-opus-5-5 auditing 142.lean in Bolton Bailey's tracker;
    - the name clash between "GPT 6 Astra" (Epoch, Dahia) and "Astra 6.2" in this project;
    - the self-certification PRs #2834/#3350;
    - the hallucinated "Zachary Kelley";
    - crawler-policy workarounds;
    - personal identifiers pushed to a public repository.
  - Missing: a **consolidated provenance graph** of which "independent" checks share a model family.
- **uncanny valley.**
  - Real content: the super-Behrend valley (12, Q4), the pre-asymptotic illusion (C1 §4, 05, 09), and the N ≈ e^{1000} horizon.
  - Missing: nobody searched inside the valley, and the crossover numbers were never reconciled (C-09).
- **nonsense** (ill-posedness).
  - Real content: strong, in 08a, 12 and X_other_opus_dossier.
  - Missing: nobody wrote a concrete proposal for a non-vacuous formal variant, such as "θ_k exists", liminf or limsup statements, or a negated variant.
- **illogical.**
  - The ledgers found many logic slips:
    - non sequiturs;
    - inverted attributions;
    - false equivalences;
    - inequalities pointing the wrong way;
    - arguments from ignorance;
    - a "Behrend shape" equivocation.
  - Missing: a cross-file logic audit of the claims marked "derived here" that are still unaudited (SCALE_COMPARISON's log-density theorem, the 875/2774 bound, the premises of I-07, and the conditional Propositions C and G).
- **irrational.**
  - Real content: θ_k and c_k are Δ⁰₂ (V_meaning-logic C-12, P5), and a "world with non-computable constants" is consistent with everything known.
  - Missing:
    - whether the limiting constant could be irrational or non-computable in a provable sense;
    - effective values of the Kelley–Meka and Raghavan constants;
    - the irrationality of the swarm and the incentives behind it.
- **unreasonable.**
  - Real content: critique of the site's "much more reasonably"; the precision ladder (an additive o(1) in log); "basically impossible, for man or machine" (Bloom).
  - Missing:
    - a value-of-information analysis of which research could actually move the needle;
    - what Erdős's Er97c offers ($500 and $1000) literally said, which is still unverified.

---

## 3. Coverage of the reasoning modes

| Mode | Grade | Evidence | What is missing |
|---|---|---|---|
| Metacognition | strong | 08b §4.6, 12 B1–B16, 13, 14, OD3 in V_openai | metacognition is not applied to the ledgers themselves |
| Contemplation | **missing** | — | no slow synthesis asking what would actually settle #142 or which facts matter; no final report |
| Correlation | strong (numeric), thin (cross-file) | C1 fits, 08b fits, X_other_opus_dossier E3/E7 | claims are not cross-linked across files; correlation of evidence sources is not modelled |
| Inductive | strong but over-used | tiny-N fits, with warnings | several inductions refuted (N = 9; PoC ≤ Δ on 9 informative rows; O5; E8); no minimum-sample policy |
| Deductive | strong | 08a P1–P5 (via ledger), 09, C2 Theorems A/D | some deductions are vacuous (09's plateau lemma; the E4 identity) |
| Abductive | **thin** | 08b only, A1–A10 | 08b's Bayesian table is structurally flawed: not a partition, prior unstated, non-discriminating evidence, E7 with the wrong sign |
| Logic / reason | strong | 08a: arithmetical hierarchy, reverse mathematics, tally languages | finite and infinite vdW were conflated (fixed by the ledger) |
| Game theory | moderate | Maker–Breaker, Avoider–Enforcer, NOF, minimax | no formal model of the multi-agent swarm, the prize mechanism, or benchmark and audit incentives (Epoch's double role) |
| Inference | strong | throughout | the [PROVEN] label is applied inconsistently to unrefereed preprints |
| Contrast / comparative | strong | 06, 07; corners versus 3-AP constants; F_p^n versus Z | the portals the ledgers added (#1178, 3SUM, ω = 9/4, Teräväinen–Wang) are not integrated |
| Corecursive deduplication | **thin** | protocol proposed (08b §4.6; X dedup rule) | **not executed**: O1/O3/O4 duplicate 08a S-04/B-14 and C2 Theorem A/Prop G; facts resolved in one file are marked unknown in another; no CLAIMS.md |
| Recursive self-awareness | moderate | 10, 12, 14, X3 / OD3 in V_openai | no measured error rate per lane; ledger errors are not themselves ledgered |
| Conceptual blockbusting | strong but untested | 12 | no idea was run to a falsification |
| Leapfrogging / portal tunnels | strong | 07 (P1–P22) | model-theory, quantum, statistical-physics and economics portals were not searched (07 self-flag); ledger additions not merged |

---

## 4. Deduplicated gap register

Class tags follow the ten-class taxonomy of 00: bug, error, issue, problem, concern, dilemma, conflict, gap, hole, blindspot. "→ R#" names the brief in §9 that closes the item. "→ synth" means the item needs synthesis, not new research.

### A. Mathematics

- **A1 [problem] Existence of θ_k, and regular variation r_k(2N)/r_k(N) → 2.** Open, and a genuine sub-problem of #142.
  - Only log-density results exist. The same result appears three times, derived independently: 08a P4, opus O1 and C2 Prop G.
  - No literature was located: V_meaning-logic S-10, and this pass's search. → R2
- **A2 [problem] The ratio question r_k/r_{k+1} → 0.** Exponent comparison can reach it only at power-of-two transitions.
  - Derived claim: some j ≤ 512 (≤ 64 if Raghavan holds) has liminf r_j/r_{j+1} = 0. It appears as 08a B-14 and as opus O3.
  - Its novelty is unverified. → R3
- **A3 [gap]** Nobody tried to upgrade the sparse-defect result from logarithmic to natural density (opus G32). → R2
- **A4 [gap]** No lower-bound analogue of Raghavan's iteration, and no structural account of when Behrend-type sets are optimal (opus G41). → R4
- **A5 [blindspot]** No probabilistic or heuristic model predicts β₃ (opus G42). 08b's credence table must be rebuilt as a partition with a stated prior. → synth
- **A6 [gap]** No method-limit theorem exists for 3-APs. The closest analogue is Green–Sawhney §9 for square differences: density increment over long progressions cannot beat X·exp(−c(log X)^{3/4}). 08b's "theorems about methods" for r₃ do not exist. → R4
- **A7 [gap]** Uniformity in k and joint (k, N) regimes beyond I-36 to I-38 (opus G27; V_openai SF4). → R2
- **A8 [gap]** No 4-AP-free construction is known to beat the 3-AP-free bound, a question in its own right (opus G22). Cubic-surface constructions were not searched (04). → R3/R4
- **A9 [gap]** No transfer between [N] and Z_N that keeps exact constants (opus G28). Even-modulus and 2-torsion conventions are unaudited (03). → R4
- **A10 [gap]** Proof complexity and certificate size for exact r₃(N) values. "Unexplored" is overstated and nobody checked the literature (V_beliefs-games M27). → R4
- **A11 [gap]** No joint analysis of #142 with #201 (R₃/G₃), #1178 (ex₃ ≍ n·r_{k−3}) or #1186. → R3
- **A12 [issue]** Two derived results have unverified premises:
  - the torus-slice wall (I-07) assumes transfer for a generic block and θ = 2;
  - the diagonal-model theorem may be folklore; its novelty is unchecked.
  
  → R4
- **A13 [gap]** The finite-field base is unknown. Cap-set records moved in late November 2026: 2.2292 (Lu, 23 Nov) and 2.2296 (LaVerdi, AI-assisted, 25 Nov), both unrefereed. → R1
- **A14 [gap]** MOR has no counting version for m-subsets. Its Q7.1 (k = 3, 4 and all n) is open, so 09's transfer to sparse random sets is speculative. → R2
- **A15 [gap]** Two open items:
  - the first k at which Szekeres's conjecture fails (r₃(365)); this is not located anywhere;
  - the variants defined in Er97c, which are unverified.
  
  → R3

### B. Literature

- **B1 [blindspot]** No systematic scan of arXiv and the citation graph for June to November 2026. This pass covered only about 25–30 Nov of the listing pages, some days only partly; 23–24 Nov is essentially unchecked. → R1
- **B2 [gap]** Venue status is unpinned for:
  - EHPS: "Duke, to appear" appears only on author pages, and no journal record was found today;
  - Raghavan;
  - Bloom–Sisask 1/9;
  - LSS for k ≥ 5;
  - MOR, Fox–Hunter and Korsky.
  
  → R1
- **B3 [gap]** Two Peluse surveys were never used: the Bourbaki exposé (Astérisque) and arXiv:2509.22962. → R1
- **B4 [issue] Ledger findings not merged back into the notes:**
  - Hunter, arXiv:2401.16106v1 (29 Jan 2024; constant ≈ 2.706), the first break of Behrend;
  - LSS for k = 5, refereed (MPCPS 177, 2024);
  - Green–Sawhney §9;
  - Lewko 2015;
  - the corners constants 2.402, 1.822 and 1.288, and CFTZ;
  - Bloom–Sisask 2020 Conjecture 13.1, solved by Kelley–Meka;
  - Warren Smith's retracted 2010 attempt;
  - Green's reversal on W(3,r);
  - recent papers: Cao 2609.31798, Sabatini 2611.14464, Shao 2611.29676 and 2611.23488, Kopelowitz–Korin–Roditty 2611.02821, 2610.12032, Guo–Miao–Zhan 2605.06360, Hametner–Solymosi 2609.13972, Conlon–Fox–Pham 2605.13628, Csajbók–Nagy 2606.30186, Adajar et al. 2605.16216, FLMMR 2611.05267 and LMP 2609.13126;
  - portals: #1178, Teräväinen–Wang, and Alman–Vassilevska Williams 2610.06783.
  
  → synth
- **B5 [blindspot]** Never searched: MathSciNet/zbMATH; non-English literature (Chinese, Russian, Japanese); Soviet-era work (Yudin 1974); Lean Zulip; Mathstodon. → R1/R6
- **B6 [gap] Opened only by title or snippet:**
  - 2609.26619, 2610.17090 (Xie, on OpenAI's novelty) and 2608.19525;
  - 1905.08457, 1908.09905 and 2606.24139, which this pass's search surfaced as relevant to the ratio question;
  - 2109.02964, 2610.12032 (title-only in the notes), 2206.10037 and math/0503367;
  - JLLOS ECCC TR25-047;
  - the Raff thesis;
  - two items surfaced by X_codex_astra but absent from the notes: Elsholtz–Ruzsa–Wurzinger, "Sumset growth in progression-free sets", Acta Arith. 220 (2025) 289–303, and the Ramanujan J. note s11139-025-01157-9 (paywalled).
  
  → R1/R3
- **B7 [hole]** No human specialist was consulted. 00 makes this mandatory for pass P10.

### C. Computation

- **C1 [hole]** Several finite results lack checkable certificates:
  - the UNSAT steps in C1 are uncertified;
  - 25 of Ergezer's 45 chunks were closed by an MIP solver only, with no DRAT proof;
  - the 875/2774 bound rests on one implementation;
  - the D = 19 results are HiGHS solver proofs, not formal certificates.
- **C2 [gap]** r₃ for N = 187–211 rests on Cariboni's b-file alone. r₃(212) ∈ {43, 44} is still open (chunk T1c). The draft value a(116) = 68 for A003004 is pending. → R1
- **C3 [gap]** No super-Behrend search and no numerical optimisation of EHPS blocks in 2D or 3D. Both are feasible. → R4
- **C4 [conflict]** The crossover estimates are unreconciled (C-09). → R4
- **C5 [issue]** Several conclusions from small N were refuted. The dossier has no policy on how many informative data points a conclusion needs.
- **C6 [gap]** Some data were never checked against OEIS or primary files:
  - new counts of maximum 4-AP-free sets (N ≤ 45) and 5-AP-free sets (N ≤ 40) (V_computation);
  - C2's b066369 file, synthesized rather than downloaded, with entries 23–35 unverified.
- **C7 [gap]** Nobody replayed Ergezer's Zenodo artifacts (DOI 10.5281/zenodo.20463334, about 108 GB). → R1

### D. Formalization and AI

- **D1 [hole]** Nobody on this team has built or kernel-replayed OpenAI family 159:
  - no run in comparator's strictest setting;
  - nanoda is off;
  - no lean4checker run and no `lake check --paranoid`;
  - `manuscriptQuantitativeDensityTheorem` is not a comparator target, and `logarithmic` is not in the replayed closure.
  
  → R5
- **D2 [gap]** No version-aligned bridge from `extremalNumber` to `maxCard` (k ≥ 2), and so none to `variants.lower`. The only bridge is an unpublished scratch file from the GPT-6 Astra audit. → R5
- **D3 [conflict]** formal-conjectures is internally inconsistent: `erdos_3` is "research solved", but `variants.lower`, which follows from it, is "research open" (V_meaning-logic P2). → R5
- **D4 [gap]** Nobody proposed non-vacuous formal variants: "θ_k exists", liminf/limsup statements, or negated variants on the #765 model. → R5
- **D5 [gap] OpenAI's Theorem 1.1 is unread by any human:**
  - ε_k is not explicit;
  - §§3–10 are unformalized;
  - the `FixedDensity/` folder is unexamined;
  - novelty against older schemes is unresolved.
  
  → R5/R6
- **D6 [concern]** "AI audits work" (10) ignores counterexamples. The Epoch audit missed the trivial `upper` answer, and the AI-audit tracker logged a false positive (525.parts.ii).
- **D7 [gap]** Whether #142 is among the 68 FrontierMath Erdős problems is unconfirmed. Today's Epoch page lists 17 solved problems, and #142 is not one of them. → R6
- **D8 [gap]** Toolchain risks are unassessed:
  - Lean issue #16877 (opened 29 Nov 2026);
  - comparator has been merged into core as `lake check` in v4.35;
  - `lake update` may re-resolve dependencies.
  
  → R5

### E. Sources and history

- **E1 [gap]** The content of Er97c pp. 50–52 and Va99 §1.27 is unverified. The only copies seen are an unofficial scan and an image-only scan; licensed copies need a human. → R3
- **E2 [gap]** 01 omits Er76g, the earliest request for an asymptotic formula, and the site does not cite it. → R3
- **E3 [issue]** Several files name a person behind the account jleng01. The identity is unconfirmed.
- **E4 [gap]** Nobody read the FAQ or the forum's AI rules from before the freeze (V_formal-ai V16). Reading them needs a human fetch.
- **E5 [gap]** Leads in 01 not followed: ErGr80, Er83c, Sharma, Wagstaff, Soifer ch. 38, Rubin 1973, Behrend 1938, Salem–Spencer 1952, Moser. → R3

### F. Process and infrastructure

- **F1 [hole]** 00's own required artifacts are still absent:
  - an index for this folder;
  - CLAIMS.md;
  - a master gap register;
  - fidelity sign-off, pre-registration, DEVIATIONS, a run log and a MANIFEST.
- **F2 [conflict]** No meta-ledger reconciles the ledgers. §5 lists seven conflicts between them.
- **F3 [issue]** Three ledgers treated stale caches as live evidence: V_k3-lower, V_connections and V_structure-variants all report /142 as "last edited 4 Apr 2026".
- **F4 [issue]** Tooling failures shaped coverage silently:
  - Firecrawl ran out of credits;
  - arXiv returned 429 and WebFetch returned 403;
  - there was no PDF tool.
  
  Claims do not record these coverage limits.
- **F5 [concern] The verifiers are correlated.** Model families such as Claude Opus 5.x and GPT-6 Astra recur across:
  - the notes and the ledgers;
  - the comparator setup;
  - the erdosproblemaday "seats";
  - the oai-math-revised notes;
  - the formal-conjectures audits.
  
  Nobody has counted how many genuinely independent checks remain. → R6
- **F6 [issue]** Labels are used inconsistently:
  - [PROVEN] is attached to unrefereed preprints in 08a, C2 and 10, while [UNVERIFIED] is attached to others;
  - the ten-class taxonomy is applied inconsistently.
- **F7 [issue]** Corecursive deduplication was never executed. The same results were derived in several lanes and never merged:
  - opus O1, O3 and O4;
  - 08a S-04 and B-14;
  - C2 Theorem A and Prop G;
  - SCALE_COMPARISON;
  - the Codex "65-separation" in FRONTIER.md, which is a **third** independent derivation of r₃ = o(r_k) for k ≥ 65.

  Every lane also understates that the qualitative separation is **unconditional**: Bloom–Sisask's 1/9 already gives it for k ≥ 513, and Kelley–Meka's 1/12 for k ≥ 4097. Only the threshold 65 needs Raghavan (X_codex_astra X2).
- **F8 [issue]** Facts found in one file are reported unknown in another:
  - the prize payer and the second $10000 problem (#4);
  - Green's problem list ("not opened" in 12, opened in 06 and 08b);
  - lim J(p) ("recalled" in 12, computed in 06).
- **F9 [concern]** The shared folder kept changing during the work:
  - it became a git repository;
  - other agents were active;
  - scripts write their output next to themselves;
  - manifests fail on a fresh clone because line endings change from CRLF to LF.
- **F10 [gap]** Other models' artifacts are unaudited: the GLM report, `neon4-dossier/`, `mcode-lab/`, `lab/`, `lean/`, `seats/`, and the root files (ATLAS, FRONTIER, HYPOTHESES, MYTHS, SCALE_COMPARISON, FINDINGS). The only audits are C2 and X_codex_astra_top_level (both on Codex) and X_other_opus_dossier (opus-dossier).
  - Unaudited outputs keep changing. Neon 4 claimed δ₃(19..26) = 8/27 exactly at 00:05 PT on 30 Nov, and nobody in this folder has re-verified it.
  - Copies of scripts and data sit in `mcode-lab/probe/` and `opus-dossier/lab/`. They are not independent evidence.
  - `lab/out/beta3.csv` labels reduced denominators as "period" (X_codex_astra §7).
  
  → R6
- **F11 [issue]** The 0x/1x series has no file 11, and nothing explains why.

### G. Ethics, privacy and licensing (decisions for the user)

- **G1 [concern]** The robots.txt of erdosproblems.com disallows AI crawlers (V_openai OD6). Several ledgers still reached the site:
  - curl with a generic user agent;
  - Tavily, Exa or Parallel extraction;
  - the browser pane.
  
  Recommended practice: pages fetched by a human, plus the teorth database.
- **G2 [concern]** Internal absolute paths appear in the headers or footers of several ledgers (V_beliefs-games, V_blockbusting, V_structure-variants, V_critique) and in both X files.
  - Per X_codex_astra §7.5, `research_notes/` is tracked by git, so these paths will probably become public with the next push.
  - The same section reports the owner's full real name in `seats/PROVENANCE.md` and a local profile path in `e2e-results.txt`.
- **G3 [dilemma]** Per X_other_opus_dossier §7, the commit "joint fixed point atlas" put the following into a public repository:
  - the user's personal identifiers;
  - OpenAI's full PDF and a text extraction of it;
  - OpenAI's Lean files;
  - OEIS b-files without CC BY-SA attribution.
  
  This happened although the opus-dossier itself said a replay was owed before any release. The user must decide.
- **G4 [concern]** Identifiable forum users were described as "apparently AI-assisted" and placed under a "psycho/creepy" lens. That carries reputational risk.
- **G5 [dilemma]** Agent rules treat an unrefereed preprint as binding. `AGENTS.md` and a `.cursor` rule hard-code Raghavan's preprint as the frontier ("do not use the stale 1/9"), and `SOURCES.md` calls it "Raghavan (May)" (X_codex_astra X1 and §7.8). That policy choice belongs to the user.

### H. Reasoning-mode gaps

- **H1 [gap]** Contemplation is absent: there is no synthesis of what would settle #142. → synth
- **H2 [gap]** Abduction is thin and comes from a single source, 08b, with structural flaws. → synth
- **H3 [gap]** Game theory is informal for the incentives in the swarm, the prize and the benchmarks. Examples:
  - Epoch both runs the benchmark and ran the formal-conjectures audit;
  - OpenAI has no errata channel.
  
  → R6
- **H4 [gap]** Dilemma analysis is almost absent (column D).
- **H5 [gap]** Recursive self-awareness lacks a measured error rate per file and per lane. §1's tallies are a first such measurement.
- **H6 [gap]** The descriptors "irrational", "psycho" and "creepy" are thin (§2).

---

## 5. Contradictions, deduplicated, with status

### 5.1 Between ledgers (ledger versus ledger)

| # | Conflict | Status after this pass |
|---|---|---|
| C-01 | Bloom–Sisask exposition, arXiv v2 abstract. V_meaning-logic B-02 and V_k3-upper V11 say **1/12**. V_blockbusting C05, V_critique V01 and note 13 say **1/11**. | **RESOLVED (this pass):** the arXiv abs page of 2302.07211v2 states exp(−c(log N)^{1/11})N. The exponent is 1/11 in v1 (14 Feb 2023) and v2 (1 Apr 2025). It is 1/12 in v3 (13 May 2025) and in the published *Ess. Number Th.* 2 (2023) 15–44. Version trap: the journal version predates v2. |
| C-02 | Raghavan, arXiv:2603.27045, v3 Thm 1.4. V_k3-upper V21 says the log log power is −1 and calls Wikipedia's −1/6 wrong. V_beliefs-games C06, V_blockbusting C07 and V_critique V04 quote Thm 1.4 as **(log log N)^{−1/6}**. V_connections V29 leaves it unresolved. | **RESOLVED by the majority of primary quotes:** Thm 1.4 in v3 has −1/6, and the abstract (all versions) has the weaker −1. V_k3-upper's warning is itself an error. The domain (Z/NZ, N odd, in v1; {1..N} in v3) still needs pinning (→ R1). |
| C-03 | Last edit of /142. V_k3-lower, V_connections and V_structure-variants V22 cite "4 Apr 2026" and the old sentence on the best bounds (KM/GT/LSS). Six other ledgers read the live page: edited 27 Nov 2026 (history revision 15:46), with that sentence replaced by "see [3]". | **RESOLVED:** the three ledgers used stale caches (F3). |
| C-04 | V_k3-lower calls 1/9 "refereed". V_k3-upper and V_critique V03 say 2309.02353 has one version and no journal reference. | **RESOLVED:** 1/9 is arXiv-only; the refereed record is 1/12 (FOCS 2023; ENT 2023). |
| C-05 | CLP's EHPS constant. V_analogues V23 accepts 1.848. V_connections V39, 07, 08b and V_beliefs-games C24 call it a typo: with natural logs the value is 1.848, but the EHPS constant is 2.2200 in natural logs and 2.667 in base 2. | **RESOLVED:** it is a typo, and V_analogues V23 is wrong to accept it. |
| C-06 | Dyadic criterion for #3. V_formal-ai (overclaim 2) says summability is only *sufficient*. V_meaning-logic P2 (a block-gluing construction) and V_critique V30 prove **#3(k) ⇔ Σ_m r_k(2^m)/2^m < ∞**. | **RESOLVED:** it is an equivalence (two independent derivations). V_formal-ai is wrong. |
| C-07 | Green–Sawhney barrier. V_beliefs-games M22 says density increment "cannot do significantly better than N e^{−c√log N}". V_structure-variants (omission 4) says §9 gives X·exp(−c(log X)^{3/4}). | **RESOLVED (this pass):** arXiv HTML 2411.17448v2, §9 "Limitations of the density increment approach" (Prop 9.1): within the framework of density increment on long progressions, the bound cannot beat X·exp(−c(log X)^{3/4}). √log is what they *achieve*. The authors frame §9 as a limit of the approach, not of all methods. |

### 5.2 Between notes, and between a note and a ledger (still worth flagging)

| # | Conflict | Status |
|---|---|---|
| C-08 | r₁ = 0 (12; issue #8176; OpenAI's convention) versus r₁ = N (FC `maxCard_one`; 08a, 10, 13). | Depends on the convention. For the formal #142, r₀ = r₁ = N. 12 is wrong (V_blockbusting M22). |
| C-09 | **Crossover** at which Behrend-type sets beat the base-3 set. Estimates:<br>• GGK: the sphere method is best for 10⁹ ≤ n ≤ 10⁶⁵ (V_beliefs-games M08);<br>• C1 and V_computation: N* ≈ 1.741e14, "rigorous", for one base-(2m−1) family;<br>• 03's own counts: 10^{13.5}–10^{17};<br>• leading terms: 10^{15.7}–10^{17.7} (08b, 13). | **OPEN.** The estimates use different construction families and count conventions. Nobody has reconciled them (→ R4). |
| C-10 | Ergezer's computation. 05: "7,850 worker-hours; 100k of 12.58M chunks". V_structure-variants V13: 45 chunks, of which 25 were closed by MIP, 18 by CDCL with DRAT, and 2 remain open (T1c). Today's search summary: "millions of CP-SAT subproblems". | **OPEN.** This looks like a mismatch of granularity (top-level chunks versus sub-cubes) and needs a primary reading (→ R1). |
| C-11 | Rankin's exponent: 1/(k−1) in 10 §4 and in BLS eq. (3), versus 1/⌈log₂k⌉ (O'Bryant; MOR; 04; 08a; 14). | **RESOLVED:** the exponent is 1/⌈log₂k⌉, and 10 is refuted (V_formal-ai V27). The downstream gap arguments in 10 must be redone. |
| C-12 | Prize payer and the second $10000 problem. 08b and 13 call them unknown; 01 and 10 found them (Combinatorics Foundation / Steve Butler; problem #4). | **RESOLVED** (V_beliefs-games C31; V_critique V14). Note 08b and note 13 never picked this up (F8). |
| C-13 | 01 saw Er80, Er81 and Er97c; 13 and 08a say they were not seen. The content of Er97c remains UNVERIFIED (V_sources S13). | Partly open (→ R3). |
| C-14 | Forum fetch: HTTP 200 (01, 10) versus 403 (08b). | Depends on the tool. The 200s came through workarounds that conflict with robots.txt (G1). |
| C-15 | Green's survey: 04 calls a passage an "extraction artefact"; V_k4plus says the text is real. Gowers 1998: 04 says double log; V_k4plus says triple log (double log came in 2001). "Nobody built the OpenAI Lean" (04) versus three third-party comparator runs. | **RESOLVED** against 04 in all three cases. |
| C-16 | JLLOS exponent: 1/1200 (06), 1/600 (08b), 1/178 (12). | **RESOLVED** (V_analogues): 1/600 for abelian groups and [N]²; 1/178 for F₂ⁿ; 1/1200 for nonabelian groups. |
| C-17 | OpenAI release counts: 372, 719, 721, 722, 730, 761 and 772. Formalized: "162 papers / 235 families" versus "~42%". Erdős problems touched: Bloom counts 25, Plasma counts 40. | Each count is right for its own source (V_openai R20). Always cite the source and the date. |
| C-18 | Cap-set lower bound: 2.2180 (09), versus 2.2202 and 2.2203, versus 2.2292 (Lu) and 2.2296 (LaVerdi). | A moving target. Cached and live copies of the tracking page differ. Cite with dates. |
| C-19 | "Behrend shape" is used for both exponent exactly 1/2 and quasi-polynomial in general (08b, 12, 13). | An equivocation. The evidence for H1 does not discriminate (V_beliefs-games M39). |
| C-20 | 08a says `variants.bloom_sisask` was "removed". It never existed on main; PRs #2834/#3350 tried to add it with self-certification (V_meaning-logic F-13). 08a says #7590 was fixed by #7990; the commit message says "Fixes #7977". | **RESOLVED** against 08a. |
| C-21 | 14 gives two edit dates for /3 ("April 2026" and 16 Oct 2026). 14 gives 1+η ≤ 8/7; V_openai L10 gives η ≤ 0.0856 for the proof's witness. | **RESOLVED** by V_openai. |
| C-22 | Status of #3, given four different ways: research solved (FC); "open (Lean)" (teorth); no status shown (the site, since 6 Oct); "CLOSED" or "settled" on AI sites. On top of this, FC's own inconsistency (D3). | **OPEN** for the user: use layered wording ("Lean-proved per third-party replays; paper claim unrefereed"). |
| C-23 | 09's claim that submultiplicativity holds "on all data to 211" (it fails at N = 9), and its plateau-propagation lemma (vacuous, because r₃(2M) ≥ r₃(M)+1). | **RESOLVED** against 09 (V_structure-variants V10, V11). |
| C-24 | Note 03's transfer from EHPS to triangle removal, and its criticism of Kalai. | **REFUTED** (V_k3-lower). |
| C-25 | Row 17 of 01 ("no one asserts Behrend is sharp") versus Green's prior remark that he "might have speculated" so. Gap between the #139 and #142 edits: 41 s versus 31 s. | **RESOLVED** (V_sources). |
| C-26 | 05 and 09 repeat Dybizbański's 2012 remark that only n ≤ 27 and 41–43 were known. GGK's survey, written before 2010 and posted in 2025, gives exact values up to 186. | A provenance tension. Report it in one careful sentence (V_structure-variants V12). |
| C-27 | 10 says "AI audits work"; the Epoch GPT-6 Astra audit missed the trivial `upper` answer (V_formal-ai V05). | **RESOLVED:** add the counterexample. |
| C-28 | Process. V_openai says "respect robots.txt"; other ledgers used generic-UA curl or extraction services. opus-dossier says a replay is owed "before any release"; it was published the same night (X_other_opus_dossier). | **OPEN:** decisions for the user (G1, G3). |
| C-29 | 12 says Green's list was "not opened" and lim J(p) was "recalled". Note 06 and note 08b opened the list, and 06 computed lim J(p) = 0.8414. | **RESOLVED.** A failure of within-dossier deduplication (F8). |
| C-30 | Resolved before this pass and kept for the record: the ω record chain (V_connections V14), Teräväinen–Wang versus Green–Tao for k = 4 in the primes, and 1/11 as an exponent (withdrawn in v3). | Closed. |
| C-31 | δ₃(19). C2 and the Codex corpus give the interval [8/27, 875/2774]; Neon 4 claims exactly 8/27 for 19 ≤ D ≤ 26. | **OPEN** until Neon's result is re-verified (→ R6). |
| C-32 | Attribution of `ERDOS_142.md`. The GLM orchestrator's `seats/PROVENANCE.md` says "Fable/Opus context"; X_codex_astra's evidence points to the Codex lane. Codex's prose also calls Raghavan's preprint "Raghavan's May theorem", although v1 dates from March. | **OPEN.** Attribution in this repository is unreliable: every commit carries the same identity. |

---

## 6. Critical claims still UNVERIFIED

**Bounds and their status.**

| # | Claim | Why it matters |
|---|---|---|
| U-01 | OpenAI Thm 1.1, r_k ≤ C_k N exp(−c_k(log N)^{ε_k}) for all k ≥ 3. 198 pages, unrefereed. No human has read §§3–9 or App. A–I. ε_k is unknown. There is no formal statement. | It would be the first quasi-polynomial bound for k ≥ 4. |
| U-02 | Kernel acceptance of OpenAI's L2 result, exp(−c(log log N)^{1+η}). Only third-party runs exist, none in the strictest setting. A second kernel was never run. | It is the basis of every "#3 solved" statement. |
| U-03 | Raghavan's 1/6 − o(1). Unrefereed, yet already treated as the record (Cao, Sabatini, OpenAI, MOR, Wikipedia). | It is the current upper record for k = 3. |
| U-04 | Two further results for k = 3:<br>• Bloom–Sisask 1/9: arXiv only;<br>• 5/41: announced, never written up. | Both underpin the upper-bound ladder. |
| U-05 | Venue status:<br>• EHPS "Duke, to appear": author pages only; no journal record found today;<br>• LSS for k ≥ 5: preprint;<br>• MOR: a single version. | Needed to separate refereed from unrefereed results. |

**Computations and data.**

| # | Claim | Why it matters |
|---|---|---|
| U-06 | r₃(187..211) (Cariboni b-file only). r₃(212) ∈ {43, 44}, with chunk T1c open. A003004 a(116) = 68 (a draft). | These values define the computational frontier. |
| U-07 | Cap-set constants 2.2292 (Lu), 2.2296 (LaVerdi, AI-assisted), 2.2203 (X-evolve) and 2.2208 (Naslund). | Used in the portal from finite fields. |
| U-08 | Single-implementation or uncertified computations:<br>• C1's UNSAT steps;<br>• the 875/2774 slack argument;<br>• PoC ≤ Δ, tested on only 9 informative rows;<br>• δ₃(19..26) ∈ [8/27, 875/2774]; Neon 4 claims to have closed it at exactly 8/27 (00:05 PT, 30 Nov), unverified;<br>• SCALE_COMPARISON's window theorem: X_codex_astra re-traced it by hand, but nobody has checked it independently. | Finite results stated without checkable certificates. |

**Derived results and identities.**

| # | Claim | Why it matters |
|---|---|---|
| U-09 | Novelty of four derived results:<br>• liminf r_j/r_{j+1} = 0 for some j ≤ 512 (≤ 64 if Raghavan holds);<br>• the diagonal-model theorem;<br>• the sparse-defect result in log density;<br>• the torus-slice wall, which is conditional. | Claimed as new; folklore risk. |
| U-10 | "Regular variation of r_k is open." No source either way (V_meaning-logic S-10, and this pass). | The central sub-question behind A1. |
| U-11 | The bridge from `extremalNumber` to `maxCard` and to `variants.lower`. Only an unpublished scratch file exists. | The only concrete formal lead on #142. |
| U-12 | That jleng01 is the person several files name. | Attribution of the only forum comment. |

**Sources and secondary claims.**

| # | Claim | Why it matters |
|---|---|---|
| U-13 | Er97c pp. 50–52 (the $500 and $1000 offers, and r_k defined as the smallest size that forces an AP) and Va99 §1.27. | Erdős's own wording for the prize. |
| U-14 | Hunter's claim of (1−η)c_k for k ≥ 5 (a remark, with no proof). | A claimed improvement for general k. |
| U-15 | Extraordinary items in OpenAI's November 2026 additions: ω = 9/4 exactly with a matching lower bound, and VP ≠ VNP. Also the refutations of the 3SUM and APSP hypotheses (2610.06783). | Portal claims cited in 07 and the ledgers. |
| U-16 | Items cited by other lanes. X_codex_astra, citing a sibling SOURCE_AUDIT, reports that all three exist, but nobody has checked their mathematics:<br>• Kıral, Zenodo 10.5281/zenodo.24643030 (29 Nov 2026): claims r₃(N) ≤ N·exp(−c(log N)^{1/6}), which would remove Raghavan's log log loss; the argument and its review are AI-generated;<br>• the Pollard–Codex manuscript: claims log₂ I_k/r_k → 1 on a set of lengths of log density 1; AI-developed;<br>• Dahia, arXiv:2610.18859.<br>This pass's own web search did not find Kıral. | A claimed new k = 3 record, one day old, plus AI-written manuscripts that other lanes build on. |
| U-17 | Side claims on erdosproblemaday: Fekete is "provably useless"; an exact formula exists when N is bounded in terms of k. | AI-site claims, unverified. |

---

## 7. 2024–2026 developments that look unchecked, and what this pass checked

**Checked this pass (2026-11-30 PT, no erdosproblems.com access).**

| Item | Result |
|---|---|
| arXiv:2302.07211v2 abstract page | Says 1/11. Settles C-01. |
| arXiv:2411.17448 (abstract and v2 HTML §9) | Main bound N e^{−c√log N}; §9 gives the limit X·exp(−c(log X)^{3/4}). Settles C-07. |
| arXiv `math.CO` and `math.NT` pages "recent" and "pastweek" | `math.NT` covered 30, 26 and 25 Nov in full and 24 Nov only partly. `math.CO` covered 30 and 26 Nov in full and 25 Nov only partly. Neither showed 23 Nov. No improvement of an r_k bound appears in the part covered. Three titles relate:<br>• 2611.29676 "Gowers-uniform sets with few arithmetic progressions" (24 Nov; listed in V_connections as an omission);<br>• 2611.37848 "The additive triple spectrum in F_3^N" (30 Nov; title only; adjacent to cap sets);<br>• 2611.36338 "Multiple coverings of the integers by arithmetic progressions" (30 Nov; tangential). |
| Search: EHPS at Duke | No journal record found. |
| Search: regular variation, r₃(2N)/r₃(N) | Nothing found. |
| Search: the ratio question | Only background. Titles 1905.08457, 1908.09905 and 2606.24139 surfaced; not read. |
| epoch.ai FrontierMath Erdős page | Lists 17 solved problems; #142 is not among them; #3 is. Membership of #142 in the 68 is unconfirmed (arXiv:2609.25050 would settle it). |
| Search: Kıral Zenodo | Not found by this search; Ergezer's Zenodo DOI 10.5281/zenodo.20463334 surfaced instead. X_codex_astra later reported the record as Zenodo 10.5281/zenodo.24643030, dated 29 Nov 2026 (U-16). |

**Still unchecked.**
1. arXiv on 23 Nov and the rest of 24 Nov 2026. Also a systematic scan of June to November 2026, and the citation graphs of KM, BS, Raghavan, EHPS, LSS and OpenAI 159 (→ R1).
2. Venue status of EHPS, Raghavan, BS 1/9, LSS (k ≥ 5), MOR, Fox–Hunter and Korsky (→ R1).
3. Xie 2610.17090 (on the novelty of OpenAI's triangular cells), 2608.19525, and Peluse 2509.22962 / Bourbaki (→ R1).
4. Ergezer's artifacts and the reconciliation of chunk counts; the A003004 draft (→ R1).
5. The cap-set entries of late November (Lu 2611.30110; LaVerdi's certificates; Holden 2611.19543) (→ R1).
6. An OpenAI comparator replay in the strictest setting with a second kernel; Lean issue #16877; `lake check` in v4.35 (→ R5).
7. Epoch's audit data (tadamcz/fc-review-results) and Bolton Bailey's tracker (#8013), including claude-opus-5-5's audit of 142 (→ R6).
8. Whether #142 is among the 68 FrontierMath Erdős problems, and how AI runs treated #142 from July to November 2026 (→ R6).
9. Lean Zulip, Mathstodon and non-English discussion of #142 and of OpenAI 159 (→ R6).
10. The other models' outputs in this project: the GLM report, Neon 4, mcode-lab, and root files such as FRONTIER, HYPOTHESES and MYTHS (→ R6).

---

## 8. Process holes, summarised

- **No reconciliation layer.** Seven conflicts between ledgers (§5.1), and 164 corrections that were never merged back into the notes.
- **Evidence hygiene.**
  - Stale caches were taken for live pages (three ledgers).
  - Coverage limits were not recorded per claim (Firecrawl credits, HTTP 429/403, no PDF tool).
  - [PROVEN] was used for unrefereed preprints.
- **Correlated verification.** Almost all checking was done by models of the same families. Agreement inflates confidence (F5).
- **Policy and privacy.** Crawler workarounds, internal paths in files, identifiers and third-party material in a public repository, and characterisation of identifiable users (G1–G4).
- **A mutable shared state.** The folder became a git repository mid-work, other agents wrote into it, and manifests fail on a fresh clone (F9).
- **No human in the loop.** The mandatory specialist pass, P10, has not happened.

---

## 9. Gap-closing research briefs (at most 6; priority 1 is most important)

Each brief needs **new research**, not synthesis. The synthesis tasks (merging ledger fixes, an index, CLAIMS.md, a meta-ledger, rebuilding 08b's Bayes table) are listed in §4 as "→ synth" and are not briefs.

### R1 · `frontier-scan-2026` (priority 1)

**Topic.** A systematic sweep of the frontier and its venue status for r_k(N) bounds, from January 2024 to 30 November 2026. It includes the unchecked arXiv window of 23–24 Nov.

**Objective.** A dated table, pinned to primary sources, of every bound and status claim the dossier relies on. Catch any result posted in 2026 that the notes and ledgers missed.

**Questions.**
1. Does any paper posted between 1 Jun and 30 Nov 2026 improve:
   - the r₃ upper bound (Raghavan 1/6 − o(1)), or the r₃ lower constant (EHPS: 2.2200 in natural logs);
   - r₄, or r_k for k ≥ 5;
   - or claim anything on regular variation or an asymptotic?

   Include venues other than arXiv. The Kıral manuscript on Zenodo (29 Nov 2026) claims exp(−c(log N)^{1/6}) for k = 3.
2. What is the venue status (accepted, published, DOI) of EHPS (Duke?), Raghavan, Bloom–Sisask 2309.02353, LSS 2402.17995, MOR 2607.17746, Fox–Hunter 2606.02541 and Korsky 2606.01780?
3. Who cites KM 2302.05537, Raghavan 2603.27045, EHPS 2406.12290 and OpenAI family 159 in 2025–26 (Semantic Scholar, OpenAlex, Crossref), and does any citing paper state a new bound or misquote one (for example 2608.19525, Xie 2610.17090, Cao 2609.31798, Sabatini 2611.14464)?
4. What exactly does Raghavan's Thm 1.4 say in v1, v2 and v3: the domain ({1..N} or Z/NZ, N odd) and the log log power?
5. Reconcile Ergezer's 45 top-level chunks with "12.58M chunks / millions of subproblems". What certifies each closed chunk (DRAT or MIP)?
6. What is the status of the late-November cap-set entries (Lu 2611.30110; LaVerdi's certificates) and of the A003004 draft a(116) = 68?

**Sources.**
- arXiv listings (`math.CO` and `math.NT` pastweek, with `skip` offsets), arXiv HTML and PDF.
- Semantic Scholar and OpenAlex APIs, Crossref.
- Author homepages (Sauermann, Elsholtz, Hunter, Sah, Sawhney, Raghavan).
- Duke Math. J. forthcoming list.
- zbMATH Open and MathSciNet.
- Peluse arXiv:2509.22962 and her Bourbaki exposé.
- Zenodo 10.5281/zenodo.20463334.
- The teorth optimization-constants page 4a.
- The OEIS draft queue.

### R2 · `asymptotic-existence-regular-variation` (priority 2)

**Topic.** Whether an asymptotic for r_k exists at all: regular variation (r_k(2N)/r_k(N) → 2), existence of θ_k, and behaviour along subsequences only.

**Objective.** Find out what is known, published or as expert opinion, about the sub-problem that decides whether #142 can be answered positively. Test the dossier's own log-density results for novelty and for an upgrade.

**Questions.**
1. Is anything proved, conjectured or remarked anywhere about lim r₃(λN)/(λ·r₃(N)), or about irregular behaviour of r_k(N) along subsequences?
2. What exactly forces MOR's Lemma 4.2 to assume smoothness only along a sequence ("seems fundamentally necessary")? Do BLS or other container and counting papers discuss irregularity?
3. For which comparable extremal functions has regular variation or existence of an asymptotic been proved or refuted, and do those techniques transfer? Candidates:
   - Sidon sets and sum-free sets;
   - cap-set capacity via Fekete;
   - Turán numbers ex(n,F), including #765's ex(n;C₄);
   - van der Waerden numbers.
4. Is the result "bad doubling scales have logarithmic density 0" known (08a P4 = opus O1 = C2 Prop G)? Can it be upgraded to natural density, or does a counterexample model exist?
5. What do Bloom (17 Jul 2026) and the forum user jleng01 (forum, 9 Aug 2026; inferred name redacted 2026-11-30) say about the existence of the asymptotic, and has any expert expectation been published?

**Sources.**
- alphaXiv full-text search.
- MOR arXiv:2607.17746; BLS arXiv:1605.03172.
- Bingham–Goldie–Teugels, *Regular Variation*.
- MathOverflow.
- Pages of the erdosproblems.com forum, fetched by a human because of robots.txt.
- The teorth database, and Green's *100 Open Problems*.

### R3 · `ratio-question-and-erdos-sources` (priority 3)

**Topic.** Erdős's question whether r_k/r_{k+1} → 0, and the original sources for it.

**Objective.** Find out whether the question, or the dossier's derived corollary (some j ≤ 512, or ≤ 64 if Raghavan holds, has liminf r_j/r_{j+1} = 0), appears in the literature. Pin the original wording and the prize offers.

**Questions.**
1. Has anyone proved or stated r₃ = o(r_k) for large k, the telescoping liminf corollary, or r_{k+1}(N) − r_k(N) → ∞?
2. What do arXiv:1905.08457 ("Four-term progression free sets with three-term progressions in all large subsets") and arXiv:1908.09905 ("Sets without k-term progressions can have many shorter progressions") prove? Do they bear on r_k versus r_{k+1}, or on r₃ relative to near-extremal 4-AP-free hosts?
3. Is there any 4-AP-free construction strictly better than the best 3-AP-free bound (cubic-surface or other non-Behrend ideas), or a reason none can exist with the O'Bryant shape?
4. Where does Szemerédi's ratio remark (Er80 p. 92, Er76g) come from, and who cites it (zbMATH/MathSciNet)?
5. What does Er97c pp. 50–52 say verbatim about the $500 and $1000 offers and the definition of r_k? What does Va99 §1.27 say? A licensed copy is needed, so a human must do this.
6. Do #201, #1178 or #1186 give an indirect route to the ratio question?

**Sources.**
- arXiv:1905.08457, 1908.09905 and 2606.24139.
- O'Bryant 0811.3057; Rankin 1961 (DOI 10.1017/S0080454100017726).
- zbMATH Open, MathSciNet.
- The Erdős papers archive (renyi.hu), and licensed copies of Er97c and Va99.
- Green's *100 Open Problems*; Hunter arXiv:2401.16106 §5.

### R4 · `construction-frontier-compute` (priority 4)

**Topic.** The construction side: numerical optimisation of EHPS blocks in 2D and 3D, a super-Behrend search, barrier theory for level-set constructions, and reconciliation of the crossover estimates.

**Objective.** Run the feasible "insane but checkable" experiments that 12 proposed but nobody executed, and settle the conflicting crossover numbers (C-09).

**Questions.**
1. Can a numerical optimiser over admissible blocks (T, f) with f(x)+f(z) ≥ 2f(y)+‖x−z‖² beat EHPS's 7/24, i.e. c₂ = √(7/24)? EHPS say it "could plausibly be improved".
2. Does the proof of EHPS Thm 1.1–1.3 accept a generic admissible block, and must θ = 2 hold? These are the premises of the torus-slice wall I-07.
3. Using exact counts and optimising over (d, m) and over families, at what N does the best Behrend/EHPS-type set first beat the base-3 set? Reconcile GGK (≤ 10⁹), C1 (1.741e14) and 03 (10^{13.5}–10^{17}).
4. Is there, or can one prove, a limit theorem for Behrend-type or level-set constructions comparable to Green–Sawhney §9, or a probabilistic model that predicts β₃?
5. Does any 4-AP-free construction beat r₃'s lower bound at feasible N, using the k = 4 product construction from C1 or new searches?

**Sources.**
- EHPS arXiv:2406.12290 (HTML proofs).
- Hunter arXiv:2401.16106 and 2507.05231; Elsholtz–Proske–Sauermann arXiv:2401.12802.
- GGK arXiv:2501.01634 §5 and its tables.
- C1 and C2 scripts, re-run on copies.
- Green–Sawhney arXiv:2411.17448 §9.
- Literature on lattice points in convex bodies (Andrews; Bárány–Larman).

### R5 · `formal-replay-and-fc-variants` (priority 5)

**Topic.** Independent formal verification of OpenAI family 159, the bridge to `erdos_142.variants.lower`, and non-vacuous variants of #142 for formal-conjectures.

**Objective.** Get first-hand kernel evidence, close the only concrete formal lead on #142, and fix FC's internal inconsistency between `erdos_3` (solved) and `variants.lower` (open).

**Questions.**
1. In a fresh workspace, without precompiling, without `lake update`, and with nanoda or external kernels enabled, does `OAI.Erdos3.manuscriptReciprocalProgressionTheorem` pass comparator? What is the exact `#print axioms` output for it and for `manuscriptQuantitativeDensityTheorem`?
2. Can a Mathlib-only comparator challenge for `QuantitativeDensityTheorem` be written, and does it pass?
3. Can `extremalNumber k N = maxCard k N` (for k ≥ 2), and hence `variants.lower`, be proved in an environment where the FC and OpenAI versions are aligned (Lean v4.33.1 versus v4.34.1)?
4. Do Lean issue #16877 or `lake check --paranoid` in v4.35 change the verdict?
5. Which non-vacuous #142 variants would FC maintainers accept, and in what form? Candidates: "θ_k exists"; liminf/limsup bounds; a negated variant on the #765 model; the ratio question.

**Sources.**
- openai/math at commit 3344da5 (`lean/`, ComparatorChallenges).
- leanprover/comparator and the Lean v4.35 release notes; nanoda; lean4checker.
- google-deepmind/formal-conjectures (CONTRIBUTING.md, 765.lean, 3.lean, 142.lean).
- mathcommunity/oai-math-revised; nealmcb's openai-math tooling.
- The Lean Zulip archive.

### R6 · `provenance-and-crossmodel-audit` (priority 6)

**Topic.** An audit of other models' artifacts and of the 2026 AI ecosystem around #142, with a map of correlated verifiers.

**Objective.** Find what other lanes (GLM, Neon 4, mcode-lab, root files) claim that this dossier lacks or gets wrong. Check the unverified 2026 AI items, and estimate how many genuinely independent confirmations exist.

**Questions.**
1. Which claims in the GLM report, `neon4-dossier/`, `mcode-lab/`, `lab/`, `lean/`, `seats/` and the root files (ATLAS, FRONTIER, HYPOTHESES, MYTHS, SCALE_COMPARISON, FINDINGS) are new relative to this dossier? Which survive re-derivation or recomputation?
2. Four claims from other lanes need checking:
   - Is the Kıral manuscript (Zenodo 10.5281/zenodo.24643030, 29 Nov 2026) right that the log log loss can be removed, giving exp(−c(log N)^{1/6}) for k = 3?
   - Does the Pollard–Codex manuscript hold up?
   - Does Dahia 2610.18859 hold up?
   - Is Neon 4's δ₃(19..26) = 8/27 correct? Replay it with an independent solver.
3. Is #142 among the 68 FrontierMath Erdős problems (arXiv 2609.25050)? How did AI runs and benchmarks from July to November 2026 handle it?
4. Build a provenance graph covering:
   - the comparator runs and the erdosproblemaday seats;
   - the oai-math-revised notes;
   - the Epoch formal-conjectures audit (gpt-6-astra);
   - Bolton Bailey's tracker (claude-opus-5-5) and these ledgers.

   Given shared model families, how many independent checks remain?
5. What do the Lean Zulip, Mathstodon and non-English sources (Chinese, Japanese, Russian) say about #142 or about OpenAI 159?

**Sources.**
- The project's root folders, read-only.
- Zenodo search; arXiv:2609.25050 and epoch.ai.
- BoltonBailey/formal-conjectures-ai-review; tadamcz/fc-review-results.
- The Lean Zulip archive; Mathstodon.
- Zhihu and CNKI; the Iwai digest.
- erdosproblems.com pages, fetched by a human.

---

*End of critique. The only write was this file. No other file in the project was created, edited, moved or deleted.*
