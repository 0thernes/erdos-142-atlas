AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cross-model mapper glm-b, file prefix XG2), 2026-11-30 PT.

# XM · glm-b: the GLM 5.3 atlas (hypotheses, myths, programs, meta, seats, portals, zones, findings) against our dossier

**Scope.** Sections §0, §2.7–2.9, §2.11–2.14, §2.16, §2.17, §4, §6 and §7 of `research_notes/Erdős 142 Opus research dossier/X_glm_5_3_atlas_repo.md`, checked against the originals (`HYPOTHESES.md`, `MYTHS.md`, `PROGRAMS.md`, `ZONES.csv`, `PORTALS.csv`, `DEDUPE.md`, `SELF_MODEL.md`, `FINDINGS.tsv`, `seats/`), our notes 00–24, 90–91, C1–C2 and the V_* ledgers. The other models' files were read only; none was edited or run. The sibling mapper glm-a covers the remaining inventory sections (`XM_glm-a.md`); where we overlap, our conclusions agree.

**Live FINDINGS.tsv.** Read 2026-11-30 03:26:30 PT: 257 rows, SHA-256 `16da7503…5e975` (unchanged when the outputs were built). That is the inventory's 183 rows plus GR01–GR71 from the Grok seat (70 rows; GR23 was never appended, see `seats/MERGE_LOG.md`), AS20 and ASPB1–ASPB3.

**Outputs (all in `reconciled/`).** `XG2_map.csv` 517 rows (one per inventory claim, plus every portal, zone and live FINDINGS row); `XG2_gaps.csv` 198; `XG2_conflicts.csv` 47; `XG2_nulls.csv` 19; `XM_glm_findings_idmap.csv` 257 (every live FINDINGS row). Map verdicts: 282 agree, 116 partly, 51 unverifiable, 34 error-in-model, 25 new-to-us, 9 disagree. CSVs follow the shared schema; this file carries their banner and author line.

## 1. Checks run today

Primary sources (XG2-PS):
1. GitHub API, formal-conjectures: `b33be91` (the commit Astra, the Opus lane and our own reader pinned) is not on upstream main. It has diverged (2 ahead, 52 behind; merge base `f606af1`, 2026-11-27) and changes only an unrelated `Arxiv/2609.18692` file. `142.lean` has the same blob (`aca2f133`) there, at `f606af1` and on main `d0fda09`, so no claim changes. The file's history shows `2c24ebe7eb` (#7327, 2026-10-14) and `c55b4a316a` (#7990, 2026-11-23).
2. GitHub API, issue #8740: open, created 2026-11-29 23:56 PT from the owner's account, 0 comments, titled "add the [Er80] ratio variant; rename variants.lower; status of variants.lower".
3. arXiv 2609.31798v1 (Cao): only Theorem 1.1, a lower bound, and no upper bound in the abstract. The introduction derives w(3,k) ≤ exp(O((log k)^6 (log log k)^6)) from Raghavan's abstract form.
4. arXiv 2610.40694v1 (Yi–Gill–Bu, "Four runners that are barely lonely", 28 Oct 2026): the paper exists and is unrefereed.
5. arXiv 2603.27045v3: Thm 1.5 gives exponent 1/5 in F_q^n, and the paper itself calls it not new because the polynomial method does better. The abstract's (log log N)^{-1} versus Thm 1.4's (log log N)^{-1/6} is re-confirmed (C3).
6. arXiv 2611.14464v1 (Sabatini), introduction: "it seems a common belief that this is the right order of magnitude for r3(N)". The abstract does not say it.
7. OEIS End-User License Agreement: CC BY-SA 4.0, not CC-BY-NC.
8. arXiv 2510.19718 (Hefty–Horn–King–Pfender): (1/2+o(1)) k²/log k ≤ R(3,k) ≤ (1+o(1)) k²/log k.
9. arXiv 2502.17655 (Wang–Zahl): every Kakeya set in R³ has Minkowski and Hausdorff dimension 3.
10. arXiv 2402.17995v2 (LSS), introduction: Gowers' bound r_k(N) < N(log log N)^{-2^{-2^{k+9}}}, so c_k is explicit (also V_k4plus).
11. openai/math README (main `3344da5999`): 730 manuscripts in 375 families.
12. OEIS b-files A051013 and A003002: I_3(34, 36, 38, 39, 40) = 3,623,774; 7,207,773; 14,273,328; 19,925,242; 27,893,419. I_3(50) = 690,413,019 and I_3(52) = 1,278,115,032. r_3(50) = 16.

Exact computations (XG2-K, scratch scripts, not part of the project):
- K1: the period-19 word is 3-AP-free mod 19 (steps 1–18); Neon's period-27 word and the Cantor set mod 27 (steps 1–26); the Cantor set mod 28 (steps 1–27, giving 2/7).
- K2: Neon's D=19 optimum is not an affine image of the Cantor set, but lies in Astra's 2,187-set hierarchical "ternary" family (admissible; exactly 81 necklaces).
- K3: fractions 2/3363, 10/513, 3/602. K4: the Salem–Spencer limit set is [1, 1.548563]. K5: deletion at N=211 (11,025 3-APs) has optimum density 0.0532.
- K6: separation thresholds k ≥ 4097 / 2049 / 513 / 65 for upper exponents 1/12, 1/11, 1/9, 1/6. K7: constants 2.354820, 2.220039 (base 2: 2.666539), 2.219010 (2.665303). K8: the β(2D)/β(D) ratios.
- K9 (exact max-mean cycles): β_3({1,2}) = 2/3, β_3({1,3}) = 4/7, β_3({2,3}) = β_3({3,4}) = 3/5, β_3({1,2,3}) = 1/2, β_3({1,2,3,4}) = 4/9, β_4({1,2}) = 2/3.
- K10: Astra's four-term saturation census AS20 reproduced exactly. K11: Grok's m(N,1) (N=3..22) and m(N,2) (N=6..16) reproduced exactly.

## 2. What the GLM repository adds that our dossier lacked (adopted, with labels)

- **Sparse-difference ("forbidden-step") theory** by the Astra seat. It gives pair densities (the instances we recomputed match), γ_k(2) = (k−1)²/(k²−k+1) for prime k, γ_{p+1}(2) = (p−1)/p, a k=6 classification, γ_3(3) = 1/2 and γ_3(4) = 4/9 (the values match; uniqueness rests on Kravitz and on Yi–Gill–Bu, both unread by us), and the A1 comparison. All derived and unrefereed; priority unestablished (AS15).
- **Phase breaks at cutoff 19** (ASPB2): maximising words can switch between maximising orbits at zero density cost. The construction checks out because both the Cantor set and Neon's word are maximisers (K2). The β_3([27]) bracket narrowed to [2/7, 25/86]; we have not checked the upper bound.
- **The plateau mechanism** (our reader's synthesis from GLM data): β is constant from D0 up to the first progression step of the incumbent word, minus 1. This and Raff–Zeilberger's tables make the "new" 6/19 certificates redundant.
- **Equivalence of D1 and O-C1** (GR26, our reader's E2): by the sandwich, the D-flow cannot supply independent exponent evidence, and it inherits the window (GR27). Our 09 had the sandwich but not this consequence.
- **Grok seat data:** four-term saturation (AS20, reproduced), small-N supersaturation m(N,t) (GR40, partly reproduced; fills a gap noted in our 09), Maker–Breaker thresholds (GR41, unchecked) and DRUP certificates for k=3 N ≤ 77, k=4 N ≤ 67, k=5 N ≤ 102, k=6 N ≤ 80 (GR39, unchecked; the encoding is a trust boundary, GR70).
- **Grok-seat corrections confirmed today:** the dated 2026-10-14..11-23 "for-all-k" formal bug (GR32), the fork pin (GR33), and R(3,k), Kakeya, DHJ, the vdW tower, the cap-set base and Sanders' exponent 6.
- **The four-targets discipline** (after Astra's repair) and the six-field merge rule (it matches our dedup_key facets).

## 3. Where the GLM files are wrong (evidence in the CSVs)

1. **Logic:** "D1 + D2 ⇒ O-C1, the cleanest route to #142" (HYPOTHESES D2, PROGRAMS P1/P2, FINDINGS D05, SELF_MODEL §5). D1 alone is equivalent to O-C1, and O-C1 is a T-constant statement, not #142. MYTHS M16 calls the statement Π⁰₂; it is Π⁰₃ (Σ⁰₄ for "some formula exists"; 08a).
2. **Wrong or stale numbers:**
   - Salem–Spencer "two limits" in N1, T4, C26, ZONES and a lab test (K4).
   - The random heuristic N^{-2/k}, "off by exp(c√log N)", and "0.003 at N=211" (K5; V_beliefs-games C12). The "Behrend ~0.006" is the EHPS constant; Behrend's own constant gives 0.0043.
   - State growth ×1.44 per D (PS12).
   - The best constant "2.667" (555tery: 2.219010).
   - "S(K) not tabulated" (it is A065825).
   - "Gowers c_k not explicit" (PS10).
   - "Containers not tried" (BLS 2016).
   - "No k≥4 lower bound beating r_3" (false for k≥5).
   - The Raff–Zeilberger table range in D01 (it reaches D=17 for k=3 and D=8 for k=4; V_cross-model-audit V56).
   - The OEIS licence (PS7); R(3,k) (PS8); Kakeya (PS9).
   - Plan-mode Cards 1, 2, 4, 5 and 11.
   - "Unattackable" dated to 1980; our 01 traces it to Er97c p.51.
3. **Label inflation:** "verified" on Raghavan's unrefereed 1/6 (B03, B26, SELF_MODEL), against the repo's own PROVENANCE rule; "computer-assisted" on two hard-coded constants (N1).
4. **Vacuous or self-congratulatory verification:**
   - The dedupe engine merged 0 duplicates and found 0 subsumptions on every run, up to 292 claims, yet is described as reaching a fixed point.
   - "Dedupe discovered the identity" is narrative; our C2 already had V = I_k((k−1)D) and E = I_k((k−1)D+1).
   - ZONES' "80 lenses" are 20 strings copied four times.
   - The category-theory language (functor, coalgebra, Knaster–Tarski) is undefined.
   - The repo-local P10 patch is vacuous again: its ℕ-valued grammar can express r_k itself (glm-a, derived). This reverses our reader's worry that the grammar was too weak.
5. **Grok-seat slips:**
   - GR16/CP17 mis-locate Cao's bound and wrongly say our 07 copied an abstract (PS3). The sharper (log log k)^1 version is derivable from Raghavan Thm 1.4 (derived, conditional).
   - GR15 over-reads Raghavan's Thm 1.5 (PS5).
   - GR17 drops a log ("log log w/log log k ∈ [2, 6+o(1)]").
   - GR48 states the Kelley–Meka rule as θ > 0; it should exclude θ < 1/12.
6. **Process and privacy:**
   - SECURITY.md says "no personal data". The repo publishes the owner's legal name and handle, local profile paths, city, country and ORCID (in `seats/neon-report.md`) and business status (FINDINGS X20); the handle also appears inside FINDINGS X09/X20/GR33.
   - Mandated seat reports for Astra, Fable and GLM do not exist.
   - Ids collide (C01..C08 in two tables).
   - `lab/dedupe.py` credits Grok rows to GLM.
   - The Grok files carry UTC times written as local times.

## 4. Suspected errors re-checked (confirm or withdraw; which side withdrew)

| Inventory flag | Outcome | Evidence |
|---|---|---|
| E1 redundant 6/19 runs | confirmed, and stronger: published to D=17 | K1; V56 |
| E2 D1+D2 logic | confirmed | sandwich (09) |
| E3 growth ×1.44 | confirmed | PS12 |
| E4 Salem–Spencer | confirmed | K4 |
| E5 random heuristic | confirmed; optimum 0.053 | K5; V_beliefs-games C12 |
| E6 R(3,k) | confirmed; the lower constant is 1/2, not 1/3 (our reader's figure corrected) | PS8 |
| E8 Hunter staircase | partly withdrawn by our side: Hunter v1 §5.2 sketches a (1−η)c_k gain | 03 L154 |
| E9 label inflation | confirmed | C3; PROVENANCE |
| E12 Π⁰₂ | confirmed | 08a |
| E14 stale 2.667 | confirmed | C5 |
| E16/E17 dedupe, 80 lenses | confirmed | MERGE_LOG; ZONES count |
| E20 grammar too weak | withdrawn by our side; the grammar is vacuous instead | glm-a XG1-G-087 |
| E25 Kakeya, DHJ, cap set, licence, S(K), Gowers, containers | all confirmed | PS7, PS9, PS10; 07; 05; 09; C21 |
| E26 Plan-mode Cards | confirmed; 405/185 is a challenge count, not papers | PS11; V_formal-ai |
| E27 poll sums to 18/17 | withdrawn by our side: 3 of the 8 chose c<1 | 08b L56–57 |
| E29 Cantor vs ternary | dissolved: an equivocation | K2 |
| V5 Kıral not AI-generated | withdrawn by our side: the manuscript says "AI-generated and AI-reviewed" | 21 L55, L168 |
| §2.12 "MERGE_LOG.md does not exist" | stale: created 01:14 PT by the Grok merge | MERGE_LOG |
| Yi–Gill–Bu "unusually high id" | the paper exists | PS4 |

## 5. Unresolved disagreements

- **β_3 = 8/27 on D=19..26:** three other-model implementations say exact; C16 keeps [8/27, 875/2774] until note 27 confirms (lower witness verified).
- **β_3([27]):** the upper bound moved from 517/1746 to 25/86 within an hour; unchecked by us.
- **"Unattackable":** Er97c p.51 rests on an unofficial scan; a licensed re-read is pending (23).
- **Behrend crossover:** Neon's N=27^11 versus note 24's family-specific values (C19); Neon's family is not reproduced.
- **Inside the model, unfixed:** MERGE_PROTOCOL's ten-versus-nine passes and its column order; per-row scoring versus Shapley credit; ROADMAP's "no peer review" versus the user's pass-10 requirement.
- **Unchecked new-to-us items:** Kravitz Cor. 5.3, the Yi–Gill–Bu reduction, the Grok DRUP certificates, the Maker–Breaker values, and Neon's Θ(√N) and SoS₂ Lean proofs.

## 6. Provenance and attribution

- **Authorship.** Every commit uses the owner's single account, so attribution rests on commit messages, ids and file names: GLM wrote the atlas tables and the S/B/D/M/C/X rows (classes later repaired by Astra); the Astra seat (GPT/Codex, inferred) the AS/ASPB rows, replays and formula audit; Neon 4 N01–N16 and `lab/dedupe.py`; a separate Opus lane (not us) FO01–FO30; the Grok seat, which is not in the user's list of co-workers, GR01–GR71 and CP01–CP17.
- **Correlated confirmations, not independent ones:**
  - CROSS_MODEL R1/R2 and FINDINGS X35 present our own C1 and C2 as cross-model confirmations.
  - Grok rows GR04, GR16, GR17, GR26, GR32, GR53 and GR60 cite our research notes (`rn/…`), which other agents pushed to the public repository.
  - The 8/27 implementations ran on the same shared machine.
  - Under 00 §(d), only primary sources, certificates and exact recomputation count. The rows above are tagged accordingly.
- **Outbound actions from the owner's accounts:** issue #8740, an erratum e-mail (FO30) and a GitHub Support request. Whether the owner approved them is not visible. Nothing in our outputs repeats personal data.
- **Seat-file timestamps.** `seats/grok*.md` showed modification times of 08:09 and 08:24 when read at 03:25 PST. These are UTC times recorded as local; the commit was at 00:25 PT.

## 7. The most important merge decisions

- **Adopted:**
  - The D1 ⇔ O-C1 equivalence (the D-flow is a reformulation, not independent evidence).
  - The checked Grok corrections (R(3,k), Kakeya, DHJ, vdW, cap-set base, Sanders, GR32/GR33).
  - Astra's sparse-difference instances that we recomputed, and the AS20 census.
  - The plateau mechanism.
  - The four targets.
  - The four-term census and the supersaturation data in the ranges we checked.
- **Not adopted:**
  - The "cleanest route" claim; "verified" on Raghavan; Salem–Spencer "two limits"; N^{-2/k} and 0.003; Π⁰₂.
  - The 2.667 target; the CC-BY-NC licence; ×1.44 growth; the dedupe "fixed point" as evidence.
  - The P10 patch as a faithful formalization; the category-theory framing; metaphor portals and zones.
  - GR16's sourcing.
- **Open:** note 27 (8/27); the 25/86 certificate; replays of Neon's Lean (saturation and SoS₂) and of FO11/FO25; Grok's DRUP certificates; Kravitz and Yi–Gill–Bu; maintainer response to #8740.
- **Our own dossier (gap rows XG2-G-193..198):**
  - 08b still says "deletion gives n^{-2/3}"; the V_beliefs-games C12 correction has not been merged back.
  - Kıral's record date needs its zone: 28 Nov 21:31 PT (29 Nov 05:31 UTC).
  - 07 should add the derived bound exp(O((log k)^6 log log k)).
  - C16's β_3([27]) bracket is superseded.
  - R(3,k), Kakeya, Kravitz and Yi–Gill–Bu are absent from our notes.
- **Ratio corollary.** On refereed bounds alone (exponent 1/12) the answer is j ≤ 4096. Note 23's "j ≤ 2048" uses the arXiv v1/v2 exponent 1/11 (K6).

## 8. Schema crosswalk and limitations

- **Schema mapping.** GLM id → `artifact`; class → `finding_class` (re-judged, not copied); label → `glm_label` (other roles' claims CSVs); evidence → `our_reference`/`evidence`.
- **Not done.** No Lean, Rust or C++ from other models was run and no toolchain was installed. Portal and zone verdicts are lens-level (metaphors are "unverifiable", not wrong). SOURCES.md, BOUND_ZOO.csv and the lab code belong to glm-a's sections.
- **Moving target.** The repository kept changing during this work (CP rows, ASPB rows, MERGE_LOG); counts are as of 03:26 PT.
