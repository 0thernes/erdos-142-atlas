AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cross-model mapper codex-astra), 2026-11-30 PT.

# XM · Codex / Astra 6.2: cross-model map digest

This digest covers four files in this folder, which carry no banner of their own: `XCA_map.csv` (310 rows), `XCA_gaps.csv` (89), `XCA_conflicts.csv` (24) and `XCA_nulls.csv` (14). "X_codex" means our first-workflow inventory `research_notes/Erdős 142 Opus research dossier/X_codex_astra_top_level.md`, with its row IDs (E, F, S, R, C, K, D, H, Q, X, G). Note numbers (01–24, C1, C2, 90, 91) and ledger rows (V_*) refer to files in the same notes folder.

## Scope and method

- **Inputs.** All 283 claim rows of X_codex (the top-level Codex packet: `ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, the code, data, figure, PDF and zip, and `erdos142-codex-computation/`), plus 27 rows for the Astra 6.2 seat files `seats/astra-*.md`. X_codex never inventoried those seat files, and four of them changed or appeared after both inventories. Originals were read read-only; no model's code was run.
- **Verdict policy.** `agree`: our notes or ledgers, or a check made today, support the claim as stated. `partly`: right in substance but needing a status, version or scope qualifier. `new-to-us`: absent from our dossier, with only our reader's re-trace or today's check behind it. `unverifiable`: privacy, policy or access stops us. No row needed `disagree`. We found no outright mathematical error in the Codex corpus, so no row is `error-in-model`. The errors found sit in other teams' registers and in our own inventory (see below).
- **Tally.** 262 agree, 16 partly, 27 new-to-us, 5 unverifiable. Merge log: 297 adopted (many with a stated rewording), 13 open, each naming the check that would settle it. Seven dedup_keys occur twice, because the same claim appears in two of the model's files. Those rows are kept and share a key.

## What the model contributes that our dossier lacked (adopted)

1. **Exact finite-range certificates.** The model certifies 24 bounded-difference densities with integer potentials. It also gives the period-177 optimizer at D = 12, which is missing from Raff–Zeilberger's 2024 output and from Raff's thesis (checked today: the thesis says witnesses are given "for all values except D = 12"), and it proves that optimizer unique. C2 and V re-verified all of this by three independent methods. 6/19 is exact for 13 ≤ D ≤ 18, and the 8/27 lower witness works for D ≤ 26.
2. **The price-of-commitment experiment.** In 9 of 50 cases no optimal left half extends to a global optimum, and both two-template tests fail. The mechanism is the ternary saturation lemma.
3. **The constraint-core lattice** (54/202, with 13 minimal and 19 maximal families). It is a concrete warning that one number can stand for different constraint sets, and so it supplies a dedupe rule. We adopted it.
4. **The bridge from β_k(D) to r_k.** The window theorem is new for β_k(D), although its engine is the averaged BLS 2016 Lemma 3.2 / MOR Lemma 4.2 argument (note 22 Q4). Also new: extremizer equidistribution on typical dyadic scales (our reader's re-trace only), the slow-variation equivalence, the initial-plateau theorem (the first break comes at the least prime factor of k) and the alteration bound for sparse step families.
5. **Literature hygiene, all confirmed.** Raghavan's abstract says (log log N)^−1 while v3 Theorem 1.4 says (log log N)^−1/6; our older ledger guidance said the opposite and has been withdrawn (XCA-X-004). The aiXiv/arXiv 2611.03316 collision. The OpenAI Lean scope against the manuscript. The prior dossier's wrong arXiv ID. The Er80 off-by-one convention. The Szemerédi attribution of the ratio remark.
6. **Portals our notes lacked.** J. M. Pollard's 1974 theorem; Elsholtz–Ruzsa–Wurzinger and Schoen (2025) on sumsets of progression-free sets; Erdős's h(n;k,ℓ) question (Er80, confirmed today); and the H_{k,ℓ} observable.
7. **The Astra seat files.**
   - Prescribed-difference minimax densities: γ_3(2) = 4/7, γ_3(3) = 1/2 and γ_3(4) = 4/9; the prime-k pair formula; and the adversarial-game sandwich r_k(s)/(4s−2) ≤ γ_k(s) ≤ r_k(s)/s.
   - A **Lonely Runner portal** that none of our notes mentions (XCA-G-084).
   - Cutoff-27 bounds narrowed to [2/7, 25/86].
   - A cutoff-19 classification of 81 maximizing orbits and of the maximizing invariant measures.
   - Today's citation checks support A5: Yi–Gill–Bu arXiv:2610.40694v1 exists ("Four runners that are barely lonely", 28 Oct 2026), and so does Fan–Sun, EJC 33(1) P1.38. Our GLM-side reader had marked A5 "can't-tell".

## Where the model is wrong or overstated (evidence in the CSVs)

- **Status labels.** An unrefereed preprint is called "Raghavan's (May) theorem" (XCA-G-039, XCA-X-006). Results that depend on it are not tagged uniformly: the 65-separation, the deficit window and the step-family certificate size (XCA-G-040). Bloom–Sisask's 1/9 (single-version preprint, C2) and the LSS k ≥ 6 bound (arXiv only) appear without status (XCA-G-071, XCA-G-072).
- **Formal citation.** `142.lean` at `d0fda09` is cited without its known defects: the vacuity, the missing 3 ≤ k and the `variants.lower` inconsistency (XCA-G-045, C12).
- **Understatements.** The 8/27 witness holds for every D ≤ 26, not only D = 19. The prefix constant is optimal in 24 of 24 cases. Reduced fractions drop the quasi-period information (XCA-G-043, XCA-G-044).
- **One substantive caveat is incomplete.** "Nonperiodic maximizers can differ on zero-density sets" (E49, G05) understates the case. Maximizers can switch phase with breaks of density zero, so their disagreement with every periodic maximizer can have positive density. At cutoff 19 it is at least 7/27. I checked the two witness patterns exactly (see below). See XCA-G-069 and XCA-X-022.
- **Weaker than available.** The Φ/U countermodel satisfies only an approximate product inequality. Note 22's counter-model also satisfies the exact digit product (XCA-G-073).
- **Unverified identity.** "[name] asks…" (inferred name redacted 2026-11-30) names the person behind the forum account jleng01, which no one has verified (XCA-G-046).
- **Stale.** The β₃(19) interval [8/27, 875/2774] was overtaken by Neon 4's exact 8/27, reported at 00:05 PT (XCA-G-047, XCA-X-010). The 875/2774 argument itself was only ever read-checked (XCA-G-053).
- **Process.**
  - The model's verification is common-mode: generator and "independent" verifier come from the same author. C2 has since fixed this.
  - The packet cannot be rebuilt: no script makes the zip, and SHA256SUMS.txt was never opened.
  - The PDF's text layer loses all mathematics and the letters ő/Ő.
  - The scripts overwrite their shared outputs in place.
  - The notation α carries four meanings (XCA-X-005).
- **Astra seat files.**
  - A2 rests on Raghavan v3 without flagging it (XCA-G-079).
  - A reproduction snippet holds an absolute local path, which is now public (XCA-G-077).
  - The charter's `astra-report.md` and the hostile review of Fable are missing (XCA-G-078).
  - The 555tery provenance and the kernel replay are not independently reproduced (XCA-G-082, XCA-G-083).

## Errors in other teams' registers found while mapping

- **FINDINGS D01** says the Raff–Zeilberger table ended at D = 13. V56 and the Codex README say D ≤ 17 (XCA-G-065, XCA-X-009).
- **`lab/out/beta3.csv`** has a column labelled period that holds reduced denominators (XCA-G-066).
- **FINDINGS D11 and two commits** present known 6/19 values as new (XCA-G-064, XCA-X-023).
- **seats/PROVENANCE.md** attributes `ERDOS_142.md` to "Fable/Opus context" against the evidence (XCA-X-012).

## Corrections to our own side (which side withdrew)

- **The 1/9 tier.** X_codex called 1/9 "published" and the m ≥ 513 separation "unconditional" (E04, E20, R02, R18, X2). Both are wrong. The tiers are 65 (Raghavan v3, preprint), 513 (Bloom–Sisask, preprint) and 4097 (refereed). Our side withdrew (XCA-X-001, XCA-G-074).
- **The "May" dating.** X_codex called "May theorem" ambiguous dating. The cited Theorem 1.4 form first appears in v3 of 15 May 2026, so our side withdrew that part. The status complaint stands (XCA-X-002).
- **The paywall.** X_codex V10 reported the Ramanujan J. note as paywalled. It is open access (XCA-X-008).
- **The refereed threshold.** Note 23 gives j ≤ 2048. The V_extra-ratio ledger shows the refereed answer is j ≤ 4096, because the published ENT exposition states 1/12, so note 23 withdrew (XCA-X-003). This is the cross-cutting C17 check.
- **Older ledger guidance.** V_k3-upper's "never use (log log N)^−1/6" has been withdrawn in favour of note 21 Q4 (XCA-X-004).

## Unresolved disagreements and open checks

- **β₃(D) = 8/27 for 19 ≤ D ≤ 26.** This is another model's computer-assisted result, with three implementations. Workflow-2 note 27 checks it, but it was not on disk when I wrote this map (XCA-N-011). Status: moving target.
- **β₃(27) ∈ [2/7, 25/86].** This is Astra's certificate and has not been replayed (XCA-X-011; same as DL-X-001).
- **Source-dependent items.** These have no single answer: the refereed record versus the preprint record for k = 3 (XCA-X-019), LSS status by k (XCA-X-018), and whether the page "says open" (XCA-X-007).
- **Open merge rows.**
  - The user's prior status file. It needs a human read, because its URL carries the user's account name.
  - Astra's computer-assisted results: the 81 orbits, the 16/55 and 25/86 bounds, the AS20 census and the five-step census.
  - The 555tery kernel replay and its Cairn provenance.
  - The page number of Er80's h(n;k,ℓ).

## Provenance and attribution

- **Authorship.**
  - The top-level packet and `erdos142-codex-computation/` are attributed to the Codex lane by inference. Confidence is high for the folder and medium-high for the packet.
  - That the Codex lane is the later seat "Astra 6.2 (GPT)" is inferred with medium confidence. One new hint: `seats/astra-pair-formulas.md` records testing a source file whose SHA-256 is that of `erdos142-codex-computation/finite_range.py`.
  - Every commit carries the repository owner's account, so git cannot identify the model (XCA-G-057).
- **Name collisions.** Dahia's arXiv:2610.18859 credits "GPT 6 Astra", and 555tery credits "ChatGPT-6.2". Neither is evidence about the project seat (XCA-G-085).
- **Correlated checks.**
  - Astra's period ≤ 68 statement (B044) cites our own C2 checkpoint, which only decides a threshold. The independent route is V's MILP (V50) (XCA-G-080).
  - The window theorem, note 22's D2, C2's Prop G and the Pollard–Codex manuscript share one engine: they count as one argument, not four (C18).
  - Byte-identical copies in `mcode-lab/probe/` and `opus-dossier/lab/` are not extra evidence.
  - X_codex itself is a single reader's static check.

## Checks run today (2026-11-30 PT)

- **Primary sources (nulls file XCA-N-001 to XCA-N-009).**
  - The Er80 scan: h(n;k,ℓ).
  - Two secondary quotations of J. M. Pollard (1974); the paywalled journal page was not read.
  - The Springer page of Schoen (2025).
  - Raff's thesis: the missing D = 12 witness, and "8/19" in Fig. 2.7, which is a text-layer typo.
  - The AMS book page: Contemp. Math. 517, pp. 313–319.
  - `openai/math` `09-consequences.tex` at `3344da5`.
  - The Gasarch–Glenn–Kruskal PDF.
  - The arXiv record of Yi–Gill–Bu.
  - The EJC record of Fan–Sun.
- **A local read.** The GLM report's T2 and T3 rows (lines 36–37).
- **Exact recomputation.** I ran a 41-line standard-library script with `py -3.12 -I -B`; Python 3.12.10, script SHA-256 `1620f7598150f8564e359504a81960439b595a5f7d071f102696e1809bbccee1`. It is kept in the session scratchpad, not in the project. Results:
  - The ternary set P = {0,1,3,4,9,10,12,13} and Neon's witness Q = {5,7,8,10,14,19,25,26} mod 27 both avoid every step d ≤ 26 and fail at 27.
  - Q is not a rotation of P; the two sets share one point and their symmetric difference has 14 points, giving 14/54 = 7/27.
  - P mod 28 avoids every step d ≤ 27, so 2/7 is a valid lower bound at cutoff 27.
  - 56/177 − 6/19 = 2/3363; 6/19 − 1/(19·146) = 875/2774; 8/27 − 1/5238 = 517/1746; 25/86 − 2/7 = 3/602; 16/55 − 2/7 = 2/385; 55·(8/27) − 16 = 8/27; 3⁷/27 = 81.
  - The constants are 2.220039 (EHPS), 2.219010 (555tery, since 1750 < 1752), 2.666539 (EHPS base 2) and 2.828427 (O'Bryant's k = 4 coefficient).
  - The least m with 1/⌈log₂ m⌉ < a is 4097, 513 and 65 for a = 1/12, 1/9 and 1/6.
- **Tool failures.** The Parallel fetch hit its free-tier rate limit, and Tavily succeeded on the retry. I did not use Firecrawl. erdosproblems.com was not fetched, because its robots.txt disallows AI crawlers.

## Most important merge decisions

1. Adopt every Codex finite-range and half-extension number (D01–D24, H01–H50, Q01–Q05, and the lattice), citing C2 and V as the independent confirmations.
2. Adopt the β_k(D) bridge theorems as derived and unrefereed, crediting the BLS/MOR/Pollard–Codex lineage for the engine.
3. Re-label every Raghavan-dependent statement by source tier: refereed 1/12 and 4097, preprint 1/9 and 513, preprint 1/6 and 65.
4. Replace the Codex's "zero-density" uniqueness caveat with the invariant-measure statement.
5. Record β₃(19..26) = 8/27 as another model's result until note 27 rules.
6. Add the Lonely Runner and sumset portals to our notes.
7. Keep, as findings for their owners, the privacy items in the public repository (the user's account name, a full name in a seat file, local paths). They are not repeated here. They are the user's decision.

## Limitations

- **Coverage.**
  - X_codex is the only source for the corpus reads, and 27 rows rest on its re-trace alone. Those rows are `new-to-us`.
  - I did not re-run any model code, and I did not open the zip.
  - The Astra seat files keep changing. They were read between about 03:25 and 03:40 PT on 2026-11-30, when the latest of them was dated 01:23 PT.
- **Tagging.** The map has no claim_tag column, so the "documentary" deviation does not arise here. The banner and author line for the CSVs are carried by this digest.
