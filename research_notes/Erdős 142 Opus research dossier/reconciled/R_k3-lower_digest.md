AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, cluster reconciler k3-lower), 2026-11-30 PT.

# Cluster k3-lower: lower bounds and constructions for r_3(N), reconciled

## 0. Scope, inputs, outputs and conventions

**Scope.** Lower bounds and constructions for r_3(N): Salem–Spencer, Behrend, Moser, Elkin, Green–Wolf, O'Bryant, Hunter, EHPS, 555tery, Strjker, construction walls, crossovers, and F_p^n / Z_m^n blocks. Upper bounds appear only as context.

**Inputs read in full:** `03_k3_lower_bounds_constructions.md` (515 lines), `24_construction_frontier_compute.md` (455 lines), `V_k3-lower.md` (25 rows: 15 confirmed, 8 corrected, 1 refuted, 1 unverified) and `V_extra-construction-frontier-compute.md` (25 rows: 20 confirmed, 3 corrected, 2 unverified). I read `00` §0 and §(a) in full, and `90` and `91` by keyword (90 §0, §2, §4 A–H, §5, §6, §7, R4; 91 §0, SP-08/10/12/15/18–23/28/31/36/37/40/46/54/55, T- and DE-lists). C5 names 555tery and Strjker, so I also read note 21 Q0–Q1 and `V_extra-frontier-scan-2026.md` rows C01–C25 and S01–S29. I read the other models' `FINDINGS.tsv` and `BOUND_ZOO.csv` read-only, for their IDs only.

**Outputs** (this folder; the CSVs carry no banner, so this digest holds their banner and author line):

| File | Rows |
|---|---|
| `LO_claims.csv` | 153 (79 confirmed, 33 corrected, 3 refuted, 8 unverified, 30 not-checked) |
| `LO_gaps.csv` | 121 (79 open, 37 fixed, 5 accepted) |
| `LO_conflicts.csv` | 67 (47 resolved, 10 source-dependent, 3 equivocation, 5 open, 2 moving-target) |
| `LO_nulls.csv` | 22 |

**Conventions.**
- C is the natural-log constant in r_3(N) ≥ N·exp(−(C+o(1))√ln N), and C₂ = C/√ln 2 is the base-2 constant. A block of per-coordinate efficiency e gives C = 2√(2 ln(1/e)).
- Source dates are as printed by the source (arXiv dates are UTC). Fetch dates are PT.
- **Deviation from 00 §(a):** the claim tag `documentary` (a claim about what a source says, or about the state of a page) is added to the five tags of 00.
- How `glm_label` was assigned:
  - refereed and confirmed → verified;
  - preprints, including EHPS (accepted but not yet published) → reported, matching GLM's own B008/B009 rows;
  - dossier derivations → derived;
  - our computations → computer-assisted;
  - the Lean result checked by third parties → proof-checked.
- Evidence order: a primary source read today, then an exact recomputation, then a ledger, then note 24 over note 03, then other models' files (leads only).

## 1. The corrected picture

### 1.1 The leading constant (smaller C is better)

| Construction | C (natural) | C₂ (base 2) | Status (2026-11-30) | Tag | Source |
|---|---|---|---|---|---|
| Behrend 1946 | 2.354820 | 2.828427 | refereed | paper proof | PNAS 32 (1946) 331 |
| Elkin 2011; Green–Wolf 2010; O'Bryant 2011 | same | same | refereed; they improve only the lower-order factor, (log N)^{+1/4} against Behrend's (log N)^{−1/4} | paper proof | arXiv:0801.4310; 0810.0732; doi:10.37236/546 |
| Hunter, 29 Jan 2024 (first break of Behrend) | 2.25256 | 2.705605 | preprint, superseded | paper proof | arXiv:2401.16106v1 |
| **EHPS, 18 Jun 2024** | **2.220039** | **2.666539** | accepted: "Duke Math. J., to appear" per Sauermann's page; arXiv v1 only; no DOI | paper proof | arXiv:2406.12290v1 |
| Strjker, 29 Nov 2026 (4-D block) | 2.219927 | 2.666404 | Zenodo software record; exact verifier never run outside; AI-assisted | paper proof (unverified) | Zenodo 24664164 |
| 555tery (commit dated 27 Nov 2026) | 2.219010 | 2.665303 | Lean in its own repository; one local replay by another model; not replayed here; unrefereed | kernel-checked (third party) | GitHub 555tery @ b5741cbf |

- **Refereed record:** EHPS. **Claimed record:** 555tery. Strjker would not beat 555tery even if both are correct.
- At this density scale the gains are invisible. Strjker's ΔC = 0.0001125 gives a factor of 2 only near N ≈ 10^{1.65×10⁷}, and 555tery's ΔC = 0.0010292 only near N ≈ 10^{1.97×10⁵}.
- Nothing excludes C = 0, so r_3(N) = N·exp(−o(√log N)) is still possible. C is known only to lie in [0, 2.220039], or in [0, 2.219010] if 555tery holds [derived].
- "1.848" (from a CLP source) is a normalisation typo: 2.6665 × ln 2 [refuted, 90 C-05]. Green's printed "≈ 2.218" is a slip for 2.220039.

### 1.2 Lower-order and explicit forms
- Behrend's refined factor (log₂N)^{−1/4} is attributed to him by EHPS, Elkin and Green–Wolf. Whether his 1946 paper contains it is unverified.
- O'Bryant: r_3(N) > N(√360/(eπ^{3/2}) − ε)(2 log₂N)^{1/4}·4^{−√(2 log₂N)}, with constant 1.253522. His "improves for all k ≠ 4" sentence is in the EJC abstract only.
- EHPS explicit forms: N·2^{−2√(log₂(24/7)·log₂N)}/(10⁹(log₂N)^{3/2}) via the Green–Wolf map, or /(10¹⁴(log₂N)³(log₂log₂N)³) via CRT. Neither was optimised.
- Corrected closed-form crossovers (V23), with L = log₂N:
  - Each formula overtakes the base-3 set N^{log₃2} at: O'Bryant L = 47.47; Behrend's bare main term 58.73; EHPS's bare main term 52.20; EHPS explicit 219.72.
  - EHPS explicit overtakes O'Bryant explicit only at L = 1.3908×10⁵, i.e. N ≈ 10^{41,866}.

### 1.3 Blocks, F_p^n and Z_m^n

| Object | Best known lower bound | Status | Source |
|---|---|---|---|
| Z_m^n before 2024 | ((m+1)/2)^{n−o(n)} for odd m; ((m+2)/2)^{n−o(n)} for even m | refereed | EHPS §1; Elsholtz–Pach Thm 3.11 |
| F_p^n, large p | (cp)^n for any c < √(7/24) = 0.5400617 (EHPS Thm 1.2); Strjker claims c < 0.540095 | accepted / claimed | arXiv:2406.12290v1 |
| F_p^n ceiling | Ellenberg–Gijswijt c_p → J_∞ = 0.8414343723 (J_p decreases on all 14 primes computed; not proved for all p) | refereed; numerical | 24 Q2; V_extra-construction V04 |
| F_3^n (cap sets) | FunSearch 2.2202 (Nature 2024) → X-evolve 2.2203 → Lu 2.2292 (arXiv 23 Nov 2026) → LaVerdi 2.2296 (GitHub, AI-assisted, unposted). Naslund's 2.2208 is unlocated | **moving target** | V_k3-lower V10; C21 |
| F_5^n | (35^{1/3})^{n−o(n)} ≈ 3.271^n, credited to Elsholtz, Proske, Pollak, Lipnik and Siebenhofer (all five) | thesis chapter | V06; V10 |
| F_7^n, Z_8^n, Z_9^n | 4.3589^n, 5.1962^n, 5.3852^n, from blocks of size 19, 27 and 29 (two separate peel-verifier programs; earlier published bases 4, 5, 5) | numerical; **novelty unverified** | 24 headline 5; V08 |
| Z_m1×⋯×Z_mn | (7/24)^{n/2}/(10⁶m²n³)·∏m_i (EHPS Thm 1.3) | accepted | arXiv:2406.12290v1 |
| Z_N, every N | r_3(Z_N) ≥ r_3(⌈N/2⌉), so Z_N inherits the integer bound (not true of all abelian groups) | derived | 03 L429 |

Conventions differ: EHPS's 3-APs have distinct points, while Hunter's and 555tery's require every solution of 2y = x + z to be trivial. The two definitions differ in groups with 2-torsion. EPS's 7/24 set (Def. 3.4) and EHPS's (Def. 4.1) are different sets of equal area.

### 1.4 Walls, the limits on constructions

| Wall | Statement | Status |
|---|---|---|
| Half-range | No-wrap adaptations stay at or below ((p+1)/2)^n (or ((m+2)/2)^n for even m) | broken by EHPS's folded potential |
| Hunter §5.1 (Jan 2024) | A fixed block cannot exceed the EG efficiency; barrier η < √log₂(1/(1−c)) | heuristic [documentary] |
| W1 (note 24) | Every admissible block has μ(T) ≤ 1/2, so 1-D blocks give exactly Behrend | derived; confirmed (V11) |
| W2 (note 24) | μ(T) ≤ D_d(m). D₂(5) = 10, by exhaustive search (35,200 reducible 10-subsets; no reducible 11-subset), so every 2-D block has area ≤ 2/5 and C ≥ 1.9145 | exhaustive; reproduced (V11) |
| 3-D | μ ≤ 1/3 (the cap number of F₃³), so C ≥ 1.7116 | derived; confirmed |
| W3 (note 24) | Efficiency μ(T)^{1/d} ≤ J_∞ = 0.841434 for every fixed admissible block | **rigorous** (V_extra-construction overclaim 1) |
| Slice-class constant | C ≥ 1.175235 (C₂ ≥ 1.411601) | **heuristic**: needs a CLT slice-measure estimate (corrected from 24's [PROVEN]) |
| W4 | θ ≥ 2 is forced for blocks with interior, and θ = 2 is optimal | derived; not ledger-checked |

- The best 2-D area lies in **[7/24, 2/5]**. 555tery's pinned file proves a 2-D block whose rational area comparison gives 47/160 > 7/24 and whose finite density is ≥ 73/250 in Z_p² for p ≥ 2,400,000. Its efficiency is 0.540370. Both numbers sit inside 24's window and below J_∞, so they are consistent with the walls. I read the statement but did not kernel-check it.
- **What escapes the walls:**
  - EPS §4's relaxed reducibility;
  - selections that are not slices (Elkin-type pruning; Salem–Spencer multi-potential classes);
  - blocks that vary with n and are not products;
  - carry-using mechanisms.

  A method wall has already been broken elsewhere: Krachun 2026 passed Ruzsa's 3/4 limit for square differences (abstract only).
- Green–Sawhney §9 limits density increment for square differences at X·exp(−c(log X)^{3/4}). It is a barrier for that setting only, not a 3-AP theorem (C6).
- The torus-slice wall I-07 is a **rediscovery** of Hunter's barrier. The rigorous d-dimensional cap, W1, W2 and the F_7/Z_8/Z_9 blocks are plausibly new [UNVERIFIED novelty].

### 1.5 Crossovers at feasible N (C-09, resolved as family-dependent)

| Family | First N at which it beats the base-3 set | Status |
|---|---|---|
| Corner sphere (C1 family) | 174,104,654,246,676 | transition confirmed (V21); bottom window only |
| GGK odd centred SPHERE | between 10⁹ and 10¹⁰ | reproduced |
| GGK *valid* two-level union | in (10⁸, 10⁹]; 573,888 > 524,288 at 10⁹ | confirmed (V19) |
| 03 full-digit spheres | centred: 10¹³–10¹⁴; corner: 10¹⁶–10¹⁷ | confirmed (V24) |
| Valid two-level union (24) | 333,544,192 | not re-run |
| **Even-m centred sphere** (m = 4, base 7, Σ(2a−3)² = 30) | **51,219** (any translate; corrected from 52,406) | **re-checked today** |
| Hybrid | first win 52,831; permanent from 226,710,457 | not re-run |
| Best-m centred sphere | wins at every N in (249,794,167, 10¹⁸] | windows limited |
| EHPS-type **[Finalize pass 2026-11-30 PT (QA-A-04): this row compares EHPS-type blocks against Behrend's torus construction, not against the base-3 set]** | only beyond ~10^5416, or ~10^274 with a near-minimal potential | heuristic, not recomputed (numerical_approximation, local-CLT heuristic; E142-C-0723, unverified); against the base-3 set, EHPS's explicit lower-bound formula wins only from L = log₂N = 219.72 (N ≈ 10^66.1; E142-C-0716) |

No crossover exists independently of the family. The base-3 set is itself the m = 2 centred Behrend sphere, so "first win" means the first N where the best m moves off 2.

### 1.6 GGK Survey II (arXiv:2501.01634, still v1 only)
- **Theorem 4.18 as stated is false.** It puts the no-zero condition on the outer level s+1. Counterexample: 4, 5, 6 in base 5. The proof and p. 42 put it on the inner level, which is valid.
- The tables:
  - Tables 7 and 8 (SPHERE-NZ/SP) equal the invalid sets at 15 of 16 sizes up to 10¹⁸;
  - Table 6 uses the valid version;
  - explicit 3-APs in the tabulated sets: (−4915, −4914, −4913) and (−35504, −35503, −35502);
  - there are misprints as well (Table 7's 1.15e10 should be 1.55e10).
- GGK's "sphere best from 10⁹" survives with the valid version, but it is far too pessimistic.

### 1.7 4-AP against 3-AP at feasible N
- Adjacent-level centred unions are 4-AP-free but not 3-AP-free. At 10¹⁰ they are within 0.06% of the best 3-AP sphere.
- The product construction over r_4(107) = 48 has exponent 0.72206.
- 4-AP-specific families win only at some N: 3.09× at 10⁷ and 2.54× at 10¹⁴. They do not win at 10⁴, 10⁹, 10¹⁶ or 10¹⁸, so 24's "at every N" is corrected.
- Asymptotically, the best published r_4 lower bound is the inherited r_3 bound. Constructions give no evidence on r_3/r_4 → 0.

### 1.8 Upper-bound context used here
- Kelley–Meka 1/12 is the refereed record (FOCS 2023). Their Theorem 1.1 states only β > 0; the 1/12 comes from their counting lemma.
- Bloom–Sisask 1/9 is **arXiv-only** (C2).
- Raghavan's v3 Theorem 1.4 has N·exp(−c(log N/log log N)^{1/6}). All three abstracts state the weaker (log log N)^{−1} form (C3).
- Window for the exponent:
  - refereed only: **[1/12, 1/2]**;
  - conditional on Raghavan v3: [1/6 − o(1), 1/2].
- OpenAI family 159 cites only Behrend on the lower-bound side.

## 2. Corrections (note claim → corrected claim → source)

| Note claim | Corrected | Source |
|---|---|---|
| Hunter Prop. 1.2: ≫ D·N·2^{−D}N^{−2/D} | ≫ √D·N·2^{−D}N^{−2/D} | V_k3-lower V3 |
| Green "allows any c > 2√(2 log 2)" [PROVEN] | Green printed "<", a sign typo in the source; quote with [sic] | V13; re-checked |
| EHPS venue unverified / "still arXiv-only" | "Duke Math. J., to appear" per author page; no DOI | V9; re-checked |
| Peluse "BAMS 2025" | Bull. AMS 63(4) (2026) 531–557, doi:10.1090/bull/1883 | 21 D9; re-checked |
| EHPS → RS / triangle-removal records | refuted: corners were already better (1.822, then 1.288) | V19; 90 C-24 |
| Kalai's "c > 0.54" overstates EHPS | Kalai is right (√(7/24) = 0.5400617) | V14 |
| Triangle removal "different normalisation must be in use" | Hunter's printed decimals are wrong: C_new = 1/(4 log₂(4/3)) = 0.6024 | V18 |
| F₃ 2.2202 and F₅ credit presented as current | moving target (2.2292, 2.2296); F₅ credit has five authors | V10; V06 |
| Closed-form crossovers 47.7 / 52.7 / 220.8 / 10^{41,957} | 47.47 / 52.20 / 219.72 / 10^{41,866} | V23 |
| "3.5√2 vs 4.2" and "Duke" were AI errors | printed in GGK / on author pages; only "c = 7/24" was an AI error | V20; V_k3-lower overclaims |
| "All finite abelian groups, Z_N included" | false for bounded-exponent groups; the cyclic case holds by embedding | V_k3-lower overclaims |
| Fox–Hunter "continues" the w(3,k) line | a different problem, w(k;3); Cao 2026 proves w(3,k) ≥ k^{Ω(log k)} | V22 |
| β = 1/9 "refereed"; window [1/9, 1/2] | 1/9 is arXiv-only; refereed window [1/12, 1/2] | C2; 90 C-04 |
| Raghavan (log log N)^{−1} | that is the abstract form; v3 Thm 1.4 has −1/6 | C3 |
| r_3 known exactly only for N ≤ 186 | exact to 211 (OEIS b-file); r_3(212) ∈ {43, 44} | C14 |
| First win at 52,406 ("certified") | 51,219 with arbitrary translates | V20; recomputed today |
| GGK tables "partly" invalid; residue unexplained | 15 of 16 sizes invalid; the residue came from a narrow search over d | V16 |
| 4-AP families win "at every feasible N" | only at some N | V_extra-construction overclaim 4 |
| The wall is a theorem; C ≥ 1.1752 [PROVEN] | efficiency cap proven; constant cap heuristic | V_extra-construction overclaim 1 |
| "Every 2-D block has area in [7/24, 2/5]" | the *best* 2-D block lies in that window | overclaim 2 |
| "EHPS potential ~10⁴ times too wide" | 3.7–4.8×10³ on the exact grid (depends on the grid convention) | V12 |
| EHPS constant "unimproved as of 2026-11-29"; "no improved block found" | unrefereed 555tery (2.219010) and Strjker (2.219927) claims existed outside arXiv | C5; note 21 |

## 3. Spot checks performed today (2026-11-30 PT)
1. **EHPS status.** The arXiv abs page shows v1 only (18 Jun 2024), "replaces arXiv:2401.12802 and arXiv:2401.16106", and no journal-ref. Sauermann's page reads "Duke Mathematical Journal, to appear". A Crossref bibliographic query found no journal record. Hunter's arXiv history v1–v3 is confirmed.
2. **555tery and Strjker.**
   - 555tery: the raw `Geometry.lean` at b5741cbf (SHA-256 35af684c…) contains `erdos142_cairn_target`, `erdos142_leading_constant_improvement`, `finite_block_density` (73p² ≤ 250·card for p ≥ 2,400,000) and `rational_area_comparison` (47/160 > 7/24). It has no sorry, axiom, admit or native_decide token. I did not build it.
   - Strjker: the Zenodo API shows the exact μ(T′) fraction, ρ = 0.54009545, C₂ 2.666539 → 2.666404, and creation on 29 Nov 2026 at 22:00 UTC. I recomputed μ > 49/576 exactly.
3. **Peluse.** Crossref doi:10.1090/bull/1883 gives Bull. AMS 63(4) 531–557, published online 12 Aug 2026.
4. **Green JLMS.** In the open-access PDF, p. 3 prints "any c < 2√2 log 2 ≈ 2.355" and "≈ 2.218", and contains "might have speculated that this represents the truth". The PDF records received 28 Nov 2025 and accepted 9 Jan 2026.
5. **GGK.** arXiv shows v1 only. The PDF's Theorem 4.18 statement, proof, p. 42 restatement and §4.5.4 wording are as described in §1.6.
6. **First win of 51,219** (exact recomputation, pure Python integers, about 9 s):
   - the m = 4 shell has 1,280 points and is 3-AP-free;
   - its shortest window holding 1,025 points has length 51,219;
   - any 1,025 base-3 points need a window of length 59,050;
   - no single centred shell with m = 3–12 wins earlier.

## 4. Falsifiers for the headline claims
- **EHPS's C = 2.220039:** a gap in Prop. 2.2's block inequality or in the transfer (Prop. 3.1 or the Green–Wolf map). Watch the Duke referee version and any erratum.
- **555tery's C = 2.219010:** an independent replay at b5741cbf that fails, prints an axiom beyond propext, Classical.choice and Quot.sound, or reveals a fidelity gap in the `rothNumberNat` ↔ `addRothNumber (Icc 1 N)` bridge. Run it in a sandbox with a different model family or a human.
- **Strjker's 4-D block:** a cell triple violating the strong block condition, or an overlap error in the exact volume. Re-implement the check from the certificate format; do not run the author's code.
- **2-D wall 2/5:** a non-mid-point-reducible 11-subset of Z₅². The search is exhaustive and was reproduced, so only a code error could change it.
- **Efficiency cap J_∞:** a bounded-potential admissible block with μ^{1/d} > 0.841434 would contradict Ellenberg–Gijswijt through EPS Prop. 2.4.
- **First win 51,219:** 1,025 base-3 points in a window of length 51,219, or a 3-AP in the shell. Both were checked today.
- **GGK Thm 4.18 false:** 4, 5, 6 failing to lie in A_{1,1,2} ∪ A_{1,2,2,C}. They do lie in it.

## 5. Weird, opposite and distorted angles (kept)
- **[PROVEN, elementary]**
  - The base-3 set **is** a Behrend sphere (m = 2, centred). Salem–Spencer sets lie on one Behrend sphere, so the classical "rivals" are nested.
  - The 78-year barrier was a **chosen** restriction (half-range digits to avoid wrap-around); EHPS won by allowing wrap-around.
- **[PROVEN-comp] An asymptotic champion that wins at N ≈ 5×10⁴.** Behrend-type sets, long called useless below 10¹⁴, beat base-3 from 51,219.
- **[documentary] Published data built on non-3-AP-free sets.** The cause is GGK's one-word level swap between theorem and proof.
- **[HEURISTIC] Invisible improvements.**
  - EHPS's gain over Behrend's main term is about 3× at N ≈ 10³⁰.
  - EHPS's explicit bound passes O'Bryant's only near 10^{41,866}, and EHPS as written passes Behrend's torus construction only near 10^5416.
  - 555tery and Strjker matter only beyond 10^{10^5}.
- **[HEURISTIC] Uncanny-valley constants.** GGK's empirical c ≈ 2.54 at computable N beats both 2.83 and 2.667; finite data look like improvements that are not asymptotic.
- **[PROVEN-comp] The rigorous ceiling on a continuum object comes from a 25-element group:** D₂(5) = 10, so 2-D area ≤ 2/5.
- **[HEURISTIC] Opposite sides, same architecture.** Green–Sawhney's obstruction and EHPS's construction are both CRT products of low-dimensional periodic blocks.
- **[SPECULATION]**
  - Strjker's 4-D block beating EHPS's 2-D block squared echoes Hametner–Tyrrell (fixed products are never optimal). The EHPS-type constant may be a supremum that is never attained.
  - "The recurring 73" (Strjker's 73/288 fibre and 555tery's 73/250) may be coincidence.
- **[SPECULATION] A super-Behrend set must leave the fixed-block slice class.** 24 stated this as fact.
- **[documentary] Testimony that failed.** Green "might have speculated" that Behrend's constant was the truth, and Green–Wolf doubted modified Behrend examples for w(3,k). Both were overturned.
- **[HEURISTIC] AI-distortion lesson, corrected.** AI summaries mostly *propagate* source typos (GGK, Hunter, pdftotext's dropped √); they rarely invent them.
- **[HEURISTIC] The finite-field model worked backwards.** It failed as a testbed for upper bounds in Z but produced the integer lower-bound record.
- **[derived] c could be 0, and r_3 and r_4 are indistinguishable from below:** the best r_4 construction is a 3-AP-free set.

## 6. Conflicts summary
- **Counts:** 67 conflict rows: 47 resolved, 10 source-dependent, 3 equivocation, 2 moving-target and 5 open.
- **Open:**
  1. Provenance of Behrend's (log N)^{−1/4} factor (his paper was not read).
  2. Whether the torus-slice wall is a theorem: the efficiency cap is proven, the constant cap is heuristic.
  3. Whether an improved 2-D or 4-D block is known: 555tery and Strjker claim one, unreplayed.
  4. How to treat 555tery's constant, which other models' files call "proof-checked" while this workflow has not replayed it (a policy question for the user).
  5. The JLLOS exponent Hunter cites (1/1200 at "Cor. 1.7") against C11 (1/600 for [N]²).
- **Moving targets:** the k = 3 lower-constant record, and the cap-set lower bound.
- **Source-dependent:** the crossover N, the "best bound" at a given N, Elkin's dates, the exponent window, the scope of Hunter's (1−η)c_k claim, the B015 and B20 rows in GLM's files, and the author spelling Strjker/Strijker.

## 7. Gaps by class
- **Counts:** gap 57, error 24, issue 15, hole 11, blindspot 5, concern 4, problem 2, dilemma 2, conflict 1, bug 0.
- **Status:** 79 open, 37 fixed (closed here with fix and date; the notes were not edited), 5 accepted.

**The ten most important (open):**
1. **[hole] 555tery's Lean not independently replayed.** Statement fidelity is not audited; the repository's own index says "no independent kernel replay".
2. **[hole] Strjker's verifier never run outside.**
3. **[gap] Optimal block unknown.** The 2-D window is [7/24, 2/5]; the cell-based continuum LP was not run (SP-18).
4. **[issue] The wall's constant cap is heuristic.** A slice-measure proof is needed (SP-19).
5. **[hole] Relaxed reducibility (EPS §4) is outside every wall.**
6. **[hole] Thresholds certified only for bottom and symmetric windows.** These are 52,831; 226,710,457; 249,794,167; 333,544,192 and 174,104,654,246,676 (SP-15).
7. **[blindspot] Frontier searches missed GitHub and Zenodo,** where every 2026 lower-constant claim lives.
8. **[gap] Hunter's (1−η)c_k is unproven** and his announced paper is absent (SP-21).
9. **[gap] The Salem–Spencer, Behrend and Moser originals were never read,** and Moser rests on OCR.
10. **[dilemma] Which constant to call "the record",** and whether to notify GGK's authors. Both are the user's call.

## 8. Cross-links to other clusters
- **k3-upper:** Kelley–Meka, Bloom–Sisask, Raghavan and Kıral forms (C1–C4); the 3-AP analogue of Green–Sawhney §9 (SP-38).
- **frontier and venues:** EHPS (Duke), Peluse (Bull. AMS 2026), 555tery, Strjker, cap-set records (note 21).
- **k≥4 and the ratio question:**
  - r_4 inherits the r_3 bound, and the Rankin exponent is 1/⌈log₂k⌉;
  - Hunter's (1−η)c_k (SP-21), and 4-AP constructions (SP-22, SP-55);
  - C17 attribution: the ratio remark is Szemerédi's, recorded by Erdős.
- **exact values:** r_3 exact to 211; GGK's 186; Wroblewski's bounds lack witnesses; the first failure of the Szekeres conjecture (SP-10).
- **analogues / finite fields:** cap sets, F₅, the diagonal model and the (p, n) regime (SP-08, SP-36, SP-37).
- **formal and AI:**
  - 555tery's Lean is the only formal EHPS-type construction seen;
  - OpenAI 159 cites only Behrend;
  - correlated AI-assisted verification (90 F5).
- **process:**
  - stale caches and crawler policy (90 G1, F3);
  - code that lives only in an ephemeral scratchpad;
  - internal absolute paths in note 24 and its ledger (90 G2).

## 9. What nobody checked
- **Primary texts never read:**
  - the 1942 and 1946 PNAS papers, and Erdős–Turán 1936;
  - a clean copy of Moser 1953;
  - the published texts of O'Bryant (EJC) and Peluse (Bull. AMS);
  - full texts of the 24–28 works citing EHPS.
- **Unlocated:** Naslund's manuscript.
- **Never replayed:** the Lu and LaVerdi certificates; 555tery's kernel; Strjker's verifier.
- **Not proved:**
  - J_p monotonicity in p;
  - W4 for blocks without interior;
  - the slice-measure bound behind C ≥ 1.1752.
- **Single-implementation results:** the capped MILPs for D₂(4) and D₂(6); the open values D₂(7), D₂(8), D₂(9), D₃(4) and D₃(5).
- **Not re-run:**
  - the 10^5416 and 10^274 estimates;
  - the GGK-type thresholds other than 51,219, with translates;
  - the 10¹⁸ decade value and the sign-change counts.
- **Never surveyed:**
  - novelty of W1, W2, W3, the F_7/Z_8/Z_9 bounds and the even-m parity trick;
  - literature on [N]^d;
  - Z_p beyond r_3(⌈p/2⌉);
  - 2-torsion conventions across cited group results;
  - which statement JLLOS "Cor. 1.7" is;
  - the Andrews and Bárány–Larman lattice-point theorems;
  - arXiv 2609.26619 and 2608.17365.
- **Not done:** contacting a human specialist (pass P10).

*Tooling for this pass:*
- What I used: curl on public pages (arXiv, Crossref, Zenodo API, GitHub raw, the Bonn page, the ORA PDF); pdftotext for the GGK and Green PDFs; Python 3.12 for exact arithmetic.
- What I did not do: run third-party code, build Lean, fetch erdosproblems.com (robots.txt), or edit any file outside this folder.
