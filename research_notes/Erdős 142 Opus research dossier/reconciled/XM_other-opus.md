AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, other-opus mapper "XOO"), 2026-11-30 PT.

# XM · Merge memo: the other Claude Opus lane (`opus-dossier/`)

**Scope.** I mapped the other Opus lane's corpus against our dossier: `opus-dossier/` (DOSSIER.md, DOSSIER_ROUND2.md, DOSSIER_ROUND3.md, round2/SOURCE_AUDIT.md, the Lean files, the three labs and their data). I worked from our inventory [X_other_opus_dossier.md](../X_other_opus_dossier.md), which has 311 claim rows, and checked details in the originals read-only. I ran none of their code and edited none of their files. The CSV companions are below. Their README lines are the banner and author line of this memo.

| File | Rows | Content |
|---|---:|---|
| [XOO_map.csv](XOO_map.csv) | 313 | 311 inventory claims plus 2 added after the snapshot (G77, G78). For each: a dedup key, our verdict, evidence and a merge decision |
| [XOO_gaps.csv](XOO_gaps.csv) | 157 | 105 copied from the model (G01–G78, F10, the 21 SOURCE_AUDIT R2-* rows, and "owed" or "could not verify" items) plus 52 of our findings |
| [XOO_conflicts.csv](XOO_conflicts.csv) | 30 | 25 resolved, 3 source-dependent, 2 moving-target |
| [XOO_nulls.csv](XOO_nulls.csv) | 20 | Searches that returned nothing, and what that implies |

**Verdicts on the 313 claims.**

| Verdict | Count |
|---|---:|
| agree | 231 |
| partly | 48 |
| error-in-model | 10 |
| new-to-us | 8 |
| unverifiable | 16 |

Rows that carry a finding class: 17 error, 16 issue, 7 concern, 3 hole.

**Checks run today (2026-11-30 PT).** Evidence IDs in the CSVs:

- **XOO-P1**: formal-conjectures issue #8740, via the GitHub API.
- **XOO-P2**: issues #379, #4922, #5628, #7590, #7977 and #8176, plus a `compare` of b33be91 against upstream `main`.
- **XOO-P3**: the Zenodo API record 24643030, the file's MD5, and Remark 4.7 read in the lane's capture, whose MD5 equals Zenodo's.
- **XOO-P4**: MOR arXiv:2607.17746v1 (HTML).
- **XOO-P5**: Raghavan arXiv:2603.27045v3 (HTML).
- **XOO-P6**: LeanAPAP (`YaelDillies/apap` @ b401f6e): metadata, toolchain, `sorry` counts per file, README and import chain.
- **XOO-P7**: teorth `problems.yaml` @ 311fd444.
- **XOO-P8**: the openai/math preprint listing and `history.md` @ 3344da59.
- **XOO-P9**: the live Diderot page for Pollard–Codex.
- **XOO-P10**: the arXiv licence links of four papers.
- **XOO-R**: one exact recomputation in my own Python 3.12 code (session scratchpad, not saved in the project). It reads the OEIS b-files A003002–A003005, and covers:
  - the value rows;
  - E3, E4, E5, E7 and E9;
  - the base-3 digit set to 3^30;
  - the P2 root;
  - the O3 thresholds;
  - the product and gapped inequalities;
  - the N02 ramp model (float).
- **XOO-S**: static reads of the lane's files, with hashes.

I did not fetch erdosproblems.com (robots). All page-level facts come from our earlier notes and the teorth database.

## 1. What the lane contributes that our dossier lacked (adopted)

- **A primary-source audit of the 2026 preprints.** SOURCE_AUDIT, by an AI subagent, holds up wherever I could check it.
  - Raghavan v3 Thm 4.9 is false as printed. Our note 21 had this already.
  - Lemma 4.4 applies Lemma 4.3 (which needs f̂ ≥ 0) to a convolution u∗u where u∘u is needed (XOO-P5).
  - O(L(σ)) is used with σ > 1, although L(α) = log(2/α) is defined only on (0, 1] (XOO-P5).
  - Kıral's Remark 4.7 cites a "repository" PDF, but the Zenodo record has exactly one file and no related identifiers (XOO-P3).
  - MOR, like Krause–Mousavi–Tao–Teräväinen and Cao, cites Raghavan in the weaker abstract form (log log n)^(−1) (XOO-P4). Our C3 citer list should add MOR.
  - LeanAPAP has 16 code sorries at b401f6e: Integer 1, Bohr/Regular 1, DummyPositivity 14. `ff` imports DummyPositivity through Convolution.Order. The toolchain is v4.37.0-rc1 (XOO-P6).
- **Kernel-checked Lean, pending an independent rebuild.** All of it is stated against verbatim copies of the upstream definitions. Our dossier has no Lean.
  - subadditivity of `maxCard`;
  - the ℕ-form `sparse_defect`;
  - `maxCard ≤ extremalNumber` for k ≥ 2;
  - the conditional bridge OpenAI `QuantitativeDensityTheorem` ⇒ `erdos_142.variants.lower` for k > 1, with a proof that k = 1 fails;
  - a non-vacuous statement library: RatioQuestion, ExponentExists, LogAsymptotic, ParametricAsymptotic, RegularVariation.

  Static grep today finds `sorry`/`admit`/`native_decide`/`axiom` only in comments.
- **Upstream state.** Issue #8740 exists: open, 0 comments, AI assistance disclosed (XOO-P1). Issues #379, #4922, #5628 and #7590 are closed. #8176 is still open, and its item 1 has been stale since PR #7990 (XOO-P2).
- **Elementary results, confirmed and adopted with credit to the BLS lineage.**
  - O1′: uniform regular variation off a log-null set.
  - O6: some fixed j ∈ [3, 64] has r_j/r_{j+1} → 0 on upper density ≥ 1/62, conditional on Raghavan. The refereed-only version is j ≤ 4096 with density ≥ 1/4094 (V23-04).
  - P1: both Matuszewska indices equal 1, uniformly in N.
  - The product inequality, the gapped inequality and the P2 cap at log₃2.
  - Our notes 22 and 23 derived O1′, O6 and P1 the same night. These are correlated derivations by one model family, not independent confirmations.
- **Exact data checks that agree with XOO-R:**
  - E3: mean r₃(2N)/r₃(N) = 1.6008 on [53, 105]; exact doubling only at N = 1, 3, 7, 8.
  - E4: 4, 128/53, 16/11, 128/87.
  - E5: 15/97/101 bad scales.
  - E9.
  - T1–T3: 0 violations; 28 tight k = 3 cases with M, N ≥ 2.
  - All 24 Codex δ_k(D) certificates (our C2, three methods).
  - The 50 half-extension rows (C2 Table B).
- **New by-products:**
  - The Raghavan defect mass Σ_{N≤X} D(N)/N ≥ c·(log X)^{1/6−o(1)}, which telescopes to ≈ ln 2·h(X).
  - Operational gaps G75–G78: shared-machine memory, CRLF patches, a ':' path in AINTLIB, Windows .olean commit memory.

## 2. Where the lane is wrong (evidence in XOO_map / XOO_gaps)

1. **The fork pin.** "Upstream commit b33be91" (DOSSIER §1, §15; ROUND3 §4; the #8740 body) is a **fork commit**. GitHub `compare` shows it diverged from upstream `main`: 2 ahead, 52 behind, merge-base f606af1 (27 Nov). Its extra commits touch only `CatalyticRegisterPrograms.lean` (XOO-P2; GLM GR33 was the lead).
   - The content claims still stand. 142.lean last changed upstream in c55b4a316a (2026-11-23), and AP/Basic.lean in August 2026.
   - Pin c55b4a316a, or `main` d0fda09.
2. **The vacuity scope.** The [K] label covers `IsEquivalent.refl` on a local copy. Nothing about upstream declarations is kernel-checked, and the tautology is the documented convention (FC AGENTS.md L39–41).
   - The lane downgraded F1 itself (G68).
   - F8/G11, seats FO01 ("hole") and GLM S02 ("proof-checked") still carry the old framing.
3. **Logic in ROUND3 §5b.**
   - Π₁ sentences can be ZFC-independent (Con(ZFC)). Only *false* Π₁ sentences are refutable (V_beliefs-games M17).
   - The existence of β (L3) is Π₃ by the Cauchy criterion, not Σ₄ (our 08a Q5, which was written earlier).
   - The "uncanny inversion" contradicts the lane's own table.
   - G73's "no prior note recorded the complexity" is false across the project (08a Q5).
4. **The N02 ramp model violates the digit-product inequality.** My code finds 2044 violations of r(3N) ≥ 2r(N) for N ≤ 10⁶, for example U(9) = 4 < 2U(3) = 6, and more at the e⁸ ramp.
   - Our inventory's "it nearly satisfies it" is withdrawn (our side).
   - N02's conclusion survives with note 22 D6's smaller-cliff model.
5. **O5 overgeneralises.** "Inductive constructions cannot be asymptotically optimal" was inferred from k = 3, m ≤ 20.
   - Optimal halves extend for k = 4 (m = 14, 16) and for every k = 5 row; only 9 of 50 rows fail.
   - The lane's own product lemma is an inductive construction that reaches index 1.
6. **The dimension-budget splits.** In ROUND3 §3 only the 1/β column (12, 9, 6+log, 6, 2) is right. The rank and radius splits contradict the papers:
   - KM: final dimension O(d⁹) with log-size loss O(d¹²) (V08).
   - BS: rank O(L⁷), size exp(−O(L⁹)) (V06).
   - Raghavan: rank O(L⁵), radius exp(−O(L log L)) (V03).
7. **The erratum's point 4.** "Abstract vs Thm 1.4" is not an error: the abstract is weaker and implied (C3; the lane's own S015). Points 1–3 are correct. The e-mail is irreversible.
8. **Minor slips:**
   - α_{1/2} = 0.5639, not 0.562.
   - The E7 minima are 0.65625 for r₄/r₅ (N = 94) and 0.8 for r₅/r₆ (N = 5); the quoted ranges are samples.
   - E4 for k = 5 reaches only 2⁶.
   - The ledger has 47 rows, not 46.
   - The E10 docstring says §7; the proof is in §4.
   - There are 27 patches, not about 25.
   - r₃/r₄ lies in [0.569, 0.75] only for 17 ≤ N ≤ 142; it reaches 1 for N ≤ 16 (our 04 and 23 share this slip, V23-25).
9. **Loose wording:**
   - "#140 all-k".
   - The Elkin factor.
   - O'Bryant's log base is not stated (it is base 2).
   - "The finite-field model lacks an asymptotic": the capacity exists by Fekete.
   - "Subadditivity forbids only fast oscillation": exact dyadic monotonicity forbids every upward swing (22 Q1).
   - BLS "to appear": it appeared in IMRN 2017.
   - "FO06 first kernel-checked instance" is a priority claim.
   - FO12 calls two subsequential values "verified" as the whole picture. The limsup is 2^{log₃2} = 1.548563 (XOO-R), and per GLM GR24 the limit points fill [1, 1.548563].

## 3. Where our side was wrong (corrected here)

- **The prize inversion is real.** X_other §5.1 item 6 called it unsupported. In fact Er97c p.51 offers $1000 for #142 and p.52 offers $5000 for #3 (our 01 Q3), and the site itself remarks on it. We withdraw item 6, and the "unconfirmed $1000" note.
- **Our ledger V_k3-upper V24 counted a commented-out `sorry`.** The one in Bohr/Basic.lean L351 is commented out. SOURCE_AUDIT's count of 16 is right.
- **Our C3 and 21 Q3 citer lists omit MOR.**
- **The Kıral date.** Zenodo created the record 2026-11-29T05:31Z, which is 28 Nov 21:31 PT; its `publication_date` field says 29 Nov. C4 should give both.

## 4. Unresolved disagreements and open checks

- **Source-dependent:**
  - extremal conventions at k = 0, 1 (FC `maxCard` = N; OpenAI and #8176 use 0);
  - the Kıral date (UTC vs PT);
  - DB field naming (`formalized` = yes vs `formal_status` = unformalized).
- **Moving target:**
  - DOSSIER_ROUND3.md changed after the inventory. It is now 13,097 B, SHA-256 681bd6ca…, written 00:47:51 PT, and adds G77–G78. The trusted-build placeholders are unchanged.
  - seats/opus-report.md now lists FO01–FO30.
  - MANIFEST.sha256 is stale. See also [XM_post-snapshot-delta.md](XM_post-snapshot-delta.md).
- **Not checkable without running other models' code or a specialist:**
  - every Lean `#print axioms` claim (the logs show only standard axioms);
  - the openai/math and LeanAPAP `ff` trusted builds, still placeholders;
  - the E8 sawtooth (float);
  - SOURCE_AUDIT's single-reader audit of Kıral;
  - Pollard–Codex (no certificates; "awaits independent mathematical review", XOO-P9);
  - G77's AINTLIB path;
  - Raghavan's d₀ typo (S022).

## 5. Provenance, attribution and independence

- **Who wrote what.**
  - DOSSIER, ROUND2 and ROUND3 self-declare "Claude Opus 5.5 lane, inside Antigravity", seat "Fable/Opus".
  - SOURCE_AUDIT is by a delegated AI subagent.
  - An Antigravity subagent drafted the bridge, and the lane "independently rebuilt" it.
  - The E10 δ values are the Codex lane's certificates.
  - The b-files are OEIS (Cariboni et al.).
  - Every commit carries the user's identity, so git cannot attribute models (90 C-32). Self-declarations are the only evidence.
- **Correlated checks.** These are all one model family:
  - the lane and its subagent;
  - our inventory reader (another Opus session);
  - our notes 22 and 23, which derived O1′, O6 and P1 independently the same night.

  Their agreement is not confirmation (00 §(d)). What does count: kernel or certificate checks we did not replay, the exact recomputations in XOO-R, and the primary sources XOO-P1 to P10.
- **Process risks for the user.** These are recorded as concerns, with no personal data reproduced:
  - a public history rewrite with a force-push on the shared repository;
  - an erratum e-mailed under the user's name;
  - an upstream issue filed from the user's account, which pins a fork commit;
  - arXiv non-exclusive PDFs committed before the purge (licences confirmed, XOO-P10);
  - personal data, including a third party's e-mail, in public files (DOSSIER L3, ROUND3 L10, the support request, seats FO30).

## 6. Most important merge decisions

1. **Adopt** as documentary facts:
   - the #8740/#8176 status;
   - the Raghavan v3 errata 1–3;
   - Kıral's missing repository;
   - MOR's weaker citation;
   - the LeanAPAP state.
2. **Adopt** O1′, O6 (with a refereed row j ≤ 4096), P1, the product and gapped inequalities, and the dyadic identity, each with lineage credit (BLS 2016 → MOR → Pollard–Codex) and a correlation note.
3. **Adopt the bridge** only as a conditional theorem about copies. The open check is a port and rebuild that links it to OpenAI's term.
4. **Do not adopt:**
   - the vacuity-as-hole framing;
   - the Π₁ sentence;
   - L3 as Σ₄;
   - the uncanny-inversion wording;
   - the O5 generalisation;
   - the dimension-budget splits;
   - erratum point 4;
   - the N02 model (keep its conclusion via note 22 D6);
   - priority claims.
5. **Replace the pin** "upstream b33be91" by c55b4a316a or `main` d0fda09 everywhere in merged text.
6. **Keep** every copied gap row, including the refuted G02 and the fixed G35/G36/G39/G40/G44/G47/G68 rows, with their closure notes.

## 7. Deviations

The map CSV replaces a claims CSV for this role, so no claim_tag column is used. "Unverifiable" marks claims we chose not to settle by running other models' code (00 §(d), workflow rules). Where the model used a class outside the ten (G62 "derived-gap"), I mapped it to `gap` and noted the original.
