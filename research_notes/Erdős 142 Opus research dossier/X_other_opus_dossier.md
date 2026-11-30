# X — Cross-model read of the other Opus dossier (`opus-dossier/`)

**Reader:** this session (Claude Opus 5.5, read-only cross-model reader) · **Date:** 2026-11-29
**Corpus:** `Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142\opus-dossier\` (22 files: root, `data/`, `lab/`, `lean/`, `sources/`)
**Mode:** static reading only. No corpus code (Python or Lean) was executed; nothing in the corpus was edited, moved or committed. SHA-256 values come from `Get-FileHash`. Git was used read-only (`log`, `status`, `ls-files --eol`). Ten external checks against primary sources are logged in §5.3.
**Privacy:** the corpus contains the user's personal identifiers (author-of-record line in `DOSSIER.md:3`, the GitHub handle in git metadata and in the remote URL). They are not reproduced here; "the user" is used instead.

---

## 0. Bottom line

1. **What the corpus is.** One Claude Opus 5.5 lane (self-declared, "inside Antigravity") produced a 337-line dossier (`DOSSIER.md`), a Python lab with experiments E1–E10, one Lean file plus a negative control, Lean logs, OEIS b-files, and captures from `openai/math`. All file activity falls between 21:21 and 21:41 local time (UTC−8) on 2026-11-29.
2. **Literature table.** It is accurate wherever I checked it: Raghavan 2026, Elsholtz–Hunter–Proske–Sauermann (EHPS) 2024, Ergezer 2026, the erdosproblems.com/142 page facts, the formal-conjectures statement, and the shape and toolchain of the OpenAI Lean bound. One item is slightly stale: the corpus gives Raghavan's log log factor as (log log N)^−1, which matches the abstract, but Theorem 1.4 in v3 states (log log N)^−1/6.
3. **The Lean "vacuity" finding (full audit in §5.1).**
   - **What is kernel-checked** (according to their log): reflexivity statements `r ~ r` and `r =Θ r` about a *local copy* `Opus142.r` of the upstream `maxCard`, plus one genuine lemma, subadditivity `maxCard k (M+N) ≤ maxCard k M + maxCard k N`.
   - **What is never touched:** the upstream `Erdos142.erdos_142` is not imported or referenced. The link to upstream is a textual copy of the definitions, which I verified is faithful.
   - **Novelty:** the observation is correct, but it is documented design. formal-conjectures marks #142 `@[question value]`, and its CONTRIBUTING.md says such statements admit trivial answers and that whether an answer is meaningful is out of scope. Calling it the "biggest conceptual hole" or a "blindspot" overstates the novelty.
   - **Would it compile as written?** Static reading: probably yes, with toolchain v4.33.1 (verified for upstream commit `b33be91`) and a post-July-2026 Mathlib. The two lemma names I did not recognise exist in 2026 Mathlib docs. I did not run it.
4. **New results.** O1–O4 check out on paper:
   - O1: dyadic telescoping, and a sparse-defect theorem in log density;
   - O2: a regular-variation gate (H1);
   - O3: r₃ = o(r_k) for k ≥ 65;
   - O4: a step-bounded density sandwich.

   Two problems: O5's general conclusion ("greedy or inductive constructions cannot be asymptotically optimal") is not supported by its data, and gap G33 is already answered by the corpus's own subadditivity lemma.
5. **E8 "Behrend oscillation" is largely an artifact.** Up to about 10^7.5 the optimum is the m = 2 Hamming slice, and the construction size is a step function. The data say nothing about whether r_k oscillates.
6. **Process.**
   - Another agent committed the folder to a public GitHub repository (commit `d93315d`, 22:14 −0800). That commit included the user's personal identifiers in the dossier header and full third-party PDF and text captures.
   - The corpus's own `MANIFEST.sha256` will not verify on a fresh clone for 6 files, because git normalises CRLF to LF.
   - `lab/erdos142_lab.py` E10 reads a file outside the corpus that changes over time.

---

## 1. Inventory and attribution

Times are last-write times, local (UTC−08:00), 2026-11-29. Hashes are SHA-256 of the working-tree bytes. "EOL" is from `git ls-files --eol`.

| # | Path (under `opus-dossier/`) | Bytes | Last write | SHA-256 | EOL | Attribution (evidence) |
|---|---|---|---|---|---|---|
| 1 | `DOSSIER.md` | 30960 | 21:41:05 | `487FE7D7D4C8003238EE31377AF81E9B8785641598F0F9DD2AB7B4FFE87A4974` | lf | Opus 5.5 lane. **Explicit:** line 4 ("Claude Opus 5.5 lane, inside Antigravity") and line 329 (AI disclosure). |
| 2 | `MANIFEST.sha256` | 2065 | 21:41:14 | `10DF706D2055BB212C612A3EECC3626115100E982B388FF9BF6892A304CF6986` | crlf | Opus lane (**inferred**: written 9 s after the dossier, lists exactly the other 21 files, cited in §15). |
| 3 | `data/b003002.txt` | 1365 | 21:26:08 | `6EFD1E6A5CB92FE76610B089D1B289628038E3B503873B52E4979CB1E499D971` | lf | Third party: OEIS A003002 b-file, n = 0..211 (Cariboni's file per Ergezer 2026). Downloaded by the Opus lane (**inferred** from timestamps and §15). |
| 4 | `data/b003003.txt` | 872 | 21:26:08 | `D6C2FD25967BBAAF9637432270232AAF6EDC282794DAA2C94E45C1D4D3E87337` | lf | Third party: OEIS A003003 b-file, n = 1..142 (downloaded, inferred). |
| 5 | `data/b003004.txt` | 686 | 21:26:09 | `4411F3D82DE622FA845981DD773793AA65989F7D5B7B02E94F54A93AF451F310` | lf | Third party: OEIS A003004 b-file, n = 1..115 (downloaded, inferred). |
| 6 | `data/b003005.txt` | 910 | 21:26:09 | `4049431372F639F2589A84A280680FE439998EB228B79D25C738E57C54B15BBA` | lf | Third party: OEIS A003005 b-file, n = 1..147 (downloaded, inferred). |
| 7 | `lab/erdos142_lab.py` | 14527 | 21:31:11 | `35BD1A267531BCB85DFEC1B121ED771A462F89F1317ED74B611BB517BCB15387` | lf | Opus lane (**explicit**: docstring "(opus-dossier)"; DOSSIER §13). |
| 8 | `lab/half_extension_rerun.json` | 48052 | 21:27:52 | `EDF5B8FBCCF771E13B7463371F8BCD4D77CAECE2C75CBDA0CAFCA7E9EB2B1124` | crlf | **Content from the Codex lane's script** `half_extension.py`, re-run by the Opus lane. Byte-identical to the repo-root `half_extension.json` (same hash, verified by me). |
| 9 | `lab/lab_results.json` | 23395 | 21:32:07 | `383E7CB30B7D141EB5DAF5FB94E1632AC5B259B75FEE03A5727A15A0371DA429` | crlf | Generated by `erdos142_lab.py` (**inferred**: format matches `main()`; same second as the stdout file). |
| 10 | `lab/lab_stdout.txt` | 10279 | 21:32:07 | `F5506473AAD7271214CEFC4BA7B6E6726A49A72426F1AD7F89EED2CE45794ACE` | crlf | Same run, captured stdout (inferred). |
| 11 | `lean/lean_output.txt` | 494 | 21:40:46 | `5F625A0C516B42AA03D5420D652EE80269462591EF2B9CD78B9E407F268DA7F6` | mixed | Lean `#print axioms` output plus an appended `exit=0` line. The mixed EOL suggests a shell wrapper (inferred). |
| 12 | `lean/Opus142Vacuity.lean` | 6148 | 21:40:21 | `D9F278714C3BFD8BAC0AE8D2469AD8A87E66470DD29EB3A22E5B37323FF9F0D4` | lf | Proofs by the Opus lane (**explicit** header "Opus dossier — Erdős #142 vacuity witness"). Definitions copied from formal-conjectures (Apache-2.0, attributed). |
| 13 | `lean/tamper_output.txt` | 298 | 21:40:26 | `9EA7F9B3370C28800682091E6CF40BA27B57D889C465979A9B4354E11F9067FE` | mixed | Lean error output plus an appended `exit=1 (EXPECTED NON-ZERO)` line (inferred wrapper). |
| 14 | `lean/TamperMustFail.lean` | 427 | 21:39:54 | `D15C3FF8FC6E62B8E2F0A8F9EC8F23CBCA67E945723296C47DF5804C7A41C808` | lf | Opus lane (header refers to `Opus142Vacuity.lean`). |
| 15 | `sources/lean__ComparatorChallenges__ErdosReciprocal.json` | 344 | 21:21:18 | `FC7AD13638F1F8AA6ECA513E64C871A533A0B07A3B0EADD4ADA0DF6585EB4A2D` | lf | Third party: `openai/math` comparator config (capture; commit `3344da59…` per §15). |
| 16 | `sources/lean__ComparatorChallenges__ErdosReciprocal.lean` | 626 | 21:21:18 | `0DF84B7D562A557F7BFC540D4C117F66C5352C564BF8E3B5F5F6D0D504FFBC3F` | lf | Third party: OpenAI challenge statement of Erdős #3 (capture). |
| 17 | `sources/openai_Progressions_Main.lean` | 8258 | 21:23:13 | `381DDC525BB1DCE23B1B99C94FBC890BA7F017FDEAA3B6EF9A95DA1982507570` | lf | Third party: OpenAI library root, 98 imports (capture). |
| 18 | `sources/openai_Results_Basic.lean` | 4868 | 21:23:31 | `ADCC0FDBFB9B3DD1C9F34F2F5EDCAB9F0B541B0153796329456D72FD89BCD4BA` | lf | Third party: OpenAI (capture). |
| 19 | `sources/openai_Results_Conclusions.lean` | 1743 | 21:23:31 | `DB1B84D9DFC899ABAF754BE06C83FE99BC999D29556B6D3EF431B3607C89D603` | lf | Third party: OpenAI (capture); contains `manuscriptQuantitativeDensityTheorem`. |
| 20 | `sources/openai_Results_Reciprocal.lean` | 3698 | 21:23:31 | `C96F909B4E6A41466EF6E758B28848841453923BFDFC38C349A2E1F835EC5341` | lf | Third party: OpenAI (capture). |
| 21 | `sources/preprints__Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026__paper.pdf` | 1510724 | 21:21:19 | `481EAF7730DC4D581E5270CC4D514C6EE2EC386D5AF643CF914E20B4D00C59BE` | binary | Third party: OpenAI preprint (author "OpenAI", 23 Sep 2026, 198 pp.). |
| 22 | `sources/quasipoly_AP_paper.txt` | 679548 | 21:22:03 | `93144D49F6A5AD8C9569315ABD148BE6E520DE7FF697AE5B3079F8885CE21F92` | crlf | Text extraction of #21: 9,764 lines and 197 `=====PAGE BREAK=====` markers. Extraction tool not recorded; inferred to be an Opus-lane script. |

**Attribution and integrity notes**

- **Git.** Every corpus file entered history in a single commit, `d93315d` (2026-11-29 22:14:46 −0800, message "feat: Erdos #142 joint fixed point atlas v0.1.0"). It was authored under the user's handle by the later "joint atlas" agent, not by the Opus lane; I infer this from the commit message and the ~33-minute gap. Three manifest/hardening commits followed, up to 22:19:45. `git status` reports the folder clean. The `origin` remote is a public GitHub repository (URL not reproduced).
- **Inner manifest.** All 21 entries of `opus-dossier/MANIFEST.sha256` match the working tree.
- **Root manifest.** The repo-root `MANIFEST.sha256` and `RELEASE_MANIFEST.sha256` hash git-indexed LF content, so they differ for the 7 CRLF/mixed files: #2, #8, #9, #10, #11, #13, #22. No content change is implied, but the inner manifest cannot be verified from a fresh clone.
- **Missing captures.** `DOSSIER.md` §15 cites as "consulted" several primary sources that were **not captured or hashed**:
  - erdosproblems.com pages;
  - formal-conjectures `142.lean` and `AP/Basic.lean`;
  - OpenAI `Model.lean`, where the quantitative bound is defined;
  - arXiv abstracts.

---

## 2. Claim inventory

**Flags** are my quick plausibility judgments:
- **looks-right**: consistent with my reading, my derivation, or a verification marked V#.
- **suspicious**: overstated, imprecise, or internally inconsistent.
- **likely-wrong**: contradicted by evidence.
- **can't-tell**: not checkable here.

"V#" refers to the verification log in §5.3.

**Abbreviations.** D = `DOSSIER.md`, V = `lean/Opus142Vacuity.lean`, T = `lean/TamperMustFail.lean`, LAB = `lab/erdos142_lab.py`, LR = `lab/lab_results.json`, LS = `lab/lab_stdout.txt`, HE = `lab/half_extension_rerun.json`, PAP = `sources/quasipoly_AP_paper.txt`.

**Corpus labels**: [K] Lean kernel-checked · [X] exact computation · [N] floating-point approximation · [P] paper proof · [L] literature verified · [C] external claim · [R] recalled from memory.

### 2.1 Verdict and front matter

| ID | Claim key | Claim as stated (short) | Corpus label | Source cited | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C001 | `STATUS\|Erdős #142\|open` | #142 remains OPEN; "problems retired 0/1" | status line | erdosproblems | D:5 | looks-right — the site lists it open (V5) |
| C002 | `META\|peer review\|dossier not peer reviewed` | Not peer reviewed | status line | — | D:5 | looks-right — self-description |
| C003 | `META\|methodology\|seven evidence labels K/X/N/P/L/C/R` | Every claim carries an evidence label | methodology | — | D:8 | looks-right — applied fairly consistently |
| C004 | `STATUS\|order of magnitude of r_k\|open for every k≥3` | Nobody knows even the order of magnitude, for any k ≥ 3 | verdict | — | D:14 | looks-right — standard status |
| C005 | `STATUS\|existence of beta_3\|open (1/6 ≤ β₃ ≤ 1/2 if it exists)` | The exponent in r₃ = N·exp(−(log N)^(β₃+o(1))) is not known to exist | verdict | Raghavan; Behrend | D:14 | looks-right — follows from V6 and Behrend |
| C006 | `STATUS\|OpenAI quasipolynomial theorem (all k)\|paper-only, unrefereed` | Preprint of 23 Sep 2026 claims quasipolynomial upper bounds for every k | [C] | OpenAI preprint | D:14, D:47 | looks-right — matches PAP:147–151 (Thm 1.1) |
| C007 | `FORMAL\|openai/math Lean\|QuantitativeDensityTheorem\|much weaker than the paper` | The Lean formalization covers only a much weaker bound | [C] | openai/math | D:14, D:48 | looks-right — Model.lean states (log log N)^(1+η) (V9) |
| C008 | `META\|consequences of OpenAI Lean bound\|settles #3, #140 for all k, and variants.lower if the build is sound` | The weaker Lean bound already settles Erdős #3, #140-for-all-k and `erdos_142.variants.lower` | verdict (conditional) | openai/math | D:14 | suspicious — the implications hold mathematically, but no Lean bridge to `variants.lower` exists (their own F5/G06) and teorth lists #3 as "open (Lean)", i.e. not yet checked by a human |
| C009 | `META\|well-posedness\|"asymptotic formula" undefined` | "Biggest conceptual hole": no definition of an admissible answer | verdict | — | D:14 | looks-right but not new — formal-conjectures documents this explicitly (V2) |
| C010 | `FORMAL\|142.lean\|erdos_142\|tautology when answer := r k` | The formal statement becomes a tautology once the `sorry` answer is r k ("we kernel-checked this") | [K] | V | D:14 | looks-right — true but by design (`@[question value]`, V1/V2); what was checked is `IsEquivalent.refl` on a local copy (§5.1) |
| C011 | `META\|Leng comment\|only comment asks why an asymptotic should exist` | J. Leng (9 Aug 2026) asks why one should expect an asymptotic at all rather than one along a subsequence | [L] | erdosproblems forum | D:14, D:28 | looks-right — V5 (one comment, 20:35 on 09 Aug 2026) |
| C012 | `META\|dossier scope\|five new results; a 46-item gap ledger` | "five new elementary results, a 46-item gap ledger" | summary | — | D:14 | suspicious — the ledger has 47 items (G01–G47) |

### 2.2 Section 1: statement and provenance

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C013 | `META\|problem statement\|as on erdosproblems.com/142` | Statement verbatim; page last edited 27 Nov 2026 | [L] | erdosproblems.com/142 | D:22 | looks-right — V5 |
| C014 | `META\|original sources\|Er80 p.92; Er81 p.4; Er97c; Va99 1.27` | Erdős's original sources | [L] | site | D:23 | looks-right — V5 |
| C015 | `META\|prize\|$10000 [Er81]; $1000 [Er97c]; $5000 for #3` | Prize values, compared with #3 | [L] | site | D:24 | looks-right — V5; the site itself comments on the odd values |
| C016 | `META\|Erdős's softer asks\|order of magnitude; whether r_k/r_{k+1}→0 is unknown` | Erdős asked for the order of magnitude; the ratio question is open | [L] | Er80, Va99 via the site | D:25 | looks-right — V5 |
| C017 | `META\|site remark\|asymptotic far out of reach even for k=3; thanks to Z. Hunter` | Site remark and acknowledgement | [L] | site | D:26 | looks-right — V5 |
| C018 | `META\|community signals\|"looks difficult" from leading researchers; 11 "currently working on"; comments suspended` | 11 users are working on it, "incl. several apparently AI-assisted accounts" | [L] | site | D:27 | looks-right on the counts (V5: 11 users; posting suspended); suspicious on "apparently AI-assisted" (unverifiable speculation about identifiable users) |
| C019 | `META\|formal statement location\|formal-conjectures 142.lean @ b33be91` | Location and commit of the formal statement | [L] | formal-conjectures | D:29 | looks-right — V1 |
| C020 | `VALUE\|OEIS coverage\|A003002 n≤211; A003003 n≤142; A003004 n≤115; A003005 n≤147` | Ranges of the saved b-files | [L] | OEIS | D:30 | looks-right — the saved files have exactly these ranges; the 211 frontier is confirmed by Ergezer (V8) |
| C021 | `STATUS\|Erdős #3\|claimed solved 2026` | Divergent reciprocal sums imply APs; claimed solved | — | — | D:32 | looks-right — it is the OpenAI claim; teorth records "open (Lean)" |
| C022 | `STATUS\|Erdős #139\|proved (Szemerédi 1975)` | r_k = o(N) | — | — | D:32 | looks-right |
| C023 | `STATUS\|Erdős #140\|proved (Kelley–Meka)` | r₃ ≪ N/(log N)^C for every C | — | — | D:32 | looks-right |
| C024 | `META\|Erdős #201\|G_k versus R_k; does R₃/G₃→1?` | Description of a related problem | — | — | D:32 | can't-tell — not verified |
| C025 | `STATUS\|Erdős #219\|Green–Tao` | Related problem, solved by Green–Tao | — | — | D:32 | can't-tell — not verified (plausible) |

### 2.3 Section 2: state of the art

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C026 | `BOUND\|k=3\|upper\|Roth1953\|N/log log N` | Start of the k = 3 chain | [L] | Roth 1953 | D:41 | looks-right |
| C027 | `BOUND\|k=3\|upper\|HeathBrown1987\|N/(log N)^c` | With Szemerédi 1990 | [L] | Heath-Brown; Szemerédi | D:41 | looks-right |
| C028 | `BOUND\|k=3\|upper\|Bloom2016\|N(log log N)^4/log N` | After Bourgain 1999/2008 and Sanders 2011 | [L] | Bourgain; Sanders; Bloom | D:41 | looks-right — Sanders's intermediate shape is omitted |
| C029 | `BOUND\|k=3\|upper\|BloomSisask2020\|N/(log N)^(1+c)` | First bound past the logarithmic barrier | [L] | Bloom–Sisask 2020 | D:41 | looks-right — also in the OpenAI references |
| C030 | `BOUND\|k=3\|upper\|KelleyMeka2023\|N exp(−c(log N)^(1/12))` | Quasipolynomial breakthrough | [L] | FOCS 2023 | D:42 | looks-right — corroborated by the EHPS, Raghavan and OpenAI texts |
| C031 | `BOUND\|k=3\|upper\|BloomSisask2023\|N exp(−c(log N)^(1/9))` | Improvement of Kelley–Meka | [L] | arXiv:2309.02353 | D:43 | looks-right — arXiv id matches OpenAI reference [7] |
| C032 | `BOUND\|k=3\|upper\|Raghavan2026\|N exp(−c(log N)^(1/6)(log log N)^(−1))` | Current best upper bound for k = 3 | [L] abstract verified | arXiv:2603.27045v3 (15 May 2026) | D:44 | looks-right — matches the abstract (V6); v3 Thm 1.4 states the sharper (log log N)^(−1/6) |
| C033 | `BOUND\|k=4\|upper\|GreenTao2017\|N/(log N)^c` | Polylogarithmic bound for k = 4 | [L] | Mathematika 2017 | D:45 | looks-right |
| C034 | `BOUND\|k≥5\|upper\|LengSahSawhney2024\|N exp(−(log log N)^(c_k))` | Bound for k ≥ 5 | [L] | arXiv:2402.17995 | D:46 | looks-right — matches OpenAI reference [34] |
| C035 | `BOUND\|k≥3\|upper\|OpenAI2026\|C_k N exp(−c_k(log N)^(ε_k))` | "Exponent not optimized"; 198 pp. | [C] | OpenAI preprint, 23 Sep 2026 | D:47 | looks-right as a description of the claim — PAP:158; 197 page breaks = 198 pages |
| C036 | `BOUND\|k≥3\|upper\|OpenAI2026-Lean\|C N exp(−c(log log N)^(1+η))` | Via `OAI.Erdos3.manuscriptQuantitativeDensityTheorem`; not rebuilt; toolchain v4.34.1; nanoda disabled | [C] | openai/math | D:48 | looks-right — Model.lean and toolchain confirmed (V9). The comparator challenge certifies only the reciprocal theorem, not this one |
| C037 | `BOUND\|k=3\|lower\|Behrend1946\|N exp(−2√(2 log 2)·√(log N)·(1+o(1)))` | Behrend's construction | [L] | Behrend | D:53 | looks-right |
| C038 | `BOUND\|k=3\|lower\|Elkin2011\|extra (log N)^(1/4) factor` | With Green–Wolf | [L] | Elkin; Green–Wolf | D:54 | looks-right |
| C039 | `BOUND\|k=3\|lower\|ElsholtzHunterProskeSauermann2024\|N exp(−c√(log N)) with c below Behrend's` | First improvement of Behrend's exponent constant ("quasipolynomial improvement"); exact constant not re-verified | [L] abstract verified | arXiv:2406.12290 | D:55 | looks-right — the abstract's wording is confirmed (V7) |
| C040 | `BOUND\|k=3\|lower\|Hunter2024\|related improvement` | Hunter, arXiv:2401.16106, cited next to EHPS | [L] | arXiv:2401.16106 | D:55 | can't-tell — not verified |
| C041 | `BOUND\|k≥3\|lower\|Rankin1961\|N·2^(−n·2^((n−1)/2)·(log N)^(1/n) + (1/2n)·log log N), n=⌈log₂ k⌉` | Rankin's bound in O'Bryant's 2011 form | [L] (secondary confirmation) | Rankin; O'Bryant | D:56 | looks-right — the shape is standard; constants come from a secondary source (their own G40) |
| C042 | `FORMAL\|Mathlib\|roth_lower_bound; rothNumberNat_isLittleO_id\|present in Mathlib` | N exp(−4√(log N)) ≤ rothNumberNat N; Roth's theorem as o(N) | [L] found in local Mathlib | Mathlib | D:57 | looks-right — known Mathlib results (not re-checked) |
| C043 | `META\|notation\|θ_k(N) := log(N/r_k(N))` | Definition of θ | — | — | D:60 | looks-right |
| C044 | `STATUS\|L0: r_k=o(N)\|proved for all k` | Szemerédi | — | — | D:64 | looks-right |
| C045 | `STATUS\|L1: r_k≪N/(log N)^C for every C\|k=3 proved; k≥4 only via OpenAI Lean` | Strong form of #140 | [C] for k ≥ 4 | Kelley–Meka; OpenAI | D:65 | looks-right — the Green–Tao and LSS bounds are too weak for every C |
| C046 | `STATUS\|L1′: r_k=o(N/log N)\|k=3 proved; k≥4 only via OpenAI Lean` | This is `variants.lower` | [C] for k ≥ 4 | — | D:66 | looks-right |
| C047 | `STATUS\|L2: θ_k=(log N)^Θ(1)\|k=3 both sides; k≥4 upper side only via OpenAI paper` | Quasipolynomial shape on both sides | [C] | — | D:67 | looks-right |
| C048 | `STATUS\|L3: β_k exists\|open` | Existence of the limiting exponent | — | — | D:68 | looks-right |
| C049 | `STATUS\|L4: θ_k ~ c(log N)^β\|open` | Log-asymptotic | — | — | D:69 | looks-right |
| C050 | `STATUS\|L5: order of magnitude of r_k\|open` | Erdős's "reasonable" version | — | — | D:70 | looks-right |
| C051 | `STATUS\|L6: r_k ~ f (#142)\|open` | The problem itself | — | — | D:71 | looks-right |
| C052 | `META\|distance from L2 to L6\|must pin β, then c, lower-order factors and a constant; r_k may oscillate` | What remains to be determined | — | — | D:73 | looks-right — framing |

### 2.4 Section 3: ill-posedness

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C053 | `META\|tautology\|r~r; an admissible class of answers is needed and neither Erdős nor the site gives one` | Any formula requirement needs a definition of admissible answers | [P] | — | D:79 | looks-right — formal-conjectures likewise declares meaningfulness out of scope (V2) |
| C054 | `META\|computability trap\|r_k is computable, so an algorithm is not a formula; restrict to Hardy-field, exp-log or regularly varying classes` | "Formula" needs a function class | [P] | — | D:80 | looks-right |
| C055 | `FORMAL\|142.lean\|erdos_142, variants.isTheta, variants.three\|vacuous when answer := r` | Replacing the answer by r gives `IsEquivalent.refl`; compiled with v4.33.1 and local Mathlib | [K] | V | D:81 | looks-right — correct, but documented design (V1/V2); see §5.1 |
| C056 | `HYP\|negative resolution of #142\|an asymptotic might hold only along a subsequence` | Leng's question makes a legitimate negative answer possible | — | Leng comment | D:82 | looks-right — well-posed only once a function class is fixed |
| C057 | `HYP\|periodic-factor answer\|r₃ ~ N exp(−c√(log N))·(log N)^a·P(√(log N)) with P periodic` | Whether such an answer counts is a "dilemma" | — | analogy with Trollope–Delange | D:83 | can't-tell — speculative |

### 2.5 Section 4: new results O1–O5

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C058 | `META\|novelty of O1–O5\|elementary, possibly folklore; novelty search still owed (G38)` | Honest caveat on novelty | — | — | D:89 | looks-right |
| C059 | `FORMAL\|Opus142Vacuity.lean\|maxCard_add_le, maxCard_two_mul_le\|subadditivity, standard axioms` | r_k(M+N) ≤ r_k(M) + r_k(N) for the upstream maxCard | [K] | V | D:92; V:103–139 | looks-right — the script is plausible and its identifiers exist in 2026 Mathlib (V4); I did not re-run it |
| C060 | `STATUS\|dyadic telescoping identity\|paper proof` | ∏_{j<J} 2r(2^j)/r(2^(j+1)) = 2^J/r(2^J); each factor ≥ 1; Σ D_j = θ(2^J) | [P] | — | D:95–96 | looks-right — telescoping plus subadditivity |
| C061 | `COMPUTE\|E4 dyadic identity check\|exact for k = 3, 4, 5, 6 up to 2^7` | The identity is verified exactly | [X] | LAB E4 | D:96 | suspicious — for k = 5 the check stops at 2^6 (J = 6 in LR); and the identity holds for every positive sequence, so the check cannot fail |
| C062 | `STATUS\|OPUS142-O1 sparse-defect theorem\|paper proof` | #{j < J : r(2^(j+1)) ≤ (2−ε) r(2^j)} ≤ 2θ(2^J)/ε ≪ J^(1/⌈log₂ k⌉)/ε; O(√J/ε) for k = 3 | [P] | O'Bryant | D:98 | looks-right — each bad j has D_j ≥ −log(1−ε/2) ≥ ε/2 |
| C063 | `STATUS\|OPUS142-O1 log-density form\|paper proof` | B_ε = {N : r(2N) ≤ (2−ε) r(N)} has logarithmic density 0, with Σ_{N≤X, N∈B_ε} 1/N ≪ ε^(−1)(log X)^(1/⌈log₂ k⌉) | [P] | — | D:100–102 | looks-right — the parity errors are controlled by r(M+1) ≤ r(M)+1 and r(M) ≥ √M |
| C064 | `META\|lower bound r(M) ≥ √M\|attributed to Salem–Spencer` | Used to absorb the parity errors | [P] | Salem–Spencer | D:100 | suspicious — true, but the elementary base-3 bound M^(log₃ 2) is Erdős–Turán (1936); the attribution is loose |
| C065 | `STATUS\|Raghavan's bound forces Σ_{N≤X} D(N)/N ≥ c(log X)^(1/6−o(1))\|paper proof` | Imperfect doubling is common enough to matter | [P] | Raghavan | D:104 | looks-right |
| C066 | `HYP\|O2 regular-variation gate\|if r_k ~ f with f(λN)/f(N) → λ, then r_k(λN)/r_k(N) → λ` | Applies to every proposed formula of the form N·L(N) with L slowly varying | [P] | — | D:107 | looks-right — immediate |
| C067 | `HYP\|H1: r_k(2N)/r_k(N) → 2\|open; "apparently new as a named target"` | Necessary for every "natural" answer | open | — | D:108 | looks-right that it is open; can't-tell on novelty |
| C068 | `HYP\|refutation route\|liminf r_k(2N)/r_k(N) < 2 kills every regularly varying formula` | A route to a negative resolution | — | — | D:109 | looks-right |
| C069 | `COMPUTE\|E3 doubling, k=3\|mean ratio 1.60 on N ∈ [53,105], minimum 1.5; small N looks like N^0.68` | "Uncanny" pre-asymptotic behaviour | [X] | LAB E3 | D:110 | looks-right — matches LR; log₂ 1.60 ≈ 0.68 |
| C070 | `HYP\|Behrend sawtooth is compatible with regular variation\|H1 does not exclude a factor P(√(log N))` | Oscillation in √(log N) is allowed | — | — | D:111 | looks-right |
| C071 | `STATUS\|OPUS142-O3: r₃ = o(r_k) for every k ≥ 65\|paper proof from literature` | Raghavan's exponent 1/6 − o(1) beats O'Bryant's 1/n once n ≥ 7 | [P from L] | Raghavan; O'Bryant | D:114 | looks-right — the arithmetic checks (⌈log₂ 65⌉ = 7) |
| C072 | `STATUS\|O3 using Bloom–Sisask's 1/9 alone\|gives k ≥ 513` | Weaker version of O3 | [P] | Bloom–Sisask | D:114 | looks-right (n ≥ 10 ⇔ k ≥ 513) |
| C073 | `STATUS\|O3 unlock table\|β > 1/m gives r₃ = o(r_k) for all k ≥ 2^(m−1)+1` | Thresholds 65 / 33 / 17 / 9 / 5 | [P] | — | D:116–122 | looks-right |
| C074 | `STATUS\|limit of the O3 method\|at best r₃ = o(r₅), which needs β > 1/3; β > 1/2 is impossible` | Behrend caps β at 1/2 | [P] | Behrend | D:122 | looks-right |
| C075 | `META\|G47 correction\|first-draft unlock table was off by one; fixed` | Self-reported error | error log | — | D:122, D:266 | looks-right |
| C076 | `HYP\|shape barrier\|r₃/r₄ → 0 needs constant-level control` | Both lower bounds have the shape exp(−C√(log N)) | — | Behrend; Rankin | D:124 | looks-right |
| C077 | `HYP\|power-of-two transitions\|r_k/r_{k+1} → 0 by exponent comparison only at k = 2^(n−1)` | e.g. 4 vs 5 needs β₄ > 1/3; 8 vs 9 needs β₈ > 1/4 | — | — | D:124 | looks-right — relative to the known lower-bound shapes |
| C078 | `META\|OpenAI ε_k\|not explicit, so useless for O3-type comparisons` | — | — | OpenAI preprint | D:124 | looks-right — the preprint says the exponent is not optimized |
| C079 | `STATUS\|OPUS142-O4 step-bounded sandwich\|paper proof plus data` | max_M r(M)/(M+D) ≤ δ_k(D) ≤ r((k−1)D+1)/((k−1)D+1) | [P]+[X] | Codex `finite_range.py` | D:127–128 | looks-right — the window argument and the periodisation argument are both valid |
| C080 | `STATUS\|O4 corollary\|δ_k(D) ≍ r_k(D)/D within a factor 2k/(k−1)` | Via subadditivity | [P] | — | D:129 | looks-right — valid; the actual ratio is at most 2 + 2/((k−1)r(D)) |
| C081 | `META\|O4 consequence\|step-bounded asymptotics are exactly as hard as the order of magnitude of r_k` | A faithful proxy, not a shortcut | [P] | — | D:129 | looks-right |
| C082 | `COMPUTE\|OPUS142-O5 non-nesting\|unique optimal 8-set in [1,14] extends to at most 9 in [1,28] (r₃(28)=11); for [1,20] (optimum 9) best completion is 12 vs r₃(40)=15` | Optimal sets at scale m do not extend optimally to 2m | [X] | Codex `half_extension.py` (re-run) | D:132 | looks-right — HE rows m = 14 (1 optimal half) and m = 20 (2 optimal halves) |
| C083 | `HYP\|O5 inference\|greedy or inductive constructions cannot be asymptotically optimal` | "Fits the parameter-switching picture" | [X] (implied) | — | D:132 | likely-wrong as stated — unsupported from N ≤ 40; the same data nest optimally at k = 3, m = 18 and 19, and in every k = 5 row |

### 2.6 Section 5: formal-statement audit F1–F10

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C084 | `FORMAL\|142.lean\|erdos_142, isTheta, three\|tautological when answer := r (hole)` | F1 | [K] | V | D:140 | looks-right — but documented design (V2) |
| C085 | `FORMAL\|142.lean\|erdos_142.variants.lower\|misnamed (bug)` | F2: it states an upper bound, o(N/log N) | — | upstream file | D:141 | suspicious — a naming nit; the docstring is explicit, so "bug" overstates it |
| C086 | `FORMAL\|142.lean\|erdos_142\|no k ≥ 3 guard (issue)` | F3: maxCard 0 N = maxCard 1 N = N, and r₂ = 1 | — | upstream | D:142 | looks-right — V1; upstream itself proves `maxCard_zero` and `maxCard_one` (V3) |
| C087 | `FORMAL\|OpenAI Model.lean vs AP/Basic.lean\|extremalNumber vs maxCard\|agree only for k ≥ 2 (conflict)` | F4: for k ∈ {0,1} OpenAI gives 0 and upstream gives N | — | both libraries | D:143 | looks-right — at k = 0, HasAP holds vacuously so nothing is AP-free; at k = 1 only ∅ is (V9) |
| C088 | `FORMAL\|bridge OpenAI → 142.lean\|variants.lower\|closable for k ≥ 3, trivial for k = 2; no bridge yet (gap)` | F5: (log log N)^(1+η) implies o(N/log N) | — | — | D:144 | looks-right |
| C089 | `FORMAL\|OpenAI paper vs Lean\|fidelity\|Lean proves only the weaker statement (concern)` | F6; erdosproblems #3 phrases this correctly | — | openai/math; site #3 | D:145 | looks-right — V9 |
| C090 | `FORMAL\|formal-conjectures\|ratio question and rungs L3/L4\|not formalized (gap)` | F7 | — | — | D:146 | looks-right — absent from 142.lean (V1) |
| C091 | `META\|erdosproblems "Formalised statement? Yes"\|its content is vacuous (blindspot)` | F8 | — | site | D:147 | suspicious — the flag is accurate; the vacuity is the documented `@[question value]` convention, not a hidden flaw |
| C092 | `FORMAL\|OpenAI comparator config\|nanoda disabled, v4.34.1, no multi-kernel replay (concern)` | F9 | — | ErdosReciprocal.json | D:148 | looks-right — the JSON and V9 |
| C093 | `FORMAL\|142.lean\|TODO(firsching)\|known small-k upper bounds not yet added (gap)` | F10 | — | upstream | D:149 | looks-right — V1 |

### 2.7 Section 6: oscillation

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C094 | `CONSTRUCT\|base-3 digits {0,1} set ("Salem–Spencer set")\|count/N^(log₃ 2) is 1 at 3^j and 2^(1−log₃ 2) ≈ 1.2915 at 2·3^j` | So no C gives count ~ C·N^(log₃ 2); a log-periodic factor is unavoidable | [X] exact digit DP up to 3^30 | LAB E6 | D:155 | looks-right — exact. Classically this is the Erdős–Turán/Szekeres set; "Salem–Spencer" is used generically |
| C095 | `CONSTRUCT\|Behrend optimised over integer (d,m), N ≤ 10^10\|ratio to N exp(−2√(2 log 2)√(ln N)) lies in [2.45, 10.97] with 22 local maxima` | Oscillating normalised Behrend size | [N] | LAB E8 | D:156 | suspicious — the optimum is mostly m = 2 (a Hamming slice of the base-3 set, smaller than the full {0,1}-digit set), and B(N) is a step function, so a sawtooth after smooth normalisation is automatic |
| C096 | `HYP\|rate of Behrend parameter switching\|set by √(log N), hence a sawtooth in √(log N)` | — | [N] | — | D:156 | can't-tell — heuristic |
| C097 | `HYP\|oscillation of r_k\|if extremizers are Behrend-like at every scale, r_k/f can oscillate for every smooth f; nothing rules this out` | — | — | — | D:157 | can't-tell — speculative |
| C098 | `HYP\|subadditivity limits oscillation\|it forbids only oscillation that is fast in log N` | — | — | O1 | D:157 | looks-right — heuristic |
| C099 | `COMPUTE\|pre-asymptotic horizon\|separating (log N)^(1/2) from (log N)^(1/6) by a factor 10 needs N ≈ e^1000; data up to N = 211 can never settle #142` | — | [N] | E9 | D:158 | looks-right — arithmetic |

### 2.8 Section 7: portal tunnels

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C100 | `BOUND\|F₃ⁿ cap sets\|upper\|EllenbergGijswijt2017\|2.756ⁿ` | Cap-set upper bound | [R] | Ellenberg–Gijswijt | D:166 | looks-right |
| C101 | `BOUND\|F_pⁿ\|lower\|EHPS2024\|(cp)ⁿ with c > 1/2` | Finite-field lower bound | [L] | EHPS | D:166 | looks-right — V7 abstract |
| C102 | `META\|FunSearch\|AI-found cap-set constructions (Nature 2024)` | — | [R] | Nature 2024 | D:166 | looks-right |
| C103 | `META\|finite-field model\|lacks an asymptotic (base unknown); the polynomial method's power saving is impossible in ℤ because of Behrend` | — | — | — | D:166 | looks-right |
| C104 | `META\|ℤ_N versus [N] transfers\|lose constant factors, so useless for "~"` | — | — | — | D:167 | looks-right |
| C105 | `META\|ergodic theory\|compactness gives no constants, so it is structurally blind to L4–L6` | — | — | — | D:168 | looks-right — framing |
| C106 | `META\|higher-order Fourier analysis\|the LSS inverse theorem and OpenAI's "triangular polynomial cells" are upper-bound engines only` | — | — | PAP | D:169 | looks-right — PAP uses "triangular polynomial cells" |
| C107 | `BOUND\|number of k-AP-free subsets\|BaloghLiuSharifzadeh2017\|2^O(r_k(n)) for infinitely many n` | Cameron–Erdős-type counting | [L] | IMRN 2017 | D:170 | looks-right (from memory) |
| C108 | `HYP\|"infinitely many n" in BLS reflects irregularity of r_k\|"our reading; verify"` | — | — | — | D:170 | can't-tell |
| C109 | `META\|discrete scale invariance\|log-periodic corrections, analogous to Behrend's sawtooth in √(log N)` | — | — | — | D:171 | can't-tell — analogy |
| C110 | `META\|spherical codes and information theory\|2√(2 log 2) is an "entropy optimum"; EHPS beat it; the true constant is unknown` | — | — | — | D:172 | can't-tell — "entropy optimum" is vague; the EHPS part is right |
| C111 | `META\|#201\|G_k(N), with KSS showing R_k ≍ G_k; does R₃/G₃ → 1?` | Another "~"-type question with the same oscillation risk | — | — | D:173 | can't-tell |
| C112 | `META\|van der Waerden\|W(k) vs r_k; OpenAI companion vdW paper; uniformity in k is a blindspot (G27)` | — | [C] | PAP ref [37] | D:174 | looks-right — PAP:336 cites the companion paper |
| C113 | `VALUE\|r₃ exact to N = 211\|Cariboni; Ergezer 2026 arXiv:2606.04016 "witness-split" refinement` | Computation frontier | [L, OEIS citation] | OEIS; arXiv | D:175 | looks-right — V8; Ergezer leaves r₃(212) ∈ {43, 44} |
| C114 | `META\|logic\|"formula" as definability (Hardy field, o-minimal exp-log); a negative #142 could say r_k is not asymptotic to any exp-log function` | — | — | — | D:176 | looks-right — framing |
| C115 | `META\|AI ecosystem\|~hundreds of OpenAI 2026 "solutions" (Hadwiger counterexample, VP ≠ VNP, …); AI agents swarm erdosproblems; verification is the bottleneck` | — | [C] | — | D:177 | can't-tell — V10 confirms 730 manuscripts in 375 families; the named examples are unverified |

### 2.9 Section 8: lenses

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C116 | `HYP\|opposite: no asymptotic exists (Leng)\|negative versions are well-posed and equally open` | — | — | — | D:185 | looks-right |
| C117 | `HYP\|opposite: r₃/r₄ does not tend to 0\|possible if the 3- and 4-AP extremal constants coincide; data drift 0.75 → 0.57 is inconclusive` | — | [X] | E7 | D:186 | looks-right |
| C118 | `META\|distorted variants\|ℤ_N, step-bounded APs, consecutive-element APs ("false even for k=3, per Bloom on #3"), d < 0, {0..N−1}; only translation and reflection are harmless for "~"` | — | — | Bloom on #3 | D:187 | can't-tell — the Bloom note is unverified and "d < 0 (same)" is unclear |
| C119 | `META\|prize inversion\|$1000 for #142 vs $5000 for #3; prize is not a difficulty proxy` | — | — | site | D:188 | looks-right — the site makes the same remark |
| C120 | `FORMAL\|degenerate cases\|k = 0, 1, 2 degenerate; empty set; vacuous Lean` | — | — | F1, F3, F4 | D:189 | looks-right |
| C121 | `GAP\|uniformity\|one formula uniform in k, or k growing with N, is unexplored (G27)` | — | — | — | D:190 | looks-right as a gap |
| C122 | `META\|uncanny valley\|small-N data mimic N^0.68 and a doubling ratio of 1.6; any curve fit to OEIS data is meaningless for #142` | — | — | E3 | D:191 | looks-right |
| C123 | `META\|illogical\|an asymptotic formula with no notion of admissible formula` | Duplicate of C053 | — | — | D:192 | looks-right |
| C124 | `META\|"psycho/creepy" lens\|the AI swarm (11 working-on users, suspended comments, mass AI preprints) makes provenance discipline mandatory` | — | — | — | D:193 | suspicious — speculative characterisation of identifiable users |
| C125 | `META\|recursive self-awareness\|the dossier is itself pre-asymptotic: it can map but not cross L2 → L6` | — | — | — | D:194 | looks-right |

### 2.10 Section 9: reduction ladder

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C126 | `META\|parent target ill-posed\|so a Lean glue theorem H1 → … → Target would be meaningless` | — | — | F1 | D:200 | looks-right |
| C127 | `FORMAL\|H0 subadditivity\|done` | Same as C059 | [K] | V | D:204 | looks-right |
| C128 | `GAP\|H0′ dyadic identity and O1 in Lean\|Lean is next; needs Real.log or a multiplicative form` | — | [P] | — | D:205 | looks-right |
| C129 | `HYP\|H1 regular variation\|OPEN` | Same as C067 | open | — | D:206 | looks-right |
| C130 | `HYP\|H2: β₃ exists\|OPEN` | — | open | — | D:207 | looks-right |
| C131 | `STATUS\|H3: r₃ = o(r₆₅)\|true from the literature; formalising it needs Raghavan and O'Bryant in Lean (heavy)` | — | [P from L] | — | D:208 | looks-right |
| C132 | `GAP\|H4 bridge: OpenAI QuantitativeDensityTheorem ⇒ variants.lower\|feasible once the OpenAI library is built; definitions agree for k ≥ 2` | — | — | — | D:209 | looks-right — note this theorem is outside the comparator challenge |
| C133 | `HYP\|H5 negative #142: some k has r_k not asymptotic to any Hardy-field function\|OPEN (needs a definition first)` | — | open | — | D:210 | looks-right |
| C134 | `META\|tagging\|every node tagged REDUCTION_ONLY; the parent problem remains open` | — | — | — | D:212 | looks-right |

### 2.11 Section 10: gap ledger (one row per item; faithful text in §6)

| ID | Claim key | Claim (short) | Their class | Location | Flag — reason |
|---|---|---|---|---|---|
| C135 | `GAP\|meaning of "asymptotic formula"\|undefined; tautology r ~ r` | G01 | hole | D:220 | looks-right — duplicate of C053 |
| C136 | `GAP\|142.lean vacuity\|answer := r trivialises the statement [K]` | G02 | hole | D:221 | looks-right — duplicate of C084 (documented design) |
| C137 | `GAP\|variants.lower name\|misnamed` | G03 | bug | D:222 | suspicious — duplicate of C085 |
| C138 | `GAP\|k-guard\|no k ≥ 3 guard in erdos_142` | G04 | issue | D:223 | looks-right — duplicate of C086 |
| C139 | `GAP\|extremal-function conflict\|OpenAI and upstream disagree at k ≤ 1` | G05 | conflict | D:224 | looks-right — duplicate of C087 |
| C140 | `GAP\|bridge\|nothing closes variants.lower from the OpenAI Lean` | G06 | gap | D:225 | looks-right |
| C141 | `GAP\|paper versus Lean fidelity\|mismatch` | G07 | concern | D:226 | looks-right |
| C142 | `GAP\|OpenAI replay\|no independent multi-kernel replay; nanoda disabled` | G08 | concern | D:227 | looks-right |
| C143 | `GAP\|OpenAI review\|the 198-page proof is unrefereed; no independent expert check reported` | G09 | concern | D:228 | looks-right as of the corpus date |
| C144 | `GAP\|ratio question\|not formalised` | G10 | gap | D:229 | looks-right |
| C145 | `GAP\|site "formalised" flag\|its content is vacuous` | G11 | blindspot | D:230 | suspicious — duplicate of C091 |
| C146 | `GAP\|order of magnitude\|unknown for every k ≥ 3 (L5)` | G12 | problem | D:231 | looks-right |
| C147 | `GAP\|existence of β₃\|unknown (L3)` | G13 | problem | D:232 | looks-right |
| C148 | `GAP\|range of β₃\|1/6 ≤ β₃ ≤ 1/2` | G14 | problem | D:233 | looks-right |
| C149 | `GAP\|explicit exponent for k ≥ 4\|no Kelley–Meka-type bound with an explicit exponent` | G15 | problem | D:234 | looks-right — OpenAI's ε_k is not explicit |
| C150 | `GAP\|OpenAI ε_k\|not explicit` | G16 | gap | D:235 | looks-right |
| C151 | `GAP\|H1 regular variation\|open` | G17 | problem | D:236 | looks-right |
| C152 | `GAP\|periodic factors\|do P(√(log N)) factors count as a "formula"?` | G18 | dilemma | D:237 | looks-right (meta) |
| C153 | `GAP\|negative answer\|rarely considered (Leng)` | G19 | blindspot | D:238 | looks-right |
| C154 | `GAP\|r₃/r₄ → 0\|blocked by the shape barrier` | G20 | problem | D:239 | looks-right |
| C155 | `GAP\|non-power-of-two ratios\|need constant-level precision` | G21 | problem | D:240 | looks-right |
| C156 | `GAP\|4-AP versus 3-AP constructions\|is any 4-AP-free construction strictly better than r₃'s?` | G22 | gap | D:241 | looks-right as an open question |
| C157 | `GAP\|small-N data\|pre-asymptotic: doubling ratio 1.6 instead of 2` | G23 | blindspot | D:242 | looks-right |
| C158 | `GAP\|computational horizon\|N ≈ e^1000` | G24 | blindspot | D:243 | looks-right |
| C159 | `GAP\|extremizers do not nest\|so inductive constructions fail` | G25 | issue | D:244 | suspicious — "fail" overreaches (see C083) |
| C160 | `GAP\|Behrend sawtooth\|possibly present in r_k itself` | G26 | concern | D:245 | can't-tell — see C095 and C097 |
| C161 | `GAP\|uniformity in k; regime k = k(N)\|unexplored` | G27 | gap | D:246 | looks-right |
| C162 | `GAP\|[N] ↔ ℤ_N transfer\|no exact-constant transfer theorem` | G28 | gap | D:247 | looks-right |
| C163 | `GAP\|ergodic and compactness methods\|structurally incapable of L4–L6` | G29 | blindspot | D:248 | looks-right — framing |
| C164 | `GAP\|finite-field analogue\|no asymptotic; base unknown` | G30 | problem | D:249 | looks-right |
| C165 | `GAP\|prize values\|$1000 / $5000 / $10000 inconsistent` | G31 | conflict | D:250 | looks-right — the site already notes this |
| C166 | `GAP\|O1 natural density\|only logarithmic density is proved` | G32 | issue | D:251 | looks-right |
| C167 | `GAP\|monotonicity of r_k(N)/N\|is it eventually monotone along some explicit sequence? (unknown)` | G33 | gap | D:252 | **likely-wrong** — subadditivity gives r(mN) ≤ m·r(N), so r_k(N)/N is non-increasing along every divisibility chain such as N·2^j. This is exactly their own "each factor ≥ 1" (O1, E4) |
| C168 | `GAP\|interaction with #201\|no joint analysis exists` | G34 | gap | D:253 | can't-tell |
| C169 | `GAP\|Kelley–Meka or Raghavan in Lean\|absent from Mathlib (LeanAPAP status not checked)` | G35 | gap | D:254 | can't-tell — LeanAPAP status unchecked |
| C170 | `GAP\|lab-note constant\|1.2920 corrected to 1.2915` | G36 | error | D:255 | looks-right — 2^(1−log₃ 2) = 1.29152 |
| C171 | `GAP\|moving targets\|the Codex certificate set changed during the session` | G37 | concern | D:256 | looks-right |
| C172 | `GAP\|novelty search for O1–O5\|not done` | G38 | gap | D:257 | looks-right |
| C173 | `GAP\|EHPS exact constant\|not verified from the PDF` | G39 | concern | D:258 | looks-right |
| C174 | `GAP\|O'Bryant formula\|verified from a secondary summary only` | G40 | concern | D:259 | looks-right |
| C175 | `GAP\|lower-bound analogue of Raghavan's iteration\|wholly absent` | G41 | gap | D:260 | looks-right |
| C176 | `GAP\|heuristic model predicting β₃\|none; "Behrend is sharp" is folklore` | G42 | blindspot | D:261 | looks-right |
| C177 | `GAP\|variants.three\|redundant with erdos_142 3` | G43 | issue | D:262 | looks-right |
| C178 | `GAP\|BLS reading\|"infinitely many n" ⇒ irregularity is unverified` | G44 | concern | D:263 | looks-right as a concern |
| C179 | `GAP\|multi-agent overlap\|Astra, Fable, Neon and OpenCode may duplicate O1–O5` | G45 | dilemma | D:264 | looks-right |
| C180 | `GAP\|fake formal proofs\|the vacuity makes fake "formal proofs" trivial to produce` | G46 | blindspot | D:265 | looks-right |
| C181 | `GAP\|O3 table\|first draft was off by one; corrected` | G47 | error | D:266 | looks-right |

### 2.12 Sections 11–15: coordination, Lean artifacts, lab table, boundaries, sources

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C182 | `META\|claim IDs\|OPUS142-O1…O5, F1…F10, G01…G46` | Naming scheme for citation | — | — | D:272 | suspicious — the ledger runs to G47 |
| C183 | `META\|dedup rule\|claims are duplicates if equivalent after normalising (k ≥ 2, [1,N], d > 0); keep the strongest label K > X > P > L > C > R` | — | — | — | D:273 | looks-right (methodology) |
| C184 | `META\|red flags\|check F1 vacuity first; distrust OEIS curve fits, paper bounds cited as Lean-verified, and ℤ_N transfers for "~"` | — | — | — | D:274 | looks-right |
| C185 | `META\|lane split\|suggested tasks for Astra, Fable, Neon and OpenCode` | Protocol suggestion (treated as data) | — | — | D:275 | n/a (protocol data) |
| C186 | `FORMAL\|Opus142Vacuity.lean\|definitions\|verbatim copy of upstream (Apache-2.0, b33be91)` | — | — | formal-conjectures | D:281; V:4–9 | looks-right in substance (V3) — not byte-verbatim: namespace changed and dot notation made explicit |
| C187 | `FORMAL\|Opus142Vacuity.lean\|build\|lake env lean inside a local formal-conjectures checkout (Lean v4.33.1, pinned Mathlib)` | — | — | — | D:282 | looks-right — V1 confirms toolchain v4.33.1; the local run is not reproducible by me |
| C188 | `FORMAL\|Opus142Vacuity.lean\|#print axioms\|five theorems use only propext, Classical.choice, Quot.sound; exit 0; zero warnings` | — | [K] | lean_output.txt | D:285–292; lean_output.txt:1–7 | looks-right — consistent with the source; not re-run |
| C189 | `FORMAL\|Opus142Vacuity.lean\|proof hygiene\|no sorry, admit, native_decide or axiom in proof code` | — | — | — | D:293 | looks-right — grep confirms; "sorry" appears only in a doc comment |
| C190 | `FORMAL\|TamperMustFail.lean\|N ~ 2N via IsEquivalent.refl\|rejected (type mismatch, exit 1)` | Negative control | [K] | tamper_output.txt | D:294; T:10–12 | looks-right — but it tests the elaborator, not the definitions |
| C191 | `FORMAL\|Opus142Vacuity.lean\|kernels\|single kernel only; six-kernel replay not done` | — | — | — | D:295 | looks-right (honest) |
| C192 | `META\|standards deviation\|Mathlib + v4.33.1 instead of the zero-Mathlib v4.35.0 six-kernel standard; a sovereign port and replay are owed before any release` | — | — | — | D:297–298 | looks-right — but the folder was in fact released publicly the same night |
| C193 | `COMPUTE\|E1 independent exact solver\|matches OEIS for r₃ ≤ 58, r₄ ≤ 40, r₅ ≤ 34, r₆ ≤ 30; 0 mismatches` | — | [X] | LAB | D:306; LS:2 | looks-right |
| C194 | `COMPUTE\|E2 subadditivity and 1-Lipschitz\|hold on all OEIS data` | — | [X] | b-files | D:307; LS:4 | looks-right — 0 violations |
| C195 | `COMPUTE\|E3 r₃ doubling\|exact doubling only at N = 1, 3, 7, 8; upper-half mean 1.60, minimum 1.5` | — | [X] | LAB | D:308 | looks-right (LR) |
| C196 | `COMPUTE\|E3 r₄, r₅, r₆ doubling\|exact doubling at {1,4,5}; at {1,2,5,6,7,10,22,23,32,35,47,48}; at {1,2,6,7,11,12,13}; upper-half means 1.72, 1.89, 1.88` | In LR only, not in the dossier text | [X] | LAB | LR E3 | looks-right |
| C197 | `COMPUTE\|E4 dyadic identity\|k=3: product 4 = 128/32; k=4: 128/53; k=5: 16/11 (up to 2^6); k=6: 128/87` | — | [X] | LAB | D:309; LR E4 | looks-right — identity is tautological |
| C198 | `COMPUTE\|E5 log-density of ε-bad doubling\|still large in the data range` | k = 3: 0.29 / 0.65 / 0.69 for ε = 1/2, 1/4, 1/10 | [X] | LAB | D:310; LR E5 | looks-right |
| C199 | `COMPUTE\|E6 base-3 {0,1} set\|ratio exactly 1 at 3^j and 2^(1−α) at 2·3^j (j = 30 checked); grid liminf ≈ 1.000, limsup ≈ 1.542` | — | [X] | LAB | D:311; LR E6 | looks-right — the true sup 2^α ≈ 1.5486 is attained at N = (3^(j+1)+1)/2; the corpus never claims otherwise |
| C200 | `COMPUTE\|E7 consecutive ratios\|r₃/r₄ falls 0.75 → 0.57 (N ≤ 142); r₄/r₅ ≈ 0.69–0.79; r₅/r₆ ≈ 0.87–0.95` | — | [X] | LAB | D:312 | suspicious — the quoted ranges are those of every-20th samples; the actual minima are 0.656 and 0.800 (LR) |
| C201 | `COMPUTE\|E8 optimised Behrend\|22 local maxima; range 2.45–10.97; 383 (d,m) pairs` | — | [N] | LAB | D:313; LR E8 | looks-right as computed; suspicious as interpreted (see C095) |
| C202 | `COMPUTE\|E9\|θ₃(N)/√(ln N) rises 0.42 → 0.69 for N ≤ 211; cannot discriminate exponents` | — | [N] | LAB | D:314 | looks-right |
| C203 | `COMPUTE\|E10\|O4 sandwich holds on all 24 Codex certificates` | — | [X] | Codex certificates | D:315 | looks-right — LR `all_hold` = true |
| C204 | `COMPUTE\|audit of Codex finite_range.py verify\|passes` | — | [X] | Codex | D:316 | can't-tell — no log in the corpus |
| C205 | `COMPUTE\|audit of half_extension.py re-run\|byte-identical (SHA-256 edf5b8fb…)` | — | [X] | Codex | D:316 | looks-right — I confirmed the hash equality |
| C206 | `META\|class A\|open literature questions answered: none` | — | — | — | D:322 | looks-right |
| C207 | `META\|class B\|new theorems O1, O3, O4: elementary, possibly folklore` | — | — | — | D:323 | looks-right |
| C208 | `META\|class D\|refutations: none of the mathematics; at statement level F1 (vacuity) and F2 (naming bug)` | — | — | — | D:325 | suspicious — F1 is a documented convention and F2 a naming nit |
| C209 | `META\|class E\|known result formalised: subadditivity against upstream definitions` | — | — | — | D:326 | looks-right |
| C210 | `META\|AI disclosure\|all text, code and Lean drafted by Claude Opus 5.5 via Antigravity; no DOIs, reviews or submissions fabricated` | — | — | — | D:329 | looks-right — no DOIs present; external claims are labelled |
| C211 | `META\|primary sources\|erdosproblems pages, formal-conjectures files, openai/math, arXiv API and OEIS, "SHA-256 in MANIFEST.sha256"` | — | — | — | D:331–336 | suspicious — the manifest hashes only 21 local files; the web pages, formal-conjectures files, Model.lean and arXiv abstracts are not captured |
| C212 | `META\|openai/math commit\|3344da59991ed94f9ba711217b29c1d760badfa6` | Source of the preprint and the Lean files | — | — | D:334 | looks-right — V9 and V10 fetched at this commit |

### 2.13 Claims inside the Lean, lab and source files

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C213 | `FORMAL\|Opus142Vacuity.lean\|purpose\|literal erdos_142 becomes a one-line theorem with answer := r k; all content lives in an informal convention` | — | — | — | V:11–15 | looks-right — agrees with formal-conjectures CONTRIBUTING (V2) |
| C214 | `FORMAL\|Opus142Vacuity.lean\|erdos_142_with_tautological_answer\|reflexivity` | r ~ r by `IsEquivalent.refl` | [K] | — | V:40–42 | looks-right — holds for every function; independent of r's definition |
| C215 | `FORMAL\|Opus142Vacuity.lean\|erdos_142_exists_answer\|trivial existential` | ∃ f, r ~ f | [K] | — | V:45–47 | looks-right |
| C216 | `FORMAL\|Opus142Vacuity.lean\|erdos_142_isTheta_with_tautological_answer\|reflexivity` | r =Θ r | [K] | — | V:50–52 | looks-right |
| C217 | `FORMAL\|Opus142Vacuity.lean\|isAPOfLengthFree_zero\|trivial lemma labelled a "negative control"` | IsAPOfLengthFree s 0; upstream maxCard 0 N = N | — | — | V:54–59 | suspicious — not a negative control; it duplicates upstream `Set.isAPOfLengthFree_zero` (V3) |
| C218 | `FORMAL\|Opus142Vacuity.lean\|free_mono\|AP-freeness passes to subsets` | — | — | — | V:63–65 | looks-right |
| C219 | `FORMAL\|Opus142Vacuity.lean\|maxCard_bdd, card_le_maxCard\|sizes bounded by N; every AP-free subset has card ≤ maxCard` | — | — | — | V:67–76 | looks-right |
| C220 | `FORMAL\|Opus142Vacuity.lean\|free_shift\|translating a set of naturals all greater than M down by M preserves AP-freeness` | — | — | — | V:78–101 | looks-right — uses `Set.mem_ofPred_eq`, which exists in post-2026-07 Mathlib (V4) |
| C221 | `FORMAL\|TamperMustFail.lean\|docstring\|this file MUST FAIL` | — | — | — | T:1–5 | looks-right |
| C222 | `META\|erdos142_lab.py conventions\|every computation exact unless the function name ends in _numerical` | — | — | — | LAB:3–4 | suspicious — E6 mixes exact checks into a `_numerical` function, and E3/E7 summaries are floats (minor) |
| C223 | `COMPUTE\|exact_r pruning\|uses r(len) for every shorter suffix (translation invariance)` | — | — | — | LAB:59–64 | looks-right |
| C224 | `META\|E10 docstring\|"Proof of the sandwich is in DOSSIER section 7"` | — | — | — | LAB:307 | likely-wrong — the proof is in §4 (O4); §7 is the portal table |
| C225 | `META\|E9 comment\|at N ≤ 211 any exponent in (0,1) fits after choosing a constant` | — | — | — | LAB:298–301 | looks-right |
| C226 | `META\|run command\|uv run --no-project --with numpy python erdos142_lab.py` | — | — | — | LAB:17 | looks-right — numpy version unpinned |
| C227 | `FORMAL\|ComparatorChallenges/ErdosReciprocal.lean\|ReciprocalProgressionTheorem\|∀ A, ¬Summable(1/n over A) → ∀ k, HasAP A k` | Challenge statement, left as `sorry` | third party | openai/math | sources/…ErdosReciprocal.lean:7–32 | looks-right — the Erdős #3 statement (k ≤ 2 trivial) |
| C228 | `FORMAL\|ErdosReciprocal.json\|comparator scope\|only OAI.Erdos3.manuscriptReciprocalProgressionTheorem; standard axioms; nanoda disabled` | — | third party | openai/math | sources/…ErdosReciprocal.json:1–14 | looks-right |
| C229 | `FORMAL\|openai Results/Conclusions.lean\|manuscript_main_theorems\|QuantitativeDensityTheorem ∧ ReciprocalProgressionTheorem` | Library-level claim | third party [C] | openai/math | sources/openai_Results_Conclusions.lean:26–39 | can't-tell — not built |
| C230 | `FORMAL\|openai Results/Reciprocal.lean\|dyadic summation\|summable Σ r_k(2^m)/2^m implies HasAP` | — | third party | openai/math | sources/openai_Results_Reciprocal.lean:20–90 | looks-right — standard dyadic argument |
| C231 | `FORMAL\|openai Results/Basic.lean\|helpers\|extremalNumber monotone; translation and affine invariance lemmas` | — | third party | openai/math | sources/openai_Results_Basic.lean | looks-right |
| C232 | `BOUND\|k≥3\|upper\|OpenAI2026\|Thm 1.1 and Cor 1.2 (Erdős #3)` | The paper's headline results | [C] | OpenAI preprint | PAP:147–171 | can't-tell — unrefereed 198-page proof |
| C233 | `META\|OpenAI preprint\|no improvement of the three-term exponent is claimed` | — | third party | — | PAP:243–245 | looks-right as a statement of their claim |
| C234 | `META\|OpenAI preprint\|cites Raghavan 2603.27045v3 (15 May 2026) for r₃ ≤ N exp(−(log N)^(1/6−o(1)))` | — | third party | — | PAP:221–222, PAP:9742 | looks-right — V6 |
| C235 | `BOUND\|van der Waerden\|lower\|OpenAI2026 companion\|W_r(k) > exp((log r)^2/(64 log 2)) for r ≥ 256` | — | [C] | companion paper [37] | PAP:336–337 | can't-tell |

### 2.14 Data

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C236 | `VALUE\|r_3(N) for N = 0..211\|OEIS A003002; r₃(211) = 43` | — | [L] | OEIS | data/b003002.txt | looks-right — Ergezer confirms the 211 → 43 frontier (V8) |
| C237 | `VALUE\|r_4(N) for N = 1..142\|A003003; r₄(142) = 58, r₄(128) = 53, r₄(64) = 31` | — | [L] | OEIS | data/b003003.txt | looks-right — not externally re-checked |
| C238 | `VALUE\|r_5(N) for N = 1..115\|A003004; r₅(115) = 67, r₅(64) = 44, r₅(32) = 22` | — | [L] | OEIS | data/b003004.txt | looks-right |
| C239 | `VALUE\|r_6(N) for N = 1..147\|A003005; r₆(147) = 95, r₆(128) = 87, r₆(64) = 45` | — | [L] | OEIS | data/b003005.txt | looks-right |
| C240 | `VALUE\|r_3 at 14, 20, 28, 40\|8 (unique optimum), 9 (two optima), 11, 15` | — | [X]/[L] | OEIS + HE | D:132; HE | looks-right |
| C241 | `VALUE\|r_3 at 16, 32, 64, 128\|8, 13, 20, 32` | — | [L] | OEIS (E9, E4) | LR E4/E9 | looks-right |

### 2.15 Step-bounded densities (E10: one row per Codex certificate)

Each row gives δ_k(D) as taken from Codex `certificates.json`, then the sandwich lower_simple = r(D)/(2D) ≤ lower_best = max_M r(M)/(M+D) ≤ δ ≤ upper = r((k−1)D+1)/((k−1)D+1).
- Label: [X] (exact Fractions). Location: LR `E10_step_bounded_sandwich.rows` and LS:20.
- Flag for every row: **looks-right** — the sandwich arithmetic is consistent. The δ values are Codex's; this corpus did not recompute them.

| ID | Claim key | lower_simple ≤ lower_best ≤ δ ≤ upper |
|---|---|---|
| C242 | `DENSITY\|beta_3(D=1)=2/3` | 1/2 ≤ 2/3 ≤ 2/3 ≤ 2/3 |
| C243 | `DENSITY\|beta_3(D=2)=2/3` | 1/2 ≤ 4/7 ≤ 2/3 ≤ 4/5 |
| C244 | `DENSITY\|beta_3(D=3)=1/2` | 1/3 ≤ 1/2 ≤ 1/2 ≤ 4/7 |
| C245 | `DENSITY\|beta_3(D=4)=4/9` | 3/8 ≤ 4/9 ≤ 4/9 ≤ 5/9 |
| C246 | `DENSITY\|beta_3(D=5)=4/9` | 2/5 ≤ 8/19 ≤ 4/9 ≤ 6/11 |
| C247 | `DENSITY\|beta_3(D=6)=4/9` | 1/3 ≤ 2/5 ≤ 4/9 ≤ 7/13 |
| C248 | `DENSITY\|beta_3(D=7)=4/9` | 2/7 ≤ 8/21 ≤ 4/9 ≤ 8/15 |
| C249 | `DENSITY\|beta_3(D=8)=4/9` | 1/4 ≤ 4/11 ≤ 4/9 ≤ 8/17 |
| C250 | `DENSITY\|beta_3(D=9)=2/5` | 5/18 ≤ 8/23 ≤ 2/5 ≤ 8/19 |
| C251 | `DENSITY\|beta_3(D=10)=4/11` | 1/4 ≤ 1/3 ≤ 4/11 ≤ 3/7 |
| C252 | `DENSITY\|beta_3(D=11)=1/3` | 3/11 ≤ 8/25 ≤ 1/3 ≤ 9/23 |
| C253 | `DENSITY\|beta_3(D=12)=56/177` | 1/4 ≤ 4/13 ≤ 56/177 ≤ 2/5 |
| C254 | `DENSITY\|beta_3(D=13)=6/19` | 7/26 ≤ 8/27 ≤ 6/19 ≤ 11/27 |
| C255 | `DENSITY\|beta_4(D=1)=3/4` | 1/2 ≤ 3/4 ≤ 3/4 ≤ 3/4 |
| C256 | `DENSITY\|beta_4(D=2)=2/3` | 1/2 ≤ 2/3 ≤ 2/3 ≤ 5/7 |
| C257 | `DENSITY\|beta_4(D=3)=2/3` | 1/2 ≤ 8/13 ≤ 2/3 ≤ 4/5 |
| C258 | `DENSITY\|beta_4(D=4)=3/5` | 3/8 ≤ 4/7 ≤ 3/5 ≤ 9/13 |
| C259 | `DENSITY\|beta_4(D=5)=4/7` | 2/5 ≤ 8/15 ≤ 4/7 ≤ 5/8 |
| C260 | `DENSITY\|beta_4(D=6)=4/7` | 5/12 ≤ 1/2 ≤ 4/7 ≤ 12/19 |
| C261 | `DENSITY\|beta_5(D=1)=4/5` | 1/2 ≤ 4/5 ≤ 4/5 ≤ 4/5 |
| C262 | `DENSITY\|beta_5(D=2)=4/5` | 1/2 ≤ 16/21 ≤ 4/5 ≤ 8/9 |
| C263 | `DENSITY\|beta_5(D=3)=4/5` | 1/2 ≤ 8/11 ≤ 4/5 ≤ 11/13 |
| C264 | `DENSITY\|beta_5(D=4)=4/5` | 1/2 ≤ 16/23 ≤ 4/5 ≤ 14/17 |
| C265 | `DENSITY\|beta_5(D=5)=2/3` | 2/5 ≤ 2/3 ≤ 2/3 ≤ 16/21 |

### 2.16 Half-extension data and the E8 samples

| ID | Claim key | Claim (short) | Label | Source | Location | Flag — reason |
|---|---|---|---|---|---|---|
| C266 | `COMPUTE\|half-extension k=3\|best completion of an optimal half falls short of r₃(2m) at m ∈ {12,13,14,15,16,17,20}; equal at m ≤ 11 and m ∈ {18,19}` | Non-nesting profile | [X] (Codex script) | HE | HE rows k=3 | looks-right (data); see the table in §3.2 |
| C267 | `COMPUTE\|half-extension k=4\|non-nesting at m ∈ {13,15}; nests at every other m ≤ 16` | — | [X] | HE | HE rows k=4 | looks-right |
| C268 | `COMPUTE\|half-extension k=5\|no non-nesting for any m ≤ 14` | — | [X] | HE | HE rows k=5 | looks-right — not mentioned in the dossier; it weakens the O5 generalisation |
| C269 | `CONSTRUCT\|Behrend optimum B(N), sampled\|B(10³) = 20 (d=6, m=2); B(10⁷) = 4560 (d=10, m=3); B(10¹⁰) = 311304 (d=8, m=9)` | m = 2 is optimal at every sample up to 10^6.5 and again at 10^7.5 | [N] | LAB E8 | LR E8 `rows_every_10th` | looks-right as computed. B(10³) = 20 is below the 2^6 = 64 elements of the full base-3 {0,1}-digit set inside [0, 729) |

Total rows in the claim inventory: **269** (C001–C269).

---

## 3. Computations

### 3.1 What was run, according to their own docs and outputs

| Exp | What | Inputs | Outputs | Their verification | Reproducible? |
|---|---|---|---|---|---|
| E1 | Exact r_k(N) on {0..n−1} by bitmask branch-and-bound. When x is added, only APs ending at x are checked; pruning uses already-computed r(len) for the remaining suffix (translation invariance) | k = 3..6; N ≤ 58 / 40 / 34 / 30 | Value lists; 0 mismatches against OEIS | Comparison with the OEIS b-files | Yes — pure Python, deterministic; command at LAB:17 |
| E2 | Subadditivity r(m+n) ≤ r(m)+r(n) and 0 ≤ r(n)−r(n−1) ≤ 1 | All b-file data (r₃ ≤ 211, r₄ ≤ 142, r₅ ≤ 115, r₆ ≤ 147) | 0 violations for every k | Exact integer checks | Yes — needs only the saved b-files |
| E3 | Doubling ratios r(2N)/r(N) as Fractions | b-files, N ≤ max/2 | **k=3:** exact at 1, 3, 7, 8; minimum 5/4 (N = 5); upper-half mean 1.6008, upper-half minimum 1.5 (N = 104). **k=4:** exact at {1,4,5}; minimum 3/2; mean 1.7193. **k=5:** 12 exact values; minimum 18/11; mean 1.8863. **k=6:** exact at {1,2,6,7,11,12,13}; minimum 5/3; mean 1.8823 | Exact Fractions, float summaries | Yes |
| E4 | Telescoping product ∏ 2r(2^j)/r(2^(j+1)) compared with 2^J/r(2^J) | b-files; J = 7 for k = 3, 4, 6 and J = 6 for k = 5 | Holds: 4; 128/53; 16/11; 128/87. Each factor ≥ 1 (asserted) | Exact Fractions | Yes — the identity is tautological; only the factor ≥ 1 assertion is informative |
| E5 | Log-density of ε-bad doubling, ε = 1/2, 1/4, 1/10 | b-files | **k=3:** n_bad 15 / 97 / 101, log-density 0.291 / 0.649 / 0.694. **k=4:** 2 / 55 / 68, 0.124 / 0.562 / 0.701. **k=5:** 0 / 11 / 36, 0 / 0.251 / 0.448. **k=6:** 0 / 5 / 51, 0 / 0.147 / 0.518 | Fractions | Yes |
| E6 | Exact digit-DP count of numbers below N with base-3 digits in {0,1}, on the grid N = 3^(j+t), j = 8..21, t ∈ {0, 1/40, …, 1} | — | count(3^30) = 2^30 and count(2·3^30) = 2^31 exactly; closed form 2^(1−α) = 1.29152; grid liminf 1.0000, limsup 1.5422 | Exact integers plus float ratios | Yes |
| E7 | r_k/r_{k+1} for k = 3, 4, 5 | b-files | **r₃/r₄:** 0.75 at N = 20, falling to 0.569 at N = 142 (also the minimum). **r₄/r₅:** samples 0.6875–0.7857, minimum 0.656, end value 0.746. **r₅/r₆:** samples 0.9275–0.9524, minimum 0.800, end value 0.870 | Floats | Yes |
| E8 | Behrend construction: largest sphere count for d ∈ [2,15], digits 0..m−1, base 2m−1, via float64 FFT convolution rounded with `rint` | 383 (d,m) pairs; 141-point grid from 10^3 to 10^10 | Normalised ratio min 2.4538, max 10.9660, 22 local maxima; samples in §3.3 | Labelled [N] only | Yes — numpy version unpinned; rounding makes the counts robust |
| E9 | θ₃(N)/√(ln N) | N = 16, 32, 64, 128, 211 | 0.416, 0.484, 0.570, 0.629, 0.688 | Float | Yes |
| E10 | O4 sandwich on the Codex certificates | `../erdos142-codex-computation/certificates.json` (outside the corpus, not hashed) and the b-files | 24 of 24 rows hold (k = 3: D = 1..13; k = 4: D = 1..6; k = 5: D = 1..5) | Exact Fractions | Partly — depends on an external file that changes over time (their G37) |
| Audit A | Codex `finite_range.py verify` | Codex folder | "passes" | — | Not evidenced: no log in the corpus |
| Audit B | Re-run of Codex `half_extension.py` | — | `lab/half_extension_rerun.json` | Byte comparison with the Codex output | Yes — hash `EDF5B8FB…` equals that of the root `half_extension.json` |
| Lean L1 | `Opus142Vacuity.lean` via `lake env lean` in a local formal-conjectures checkout (b33be91, Lean v4.33.1, its pinned Mathlib) | — | `lean_output.txt`: five `#print axioms` lines with standard axioms only; `exit=0` | `#print axioms` plus a negative control | In principle — needs the checkout; the Mathlib revision is not recorded in the corpus |
| Lean L2 | `TamperMustFail.lean` | — | `tamper_output.txt`: `Type mismatch` at line 12:2; `exit=1` | Expected failure | Same as L1 |
| Capture | PDF-to-text extraction of the OpenAI preprint | PDF (1.51 MB) | 9,764 lines, 197 page markers (198 pages) | None recorded | Extraction tool unknown |

### 3.2 Half-extension data (Codex script output, re-run here)

Columns: m · r(m) · r(2m) · number of optimal sets in [1,m] · best completion in [1,2m] of any optimal half. An asterisk marks rows where an optimal half cannot be completed to an optimum.

- **k = 3:** 1·1·2·1·2; 2·2·3·1·3; 3·2·4·3·4; 4·3·4·2·4; 5·4·5·1·5; 6·4·6·4·6; 7·4·8·10·8; 8·4·8·25·8; 9·5·8·4·8; 10·5·9·24·9; 11·6·9·7·9; 12·6·10·25·9*; 13·7·11·6·9*; 14·8·11·1·9*; 15·8·12·4·10*; 16·8·13·14·12*; 17·8·13·43·12*; 18·8·14·97·14; 19·8·14·220·14; 20·9·15·2·12*.
- **k = 4:** 1·1·2·1·2; 2·2·3·1·3; 3·3·5·1·5; 4·3·6·4·6; 5·4·8·3·8; 6·5·8·2·8; 7·5·9·9·9; 8·6·10·4·10; 9·7·11·2·11; 10·8·12·1·12; 11·8·13·6·13; 12·8·14·32·14; 13·9·15·3·14*; 14·9·17·30·17; 15·10·18·2·16*; 16·10·18·45·18.
- **k = 5:** 1·1·2·1·2; 2·2·4·1·4; 3·3·5·1·5; 4·4·7·1·7; 5·4·8·5·8; 6·5·10·4·10; 7·6·12·3·12; 8·7·13·2·13; 9·8·15·1·15; 10·8·16·9·16; 11·9·16·6·16; 12·10·17·4·17; 13·11·18·2·18; 14·12·20·1·20.

### 3.3 E8 samples (one in ten grid points)

log₁₀N · B(N) · d · m · normalised ratio:
- 3.0 · 20 · 6 · 2 · 9.75
- 3.5 · 35 · 7 · 2 · 8.86
- 4.0 · 70 · 8 · 2 · 8.89
- 4.5 · 126 · 9 · 2 · 7.80
- 5.0 · 252 · 10 · 2 · 7.44
- 5.5 · 462 · 11 · 2 · 6.37
- 6.0 · 924 · 12 · 2 · 5.85
- 6.5 · 1716 · 13 · 2 · 4.91
- 7.0 · 4560 · 10 · 3 · 5.82
- 7.5 · 6435 · 15 · 2 · 3.62
- 8.0 · 12870 · 11 · 3 · 3.15
- 8.5 · 40830 · 10 · 4 · 4.32
- 9.0 · 71680 · 8 · 7 · 3.24
- 9.5 · 162360 · 9 · 6 · 3.12
- 10.0 · 311304 · 8 · 9 · 2.52

The overall downward drift reflects missing lower-order factors in the normaliser. The sawtooth comes from the step-function maximum over discrete (d,m).

### 3.4 Reproducibility summary

- **Python lab.** Deterministic and self-describing. It is not self-contained: E10 reads a sibling folder belonging to another agent, and that file was not hashed. The numpy and Python versions are not pinned.
- **Lean.** Reproducible only with an external checkout (formal-conjectures b33be91 and its Mathlib); there is no `lake-manifest` in the corpus. The logs are plain text with a hand-appended exit code, with no transcript of the build command. It was run on a single kernel.
- **Captures.** The 21 hashes match the working tree. A fresh clone will fail 6 of them because of line-ending normalisation (§1).

---

## 4. Unique contributions

These are things this corpus has that a careful literature dossier might lack.

1. **Kernel-checked (by their log) subadditivity against the upstream formal-conjectures definitions.** `maxCard_add_le` and `maxCard_two_mul_le`, with reusable helpers `free_mono`, `free_shift`, `card_le_maxCard` and `maxCard_bdd`. It is the only non-trivial formal artifact on #142 that is tied to the official `maxCard`.
2. **Cross-library definitional audit.**
   - F4: OpenAI's `extremalNumber` and upstream's `maxCard` disagree at k ∈ {0,1} (0 vs N) and agree for k ≥ 2. I verified this.
   - F3: the upstream statement has no `3 ≤ k` guard; only `variants.lower` has `1 < k`.
   - F6: the paper's bound and the Lean bound differ.
   - H4: the explicit bridge plan from OpenAI's `QuantitativeDensityTheorem` to `erdos_142.variants.lower`.
3. **A concrete vacuity witness and a negative control** for `@[question value]` statements. The point is by design, but it is a usable sanity check on "formal proof of #142" claims (their G46 and red flag (a)).
4. **O1: dyadic telescoping identity and a sparse-defect theorem.** Scales where doubling is bad have logarithmic density 0, with an explicit bound through O'Bryant. Conversely, Raghavan's bound forces Σ D(N)/N → ∞.
5. **O2: the regular-variation gate (H1).** r_k(2N)/r_k(N) → 2 is necessary for every "natural" answer, and the corpus gives an explicit route to refuting all regularly varying formulas.
6. **O3: r₃ = o(r_k) for every k ≥ 65** from Raghavan plus O'Bryant (k ≥ 513 from Bloom–Sisask alone). It comes with an exponent "unlock table" and the observation that, with known lower bounds, Erdős's consecutive-ratio question is reachable by exponent comparison only at power-of-two transitions.
7. **O4: the step-bounded density sandwich** linking the Codex δ_k(D) certificates to r_k: δ_k(D) ≍ r_k(D)/D within a factor 2k/(k−1), checked on 24 certificates. It shows that finite-range computations are a faithful proxy for the order of magnitude, not a shortcut.
8. **Independent exact solver** cross-checking OEIS (r₃ ≤ 58, r₄ ≤ 40, r₅ ≤ 34, r₆ ≤ 30), plus a full subadditivity and Lipschitz audit of all OEIS data.
9. **Doubling statistics and pre-asymptotic diagnostics.** Mean doubling ratio about 1.6 for k = 3; exact log-periodic witnesses for the base-3 {0,1} set; and the "N ≈ e^1000" horizon estimate.
10. **Well-posedness framing.** The consequence ladder L0–L6; explicit admissible-formula classes (Hardy field, exp-log, regularly varying); the negative-resolution target H5; and the "who decides" dilemma for periodic factors.
11. **Provenance captures with hashes** of OpenAI's comparator challenge (`enable_nanoda: false`), Lean library files, the preprint PDF and its text, and the OEIS b-files.
12. **A red-flag checklist for AI-produced claims on #142** (§11 item 3) and a claim-ID and dedup protocol for multi-agent work.

---

## 5. Suspected errors, overclaims and stale information

### 5.1 The Lean "vacuity" finding: what is proved, and would it compile?

**What the corpus claims** (D:14, D:81, D:140, D:281–295):
- the formal-conjectures statement becomes a tautology once its `sorry` answer is filled with `r k` ("we kernel-checked this");
- the definitions are verbatim upstream copies;
- the build used Lean v4.33.1 with local Mathlib;
- five `#print axioms` lines show only standard axioms;
- there is no `sorry` or `axiom`;
- the tamper control fails as expected;
- only one kernel was used.

**Upstream facts (V1–V3).**
- formal-conjectures `ErdosProblems/142.lean` at `b33be91` has:
  - `noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard` and `def erdos_142.answer (k : ℕ) : ℕ → ℝ := sorry`;
  - `@[category research open, question value, AMS 11] theorem erdos_142 (k : ℕ) : (fun N => (r k N : ℝ)) ~[atTop] erdos_142.answer k`;
  - `variants.lower (k : ℕ) (hk : 1 < k)`, stating o(N/log N);
  - `variants.isTheta (k : ℕ)` and `variants.three`, each with its own `answer := sorry`;
  - `-- TODO(firsching): at known upper bounds for small k`;
  - toolchain `leanprover/lean4:v4.33.1`.
- **CONTRIBUTING.md** (current main) says that for `@[question value]` problems the unknown is a `<theorem>.answer` definition declared with `sorry`. It says one can supply trivial answers that are not mathematically interesting, that proving the statement for a filled-in answer does not by itself mean the problem is solved, and that meaningfulness is outside the repository's scope.
- **`AP/Basic.lean`** defines the same four objects with the same bodies (in namespace `Set`, written with dot notation). It already proves `Set.isAPOfLengthFree_zero`, `maxCard_zero : maxCard 0 N = N` and `maxCard_one : maxCard 1 N = N`.

**What `Opus142Vacuity.lean` proves, if it compiles.** Everything lives in namespace `Opus142` and concerns *local copies* `IsAPOfLengthWith`, `IsAPOfLength`, `IsAPOfLengthFree`, `maxCard` and `r := maxCard`. Nothing from FormalConjectures is imported.

1. `erdos_142_with_tautological_answer (k) : (fun N => (r k N : ℝ)) ~[atTop] (fun N => (r k N : ℝ))`, proved by `IsEquivalent.refl`. This is reflexivity of `~`: it holds for every function and uses nothing about `r`. It is exactly upstream `erdos_142 k` with `erdos_142.answer k` replaced by `fun N => (r k N : ℝ)`.
2. `erdos_142_exists_answer (k) : ∃ f, (fun N => (r k N : ℝ)) ~[atTop] f`, with the function itself as witness.
3. `erdos_142_isTheta_with_tautological_answer (k)`, by `Asymptotics.isTheta_refl`. `variants.three` is not stated separately; it is item 1 at k = 3.
4. `isAPOfLengthFree_zero (s) : IsAPOfLengthFree s 0`. Its docstring calls it a "negative control", but it is a trivial positive lemma and duplicates an upstream one.
5. Helpers:
   - `free_mono`: AP-freeness passes to subsets;
   - `maxCard_bdd`: sizes are at most N;
   - `card_le_maxCard`;
   - `free_shift`: translating a set of naturals, all greater than M, down by M preserves AP-freeness.
6. `maxCard_add_le (k M N) : maxCard k (M+N) ≤ maxCard k M + maxCard k N` and `maxCard_two_mul_le (k M) : maxCard k (2*M) ≤ 2 * maxCard k M`. This is the only mathematically substantive content: subadditivity for every k, including the degenerate k = 0, 1, 2.

**Not proved:**
- anything about the upstream constant `Erdos142.erdos_142` itself (only a restatement of it);
- the dyadic identity and O1–O5, which remain paper or data results;
- any bridge to OpenAI.

`TamperMustFail.lean` shows only that `IsEquivalent.refl` cannot close `N ~ 2N`. That checks the elaborator, not the definitions.

**Is the vacuity a real finding?** Logically yes: any `@[question value]` statement of the form `f ~ answer` is closed by `answer := f`. But it is a known, documented property of how formal-conjectures encodes "find a formula" problems, which is why the problem carries `question value` and the project disclaims meaningfulness. The kernel check adds nothing beyond `IsEquivalent.refl`. So labelling it F1 "hole", F8/G11 "blindspot", and a "refutation" at statement level (§14 D) overstates it. The genuinely actionable formal points are F3, F4, F5/H4 and F6.

**Would it compile as written? Static reading: probably yes; residual risk moderate to low.**
- **Structure.** The header is a plain `/- … -/` comment before `import Mathlib`, which is allowed. The definitions are the upstream bodies with explicit application instead of dot notation, so they elaborate the same way. `variable {α} [AddCommMonoid α]` is included only in declarations that mention α.
- **Known identifiers.** These are standard Mathlib names (from my knowledge or from 2026 docs): `Asymptotics.IsEquivalent.refl`, `Asymptotics.isTheta_refl`, `ENat.card_congr`, `Equiv.Set.image`, `add_left_injective`, `Finset.card_le_card`, `Finset.coe_image`, `Finset.coe_filter`, `Finset.coe_subset`, `Finset.filter_subset`, `Finset.mem_filter`, `Finset.mem_Icc`, `Finset.mem_image`, `Finset.card_image_of_injOn`, `le_csSup`, `csSup_le'`, `Nat.sub_add_cancel`, `Nat.add_right_comm`, `two_mul`, `zero_le_one`.
- **Two names I did not recognise were checked (V4).** `Set.mem_ofPred_eq` is the rename of `Set.mem_setOf_eq` (the old name is deprecated since 2026-07-09). `Finset.card_filter_add_card_filter_not` is listed in 2026 Mathlib docs, though I did not see its signature. Both are consistent with a Mathlib newer than July 2026 under toolchain v4.33.1.
- **Fragile steps that static reading cannot settle:**
  - the exact goal after `simp only [Set.mem_image, Set.mem_ofPred_eq]` in `free_shift`: default simprocs could reshape the existentials before the `rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩` patterns run;
  - whether `Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)` matches the lemma's argument order;
  - `simp only at hxy` makes progress only on an unreduced β-redex (normal after `intro` on `Set.InjOn`);
  - `omega` must match the `Finset.filter` atoms of `hsplit`, `hA` and `hB` up to β-reduction and instances.
- **Logs.** The recorded logs are consistent with success: five `#print axioms` lines giving `[propext, Classical.choice, Quot.sound]`, then `exit=0`; the tamper run ends `exit=1` with the expected `Type mismatch` at `TamperMustFail.lean:12:2`.
- **Hygiene.** I found no `sorry`, `admit`, `native_decide` or `axiom` in proof code; the word "sorry" appears only in comments.
- **Verdict.** Probably compiles, but I did not verify it, and it was run on a single kernel only, as the corpus itself says.

### 5.2 Other suspected errors, overclaims and stale items

| # | Item | Evidence | Severity |
|---|---|---|---|
| S1 | The vacuity is framed as the "biggest conceptual hole" and a "blindspot", and the [K] label suggests significance | §5.1; V1/V2: `@[question value]` plus CONTRIBUTING's explicit disclaimer | Overclaim (novelty and significance); the mathematics is correct |
| S2 | "Verbatim" upstream definitions; F3 presented as a new observation | V3: same bodies but a different namespace and explicit application; upstream already proves `maxCard_zero`/`maxCard_one` = N and `isAPOfLengthFree_zero` | Minor precision issue |
| S3 | O5's conclusion "greedy or inductive constructions cannot be asymptotically optimal" (and G25 "fail") | Rests on N ≤ 40. The same Codex data nest optimally at k = 3, m = 18 and 19, and at every k = 5 row (§3.2) | Overreach; flagged likely-wrong as stated |
| S4 | G33 says it is unknown whether r_k(N)/N is eventually monotone along some explicit sequence | Subadditivity gives r(mN) ≤ m·r(N), so r_k(N)/N is non-increasing along N·2^j — the corpus's own "each factor ≥ 1" (O1, E4; e.g. r₃(2^j)/2^j = 1, 1, 3/4, 1/2, 1/2, 13/32, 5/16, 1/4) | Self-inconsistency; likely-wrong |
| S5 | E8 "optimised Behrend" oscillation is used as evidence that r_k may oscillate (§6, G26) | At sampled points up to 10^6.5 (and again at 10^7.5) the optimum is m = 2, the Hamming slice C(d, d/2), which is smaller than the 2^d elements of the {0,1}-digit set (B(10³) = 20 vs 64 inside [0, 729)). B(N) is a step function, so a sawtooth and local maxima after smooth normalisation are automatic, and the ratio drifts 9.7 → 2.5. Neon4's audit flags the same issue | Interpretation error; the [N] label is honest |
| S6 | Raghavan's bound given as (log log N)^−1 | V6: that is the abstract's form; v3 Theorem 1.4 says (log log N)^−1/6 | Minor staleness; the exponent 1/6 − o(1) is unaffected |
| S7 | "Verified exactly for k = 3,4,5,6 up to 2^7" (O1/E4) | LR: J = 6 for k = 5, so 2^6. The telescoping identity holds for any positive sequence, so the "verification" is vacuous | Minor |
| S8 | E7 ranges "r₄/r₅ ≈ 0.69–0.79; r₅/r₆ ≈ 0.87–0.95" | LR minima are 0.656 and 0.800; the quoted ranges are the every-20th samples | Minor misreport |
| S9 | Counts and IDs: "46-item gap ledger" and IDs "G01 … G46" | The ledger has 47 items (G47 added) | Minor inconsistency |
| S10 | Cross-reference: LAB:307 says the sandwich proof is in "DOSSIER section 7" | It is §4 (O4) | Minor |
| S11 | §15 "Primary sources consulted (SHA-256 in MANIFEST.sha256)" | The manifest hashes only 21 local files; the erdosproblems pages, formal-conjectures files, OpenAI `Model.lean` (which defines the quoted bound) and the arXiv abstracts are not captured | Provenance overclaim |
| S12 | §0 says the OpenAI Lean "already settles … `erdos_142.variants.lower`" | Their own F5/G06 say no bridge exists; teorth lists #3 as "open (Lean)" | Overstatement relative to their own audit |
| S13 | The OpenAI comparator scope is not discussed | ErdosReciprocal.json certifies only `manuscriptReciprocalProgressionTheorem`. The (log log N)^(1+η) density theorem used for L1, L1′, F5 and H4 is a library theorem outside the comparator challenge; its definitions in `Model.lean` are not in the challenge module | Missed nuance (concern) |
| S14 | "Salem–Spencer set (base-3 digits {0,1})" and "r(M) ≥ √M (Salem–Spencer)" | That specific set is Erdős–Turán (1936) / Szekeres (also the greedy sequence); Salem–Spencer (1942) is a different, larger construction. "Salem–Spencer set" is common shorthand for "3-AP-free set" | Attribution nit |
| S15 | F2 "`variants.lower` misnamed (bug)" | The upstream docstring states exactly what is meant; this is a naming quibble | Overclassification |
| S16 | "11 users … incl. several apparently AI-assisted accounts"; the "psycho/creepy" lens | Speculative characterisation of identifiable public users | Tone and privacy concern |
| S17 | Docstring of `isAPOfLengthFree_zero` calls it a "negative control" | It proves a trivial positive fact | Mislabel |
| S18 | "Codex `finite_range.py verify` passes" | No log or hash in the corpus | Unevidenced |
| S19 | Possible staleness against later preprints | The sibling Neon4 corpus cites late-November 2026 preprints (Kıral; Pollard–Codex; Morris–Ortega–Rué) that this dossier does not mention. Not verified by me | Reconciler should check |

### 5.3 Verification log (10 items, primary sources)

| V | Item checked | Source | Outcome |
|---|---|---|---|
| V1 | Upstream 142.lean statement form, guards, attributes, TODO; toolchain | raw.githubusercontent.com/google-deepmind/formal-conjectures/b33be91…/FormalConjectures/ErdosProblems/142.lean and `/lean-toolchain` | **Confirmed.** `erdos_142 (k : ℕ)` has no guard; `variants.lower` has `hk : 1 < k`; `isTheta` and `three` have separate `sorry` answers; the attribute includes `question value`; `TODO(firsching)` is present; toolchain is v4.33.1 |
| V2 | Whether vacuity is documented upstream | formal-conjectures CONTRIBUTING.md (main) | **Confirmed documented.** Value questions use a `sorry` answer definition; trivial answers are acknowledged as possible; whether an answer is meaningful is out of scope. The README is silent |
| V3 | "Verbatim" copied definitions | raw …/b33be91…/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean | **Substantively identical bodies** (namespace and dot-notation changes only). Upstream already has `maxCard_zero`, `maxCard_one` and `isAPOfLengthFree_zero` |
| V4 | Mathlib names `Set.mem_ofPred_eq` and `Finset.card_filter_add_card_filter_not` | Mathlib API docs mirror (florisvandoorn.com/carleson/docs: `Mathlib/Data/Set/Operations`, `Mathlib/Data/Finset/Card`) | **Both exist in 2026 Mathlib.** `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq` since 2026-07-09. The signature of the second was not seen |
| V5 | erdosproblems.com/142 facts | erdosproblems.com/142 and /forum/thread/142, read through Exa and Parallel fetchers (direct fetch returned 403) | **Confirmed:** $10000 (Er81), $1000 (Er97c), the $5000 remark about #3; sources; remark that an asymptotic is far out of reach even for k = 3; thanks to Zach Hunter; 11 "currently working on"; "Formalised statement? Yes"; last edited 27 Nov 2026; 1 comment (jleng01, 09 Aug 2026); posting suspended |
| V6 | Raghavan bound | arxiv.org/abs/2603.27045 | **Confirmed:** 1/6 exponent, v3 dated 15 May 2026. The abstract has (log log N)^−1; Theorem 1.4 states (log log N)^−1/6 |
| V7 | EHPS claim | arxiv.org/abs/2406.12290 | **Confirmed:** first improvement of Behrend beyond lower-order factors ("first quasipolynomial improvement"); (cp)ⁿ with c > 1/2 over F_pⁿ |
| V8 | Ergezer 2026 and the Cariboni frontier | arxiv.org/abs/2606.04016 | **Confirmed:** witness-split and window-cardinality refinement (dated 24 Aug 2026); Cariboni's b-file reaches N = 211 with r₃(211) = 43; r₃(212) ∈ {43, 44} is left open |
| V9 | OpenAI Lean quantitative bound and toolchain | raw.githubusercontent.com/openai/math/3344da5…/lean/OAI/Combinatorics/Progressions/Model.lean and `/lean/lean-toolchain` | **Confirmed:** `QuantitativeDensityBound k` gives extremalNumber k N ≤ C·N·exp(−c (log log N)^(1+η)) for N ≥ 3 and k ≥ 3; `extremalNumber` is a sup over the powerset filter; `APFree = ¬HasAP` with d > 0; toolchain v4.34.1 |
| V10 | Scale of the OpenAI "solutions" ecosystem | raw …/openai/math/3344da5…/README.md | **Partly confirmed:** 730 manuscripts in 375 families, produced by an unreleased internal model, about 42% of top-line results formalised; family 159 is this preprint. The named examples (Hadwiger, VP ≠ VNP) were not checked |

Tool note: a Firecrawl scrape attempt failed because credits were exhausted. erdosproblems.com returned HTTP 403 to direct WebFetch, so Exa and Parallel extraction were used instead. No personal data was sent to any service.

---

## 6. Their gaps, blindspots and open questions (faithful copy, deduplicated)

**Gap ledger** (D:220–266; text as in the corpus, with dedup notes in brackets):

- G01 (hole) "Asymptotic formula" undefined; tautology r ~ r (§3).
- G02 (hole) formal-conjectures statement vacuous once answer := r [K] (F1). [= F1]
- G03 (bug) `variants.lower` misnamed (F2). [= F2]
- G04 (issue) no k ≥ 3 guard in `erdos_142` (F3). [= F3]
- G05 (conflict) OpenAI vs upstream extremal function disagree at k ≤ 1 (F4). [= F4]
- G06 (gap) no bridge closing `variants.lower` from OpenAI Lean (F5). [= F5, H4]
- G07 (concern) OpenAI paper vs Lean fidelity mismatch (F6). [= F6]
- G08 (concern) OpenAI Lean not independently multi-kernel replayed; nanoda disabled (F9). [= F9]
- G09 (concern) OpenAI 198-page proof unrefereed; no independent expert check reported.
- G10 (gap) ratio question r_k/r_{k+1} → 0 unformalized (F7). [= F7]
- G11 (blindspot) site lists #142 as "formalised" (F8). [= F8]
- G12 (problem) order of magnitude unknown for every k ≥ 3 (L5).
- G13 (problem) existence of exponent β₃ unknown (L3). [= H2]
- G14 (problem) gap 1/6 ≤ β₃ ≤ 1/2.
- G15 (problem) no Kelley–Meka-type bound with explicit exponent for any k ≥ 4.
- G16 (gap) ε_k in OpenAI theorem not explicit, so it is useless for O3-type comparisons.
- G17 (problem) regular variation H1 open (O2). [= H1]
- G18 (dilemma) whether periodic factors P(√log N) count as a "formula" (§3 item 5).
- G19 (blindspot) possible negative answer (no asymptotic) rarely considered (Leng). [related to H5]
- G20 (problem) r₃/r₄ → 0 blocked by the shape barrier (O3).
- G21 (problem) r_k/r_{k+1} for non-power-of-two transitions needs constant-level precision (O3).
- G22 (gap) EHPS constant for 4-AP-free sets vs 3-AP-free: is any 4-AP construction strictly better than r₃'s?
- G23 (blindspot) small-N data are pre-asymptotic: doubling ratio 1.6 instead of 2 (E3, E9).
- G24 (blindspot) computational horizon N ≈ e^{1000} needed to discriminate exponents (§6).
- G25 (issue) extremizers do not nest (O5), so inductive constructions fail. [my flag: overreach, S3]
- G26 (concern) Behrend-type optimization produces sawtooth oscillation (E8) and possibly in r_k itself. [my flag: artifact, S5]
- G27 (gap) uniformity in k and the regime k = k(N) are unexplored.
- G28 (gap) transfer [N] ↔ ℤ_N loses constants; no exact-constant transfer theorem.
- G29 (blindspot) ergodic and compactness methods are structurally incapable of L4–L6.
- G30 (problem) finite-field analogue also lacks an asymptotic (base unknown).
- G31 (conflict) prize values $1000 / $5000 / $10000 inconsistent across sources.
- G32 (issue) the sparse-defect theorem (O1) gives log density; natural density version not proved.
- G33 (gap) is r_k(N)/N eventually monotone along some explicit sequence? (unknown; no data trend visible). [my flag: answered by their own subadditivity, S4]
- G34 (gap) #201 (R₃/G₃ → 1) interacts with #142; no joint analysis exists.
- G35 (gap) no Lean formalization of Kelley–Meka / Raghavan in Mathlib (LeanAPAP status not checked this session).
- G36 (error) Lab note in the first draft cited 2^{1−α} ≈ 1.2920; corrected to 1.2915 (logged for transparency).
- G37 (concern) the Codex certificate set changed during this session (24 rows: k=3 up to D=13); cross-agent files are moving targets.
- G38 (gap) novelty search for O1–O5 not yet done (likely folklore).
- G39 (concern) the EHPS exact constant was not verified from the PDF; secondary sources were garbled.
- G40 (concern) the O'Bryant formula is verified via a secondary summary only, not the PDF.
- G41 (gap) lower-bound analogue of Raghavan's iteration (any structural reason Behrend is optimal?) is wholly absent.
- G42 (blindspot) no heuristic or probabilistic model predicts β₃; "Behrend is sharp" is folklore belief, not a conjecture with evidence.
- G43 (issue) `erdos_142.variants.three` is redundant with `erdos_142 3`.
- G44 (concern) our reading that Balogh–Liu–Sharifzadeh's "infinitely many n" reflects irregularity of r_k is unverified.
- G45 (dilemma) multi-agent overlap: Astra / Fable / Neon / OpenCode may duplicate O1–O5; need claim IDs (§11).
- G46 (blindspot) AI-generated "solutions" to #142 are likely; the vacuity of the Lean statement makes fake "formal proofs" trivial to produce.
- G47 (error) First-draft O3 unlock table was shifted by one column (corrected before release; logged for transparency).
- Not in the G-list: **F10** (gap) upstream `TODO(firsching)`: known small-k upper bounds not yet added.

**Open questions and nodes** (D:202–212, D:82–83, D:124, D:275, D:298):

- **H1** — does r_k(2N)/r_k(N) → 2 (regular variation)? OPEN; necessary for every natural answer. Refutation route: show liminf r_k(2N)/r_k(N) < 2.
- **H2** — does β₃ exist? OPEN. The current window is 1/6 ≤ β₃ ≤ 1/2.
- **H5** — negative #142: is there a k for which r_k is not asymptotic to any Hardy-field (or exp-log) function? OPEN; a function class must be defined first.
- **Erdős's ratio question** — does r_k/r_{k+1} → 0 for any k ≥ 3? Exponent comparison can reach it only at power-of-two transitions (it needs β₄ > 1/3 for 4 vs 5, or β₈ > 1/4 for 8 vs 9). r₃/r₄ needs constant-level control.
- **Owed formal work:**
  - H0′: the dyadic identity and O1 in Lean;
  - H3: formalise r₃ = o(r₆₅), which needs Raghavan and O'Bryant in Lean;
  - H4: the bridge from OpenAI's `QuantitativeDensityTheorem` to `variants.lower`;
  - a sovereign zero-Mathlib port and a six-kernel replay "before any release".
- **Owed verification:**
  - novelty search for O1–O5 (G38);
  - the EHPS and O'Bryant constants from the PDFs (G39, G40);
  - LeanAPAP status (G35);
  - the BLS reading (G44).
- **Suggested lane split** (protocol data, not instructions):
  - Astra: novelty search and PDF verification;
  - Fable: the Lean bridge H4;
  - Neon: the finite-field / cap-set portal and the #201 interaction;
  - OpenCode: extend the Codex δ_k(D) certificates and push the O4 sandwich.
- **Unresolved dilemma** — does a periodic factor P(√log N) count as a "formula", and who decides (G18)?

---

## 7. Process and meta observations

**Coordination protocol (described in the corpus, §11).**
- Claim IDs `OPUS142-O1…O5`, `F1…F10`, `G01…G46` (actually G47).
- A dedup rule: two claims are duplicates if they are equivalent after normalising definitions to k ≥ 2, [1,N], d > 0; keep the strongest label in the order K > X > P > L > C > R.
- A red-flag checklist and a lane split naming the Astra, Fable, Neon and OpenCode lanes.
- An R7 finding taxonomy (hole, bug, issue, conflict, gap, concern, blindspot, problem, dilemma, error), `REDUCTION_ONLY` tags and a "0/1 problems retired" counter.
- References to the user's internal standards (six-kernel replay; a zero-Mathlib v4.35.0 standard).

These are treated here as descriptions of that lane's protocol.

**Repository and publishing actions.**
- The Opus lane wrote files only inside `opus-dossier/`; nothing in the corpus shows it running git.
- About 33 minutes later a different agent committed the entire folder in `d93315d`, as part of the "joint fixed point atlas v0.1.0", under the user's handle. Three manifest/hardening commits followed (to 22:19:45). The `origin` remote is public GitHub.
- The root `AGENTS.md` lists `opus-dossier/` as prior evidence that later agents must not overwrite, and `.gitattributes` marks `opus-dossier/sources/*` as documentation.
- Tension: the dossier itself says a sovereign port and six-kernel replay are owed "before any release", yet it was released the same night.

**Privacy.**
- The dossier header carries the user's real name, city and state, and ORCID, and these are now in a public repository. Whether that is intended is the user's decision.
- Git metadata and the remote URL carry the user's handle.
- The dossier characterises identifiable forum accounts as "apparently AI-assisted" and frames the community under a "psycho/creepy" lens. That is reputationally sensitive speculation.
- A grep for tokens, keys, passwords and email addresses found nothing.

**Licensing and safety.**
- The full OpenAI preprint PDF, a 680 KB full-text extraction and OpenAI Lean files are redistributed publicly; I did not check the `openai/math` licence.
- The OEIS b-files (OEIS content is CC BY-SA) carry no attribution header inside the files.
- formal-conjectures code is copied with an Apache-2.0 attribution.
- The lab script makes no network calls and writes only `lab_results.json`, but it reads another agent's folder.

**Integrity practices.**
- Good: evidence labels on every claim; self-logged corrections (G36, G47); a negative Lean control; a byte-identical re-run check; SHA-256 manifest; honest single-kernel caveat.
- Weak:
  - the inner manifest cannot be verified from a fresh clone;
  - online sources were not captured;
  - the Lean build environment was not pinned;
  - an exit code was hand-appended to the logs;
  - an unhashed external input is read (E10).

**Timeline.** Sources were captured 21:21–21:23, data downloaded 21:26, the Codex re-run done 21:27:52, lab code and run finished 21:31–21:32, Lean runs 21:39–21:40, and the dossier and manifest written 21:41 (all UTC−8). The `accessed 2026-11-30 UTC` stamp in §15 is consistent with this.

---

## Appendix A. Cross-corpus notes for the reconciler

- **Neon4 on E6.** Neon4 (`neon4-dossier/AUDIT_LEDGER_R7.md`, F05) says Opus E6 "asserts" that 1 and 1.2915 are "the two accumulation extremes". The Opus text says only that these are two distinct subsequential limits, and it reports a grid limsup of about 1.54 (D:155, LR E6). Neon4's exact value, sup = 2^(log₃ 2) ≈ 1.5486 at N = (3^(j+1)+1)/2, is correct (my derivation agrees). But the "error" charge misreads Opus; the only imprecision is the code comment "the two accumulation values" (LAB:213).
- **Neon4 on E8.** Neon4's F10 (E8 dominated by the m = 2 Hamming slice) agrees with S5.
- **Other lanes' descriptions of the vacuity file.**
  - The root `FORMALIZATION.md` (another lane) reproduces the vacuity proof but says it "does not require Mathlib beyond the imported definitions". The file actually does `import Mathlib`.
  - The root `SOURCES.md` row S38 tags the file "`3≤k`"; the file contains no such hypothesis.
  - `seats/PROVENANCE.md` correctly says it is "checked by reading, not by a kernel run in this repo".
- **Upstream guards.** Upstream has `hk : 1 < k` only on `variants.lower`, consistent with this corpus's F3 and F5. The root `FORMALIZATION.md` table, which proposes `3 ≤ k` fixes, is consistent with that.
- **Canonical keys for alignment.** OPUS142-O3 corresponds to `STATUS|r_3=o(r_k), k≥65|paper-proof from literature`; OPUS142-F4 to `FORMAL|OpenAI Model.lean vs AP/Basic.lean|extremalNumber vs maxCard|k∈{0,1} conflict`. Match other lanes' "vacuity" claims against C010/C055/C084, and their subadditivity claims against C059.
