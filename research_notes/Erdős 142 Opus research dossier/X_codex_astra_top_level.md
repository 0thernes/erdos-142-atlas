# X — Cross-model read of the Codex ("Astra 6.2") top-level corpus for Erdős #142

*Reader: Opus cross-model reader (Claude Opus 5.5), read-only. Read window 2026-11-29 23:50 to 2026-11-30 00:25 (PST). Corpus: the 19 files listed in §1, which are 13 top-level files plus `erdos142-codex-computation/`. Method: static reading only. No corpus code was executed and nothing in the corpus was edited, moved, renamed or deleted. Hashes come from `Get-FileHash`. The PDF text was extracted with `pdftotext` into the session scratchpad. For the zip, only the central directory was listed, and its CRC32 values were compared with CRC32 values computed from the working-tree files. Git was used read-only (log, status, ls-files, hash-object).*

*Relation to C2. `C2_cross_model_audit.md` already re-ran this corpus's code and independently re-derived every computational number: the 24 densities, the 50 half-extension rows, the 54/202 lattice, uniqueness at D = 12 and D = 13, and the D = 19 periods up to 68. This file does not repeat that work. It does five things: inventories every claim, mainly from the prose (`ERDOS_142.md`, `FRONTIER.md`, `SCALE_COMPARISON.md`, `RESEARCH_ROUTES.md`, the codex `README.md`, the PDF and the zip); re-traces the prose mathematics by hand; checks the literature claims against primary sources; records what changed after C2's end inventory (22:32); and gives attribution evidence. Where C2 already settled something, the row says "C2" and is not re-argued.*

**Flags.** looks-right / suspicious / likely-wrong / can't-tell, each with a one-line reason. **Keys.** These are the canonical claim keys of the reconciliation scheme. Inside tables the separator `|` is escaped as `\|`; remove the backslashes to recover the canonical key. To avoid breaking tables, set sizes and absolute values are written `#S` and `abs(x)`.

---

## 0. Verdict in one table

| Question | Answer |
|---|---|
| Who wrote it? | The OpenAI Codex / GPT lane, later seated as "Astra 6.2 (GPT)". **High** confidence for `erdos142-codex-computation/` and **medium-high** for the top-level packet. The packet is one coherent unit, other lanes labelled it "Codex" at the time, and its style continues in the later `seats/astra-*.md`. The corpus never names itself. GLM's `seats/PROVENANCE.md` attributes `ERDOS_142.md` to "Fable/Opus context", which the evidence contradicts (§1.4). |
| Has it changed since C2? | No content change since 21:38:04. Since C2's start inventory, `build_report.py` was rewritten (3299 → 3297 B), the PDF was rebuilt (442267 → 472197 B) and the zip appeared (21:38:04). All 19 files are byte-identical to git `HEAD`, first committed in `25c8b6b` (22:14:46) and untouched since (checked 00:22). The zip's 18 payload entries have the same CRC32 as the working tree. |
| Overall quality | **High.** I found no outright mathematical error in the prose. Every elementary argument I re-traced holds: the sandwich, the product construction, the window theorem, extremizer equidistribution, slow-variation transfer, the plateau theorem, the alteration bound, the countermodel algebra, the 65-separation and the saturation bound. Every literature citation I checked exists and says what the corpus says. |
| Main weaknesses | (i) `ERDOS_142.md` calls an unrefereed preprint "Raghavan's May theorem"; v1 is 27 Mar 2026 and v3 is 15 May 2026. Several derived results are conditional on that preprint, and the conditionality is flagged unevenly. (ii) The symbol α means four different things across the merged packet. (iii) Verification is common-mode: generator and "independent" verifier are by the same model (C2 since removed this risk). (iv) The open D = 19 interval has been **overtaken**: Neon 4 reports β₃(19..26) = 8/27 exactly (commit `e8e976c`, 00:05), so 875/2774 was not tight. Not re-verified here. |
| Literature checks (10 consequential items) | 9 confirmed, 0 refuted, 1 inconclusive (Springer paywall). Details in §5.2. |
| Biggest unique value | Exact certificates plus a uniqueness proof at D = 12 (the gap in Raff–Zeilberger's own outputs); the price-of-commitment data and the ternary saturation explanation; the window theorem and the slow-variation equivalence that tie β_k(D) to r_k; the "65-separation" observation; the sparse-certificate lower bound; the countermodel; and a careful audit of the 2026 literature. |

---

## 1. Inventory

### 1.1 Files (all last-write times are 2026-11-29, local PST)

| # | Path | Bytes | Last write | SHA-256 | Role |
|---:|---|---:|---|---|---|
| 1 | `ERDOS_142.md` | 14620 | 21:36:29.451 | `fca22c611138bf77781df34e53e6a8827a967f3841334d980ed94e8dc938a6ef` | Chapter 1. Overview, half-extension game, finite-range results, reproduction |
| 2 | `FRONTIER.md` | 10761 | 21:25:36.725 | `714bb258e65dc0125647151259d489140e9861339d25f87bdd788e876c894c0f` | Chapter 2. Literature frontier, 65-separation, adjacent quantities |
| 3 | `SCALE_COMPARISON.md` | 10428 | 21:24:06.278 | `76410e083e353f28d680b7a0f4ef7b0bb5acdb8f174b392ca278dbd494b27003` | Chapter 3. Window theorem, equidistribution, slow-variation transfer |
| 4 | `RESEARCH_ROUTES.md` | 18183 | 21:32:57.899 | `c4008cb6f4186bf4ac25e8abf216c20620a342bb3ff6261a3426c8a78dad5dd4` | Chapter 4. Routes, countermodel, sparse certificates, open-question register |
| 5 | `half_extension.py` | 5652 | 21:20:15.600 | `d7d11b6bb0fbfbbece42b8f81fee90c7a5478a17b6363b5b3f206016a8dd8232` | Generator for the half-extension game (Python ≥ 3.10) |
| 6 | `half_extension.json` | 48052 | 21:20:32.313 | `edf5b8fbccf771e13b7463371f8bcd4d77caece2c75cbda0cafca7e9eb2b1124` | 50 rows of output with witnesses |
| 7 | `half-extension.png` | 84041 | 21:24:08.267 | `c8f5cf46beff6d47d41fc10c5cc7dcac9614e4937d9104641f85c5adf2427eaa` | Figure 1 |
| 8 | `verify_halves.py` | 3362 | 21:22:35.527 | `6285238d3db8df95084947e3e4f305e76982f41af6d8b0bfa44e679508ad096b` | Upper-bound verifier, same author |
| 9 | `plot_halves.py` | 2266 | 21:23:50.195 | `c8eef3a110797e10bc92963b77318285e7d2302923098913e71677b9e12d3801` | Matplotlib figure script |
| 10 | `period19.py` | 1989 | 21:35:49.831 | `823b34d66c103aa34690ac6fd48dc4f96f1bd24195ef13ed3d1a92e844946f25` | Periodic search at D = 19, periods 20..40 (imports `half_extension`) |
| 11 | `build_report.py` | 3297 | 21:37:44.998 | `e3f4e9a94d218b9ef17a0fe264a796480eb68c7351946879b6565b66e8e73308` | pandoc → typst PDF builder |
| 12 | `Erdos-142-research.pdf` | 472197 | 21:37:53.309 | `bed8afb52ed03b05e7e4e2243d9facd484d83adfed2510ab15a95e0515d4c8de` | 12-page typeset merge of chapters 1–4 |
| 13 | `Erdos-142-research-packet.zip` | 433769 | 21:38:04.157 | `99fb6111c40332eb09875db21e9d9eac0a8ca90d77c55e49a2aaa86814b70122` | Packet: the 18 files above and below plus `SHA256SUMS.txt` |
| 14 | `erdos142-codex-computation/README.md` | 8995 | 21:35:05.674 | `3de41c1957bc9b278c37125b1645e795778f6ba1fbac9d50e2a0abf02fc18a4a` | Finite-range write-up |
| 15 | `erdos142-codex-computation/finite_range.py` | 8640 | 21:17:56.577 | `c1c95374f12135125b506f10721e56b21b6a7fdfc21bcfa831ebf00a27892a90` | Window-graph density and certificates |
| 16 | `erdos142-codex-computation/certificates.json` | 7398 | 21:18:49.720 | `d22686884a5c39f4271dd05ffd52c64c92d25bb6b16bee70fadec74b757c5d28` | 24 certificate records |
| 17 | `erdos142-codex-computation/constraint_cores.py` | 4690 | 21:18:45.644 | `459b26be102fbbc0b165bc2e6fc8480ae42fd531c9bd0bbfd754a554bb61ac30` | Lattice of step subsets of {1..8} |
| 18 | `erdos142-codex-computation/constraint_cores.json` | 9074 | 21:18:54.442 | `48d3029b7204ca9740b5b948ce6eadf1673d9cb3353896c509519a3913c76404` | 13 minimal and 19 maximal families with witnesses |
| 19 | `erdos142-codex-computation/critical_orbit.py` | 4993 | 21:31:58.670 | `ab482bff27f2d0ad87e4fe36edc4fe066629e4c88814b7edbce35a17bcd73051` | Uniqueness at D = 12 and 13; 875/2774 bound |

### 1.2 Zip listing (central directory only; no entry was opened)

All 19 entries carry a timestamp of 2026-11-29 21:38:04. For each of the 18 payload entries, the CRC32 equals the CRC32 of the working-tree file, so the packet is an exact snapshot of files 1–12 and 14–19.

| Entry | Size | Compressed | CRC32 |
|---|---:|---:|---|
| `Erdos-142-research.pdf` | 472197 | 306473 | `37a7da4a` |
| `ERDOS_142.md` | 14620 | 6588 | `db9b8bd3` |
| `FRONTIER.md` | 10761 | 4866 | `20ae73c4` |
| `SCALE_COMPARISON.md` | 10428 | 4534 | `5d5df82d` |
| `RESEARCH_ROUTES.md` | 18183 | 7990 | `be9b9cdb` |
| `half_extension.py` | 5652 | 2066 | `6a5b1eb7` |
| `verify_halves.py` | 3362 | 1251 | `c0e87664` |
| `half_extension.json` | 48052 | 2900 | `7e9d90f2` |
| `half-extension.png` | 84041 | 78142 | `11417d3a` |
| `period19.py` | 1989 | 888 | `2b8be544` |
| `plot_halves.py` | 2266 | 1094 | `22d9bd3a` |
| `build_report.py` | 3297 | 1551 | `8c1ecbb7` |
| `erdos142-codex-computation/README.md` | 8995 | 4039 | `57a55591` |
| `erdos142-codex-computation/finite_range.py` | 8640 | 2801 | `6d88a081` |
| `erdos142-codex-computation/certificates.json` | 7398 | 781 | `6651bcbb` |
| `erdos142-codex-computation/constraint_cores.py` | 4690 | 1680 | `409728e2` |
| `erdos142-codex-computation/constraint_cores.json` | 9074 | 798 | `1b7893fc` |
| `erdos142-codex-computation/critical_orbit.py` | 4993 | 1981 | `5544eb87` |
| `SHA256SUMS.txt` | 1658 | 948 | `fae9567b` (not opened; its contents are unverified) |

### 1.3 State relative to C2 and to git

- **Same hash as C2's end state:** `ERDOS_142.md` (`fca22c61…`), README (`3de41c19…`), `period19.py` (`823b34d6…`), and all computational files, PNG, `FRONTIER.md`, `SCALE_COMPARISON.md` and `RESEARCH_ROUTES.md`.
- **Changed after C2's start inventory (21:34):**
  - `build_report.py`: C2 recorded 3299 B `ce231f90…` at 21:31:07; now 3297 B `e3f4e9a9…` at 21:37:44.
  - `Erdos-142-research.pdf`: C2 recorded 442267 B `e088b2dc…`; now 472197 B `bed8afb5…` at 21:37:53. The text layer contains the `period19.py` paragraph, so the PDF was rebuilt after the 21:36 rewrite of `ERDOS_142.md`.
  - The zip is new (21:38:04); C2's table does not list it.
- **Git:**
  - All 19 paths were added in `25c8b6b` ("feat: Erdos #142 joint fixed point atlas v0.1.0", 22:14:46). `git log` shows no later commit touching them, and `git status --porcelain` on them is empty. Blob hashes match `HEAD` for `ERDOS_142.md`, the PDF, the zip and `build_report.py`.
  - The commit was made by the repository orchestrator under the user's git identity, so git does not identify the authoring model.
  - The remote is a **public** GitHub repository (`erdos-142-atlas`, under the user's account).
- **Byte-identical copies elsewhere (not independent evidence):**
  - `mcode-lab/probe/{half_extension.py, verify_halves.py, finite_range.py, constraint_cores.py}` (MiniMax lane);
  - `opus-dossier/lab/half_extension_rerun.json`;
  - C2's own `cross_model_audit/copies/` and `verify_rerun/`.

### 1.4 Attribution evidence

| # | Evidence | Points to | Strength |
|---|---|---|---|
| A1 | The folder name `erdos142-codex-computation/`. GLM's `seats/PROVENANCE.md` lists that folder as "Codex". | Codex | strong for the folder |
| A2 | It is one packet. `ERDOS_142.md:15` links the three companion notes and says "The PDF brings the four sections together". `build_report.py:11` builds exactly those four chapters. `ERDOS_142.md` describes the codex-folder results (56/177 uniqueness, 875/2774) as "this investigation" and "the certificate package" (`:11`, `:56`). Its reproduction block (`:71-75`) runs `half_extension.py`, `verify_halves.py` and `period19.py`, and `period19.py` imports `half_extension`. The zip bundles exactly these 18 files. | Single author for all 19 files | strong |
| A3 | All timestamps fall in one burst, 21:17:56 → 21:38:04. This is before the repository scaffolding (`.github`, `AGENTS.md`, seats at 22:10:33) and before the GLM commit at 22:14. | A lane active before the seat system | medium |
| A4 | Contemporaneous third-party labels. `opus-dossier/DOSSIER.md` says "Codex `finite_range.py`" (l.127) and "Codex `half_extension.py`" (l.132); its G37 notes that "the Codex certificate set changed during this session". `neon4-dossier/AUDIT_LEDGER_R7.md` F06 says the prior-dossier error was "First flagged by Codex in `ERDOS_142.md`", and its scope line says "Codex/Astra 6.2". C2 inferred "Codex/Astra 6.2". | Codex | medium-strong (all inferred by others) |
| A5 | Style and argument continuity with the later Astra 6.2 (GPT) seat files (`seats/astra-sparse-differences.md`, 23:54): the same "**Research note, 29 November 2026.**" opener; β_k notation; citations as a link at the end of the paragraph; "Splitting an interval proves subadditivity" (compare `SCALE_COMPARISON.md:3`); and the same "successive second differences … bounded by 2(m−1) < p" carry argument (compare `SCALE_COMPARISON.md:24`). | Same model family as Astra 6.2 | medium |
| A6 | Exclusion. The corpus critiques the GLM report (`ERDOS_142.md:23`), so it is not GLM. It contrasts "a rerun of an existing half-extension dataset" with an independent proof (`:25`), which is the Opus sibling's rerun, so it is not `opus-dossier`. Our own C2 audited it as foreign, so it is not this Opus session. Neon's dossier started later (23:33) and calls it Codex. | Not GLM, Opus or Neon | medium |
| A7 | **Contrary.** `seats/PROVENANCE.md` (GLM, 22:13) attributes `ERDOS_142.md` to "prior local agent (Fable/Opus context)" and the other three chapters to "prior local agent", with no evidence. A2, A4 and A6 contradict this. | — | weak |
| A8 | No self-identification anywhere. The text mentions "OpenAI Codex" only as co-author of the external Pollard manuscript. Its closing line is "This is local AI-assisted research prepared for [the user's GitHub handle]. The named outside model teams have supplied no review verdict for this packet." | — | — |

**Verdict.** The attribution of the whole corpus to the OpenAI Codex (GPT) lane is **confirmed as inferred**. Confidence is high for the codex folder and medium-high for the top-level packet. The equation "Codex lane = the seat later named Astra 6.2" is **inferred, medium** (A5). The seat files refer to "the Codex … computations" in the third person, which fits either the same model naming its folder or a different GPT session.

---

## 2. Claim inventory

Columns: # · claim key · the claim as stated (short) · the corpus's own label or wording · the source the corpus cites · location · flag and reason. "Local" means the corpus's own code or data. "C2" means confirmed in `C2_cross_model_audit.md`. "Vn" refers to the verification table in §5.2.

### 2.1 `ERDOS_142.md`

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| E01 | `META\|problem-meaning\|#142 asks for f_k with r_k(N)/f_k(N)→1 (k fixed)` | Erdős asked for a formula with relative error → 0, k fixed | stated | erdosproblems.com/142 | :9 | looks-right — matches the registry wording (V2) |
| E02 | `STATUS\|Erdős #142\|open` | Open even for k = 3 | stated | erdosproblems.com/142 | :9 | looks-right — V2 |
| E03 | `META\|well-posedness\|relative asymptotic ⇔ g_k within additive o(1) of log(N/r_k(N))` | Writing r_k = N·exp(−g_k), one needs an independently specified g_k within o(1) | stated | — | :9 | looks-right — exp(o(1)) → 1 |
| E04 | `STATUS\|limiting exponent of log N in G_3(N)\|open` | Even the exponent of log N in the deficit is undetermined for k = 3 | stated | — | :9 | looks-right — the known window is [1/9 published, 1/6 preprint] to 1/2 |
| E05 | `FORMAL\|FormalConjectures/ErdosProblems/142.lean@d0fda09\|erdos_142 + variants\|cited as "statement and distinct variants"` | DeepMind's Lean file gives the statement and variants | link only | formal-conjectures commit d0fda09 | :9 | suspicious — incomplete. Other lanes show the headline statement (`answer := sorry`, `r k N ~ answer k`) is trivially satisfiable and `variants.lower` is mis-tagged open (01 dossier; Neon F07). The corpus states the principle elsewhere (FRONTIER:3, ROUTES:82) but not here |
| E06 | `META\|definition\|beta_k(D) = largest limiting density with forbidden differences 1..D` | Definition of β_k(D) | definition | Raff–Zeilberger | :11 | looks-right |
| E07 | `STATUS\|Sandwich beta_k(D) ≤ r_k(L)/L ≤ (1+D/L) beta_k(D), L=(k−1)D+1\|proved (elementary)` | At L, the unrestricted density lies between β and (1+D/L)β | stated as fact | SCALE_COMPARISON | :11 | looks-right — block partition plus padding; C2 checked 24/24 |
| E08 | `STATUS\|Window theorem: delta(L_D)/beta_k(D)→1 off a log-density-0 set of D, uniform over window starts\|derived (AI, unrefereed)` | "We derive the stronger conclusion…", with an error bound uniform in the starting point | "derive"; "priority and independent review open" | SCALE_COMPARISON; Pollard–Codex | :11 | looks-right — re-traced (§2.3); the engine is the Pollard–Codex §4 telescoping (sibling SOURCE_AUDIT §3.4) |
| E09 | `GAP\|beta_k(D) at large D\|value unknown` | The value of β_k(D) at large D remains unknown | stated | — | :11 | looks-right |
| E10 | `GAP\|exceptional cutoffs\|behaviour unknown` | Behaviour at exceptional cutoffs is unknown | stated | — | :11 | looks-right |
| E11 | `META\|attribution\|Raff–Zeilberger introduced the bounded-difference model` | R–Z introduced the model | stated | R–Z page | :11 | looks-right — C2 §7 |
| E12 | `META\|attribution\|Pollard & OpenAI Codex used a related averaging argument (counting)` | Pollard–Codex used a related averaging argument | stated | Diderot page | :11 | looks-right — same dyadic engine (sibling SOURCE_AUDIT §3.4) |
| E13 | `COMPUTE\|half-extension\|committing to a local maximum can exclude every global optimum` | Committing to a locally maximum set can permanently exclude the global optimum | "finite tests … exhaust their stated domains" | local | :13 | looks-right — 9/50 cases (C2) |
| E14 | `COMPUTE\|constraint lattice\|equal densities from different step families` | Different step families share an optimal density; a certificate can survive deleting constraints at one cutoff and fail at the next | stated | local | :13 | looks-right — C2 §4.6 |
| E15 | `META\|prior dossier\|user's earlier atlas status file: 1/9 frontier, polylog k=4, reciprocal-sum open` | The prior dossier kept #142 open, but its frontier entries are stale | inspected at a pinned commit | user's repository @da38729 | :19 | looks-right — re-verified independently by Neon (AUDIT_LEDGER_R7 F06, via `gh api`). Not fetched here, to keep personal identifiers out of external requests |
| E16 | `META\|frontier update\|"Raghavan's May theorem", family-159 manuscript and its Lean scope change prior entries` | These materially change the prior entries | stated | Raghavan Thm 1.4; openai/math 159.md | :19 | suspicious — calls an unrefereed preprint a "theorem". v1 is 27 Mar 2026; "May" is the v2/v3 revision date (V1). The sibling audit found two printed errors in v3 (harmless fixes) |
| E17 | `META\|citation\|Bloom–Sisask 1/9 = arXiv 2309.02353 (prior dossier used another ID)` | The 1/9 improvement has a different arXiv ID from the one used in the prior dossier | stated | arXiv 2309.02353 | :19 | looks-right — the prior dossier used 2302.07211, the Kelley–Meka exposition (Neon F06) |
| E18 | `META\|well-posedness\|"shape … pinned down" needs care; a limiting exponent may fail to exist` | Two-sided bounds allow for no limiting exponent | stated | — | :19 | looks-right |
| E19 | `META\|cross-model GLM T2\|r_3 = N/(log N)^{θ+o(1)} refuted by Kelley–Meka` | exp(−c(log N)^{1/12}) eventually lies below every inverse power of log N | stated | Kelley–Meka | :23 | looks-right — the GLM report's T2 row reads `N/(log N)^{θ_k+o(1)}`, θ₃ ≈ 1 |
| E20 | `META\|cross-model GLM T3\|exponents < 1/6 conflict with Raghavan` | The GLM T3 range includes exponents below 1/6 | stated | Raghavan | :23 | looks-right — conditional on the preprint. GLM T3 is α ∈ (0, 1/2), and the part below 1/9 is already excluded by Bloom–Sisask, which the corpus does not say |
| E21 | `HYP\|O-C1: deficit exponent = 1/⌈log₂k⌉\|GLM conjecture; corpus: coherent but fixes only the leading deficit and needs an extremal theorem` | An infimum over digit and convex-body constructions describes that class, not the unrestricted optimum | critique | O'Bryant | :23 | looks-right |
| E22 | `STATUS\|inverse formulation S_k(s) ≤ N ⇔ r_k(N) ≥ s\|exact (trivial)` | The inverse formulation preserves the finite problem exactly | stated | GLM report | :25 | looks-right |
| E23 | `META\|methodology\|a rerun of a dataset ≠ an independent proof of its upper bound` | A rerun and an independent proof have different evidential value | stated | — | :25 | looks-right — aimed at the Opus rerun; C2 agrees |
| E24 | `META\|definition\|price-of-commitment game on [2m]` | Freeze a maximum left half, then complete on the right; T(A) is the best total | definition | local | :29 | looks-right |
| E25 | `COMPUTE\|half-extension selected rows\|(3,7),(3,12),(3,14),(3,18),(3,20),(4,15)` | The table at :31-38 (values in H07, H12, H14, H18, H20, H35) | exhaustive | local | :31-38 | looks-right — identical to the JSON; C2 recomputed all 50 rows |
| E26 | `CONSTRUCT\|unique maximum 3-AP-free subset of [14]\|{1,2,4,5,10,11,13,14}, best completion adds only 28 (total 9)` | Unique optimal left half at m = 14; its best extension adds only 28 | exhaustive | local | :40 | looks-right — C2 H3 |
| E27 | `CONSTRUCT\|3-AP-free 11-set in [28]\|{1,2,4,8,9,11,19,22,23,26,28}` | Six points left, five right | exhaustive | local | :40 | looks-right — C2 H3; r₃(28) = 11 (A003002) |
| E28 | `STATUS\|no 11-point optimum of [28] has an 8-point (optimal) right half\|proved by reflection` | Reflection rules out an optimal right half | stated | — | :40 | looks-right — C2 H4 (left sizes are only 5 or 6) |
| E29 | `META\|verification\|"two exhaustive integer algorithms checked" the optima` | The global and constrained optima were checked twice | stated | local | :40 | suspicious — both algorithms come from the same model (common mode; C2 #6). Later confirmed independently by C2 |
| E30 | `META\|attribution\|exact small r_3 values have earlier literature (Gasarch–Glenn–Kruskal)` | Exact small values have substantial earlier literature | stated | GGK PDF | :40 | looks-right |
| E31 | `STATUS\|Ternary saturation lemma: every x∈[0,3^t)\C_t equals 2b−a with a<b in C_t\|proved` | Digit-by-digit choice (0,0),(1,1),(0,1) for digits 0, 1, 2 | "short proof" | — | :44 | looks-right — proof re-checked; C2 H5 |
| E32 | `CONSTRUCT\|ternary {0,1}-digit set C_t\|2^t points at scale 3^t (N^{log_3 2})` | Too sparse asymptotically; explains where it loses to Behrend | stated | — | :44 | looks-right |
| E33 | `COMPUTE\|two-template test (3,12)\|best union of subsets of two local maxima = 9 < r_3(24) = 10` | Deleting from two local maxima can fail | exhaustive | local | :46 | looks-right — witness {1,2,4,8,9,11,19,22,23} in the JSON; C2 H6 |
| E34 | `COMPUTE\|two-template test (5,8)\|12 < r_5(16) = 13` | The same failure for k = 5 | exhaustive | local | :46 | looks-right — C2 H6 |
| E35 | `META\|recursion\|keeping all inclusion-maximal local sets preserves exactness but gives no compression` | A boundary description must retain which crossing progressions a candidate completes | stated | — | :46 | looks-right |
| E36 | `STATUS\|window-graph method (last (k−1)D bits; max mean cycle; potential b·w−a ≤ p(v)−p(u); periodic witness)\|standard` | Upper and lower certificates prove an exact density | stated | — | :50 | looks-right — max-plus theory (C2 §5.1) |
| E37 | `META\|scaling\|the certificate graph can grow exponentially with D` | Exponential growth in D | stated | — | :50 | looks-right — V = I_k((k−1)D) (C2 Theorem D) |
| E38 | `DENSITY\|beta_3(D=4..8)=4/9` | Witness `000101101`; at step 9 every occupied residue repeats | stated | local + R–Z | :52 | looks-right |
| E39 | `DENSITY\|beta_3(D=12)=56/177` | The denominator forces every optimizing period to be divisible by 177 | stated | local + R–Z | :52 | looks-right — 56/177 is reduced (177 = 3·59) |
| E40 | `DENSITY\|beta_3(D=13)=6/19` | The optimum drops to 6/19 with a much shorter period | stated | local + R–Z | :52 | looks-right |
| E41 | `META\|replication\|the densities replicate R–Z's table` | The values replicate the R–Z table | "replicate" | R–Z page | :52 | looks-right — C2 24/24 |
| E42 | `COMPUTE\|step lattice over {1..8}, k=3\|54 force 4/9, 202 higher; 13 minimal sufficient (4-step: {1,2,3,4},{2,4,6,8}; 11 five-step); 19 maximal insufficient` | Full classification of the lattice | exhaustive | local | :54 | looks-right — the JSON lists exactly 13 + 19 families; C2 found 0 disagreements |
| E43 | `META\|dedupe\|one number can represent different constraints; keep the witness and its range of validity` | Deduplication must not erase these differences | stated | — | :54 | looks-right |
| E44 | `COMPUTE\|window graph (3,12)\|96,847 states, 140,840 transitions` | Size of the certificate graph | stated | local | :56 | looks-right — = A051013(24) and A051013(25) (C2) |
| E45 | `COMPUTE\|uniqueness (3,12)\|tight edges contain a unique cycle up to rotation (contraction + topological sort)` | A separate checker proves uniqueness | "proves" | local | :56 | looks-right — C2 §4.4, by a different potential and algorithm |
| E46 | `COMPUTE\|step-13 repair of the 177-word\|10 AP starts; ≥ 8 deletions; repaired density 48/177 < 6/19` | Repairing the old optimum is worse than re-optimizing | stated | local | :56 | looks-right — run structure 6×3 + 2×4 gives 10 starts and ⌊t/3⌋ deletions totalling 8 |
| E47 | `COMPUTE\|density gap\|56/177 − 6/19 = 2/3363` | The optima differ by only 2/3363 | stated | — | :56 | looks-right — (1064 − 1062)/3363 |
| E48 | `META\|literature\|the authors' 2024 Maple output skips cutoff 12; this package supplies the word` | Gap in the R–Z addendum filled | stated | R–Z addendum | :56 | looks-right — C2 §7 |
| E49 | `STATUS\|uniqueness scope\|periodic only; nonperiodic maximizers may differ on zero-density sets` | Caveat on uniqueness | stated | — | :56 | looks-right |
| E50 | `COMPUTE\|D=19 slack argument\|three optimal 19-cycles avoid steps ≤18; ≤145 consecutive zero-slack edges` | Every 146 edges pay at least one unit of slack | stated | local (`critical_orbit.py`) | :58 | looks-right — C2 checked the logic (slightly conservative) |
| E51 | `DENSITY\|beta_3(D=19)∈[8/27, 875/2774]` | 875/2774 = 6/19 − 1/(19·146) < 6/19 | displayed | local | :59-62 | looks-right — arithmetic checked. The lower bound actually holds for all D ≤ 26 (C2). The upper endpoint is not tight if Neon's 8/27 holds (§5.1 X9) |
| E52 | `CONSTRUCT\|8 residues mod 27 with ternary digits in {0,1}\|density 8/27; avoids every step d ≢ 0 (mod 27)` | The proof reduces mod 3 and repeats | proof given | — | :63 | looks-right — the digit argument holds for every d ≢ 0 (mod 27) |
| E53 | `COMPUTE\|period19 (D=19, periods ≤ 40)\|maximum over periodic words = 8/27` | Exhaustive period check | "exhaustive" | `period19.py` | :63 | looks-right — C2 reproduced it and extended to p ≤ 68 |
| E54 | `GAP\|beta_3(19) exact value\|needs a longer-period improvement or a sharper certificate` | The exact value is undetermined | stated | — | :63 | looks-right as written; **stale since 2026-11-30 00:05**: Neon 4 reports β₃(19..26) = 8/27 exactly, replayed by another lane (not re-verified here) |
| E55 | `COMPUTE\|half-extension coverage\|k=3 m≤20, k=4 m≤16, k=5 m≤14; 9/50 rule out every optimal left half` | Scope and the headline count | exhaustive | local | :67 | looks-right — C2: (3,12)…(3,17), (3,20), (4,13), (4,15) |
| E56 | `META\|method\|generator searches by the final selected position with interval caps; verifier enumerates halves by bit shifts` | Implementation summary | stated | local | :67 | looks-right — C2 §5.1 |
| E57 | `META\|priority\|no priority claim for the finite extrema` | The work concerns the commitment experiment and template tests | disclaimer | — | :67 | looks-right |
| E58 | `META\|environment\|Python ≥ 3.10 for half_extension, verify_halves and period19` | Reproduction commands | stated | — | :69-75 | looks-right — `int.bit_count` (C2) |
| E59 | `META\|review status\|long external proofs not certified; outside model teams gave no review verdict` | AI-assisted research for the user | disclaimer | — | :77 | looks-right — honest disclosure |

### 2.2 `FRONTIER.md`

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| F01 | `META\|vacuity\|naming r_k as its own equivalent gives no information` | One needs an independently specified f_k | stated | — | :3 | looks-right — the same hazard as the formal-conjectures `sorry` |
| F02 | `STATUS\|Erdős #142\|registry edited 27 Nov 2026, still open even for k=3` | Registry status | stated | erdosproblems forum/thread/142 | :3 | looks-right — V2 ("last edited 27 November 2026") |
| F03 | `META\|forum\|August discussion: [name] asks whether a full-sequence asymptotic should be expected` | [name]'s question (inferred name redacted 2026-11-30) | stated | forum thread | :3 | looks-right — the comment exists (account `jleng01`, 9 Aug 2026, per 01 dossier); the identity is inferred |
| F04 | `META\|intermediate target\|identify the exponent governing log(N/r_k(N))` | A useful intermediate goal | stated | — | :3 | looks-right |
| F05 | `META\|convention\|Er80 uses the smallest cardinality forcing an AP (off by one)` | Convention differs by one | stated | Er80 pp. 91–93 | :7 | looks-right — 01 dossier, from the scan |
| F06 | `META\|history\|Er80 p.92 asks for an asymptotic and welcomes good upper and lower bounds` | Historical wording | stated | Er80 | :7 | can't-tell — not re-read; consistent with 01 dossier |
| F07 | `META\|history\|Er80 credits Szemerédi with the difficulty of r_k/r_{k+1}→0 and singles out k=3` | Attribution to Szemerédi | stated | Er80 | :7 | looks-right — 01 dossier confirms; the registry drops this attribution |
| F08 | `STATUS\|r_k(N)/r_{k+1}(N)→0 for some fixed k≥3\|open` | Unknown even for a single k | stated | registry | :7 | looks-right — V2 |
| F09 | `META\|history\|Er80 p.93 h(n;k,ℓ) is a distinct question (n counts elements)` | Distinct problem | stated | Er80 | :7 | can't-tell — not re-read |
| F10 | `META\|prize\|Er81: $10,000 for an asymptotic (k=3 first)` | Prize history | stated | Er81 §II.1 | :9 | looks-right — V2 |
| F11 | `META\|prize\|registry: $1,000 in a 1997 source; $5,000 for reciprocal-sum (#3)` | Prize history | stated | registry bibliography | :9 | looks-right — V2 |
| F12 | `BOUND\|k=all\|upper\|Szemeredi1975\|o_k(N)` | Szemerédi gives r_k(N) = o_k(N) | stated | Acta Arith. 1975 | :9 | looks-right |
| F13 | `META\|density-only bound leaves many incompatible f_k` | An upper bound on density does not determine f_k | stated | — | :9 | looks-right |
| F14 | `BOUND\|k=3\|lower\|Elsholtz2024\|N exp(−(2√(log(24/7))+o(1))√(log N))` | Natural-log form of the EHPS bound | table | EHPS Thm 1.1 | :17 | looks-right — the conversion from 2^{−(2√log₂(24/7)+o(1))√log₂N} checks out; V7 |
| F15 | `BOUND\|k=3\|upper\|Raghavan2026\|N exp(−c (log N/log log N)^{1/6})` | "Raghavan's May 2026 preprint, Theorem 1.4" | "preprint" | arXiv 2603.27045v3 | :17 | looks-right as a citation (V1; Thm 1.4 per sibling SOURCE_AUDIT §2.3). It is unrefereed, and v1 dates from March, not May |
| F16 | `BOUND\|k=4\|lower\|Elsholtz2024\|via r_4 ≥ r_3 (monotonicity)` | The three-term construction applies | table | — | :18 | looks-right — the EHPS constant (≈ 2.67, base 2) beats O'Bryant's k = 4 constant (2√2) |
| F17 | `BOUND\|k=4\|upper\|Green2017\|N (log N)^{−c}` | "Published benchmark" | "published" | Mathematika 2017 DOI | :18 | looks-right |
| F18 | `BOUND\|k>=5\|lower\|OBryant2011\|N exp(−C_k (log N)^{1/⌈log₂k⌉}) (plus a log factor)` | Rankin's construction as refined by O'Bryant | table | EJC 18 P59 | :19 | looks-right |
| F19 | `BOUND\|k>=5\|upper\|Leng2024\|N exp(−(log log N)^{c_k})` | Leng–Sah–Sawhney 2024 | table | arXiv 2402.17995 | :19 | looks-right |
| F20 | `META\|EHPS\|base-2 constant 2√log₂(24/7); torus blocks of area → 7/24` | EHPS's own form | stated | EHPS | :21 | looks-right — the sibling V_k3-lower confirms C |
| F21 | `META\|EHPS\|turning a finite search into an integer bound needs the geometric inequalities plus transfer` | Methodological caveat | stated | — | :21 | looks-right |
| F22 | `META\|EHPS\|the joint paper supersedes separate January 2024 manuscripts` | History of the result | stated | — | :21 | can't-tell — plausible, not checked |
| F23 | `BOUND\|k=3\|upper\|Kelley2023\|N exp(−c (log N)^{1/12})` | Kelley–Meka exponent 1/12 | stated | arXiv 2302.05537 | :23 | looks-right |
| F24 | `BOUND\|k=3\|upper\|Bloom2023\|N exp(−c (log N)^{1/9})` | Bloom–Sisask exponent 1/9 | stated | arXiv 2309.02353 | :23 | looks-right |
| F25 | `META\|Raghavan\|the v3 abstract has (log log N)^{−1}; Thm 1.4 has (log log N)^{−1/6}` | The abstract is weaker than the theorem | stated | arXiv html v3 | :23 | looks-right — V1 (abstract) and sibling (Thm 1.4) |
| F26 | `META\|Raghavan\|final iteration: log N ≪ L^6 log L, with L ≍ log(2/α_3)` | Origin of the loss | stated | Raghavan | :23 | looks-right — sibling SOURCE_AUDIT quotes p. 11 |
| F27 | `BOUND\|k=3\|upper\|Kiral2026\|N exp(−c (log N)^{1/6})` | The Zenodo manuscript (29 Nov 2026) claims to remove the loss; argument and review are AI-generated | "claimed"; "verification outstanding" | Zenodo 10.5281/zenodo.24643030 | :23 | looks-right as a report of a claim (sibling verified existence and statement); the mathematics is unverified |
| F28 | `META\|identifier collision\|aiXiv 2611.03316 ≠ arXiv 2611.03316 (graphene)` | Same digits, different services | stated | arXiv abs | :23 | looks-right — V6 |
| F29 | `BOUND\|k>=3\|upper\|OpenAI2026\|N exp(−c_k (log N)^{ε_k})` | The manuscript claims this for every k ≥ 3 | "claims" | openai/math paper.pdf @adc7f12 | :25 | looks-right as a report; paper-only (the registry's #3 page also calls it a companion-PDF claim, V3) |
| F30 | `META\|OpenAI dates\|manuscript dated 23 Sep 2026, released 6 Oct 2026` | Dating | stated | GitHub | :25 | looks-right — repository created 2026-10-06 (sibling V_openai P7) |
| F31 | `META\|OpenAI\|the authors claim no improvement to the three-term exponent` | Scope of the manuscript | stated | manuscript | :25 | can't-tell — not checked |
| F32 | `FORMAL\|openai/math lean/docs/159.md\|selected theorem\|reciprocal-sum consequence only` | The selected Lean theorem establishes the #3 consequence | stated | 159.md | :25 | looks-right — V4 |
| F33 | `FORMAL\|openai/math lean/OAI/Combinatorics/Progressions/Model.lean#L31-L38\|quantitative predicate\|C_k exp(−c_k (log log N)^{1+η_k}), weaker than the manuscript` | The internal Lean model defines a weaker target | stated | Model.lean | :25 | looks-right — sibling V_openai L22 and §174 |
| F34 | `META\|Bloom\|the (loglog)^{1+η} bound is what the formal code appears to prove; the registry records arbitrary inverse-log powers for all k≥3` | Bloom's reading | stated | erdosproblems #3; forum blog:10 | :25 | looks-right — V3: "≪_C N/(log N)^C … now known for all k ≥ 3" |
| F35 | `META\|scope\|the manuscript's stronger inequality is outside the selected formal statement; formalization not rerun` | Scope caveat | stated | — | :25 | looks-right — V4: "outside this statement" |
| F36 | `STATUS\|r_3(N)/r_m(N)→0 for every fixed m≥65\|derived (conditional on Raghavan preprint)` | Raghavan's 1/6 against O'Bryant's 1/⌈log₂65⌉ = 1/7 | "no priority claim" | Raghavan Thm 1.4; O'Bryant Thm 1 | :29-36 | looks-right — the algebra checks. The qualitative statement holds unconditionally for m ≥ 513 (Bloom–Sisask, ⌈log₂m⌉ ≥ 10); the corpus does not say so |
| F37 | `STATUS\|∃ fixed j∈{3..64}: liminf r_j(N)/r_{j+1}(N)=0\|derived` | Pigeonhole over the 62 adjacent ratios | stated | — | :36 | looks-right — the index may switch with scale; no full limit is claimed |
| F38 | `META\|threshold\|65 is where the comparison of exponents first works; the optimal threshold is undetermined` | Method threshold | stated | — | :36 | looks-right — 1/⌈log₂k⌉ < 1/6 first holds at k = 65 |
| F39 | `STATUS\|controlled-spacing subsequence lemma\|proved (elementary)` | f nondecreasing, r/f → 1 on n_j and f(n_{j+1})/f(n_j) → 1 together give r/f → 1 | stated | — | :38 | looks-right — both sandwich bounds checked |
| F40 | `META\|precision\|a matching leading constant can leave an unbounded multiplicative error; the deficit needs additive o(1)` | Precision hierarchy | stated | — | :38 | looks-right |
| F41 | `STATUS\|log₂ I_k(N) ≥ r_k(N)\|trivial` | Every subset of an extremizer counts | stated | — | :42 | looks-right |
| F42 | `META\|BLS\|log₂ I_k ≪ r_k along infinitely many N` | Balogh–Liu–Sharifzadeh | stated | arXiv 1605.03172 | :42 | looks-right — confirmed by the MOR abstract (V5) |
| F43 | `META\|MOR\|log₂ I_k(N) = Θ_k(r_k(N)) for all N, k≥3; ratio 1+o(1) on an infinite sequence for k≥5` | July 2026 preprint | "preprint" | arXiv 2607.17746 | :42 | looks-right — V5 (the O-bound plus the trivial lower bound give Θ) |
| F44 | `META\|Pollard–Codex\|log₂ I_k/r_k→1 on a log-density-one set for every k≥3; AI-developed proof; review pending` | The exceptional lengths may be infinite; the all-N count is open | "manuscript claiming" | Diderot | :43 | looks-right — sibling SOURCE_AUDIT §3 (abstract and Theorem 1 quoted) |
| F45 | `STATUS\|J. M. Pollard 1974: Σ_x min(t, ν(x)) ≥ t·min(p, #A+#B−t)\|published` | A generalized Cauchy–Davenport theorem | stated | JLMS 1974 DOI | :44 | looks-right — standard statement; correctly kept distinct from Jordan Pollard |
| F46 | `META\|transfer\|popular sums ≠ 3-AP alignment; a transfer needs to know where popular sums land` | Limits of the popular-sum route | stated | — | :44 | looks-right |
| F47 | `STATUS\|A+B ⊂ Z 3-AP-free ⇒ all sums uniquely represented\|proved (one line)` | A collision gives the AP a+b′, a+b, a′+b | stated | ERW | :45 | looks-right — checked |
| F48 | `META\|ERW\|sumset expansion under progression avoidance; no denser #142 construction` | Elsholtz–Ruzsa–Wurzinger | stated | Acta Arith. DOI | :45 | looks-right — V8 |

### 2.3 `SCALE_COMPARISON.md`

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| S01 | `STATUS\|f_{k,D} subadditive ⇒ beta_k(D) exists\|proved` | Partitioning an interval proves subadditivity | stated | — | :3 | looks-right (Fekete) |
| S02 | `STATUS\|L_D=(k−1)D+1 holds a difference-D AP and no larger difference\|trivial` | Special role of L_D | stated | — | :3 | looks-right |
| S03 | `META\|R–Z\|introduced the model, proved eventual additive periodicity and rational slope α_{k,D}, and proposed relating its decay to r_k` | Attribution | stated | arXiv 0907.2831 | :5 | looks-right — the corpus writes "eventual", which is more careful than the R–Z text (C2 #8) |
| S04 | `META\|priority\|reuses Pollard–Codex's short-range dyadic estimate; no priority claim` | Shared engine | disclaimer | Railway-hosted PDF pp. 2–3 | :5 | looks-right — the Railway URL is the PDF linked from the Diderot page (sibling SOURCE_AUDIT row 19) |
| S05 | `STATUS\|Window theorem: 0 ≤ H^{−1} Σ_{Y≤D<2^H Y} E(D)/D ≪_k log(H+2)/H^{1−α}, α=1/⌈log₂k⌉, uniform in Y\|derived` | Main theorem | proof given | — | :9-14 | looks-right — re-traced: the tiling bound, the padding with t = 2^{j+h}, the 2h-fold telescoping, and F(b) − F(a) ≤ log 2 + F(b − a − 1) |
| S06 | `STATUS\|corollary: the harmonic fraction with delta(L_D)/beta_k(D) > 1+ε tends to 0 uniformly in Y\|derived` | Exceptional octaves remain possible | stated | — | :16 | looks-right |
| S07 | `STATUS\|pointwise 0 ≤ E(D) ≤ log(1+D/L_D) < log(k/(k−1))\|proved` | Pointwise control | stated | — | :18 | looks-right — D/L_D < 1/(k−1) |
| S08 | `CONSTRUCT\|padding (extremizer of length t, then D zeros)\|beta_k(D) ≥ delta(t)/(1+D/t) for all t` | Padding lower bound | proof given | — | :18 | looks-right |
| S09 | `VALUE\|r_3(5)=4\|SCALE_COMPARISON` | {1,2,4,5} is progression-free; δ(5) = 4/5 | stated | — | :20 | looks-right (A003002) |
| S10 | `DENSITY\|beta_3(D=2)=2/3` | Word 110; δ(5)/β₃(2) = 6/5 shows the boundary effect | proof given | — | :20 | looks-right |
| S11 | `STATUS\|F(i)=log(2^i/r(2^i)) nondecreasing and F(i) ≪_k (1+i)^α\|proved / cited` | Dyadic deficit control | stated | O'Bryant | :22 | looks-right |
| S12 | `CONSTRUCT\|product x+2my over extremizers A ⊂ [0,m), B ⊂ [0,v)\|r(2mv) ≥ r(m)·r(v)` | The second differences of the low digits vanish | proof given | — | :24 | looks-right — the carry argument checks |
| S13 | `STATUS\|0 ≤ F(b)−F(a) ≤ log 2 + F(b−a−1) ≪_k (1+b−a)^α\|proved` | This is what gives uniformity in the start index | stated | — | :27 | looks-right |
| S14 | `STATUS\|E(D) ≤ F(j+h)−F(j−h) + O_k(2^{−h}); Σ_{J≤j<J+H} M_j ≪ H^α log(H+2)\|proved` | Proof of the window bound | proof given | — | :32-44 | looks-right |
| S15 | `STATUS\|density-one version: discard shells with M_j > J^{−(1−α)/2}; omitted harmonic weight o(log X)\|proved` | Explicit exceptional set | proof given | — | :46 | looks-right — the discarded-shell count is O(J^{(1+α)/2} log J) |
| S16 | `GAP\|pointwise conclusion at every D\|needs individual control of the remaining shells` | Stated limitation | stated | — | :46 | looks-right |
| S17 | `STATUS\|extremizer equidistribution on typical dyadic scales: #(A∩P)/R within ζ + O(V + (q+1)2^{−h}) of #P/N; mean discrepancy ≤ ζ + O_{k,q}(H^{α−1} log(H+2))\|derived` | Near-extremizers spread their mass evenly over macroscopic segments and residue classes mod q ≤ fixed | proof given | — | :50-58 | looks-right — the two-sided tiling inequality checks |
| S18 | `GAP\|multi-point correlations\|equidistribution is one segment at a time; AP correlations can persist` | Limitation | stated | — | :58 | looks-right |
| S19 | `STATUS\|slow variation of delta ⇒ delta(L_D)/beta_k(D)→1 at every D\|proved` | All-length comparison under a hypothesis | proof given | — | :60 | looks-right |
| S20 | `STATUS\|slow variation of beta_k ⇔ slow variation of delta, with delta(n) ~ beta_k(D_n)\|proved` | Converse transfer | proof given | — | :62 | looks-right — C2 Prop C re-checked |
| S21 | `GAP\|slow variation or an explicit equivalent for either density\|open` | "a further mathematical problem" | stated | — | :60 | looks-right |

### 2.4 `RESEARCH_ROUTES.md`

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| R01 | `STATUS\|G_k(N)→∞ and G_k(N)=o(log N); r_k = N^{1−o(1)}\|known` | Szemerédi plus the constructions | stated | — | :7 | looks-right |
| R02 | `STATUS\|1/6 ≤ liminf log G_3/log log N ≤ limsup ≤ 1/2\|conditional on Raghavan "in manuscript form"` | Exponent window for the deficit | stated | EHPS; Raghavan | :8-11 | looks-right (conditional). The unconditional lower end is 1/9 |
| R03 | `META\|targets\|exponent limit, leading constant, bounded multiplicative estimate and relative error → 0 are four different targets` | Precision hierarchy | stated | — | :12 | looks-right |
| R04 | `META\|example\|adding (log N)^{1/4} to c√log N keeps the exponent and constant but changes the size by an unbounded factor` | Illustration | stated | — | :12 | looks-right |
| R05 | `STATUS\|r_k(N) ≤ r_k(N+1) ≤ r_k(N)+1; r_k(M+N) ≤ r_k(M)+r_k(N); r_k ≤ r_{k+1}\|elementary` | Elementary controls | stated | — | :14 | looks-right |
| R06 | `VALUE\|r_3(3)=2, r_3(4)=3\|RESEARCH_ROUTES` | The density rises from 2/3 to 3/4 | stated | — | :14 | looks-right |
| R07 | `STATUS\|dyadic density r(2^j)/2^j is nonincreasing\|elementary` | From r(2n) ≤ 2r(n) | stated | — | :14 | looks-right |
| R08 | `VALUE\|r_2(N)=1 (N≥1); r_k(N)=N for k>N\|RESEARCH_ROUTES` | Boundary cases | stated | — | :14 | looks-right |
| R09 | `STATUS\|the shortfalls of the two halves of an extremizer of [2^{j+1}] sum to 2r(2^j)−r(2^{j+1})\|elementary` | Joining cost | stated | — | :18 | looks-right |
| R10 | `CONSTRUCT\|countermodel Φ,U (0<γ<1, a=b=0.01)\|monotone, increments ≤ 1, subadditive, Φ(s+t) ≤ Φ(s)+Φ(t)+2b, Φ(t)=a t^γ+O(log(2+t)), yet U(2n)/(2U(n)) → 2^{−b} at n ≈ exp(2^i)` | The elementary properties do not force the asymptotic | "test of the inference" | — | :20-25 | looks-right — the derivative bound, ramp count and 2^{−b} drop check; the "factor of four" rounding detail was not checked |
| R11 | `GAP\|pointwise argument\|needs extremizer or certificate information excluding isolated losses` | "Remaining issue" | stated | — | :27 | looks-right |
| R12 | `META\|certificate scaling\|the period-177 witness falsifies a short-period ansatz; a 4-step certificate can be exact for 8 steps` | Lessons from the finite data | stated | R–Z | :31 | looks-right |
| R13 | `GAP\|bounded-difference scaling\|needs a certificate whose description varies predictably with D` | Matching upper bounds need all states or a compression proof | stated | — | :31 | looks-right |
| R14 | `META\|state equivalence\|continuation (Myhill–Nerode) equivalence; the last (k−1)D bits suffice but may over-retain` | Proposed state rule | stated | — | :33 | looks-right |
| R15 | `META\|dedupe rule\|merge claims only after matching host group, length regime, forbidden steps, normalization, error guarantee and witness or proof dependencies` | Claim-merge protocol | stated | — | :33 | looks-right |
| R16 | `STATUS\|alteration bound: s forbidden steps ⇒ beta ≥ (1−1/k)(ks)^{−1/(k−1)}; enforcing density ρ needs s ≥ k^{−1}((1−1/k)/ρ)^{k−1}\|proved` | Sparse step certificates are impossible | stated | — | :35-38 | looks-right — the optimization p = (ks)^{−1/(k−1)} checks |
| R17 | `STATUS\|beta_k(D)→0 forces the number of retained steps to grow\|corollary` | Consequence | stated | — | :39 | looks-right |
| R18 | `STATUS\|exact k=3 step-family certificates need #S_D ≥ exp(c′(log D/log log D)^{1/6})\|derived, conditional on Raghavan` | A scale for the obstruction | stated | Raghavan Thm 1.4 | :41-45 | looks-right (conditional). Unconditionally exp(c (log D)^{1/9}) via Bloom–Sisask |
| R19 | `META\|encoding\|a formula or potential can encode a huge family in few symbols` | Escape hatch | stated | — | :45 | looks-right |
| R20 | `CONSTRUCT\|carry-free toy (base 2, digits {0,1})\|image {0,1,2,3} contains triples; a fixed alphabet m<B gives exponent log_B m < 1` | Products need guards | stated | — | :49 | looks-right |
| R21 | `META\|EHPS\|building-block area 7/24; functional inequalities (Props 2.1, 2.2) enable lifting` | Route detail | stated | EHPS | :49 | can't-tell — proposition numbers not checked |
| R22 | `STATUS\|a collision gives a 3-AP in an integer sumset; injectivity is insufficient\|elementary` | Testing rule for sum-of-blocks constructions | stated | ERW; Ramanujan J. note | :51 | looks-right — the Ramanujan J. note was not verified (paywall) |
| R23 | `VALUE\|{0,1,3} is 3-AP-free in Z but 1,3,0 is a 3-AP mod 5\|RESEARCH_ROUTES` | Wraparound example | stated | — | :53 | looks-right |
| R24 | `META\|transfer\|a fixed-characteristic power saving cannot transfer directly to the integers` | It would contradict Behrend | stated | — | :53 | looks-right |
| R25 | `META\|restricted differences over F_p^n depend on the difference set (Conlon–Fox–Pham)` | Asymmetry of transfer | stated | Conlon–Fox–Pham PDF | :53 | looks-right — V9 |
| R26 | `STATUS\|z^{r_k} ≤ Z_N(z) ≤ 2^N z^{r_k}; the loss is up to N log 2/log z\|elementary` | Statistical-mechanics route | stated | MOR; Pollard–Codex | :57 | looks-right |
| R27 | `STATUS\|r_k(N)=N−τ; the fractional relaxation admits the constant (k−1)/k (linear optimum)\|elementary` | Naive LP is useless | stated | — | :59 | looks-right |
| R28 | `META\|Korsky\|treats the regime of k near √N (hitting sets)` | Literature pointer | stated | arXiv 2606.01780 | :59 | looks-right — sibling V_blockbusting C16 |
| R29 | `BOUND\|k>=3\|lower\|alteration\|N^{1−1/(k−1)}` | Random deletion bound | stated | — | :61 | looks-right |
| R30 | `META\|Dahia\|forcing at fixed positive density for sparse random differences` | Literature pointer | stated | arXiv 2610.18859 | :61 | looks-right — sibling V_connections V35 |
| R31 | `STATUS\|q-colouring ⇒ N ≤ q r_k(N); dyadic reciprocal mass ≤ r_k(2^j)/2^j; summability suffices for #3; o(1/j) does not\|elementary` | Ramsey and reciprocal-sum links | stated | erdosproblems #3; OpenAI consequences .tex | :63 | looks-right |
| R32 | `META\|#3 vs #142\|an advance on #3 leaves room for very different #142 asymptotics` | Direction of implication | stated | — | :63 | looks-right |
| R33 | `META\|Fourier\|cyclic triple counts include constant triples; equidistribution controls only one-point counts` | Fourier and dynamical routes | stated | Raghavan §§2–4; LSS | :65 | looks-right |
| R34 | `STATUS\|a minimal saturated 3-AP-free set has N−s ≤ 3·C(s,2), so s ≫ √N; the ternary set is saturated at N=3^t with N^{log_3 2} points\|proved` | Reversed objective | stated | — | :67 | looks-right |
| R35 | `META\|diagnostic\|greedy saturation can be polynomially smaller than the maximum` | Algorithm check | stated | — | :67 | looks-right |
| R36 | `HYP\|pattern statistic H_{k,ℓ}(A) as an observable for near-extremizers\|route (not measured)` | Links to Erdős's h(n;k,ℓ) | stated | Er80 pp. 92–93 | :69 | looks-right (as a route) |
| R37 | `GAP\|shared register\|8 open questions with progress criteria and blockers (see §6.2)` | Register table | table | — | :73-82 | n/a — reproduced in §6.2 |
| R38 | `META\|collapsing routes\|hitting-set duality flips the sign of the same error; entropy and maximum differ in quantifiers; fixed-alphabet tensoring and periodic words leave an AP or a density loss` | Routes that collapse | stated | — | :84 | looks-right |

### 2.5 `erdos142-codex-computation/README.md` (the density table rows are D01–D24 in §2.7)

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| C01 | `META\|definitions\|R_{k,D}(n), α_{k,D}; a fixed D retains a positive-density periodic optimizer` | Set-up | definition | erdosproblems | :3 | looks-right |
| C02 | `META\|R–Z\|proved rationality and published every value in the table` | Baseline | stated | R–Z 2010 pp. 313–319 | :7 | looks-right — C2 |
| C03 | `META\|replication\|all 24 equalities are independent replications` | "Independently verified densities" | stated | — | :7, :9 | looks-right — the values match R–Z, but reduced fractions drop R–Z's unreduced quasi-period information (C2 #3) |
| C04 | `STATUS\|Szemerédi's theorem ⇔ α_{k,D}→0 (R–Z)\|cited` | Equivalence | stated | R–Z | :7 | looks-right — C2 §7 |
| C05 | `META\|R–Z addendum\|cyclic words for k=3 up to D=13, skipping 12; Raff's thesis leaves the D=12 witness blank` | Gap filled by this package | stated | 2024 addendum; thesis Fig. 2.6 | :7 | looks-right — C2 §7 and item 9 |
| C06 | `META\|priority\|historical priority for the witness, classifications and bounds is unverified` | Disclaimer | disclaimer | — | :7 | looks-right |
| C07 | `STATUS\|certificate scheme h(v)−h(u) ≥ qb−p; prefix bound q·R_{k,D}(n) ≤ pn + C with C = max h − h(0)\|proved` | Upper certificates with a finite-n bound | stated | — | :15-21 | looks-right — C equals the optimal C* in 24/24 (C2 §4.3) |
| C08 | `META\|caveat\|"this additive constant can exceed the best possible one"` | Possible slack | caveat | — | :21 | looks-right, though never realised (C2) |
| C09 | `COMPUTE\|(3,12) uniqueness\|96,847 states, 140,840 edges; quotient of 96,671 vertices acyclic ⇒ unique periodic optimizer up to rotation and repetition` | Uniqueness proof | proof | local | :25 | looks-right — C2 |
| C10 | `COMPUTE\|step-13 structure of the 177-word\|gcd(13,177)=1; six runs of 3 and two of 4; 10 starts; ⌊t/3⌋ deletions; repaired 48/177; gap 2/3363` | Cost of repairing | stated | local | :27 | looks-right — arithmetic checked |
| C11 | `DENSITY\|beta_3(D=13..18)=6/19` | The period-19 word first fails at step 19; monotonicity | "certifies" | local | :31 | looks-right — this is already exact for D ≤ 18; later "new" values at D = 14..16 and 18 by other lanes duplicate it |
| C12 | `META\|R–Z table ends at D=17; D=18 is an additional equality` | Extension of the published table | stated | — | :31 | looks-right — C2 |
| C13 | `META\|the three period-19 words appear in the authors' 2024 output oENDREplus1.txt` | Cross-check | stated | oENDREplus1.txt | :31 | looks-right — C2, character for character |
| C14 | `COMPUTE\|(3,13) contraction\|three tight 19-cycles; topological order on 204,326 vertices; no other cyclic components` | Uniqueness at D = 13 | proof | local | :33 | looks-right — C2 |
| C15 | `COMPUTE\|D=19 slack bound\|vertex weights 38+g; longest path 145; each 146 edges cost ≥ 1 slack unit` | Upper bound at D = 19 | proof | local | :33 | looks-right — C2 checked the logic (slightly conservative) |
| C16 | `DENSITY\|beta_3(D=19)∈[8/27, 875/2774]` | The displayed interval | displayed | local | :35-38 | looks-right — superseded: Neon 4 reports 8/27 exactly (not re-verified) |
| C17 | `CONSTRUCT\|8 residues mod 27 with ternary digits {0,1}\|avoid all 1 ≤ d ≤ 19` | Least-significant-nonzero-digit argument | proof | — | :40 | looks-right — it works for all d ≢ 0 (mod 27), hence for D ≤ 26 (understated) |
| C18 | `COMPUTE\|lattice over {1..8}\|54/202; 13 minimal, 19 maximal; the only 4-step cores are {1,2,3,4} and {2,4,6,8}; 11 five-step cores including {1,3,4,5,7}` | Classification | exhaustive | local | :44 | looks-right — the JSON matches; C2 |
| C19 | `STATUS\|dilation invariance: residue classes mod g transfer upper and lower densities\|proved` | Why {2,4,6,8} behaves like {1,2,3,4} | stated | — | :44 | looks-right |
| C20 | `META\|constraint_cores.json certifies both frontiers; the verifier requires exactly one applicable conclusion per mask` | Certificate design | stated | local | :46 | looks-right |
| C21 | `STATUS\|plateau theorem: if 1∈S, max density = (k−1)/k iff every d∈S is coprime to k; the first break is at the smallest prime factor of k\|proved` | General deduction 1 | proof | — | :50 | looks-right — argument checked; matches k = 3 (breaks at 3), 4 (at 2), 5 (at 5) |
| C22 | `STATUS\|r_k(L)/(L+D) ≤ α_{k,D} ≤ r_k(L)/L; padding with any m; the factor 1+D/L → k/(k−1)\|proved` | General deduction 2 | proof | — | :51 | looks-right |
| C23 | `META\|environment\|Python ≥ 3.9, standard library only, for verification` | Reproduction | stated | — | :55 | looks-right — C2 |
| C24 | `META\|scope\|finite-step statements only; the large-D rate is open; no solution of #142` | Disclaimer | stated | — | :71 | looks-right |

### 2.6 Code, data, figure, PDF and zip

| # | Key | Claim (short) | Their label | Cited source | Loc | Flag — reason |
|---|---|---|---|---|---|---|
| K01 | `COMPUTE\|half_extension.py\|exact boundary experiment with caps r_k(t), tie collection and template test` | Generator | docstring | — | half_extension.py:1 | looks-right — C2 code review |
| K02 | `COMPUTE\|verify_halves.py\|enumerates halves by bit shifts, rejects pairs above the claimed optimum, rebuilds histograms` | "independently enumerate" | docstring | — | verify_halves.py:1 | looks-right — but the same author wrote it, so it is not independent |
| K03 | `COMPUTE\|period19.py (D=19)\|maxima for periods 20..40 = [5,6,6,6,6,7,7,8,8,8,8,8,8,8,8,9,8,10,8,10,11]; unique best ratio 8/27 at p=27` | Asserted in code | assert | — | period19.py:34-40 | looks-right — C2 reproduced it, and an independent branch and bound agrees |
| K04 | `META\|period19.py\|unrestricted r_3(t) is a valid suffix cap because every integer AP inside 40 consecutive positions has step ≤ 19` | Pruning justification | comment | — | period19.py:20-21 | looks-right — windows are at most 39 long |
| K05 | `META\|period19.py\|"Periods 1 through 19 allow only the empty word"` | A step equal to the period gives x, x+p, x+2p in one class | print | — | period19.py:38 | looks-right |
| K06 | `COMPUTE\|plot_halves.py → half-extension.png\|(3,14): frozen left half 9 vs global 11; best, worst and unrestricted totals for k=3, m ≤ 20` | Figure 1 | caption | — | plot_halves.py; ERDOS_142.md:42 | looks-right — I checked every plotted point against the JSON |
| K07 | `META\|build_report.py\|merges 4 chapters via pandoc → typst into the PDF; Cambria/Calibri fonts with Libertinus fallback; overwrites the PDF in place` | Build script | docstring | — | build_report.py:1, :11, :20, :71 | looks-right — PDF bytes depend on the environment |
| K08 | `META\|Erdos-142-research.pdf\|12-page typeset merge of chapters 1–4; text matches the markdown` | Packet PDF | — | — | PDF | looks-right — the text layer lacks inline math and the letters ő/Ő ("Erds #142"); the table columns extract out of line (can't-tell whether rendering is affected) |
| K09 | `META\|Erdos-142-research-packet.zip\|18 corpus files plus SHA256SUMS.txt` | Packet | — | — | zip | looks-right — payload CRC32 equals the working tree; no script builds it |
| K10 | `COMPUTE\|finite_range.py\|DEFAULT_CASES {3:13, 4:6, 5:5}; BFS window graph, max-plus value iteration, potential relaxation, tight cycle, verify and case modes` | Engine | docstring | — | finite_range.py:1, :9 | looks-right — C2 §5.1 |
| K11 | `COMPUTE\|critical_orbit.py\|D=12 uniqueness; D=13 three cycles; step-13 repair (10 starts, 8 deletions); D=19 bound 875/2774` | Prints these results | print | — | critical_orbit.py:68-104 | looks-right — C2 reproduced |
| K12 | `COMPUTE\|constraint_cores.py\|classifies all 256 masks; prints 54/202, 13 minimal and 19 maximal` | Lattice | print | — | constraint_cores.py:109-111 | looks-right — C2 |
| K13 | `COMPUTE\|certificates.json\|24 records (k, cutoff, density, V, E, word, first progression, potential_iterations, prefix_excess)` | Data (rows D01–D24) | — | — | certificates.json | looks-right |
| K14 | `COMPUTE\|constraint_cores.json\|full word 000101101; 13 minimal families with certificates (cutoffs 4–8, V 106–11,236); 19 maximal families with higher-density words` | Data | — | — | constraint_cores.json | looks-right — e.g. {2,4,6,8} has witness `000010100101100111`, period 18, first AP at step 1 |

### 2.7 `certificates.json`, one row per record (W = word, p = period, s = first progression step, C = prefix constant)

Every row: their label is "independently verified density" (README); the cited source is R–Z's table. Flag: **looks-right**. C2 matched all 24 with Howard policy iteration, Karp's algorithm (V ≤ 5000) and a periodic search, and against R–Z. "R–Z prints" means R–Z gives the unreduced fraction, which C2 showed equals the quasi-period.

| # | Key | W (p) | s | C | V / E | Note |
|---|---|---|---:|---:|---|---|
| D01 | `DENSITY\|beta_3(D=1)=2/3` | 011 (3) | 3 | 2 | 4 / 7 | — |
| D02 | `DENSITY\|beta_3(D=2)=2/3` | 011 (3) | 3 | 2 | 13 / 23 | — |
| D03 | `DENSITY\|beta_3(D=3)=1/2` | 0011 (4) | 4 | 3 | 40 / 65 | R–Z prints 4/8; a second primitive period-8 orbit exists (C2) |
| D04 | `DENSITY\|beta_3(D=4)=4/9` | 000101101 (9) | 9 | 16 | 106 / 169 | — |
| D05 | `DENSITY\|beta_3(D=5)=4/9` | same | 9 | 16 | 278 / 443 | — |
| D06 | `DENSITY\|beta_3(D=6)=4/9` | same | 9 | 16 | 705 / 1117 | — |
| D07 | `DENSITY\|beta_3(D=7)=4/9` | same | 9 | 16 | 1760 / 2692 | — |
| D08 | `DENSITY\|beta_3(D=8)=4/9` | same | 9 | 16 | 4151 / 6314 | — |
| D09 | `DENSITY\|beta_3(D=9)=2/5` | 0000011011 (10) | 10 | 12 | 9526 / 14127 | R–Z prints 4/10 |
| D10 | `DENSITY\|beta_3(D=10)=4/11` | 00010100101 (11) | 11 | 32 | 20944 / 30848 | — |
| D11 | `DENSITY\|beta_3(D=11)=1/3` | 000010011001 (12) | 12 | 10 | 45589 / 66495 | R–Z prints 8/24; 24 extra period-24 orbits (C2) |
| D12 | `DENSITY\|beta_3(D=12)=56/177` | 177-word | 13 | 632 | 96847 / 140840 | Unique periodic optimizer |
| D13 | `DENSITY\|beta_3(D=13)=6/19` | 0000000010110001101 (19) | 19 | 68 | 204380 / 293822 | Three orbits |
| D14 | `DENSITY\|beta_4(D=1)=3/4` | 0111 (4) | 2 | 3 | 8 / 15 | — |
| D15 | `DENSITY\|beta_4(D=2)=2/3` | 011 (3) | 3 | 4 | 56 / 103 | — |
| D16 | `DENSITY\|beta_4(D=3)=2/3` | 001110110111 (12) | 4 | 4 | 364 / 668 | R–Z prints 8/12; no period < 12 attains 2/3 (C2) |
| D17 | `DENSITY\|beta_4(D=4)=3/5` | 01011 (5) | 5 | 10 | 2233 / 3987 | — |
| D18 | `DENSITY\|beta_4(D=5)=4/7` | 0010111 (7) | 7 | 16 | 12903 / 22601 | — |
| D19 | `DENSITY\|beta_4(D=6)=4/7` | 0010111 (7) | 7 | 16 | 71583 / 125184 | — |
| D20 | `DENSITY\|beta_5(D=1)=4/5` | 01111 (5) | 5 | 4 | 16 / 31 | — |
| D21 | `DENSITY\|beta_5(D=2)=4/5` | 01111 (5) | 5 | 4 | 236 / 456 | — |
| D22 | `DENSITY\|beta_5(D=3)=4/5` | 01111 (5) | 5 | 4 | 3345 / 6389 | — |
| D23 | `DENSITY\|beta_5(D=4)=4/5` | 01111 (5) | 5 | 4 | 45132 / 85903 | — |
| D24 | `DENSITY\|beta_5(D=5)=2/3` | 000111101111 (12) | 6 | 10 | 590631 / 1106528 | R–Z prints 16/24 |

### 2.8 `half_extension.json`, one row per record, plus the r_k values it carries

Every row: their label is "exhaustive" (generator plus the same-author verifier); the source is local. Flag: **looks-right** — C2's independent right-to-left solver matched all 50 rows, and r_k matches OEIS A003002/3/4. Columns: r(m), r(2m), number of optimal left halves, histogram of best totals (total×count), PoC = r(2m) − best total, and worst loss = r(2m) − worst total. Rows with PoC > 0 are in **bold**.

| # | Key | r(m), r(2m) | #opt halves | Histogram | PoC / worst |
|---|---|---|---:|---|---|
| H01 | `COMPUTE\|half-ext k=3 m=1\|PoC=0` | 1, 2 | 1 | 2×1 | 0 / 0 |
| H02 | `COMPUTE\|half-ext k=3 m=2\|PoC=0` | 2, 3 | 1 | 3×1 | 0 / 0 |
| H03 | `COMPUTE\|half-ext k=3 m=3\|PoC=0` | 2, 4 | 3 | 4×3 | 0 / 0 |
| H04 | `COMPUTE\|half-ext k=3 m=4\|PoC=0` | 3, 4 | 2 | 4×2 | 0 / 0 |
| H05 | `COMPUTE\|half-ext k=3 m=5\|PoC=0` | 4, 5 | 1 | 5×1 | 0 / 0 |
| H06 | `COMPUTE\|half-ext k=3 m=6\|PoC=0` | 4, 6 | 4 | 5×1, 6×3 | 0 / 1 |
| H07 | `COMPUTE\|half-ext k=3 m=7\|PoC=0` | 4, 8 | 10 | 6×5, 7×4, 8×1 | 0 / 2 |
| H08 | `COMPUTE\|half-ext k=3 m=8\|PoC=0` | 4, 8 | 25 | 6×3, 7×14, 8×8 | 0 / 2 |
| H09 | `COMPUTE\|half-ext k=3 m=9\|PoC=0` | 5, 8 | 4 | 6×2, 7×1, 8×1 | 0 / 2 |
| H10 | `COMPUTE\|half-ext k=3 m=10\|PoC=0` | 5, 9 | 24 | 7×7, 8×16, 9×1 | 0 / 2 |
| H11 | `COMPUTE\|half-ext k=3 m=11\|PoC=0` | 6, 9 | 7 | 8×6, 9×1 | 0 / 1 |
| **H12** | `COMPUTE\|half-ext k=3 m=12\|PoC=1` | 6, 10 | 25 | 8×16, 9×9 | 1 / 2 (two-template best 9; witness {1,2,4,8,9,11,19,22,23}) |
| **H13** | `COMPUTE\|half-ext k=3 m=13\|PoC=2` | 7, 11 | 6 | 9×6 | 2 / 2 |
| **H14** | `COMPUTE\|half-ext k=3 m=14\|PoC=2` | 8, 11 | 1 | 9×1 | 2 / 2 |
| **H15** | `COMPUTE\|half-ext k=3 m=15\|PoC=2` | 8, 12 | 4 | 9×1, 10×3 | 2 / 3 |
| **H16** | `COMPUTE\|half-ext k=3 m=16\|PoC=1` | 8, 13 | 14 | 9×3, 10×6, 11×4, 12×1 | 1 / 4 |
| **H17** | `COMPUTE\|half-ext k=3 m=17\|PoC=1` | 8, 13 | 43 | 9×3, 10×14, 11×16, 12×10 | 1 / 4 |
| H18 | `COMPUTE\|half-ext k=3 m=18\|PoC=0` | 8, 14 | 97 | 9×3, 10×17, 11×28, 12×44, 13×4, 14×1 | 0 / 5 |
| H19 | `COMPUTE\|half-ext k=3 m=19\|PoC=0` | 8, 14 | 220 | 9×2, 10×14, 11×59, 12×97, 13×41, 14×7 | 0 / 5 |
| **H20** | `COMPUTE\|half-ext k=3 m=20\|PoC=3` | 9, 15 | 2 | 12×2 | 3 / 3 |
| H21 | `COMPUTE\|half-ext k=4 m=1\|PoC=0` | 1, 2 | 1 | 2×1 | 0 / 0 |
| H22 | `COMPUTE\|half-ext k=4 m=2\|PoC=0` | 2, 3 | 1 | 3×1 | 0 / 0 |
| H23 | `COMPUTE\|half-ext k=4 m=3\|PoC=0` | 3, 5 | 1 | 5×1 | 0 / 0 |
| H24 | `COMPUTE\|half-ext k=4 m=4\|PoC=0` | 3, 6 | 4 | 5×1, 6×3 | 0 / 1 |
| H25 | `COMPUTE\|half-ext k=4 m=5\|PoC=0` | 4, 8 | 3 | 7×2, 8×1 | 0 / 1 |
| H26 | `COMPUTE\|half-ext k=4 m=6\|PoC=0` | 5, 8 | 2 | 8×2 | 0 / 0 |
| H27 | `COMPUTE\|half-ext k=4 m=7\|PoC=0` | 5, 9 | 9 | 8×3, 9×6 | 0 / 1 |
| H28 | `COMPUTE\|half-ext k=4 m=8\|PoC=0` | 6, 10 | 4 | 9×1, 10×3 | 0 / 1 |
| H29 | `COMPUTE\|half-ext k=4 m=9\|PoC=0` | 7, 11 | 2 | 11×2 | 0 / 0 |
| H30 | `COMPUTE\|half-ext k=4 m=10\|PoC=0` | 8, 12 | 1 | 12×1 | 0 / 0 |
| H31 | `COMPUTE\|half-ext k=4 m=11\|PoC=0` | 8, 13 | 6 | 13×6 | 0 / 0 |
| H32 | `COMPUTE\|half-ext k=4 m=12\|PoC=0` | 8, 14 | 32 | 13×20, 14×12 | 0 / 1 |
| **H33** | `COMPUTE\|half-ext k=4 m=13\|PoC=1` | 9, 15 | 3 | 14×3 | 1 / 1 |
| H34 | `COMPUTE\|half-ext k=4 m=14\|PoC=0` | 9, 17 | 30 | 14×5, 15×22, 16×2, 17×1 | 0 / 3 |
| **H35** | `COMPUTE\|half-ext k=4 m=15\|PoC=2` | 10, 18 | 2 | 16×2 | 2 / 2 |
| H36 | `COMPUTE\|half-ext k=4 m=16\|PoC=0` | 10, 18 | 45 | 16×6, 17×32, 18×7 | 0 / 2 |
| H37 | `COMPUTE\|half-ext k=5 m=1\|PoC=0` | 1, 2 | 1 | 2×1 | 0 / 0 |
| H38 | `COMPUTE\|half-ext k=5 m=2\|PoC=0` | 2, 4 | 1 | 4×1 | 0 / 0 |
| H39 | `COMPUTE\|half-ext k=5 m=3\|PoC=0` | 3, 5 | 1 | 5×1 | 0 / 0 |
| H40 | `COMPUTE\|half-ext k=5 m=4\|PoC=0` | 4, 7 | 1 | 7×1 | 0 / 0 |
| H41 | `COMPUTE\|half-ext k=5 m=5\|PoC=0` | 4, 8 | 5 | 8×5 | 0 / 0 |
| H42 | `COMPUTE\|half-ext k=5 m=6\|PoC=0` | 5, 10 | 4 | 9×1, 10×3 | 0 / 1 |
| H43 | `COMPUTE\|half-ext k=5 m=7\|PoC=0` | 6, 12 | 3 | 11×2, 12×1 | 0 / 1 |
| H44 | `COMPUTE\|half-ext k=5 m=8\|PoC=0` | 7, 13 | 2 | 13×2 | 0 / 0 (two-template best 12 < 13; witness {1,2,3,4,6,7,8,9,11,12,14,16}) |
| H45 | `COMPUTE\|half-ext k=5 m=9\|PoC=0` | 8, 15 | 1 | 15×1 | 0 / 0 |
| H46 | `COMPUTE\|half-ext k=5 m=10\|PoC=0` | 8, 16 | 9 | 15×4, 16×5 | 0 / 1 |
| H47 | `COMPUTE\|half-ext k=5 m=11\|PoC=0` | 9, 16 | 6 | 15×2, 16×4 | 0 / 1 |
| H48 | `COMPUTE\|half-ext k=5 m=12\|PoC=0` | 10, 17 | 4 | 16×1, 17×3 | 0 / 1 |
| H49 | `COMPUTE\|half-ext k=5 m=13\|PoC=0` | 11, 18 | 2 | 18×2 | 0 / 0 |
| H50 | `COMPUTE\|half-ext k=5 m=14\|PoC=0` | 12, 20 | 1 | 20×1 | 0 / 0 |

| # | Key | Flag — reason |
|---|---|---|
| Q01 | `VALUE\|r_3(m), m=1..20 = 1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9\|half_extension.json` | looks-right — A003002 (C2 100/100) |
| Q02 | `VALUE\|r_3(2m), m=1..20 = 2,3,4,4,5,6,8,8,8,9,9,10,11,11,12,13,13,14,14,15\|half_extension.json` | looks-right — A003002 |
| Q03 | `VALUE\|r_4(m), m=1..16 = 1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10; r_4(2m) = 2,3,5,6,8,8,9,10,11,12,13,14,15,17,18,18\|half_extension.json` | looks-right — A003003 |
| Q04 | `VALUE\|r_5(m), m=1..14 = 1,2,3,4,4,5,6,7,8,8,9,10,11,12; r_5(2m) = 2,4,5,7,8,10,12,13,15,16,16,17,18,20\|half_extension.json` | looks-right — A003004 |
| Q05 | `VALUE\|#maximum 3-AP-free subsets of [m], m=1..20 = 1,1,3,2,1,4,10,25,4,24,7,25,6,1,4,14,43,97,220,2\|half_extension.json` | looks-right — A262347 (C2 20/20) |

**Row count:** E 59 + F 48 + S 21 + R 38 + C 24 + K 14 + D 24 + H 50 + Q 5 = **283 claim rows**.

---

## 3. Computations: what was run, inputs, outputs, verification, reproducibility (from their own documents)

| Experiment | Script → output | Inputs / range | Headline output | Their verification | Reproducible per their docs? | Independent status |
|---|---|---|---|---|---|---|
| Half-extension (price of commitment) | `half_extension.py --output half_extension.json` | k = 3, m ≤ 20; k = 4, m ≤ 16; k = 5, m ≤ 14. Brute force over all 2^{2m} words when 2m ≤ 16 | 50 rows: r(m), r(2m), all optimal left halves, completion histograms, a witness per total, a full witness; template tests at (3,12) and (5,8) | `verify_halves.py`: legal halves by bit shifts, rejects any pair above the claimed optima, rebuilds histograms and template values | Yes: `ERDOS_142.md:71-75`, Python ≥ 3.10 | C2: regeneration byte-identical (0.4–0.6 s); independent solver 50/50; OEIS 100/100; A262347 20/20 |
| Figure | `plot_halves.py` → `half-extension.png` | `half_extension.json`, k = 3 | Figure 1 | none | **Undocumented** (not in the reproduction block); needs matplotlib; overwrites the PNG | This read: every plotted value matches the JSON |
| Finite-range densities | `finite_range.py generate` → `certificates.json`; `verify`; `case --k --cutoff` | k = 3, D ≤ 13; k = 4, D ≤ 6; k = 5, D ≤ 5 | 24 records: density, word, first AP step, V, E, potential-iteration count, prefix constant | `verify` rebuilds the graph with strings, re-runs the relaxation, and checks every edge inequality, the prefix bound and the word's avoidance at every phase | Yes: README:57-69, Python ≥ 3.9, standard library | C2: generation byte-identical (51 s); verify 21 s; Howard, Karp and periodic search 24/24; R–Z 24/24 |
| Critical orbits | `critical_orbit.py` (prints only) | D = 12, 13; step-13 repair; D = 19 slack | Unique 177-orbit; three 19-orbits; 10 starts and 8 deletions; bound 875/2774 | contraction and topological sort | Yes: README:59 | C2: reproduced (9.8 s); uniqueness re-proved with a different potential; bound logic checked by reading |
| Constraint lattice | `constraint_cores.py generate/verify` → `constraint_cores.json` | all 256 subsets of {1..8}, k = 3 | 54 force 4/9, 202 higher; 13 minimal, 19 maximal | each mask checked against both frontiers | Yes: README:58, 67 | C2: independent Howard run, 0 disagreements |
| D = 19 periodic search | `python -B period19.py` (imports `half_extension`) | periods 20..40 at D = 19 | maxima list; unique best 8/27 at p = 27 | internal asserts | Yes: `ERDOS_142.md:74` | C2: reproduced (1.9 s); independent search to p ≤ 68 found no improvement |
| Packet assembly | `build_report.py` → PDF; the zip was built by hand | the four chapters | 12-page PDF; zip with `SHA256SUMS.txt` | none | **Partly.** pandoc (or pypandoc), the `typst` Python package and Cambria/Calibri fonts are needed; the bytes depend on the environment; no zip script exists | This read: PDF text equals the markdown; zip payload CRC32 equals the working tree |

Reproducibility notes:
- **Determinism.** No randomness or seeds are used; every computation is exact integer or Fraction arithmetic.
- **Overwriting.** `generate` and `plot` and `build` overwrite the shared outputs in place (C2 #4).
- **Running in place.** Since C2, another lane ran the corpus's `finite_range.py` in place. A traceback in `lab/out/beta3_D19.err` shows the corpus path. The `case` mode only prints, and `certificates.json` keeps its 21:18:49 timestamp.

---

## 4. Unique contributions (what a careful literature dossier would probably lack)

1. **The price-of-commitment experiment.**
   - Exact data for 50 cases, covering every optimal left half and its best completion.
   - The headline: in **9/50** cases no optimal left half extends to a global optimum.
   - Two-template failures at (3,12) and (5,8).
   - The (3,14) example: unique left half 1 + C₃ completes to 9, while r₃(28) = 11.
   - This is a concrete, checkable obstruction to recursion that keeps only maximum states. The literature does not tabulate it.
2. **The ternary saturation lemma as the mechanism.** It links three facts: the m = 14 blockage, the mod-27 witness for D = 19, and the reversed (saturation) objective, where minimal saturated sets have size between √N and N^{log₃2}.
3. **Explicit integer-potential certificates for 24 bounded-difference densities**, including:
   - the **177-word at D = 12**, missing from Raff–Zeilberger's 2024 output and from Raff's thesis;
   - a **uniqueness proof** for that periodic optimizer;
   - the classification at D = 13 (three 19-cycles).
4. **New finite-range values.**
   - β₃(D) = 6/19 for all **13 ≤ D ≤ 18**, extending the published table by D = 18.
   - A rigorous enclosure **8/27 ≤ β₃(19) ≤ 875/2774**, the first proved drop below 6/19, obtained by a slack-propagation argument with longest tight path 145.
   - Since the corpus was written, Neon 4 reports that the lower end is the exact value for 19 ≤ D ≤ 26.
5. **The constraint-core lattice.**
   - 54/202, with 13 minimal sufficient and 19 maximal insufficient families.
   - {1,2,3,4} and {2,4,6,8} are the only 4-step cores.
   - This is a concrete warning that one density value can stand for different constraint sets, which matters for deduplication.
6. **The initial-plateau theorem.** The density (k−1)/k first breaks exactly at the smallest prime factor of k.
7. **The bounded-difference to unrestricted bridge.**
   - The sandwich.
   - The **window theorem** (ratio → 1 off a log-density-zero set of cutoffs, uniformly in the window start).
   - **Extremizer equidistribution on typical dyadic scales.**
   - The **slow-variation equivalence**: a ratio-one asymptotic transfers between β_k and r_k exactly when either one is slowly varying.

   The engine is borrowed from Pollard–Codex, but these statements about β_k(D) are, as far as I know, not in the literature.
8. **Separation observations.**
   - r₃/r_m → 0 for m ≥ 65.
   - Some fixed j ≤ 64 has liminf r_j/r_{j+1} = 0.
   - Both are conditional on Raghavan for the threshold 65, and unconditional at m ≥ 513 (see §5). They are a modest partial answer to Szemerédi's r_k/r_{k+1} remark in Er80.
9. **The sparse-certificate obstruction.** A family of s forbidden steps cannot force density below (1−1/k)(ks)^{−1/(k−1)}. Hence exact k = 3 step-family certificates need #S_D ≥ exp(c′(log D/log log D)^{1/6}), which is superpolylogarithmic.
10. **The countermodel Φ/U.** Monotone, 1-Lipschitz, subadditive and almost multiplicative sequences with the correct leading deficit can still have sporadic dyadic losses. This is a clean no-go for "soft" proofs of an asymptotic.
11. **Methodological framings.**
    - The four-level precision hierarchy: exponent, constant, bounded factor, relative.
    - The controlled-spacing subsequence lemma.
    - Continuation-equivalence state reduction.
    - A **claim-merge rule** for model outputs: match host group, length regime, forbidden steps, normalization, error guarantee and dependencies.
12. **Literature hygiene, all verified correct here or by siblings.**
    - Raghavan's abstract and Theorem 1.4 differ.
    - The Kıral aiXiv/arXiv identifier collision.
    - The OpenAI Lean scope versus the manuscript.
    - The prior dossier's wrong arXiv ID.
    - The Er80 off-by-one convention.
    - The Szemerédi attribution of the r_k/r_{k+1} remark.
    - J. M. Pollard (1974) is kept distinct from Jordan Pollard (2026).
13. **A cross-model screen** of the GLM report (T2 refuted, T3 constrained, O-C1 critiqued) and of the evidential value of reruns.
14. **The only figure** in the multi-model corpus showing the commitment gap (`half-extension.png`).

---

## 5. Suspected errors, overclaims and stale information

### 5.1 Findings, in order of consequence

| # | Severity | Finding | Evidence |
|---|---|---|---|
| X1 | medium | **A preprint is called a theorem, with ambiguous dating.** `ERDOS_142.md:19` says "Raghavan's May theorem" and `:23` "conflict with Raghavan's theorem". FRONTIER:17 says "May 2026 preprint"; ROUTES:8 says "theorem in manuscript form". Derived claims that depend on it (F36 threshold 65, R02 liminf ≥ 1/6, R18 #S_D exponent 1/6, E20) are not uniformly tagged as conditional. | arXiv: v1 27 Mar 2026, v2 1 May, v3 15 May (V1). The sibling `opus-dossier/round2/SOURCE_AUDIT.md` R2-R02/R03 found two printed errors in v3, both harmless to fix. Downstream, the repository's `AGENTS.md` ("do not use the stale 1/9") and `.cursor/rules/build-standard.mdc` hard-code the preprint as the frontier, and `SOURCES.md` repeats "Raghavan (May)". |
| X2 | low | **Robustness is understated.** The qualitative separation (r₃/r_m → 0; some adjacent liminf = 0) follows **unconditionally** from Bloom–Sisask's 1/9 at m ≥ 513, or from Kelley–Meka's 1/12 at m ≥ 4097. Only the threshold 65 needs Raghavan. Likewise the GLM T3 objection is unconditional below 1/9, and R18 holds unconditionally with exponent 1/9. Omitting this makes the results look more fragile and more novel than they are. | ⌈log₂513⌉ = 10 > 9; ⌈log₂4097⌉ = 13 > 12 |
| X3 | low-medium | **Notation collides inside the merged packet.** α denotes four things: α_k(N) = r_k(N)/N (FRONTIER:13), the bounded-difference slope α_{k,D} (README:3), the exponent α = 1/⌈log₂k⌉ (SCALE_COMPARISON:9), and the "α₃" inside L ≍ log(2/α₃) (FRONTIER:23). β_k(D) (ERDOS_142 and SCALE_COMPARISON) is the README's α_{k,D}. Other lanes call the slope δ_k(D) (C2 and opus) or "beta" (lab). The PDF merges all four chapters, so α changes meaning between pages. | Read across the files and in the PDF text |
| X4 | low | **Verification is common-mode.** The "independent verifier" and the "two exhaustive integer algorithms" are by the same model. | C2 #6. Since mitigated by C2's independent solvers and OEIS checks |
| X5 | low | **Statements are understated.** The 8/27 witness is valid for all D ≤ 26, but only D = 19 is stated. The prefix constant C is optimal in 24/24 cases, but the README only warns that it "can exceed the best possible one". | C2 #2, #7; the digit argument checked here |
| X6 | low | **Reduced fractions drop quasi-period information** that R–Z's unreduced fractions encode (4/8, 8/12, 4/10, 8/24, 16/24). | C2 #3 |
| X7 | low | **The formal statement is cited without its defect.** `ERDOS_142.md:9` cites DeepMind's 142.lean as "statement and distinct variants". It does not say that the headline statement (`answer := sorry`, `r k N ~ answer k`) is satisfiable by `answer := r k`, or that `variants.lower` is tagged open although the OpenAI Lean bound implies it. | 01 dossier formal-conjectures row; Neon AUDIT_LEDGER_R7 F07. The corpus does state the general principle (FRONTIER:3, ROUTES:82) |
| X8 | low | **An identity is stated as fact.** "[name] asks…" (inferred name redacted 2026-11-30) — the comment is by forum account `jleng01` (9 Aug 2026). Identifying it with a named researcher is plausible but unverified. | 01 dossier lines 130–131 |
| X9 | info (stale) | **The open interval for β₃(19) has been overtaken.** The corpus leaves the exact value "undetermined". At 2026-11-30 00:05 (commit `e8e976c`) Neon 4 reported β₃(19..26) = 8/27 exactly (V(19) = 14,273,328, E = 19,925,242, a Rust solver plus an independent verifier), and `CHANGELOG.md` records an independent C++ replay. If correct, the corpus's 875/2774 upper bound was far from tight and the lower witness is optimal. **Not re-verified here.** A Python run of the corpus's own `finite_range.py` at D = 19 and 20 failed with `MemoryError`. | `seats/neon-report.md:34`; `BOUND_ZOO.csv` ASB09; `FINDINGS.tsv` D03; `lab/out/beta3_D19.err` |
| X10 | low (can't-tell) | **PDF text layer.** `pdftotext` drops every inline math glyph and the letters ő and Ő (giving "Erds #142" and "ERD S"), and extracts the table columns out of line. I could not render the pages to see whether only the text layer is affected. At minimum the PDF is not searchable or accessible for its mathematics. | `research.txt` in the scratchpad |
| X11 | low | **Packet reproducibility.** The PDF and zip bytes are not reproducible: fonts and tool versions vary, and no script builds the zip. `SHA256SUMS.txt` was not opened, so its claims are unverified. The figure and PDF steps are missing from the reproduction block. | `build_report.py:20`; `ERDOS_142.md:71-75` |
| X12 | low | **Outputs are written in place** in a multi-agent folder (`generate`, `plot`, `build`), and other lanes now run the corpus scripts in place. | C2 #4; the lab traceback |
| X13 | low | **Presentation.** The `ERDOS_142.md` table mixes PoC = 0 rows ((3,7), (3,18)) with PoC > 0 rows without marking which is which, and the prose never lists the 9 failing cases. | `ERDOS_142.md:31-38` versus H-rows |
| — | resolved | C2 #10 flagged "two URLs for the Pollard–Codex manuscript". The Railway-hosted URL is the PDF linked from the Diderot landing page, so the citation is consistent. | sibling `SOURCE_AUDIT.md` row 19 |

**Hallucinations or invented citations: none found.** Thirteen citations were checked directly (V1–V9) or by siblings (Korsky, Dahia, Kıral, Pollard–Codex), and all exist and support the corpus's use. **Not checked:**
- *A note on sumsets of progression-free sets* (Ramanujan J., `s11139-025-01157-9`): paywall redirect.
- Gasarch–Glenn–Kruskal PDF URL.
- Green–Tao and Szemerédi DOIs; O'Bryant EJC link.
- DeepMind commit `d0fda09`.
- `09-consequences.tex` at `3344da5`.
- The user's prior status file: skipped to keep personal identifiers out of external requests; Neon verified it.

### 5.2 Verification of the most consequential items (primary sources, 2026-11-30)

| # | Item | Source checked | Outcome |
|---|---|---|---|
| V1 | Raghavan arXiv 2603.27045: existence, exponent, date | arXiv abs page | **Confirmed.** "Improved Bounds for 3-Progressions", R. Raghavan. v1 27 Mar 2026, v2 1 May, v3 15 May. The abstract gives exp(−c (log N)^{1/6}(log log N)^{−1})N. Theorem 1.4's (log log N)^{−1/6} is per the sibling SOURCE_AUDIT §2.3. Supports F15 and F25; shows "May" is a revision date (X1). |
| V2 | erdosproblems #142: status, prizes, edit date, forum | page (Tavily snapshot) plus forum thread page (accessed 2026-11-30) | **Confirmed.** Open; $10000 [Er81], $1000 [Er97c], $5000 at #3; "last edited 27 November 2026"; the r_k/r_{k+1} remark; the forum asks whether to expect an asymptotic at all, not just on a subsequence. |
| V3 | erdosproblems #3: "arbitrary inverse-log powers for all k ≥ 3" | page | **Confirmed.** "r_k(N) ≪_C N/(log N)^C for every C > 0 (now known for all k ≥ 3)"; a formalised proof; "A companion PDF claims … exp(−(log N)^{c_k})N". |
| V4 | openai/math `lean/docs/159.md` @adc7f12 | GitHub | **Confirmed.** The selected theorem is the reciprocal-sum consequence, and the paper's quantitative bound "is outside this statement". The (loglog)^{1+η} predicate in Model.lean is per sibling V_openai L22. |
| V5 | Morris–Ortega–Rué arXiv 2607.17746 | arXiv abs | **Confirmed.** 20 Jul 2026. For k ≥ 5, 2^{r_k(1+o(1))} on an infinite sequence; for k ≥ 3 and all n, 2^{O(r_k)}. Θ follows with the trivial lower bound. |
| V6 | arXiv 2611.03316 is about graphene | arXiv abs | **Confirmed.** Haseeb and Idrisov, "Electron–phonon cooling noise in monolayer and bilayer graphene", cond-mat.mes-hall, 2 Nov 2026. |
| V7 | EHPS arXiv 2406.12290 | arXiv abs | **Confirmed** (paper and claim). The abstract states only "first quasipolynomial improvement" over Behrend without the constant. The constant's base conversion was checked algebraically here, and the sibling V_k3-lower confirms C = 2√log₂(24/7). |
| V8 | Elsholtz–Ruzsa–Wurzinger DOI 10.4064/aa250115-14-7 | IMPAN / ISTA records (web search) | **Confirmed.** "Sumset growth in progression-free sets", Acta Arith. 220 (2025) 289–303. |
| V9 | Conlon–Fox–Pham `restrictedaps.pdf` | PDF, page 1 | **Confirmed.** "A note on arithmetic progressions with restricted differences": slice rank, F_q^n. |
| V10 | Ramanujan J. note `s11139-025-01157-9` | Springer | **Inconclusive** (authentication redirect). |

Tooling notes: Firecrawl was out of credits; a direct fetch of erdosproblems returned 403, so Tavily was used; doi.org failed DNS resolution, so a web search was used.

---

## 6. Their gaps, blind spots and open questions (copied faithfully, deduplicated)

### 6.1 Stated gaps and limitations

Quotation marks mark verbatim wording; the rest is close paraphrase. Duplicates across files are merged and both locations given.

- G01. "The value of β_k(D) at large D and the behavior at exceptional cutoffs both remain unknown." (ERDOS_142:11)
- G02. The scale comparison is "a derivation in this report, with priority and independent review open." (ERDOS_142:11; SCALE_COMPARISON:5 "carries no claim of priority")
- G03. "Closing the displayed interval now requires either a longer-period improvement or a sharper upper certificate. Its exact value remains undetermined in this work." (ERDOS_142:63; README:40)
- G04. Keeping every inclusion-maximal local set preserves exactness, but "That rule alone supplies no compression guarantee. A boundary description must retain which cross-boundary progressions a candidate completes." (ERDOS_142:46)
- G05. Uniqueness concerns periodic optimizers only: "Nonperiodic maximizing configurations can still differ on zero-density sets." (ERDOS_142:56; README:25)
- G06. "The graph can grow exponentially with D." / "State counts grow rapidly with (k−1)D." (ERDOS_142:50; README:71)
- G07. "The long external proofs were not independently certified in this investigation. … The named outside model teams have supplied no review verdict for this packet." (ERDOS_142:77)
- G08. The question of the forum user jleng01 (inferred name redacted 2026-11-30): is there reason to expect a full-sequence asymptotic, rather than one along a subsequence? (FRONTIER:3)
- G09. "A useful intermediate target is to identify even the exponent governing log(N/r_k(N))." (FRONTIER:3)
- G10. Kıral's removal of the loglog loss: "Independent verification remains outstanding here." (FRONTIER:23)
- G11. OpenAI: "The manuscript's stronger inequality lies outside the selected formal statement. We inspected the statements and did not rerun the formalization." (FRONTIER:25)
- G12. The 65-separation "gives neither its identity nor a full limit at any fixed adjacent pair. … The optimal separation threshold remains undetermined." (FRONTIER:36)
- G13. Subsequence route: "The hard inputs are the independent approximant and the density of verified scales relative to its growth." (FRONTIER:38)
- G14. Entropy: "Its own asymptotic and the passage to every scale remain separate tasks." Pollard–Codex: "The exceptional lengths could still form an infinite set" and the claim "leaves the all-N counting question open". (FRONTIER:42-43)
- G15. Popular sums: "A transfer needs information on where those popular sums land." (FRONTIER:44)
- G16. The window theorem "continues to allow individual exceptional octaves at arbitrarily large scales." (SCALE_COMPARISON:16)
- G17. "A pointwise conclusion at every D would require an argument that controls the remaining shells individually." (SCALE_COMPARISON:46)
- G18. Equidistribution "concerns one segment at a time … Correlations between several points, including the progressions whose absence defines the problem, can persist." (SCALE_COMPARISON:58)
- G19. "Establishing that slow variation, or finding an explicit equivalent for either density, is a further mathematical problem." (SCALE_COMPARISON:60)
- G20. "A pointwise argument needs information about actual extremizers or their certificates that rules out isolated losses." The countermodel is "a test of the inference, with no realization as an extremal AP function asserted." (ROUTES:25-27)
- G21. One needs a certificate "whose description varies predictably with D"; "a matching upper bound requires all admissible states or a proof compressing them." (ROUTES:31)
- G22. To shorten the state: "exhibit the transition rule and prove it handles every difference, or find two merged prefixes with different legal suffixes." (ROUTES:33)
- G23. Bounded-size step families cannot certify decreasing densities; "The inequality leaves room for structured or weighted summaries of many steps." (ROUTES:39, 45)
- G24. A numerical partition-function fit "still needs a proved error at the chosen N, z". (ROUTES:57)
- G25. "Strong upper certificates need constraints expressing interactions among different progressions." (ROUTES:59)
- G26. Random differences: applying Dahia near density r_k(N)/N "requires quantitative uniformity as the density vanishes." (ROUTES:61)
- G27. The Fourier route needs "the size, density gain and losses of boundary regularization with enough accuracy to match a construction." (ROUTES:65)
- G28. The H_{k,ℓ} pattern statistic is "an observable for near-extremizers which the present finite experiments do not yet measure." (ROUTES:69)
- G29. "Historical priority for the witness, classifications and additional bounds is unverified." (README:7)
- G30. "The evidence here establishes finite-step statements, leaves the large-D rate open and supplies no solution of Erdős #142." (README:71)

### 6.2 Their open-question register (`RESEARCH_ROUTES.md` §6, verbatim)

| Question | What would count as progress | What currently blocks the inference |
|:---|:---|:---|
| Does the three-term deficit have an exponent limit? | Bound its limsup and liminf by the same number, or exhibit separated subsequential limits. | Present bounds leave a genuine interval, even before constants. |
| Can the finite-range slope be estimated for arbitrary D? | A parameterized family of matching certificates or a proved tight variational principle. | Individual cycles and fixed step families eventually admit forbidden larger steps. |
| Can the exceptional cutoffs be removed? | Prove slow variation of either density, directly control every bad shell, or construct true extremizers exhibiting persistent dips. | A logarithmic mean permits isolated losses. |
| Can recursion preserve the global maximum affordably? | Prove that a smaller boundary description respects all legal continuations, or quantify its controlled loss across levels. | Both freezing and deleting from local maxima fail in explicit instances. |
| Can the lower construction beat the known scale? | Give an infinite family with a proved integer transfer, quantify losses, optimize dimension with N, compare to the EHPS or Rankin constants. | A larger finite seed need not amplify. |
| Can one locate an adjacent pair whose ratio tends to zero? | Identify a fixed j and prove a full limit for that pair. | The three-versus-sixty-five comparison yields a fixed-index liminf and allows switching between indices. |
| Can entropy give a full asymptotic? | Estimate the counting function independently and control its ratio to the extremal number at every length. | Existing all-length comparison loses a constant and the sharper counting claims permit exceptional lengths. |
| Can a proof assistant certify progress? | State the intended explicit function, ambient domain and error, isolate imported theorems, and close the proof without placeholders. | A formalized question, a weaker comparator, or a certificate for finite input proves a different statement. |

Their closing assessment (ROUTES:84): "The remaining opportunities lie in controlling how a witness changes as its scale changes, matching a construction to an upper bound, and preserving genuine exceptions when the evidence supports only an average."

### 6.3 Blind spots the corpus does not list (this reader's additions)

- It does not mention the vacuity of formal-conjectures #142 (X7), and it does not tabulate which of its own results are conditional on the Raghavan preprint (X1, X2).
- It does not test PoC ≤ Δ, unequal splits or larger m (C2 later observed PoC ≤ Δ in 50/50 rows), and it does not test whether the n = 14 ternary bottleneck has analogues for k = 4 and 5 (C2 suggestion 7).
- It does not compute the minimal automaton of the window language: is I_k((k−1)D) compressible?
- It gives no comparison between its β_k(D) data (D ≤ 13) and any asymptotic fit. The lab's later fits show that the data cannot discriminate the exponent (`e2e-results.txt`: all R² ≈ 0.86).

---

## 7. Process and meta observations

1. **Packet framing.** The corpus is written as a finished deliverable "prepared for" the user: four chapters, a typeset PDF, a zip with checksums, reproduction commands and honest provenance disclaimers ("no priority claim", "not independently certified", "no review verdict"). It uses prose qualifiers rather than [PROVEN]/[HEURISTIC]-style tags, which makes claim status harder to extract mechanically.
2. **No coordination protocol in the corpus.** It predates `AGENTS.md`, the seat charters and `MERGE_PROTOCOL.md` (all from 22:10 on), and it contains **no instructions addressed to other agents**. Its cross-model behaviour is limited to critique: it screens the GLM report and implicitly weighs the Opus rerun. It also proposes a claim-merge rule (ROUTES:33) that anticipates the later dedupe machinery.
3. **Edited while being audited.** During C2's audit window (21:34–22:32):
   - `period19.py` appeared (21:35:49), resolving a dangling reference;
   - the README (21:35:05) and `ERDOS_142.md` (21:36:29) were rewritten;
   - `build_report.py` was rewritten and the PDF rebuilt (21:37);
   - the zip was built (21:38:04).

   Nothing has changed since; the corpus is clean against `HEAD` as of 00:22.
4. **Publishing.**
   - The repository orchestrator committed the entire corpus, including the 472 KB PDF and a 434 KB zip that duplicates every source, into a **public** GitHub repository in the initial commit `25c8b6b`, under the user's git identity. Later commits by the same orchestrator have not touched the corpus.
   - CI (`.github/workflows/ci.yml`) runs the corpus's `verify` scripts on every push, informational only (`continue-on-error`).
   - No corpus file performs publishing actions itself.
5. **Privacy.**
   - *In the corpus:* `ERDOS_142.md:17, :19, :77` and the PDF contain the user's GitHub handle and a pinned link into the user's other public repository. There are no emails, no real name of the user, no tokens and no local paths. Third-party names are those of public authors.
   - *Outside the corpus but in the same public repository:* `seats/PROVENANCE.md` states the owner's full real name, and `e2e-results.txt` records a local Windows user-profile path that reveals the account name. The user may want both removed.
   - *This file:* `git ls-files` shows that our own `research_notes/` dossier is **tracked**, so this file will probably be committed and pushed publicly by another agent. It was written without personal identifiers for that reason.
6. **Attribution is unreliable in the repository.** The corpus never names its own model, every commit carries the same identity, and the orchestrator's `PROVENANCE.md` misattributes `ERDOS_142.md` (§1.4 A7). A one-line provenance header in each file would remove the ambiguity.
7. **AI citing AI.** The corpus's main "derived" theorem reuses the engine of an AI-authored, unreviewed manuscript (Pollard–Codex, whose `.tex` author line is "OpenAI Codex with collaborating AI agents"). It is transparent about this, and the argument is elementary and was re-checked (C2; sibling SOURCE_AUDIT §3.4; §2.3 here). Still, "derived in this report" should be read as "re-derived for a new quantity".
8. **Downstream propagation of corpus claims.** The corpus feeds:
   - `AGENTS.md` ("Current frontier (2026-11-29) — do not use the stale 1/9");
   - `.cursor/rules/build-standard.mdc`;
   - `SOURCES.md` (S20, S26, S37, "Raghavan (May)");
   - `BOUND_ZOO.csv` (B023, B044, ASB09);
   - `FINDINGS.tsv` (D03, D05–D08, D16, M09, M26, M27, M30, X34);
   - `HYPOTHESES.md` (Φ/U);
   - `PROGRAMS.md` and `MYTHS.md`.

   Treating a preprint as a binding frontier inside agent rules is a policy choice worth flagging to the user.
9. **Duplicated effort and novelty overclaim by other lanes.** Commits `ac748d0` ("beta_3(14..16)=6/19 exact") and `0bdf2c9` ("beta_3(18)=6/19 certificate"), and `e2e-results.txt` §8 ("three new exact values"), re-derive what the corpus README already proved for 13 ≤ D ≤ 18 by monotonicity. These are useful confirmations, not new values.
10. **A downstream data error.** `lab/out/beta3.csv` has a column labelled "period" that holds **reduced denominators**: 2, 5 and 3 at D = 3, 9 and 11. The corpus's certificates show minimal periods 4, 10 and 12. A reconciler should not take periods from that CSV.
11. **Mirroring.** Byte-identical copies of four corpus scripts sit in `mcode-lab/probe/`, and of `half_extension.json` in `opus-dossier/lab/`. Copies, or reruns of the same code, are not independent evidence. The corpus itself makes this point (E23).
12. **Safety.** The code is standard-library Python apart from matplotlib, pandoc/pypandoc and typst for the figure and PDF. It makes no network calls, holds no secrets, and passes no user input to a shell (`build_report.py` calls pandoc with a fixed argument list). Nothing hazardous was found. The only operational risk is overwriting shared outputs in place (X12).
13. **Read scope and limits.**
    - Nothing in the corpus was executed or modified, and no git writes were made.
    - The zip was listed but not opened, so `SHA256SUMS.txt` is unverified.
    - The PDF was read as extracted text only, without visual rendering (X10).
    - Neon 4's β₃(19..26) = 8/27 and the C++ replay were not re-verified.
    - Scratch output from this read: `<session scratchpad>/codex_pdf/research.txt` (the PDF text) and `<session scratchpad>/crc_check.py` (the CRC32 comparison).
