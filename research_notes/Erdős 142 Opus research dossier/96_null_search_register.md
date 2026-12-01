AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, merger M2 (gap registry and null-search register)), 2026-11-30 PT.

# 96 · Null-search register of the Erdős #142 dossier

**What this is.** Every recorded search that found nothing (or found less than expected), merged from the workflow-2 `<PREFIX>_nulls.csv` files and grouped by topic. Each row says what was looked for, where, when (PT), what came back and what follows. Paths are relative to the project root.

**Read every row as absence of evidence, not evidence of absence.** A null result is bounded by the tool, the query wording, the index and the date. Many early searches (notes 01-14) did not log their queries; those rows say so. A topic with many independent nulls is stronger evidence than one search, but even then a hidden result in a source that was never searched (§4) stays possible.

## 1. How it was built

Built by `research_notes/Erdős 142 Opus research dossier/reconciled/tools/merge_gaps.py` (run started 2026-11-30 05:51:16 PT).

| Input (relative path) | Rows | SHA-256 (first 16) |
|---|---|---|
| research_notes/Erdős 142 Opus research dossier/reconciled/AC_nulls.csv | 45 | a4b5b789082f8183 |
| research_notes/Erdős 142 Opus research dossier/reconciled/BG_nulls.csv | 24 | 3af4ea22dc5c3445 |
| research_notes/Erdős 142 Opus research dossier/reconciled/CO_nulls.csv | 33 | fac34706db0c3da3 |
| research_notes/Erdős 142 Opus research dossier/reconciled/DL_nulls.csv | 0 | 1984ff1534274fb8 |
| research_notes/Erdős 142 Opus research dossier/reconciled/FA_nulls.csv | 44 | adbe0b9afc6b6b3e |
| research_notes/Erdős 142 Opus research dossier/reconciled/FV_nulls.csv | 9 | e90e92628dbab84b |
| research_notes/Erdős 142 Opus research dossier/reconciled/IL_nulls.csv | 35 | 2a6570dc01eaea52 |
| research_notes/Erdős 142 Opus research dossier/reconciled/IU_nulls.csv | 27 | 76eded4da45d7f72 |
| research_notes/Erdős 142 Opus research dossier/reconciled/KR_nulls.csv | 33 | 7d748490c7d7b448 |
| research_notes/Erdős 142 Opus research dossier/reconciled/LO_nulls.csv | 22 | f8bcba8698060f58 |
| research_notes/Erdős 142 Opus research dossier/reconciled/ML_nulls.csv | 27 | 37f9b4dbb244729c |
| research_notes/Erdős 142 Opus research dossier/reconciled/PL_nulls.csv | 13 | c4618a8b915ea1c0 |
| research_notes/Erdős 142 Opus research dossier/reconciled/SC_nulls.csv | 35 | 14e25e26ea9da818 |
| research_notes/Erdős 142 Opus research dossier/reconciled/SY_nulls.csv | 9 | db1466d2939020ae |
| research_notes/Erdős 142 Opus research dossier/reconciled/UP_nulls.csv | 33 | bc7ecc78da5ee8f1 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XCA_nulls.csv | 14 | 1b3b70da5a349057 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XG1_nulls.csv | 19 | 48a31350923b6ae4 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XG2_nulls.csv | 19 | a38329159b91cb36 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XMC_nulls.csv | 13 | 23fcb0e5febf7897 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XNE_nulls.csv | 24 | 6702bfaf7f552f99 |
| research_notes/Erdős 142 Opus research dossier/reconciled/XOO_nulls.csv | 20 | 46d6040fc8578c95 |

- 498 rows in; 493 rows after merging. Exact duplicates (same query, place, date and result): 0 groups. Hand merges of one search recorded by several clusters: 4 groups covering 9 input rows. Searches of the same target by different lanes, tools or dates are kept as separate rows, because each is separate evidence.
- Topics are assigned by ordered keyword rules over the query, the result and the cluster tag (`NULL_TOPICS` in the script). Inside a topic, rows whose queries share many words form a subject group (column 'Group'), so repeated searches for one target sit together.
- Rows whose finding was later overturned keep their original result; the overturn appears in the result or implication text (for example the Kıral record, Pollard–Codex's public record and note 27).

## 2. Summary by topic

| Topic | Name | Rows | Subject groups |
|---|---|---|---|
| T01 | Tool, access and fetch failures | 15 | 13 |
| T02 | Frontier sweeps: new results, listings and citing papers | 18 | 17 |
| T03 | Bounded-difference densities and the 8/27 plateau | 33 | 29 |
| T04 | Formalization: Lean, Mathlib, formal-conjectures, LeanAPAP | 49 | 44 |
| T05 | OpenAI family 159, AI-generated manuscripts and the AI ecosystem | 54 | 50 |
| T06 | Venue, refereeing and version status of papers | 45 | 30 |
| T07 | Exact values, OEIS data and computational checks | 35 | 32 |
| T08 | Expert beliefs, heuristics and abduction | 10 | 9 |
| T09 | Asymptotic existence, regular variation, meaning and logic | 28 | 28 |
| T10 | k >= 4 bounds and the ratio question | 28 | 27 |
| T11 | Erdos sources, history, prize, site and forum | 22 | 17 |
| T12 | Structure, counting, saturation, supersaturation and games | 26 | 25 |
| T13 | Upper-bound methods, explicit constants and barriers | 35 | 30 |
| T14 | Lower-bound constructions and their novelty | 42 | 35 |
| T15 | Cap sets, finite fields and other analogues and portals | 30 | 27 |
| T16 | Cross-model provenance and this dossier's own coverage | 21 | 20 |
| T17 | Other searches | 2 | 2 |
|  | **total** | 493 |  |

## 3. Register by topic

### T01 · Tool, access and fetch failures (15 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T01.1 | AC-N-045 | Firecrawl scrapes of arXiv pages for this reconciler's spot checks | Firecrawl MCP | 2026-11-30 | Failed: 'Insufficient credits' (allowance resets 2026-11-30 23:26 UTC). | Tool failure, not an absence of content; spot checks were redone via the arXiv API and curl. |
| T01.2 | CO-N-008 | AI/ML/LLM-produced 3-AP-free subsets of [1,N] improving a record; 2025-2026 claims | Web, arXiv, AlphaEvolve study, AgenticEvolve arXiv:2610.31326, OEIS histories | 2026-11-29 | None found (unverifiable negative); one Hugging Face dataset returned HTTP 401. | Do not promote to 'no such work exists'. |
| T01.3 | CO-N-016 | OEIS entry for I_5(n), the number of 5-AP-free subsets of [n] | OEIS search (C2); V_cross's OEIS search timed out | 2026-11-29 | None found (C2); check incomplete (V_cross timeout). | Search by values before treating the list as new. |
| T01.4 | FA-N-002 | FormalConjectures/ErdosProblems/140.lean | raw.githubusercontent.com (main) | 2026-11-29 | HTTP 404 | #140 has no FC statement; plby's #140 statement is the prover's own |
| T01.5 | IL-N-030 | Works citing EPS (arXiv:2401.12802) | Semantic Scholar API | 2026-11-30 | Failed: HTTP 429 twice | Failed query; coverage gap IL-G-010 |
| T01.6 | IU-N-014 | zbMATH batch 1: ab:"regularly varying" & ab:"arithmetic progression"; ab:"Matuszewska" & ab:"progression"; ab:"r_{k+1}"; ab:"Rankin" & ab:"Kelley"; ab:"progression-free" & ab:"ratio"; ab:"three-term" & ab:"longer progressions" | zbMATH Open API | 2026-11-30 | 3 queries failed (non-JSON or null). ab:"r_{k+1}" returned 463 irrelevant hits; progression-free & ratio returned 4 oncology hits; three-term & longer progressions returned 1 irrelevant hit (1147.11011). | No zbMATH evidence of prior statements; the field syntax is unreliable through the API. |
| T01.6 | IU-N-015 | zbMATH batch 2 (plain text): 'regularly varying arithmetic progressions', 'Matuszewska indices subadditive sequence', 'progression-free sets ratio longer progressions Rankin', 'sets without arithmetic progressions of length k and k+1', 'Behrend construction Z_p^n growing p Ellenberg Gijswijt', 'asymptotic formula r_k(n) arithmetic progressions Erdos' | zbMATH Open API | 2026-11-30 | All 6 returned empty bodies (tool failure; single-word queries worked in diagnostics). | Inconclusive; recorded as a tool problem (IU-G-015). |
| T01.6 | IU-N-017 | zbMATH batch 3 (AND syntax): 'regularly varying & progression', 'Matuszewska & progression', 'ti:"arithmetic progressions" & ti:longer' | zbMATH Open API | 2026-11-30 | Empty or null responses. | Inconclusive (tool problem). |
| T01.7 | ML-N-022 | Galambos-Seneta 1973 PDF (AMS) | ams.org PDF via curl (V_extra; reconciler) | 2026-11-30 | HTTP 403 both times. | BGT 1.9/1.10 details remain unverified. |
| T01.8 | ML-N-023 | arXiv abstract page via Firecrawl (2302.07211v2) | Firecrawl scrape (reconciler) | 2026-11-30 | Failed: account out of credits. | Switched to direct curl of arXiv abs pages; recorded as a tool failure. |
| T01.9 | XG1-N-013 | Wiley landing page for doi:10.1112/jlms/s2-8.3.460 | WebFetch | 2026-11-30 | HTTP 403 (tool failure) | Crossref API used instead |
| T01.10 | XG1-N-014 | Gowers vdW bound via Parallel web_search | Parallel MCP | 2026-11-30 | free-tier rate limit (tool failure) | Tavily search used instead |
| T01.11 | XNE-N-019 | erdosproblems.com page fetch by the inventory reader (V1) | erdosproblems.com | 2026-11-30 | HTTP 403; the teorth YAML was used instead | consistent with our no-fetch rule; status taken from the database |
| T01.12 | XNE-N-024 | page rendering of arXiv:1406.3558 PDF | Read tool (needs pdftoppm) | 2026-11-30 | failed (renderer not installed); WebFetch returned compressed bytes; alphaXiv text extraction used instead | tool failure only; content obtained |
| T01.13 | XOO-N-019 | PDF text extraction library in the local Python 3.12 | py -3.12 (pypdf, PyMuPDF) | 2026-11-30 | Neither installed (not installed by policy) | Kıral's Remark 4.7 was read from the lane's MD5-identical capture text instead of our own extraction. |

### T02 · Frontier sweeps: new results, listings and citing papers (18 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T02.1 | BG-N-016 | A direct improvement of the r_4 lower bound after 2024 | One web search by V_blockbusting (M39) | 2026-11-29 | Not found. | EHPS's 3-AP-free sets remain the best published r_4 construction (Hunter's claimed improvements unpublished). |
| T02.2 | IL-N-027 | Works citing EHPS (arXiv:2406.12290) | Semantic Scholar API | 2026-11-30 | 24 citers; none on small-m bounds or block upper bounds | Null among EHPS citers |
| T02.3 | IL-N-028 | Works citing GGK (arXiv:2501.01634) | Semantic Scholar API | 2026-11-30 | 1 unrelated citer (cryptography, 2026) | No third-party flag of Thm 4.18 |
| T02.4 | IL-N-029 | Works citing Elsholtz-Pach (doi:10.1007/s10623-020-00769-0) | Semantic Scholar API | 2026-11-30 | 8 citers; no improvement for m = 7, 8, 9; the list omits EPS and EHPS | Null (coverage incomplete) |
| T02.5 | KR-N-001 | Human paper improving any r_k upper bound for k >= 4 after LSS (2024-2026) | Note 04: WebSearch, Firecrawl, arXiv abstract pages; V_k4plus V09: 2025-26 citing papers, Peluse 2509.22962; note 21: arXiv abstracts Jan 2025-Nov 2026 for k = 4 | 2026-11-29 (04, V_k4plus); 2026-11-30 (note 21) | None found; 2025-26 papers still present Green-Tao (k = 4) and LSS (k >= 5) as best. | The human k >= 4 frontier is unchanged since 2024; the only stronger claim is OpenAI family 159 (paper-only). Negative, corroborated not proved. |
| T02.6 | LO-N-001 | Improvement of C = 2*sqrt(log2(24/7)) or of sqrt(7/24) among works citing EHPS | Semantic Scholar citation graph of arXiv:2406.12290 (24 citing works; abstracts) (03 Q2; V_k3-lower V21) | 2026-11-29 | None found | No published improvement at abstract level; full texts unread, so a hidden improvement is not excluded. |
| T02.7 | LO-N-002 | A 2026 improvement of the k = 3 lower constant | Extended web search (03 Q2); arXiv API and abs:Behrend / progression-free sweeps (V_k3-lower V21) | 2026-11-29 | None found | False negative for non-arXiv venues: 555tery (GitHub commit dated 27 Nov 2026, 2.219010) and Strjker (Zenodo, 29 Nov 2026, 2.219927) existed or appeared within a day; sweeps must include GitHub and Zenodo. |
| T02.8 | LO-N-003 | An arXiv paper (1 Jun-30 Nov 2026) improving the r_3 lower constant | arXiv API keyword sweeps (708 hits) and a full listing of math.CO/math.NT for 18-24 Nov 2026 (441 papers) (21 Q1; V_extra-frontier S25) | 2026-11-30 | None found | Every 2026 lower-constant claim sits outside arXiv and is unrefereed (cross-link: frontier cluster). |
| T02.9 | SC-N-026 | Direct improvements of r_4 lower bounds (2024-2026); post-2011 Rankin/O'Bryant improvements for k >= 4 | Note 13 ('I found none'; no systematic search) | 2026-11-29 | None found | The claim that r_4's best lower bound is inherited from r_3 rests on this null (90 A8). |
| T02.10 | UP-N-001 | 2024–2026 improvements of the Kelley–Meka / Bloom–Sisask / Raghavan upper bounds | alphaXiv discovery (entry for 2603.27045), by note 02 | 2026-11-29 | Only Raghavan as a new upper-bound paper; the other hits (2401.16106, 2406.12290, 2401.12802) were lower-bound papers. | Absence of evidence; later sweeps (note 21) agree on arXiv, while Kıral's claim sits off arXiv. |
| T02.11 | UP-N-013 | Papers improving 1/6 among Raghavan's citers | Semantic Scholar citations API (9 works, Jul–Nov 2026), by V_k3-upper; the arXiv API listing returned HTTP 429 | 2026-11-29 | None improves 1/6; Cao still calls Raghavan's bound the best. | Partial check only (tool failure on arXiv). |
| T02.12 | UP-N-015 | arXiv keyword sweep, 1 Jun – 1 Dec 2026 | arXiv API (query in 21's header) | 2026-11-30 | 708 hits, 338 in math/CS, 69 strong; none states an improved r_3, r_4 or r_k bound. | Absence of evidence within keyword limits. |
| T02.12 | UP-N-016 | arXiv keyword sweep, 1 Jan 2024 – 31 May 2026 | arXiv API | 2026-11-30 | 1,935 hits, 731 in math/CS; nothing beyond the items tabulated in 21 Q0 (Raghavan, EHPS and the other listed papers). | The tabulated frontier is complete within keyword limits. |
| T02.13 | UP-N-017 | Complete math.CO / math.NT listing, 18 Nov 19:00 – 24 Nov 19:00 GMT, cross-lists included | arXiv API | 2026-11-30 | 441 submissions, 63 additive-combinatorics regex matches; none improves an r_k bound. | The previously unchecked window is closed for these two categories. |
| T02.14 | UP-N-021 | Broadened sweep (Salem–Spencer, AP-free, 4-AP, k-AP, corner-free, 3-term; math.CO, NT, CA, DS; cs.CC, DM, IT) | arXiv API (V_extra-frontier-scan-2026 S25) | 2026-11-30 | 20 hits; none states an improvement. | Supports the keyword-sweep null. |
| T02.15 | UP-N-024 | Citing papers stating a new r_k(N) bound or misquoting one | Targeted reading of KMTT, Cao, Sabatini, Xie, Peluse and Kıral (21 Q3) | 2026-11-30 | No new bound; two misquote patterns (KMTT and Cao use the abstract form). | The full citation graph was not retrieved (HTTP 429). |
| T02.16 | UP-N-025 | Citation tracking for OpenAI family 159 | OpenAlex, Crossref (no DOI) | 2026-11-30 | No tracking; only manual hits (Sabatini, Xie). | Uptake of the AI preprint is invisible to citation databases. |
| T02.17 | UP-N-031 | Frontier results beyond the dossier | Targeted searches by 91 (§3 item 6) | 2026-11-30 | No confirmed new frontier result. | Absence of evidence. |

### T03 · Bounded-difference densities and the 8/27 plateau (33 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T03.1 | CO-N-015 | Follow-up publications on bounded-difference AP-free densities after Zeilberger's 2024 addendum | Web search (C2 and V_cross, one each) | 2026-11-29 | None found. | Weak evidence of absence; the Codex/C2/Neon results may be new in print. |
| T03.1 | XMC-N-006 | Follow-up publications on bounded-difference AP-free densities after R-Z | WebSearch for the R-Z title and the topic | 2026-11-30 | None beyond the 2024 addendum. | Weak evidence of absence, consistent with C2 §7. |
| T03.2 | CO-N-025 | Periodic words beating 8/27 at D = 19 | All periods p <= 68 (C2 branch and bound; V_cross MILP infeasibility proofs for p = 41..68) | 2026-11-29 | None. | Consistent with the 8/27 claim of other teams; not a proof for unbounded period. |
| T03.3 | CO-N-026 | Disagreements between C2 and Codex on the 256 step families S in {1..8} | All 256 families (C2 Howard; V_cross DP) | 2026-11-29 | 0 disagreements. | 54/202 classification stands. |
| T03.4 | CO-N-033 | Note 27 (independent check of delta_3(19..26) = 8/27) | research_notes/Erdős 142 Opus research dossier/ folder listing | 2026-11-30 | Not present when CO read its inputs (about 03:30-04:30 PT). | C16's resolution could not be checked by this cluster. [M2: Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.] |
| T03.4 | XCA-N-011 | Workflow-2 note 27 (Neon plateau check) on disk | research_notes folder tree (glob 2?_*.md) | 2026-11-30 | Not found when this map was written. | Neon's 8/27 recorded as another model's result pending note 27. [M2: Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.] |
| T03.4 | XNE-N-023 | note 27 (workflow-2 check of 8/27) | listing of research_notes/Erdős 142 Opus research dossier | 2026-11-30 | absent | beta_3(19) stays open in this file [M2: Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.] |
| T03.5 | LO-N-017 | A probabilistic or heuristic model predicting beta_3 | Sources examined for 24 Q4 (no targeted search) | 2026-11-30 | None found | Blindspot (90 A5). |
| T03.6 | PL-N-001 | Positive cycle at 8/27 in the D = 19 window graph | plateau_gen.c synchronous relaxation from h = 0 (both runs) | 2026-11-30 | None: fixpoint after 136 rounds. | beta_3(19) <= 8/27. |
| T03.7 | PL-N-002 | Edge violating h[v] >= h[u] + 27b - 8 for the published h | plateau_check.py over all 19,925,242 edges rebuilt from strings | 2026-11-30 | 0 violations. | The certificate is valid for the checker's own graph. |
| T03.8 | PL-N-003 | Successor window missing from the vertex set | plateau_check.py, all allowed appends to the 14,273,328 windows | 2026-11-30 | 0 missing. | The enumerated vertex set is closed under transitions. |
| T03.9 | PL-N-004 | 3-AP of step 1..26 in the cyclic extension of Neon's word 000001011010001000010000011 | plateau_check.py words (modular and unrolled scans, 702 start/step pairs) | 2026-11-30 | None; smallest 3-AP step is 27 (start 5). | beta_3(D) >= 8/27 for D <= 26. |
| T03.9 | PL-N-005 | 3-AP of step 1..26 in the cyclic extension of the ternary word (C3 mod 27) | plateau_check.py words | 2026-11-30 | None; smallest 3-AP step is 27. | A second, structurally different optimum (non-uniqueness). |
| T03.10 | PL-N-006 | Affine map a*x + b (mod 27), gcd(a, 27) = 1, taking C3 onto Neon's set | all 486 maps (plateau_check.py words --structure) | 2026-11-30 | None (0 of 486). | Neon N03 holds; the N03/AS18 dispute is an equivocation (PL-X-002). |
| T03.11 | PL-N-007 | Byte difference between run1 and run2 deterministic outputs | SHA-256 of the 16 deterministic files in out/run1 and out/run2 | 2026-11-30 | None. | Outputs are deterministic (BS-B03). |
| T03.12 | PL-N-008 | Fixpoint at 29/98 for D = 19 | plateau_gen.c with a 1,000-round cap | 2026-11-30 | None; an explicit positive 27-cycle was found instead. | 29/98 is refuted; the pipeline can fail. |
| T03.13 | PL-N-009 | Fixpoint at 8/27 for D = 18 | plateau_gen.c with a 1,000-round cap | 2026-11-30 | None; an explicit positive 19-cycle (6/19) was found instead. | The plateau starts exactly at D = 19. |
| T03.14 | PL-N-010 | Published value of beta_3(D) for D >= 18 | Parallel web search, 3 queries (bounded-difference AP-free densities; Raff-Zeilberger; 8/27); Raff-Zeilberger arXiv:0907.2831v2 and the 2024 addendum as recorded in C2 | 2026-11-30 | Nothing relevant (one hit uses 8/27 for an unrelated 4-AP heuristic in Green's JLMS survey). | Novelty unverified; treat the D >= 18 values as possibly known (PL-G-016). |
| T03.15 | PL-N-011 | Change in the OEIS A051013 b-file since workflow 1 | https://oeis.org/A051013/b051013.txt read to standard output at 04:11 PT, against erdos142-opus-computation/cross_model_audit/oeis_downloads/b051013.txt | 2026-11-30 | None: same SHA-256 (a604532b...820d), 933 bytes, Last-Modified 2020-09-29. | The local copy is a valid input. |
| T03.16 | PL-N-012 | Compiler warnings | gcc 16.1.0 -O2 -std=c11 -Wall -Wextra on plateau_gen.c | 2026-11-30 | None. | No warning-level defects flagged. |
| T03.17 | PL-N-013 | Upper-bound certificate for D = 27 in our folders | erdos142-opus-computation/ and the notes folder | 2026-11-30 | None (not attempted; budget). | beta_3(27) < 8/27 remains another model's unchecked claim (PL-G-002). |
| T03.18 | SC-N-011 | Literature on the finite-range (bounded common difference) variant | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | None found | Superseded inside the project: the same quantity is delta_3(D)/beta_3(D) in other lanes (C16); published literature still unchecked (lead: Raff thesis). |
| T03.19 | XCA-N-004 | Raff thesis: D = 12 witness and Fig. 2.7 values (V59 not checked) | Parallel web_fetch (failed: free-tier rate limit), then Tavily extract of the thesis PDF | 2026-11-30 | Found: 'Cyclic set witnesses ... are also given for all values except D = 12.' Fig. 2.7 text layer shows 8/19 at D = 13..17. | C05 and E48 confirmed; C2's 8/19 typo observation confirmed (text layer only). |
| T03.20 | XCA-N-005 | Raff-Zeilberger venue (V58 not checked) | Tavily web search: AMS book page, Zeilberger's pages | 2026-11-30 | Found: Gems in Experimental Mathematics, Contemp. Math. 517 (2010) 313-319, MR 2731080. | C02 confirmed; V58 closed. |
| T03.21 | XG1-N-009 | A051013 | GLM ATLAS, README, CROSS_MODEL, SOURCES, BOUND_ZOO, FINDINGS, AGENTS, HYPOTHESES | 2026-11-30 | 0 hits | GLM's I_3 data and identity are uncited OEIS data |
| T03.22 | XMC-N-002 | alpha_{5,6} in the R-Z table | arXiv:0907.2831v2 table | 2026-11-30 | The k=5 column stops at D=5 (16/24). | No prior value there. |
| T03.23 | XMC-N-003 | alpha_{5,6} in Raff's thesis | Raff PhD thesis (Rutgers 2009) Figs 2.6-2.7 | 2026-11-30 | The D=6 row lists only k=3 and k=4. | No prior value there. |
| T03.24 | XMC-N-004 | alpha_{5,6} or 11/17 on Zeilberger's page and its 2024 addendum | sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html | 2026-11-30 | Only k=3 words up to D=13; no k=5, D=6 entry and no 11/17. | No prior value there. |
| T03.25 | XMC-N-005 | Any prior statement of a bounded-difference 5-AP density 11/17 | WebSearch (standard); Tavily (advanced) | 2026-11-30 | Nothing relevant. | 11/17 is new to our knowledge. |
| T03.26 | XMC-N-013 | Whether Raff's Z_19 witness {1,2,4,13,15,16} is the same orbit as MCode's D=14..16 word | own comparison up to rotation and reflection | 2026-11-30 | Different orbit. | MCode's word is credited to the 2024 addendum (one of the three D=13 orbits), not to the thesis. |
| T03.27 | XNE-N-011 | citation of OEIS A051013 or A262347 in Neon's corpus | grep of neon4-dossier | 2026-11-30 | none (only A003002 is cited) | attribution gap |
| T03.28 | XNE-N-012 | Raff-Zeilberger attribution in Neon's beta claims (CLAIMS C16, C17) | grep of neon4-dossier | 2026-11-30 | R-Z cited only in AUDIT F23/F34 and MASTER, not in the C16/C17 rows | attribution gap |
| T03.29 | XNE-N-013 | R-Z table entries beyond k=3 D=17, k=4 D=8, k=5 D=5 | arXiv:0907.2831v2 p.2 (text via alphaXiv) | 2026-11-30 | none (k = 6 stops at D = 5 with 22/30) | beta_3(18..26), beta_4(9,10), beta_5(6) lie beyond R-Z |

### T04 · Formalization: Lean, Mathlib, formal-conjectures, LeanAPAP (49 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T04.1 | CO-N-010 | OEIS-based files (A003002-A003005, A065825, A262347) in google-deepmind/formal-conjectures | GitHub listing of the formal-conjectures OEIS folder (361 files); Ergezer's own check (25 May 2026) | 2026-11-29 | None (although ErdosProblems/142.lean exists). | Exact values are not formal targets there; Ergezer's Lean files are the only formal targets found. |
| T04.2 | FA-N-001 | Szemerédi theorem, Kelley–Meka, Bloom–Sisask or Rankin declarations in Mathlib | GitHub code search on leanprover-community/mathlib4 (szemeredi_theorem, KelleyMeka, 'Szemeredi') | 2026-11-29 | 0 hits for szemeredi_theorem and KelleyMeka; 'Szemeredi' only in regularity, triangle-removal, Ruzsa–Szemerédi and corners files | Absence likely, not certain (code search incomplete) |
| T04.3 | FA-N-008 | AlphaProof misformalization detection in formal-conjectures | FC history, README, web | 2026-11-29 | No evidence of misformalization runs; one AlphaProof use found later (golfed proof, commit ca59f51d43, 2025-05-06) | The README plan is not visible in practice; the 'no AlphaProof use' null was partly overturned |
| T04.4 | FA-N-011 | Acknowledgements, 'Lean'/'formaliz', named humans in the family-159 paper | PDF text grep (note 14); build/**/*.tex grep (V_openai) | 2026-11-29 | Zero hits | The paper is silent on its formalization and on human involvement |
| T04.5 | FA-N-012 | Family 159 or ErdosReciprocal in lean/formalization.yaml | GitHub (1,985-line file) | 2026-11-29 | Absent (its only 'quasipolynomial' hit is a mean-payoff-games paper) | OpenAI's own catalogue does not list 159 as a formalized main result |
| T04.6 | FA-N-013 | Escape hatches in the Progressions library (sorry, admit, axiom, native_decide, implemented_by, extern, unsafe, opaque, ofReduceBool, sorryAx, csimp, metaprogramming, set_option, #exit, run_elab, run_meta, partial, module, import all) | Static grep of 4,774 files @adc7f12 (note 14; V_openai) | 2026-11-29 | Zero occurrences (13 #eval/run_cmd/initialize hits are identifiers) | No statically visible escape hatch; not a build |
| T04.7 | FA-N-014 | Imports other than Mathlib and internal files in Progressions | V_openai import scan | 2026-11-29 | None (64 import Mathlib, 1,332 import Mathlib.*, 7,976 internal) | The 27 dependency patches are outside the proof's import cone |
| T04.8 | FA-N-015 | Documented lean4checker, lean4lean, nanoda or lake check --paranoid run for ErdosReciprocal | GitHub and web (note 14; V_openai) | 2026-11-29 | None with a primary log (erdosproblemaday's leanchecker claim is an unverified self-report) | Single-kernel trust |
| T04.9 | FA-N-018 | A (log N)^ε-type density bound statement in the OpenAI Lean library | Pattern greps over 4,774 files | 2026-11-29 | None (pattern-limited) | Theorem 1.1 has no formal statement |
| T04.10 | FA-N-027 | #142 in the FC100 evaluation subsets | FormalConjectures/Subsets at bench-v1 and HEAD | 2026-11-29 | Absent from FC100OpenSet1, FC100SolvedSet1, FC100OpenSet2 and FC100SolvedSet2 | Benchmark-fossil risk limited to whole-snapshot leaderboards |
| T04.11 | KR-N-005 | A ratio statement in any version of formal-conjectures 142.lean | All 10 commits (cd70885ba3 to c55b4a316a) searched for 'k + 1', 'k+1', 'succ', 'Tendsto', 'ratio' (04, V_k4plus V23); main re-read (23, V23-12) | 2026-11-29 / 2026-11-30 | No match. | The ratio question is unformalised (KR-G-036). |
| T04.11 | FA-N-032 | A ratio (r_k/r_{k+1}) statement in any version of 142.lean | FC path history (V_k4plus V23); 142.lean at main (23; this reconciler) | 2026-11-30 | None | The [Er80] question is unformalized; issue #8740 proposes it |
| T04.11 | FV-N-006 | A ratio, θ_k, window or regular-variation statement in formal-conjectures | 142.lean, 3.lean and 139.lean at d0fda09, read in full | 2026-11-30 | none | FV142Variants fills the gap locally; issue #8740 proposes the ratio variant |
| T04.12 | FA-N-033 | Commits to 142.lean after c55b4a316a | GitHub commits API | 2026-11-30 | None through main d0fda09 (2026-11-29 14:20 PT) | The c55b4a3 pin is current |
| T04.13 | FA-N-034 | Commits touching the family-159 paper, the Progressions Lean tree or ErdosReciprocal.json after adc7f12 | GitHub commits API path histories | 2026-11-30 | None (HEAD 3344da5) | Single public version |
| T04.14 | FA-N-037 | sorry token in apap APAP/FiniteField.lean | raw file grep (note 10; V18; this reconciler) | 2026-11-30 | None locally; the file imports Convolution/Order.lean, which imports DummyPositivity.lean (14 sorry) | The local null is misleading for axiom status |
| T04.15 | FA-N-039 | Evidence that OpenAI formalized or tried to formalize the triangular-cell route | openai/math sources and docs (V_openai OD13) | 2026-11-29 | None | The written argument is unverified formally |
| T04.16 | FA-N-044 | Palomar registry entry for the #3 proof | Not searched (JS app); FC 3.lean linter opt-out read | 2026-11-29 | Not searched; the opt-out suggests none | Recorded as a gap, not a confirmed absence |
| T04.17 | FV-N-001 | Olivier/Pringsheim lemma (non-increasing summable a ⇒ n·a_n → 0) | Mathlib 0df444a source (case-insensitive grep for olivier, pringsheim) | 2026-11-30 | none found | Proved by hand in FV142A (tendsto_nat_mul_of_antitone_summable) |
| T04.18 | FV-N-002 | Six Mathlib names: Nat.tendsto_log_atTop, Nat.pow_le_iff_le_log, Asymptotics.IsLittleO.eventuallyEq_zero, root sum_le_tsum, Finset.filter_card_add_filter_neg_card_eq_card, Nat.tendsto_pow_atTop_atTop_of_one_lt | #check under Lean v4.33.1 + Mathlib 0df444a | 2026-11-30 | unknown identifier for all six | Used existing replacements (Summable.sum_le_tsum, Finset.card_filter_add_card_filter_not, root tendsto_pow_atTop_atTop_of_one_lt) |
| T04.19 | FV-N-003 | A Mathlib build under the project folder | find .lake under the project; lake-manifest.json of lean/ and neon4-dossier/lean/ | 2026-11-30 | both manifests list no packages; no Mathlib | Used an external read-only Mathlib build (25 §5) |
| T04.20 | FV-N-004 | bubblewrap (bwrap) on the host PATH | which bwrap (Git Bash on the Windows host) | 2026-11-30 | not found | lake check and lake comparator cannot start on this host; a sandbox is needed |
| T04.21 | FV-N-005 | Open pull requests in formal-conjectures about erdos_142 | gh search prs --repo google-deepmind/formal-conjectures erdos_142 --state open | 2026-11-30 | none | A status change to 142.lean would need new outreach (issue #8740 is open) |
| T04.22 | FV-N-007 | A Comparator challenge for QuantitativeDensityTheorem in openai/math | ErdosReciprocal.json and Results/Conclusions.lean at 3344da5 (read today); V_openai L7 | 2026-11-30 | only the reciprocal theorem is targeted | QDT and logarithmic are outside any challenge (FV-G-009) |
| T04.23 | FV-N-009 | An upstream formal-conjectures branch containing commit b33be91 | GitHub API branches-where-head and compare with main | 2026-11-30 | heads no upstream branch; diverged from main | The pin is fork-only (FV-X-008) |
| T04.23 | XG1-N-017 | b33be91 on upstream formal-conjectures main | GitHub API compare main...b33be91 | 2026-11-30 | not on main: diverged, ahead 2, behind 52 | the pin is a non-upstream commit |
| T04.23 | XOO-N-013 | b33be91 on upstream formal-conjectures main | api.github.com .../compare/main...b33be91 | 2026-11-30 | Not on main: status diverged (2 ahead, 52 behind; merge-base f606af1) | b33be91 is a fork commit. |
| T04.24 | IL-N-034 | Erdos / 142 in 555tery's README and lean/README at the pin | GitHub raw files at b5741cbf (grep) | 2026-11-30 | None | No 555tery documentation besides the Lean file |
| T04.25 | KR-N-017 | Independent human verification, exposition or critique of OpenAI family 159 | Note 04; V_k4plus omission 2 (community pages; the ameskandari index shows 'Expert review: None recorded yet') | 2026-11-29 | Only AI-assisted community checks (Comparator runs, AI reading guides); no human expert review. | L1 stays paper-only. |
| T04.26 | KR-N-030 | A Lean ratio variant on Prove2Me | Prove2Me #142 mission page (04; V23-14) | 2026-11-29 / 2026-11-30 | Only the o(N/log N) Lean variant; the ratio appears in prose. |  |
| T04.27 | ML-N-001 | rothNumberNat (bridge between Mathlib's Roth number and FC maxCard) | formal-conjectures repository, GitHub code search (gh search code) | 2026-11-29 (08a, ledger); 2026-11-30 (reconciler) | No hits on all three runs. | No bridge lemma exists; level (i) is formally reachable only after writing it. |
| T04.27 | ML-N-002 | 'extremalNumber maxCard' (bridge between OpenAI and FC definitions) | formal-conjectures repository, GitHub code search | 2026-11-30 (reconciler) | No hits. | SP-02 bridge not present in FC; only an unpublished scratch file is reported (90 D2). |
| T04.28 | ML-N-003 | Open PRs updating erdos_142 / variants.lower | formal-conjectures PRs (gh search prs; file lists checked) | 2026-11-29 (08a, ledger); 2026-11-30 (reconciler) | None; on 2026-11-30 the open PRs matching '142' (#8008, #8073, #5446) touch other files. | The FC inconsistency (erdos_3 solved, variants.lower open) persists. |
| T04.29 | ML-N-004 | General-k Roth number or Szemeredi theorem in Mathlib | mathlib4 master tree | 2026-11-29 (08a) | None found. | Formal statements for k >= 4 need FC/OpenAI definitions or external libraries. |
| T04.30 | ML-N-006 | Literature on what counts as an asymptotic formula for extremal functions; Hardy-field formalizations of #142 | web search (08a) | 2026-11-29 | Nothing found beyond the site remark and one forum comment. | The formula-class question is unaddressed in the literature seen. |
| T04.31 | SY-N-001 | Mazzanti 2002 'plain bases' theorem (exact basis and conventions) | WebSearch (standard): Mazzanti 2002 plain bases Kalmar elementary functions truncated subtraction floor division exponentiation arithmetic term | 2026-11-30 | Only restatements found (arXiv:2505.23787 v1, v2, v4, v5); Mazzanti's Math. Logic Quart. paper itself not found or read | The vacuity argument rests on a 2026 preprint's restatement of the 2002 theorem |
| T04.32 | SY-N-002 | Statement of Mazzanti's basis on the abstract page of arXiv:2505.23787v5 | WebFetch of https://arxiv.org/abs/2505.23787v5 | 2026-11-30 | The abstract names Mazzanti only; the basis and the conventions (0^0 = 1, floor(x/0) = 0) are in the HTML introduction, fetched separately | Cite the introduction, not the abstract |
| T04.33 | XG1-N-008 | Mazzanti \| Kalmar \| arithmetic term | same corpus, plus GLM ATLAS, FORMALIZATION, HYPOTHESES, seats/, lab/sparse_formal/, lean/Erdos142Patched.lean | 2026-11-30 | 0 hits (note 10 only discusses 'elementary functions' informally) | no team considered that an arithmetic grammar can express r_k itself |
| T04.34 | XG1-N-016 | local copy of OpenAI Model.lean (B014 source 'lean/OAI/.../Model.lean') | project lean/ folder | 2026-11-30 | absent (only Erdos142Patched.lean, VerifyAxioms.lean) | the path refers to openai/math |
| T04.35 | XG2-N-004 | b33be91 (Astra/Opus pin) | our notes (grep) | 2026-11-30 | no hits; our pins are c55b4a316a (142.lean) and d0fda09 (main) | Consistent with GR33. |
| T04.36 | XG2-N-011 | '405' in the release description | openai/math README at main 3344da5999 (gh api) | 2026-11-30 | no; README says 730 manuscripts, 375 families, ~42% top-line results formalized | Card 10's 405/185 is not a paper count. |
| T04.37 | XG2-N-012 | '11,299 s' leanchecker time | our notes (grep) | 2026-11-30 | no hits | The figure in the Plan-mode report stays unverified. |
| T04.38 | XG2-N-015 | maintainer response on issue #8740 | GitHub API, google-deepmind/formal-conjectures issue 8740 | 2026-11-30 | open, 0 comments, created 2026-11-29 23:56 PT | The formal fix is not accepted (I05 stands). |
| T04.39 | XNE-N-020 | leanchecker, build, comparator or nanoda logs in Neon's corpus | file listing of neon4-dossier | 2026-11-30 | none archived | kernel claims cannot be audited |
| T04.40 | XOO-N-001 | '8740' in our notes and ledgers | research_notes/Erdős 142 Opus research dossier/*.md (excluding X_*) | 2026-11-30 | 0 hits | #8740 was new to our dossier; checked live (XOO-P1). |
| T04.41 | XOO-N-008 | Code (uncommented) sorry in LeanAPAP Bohr/Basic.lean | raw.githubusercontent.com/YaelDillies/apap/b401f6e/APAP/Prereqs/Bohr/Basic.lean | 2026-11-30 | None; the only 'sorry' is in a commented-out lemma (L351) | Corrects our V24. |
| T04.42 | XOO-N-011 | Maintainer reply or labels on formal-conjectures #8740 | api.github.com repos/google-deepmind/formal-conjectures/issues/8740 | 2026-11-30 | 0 comments, no labels, open | No upstream decision yet. |
| T04.43 | XOO-N-012 | Closure of formal-conjectures #8176 | api.github.com .../issues/8176 | 2026-11-30 | Still open (label misformalization) | Item 1 stale but the issue remains open. |
| T04.44 | XOO-N-020 | Grep of opus Lean files for sorry/admit/native_decide/axiom/implemented_by/extern in code | opus-dossier/lean/*.lean | 2026-11-30 | Matches only in comments | Supports C125, D020 (static only). |

### T05 · OpenAI family 159, AI-generated manuscripts and the AI ecosystem (54 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T05.1 | AC-N-018 | FunSearch 'previous best 496' for the 8-dimensional cap | Nature article text fetched by V_analogues | 2026-11-29 | Not in the fetched text. | Unverified figure. |
| T05.2 | AC-N-042 | Progressions, Salem-Spencer or Behrend sets in OpenAI's omega = 9/4 README | OpenAI preprint README (V_connections V13) | 2026-11-29 | None mentioned. | Supports 'the omega portal no longer uses 3-AP-free sets'. |
| T05.3 | CO-N-007 | 3-AP-free / Salem-Spencer / Behrend problems in the AlphaEvolve 67-problem study | Full HTML of arXiv:2511.02864v3 scanned for 'Salem', 'Behrend', 'three-term', '3-AP', 'progression-free' | 2026-11-29 | 0 hits; 'arithmetic progression' only in a sum-product construction and a bibliography entry (but Problems 6.59 and 6.31 are r_3-adjacent). | No AI sweep attacked r_3 on [N] directly. |
| T05.4 | CO-N-009 | AP-free-set results in the AlphaEvolve white paper | arXiv:2506.13131 (partly scanned) | 2026-11-29 | None found in the parts read. | Incomplete coverage; repository not scanned. |
| T05.5 | CO-N-017 | Venue or refereeing record for X-evolve (arXiv:2508.07932) | arXiv and web (V_computation-lit) | 2026-11-29 | None found. | Treat 2.2203 as an unrefereed preprint claim. |
| T05.6 | FA-N-003 | AI system credited with 'solving' the false erdos_142 or variants.lower during their false windows | web and FC issues/PRs (not systematic) | 2026-11-29 | No evidence found | The false windows apparently produced no trophy claim; absence claim only |
| T05.7 | FA-N-004 | Rows for #139, #140 or #142 in Tao's AI-contributions wiki | teorth/erdosproblems wiki (git objects) | 2026-11-29 | None | No curated record of AI contributions in #142's neighbourhood; the wiki froze on 2026-06-30 |
| T05.8 | FA-N-005 | #142 in Bloom's list of problems touched by the OpenAI release | forum blog:10 (third-party cache 2026-11-23) | 2026-11-29 | Absent (25 problems listed) | #142's main question untouched by the release |
| T05.8 | KR-N-033 | #142 among Bloom's 25 problems with OpenAI claims | blog:10 (01; V_sources S22) | 2026-11-29 | #142 not listed (#3 and #138 are). | No OpenAI claim targets #142 directly. |
| T05.9 | FA-N-007 | Systematic error-rate study of AI-generated formal statements in additive combinatorics | web search | 2026-11-29 | None found | No base rate for misformalization |
| T05.10 | FA-N-009 | arXiv or journal version of OpenAI family 159; statement of intent to submit | alphaXiv search; trackers; GitHub | 2026-11-29 | None found | The paper remains a GitHub preprint without DOI |
| T05.11 | FA-N-010 | Family-159 entry in openai/math history.md | GitHub raw history.md | 2026-11-30 | None (re-checked) | No errata, but no errata channel either (issues disabled) |
| T05.12 | FA-N-017 | 'asymptotic', #142 or r_k/r_{k+1} in the paper | LaTeX grep | 2026-11-29 | Absent | The paper says nothing about #142 |
| T05.13 | FA-N-019 | Quanta article on family 159 | web search | 2026-11-29 | None found | No edited popular-science account of family 159 to cross-check reception |
| T05.14 | FA-N-020 | Family-159-specific comments by Tao, Gowers, Green, Sawhney, Sah, Kelley, Meka or Sisask | web search (not Lean Zulip or Mathstodon) | 2026-11-29 | None found | No specialist verdict on record |
| T05.15 | FA-N-021 | Journal submission or human refereeing of family 159 | web | 2026-11-29 | None found | Theorem 1.1 remains unrefereed |
| T05.16 | FA-N-022 | Errata or correctness disputes for family 159 | web; GitHub | 2026-11-29 | None found | Weak evidence: openai/math has no errata channel |
| T05.17 | FA-N-023 | Plagiarism or priority accusations specific to family 159 | web | 2026-11-29 | None found (Bloom mentions accusations in general) | Novelty unresolved |
| T05.18 | FA-N-024 | Non-OpenAI improvement of Green–Tao (k = 4) or LSS (k ≥ 5), 2025 to Nov 2026 | arXiv abstracts (note 21 sweep); Guo–Miao–Zhan arXiv:2605.06360 | 2026-11-29 | None | The Lean bound is new for k ≥ 4 if sound; search non-exhaustive |
| T05.19 | FA-N-025 | Original of the matweb.cz quote attributed to Bloom | web (note 14) | 2026-11-29 | Not found by note 14; found later in blog:10 by V_openai R19 | Null overturned |
| T05.20 | FA-N-028 | #142 among FrontierMath Erdős solved problems | epoch.ai FrontierMath Erdős page | 2026-11-30 | Not among the 17 solved (#3 solved outside Epoch) | Membership of #142 in the 68 is undetermined |
| T05.21 | FA-N-029 | FunSearch's 'previous record 496' in the extracted Nature text | Nature article text (V_formal-ai) | 2026-11-29 | Not seen | Minor; the 512-cap and 2.2202 are confirmed |
| T05.22 | FA-N-030 | 'Built by Patrick White with Claude' credit on erdosproblemaday | retrieved page text (V_formal-ai) | 2026-11-29 | Not seen (V_openai saw 'built with Claude') | The site's builder attribution rests on note 10 |
| T05.23 | FA-N-031 | Identity of the GitHub account AItoBit | GitHub profile | 2026-11-29 | User account, created 2026-08-27, 67 public repos, no profile name | Nature (bot, agent or person) unknown |
| T05.24 | FA-N-041 | Any claim of uniformity in k (e.g. ε_k ≥ c/k) | paper and Lean (V_openai SF4) | 2026-11-29 | None | Bounds are per-k only |
| T05.25 | FA-N-042 | Human-written exposition of the proof of family 159 | web; erdosproblems.com/3 counter (cache) | 2026-11-29 | None (expositions of the claim exist: Grechuk, Gasarch) | Theorem 1.1 undigested |
| T05.26 | FA-N-043 | A curated human-maintained ledger of AI events on AP problems after 2026-06-30 | teorth wiki; web | 2026-11-29 | None (wiki frozen) | Later AI items rest on AI-assisted sites |
| T05.27 | IL-N-012 | AlphaEvolve / FunSearch progression-free sets Z_m^n building block 7/24 | WebSearch (standard) | 2026-11-30 | Nothing relevant | Null |
| T05.28 | IU-N-007 | "Kıral" OR "Kiral" "Removing a Logarithmic Loss" Roth theorem Raghavan | WebSearch (US) | 2026-11-30 | Not indexed; only unrelated Bloom–Sisask pages. | No public discussion or rebuttal of Kıral found; the Zenodo record is the only trace. |
| T05.29 | IU-N-008 | "Counting progression-free subsets at almost every logarithmic scale" | WebSearch (US) | 2026-11-30 | Not indexed; only MOR, BLS and related counting papers. | Pollard–Codex is visible only through Diderot; no public review found. |
| T05.30 | IU-N-022 | Dahia 2610.18859: mentions of r_k(N), Behrend, Rankin, or Szemerédi-type density bounds | alphaXiv answer_pdf_queries (full text) | 2026-11-30 | None. Only Varnavides' ε(δ,k) enters the constants. | Dahia has no direct bearing on r_k(N) bounds. |
| T05.31 | IU-N-023 | Diderot record of Pollard–Codex: discussion, certificates, review status | WebFetch (live) | 2026-11-30 | v1 only; no certificates; no discussion visible; 'awaits independent mathematical review'. | No independent review exists yet. |
| T05.32 | KR-N-006 | A human-written source stating r_3 = o(r_k) for large k, the telescoping liminf corollary, or r_{k+1} - r_k -> infinity | Note 23: web searches, zbMATH ci:, full texts of Kelley-Meka, Bloom-Sisask 2309.02353, Raghavan v3, Green 2026, Green's list, PRN, FP, Hunter | 2026-11-30 UTC | None found; the only appearances are in AI-generated project documents (08a, 91, Codex, GLM), though Er75b (1975) states the full conjecture. | Novelty of the corollary is unverified and folklore is likely; do not claim novelty. |
| T05.33 | KR-N-018 | A CI build workflow in openai/math | .github/workflows (04; V_k4plus V15) | 2026-11-29 | Only lock-prs.yml. | No public CI build log; third-party runs are the only build evidence. |
| T05.34 | KR-N-029, ML-N-027, UP-N-028 | The Kıral Zenodo manuscript | 90 section 7 web search \|\| web search (critique 90 section 7) \|\| 90's own web search | 2026-11-30 | Not found by that search; later located as Zenodo 24643030 (X_codex, note 21). \|\| Not found by that search; another lane later reported Zenodo 10.5281/zenodo.24643030. \|\| Not found, although the record exists (Zenodo 24643030). | Absence in one search engine is weak evidence. \|\| Outside this cluster; see cross-cutting C4. \|\| A false null: search tools miss fresh Zenodo items. (merged: the same 90 §7 web search for the Kiral Zenodo record, recorded by three clusters) |
| T05.35 | LO-N-015 | AI-search (AlphaEvolve/LLM) results on EHPS building blocks | One web search (24 G11); AlphaEvolve arXiv:2511.02864 v3 problem-list pages (V_extra-construction omission 8) | 2026-11-30 | None found | AlphaEvolve's only nearby item is the Furstenberg-Sarkozy example (Lewko's Z/205Z). |
| T05.36 | LO-N-022 | A new lower-bound construction in OpenAI family 159 | paper.pdf §1.2 pp. 5-6 (V_k3-lower V16) | 2026-11-29 | None | It cites only Behrend for lower bounds and claims no three-term exponent improvement. |
| T05.37 | ML-N-012 | Proof, conjecture or remark on lim r_k(lambda N)/(lambda r_k(N)) or irregular behaviour along subsequences | alphaXiv discovery (abstracts only), web search, MathOverflow, BLS and MOR full texts (note 22) | 2026-11-29/30 | Nothing proved, no published conjecture; only indirect remarks (BLS, MOR need smoothness; Pollard-Codex hypothesis; two forum doubts). | Regular variation open; no MathSciNet/zbMATH full-text coverage. |
| T05.38 | XNE-N-018 | public record of Pollard-Codex (inventory lane V9) | web search by the inventory reader | 2026-11-30 | none found; later overturned by V_extra-asymptotic V22-19 (Project Diderot listing) | a null result that did not survive |
| T05.38 | XOO-N-015 | Certificates for the Pollard-Codex manuscript | projectdiderot.com/papers/4d2b4f71-0035-4612-a67e-d0ed7ff74d7d | 2026-11-30 | 'No certificates attached to this paper' | No machine-checked component. |
| T05.38 | ML-N-019 | Public record of the Pollard-Codex manuscript | lane V9 / Neon N111 (per note 22) | before 2026-11-30 | Reported 'no public record'; later refuted: Project Diderot record v1 (27 Nov 2026) found by V_extra and re-read by the reconciler on 2026-11-30. | An absence claim that failed; the manuscript is public but unreviewed. |
| T05.39 | SC-N-025 | Expert refereeing of Raghavan 2026 or OpenAI family 159 | Note 13 searches (queries and tools not logged in the note) | 2026-11-29 | None found | Both remain unrefereed. |
| T05.40 | UP-N-012 | Public referee or expert verification of Raghavan or of OpenAI's all-k proof | Web, blogs (02) | 2026-11-29 | None. | Both stay unrefereed and unverified. |
| T05.41 | UP-N-020 | Zenodo phrase searches (title:"Roth's theorem", "progression-free", "Szemerédi", description:"r_3(N)", "Erdős problem" and others) | Zenodo API | 2026-11-30 | Besides the listed items (Kıral, Strjker, Gad-Allah, Okawa, Tantisukarom and others), none states an improved r_k(N) bound. | Phrase-only coverage; ranking can hide items. |
| T05.42 | XCA-N-006 | openai/math 09-consequences.tex at 3344da5 (RESEARCH_ROUTES.md:63) | Tavily extract of the raw GitHub file | 2026-11-30 | Found: section 'Weighted consequences' with a uniform harmonic bound H_k = sum_m 2^-m r_k(2^m) obtained by dyadic summation. | R31 citation confirmed. |
| T05.43 | XG2-N-002 | Wang-Zahl, 2502.17655, Kakeya in R^3 | our notes (grep) | 2026-11-30 | no hits (only Dahia's arithmetic Kakeya in 07) | The Kakeya correction rests on XG2-PS9. |
| T05.44 | XNE-N-004 | aiXiv identifier on Zenodo record 24643030 | zenodo.org/records/24643030 (record page) | 2026-11-30 | only the DOI 10.5281/zenodo.24643030; no alternate or related identifiers | Neon F16's aiXiv link is unsupported |
| T05.45 | XNE-N-005 | aiXiv identifier in Kıral's PDF | Zenodo PDF Removing_a_Logarithmic_Loss_in_Roths_Theorem_Review_Draft.pdf (text via alphaXiv) | 2026-11-30 | no aiXiv or arXiv-style identifier on the title page, header or footer | same |
| T05.46 | XNE-N-006 | "aiXiv" "2611.03316" | web search (WebSearch) | 2026-11-30 | no relevant result | aiXiv listing not located |
| T05.47 | XOO-N-002 | 'Remark 4.7' (Kıral) in our notes | our notes and ledgers | 2026-11-30 | 0 hits | Checked via Zenodo API plus MD5-identical capture (XOO-P3). |
| T05.47 | XOO-N-003 | 'Hadwiger' in our notes | our notes and ledgers | 2026-11-30 | 0 hits (VP != VNP appears in 10 §4 and 90 U-15) | Checked in openai/math (XOO-P8). |
| T05.48 | XOO-N-004 | 'Hadwiger' or 'VNP' in openai/math README.md | raw.githubusercontent.com/openai/math/main/README.md | 2026-11-30 | No hits in README; history.md mentions 'VP and VNP are different' (released 23 Nov 2026) | Preprint directories confirm both manuscripts exist (XOO-P8). |
| T05.49 | XOO-N-005 | Zenodo 24643030 related identifiers or extra files (Kıral 'repository') | zenodo.org/api/records/24643030 | 2026-11-30 | related_identifiers None; exactly 1 file | Remark 4.7's 'repository' PDF is not attached. |
| T05.50 | XOO-N-006 | AI statement in the Zenodo 24643030 description | zenodo.org/api/records/24643030 (description field) | 2026-11-30 | No AI/Claude/ChatGPT/Codex words in the description (465 chars); the PDF front matter has the AI note | Readers of the record page alone miss the AI provenance. |

### T06 · Venue, refereeing and version status of papers (45 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T06.1 | AC-N-011 | Refereed source for a four-regime deficiency classification | 06's sources | 2026-11-29 | None. | Keep the classification tagged as synthesis. |
| T06.2 | AC-N-033 | Structural optimality theorem for Behrend-type (convexity) constructions | 07's searches | 2026-11-29 | None found by 07; later: Hunter 2401.16106 §5.1 barrier (V_k3-lower V11) and note 24's fixed-block wall (unrefereed). | Only class-restricted barriers exist. |
| T06.3 | AC-N-041 | Behrend entry in the ADVXXZ v3 reference list | arXiv:2404.16349v3 extract (V_connections V08) | 2026-11-29 | Not seen in the extract (EHPS24 and Salem-Spencer were). | Minor; the paper uses only M^(1-o(1)). |
| T06.4 | BG-N-004 | A reference-class base rate: how often long-standing extremal constructions proved sharp in exponent | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found. | The 'stuck beliefs falsified' argument has no base rate (selection effect). |
| T06.5 | BG-N-005 | A proven 'anti-improvement' theorem: all constructions from convex bodies, tori or Freiman lifts of lattice sets have exponent >= 1/2 | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found by 08b. Partly overturned later: Hunter's January 2024 §5.1 'natural barrier' (arXiv:2401.16106v1) existed as a heuristic, and note 24 proved fixed-block walls (unrefereed). | Shows the weakness of short null searches; a general construction barrier is still unknown. |
| T06.6 | BG-N-013 | Literature on '3-AP-free model sets' (quasicrystal language), SDP bounds for r_3(Z_N), gauge-function versions of Keleti/Shmerkin, entropy-curve phase transitions for 3-AP-free sets | Web search by researcher 12 within about 30 tool calls; queries not recorded | 2026-11-29 | Not found. | These look novel but the search was short; treat 'novel' as unverified (12 Gaps; 90 U-09). |
| T06.7 | LO-N-005 | Confirmation that EHPS is forthcoming in Duke Math. J. | Targeted web search (03 Q2) | 2026-11-29 | None found by 03 | False null: author pages (Elsholtz entry 84; Sauermann) list 'Duke Mathematical Journal, to appear' (V_k3-lower V9; re-checked 2026-11-30). |
| T06.7 | BG-N-018 | A journal record or DOI for EHPS (arXiv:2406.12290) in Duke Mathematical Journal | arXiv abstract page (journal-ref field); Parallel web search (queries: 'Improving Behrend's construction Duke Mathematical Journal', 'Elsholtz Hunter Proske Sauermann Duke Math', 'Sauermann publications Behrend construction to appear'); author homepages (Bonn, TU Graz) | 2026-11-30 | No DOI or journal record; arXiv shows v1 only with no journal-ref; both author homepages list 'Duke Mathematical Journal, to appear'. | EHPS is accepted but unpublished; the 90 §7 null ('no journal record') persists. |
| T06.7 | FA-N-036 | Journal reference or DOI on arXiv:2406.12290 (EHPS) | arXiv abstract page | 2026-11-30 | None (comments: replaces 2401.12802 and 2401.16106) | Duke 'to appear' rests on an author homepage only (C5) |
| T06.7 | KR-N-026 | A journal record for EHPS (Duke Math. J.) | 90 section 7 search; note 21 (Crossref, OpenAlex, arXiv journal-ref) | 2026-11-30 | None; 'to appear' only on Sauermann's page. | EHPS stays a preprint in the bookkeeping. |
| T06.7 | LO-N-006 | A journal record or DOI for EHPS | Crossref bibliographic query (reconciler); 90 §7 search; Semantic Scholar venue field (V9); arXiv journal-ref (re-checked) | 2026-11-30 | None found | 'To appear' rests on author pages only; cite as accepted, unpublished. |
| T06.7 | SC-N-033 | Journal record for EHPS at Duke Math. J. | Critique 90 §7 search | 2026-11-30 | No journal record found; 'to appear' only on an author page | Venue status unpinned (C5). |
| T06.7 | UP-N-022 | EHPS journal record | arXiv, Crossref, OpenAlex (21; V_extra-frontier-scan-2026 C08); a search by 90 | 2026-11-30 | No DOI, no journal-ref, no journal location; only Sauermann's page says "to appear". | Author-reported only. |
| T06.8 | BG-N-019 | A v2 or erratum of Gasarch-Glenn-Kruskal (arXiv:2501.01634) | arXiv abstract page (submission history) | 2026-11-30 | Only v1 (3 Jan 2025); no erratum. | The Thm 4.18 statement error and the invalid SPHERE-NZ/SP tables stand uncorrected in the record. |
| T06.8 | CO-N-031 | An erratum or v2 of GGK arXiv:2501.01634 | arXiv versions page (V_extra-construction-frontier-compute V14) | 2026-11-30 | Only v1 exists. | The invalid SPHERE-NZ tables stand uncorrected in print. |
| T06.8 | IL-N-017 | GGK survey II erratum / correction / Theorem 4.18 | WebSearch (standard) | 2026-11-30 | None | No erratum found |
| T06.8 | LO-N-016 | A GGK v2 or erratum for Theorem 4.18 | arXiv abs page of 2501.01634 (V_extra-construction V14; reconciler re-check) | 2026-11-30 | Only v1 (3 Jan 2025) | No erratum exists; do not describe the authors as notified. |
| T06.9 | UP-N-003 | Journal version of Bloom–Sisask arXiv:2007.03528 (2020) | Web search; arXiv (V_k3-upper V13) | 2026-11-29 | None found; the 1/9 note cites it as "submitted". | Treat as a preprint; Crossref and zbMATH not yet queried. |
| T06.9 | UP-N-002 | Journal version of Bloom–Sisask arXiv:2309.02353 (the 1/9 note) | Web search (02); arXiv journal-ref, Crossref, OpenAlex and web search (21); arXiv API and Crossref title search (this reconciler) | 2026-11-29; 2026-11-30 | None found; one arXiv version, no journal-ref, no DOI. | Treat 1/9 as a preprint; the refereed record is 1/12. |
| T06.9 | BG-N-020 | A journal reference for Raghavan (arXiv:2603.27045) | arXiv abstract pages v1, v2, v3 | 2026-11-30 | None; comments field 'Revised to fix a couple of typos' (v2, v3). | Every 1/6 claim stays conditional on an unrefereed preprint. |
| T06.9 | FA-N-035 | Journal reference on arXiv:2603.27045 (Raghavan) | arXiv abstract page | 2026-11-30 | None (v3; comments 'Revised to fix a couple of typos') | Unrefereed preprint |
| T06.9 | KR-N-028 | A journal record for Bloom-Sisask 2309.02353 | V23-05 (arXiv, Crossref); note 21 (OpenAlex, web search) | 2026-11-30 | None (v1 only). | 1/9 and its threshold 513 stay preprint-tier. |
| T06.9 | ML-N-025 | Journal reference for Bloom-Sisask 2309.02353 and Raghavan 2603.27045 | arXiv abstract pages (reconciler) | 2026-11-30 | None; 2309.02353 has a single version, 2603.27045 three versions. | Both remain unrefereed preprints as far as arXiv records. |
| T06.9 | UP-N-032 | Raghavan v4 or journal-ref; a journal version of 2309.02353 | arXiv API, arXiv abs pages, Crossref title search (this reconciler's spot checks, 03:26 PST) | 2026-11-30 | No v4 and no journal-ref for 2603.27045; one version and no journal-ref for 2309.02353; Crossref returns only the ENT and FOCS records. | Status unchanged as of 30 Nov 2026. |
| T06.10 | BG-N-021 | A refereed version of the Bloom-Sisask exposition printing 1/11 | arXiv abstract pages v1-v3; msp.org article page for Ess. Number Th. 2 (2023) 15-44 | 2026-11-30 | None: the published version prints 1/12; 1/11 appears only in the arXiv v1 and v2 abstracts. | The refereed k = 3 exponent is 1/12; the refereed-only ratio corollary gives j <= 4096, not 2048. |
| T06.11 | CO-N-013 | Finite-N explicit versions of Kelley-Meka or Bloom-Sisask | Literature read for 05 | 2026-11-29 | None known; GGK did it only for Roth. | Explicit valley numbers need SP-29. |
| T06.12 | CO-N-018 | '142' in Tsoukalas et al. v2 HTML | arXiv:2605.22763v2 HTML | 2026-11-29 | No occurrence. | #142 is not among their resolved problems. |
| T06.13 | IL-N-016 | Versions and journal reference of arXiv:2501.01634 | WebFetch, arXiv abstract page | 2026-11-30 | v1 only (3 Jan 2025); no journal reference | No v2: the GGK error is uncorrected |
| T06.14 | IL-N-020 | Gasarch Spring 2026 slides 3freetalk.pdf: Theorem 4.18, sphere method, erratum | WebFetch plus own stdlib text extraction | 2026-11-30 | About W(3,c) lower bounds; nothing on Thm 4.18 | Irrelevant to the GGK error |
| T06.15 | IU-N-009 | Hardy field functions regularly varying or rapidly varying; limit of x f'(x)/f(x) | WebSearch (US) | 2026-11-30 | Classical Hardy-field facts surfaced (Rosenlicht, Trans. AMS 299 (1987); Hardy L-functions); no #142 application. Rosenlicht's bibliographic record was then checked on Crossref (doi:10.1090/S0002-9947-1987-0869411-2; pp. 261–272). | The 'Hardy-field ⇒ RV' step rests on a classical principle; the corollary for #142 is not in print. |
| T06.16 | IU-N-027 | arXiv:2408.06617 and arXiv:2305.05304 (to check MOR v1 ref [10]) | Parallel web_fetch (cached abs pages); re-checked live through the arXiv export API | 2026-11-30 | 2408.06617 = Campos–Samotij, 'Towards an optimal hypergraph container lemma' (v1 13 Aug 2024; v2 19 Sep 2024); 2305.05304 = Illingworth–Michel–Scott, 'The structure and density of k-product-free sets in the free semigroup'. | MOR v1 cites the wrong ID (IU-C-030). |
| T06.17 | KR-N-027 | A journal reference for LSS 2402.17995 and 2402.17994 | KR re-check 2026-11-30: arXiv abs pages and Sawhney's publications page; note 21: Sawhney CV, OpenAlex | 2026-11-30 | None ('Submitted'). | Refereed record for k >= 6 remains Gowers 2001. |
| T06.18 | KR-N-031 | Retraction or update flags on the DOIs cited in note 04 | doi.org and Crossref (04; V_k4plus omission 10 for Gowers 1998) | 2026-11-29 | None; all ten DOIs resolve. | No retracted source in this cluster. |
| T06.19 | ML-N-026 | A second version of MOR arXiv:2607.17746 | arXiv abstract page (reconciler) | 2026-11-30 | Only v1 (20 Jul 2026). | MOR remains a single-version preprint. |
| T06.20 | SC-N-019 | Explicit value of c in Bloom-Sisask 2020 (searched '456', 'explicit', 'c = ' in v2) | Note 13: text search of arXiv:2007.03528v2 | 2026-11-29 | No explicit c | Treat any numeric c attributed to BS 2020 as unverified. |
| T06.21 | SC-N-020 | Explanation of the 1/11 -> 1/12 change in arXiv comments of 2302.07211 | Note 13: arXiv comments of the exposition | 2026-11-29 | Nothing (v3 comment: '25 pages') | Partly explained 2026-11-30: KM v1 had d^11; the reason for KM's own change is undocumented. |
| T06.22 | SC-N-035 | Journal references for arXiv:2309.02353, 2603.27045, 2607.17746 and 2606.30186 | Reconciler: arXiv export API | 2026-11-30 | None listed | All four remain preprints on arXiv. |
| T06.23 | SY-N-008 | Published text of Peluse, Bull. AMS 63(4) (2026) 531-557 | WebFetch of doi:10.1090/bull/1883 (redirect to ams.org) | 2026-11-30 | doi.org redirected (HTTP 302) to www.ams.org/bull/2026-63-04/S0273-0979-2026-01883-8/; ams.org returned HTTP 403 | SY-X-011 stays open; a human read is needed |
| T06.24 | UP-N-011 | Change logs for Kelley–Meka v2–v6 and the BS exposition v2–v3 | arXiv pages (02) | 2026-11-29 | Not found. | The nature of the version changes is unknown. |
| T06.25 | UP-N-014 | A source for Raghavan's career stage | Paper front matter; arXiv author page (V_k3-upper V25) | 2026-11-29 | None. | Do not call it a student paper. |
| T06.26 | UP-N-023 | Journal records for Raghavan, BS 1/9, LSS 2402.17995, MOR, Fox–Hunter and Korsky | arXiv journal-ref, Crossref, OpenAlex, Semantic Scholar, author pages, web search (21 Q2) | 2026-11-30 | None. | All are preprints. |
| T06.27 | UP-N-027 | OpenAlex record for LSS arXiv:2402.17995 | OpenAlex DOI filter (V_extra-frontier-scan-2026 S18) | 2026-11-30 | No record returned. | The count of 50 citing works is unverified. |
| T06.28 | XCA-N-002 | J. M. Pollard 1974 generalized Cauchy-Davenport theorem (FRONTIER.md:44) | Our notes (grep 'Pollard' minus Pollard-Codex); Tavily web search | 2026-11-30 | No hit in our notes. Two secondary quotations (Rødseth 1993; Alon et al.) state N_1+...+N_r >= r min(p,\|A\|+\|B\|-r), citing J. London Math. Soc. (2) 8 (1974) 460-462. The paywalled journal page itself was not read. | F45 confirmed at secondary level; read the JLMS page for a primary quote. |
| T06.29 | XCA-N-007 | Gasarch-Glenn-Kruskal PDF (ERDOS_142.md:40) | Note 03 (journal details 'from memory, unverified'); Tavily extract of the PDF | 2026-11-30 | Found: 'Finding Large 3-free Sets I: The Small n Case'; exact sz(n) for n <= 187, bounds to 250; one section uses {0..n}. Journal details not in the extract. | E30 confirmed; journal metadata still unverified. |
| T06.30 | XCA-N-009 | Fan-Sun doi:10.37236/13840 (Astra A5) | Our notes (no hit); doi resolver via Parallel web_fetch | 2026-11-30 | Found: 'Amending the Lonely Runner Spectrum Conjecture', Electron. J. Combin. 33(1) (2026) P1.38; disproves the n = 4 spectrum conjecture. | Citation verified. |

### T07 · Exact values, OEIS data and computational checks (35 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T07.1 | AC-N-023 | Exact maximal cap sizes for n >= 7 | OEIS A090245 | 2026-11-29 | No exact value listed for n >= 7. | Fixed-n records are lower bounds only (e.g. Holden 1104 for n = 9). |
| T07.2 | BG-N-008 | Literature on proof complexity or certificate hierarchies (SDP, Lasserre, flag algebras) for exact r_3(N) | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found by 08b. | V_beliefs-games M27: 'unexplored' overstates, since certificate-style computations exist (GGK, Dybizbanski, Cariboni, Ergezer); a focused search is still owed (91 SP-30). |
| T07.3 | BG-N-017 | The 2026 Ergezer paper listed on OEIS A003002 | Researcher 12's search | 2026-11-29 | Not located by 12; V_blockbusting C24 found the OEIS entry gives arXiv:2606.04016 [cs.LO]. | Null overturned; the computation cluster covers it (cross-cutting C14, C15). |
| T07.4 | CO-N-001 | New approved data terms of A003002-A003005 since 2023 | OEIS entries and revision histories (A003002 #162-#177; A003004; A003005) | 2026-11-29; re-checked 2026-11-30 | None approved: b-files still end at 211 / 142 / 115 / 147; one proposed draft (A003004 a(116) = 68). | The exact frontier has not moved since 2018 except for a pending one-term draft. |
| T07.5 | CO-N-002 | OEIS entries for r_k(Z_n) with k >= 4, minimal spans for k >= 4, counts of maximum k-AP-free sets for k >= 4 | OEIS (searched briefly) | 2026-11-29 | None found. | Possible OEIS gaps; searching by values is still needed before calling new counts new. |
| T07.5 | CO-N-028 | Orbit counts of maximum 3-AP-free sets in the OEIS | OEIS (as stated by C1; search method not recorded) | 2026-11-29 | None found. | C1's orbit counts have no external reference. |
| T07.6 | CO-N-004 | Published statistical fits of r_3(n) data | Literature read for 05; GGK; Wroblewski | 2026-11-29 | None found; only construction comparisons and record tables. | C1's fits are, to our knowledge, the only ones; their non-discrimination is the main result. |
| T07.7 | CO-N-005 | Explanation of the repeated count prefix 1, 4, 14, 41, 99 | Literature read for 05; OEIS A262347 entry | 2026-11-29 | None found. | Unexplained regularity; numerology risk. |
| T07.8 | CO-N-006 | Salem-Spencer / r_3(N) entry on Leaps in Bounds | Keyword scan of the constants page for 'Salem', 'Roth', 'Behrend', 'r_3' | 2026-11-29 | 0 hits. | No certified public registry for exact values. |
| T07.9 | CO-N-011 | A stated OEIS conjecture that r_3(212) = 43 | OEIS A003002 entry | 2026-11-29; re-checked 2026-11-30 | None. | Ergezer's 'OEIS-conjectured value' is a misattribution. |
| T07.10 | CO-N-014 | A later resolution of r_3(212) | One web search (V_computation); OEIS histories and the Ergezer arXiv record (CO) | 2026-11-29; 2026-11-30 | None found; arXiv:2606.04016 is still v1 only. | r_3(212) in {43,44} remains open. |
| T07.11 | CO-N-019 | Database witnesses for BEST.TXT records a(512) <= 8673, a(1024) <= 25958, a(44) <= 215, a(47) <= 239, a(55) <= 295, a(56) <= 299, a(64) <= 365 | Wroblewski DATABASE.TXT (306 entries parsed) | 2026-11-29; re-checked 2026-11-30 | None. | These records stay unverified. |
| T07.12 | CO-N-020 | Invalid entries in Wroblewski's DATABASE.TXT | All 306 entries checked by three independent codes (05, V_computation-lit, CO) | 2026-11-29; 2026-11-30 | 0 invalid. | The database is reliable despite the site's warning. |
| T07.13 | CO-N-021 | Discrepancies between C1's solver and OEIS | 368 values: r_3 N <= 152, r_4 N <= 109, r_5 N <= 107 | 2026-11-29 | 0 discrepancies. | Strong but uncertified agreement (UNSAT steps uncertified). |
| T07.14 | CO-N-022 | Subadditivity violations in the b-files | 11,130 + 5,041 + 3,306 pairs (k = 3, 4, 5) | 2026-11-29 | 0 violations. | Data-integrity check passed (necessary, not sufficient). |
| T07.15 | CO-N-023 | Correctness bugs in rk_exact.c | Line-by-line reading by V_computation | 2026-11-29 | None found (one safe speed-up noted). | Supports, but does not prove, the uncertified UNSAT steps. |
| T07.16 | CO-N-024 | Correctness bugs in the Codex computational core | C2 checklist and V_cross's from-scratch rebuild | 2026-11-29 | None affecting outputs found. | Tag as OBSERVED, not PROVEN. |
| T07.17 | CO-N-029 | 5-term APs in the A003004 draft witness (68 elements in [1,116]) | Exhaustive check over all starts and differences (V_computation-lit, note 21, CO) | 2026-11-29; 2026-11-30 | None. | r_5(116) >= 68 holds; equality conditional on r_5(115) = 67. |
| T07.18 | CO-N-030 | Feasible 44-element 3-AP-free subsets of [1,212] | Ergezer's campaign: ~111,000 depth-24 chunks plus refinement rows (as reported) | 2026-05-31 (paper); read 2026-11-29 and 2026-11-30 | None found in the explored part (about 1% of the chunk space). | Supports but does not prove r_3(212) = 43. |
| T07.19 | CO-N-032 | OEIS approval of the A003004 a(116) draft | OEIS draft and history pages | 2026-11-30 | Not approved: status 'proposed' (latest revision #59, 29 Nov 2026 03:02 EST); published entry revision #53. | Do not cite a(116) = 68 as an OEIS value yet. |
| T07.20 | IU-N-018 | OEIS A003002, A003003, A003004, A003005: formula and comment fields | OEIS JSON API | 2026-11-30 | Only bound formulas (Sanders; Bloom–Sisask) and definitional comments; no Lemma-G-type inequality relating r_{k+1} and r_k. Revisions: A003002 #177 (2026-10-20), A003003 #73, A003004 #53, A003005 #57. | Lemma G not recorded in OEIS. |
| T07.21 | IU-N-019 | OEIS search for difference sequences: r4−r3 for n = 3..22 and n = 8..19; r5−r4 for n = 4..23; r6−r5 for n = 5..24 | OEIS search (fmt=json) | 2026-11-30 | 0 matches for all 4 queries. | No OEIS entry for r_{k+1}(n) − r_k(n); a possible new OEIS sequence (the user decides whether to submit). |
| T07.22 | SC-N-002, SC-N-018 | 3-AP-free subset of [365] with 65 elements (first Szekeres failure) | Note 09 searches; V_structure-variants (Wroblewski's log, OEIS A065825) \|\| Note 09 leads | 2026-11-29 | No construction beating 2^6 at N = 365 known; Wroblewski's records are weaker statements \|\| None found | First failure unlocated (E142-SP-10). \|\| Merged with the first-failure null. (merged: note 09's Szekeres search, recorded twice by the same cluster) |
| T07.23 | SC-N-012 | OEIS entry for r_3(Z_N) | OEIS text search by note 09 (no search by terms) | 2026-11-29 | No match | A terms search remains to be done. |
| T07.24 | SC-N-024 | Kelley-Meka, Bloom-Sisask 1/9, Raghavan or any lower bound in OEIS A003002's FORMULA section | Note 13; V_critique V27; reconciler re-check of the A003002 text record | 2026-11-29 and 2026-11-30 | Only Sanders (^5) and Bloom-Sisask 2020 (c > 1) | OEIS formula section is stale. |
| T07.25 | SY-N-007 | Any Avoider-Enforcer computation on 3-APs before this note | Reconciled registers; notes 08b, 12, 91; reconciled/XM_neon.md | 2026-11-30 | None; the BG cluster listed Avoider-Enforcer as uncomputed; Neon computed Sprague-Grundy and Maker-Breaker values only | The 97 (f.2) table is the first in the project |
| T07.26 | UP-N-026 | A source for the Grok seat's Ergezer date 2026-08-24 | arXiv API; Zenodo record | 2026-11-30 | None; both give 31 May 2026. | The date is an error in another model's file. |
| T07.27 | XG1-N-012 | separate licence statement for OEIS b-files | OEIS End-User License Agreement page | 2026-11-30 | none found | treat b-files as CC BY-SA 4.0 OEIS content (inference) |
| T07.27 | XG2-N-009 | OEIS licence | our notes (grep 'CC BY-SA', 'CC-BY-NC') | 2026-11-30 | only 90 L451 mentions CC BY-SA attribution; no licence statement | Settled by XG2-PS7. |
| T07.28 | XMC-N-001 | OEIS search for the k=5 AP-free subset counts 1,2,4,8,16,31,61,120,236,456,880,1716 | oeis.org search | 2026-11-30 | No match. | I_5(n) is not in OEIS; I_5(24)=7,316,300 and I_5(25)=13,606,518 (XMC check A) are candidate new OEIS data (user decision). |
| T07.29 | XNE-N-001 | s_3 sequence 1,2,2,2,3,4,4,4,4,4,4,4,4,4,4,4,5,6,6,6 | OEIS search (oeis.org/search) | 2026-11-30 | no match | the exact saturation table is not in OEIS; candidate new data |
| T07.29 | XNE-N-002 | s_4 sequence 1,2,3,3,3,4,4,5,5,6,6,7,7,7,7,7,8,8 | OEIS search | 2026-11-30 | no match | the 4-AP saturation table is not in OEIS |
| T07.30 | XNE-N-003 | Sprague-Grundy sequence 1,0,0,1,1,0,0,0,0,3,3,0,0,0,0,0,2 | OEIS search | 2026-11-30 | no match | the impartial 3-AP-free game values are not in OEIS |
| T07.31 | XNE-N-016 | small-N Sprague-Grundy or Maker-Breaker values in our dossier | grep of notes (08b covers only asymptotic W*(k)) | 2026-11-30 | none | new-to-us data, now verified |
| T07.32 | XNE-N-022 | 43-element r_3(211) witness in erdos142-opus-computation (as probed by Neon's witness_211_audit) | our C1 scope (r_3 to N = 152) and Neon's probe code | 2026-11-30 | no such witness in our files | Neon's 'found_in_repo: false' is right by accident |

### T08 · Expert beliefs, heuristics and abduction (10 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T08.1 | BG-N-001 | Explicit statements of belief on whether Behrend is sharp from Sanders, Sah, Peluse, Sauermann (beyond EHPS), Kelley or Meka (beyond the paper), Tao (beyond the Quanta quote) | Web search and fetches by researcher 08b (tools as listed in 08b); exact queries not recorded | 2026-11-29 | Not found. | The visible opinion record is biased toward published consensus; absence of a statement is not absence of an opinion (08b Gaps 3, 19). |
| T08.2 | BG-N-002 | Talk slides or interviews giving explicit credences on r_3's exponent | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found. | Belief data rest on blogs, MathOverflow, surveys and one 2009 poll. |
| T08.3 | BG-N-003 | A published Bayesian or quantitative elicitation of expert credences on r_3 beyond Kalai's 2009 poll | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found. | 08b's credences are one model's speculation with no external calibration. |
| T08.4 | BG-N-010 | The Gowers 2009 assertions mentioned by Kalai | Web search by researcher 08b | 2026-11-29 | Not located by 08b; located the same day by V_beliefs-games C08 (comments of 31 Jan and 1 Feb 2009 under Kalai's 2008 post). | Null overturned: 08b searched the wrong post (part II instead of part I). |
| T08.5 | BG-N-023 | Published expert expectation specifically about regular variation of r_k (whether an asymptotic exists) | Note 22's searches (alphaXiv, web); cited here as context for 08b H3 and 12 I-01 | 2026-11-30 | Not found (note 22); only Bloom's forum doubt (17 Jul 2026, second-hand) and jleng01's question. | H3 and 'no asymptotic' remain live; no expert has published a position. |
| T08.5 | ML-N-015 | Published expert expectation specifically about regular variation of r_k | web search, MO, blogs (note 22 Q5) | 2026-11-30 | None found (only beliefs about Behrend's exponent and about counting). | The existence question has no published expert position beyond forum remarks. |
| T08.6 | LO-N-008 | A formal, attributed 'exponent 1/2' conjecture; an expert estimate of the constant c | Sources read for 03 Q4 (Green, Kalai, EHPS, Peluse, Hunter) | 2026-11-29 | None found | The belief is folklore reported secondhand (Kalai); no conjectured value of c exists in the sources read. |
| T08.7 | XG1-N-004 | 7/17, 8/17, 3/17 (Kalai poll) | same corpus | 2026-11-30 | no relevant hit (one unrelated C2 table cell) | S34 checked on Kalai's page |
| T08.8 | XG1-N-011 | strings '8/17' and '3/17' | Kalai 2009 post and comments | 2026-11-30 | not on the page (counts appear only as '7 out of 17', '8 people', '3 even voted') | S34 fractions are GLM's normalization |
| T08.9 | XG2-N-008 | 'common belief' in the abstract | Sabatini arXiv 2611.14464 abs page | 2026-11-30 | not in the abstract; found in the v1 introduction | GR14 holds (with the right location). |

### T09 · Asymptotic existence, regular variation, meaning and logic (28 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T09.1 | AC-N-009 | Proven leading-order oscillation or non-existence of an asymptotic for an extremal function on [N] (translation-invariant pattern) | 06's searches | 2026-11-29 | No example found. | A negative search result, not a theorem. |
| T09.2 | AC-N-010 | Discussion of whether lim log(N/r_3(N))/sqrt(log N) should exist | 06's sources; later note 22 (regular-variation search) | 2026-11-29; 2026-11-30 (22) | Nothing found; note 22 found no proof, conjecture or remark that r_k is regularly varying. | The existence question is unaddressed in the literature as far as searched. |
| T09.3 | BG-N-014 | Literature on renormalization-group or reverse-subadditivity formulations of r_3 | Web search by researcher 12; queries not recorded | 2026-11-29 | Not found. | I-19 stays a restatement (corrected: sufficient, not equivalent). |
| T09.4 | CO-N-012 | A rigorous framework turning finite exact data into evidence on second-order asymptotics | Literature read for 05 and C1 | 2026-11-29 | None found. | Finite data cannot test the asymptotic; only theorems falsify shapes. |
| T09.5 | IU-N-003 | "regularly varying" OR "regular variation" with "progression-free" / "Salem-Spencer" / "three-term arithmetic progressions" | WebSearch (US) | 2026-11-30 | Two disjoint literatures (RV foundations; progression-free sets); no link between them. | RV results for r_k not found. |
| T09.6 | IU-N-006 | subadditive monotone sequence regularly varying exceptional set natural density zero equivalent to regular variation | Tavily (advanced) | 2026-11-30 | General RV literature only: the BGT table of contents (§2.9 exceptional sets), Kevei's lecture notes and Bingham–Ostaszewski 1901.07060 (sequential RV, Kendall); nothing on r_k. | The D5 equivalence for r_k not found; the general tools are classical. |
| T09.7 | IU-N-010 | Matuszewska indices subadditive function upper index at most 1 (Bingham–Goldie–Teugels) | WebSearch (US) | 2026-11-30 | Background on Matuszewska indices; nothing on r_k or AP-free sets. | 'Both indices equal 1 for r_k' not found. |
| T09.8 | IU-N-013 | Regular variation or Matuszewska indices of extremal functions in additive combinatorics | alphaXiv discover_papers | 2026-11-30 | Nothing relevant (sum-free notes, sparse-set survey, unrelated RV papers). | RV results for r_k not found. |
| T09.9 | IU-N-024 | Exclusion statements: "r_3(N)" cannot be asymptotic to N/(log N) / 'of the form'; Erdős–Graham o(n/(log n)^t) | WebSearch (US) | 2026-11-30 | Only the bounds themselves (KM, BS, Raghavan, surveys); no exclusion-theorem statement. | Exclusion theorems are folklore-level corollaries; none stated as such. |
| T09.10 | IU-N-026 | BLS 1605.03172 and MOR 2607.17746 full texts: statements about irregularity or regular variation of r_k | alphaXiv answer_pdf_queries (full text) | 2026-11-30 | Only the known remarks: BLS need r 'smooth' and cite 'our limited understanding of r_k(n)'; MOR call smoothness 'fundamentally necessary' and pose Q7.1. No RV statement. | Confirms note 22 Q1: no RV conjecture or theorem in the counting literature. |
| T09.11 | KR-N-020 | Erdős's own guess for the true order of magnitude after 1946 | Note 01 reads of Er57, Er61, Er80, Er81, Er97c, Va99 | 2026-11-29 | None. |  |
| T09.12 | ML-N-007 | Complexity of the sequence r_k(N) ((W1)-(W4), PIO, tally/NP-intermediate, subexponential exact algorithms) | web search (08a) | 2026-11-29 | Nothing found; the Mahaney/E-vs-NE corollaries are derivations. | Possibly folklore; no source to cite. |
| T09.13 | ML-N-008 | Algorithm for r_3(N) faster than 2^(cN), c < 1 | 08a author's knowledge (not a logged search) | 2026-11-29 | None known to 08a; later refuted by the elementary 2^(o(N)) algorithm (V_meaning-logic P1). | An absence claim that failed: the premise r_k = o(N) already implies a subexponential algorithm. |
| T09.14 | ML-N-009 | Post-1999 reverse-mathematics placement of Szemeredi's theorem (finite or density form) | web search (08a) | 2026-11-29 | Nothing found. | Simpson's 1999 'essentially nothing is known' is the latest statement seen. |
| T09.15 | ML-N-010 | Arithmetical complexity or independence of extremal-function asymptotics | web search (08a) | 2026-11-29 | Nothing found. | 08a's Pi/Sigma classification has no literature anchor. |
| T09.16 | ML-N-011 | Whether r_k(N)/N has been shown or conjectured smooth; whether regular variation r_k(2N) ~ 2r_k(N) is known | 08a (not determined); V_meaning-logic S-10 (no source either way) | 2026-11-29 | No source either way. | Regular variation treated as open. |
| T09.17 | ML-N-014 | Regularity or existence-of-asymptotic question in Green's '100 open problems' | Green PDF (excerpting fetch by 22; PDF p. 6 by V_extra) | 2026-11-29/30 | Problem 9 asks nothing about regularity. | No expert open-problem list poses the RV question (in the parts read). |
| T09.18 | ML-N-016 | Printed statement of 'uniform RV off a log-null set' (O1-prime); D4, D5 in dossier files and papers read | dossier files and papers read by note 22 | 2026-11-30 | Not found. | Probably folklore; novelty unverified. |
| T09.19 | SC-N-015 | Proof that r_3(2N)/r_3(N) -> 2 (slow variation of r_3(N)/N), or any all-n smoothness of MOR Lemma 4.2 type for k = 3 | Note 09 searches; note 13; critique 90's search | 2026-11-29 and 2026-11-30 | Found nowhere | Consistent with C18 (note 22): no proof, published conjecture or explicit remark found. |
| T09.20 | SC-N-016 | A provable recursion strong enough to determine the exponent (approximate functional equation for r_3) | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Nothing found | Recursions are blind to the exponent (09). |
| T09.21 | SC-N-027 | Primary source establishing or refuting regular variation of r_3(N)/N or existence of theta | Note 13; critique 90 search 'regular variation, r_3(2N)/r_3(N)' | 2026-11-29 and 2026-11-30 | Nothing found | Open (C18; E142-SP-48, SP-52). |
| T09.22 | SC-N-028 | Definition of what counts as a 'formula' for prize purposes | Note 13 searches (queries and tools not logged in the note) | 2026-11-29 | No source found | Formula class undefined (FINDINGS S05, S14 leads). |
| T09.23 | SC-N-029 | Discussion of asymptotic formulas in Z_N versus [N] for r_3 | Note 13 searches (queries and tools not logged in the note) | 2026-11-29 | No source found | Gap (E142-SP-32). |
| T09.24 | SY-N-009 | Whether 2^(log3 2) (the greedy base-3 limsup, 1.548563) is known to be irrational | None (not searched) | 2026-11-30 | Not determined; Gelfond-Schneider does not apply because log3 2 is transcendental | Recorded as SY-G-027 |
| T09.25 | UP-N-018 | "regularly varying", "regular variation", "asymptotic formula for r_" | Regex over the 2,643 sweep abstracts; Zenodo searches | 2026-11-30 | 0 hits. | No claim of an asymptotic formula or of regular variation. |
| T09.26 | UP-N-029, ML-N-013 | Regular variation, r_3(2N)/r_3(N) | Search by 90 (§7) \|\| web search (critique 90 section 7) | 2026-11-30 | Nothing found. | Agrees with the regex null above. \|\| Consistent with note 22; U-10 remains open. (merged: the same 90 §7 web search for regular variation, recorded by two clusters) |
| T09.27 | XNE-N-014 | 3 <= k guard on erdos_142 / variants.isTheta added since 2026-11-29 | raw formal-conjectures FormalConjectures/ErdosProblems/142.lean (main) | 2026-11-30 | no guard; variants.lower still research open with hk : 1 < k | C12 still current |
| T09.28 | XOO-N-016 | Product-inequality check of the N02 ramp model in our notes | 22 Q4 D6 and other notes | 2026-11-30 | Only a heuristic diagnosis (22 D6, 'not re-run') | Computed today (XOO-R): violated. |

### T10 · k >= 4 bounds and the ratio question (28 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T10.1 | AC-N-014 | 4-AP-specific constructions in F_5^n beyond r_3 <= r_4 | 06's searches | 2026-11-29 | None found. | Only monotonicity and 91's small AG(m,5) data exist. |
| T10.2 | AC-N-016 | Bounds for k >= 5 in F_p^n beyond iterated logarithms | 06's sources (Peluse survey) | 2026-11-29 | None identified. | Only Gowers-Milicevic-type iterated-log savings known (per 06). |
| T10.3 | AC-N-028 | Lower bounds for k >= 5-party NOF beyond hypergraph-removal strength | 07's searches | 2026-11-29 | None found. | Open. |
| T10.4 | AC-N-037 | Literature on k- versus (k+1)-party Exactly-N as a twin of the ratio question | 07's searches | 2026-11-29 | None. | Speculative angle only. |
| T10.5 | AC-N-039 | Source for W(4,r) <= exp(r^C) from Green-Tao | 07's searches | 2026-11-29 | None. | 07's own derivation. |
| T10.6 | IU-N-001 | "r_{k+1}(N)" "r_k(N)" arithmetic progression free largest subset difference unbounded | WebSearch (US) | 2026-11-30 | No source on r_{k+1} − r_k or its divergence. Hits: O'Bryant 0811.3057 (mentions only r_k ≤ r_{k+1}), PRN 1905.08457, FP 1908.09905. | Lemma G and Theorem G not found (novelty: to our knowledge). |
| T10.7 | IU-N-002 | "r_3(N)" "r_k(N)" Kelley Meka Rankin ratio "o(r_k" longer progressions consequence | WebSearch (US) | 2026-11-30 | No source states r₃ = o(r_k) or a ratio consequence of Kelley–Meka plus Rankin. | Weak ratio theorem not found. |
| T10.8 | IU-N-005 | r_3 = o(r_k) / liminf r_k/r_{k+1} / Erdős r_k(n)/r_{k+1}(n) → 0 (4 queries) | Parallel web_search | 2026-11-30 | Surveys and blogs (DAM network 2024, Kalai 2024, Shin 2024, the CLP cap-set survey, O'Bryant EJC text); none states the comparison. Kalai's comments contain the Elkin/Hunter Rankin-exponent exchange. | Weak ratio theorem not found; side finding IU-C-032. |
| T10.9 | IU-N-011 | site:mathoverflow.net r_4 versus r_3 largest subset without 4-term / 3-term progression ratio | WebSearch (US) | 2026-11-30 | No MathOverflow page; only arXiv papers (PRN, O'Bryant, CLP). | No MathOverflow discussion of the ratio question found. |
| T10.10 | IU-N-012 | Is r_3(N) = o(r_k(N)) known for large k, or liminf r_k/r_{k+1} = 0 for some k? | alphaXiv discover_papers | 2026-11-30 | Only known papers (LSS 2402.17995, MOR, KM exposition, BS 1/9, Raghavan, Kelley–Meka binary systems, GGK survey, Shao 2611.29676, sparse k-AP covering 2609.02041). | Weak ratio theorem not found. |
| T10.11 | IU-N-016 | ti:progression-free (title search) | zbMATH Open API | 2026-11-30 | 55 records, many oncology; the mathematical ones are on constructions, Z_m^n, caps and sumsets. None concerns r_k/r_{k+1}, regularity of r_k, or the diagonal regime. | No prior statement found in zbMATH titles. |
| T10.12 | KR-N-002 | 2026 arXiv items with 'Szemerédi' in the title (2610.18859, 2610.12032) bearing on r_k for k >= 4 | Note 04 (search results); V_k4plus V09 (abstracts) | 2026-11-29 | Neither concerns r_k for k >= 4 (random differences / arithmetic Kakeya; the pattern x, x+y, x+2y, x+y^3). | No hidden k >= 4 progress in these items. |
| T10.13 | KR-N-003 | New lower-bound construction specific to any k >= 4 (2024-2026) | Note 04 searches; the OpenAI catalogue; V_k4plus V19 (Hunter's arXiv listing) | 2026-11-29 | None published; only Hunter's section 5.2 remark and his announced, unposted paper. | Best r_4 lower bound is inherited from r_3 (EHPS); the step-function shape holds for published bounds. |
| T10.14 | KR-N-004 | Literature on r_k/r_{k+1}, liminf r_{k+1}/r_k > 1, or r_3(N) = o(r_4(N)) | Note 04: WebSearch and Firecrawl; note 23: several phrasings, zbMATH Open ci: queries, keyword search of full texts; V_k4plus; 90 section 7 search | 2026-11-29 to 2026-11-30 | Nothing beyond Erdős's remark; the only adjacent items are hereditary/counting variants (PRN, FP). V23-16 later found Er75b's 1975 joint conjecture. | The ratio question has essentially no literature; MathSciNet and Google Scholar were not searched (KR-G-025). |
| T10.15 | KR-N-007 | Strings 'Rankin', 'O'Bryant', 'longer progressions' and r_{k+1} in Raghavan v3, Bloom-Sisask 2309.02353 and Kelley-Meka | Note 23 keyword search of arXiv HTML | 2026-11-30 UTC | No ASCII match; V23-08 found 'O’Bryant' (curly apostrophe) cited in Kelley-Meka v6. | A string-match negative is not proof; typography can defeat it. |
| T10.16 | KR-N-008 | Hunter's announced 'Improved lower bounds for Szemerédi's theorem' (k-dependent blocks) | Note 23 web search; V23-22 arXiv API author query (to Oct 2026); V_k4plus V19 author listing; KR on 2026-11-30: Parallel web search and Hunter's homepage (cached 2026-10-22) | 2026-11-29 to 2026-11-30 | Not found; only the 2401.16106v3 remark and the 2024 Kalai-blog comment exist. | The (1 - eta) and O(c_k/k^(1/5)) improvements for k >= 4 remain unproven claims. |
| T10.16 | LO-N-004 | Hunter's promised paper 'Improved lower bounds for Szemeredi's theorem' | arXiv API, author 'Zach Hunter' (45 entries, latest Oct 2026) (03 Q2; V_k3-lower V11; V_extra-construction V10) | 2026-11-30 | Not found | The (1 - eta)c_k, 0.99c_k and O(c_k/k^(1/5)) claims remain unproven. |
| T10.17 | KR-N-009 | A Szemerédi-authored source for the ratio remark | Note 23 searches | 2026-11-30 UTC | None found. | The remark is known only through Erdős's papers (Er75b, Er76g, Er80). |
| T10.18 | KR-N-010 | The ratio remark in Er73 pp. 118-119, Er75b pp. 295-298, ErGr79 p. 327 and Er81's r_k passage | Note 23 visual reads; V23-16 and V23-24 confirmed | 2026-11-30 | Absent on those pages. | Earliest located prints remain Er75b p. 307 (conjecture) and Er76g p. 288 (remark). |
| T10.19 | KR-N-012 | Discussion of r_k versus r_{k+1} in Green's 2026 JLMS survey | Note 23 text search of the ORA PDF | 2026-11-30 | None. | Even the most recent expert survey does not mention the ratio question. |
| T10.20 | KR-N-013 | A ratio question in Green's 100 open problems | Note 23 read of open-problems.pdf; V23-10 | 2026-11-30 | None (Problem 9 covers r_3, r_5 and r_4(F_5^n)). | No expert list carries the question. |
| T10.21 | KR-N-014 | Mentions of Erdős's ratio question, r_4(N) as a function, or Komlós-Sulyok-Szemerédi in PRN and FP | Note 23 text search | 2026-11-30 | None. | The hereditary and counting shadows were developed without reference to the ratio question. |
| T10.22 | KR-N-015 | Mentions of Erdős or of r_k versus r_{k+1} in Hunter 2401.16106 and EHPS; any k >= 4 discussion on the EHPS page | Note 23; note 04 (query of the EHPS HTML) | 2026-11-29 / 2026-11-30 | None (EHPS's abstract concerns 3-APs only). |  |
| T10.23 | KR-N-016 | A paper deriving an r_k bound from Manners' inverse theorem | Note 04 search | 2026-11-29 | None found. | Open gap KR-G-008. |
| T10.24 | ML-N-005 | 'liminf r_j/r_{j+1} = 0 for some j' remark (weak ratio theorem) | web search and literature (08a); targeted search (V_meaning-logic B-15) | 2026-11-29 | Not found; the /142 page states the ratio question without it. | Novelty unverified; absence of evidence only. |
| T10.25 | ML-N-021 | Cap-set 'ratio regularity' theorem r(F_3^(n+1))/r(F_3^n) -> capacity | note 22 author's knowledge | 2026-11-30 | None known to the author (not a logged search). | Speculative open RV-type question one level up. |
| T10.26 | UP-N-019 | Improvement on Green–Tao for k = 4, Jan 2025 – Nov 2026 | arXiv sweeps (21); a k = 4 sweep with 6 hits (V_extra-frontier-scan-2026 S25) | 2026-11-30 | None (2609.13350 and 2609.12780 are about 4-AP-free permutations). | The k = 4 refereed record is unchanged on arXiv. |
| T10.27 | XG2-N-019 | explicit statement of D1 <=> O-C1 | our notes 09, 22, 91 (grep 'sandwich') | 2026-11-30 | 09 states the sandwich and the ratio-1 equivalence 'plus slow variation', not the O-C1 equivalence | GR26/X_glm E2 add a derived equivalence we had not written down. |

### T11 · Erdos sources, history, prize, site and forum (22 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T11.1 | FA-N-006 | Proof claims on #142 | forum thread 142 and /142 (caches) | 2026-11-29 | 0 proof claims, 0 expositions, 1 comment; posting suspended | No public claim exists to audit |
| T11.1 | KR-N-025 | Proof claims and further comments on #142 | erdosproblems forum and proof-claims thread (01; V_sources S04) | 2026-11-29 | 0 proof claims; one comment. |  |
| T11.2 | FA-N-026 | Forum AI rules text | erdosproblems.com/forum (Parallel cache 2026-11-16) | 2026-11-29 | Not shown on the current page | The rules may predate the freeze or sit in the FAQ |
| T11.3 | FA-N-038 | Update to teorth's #142 entry after 2025-08-31 | teorth problems.yaml @9ccd48d | 2026-11-30 | None | Timestamps are stale relative to 2026 events |
| T11.4 | SC-N-022 | Any lower bound on erdosproblems pages #3, #139, #140, #142 | Note 13; V_critique V12 | 2026-11-29 | None of the four pages mentions a lower bound | A reader of the site cannot reconstruct the bound window. |
| T11.4 | SC-N-023 | Raghavan on erdosproblems pages | V_structure-variants V22 | 2026-11-29 | No page mentions Raghavan | Site lags the preprint literature. |
| T11.4 | FV-N-008 | erdosproblems.com pages /142 and /3 | not fetched: robots.txt disallows AI crawlers | 2026-11-30 | not attempted (policy) | Site-text rows rely on recorded fetches (FV-G-010) |
| T11.4 | XCA-N-013 | erdosproblems.com pages (#142, forum, #3) | Not fetched: robots.txt disallows AI crawlers | 2026-11-30 | Used fetches already recorded in 01, C2, V_* and X_codex. | Statements about the site rest on recorded fetches dated 2026-11-29/30. |
| T11.4 | XG1-N-015 | erdosproblems.com pages S01-S04 | not fetched by design (workflow rule on AI crawlers) | 2026-11-30 | not fetched | statuses rest on notes 01, V_sources, V_formal-ai and the teorth YAML |
| T11.5 | KR-N-011 | zbMATH Open citers of Er80 and Er76g concerning the ratio | zbMATH Open API ci: queries (23; V23-20) | 2026-11-30 | Er80: 2 citers; Er76g: 1; none concerns the ratio. | Coverage is incomplete; MathSciNet is the next step. |
| T11.6 | KR-N-021 | Documentation of Zach Hunter's contribution to #142 | History diffs and forum (01) | 2026-11-29 | None. |  |
| T11.7 | KR-N-022 | Another prize amount for #142 | Er57, Er61 (01); Er73, Er75b, Er76g, ErGr79 (23) | 2026-11-29 / 2026-11-30 | None beyond $10000 (Er81) and $1000 (Er97c). |  |
| T11.8 | KR-N-023 | Substantiation of Yudin's 1974 r_3 < cn/log n | Note 01 | 2026-11-29 | None found. | A 'phantom theorem'; first rigorous bound below N/log N is Bloom-Sisask 2020. |
| T11.9 | KR-N-024 | Names of the Va99 compilers | Pages of the booklet scan (01, 23) | 2026-11-29 / 2026-11-30 | Not on the pages seen. |  |
| T11.10 | ML-N-017 | Bloom's exact phrase 'basically impossible, for man or machine' | web search (V_extra) | 2026-11-30 | No result. | The post is second-hand only (lane 10). |
| T11.11 | ML-N-018 | Author, timestamp and post id of the #142 forum comment | search-index snapshots of the forum (V_extra) | 2026-11-30 | No snapshot shows them. | jleng01 metadata unverified beyond the 2026-11-29 live read of handle and date. |
| T11.12 | SC-N-021 | 'Elsholtz' or '24/7' in four Wikipedia AP pages (raw wikitext) | Note 13; V_critique V24 (Szemeredi's theorem, Roth's theorem, Salem-Spencer set, Erdos conjecture on APs) | 2026-11-29 | Absent from all four | EHPS 2024 missing from Wikipedia (moving target). |
| T11.13 | SC-N-031 | Second $10000 problem on the prizes page | Note 13 scrape of the prizes page (counts only) | 2026-11-29 | Not identified in the scrape | Later found: #4 (V_critique V14). |
| T11.14 | XCA-N-001 | Erdős h(n;k,l) question (Er80) cited at FRONTIER.md:7 | Our notes 01-24, C1, C2, V_* ledgers (grep 'h(n;k'); then the Er80 scan at renyi.hu via Tavily extract | 2026-11-30 | No hit in our notes. Primary text found: h(n;k,l) defined for a sequence a_1 < ... < a_n; o(n^2) asked, open for k = 3, l = 4. The extract shows no page number. | F09 adopted as new-to-us; page 93 still to confirm on the scan image. |
| T11.15 | XCA-N-014 | User's prior atlas status file at the pinned commit (ERDOS_142.md:19) | Not fetched: the URL contains the user's account name | 2026-11-30 | No external request made. | E15 unverifiable by agents; a human check is needed. |
| T11.16 | XG2-N-016 | 'teorth' + freeze | our notes (grep) | 2026-11-30 | no hits; the freeze we know is erdosproblems.com's (01 L125) | FINDINGS X11 conflates venues. |
| T11.17 | XMC-N-010 | 'Probably unattackable at present' in Er80 | Note 01's reading of the Er80 scan; our notes | 2026-11-30 | Not in Er80; only in Er97c p.51. | The WP's 1980 date is wrong. |

### T12 · Structure, counting, saturation, supersaturation and games (26 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T12.1 | AC-N-038 | Explicit two-sided bounds for 3-AP supersaturation c(eps) in Z_N | 07's sources | 2026-11-29 | No source gives them explicitly. | Open (91 SP-41). |
| T12.2 | BG-N-007 | AP-specific Avoider-Enforcer results (achievement numbers, thresholds) | Web search by researcher 08b; Krivelevich ICM 2014 survey; Hefetz-Krivelevich-Szabo page | 2026-11-29 | Not found. | The biased Avoider-Enforcer 3-AP game ('strategic r_3') looks unexplored; GLM atlas GR71 confirms no lane computed it (lead). |
| T12.3 | BG-N-024 | Literature on the doubling \|A+A\|/\|A\| of progression-free sets (lead for 12's I-42) | Parallel web search (queries: 'Sumset growth in progression-free sets Elsholtz Ruzsa Wurzinger', 'progression-free sets sumset growth arXiv Wurzinger', 'Elsholtz Ruzsa Wurzinger A+A three-term progression free') | 2026-11-30 | Not a null: found Elsholtz-Ruzsa-Wurzinger (Acta Arith. 220 (2025)), Schoen (Ramanujan J. 68 (2025)) and a CIRM talk summarising Freiman, Ruzsa, Sanders 2009 and Henriot 2016. | I-42 has literature that 12 did not cite; recorded as a gap to read. |
| T12.4 | LO-N-010 | A structural theorem that near-extremal 3-AP-free sets are Behrend-like | 03 searches (Q3 Gaps; scope 09) | 2026-11-29 | None found | A qualitatively different extremal shape is not excluded. |
| T12.4 | SC-N-001 | Stability or inverse theorem for near-extremal 3-AP-free subsets of [N]; results calling near-extremal sets Behrend-like or Cantor-like | Note 09 targeted web/arXiv searches (queries and tools not logged in the note) | 2026-11-29 | Nothing found | Open problem (E142-SP-51); absence of evidence only. |
| T12.5 | SC-N-003 | Counting k-AP-free subsets of Z_N; number of caps in F_3^n versus 2^((1+o(1)) max cap) | Note 09 (one search for counting caps; queries and tools not logged in the note) | 2026-11-29 | Nothing found | Counting analogues in Z_N and F_3^n are an unmapped gap. |
| T12.6 | SC-N-004 | Supersaturation just above r_3(n) (sets of size r_3(n)+t); minimum number of k-APs in sets of size r_k(N)+1 | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Nothing beyond BLS/MOR at scale C r_k(n) | Gap; another model's CP-SAT data (GR40) is an unreviewed lead. |
| T12.7 | SC-N-005 | A conjecture for the true asymptotics of the supersaturation function s_3(alpha) | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | None found | Only polynomial equivalence with r_3 is available. |
| T12.8 | SC-N-006 | Popular differences at density ~ r_3(N)/N (density tending to 0) | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Nothing found | Gap. |
| T12.9 | SC-N-007 | Statement or proof that r_k([n]_p) = (1+o(1)) p r_k(n) above the threshold | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Not found | Open (E142-SP-42). |
| T12.10 | SC-N-008 | Analysis of the crossover p r_k(n) ~ n^(1-1/(k-1)) in sparse random sets | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | No analysis found | Unanalysed regime. |
| T12.11 | SC-N-009 | A published statement that MOR Thm 1.4 transfers Kelley-Meka/Raghavan bounds to [n]_p | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Not stated anywhere found | The transfer is speculation (needs an m-subset counting theorem). |
| T12.12 | SC-N-013 | Optimal liminf of A(N)/r_3(N) over infinite 3-AP-free sets | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | Not found; Moser gives only the Behrend order | Open (E142-SP-46). |
| T12.13 | SC-N-014 | Explicit numerical upper bound for f(3) (reciprocal sums of 3-AP-free sets) | Note 09 searches (queries and tools not logged in the note) | 2026-11-29 | None found | Gap. |
| T12.14 | SC-N-017 | Stanley sequences, 2023-2026 | Note 09: one search | 2026-11-29 | Nothing newer than 2017 | Literature may be thin; re-check with dates. |
| T12.15 | SC-N-034 | Interval [n] result for the minimum size of a maximal 3-AP-free set in Csajbok-Nagy's abstracts | Reconciler: arXiv API abstracts of arXiv:2606.30186 and arXiv:2401.06283 | 2026-11-30 | Both abstracts treat cyclic groups and vector spaces only | The interval case rests on Larsson (4^t) and another model's unreviewed Lean claim. |
| T12.16 | SY-N-003 | Papers on Avoider-Enforcer games on arithmetic progressions (k = 3 on [N]) | WebSearch (standard): Avoider-Enforcer game arithmetic progressions threshold bias van der Waerden Avoider | 2026-11-30 | No such paper; found general Avoider-Enforcer theory (separation conjecture arXiv:1709.09065; star games arXiv:1302.2555) and Maker-Breaker van der Waerden thresholds | 'Strategic r_3' appears unstudied (a weak null: one search, no MathSciNet or zbMATH) |
| T12.17 | XCA-N-003 | Ramanujan J. note s11139-025-01157-9 (RESEARCH_ROUTES.md:51) | Our notes (only 90 lists it as absent); Springer article page via Parallel web_fetch | 2026-11-30 | Found: open access; T. Schoen, 'A note on sumsets of progression-free sets', Ramanujan J. 68 (2025) art. 23; abstract concerns k >= 4. | R22 adopted; X_codex V10's paywall verdict corrected. |
| T12.18 | XG2-N-014 | small-N supersaturation just above r_3(n) | our note 09 (Q2-Q3) | 2026-11-30 | 09 L170 had found nothing beyond BLS/MOR at scale C r_k(n) | Grok GR40 data (partly recomputed, XG2-K11) fill this gap. |
| T12.19 | XG2-N-017 | small-N Maker-Breaker thresholds (5,10), (13,17) | our notes 08b, 12, V_beliefs-games, V_blockbusting (grep 'Maker') | 2026-11-30 | only asymptotic results (achievement number, W*(k)) | GR41 values are new to us and unchecked. |
| T12.20 | XNE-N-007 | general-n bound for the smallest maximal 3-AP-free subset of [n] (Larsson's mu(n)) | web search; arXiv:1406.3558v13; arXiv:2401.06283; arXiv:2606.30186 | 2026-11-30 | only Larsson's problem and conjectures; Csajbók-Nagy cover Z_m and F_p^n; no general-n upper bound found | Neon's s_3(N) <= 2 sqrt(N) may be new (to our knowledge) |
| T12.21 | XNE-N-008 | update or solution note for Larsson's problem 2009.4.1 | arXiv:1406.3558v13 (28 May 2025) | 2026-11-30 | none | the problem is still recorded open in the latest compilation |
| T12.22 | XNE-N-009 | treatment of [n] in Csajbók-Nagy 2026 | arXiv:2606.30186 abstract page | 2026-11-30 | not treated (only Z_m and F_p^n) | no transfer to intervals |
| T12.23 | XNE-N-010 | citation of Larsson or the CANT problem sessions in Neon's corpus | grep of neon4-dossier (*.md, *.lean, *.py, *.rs) | 2026-11-30 | none | attribution gap |
| T12.24 | XNE-N-015 | Lee-Yang zeros / independence polynomial of H_3(N) in our dossier | grep of notes 01-24, C1, C2, V_* | 2026-11-30 | none | Neon contributes new (corrected) data |
| T12.25 | XNE-N-017 | exact saturation values s_3, s_4 in our dossier | grep of notes (09 has Larsson's bounds only) | 2026-11-30 | none | new-to-us data, now verified to N = 36 and 22 |

### T13 · Upper-bound methods, explicit constants and barriers (35 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T13.1 | AC-N-008 | 2025-2026 statement on exponential saving for corners in F_2^n x F_2^n | 06's searches | 2026-11-29 | None found (the CFTZ tensor-rank barrier was later supplied by V_analogues V64). | Corner capacity < 4 remains open. |
| T13.2 | AC-N-022 | An explicit exponent in Kelley-Meka's own abstract | arXiv:2302.05537 abstract (V_analogues V16) | 2026-11-29 | The abstract states no exponent. | Cite the exponent from the Bloom-Sisask exposition (ENT version: 1/12). |
| T13.2 | ML-N-024 | Explicit exponent in Kelley-Meka's abstract | arXiv:2302.05537 v1 and v6 abstract pages (reconciler) | 2026-11-30 | No explicit exponent ('for some constant beta > 0'). | The claim that KM v1 stated 1/11 cannot be checked from the abstract. |
| T13.3 | AC-N-027 | Property-testing theorems derived from Kelley-Meka | 07's searches (three phrasings) | 2026-11-29 | None found. | Either a real gap or a search miss; 07's tester window is its own inference. |
| T13.4 | AC-N-029 | Paper quantifying how explicit matrix-multiplication base sizes depend on Behrend's constant | 07's searches | 2026-11-29 | None found. | Open (galactic-algorithm detail). |
| T13.5 | AC-N-030 | Kelley-Meka transference to the primes | alphaXiv discovery with recency priority; Teravainen-Wang introduction (Mar 2026) | 2026-11-29 | Only TW and unrelated items; no KM-based primes bound. | Best published 3-AP-in-primes bound apparently still Naslund 2015. |
| T13.5 | SC-N-010 | Quantitative Roth in the primes after Kelley-Meka | Note 09: one targeted search | 2026-11-29 | Nothing prime-specific | Gap; search stopped after one query. |
| T13.6 | BG-N-006 | A published source for the 'ideal density increment' coincidence (F6) and the 1/3-barrier reconstruction (F7) | Web search by researcher 08b; queries not recorded | 2026-11-29 | Not found. | Folklore status unknown; both are numerology (V_beliefs-games M20, M21). |
| T13.7 | BG-N-009 | An explicit-constant version of any quasipolynomial upper bound for r_3 (Kelley-Meka, Bloom-Sisask, Raghavan) | Papers as read by 08b; this pass read Raghavan v1 and v3 (alphaXiv PDF reader) | 2026-11-29; 2026-11-30 | Not found. Raghavan states c = 1/(2^13*100) only for lemma assertions; no final explicit constant or N_0. | The upper bounds say nothing numerical at feasible N (91 SP-29). |
| T13.8 | BG-N-011 | Identification of arXiv:1408.2568 (Conlon's evidence link) | 08b skipped identification | 2026-11-29 | Not identified by 08b; identified by V_beliefs-games C13 as Schoen-Sisask. | Null overturned; the paper was already cited in 08b under its journal reference. |
| T13.9 | BG-N-012 | A Shannon-entropy (PFR-style) proof of Roth's theorem | One web search by researcher 12; query not recorded | 2026-11-29 | Not found. | 12 calls this the negative result of one search, not proof of absence; I-20 remains an open idea. |
| T13.10 | BG-N-022 | A theorem showing proof methods cannot reach exponent 1/2 for 3-APs | V_beliefs-games (Bloom-Sisask v3, JLLOS, Raghavan read); this pass re-read Raghavan §2.2 and Green-Sawhney §9 | 2026-11-29; 2026-11-30 | None for 3-APs; the only proven barrier found is Green-Sawhney's (log X)^(3/4) limit for square differences, within density increment on long progressions. | 08b's 'theorems about methods' do not exist; a 3-AP barrier is an open sub-problem (91 SP-38). |
| T13.11 | FA-N-016 | Amplification iteration, 'subquadratic' or '(log log N)^{1+…}' in the paper | PDF text and LaTeX grep | 2026-11-29 | Absent (log log N only in the §1.2 survey and one §11 weight) | The Lean route is not the paper's route |
| T13.12 | FA-N-040 | Explicit ε_k, c_k or C_k in the paper (§2, §10, App. I) | paper LaTeX (V_openai Q9) | 2026-11-29 | None | Constants cannot be tested or compared numerically |
| T13.13 | IL-N-005 | Z_5^2 / Z_5^3 searches; upper bounds on reducible sets; s4 suggestions | alphaXiv full text, arXiv:2401.12802v1 | 2026-11-30 | Only the Z_5^3 35-point search; no mu <= 1/2; the easy floor((m+2)/2)^2 example; invites searches | Null for W1 and W2 |
| T13.14 | IL-N-006 | Block-area upper bound; generic transfer; Ellenberg-Gijswijt link | alphaXiv full text, arXiv:2406.12290v1 | 2026-11-30 | Only 'larger 2-D blocks carry over' (p. 3); no upper bound | 2-D transfer anticipated; null for block upper bounds |
| T13.14 | IL-N-018 | 3-AP building block "measure at most 1/2" (upper bound on block area) | WebSearch (standard) | 2026-11-30 | None (only Hunter's 'density 1/2' description) | Null in the literature (Strjker's repository found separately) |
| T13.14 | IL-N-026 | Upper bound on 2-D building block area "2/5" | WebSearch (standard) | 2026-11-30 | Nothing | Null for the 2/5 wall |
| T13.15 | IL-N-009 | Caps for p = 7; comparison tables | alphaXiv full text, arXiv:2211.09772v1 | 2026-11-30 | p = 7: Edel 3.671, own method 3; nothing above 4 | Null for an F_7 bound above 4 |
| T13.16 | IL-N-033 | Ellenberg-Gijswijt, Hunter barrier, J_p, 0.841, 2/5 in Strjker's notes | Strjker repository notes at 46106fa0 and ee2f77f4 (grep) | 2026-11-30 | None (Lemma H found separately, see IL-C-017) | W2 and the rigorous W3 cap are absent from Strjker's notes |
| T13.17 | KR-N-032 | The string 1/11 in the Bloom-Sisask exposition v3 full text | V23-03 (arXiv HTML v3) | 2026-11-30 | Absent. | The published/current exponent is 1/12. |
| T13.18 | LO-N-007 | A published barrier theorem for sphere, convex-body or lattice constructions | Literature and web searches (03 Q3) | 2026-11-29 | None found | Only Hunter's heuristic barrier existed; 24 later proved the fixed-block efficiency cap (constant cap still heuristic). |
| T13.19 | LO-N-011 | Combinatorial degenerations or tensor methods applied to 3-APs in Z | 03 searches (Q3 Gaps) | 2026-11-29 | None found | Absence for 3-APs only; CFTZ (ITCS 2022) applied the method to corners (V_k3-lower omission 3). |
| T13.20 | LO-N-012 | An explicit (formula-given) or nested infinite construction achieving Behrend's constant | 03 sources (Q2 Gaps, Gaps L456) | 2026-11-29 | None identified | Moser's sequence is the only infinite construction covered, with a worse constant. |
| T13.21 | UP-N-004 | Heath-Brown 1987's explicit exponent c | Sources opened by 02 (Gowers 1998 and others); the primary scan (V_k3-upper V16) | 2026-11-29 | No value in secondary sources; the primary theorem gives only an effectively computable c > 0. | There is no value to find; do not attribute one. |
| T13.22 | UP-N-005 | A source for a specific Heath-Brown exponent such as "1/20" | Sources read by V_k3-upper | 2026-11-29 | None. | Do not attribute a specific value. |
| T13.23 | UP-N-007 | A theorem capping Bohr-set density increments at 1/3 or 1/4, or a lower bound on per-step rank | Sources read for 02 (BS 2020, the BS exposition, KM, Raghavan) | 2026-11-29 | None; the only proven limitation is KM's one-set spreadness example. | The ceilings are expectations; see SP-38. |
| T13.24 | UP-N-008 | Sources treating Behrend sets as containers in the increment endgame | Sources read for 02 | 2026-11-29 | None. | Blindspot (SP-28). |
| T13.25 | UP-N-009 | Analytic (non-polynomial) proofs reaching exponent 1/2 in F_q^n | Sources read for 02 | 2026-11-29 | None found. | Open model problem (SP-39). |
| T13.26 | UP-N-010 | Explicit constants for the integer quasi-polynomial bounds | Statements of KM, BS 1/9, Raghavan and Peluse's survey | 2026-11-29 | None; every statement has "some absolute c > 0"; only Raghavan's internal 1/(2^13·100) is explicit. | Effective versions are missing (SP-29). |
| T13.27 | UP-N-030, ML-N-020 | arXiv math.CO / math.NT "recent" and "pastweek" pages, 25–30 Nov 2026 (partly) | arXiv listing pages (90 §7) \|\| arXiv listing pages, 25-30 Nov 2026 partly (critique 90 section 7) | 2026-11-30 | No improvement of an r_k bound in the covered part. \|\| No improvement and no RV claim in the part covered; 23-24 Nov essentially unchecked. | Superseded by note 21's full window listing. \|\| Coverage gap B1 remains. (merged: the same 90 §7 read of the arXiv math.CO/math.NT listing pages, 25-30 Nov) |
| T13.28 | UP-N-033 | Other 2026 arXiv items improving the r_3 upper bound (Lewko, Grimmelt–Teräväinen, Bhangale–Khot–Liu–Minzer) | arXiv abstracts (02; V_k3-upper V22) | 2026-11-29 | None improves the r_3 upper bound. |  |
| T13.29 | XG2-N-007 | 'Theorem 1.4' and an upper bound in the abstract | Cao arXiv 2609.31798v1 (abs page and HTML) | 2026-11-30 | none: only Theorem 1.1 (lower bound); upper bound only in the introduction | GR16/CP17 sourcing is wrong. |
| T13.30 | XOO-N-007 | Explicit (log log n)^(-1/6) form of Raghavan in MOR | arxiv.org/html/2607.17746v1 | 2026-11-30 | Not present; MOR state g(n)=exp(c'(log n)^(1/6)(log log n)^(-1)) | MOR is a third citer of the weaker abstract form. |
| T13.30 | XOO-N-017 | Our evidence for MOR citing Raghavan's form | 21 Q3, C3 | 2026-11-30 | Not recorded (only KMTT and Cao) | Added (XOO-P4). |

### T14 · Lower-bound constructions and their novelty (42 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T14.1 | LO-N-013 | Naslund's 2.2208 cap-set manuscript | Searches by V_k3-lower (V10) | 2026-11-29 | Not located | Cite only as EHPS ref. [29] (manuscript). |
| T14.1 | AC-N-001 | Naslund 2024 manuscript giving cap-set lower bound 2.2208^n | Tao 4a table; web searches by 06; V_k3-lower; Tao 4a re-read by this reconciler (commit 8c59cdcfbb) | 2026-11-29; re-checked 2026-11-30 | Not found anywhere except as CLP's citation [33]. | Do not cite 2.2208 as a record; keep as 'claimed in a cited manuscript'. |
| T14.2 | AC-N-004 | Lower bounds for r_3(Z_4^n) beyond trivial or product constructions | 06's searches | 2026-11-29 | None found by 06 (later: Elsholtz-Pach ((m+2)/2)^(n-o(n)) via EHPS §1, from V_k3-lower). | 06's null was a search miss, not an absence in the literature. |
| T14.3 | AC-N-019 | KSS '2.519^n' starting figure for tri-colored constructions | KSS abstracts (V_analogues V11) | 2026-11-29 | Not in the abstracts. | Unverified figure. |
| T14.4 | AC-N-025 | Papers propagating EHPS's constant to RS graphs, removal bounds, W(3,r) or NIH Equality | 07's searches | 2026-11-29 | None found by 07; Hunter arXiv:2507.05231 §1 discusses EHPS versus corners for triangle removal (per V_k3-lower V19). | 07's null missed Hunter; the records come from corners. |
| T14.5 | AC-N-032 | Spherical codes or kissing numbers related to Behrend sets | 07's searches | 2026-11-29 | No source beyond the geometric description. | Open. |
| T14.6 | AC-N-043 | Hunter's announced paper on better building blocks for large k | arXiv API au:'Zach Hunter' (45 results, to 2026-11-29; V_k3-lower V11); note 23 search (2026-11-30) | 2026-11-29; 2026-11-30 | Not found. | The forthcoming result cited by 07 §8 has not appeared. |
| T14.7 | CO-N-003 | Hardness results (NP-hardness, resolution lower bounds) for deciding r_3(N) >= K | Sources read for 05 (GGK, Ergezer, Dybizbanski, OEIS) | 2026-11-29 | None found; GGK cite NP-hardness only for general independent set. | The observed hardness is unexplained; Mahaney rules out NP-completeness in unary. |
| T14.8 | CO-N-027 | Corner-family Behrend wins over base-3 below N* | 1,306 monotone intervals plus a pointwise check for N <= 1000 (V_computation) | 2026-11-29 | None. | N* is the first win for the construction as defined (bottom window, searched m). |
| T14.9 | IL-N-001 | "non-mid-point reducible" subsets Z_m^2 computer search progression-free | WebSearch (standard) | 2026-11-30 | Only EPS, EKL, Elsholtz-Pach; no Z_5^2 maximum; no blocks in Z_7^2, Z_8^2, Z_9^2 | Supports novelty (to our knowledge) of note 24's small-m blocks and of the 2/5 wall |
| T14.9 | IL-N-015 | progression-free F_7^n; three-term progression free Z_8^n; non-mid-point reducible Z_7^2 | Parallel web_search (3 queries) | 2026-11-30 | Nothing new; Petrov-Pohoata's remark about product constructions | Null |
| T14.9 | IL-N-025 | "non-mid-point reducible" maximum size Z_5^2 | Tavily search (advanced) | 2026-11-30 | Nothing | Null |
| T14.10 | IL-N-002 | Lipnik thesis Graz 2023 progression-free caps "35" Z_5^3 | WebSearch (standard) | 2026-11-30 | Thesis not found | Blindspot IL-G-009 |
| T14.11 | IL-N-003 | Laura Proske thesis three-term progression free building blocks | WebSearch (standard) | 2026-11-30 | No thesis found | Nothing on small-m blocks |
| T14.12 | IL-N-004 | Small-m lower bounds; reducible-set maxima; centred spheres | alphaXiv full text, arXiv:1903.08266v1 | 2026-11-30 | Bounds (m+1)/2 and (m+2)/2; centres (m-1)/4 and m/4 (half-integral cases); no maxima; no integer crossover | Partial anticipation of the parity construction (Z_m^n); null for D_2 maxima and small-m improvements |
| T14.13 | IL-N-007 | Small-p lower bounds; limits of block constructions | alphaXiv full text, arXiv:2408.02328v1 | 2026-11-30 | None; confirms the 1.848 normalization slip | Null |
| T14.14 | IL-N-008 | k = 3 results for m = 7, 8, 9; digit-set maxima | alphaXiv full text, arXiv:2211.02588v1 | 2026-11-30 | k = 3: maximal digit sets of size (p+1)/2 (4 at p = 7); no 2-D blocks | Consistent with W1's 1-D case; null for 2-D |
| T14.15 | IL-N-010 | lower bound three-term progression-free F_7^n / Z_7^n 2025-2026 | WebSearch (standard) | 2026-11-30 | Nothing | Null |
| T14.15 | IL-N-011 | progression-free sets Z_8^n lower bound 5^n improvement | WebSearch (standard) | 2026-11-30 | Petrov-Pohoata 5^n; nothing better | Null; the best published Z_8 bound stays 5^n |
| T14.15 | IL-N-014 | progression-free subsets of Z_9^n lower bound | Tavily search (advanced) | 2026-11-30 | Nothing beyond Elsholtz-Pach, EPS and Pach's survey | Null |
| T14.15 | IU-N-004 | progression-free sets Z_m^n, m growing with n, Behrend bound recovered, Elsholtz–Pach | WebSearch (US) | 2026-11-30 | Found Elsholtz–Pach (1903.08266), Elsholtz–Klahn–Lipnik and EHPS; nothing states the two-sided diagonal-regime result. | Diagonal model: only partly anticipated. |
| T14.16 | IL-N-013 | New lower bounds for progression-free sets in Z_m^n or F_p^n for small moduli (2024 onward) | alphaXiv discover_papers (published_after 2024-01-01) | 2026-11-30 | 12 unrelated hits (Schur numbers, w(3,k), line-free sets in F_p^3, ...) | Null |
| T14.17 | IL-N-019 | mu <= 1/2 theorem; barrier status; computer searches | alphaXiv full text, arXiv:2401.16106v3 | 2026-11-30 | No such theorem; the barrier is heuristic; a half-period remark | Null for a mu <= 1/2 theorem in Hunter |
| T14.18 | IL-N-021 | Behrend half-integer centre "odd squares" even base digits | WebSearch (standard) | 2026-11-30 | Nothing beyond Elsholtz-Pach and Elkin | Null for the even-digit integer construction |
| T14.18 | IL-N-023 | Behrend sphere half-integer centre; sum of odd squares mod 8; outperform base 3 | Parallel web_search (3 queries) | 2026-11-30 | Nothing | Null |
| T14.19 | IL-N-022 | Behrend construction small N beats base 3, centred sphere crossover | Tavily search (advanced) | 2026-11-30 | GGK and lecture notes; nothing on even digit counts | Null |
| T14.20 | IL-N-024 | Centre of the sphere or annulus; parity; even digit counts | alphaXiv full text, arXiv:0811.3057v3 | 2026-11-30 | Torus box centred at 0; no parity discussion | Null for parity in O'Bryant |
| T14.21 | IL-N-031 | GGK author draft: Thm 4.18 wording and date | alphaXiv reader on the author's web copy (cs.umd.edu) | 2026-11-30 | Dated 22 Dec 2024; same error; no correction | The author draft has the same error |
| T14.22 | IL-N-032 | 4.3589, 5.1962, 5.3852, 52,406, 51,219, 249,794,167, reflection bound, D_2(5), NMP-reducible in other models' files | Local grep of the project (other models' folders and files) | 2026-11-30 | No hits outside this dossier's notes and reconciled files | No other-model priority inside the project |
| T14.23 | IL-N-035 | RESULTS_INDEX.md (row C-96) at b5741cbf | GitHub tree API at b5741cbf | 2026-11-30 | Absent at the pin | The index row cited by V_extra C13 was not located |
| T14.24 | IU-N-020 | EHPS 2406.12290: any remark on Z_m^n with m growing with n, on the regime log p ≍ n, or on Ellenberg–Gijswijt for large p | alphaXiv answer_pdf_queries (full text) | 2026-11-30 | EHPS cite EG with c_p → 0.841; their proof of Thm 1.1 uses Z_{m1}×…×Z_{mn} with m_i ≈ N^(1/n), n ≍ √log N (the diagonal regime, lower side). No two-sided statement. | The diagonal model's lower half is explicit in EHPS; the two-sided form is unstated. |
| T14.25 | IU-N-021 | Elsholtz–Pach 1903.08266: r_3(Z_m^n) with m growing with n; comparison with Behrend; EG for both large | alphaXiv answer_pdf_queries (full text) | 2026-11-30 | Effective bounds valid for all m, n (Thms 3.10, 3.11); remark that optimising m and n in the integer case makes Behrend superior; no diagonal two-sided statement. | Partly anticipated (lower side only). |
| T14.26 | IU-N-025 | Three-term progression-free subsets of F_p^n with p growing with n (log p comparable to n); Behrend bound; Ellenberg–Gijswijt regime | WebSearch (US) | 2026-11-30 | Fixed-p results only (EG: Γ_p between 0.84p and 0.92p; Meshulam; EHPS (cp)^n); nothing on the growing-p regime. | Diagonal two-sided statement not found. |
| T14.27 | KR-N-019 | A source asserting 'Behrend is sharp' (timeline row 17) | Note 01 searches | 2026-11-29 | None found by 01; later contradicted: V_sources S19 found Green 2026's stated prior. | Null superseded (KR-X-024). |
| T14.28 | LO-N-009 | A paper formalising 'Behrend-type' and proving a limit; Andrews or Barany-Larman applied to 3-AP constructions | 03 searches (Q3 Gaps) | 2026-11-29 | None found | Gap recorded (LO gaps); 24's wall covers only the fixed-block slice class. |
| T14.29 | LO-N-014 | An EHPS-type finite construction implemented at a concrete N | Sources read for 03 Q5 | 2026-11-29 | No record found | 24 later produced only a CLT heuristic (10^5416 / 10^274). |
| T14.30 | LO-N-018 | Better 2024-2026 bounds for r_3(F_7^n), r_3(Z_8^n), r_3(Z_9^n) than 4^n, 5^n, 5^n | Searches and the arXiv listing for author Elsholtz (42 entries; nothing on progression-free sets after 2406.12290) (V_extra-construction V08) | 2026-11-30 | None found | 24's by-product bounds 4.3589^n, 5.1962^n, 5.3852^n may be new (absence of evidence only). |
| T14.31 | LO-N-019 | A 2-D admissible block of area > 7/24 by grid optimisation | 24's grid MILPs (m <= 9) and LPs on EHPS's grid (m = 24, 36, 48) | 2026-11-30 | None found | 24's search only; 555tery's Lean file claims a 2-D block of area 47/160 (finite density 73/250), unreplayed. |
| T14.32 | LO-N-020 | An NMP-reducible 11-subset of Z_5^2 | Exhaustive search of all 1,961,256 11-subsets containing 0 (24; reproduced by V_extra-construction V11) | 2026-11-30 | None exists | D_2(5) = 10, so every admissible 2-D block has area <= 2/5 (C >= 1.9145). |
| T14.33 | LO-N-021 | A single centred Behrend shell beating base-3 earlier than N = 51,219 | All single centred shells with m = 3-12 and arbitrary translates (V_extra-construction V20; reconciler recomputation) | 2026-11-30 | None found | 51,219 is the first win for this family; other families (annuli, unions, hybrids) untested. |
| T14.34 | SC-N-030 | Reproduction of Quanta's 171 and 586 Behrend figures | Note 13 computations (main terms with and without Elkin's factor) | 2026-11-29 | Could not reproduce (34/158 or 68/334) | Parameter choice unknown. |
| T14.35 | UP-N-006 | Claimed proofs of r_3(N) ≤ N exp(−c√log N), or that Behrend is sharp | Web search (02 §6); arXiv sweeps (21); Semantic Scholar citers of Raghavan (V_k3-upper V05) | 2026-11-29; 2026-11-30 | Only lower-bound papers (Hunter 2024, EHPS 2024) surfaced. | No Behrend-shape upper claim exists, to our knowledge. |

### T15 · Cap sets, finite fields and other analogues and portals (30 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T15.1 | AC-N-002 | Exponential improvement of the Ellenberg-Gijswijt base 2.756 | Tao 4a; CLP survey (Aug 2024); Tao 4a re-read 2026-11-30 | 2026-11-29; re-checked 2026-11-30 | None recorded; only Jiang's sqrt(n) factor (found later by V_analogues). | The cap-set upper bound has stood since 2016; progress is lower-side only. |
| T15.2 | AC-N-003 | Partial progress on whether the cap-set capacity is below 2.7551 | 06's sources (Tao 4a, CLP, Peluse) | 2026-11-29 | No source discusses it. | Strict separation from the tri-colored exponent is open. |
| T15.3 | AC-N-005 | Exponential bounds for Z_m^n with general m | 06's searches | 2026-11-29 | No statement found (Blasiak et al. arXiv:1605.06702 not read). | Gap remains; read Blasiak et al. |
| T15.4 | AC-N-006 | Discussion of whether r_3(Z/NZ)/r_3([N]) converges | 06's sources | 2026-11-29 | No source discusses it. | Open sub-question (91 SP-32). |
| T15.5 | AC-N-007 | Primary source systematically explaining why integers differ from F_q^n | 06's sources (Peluse survey; CLP survey) | 2026-11-29 | Only scattered remarks; no systematic account. | 06's mechanism story is a synthesis, not a citation. |
| T15.6 | AC-N-012 | Source on whether the corner capacity is below 4 after JLLOS | 06's sources | 2026-11-29 | None checked it. | Open. |
| T15.7 | AC-N-013 | Work on r_3(F_p^n) with n and log p growing together | 06's sources | 2026-11-29 | No source found. | The (p, n) twilight regime appears unstudied (91 SP-37). |
| T15.8 | AC-N-015 | Johnston-Tait-Timmons-type B_h refinements | 06's searches | 2026-11-29 | Not found. | B_h leading constants remain at Green 2001 / Timmons 2016. |
| T15.9 | AC-N-017 | Improvements of r_4(F_5^n) beyond 5^n/n^c | 06's sources; post-2023 work not checked | 2026-11-29 | Nothing found. | Green P9(iii) open; slice rank ruled out by Karingula-Lovett. |
| T15.10 | AC-N-020 | Tyrrell's constant to six digits (2.218021) | Tyrrell abstract; Discrete Analysis editorial; Tao 4a (re-read 2026-11-30) | 2026-11-29; re-checked 2026-11-30 | Only 2.218 / 2.2180 found. | Use 2.218. |
| T15.11 | AC-N-021 | A source calling Green's shifted-prime constant 'ineffective' | Green's paper record, Thorner-Zaman, Green's list (V_analogues V60) | 2026-11-29 | None. | Use 'not explicit'. |
| T15.12 | AC-N-024 | Literature stating the portal 'resolution limit' or consequences (a)-(f) | 07's searches (about 33 tool calls) | 2026-11-29 | No source. | These are 07's own derivations; consequence (a) is confirmed as a deduction (V_connections V28). |
| T15.13 | AC-N-026 | 2024-2026 improvements of Fox's tower height for triangle removal | 07's searches; Fox-Zhao 2022; Gishboliner-Shapira 2025 | 2026-11-29 | None found (unverified for late 2026). | Tower vs quasi-polynomial gap stands. |
| T15.14 | AC-N-031 | Literature on quantitative multiple-recurrence time functions tied to r_k | 07's searches | 2026-11-29 | None found. | 07's R(alpha) correspondence is unsourced. |
| T15.15 | AC-N-034 | Theorem linking integer r_3 to coding bounds (Lee metric, spherical codes) | 07's searches | 2026-11-29 | None. | Coding theory reaches integer r_3 only by analogy. |
| T15.16 | AC-N-035 | Sources showing KM improvements feed combinatorial BMM exponents | 07's searches | 2026-11-29 | None found by 07; later Cui-Liu-Woodruff arXiv:2611.06717 (n^3/2^(Omega(sqrt log n))) surfaced in note 21's sweep. | Mechanism unchecked. |
| T15.17 | AC-N-036 | Quantum, statistical-physics, economics or mechanism-design portals | 07's searches (not exhaustive) | 2026-11-29 | None found by 07; a quantum NOF paper (Wang-Wu-Yang arXiv:2609.40273) later surfaced in note 21's sweep. | 07's null was incomplete for quantum; other domains unsearched. |
| T15.18 | AC-N-040 | Dinur-Golubev direct-sum tester analysis in BKLM | computer.org FOCS 2025 listing (two tools); arXiv:2411.15137 and 2411.15133 abstracts (V_connections V50) | 2026-11-29 | Listing returned no content; neither abstract mentions it. | Claim unverified. |
| T15.19 | AC-N-044 | A 'Theorem 1.4' in Cao arXiv:2609.31798 | arXiv HTML 2609.31798v1 (note 21) | 2026-11-30 | None: the paper has only Theorems 1.1 and 2.1. | GLM finding GR16's attribution is wrong; the sharper w(3,k) bound comes from Raghavan v3. |
| T15.20 | SC-N-032 | Finite-field threshold for random differences differing from the integer one | V_structure-variants V18: Zheng abstract and other sources | 2026-11-29 | Not in the abstract; not found elsewhere | Claim stays unverified. |
| T15.21 | XCA-N-008 | Yi-Gill-Bu arXiv 2610.40694 (Astra A5) | Our notes (no hit; only X_glm 'not checked'); arXiv abs page via Parallel web_fetch | 2026-11-30 | Found: 'Four runners that are barely lonely', submitted 28 Oct 2026; classifies primitive quadruples with ML < 1/4. | Citation verified; theorem unrefereed. |
| T15.21 | XG1-N-006 | Yi-Gill \| 2610.40694 \| lonely runner | same corpus | 2026-11-30 | 0 hits | Astra's sparse-difference results are new to us |
| T15.21 | XG2-N-003 | Kravitz, lonely runner, Yi-Gill-Bu, 2610.40694 | our notes (grep) | 2026-11-30 | no hits | Astra's gamma_3(3) and gamma_3(4) uniqueness inputs are unread by us. |
| T15.22 | XCA-N-010 | Lonely Runner / Kravitz in our dossier | Notes 01-24, C1, C2, V_* ledgers, 90, 91 (grep, case-insensitive) | 2026-11-30 | No hits. | Blindspot: Astra's portal is new to our dossier (XCA-G-084). |
| T15.23 | XG1-N-001 | R(3,k) | our notes 00-24, C1, C2, 90, 91 and all V_*.md ledgers (regex) | 2026-11-30 | 0 hits | no dossier evidence for B035; settled by a primary check (arXiv:2510.19718) |
| T15.24 | XG1-N-002 | distinct distances \| Guth-Katz | same corpus | 2026-11-30 | 0 hits | B037/B037R stay unverifiable for us |
| T15.25 | XG1-N-003 | Pollard 1974 \| popular sums | same corpus | 2026-11-30 | 0 hits | S30 checked via Crossref instead |
| T15.26 | XG1-N-005 | Wang-Zahl \| 2502.17655 | same corpus | 2026-11-30 | 0 hits | B040 settled by a primary check |
| T15.27 | XG1-N-007 | 2510.19718 \| Hefty | same corpus | 2026-11-30 | 0 hits | R(3,k) lower constant 1/2 was new to us |
| T15.27 | XG2-N-001 | R(3,k), Shearer, Hefty-Horn-King-Pfender, 2510.19718 | our notes 00-24, 90-91, C1-C2, V_* (grep) | 2026-11-30 | no hits outside the X_glm inventory | The R(3,k) correction rests on XG2-PS8 only. |

### T16 · Cross-model provenance and this dossier's own coverage (21 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T16.1 | BG-N-015 | Prior art for 12's 'novel as far as I can tell' ideas (I-01, I-04 to I-09, I-11 to I-14, I-16, I-21 to I-23, I-26, I-27, I-37, I-44, I-45, I-47) | Short web searches by researcher 12 (about 30 tool calls in total) | 2026-11-29 | No prior art found by 12. | Overturned for I-07 (Hunter's Jan 2024 barrier; note 24); the rest are unverified, and the diagonal model may be folklore. |
| T16.2 | SY-N-006 | A recorded human (non-AI) check of any dossier-derived theorem | All reconciled registers and digests | 2026-11-30 | None; every cluster states that no specialist (pass P10) has reviewed anything | Every derived theorem is unreviewed |
| T16.3 | XCA-N-012 | seats/astra-report.md (Astra charter deliverable) | seats/ listing | 2026-11-30 | Not present. | Gap recorded (XCA-G-078). |
| T16.3 | XG2-N-005 | seats/astra-report.md, seats/fable-report.md, seats/glm-report.md | seats/ directory listing (2026-11-30 03:25 PT) | 2026-11-30 | absent; only grok-, neon- and opus-report.md exist | Mandated reports missing. |
| T16.4 | XG1-N-010 | note 27 (cited by resolution C16) | research_notes folder listing | 2026-11-30 (~03:20 PT) | not present | C16's independent check could not be read; B052 adopted provisionally [M2: Superseded: note 27 has been on disk since 2026-11-30 04:40 PT.] |
| T16.5 | XG1-N-018 | corrections of E2, E3, E5, E12, E14 in current GLM files | ATLAS.md, CROSS_MODEL.md, MYTHS.md, PROGRAMS.md (grep) | 2026-11-30 | none: all five statements still present | the errors remain open on the GLM side |
| T16.6 | XG1-N-019 | correction of the Hunter staircase attribution (E8) | BOUND_ZOO.csv, SOURCES.md (current) | 2026-11-30 | none: B015 and S16 unchanged, no correction row | E8 stays open as an issue (downgraded after V_k4plus V19) |
| T16.7 | XG2-N-006 | GR23 | FINDINGS.tsv (257 rows, read 03:26:30 PT) | 2026-11-30 | absent | Explained by MERGE_LOG (duplicate of D01, not appended). |
| T16.8 | XG2-N-010 | definition of the functor, category or coalgebra | DEDUPE.md, SELF_MODEL.md (full read) | 2026-11-30 | none defined | Category language is decorative. |
| T16.9 | XG2-N-013 | lens-specific key_findings in ZONES.csv | ZONES.csv (80 rows, parsed) | 2026-11-30 | none: 1 distinct string per zone | 80 lenses are 20 entries. |
| T16.10 | XG2-N-018 | prompt hashes | seats/PROVENANCE.md | 2026-11-30 | placeholders only | Provenance gap. |
| T16.11 | XMC-N-007 | JPPS arXiv:2610.10433 in our dossier | grep of notes 00-24, 90, 91, C1, C2 and the V_* ledgers | 2026-11-30 | No mention. | Dossier gap; adopted after a primary read (XMC-C-088). |
| T16.12 | XMC-N-008 | Roth-escape framing or cyclic Roth-function comparison in our dossier | grep of notes and ledgers | 2026-11-30 | No mention; the closest items are C2 Lemma 2 and Codex's step-13 repair. | New-to-us framing (XMC-C-379). |
| T16.13 | XMC-N-009 | The mis-title 'Quasipolynomial bounds on the inverse' in other lanes' files | git log -S and git grep at 25c8b6b and HEAD (read-only) | 2026-11-30 | Only mcode-lab files contain it. | F3 is a misattributed self-error. |
| T16.14 | XMC-N-011 | Artefacts named by MCode but absent from mcode-lab (rk_tables.json, roth_escape.json, mcode_roth_escape.py, mcode_results.py) | listing of mcode-lab | 2026-11-30 | Absent. | Those claims cannot be reproduced from this corpus. |
| T16.15 | XMC-N-012 | Second-repository items (COMB-039 crosswalk, guard test, 118 tests, deb2ae8, review issue, timestamps) | not searched | 2026-11-30 | Deliberately not accessed: the request would carry the account handle to an external service. | They stay unverifiable; a user task. |
| T16.16 | XNE-N-021 | Cargo.toml or build recipe for Neon's Rust | file listing of neon4-dossier | 2026-11-30 | none | reproducibility gap |
| T16.17 | XOO-N-009 | LeanAPAP toolchain in our notes | our notes and ledgers | 2026-11-30 | 0 hits | Checked live: leanprover/lean4:v4.37.0-rc1 at b401f6e. |
| T16.18 | XOO-N-010 | arXiv licence of 2603.27045 and 1605.03172 in our notes | our notes and ledgers | 2026-11-30 | 0 hits | Checked live (XOO-P10): non-exclusive distribution licence. |
| T16.19 | XOO-N-014 | Trusted-build results in DOSSIER_ROUND3.md §7 | opus-dossier/DOSSIER_ROUND3.md (state 00:47:51 PT) | 2026-11-30 | Placeholders only (TRUSTED_BUILD_PLACEHOLDER, APAP_PLACEHOLDER) | No openai/math or LeanAPAP ff axiom output exists in the corpus. |
| T16.20 | XOO-N-018 | 'G77' or 'AINTLIB' in our notes | our notes and ledgers | 2026-11-30 | 0 hits | New gap; not checked against the dependency tree. |

### T17 · Other searches (2 rows)

| Group | IDs | Query or target | Where searched | Date (PT) | Result | Implication |
|---|---|---|---|---|---|---|
| T17.1 | SY-N-004 | Cross-file collisions of dedup_keys among claim rows | reconciled/*_claims.csv (own census) | 2026-11-30 | 13 of 1829 distinct keys occur in two or more files | Key-level deduplication cannot find cross-cluster duplicates; normalisation is needed (SY-G-002) |
| T17.2 | SY-N-005 | A quantitative model of the AI-ecosystem game around #142 | All reconciled digests and XM memos; notes 08b, 90, 91 | 2026-11-30 | None beyond 08b s4.6 (a qualitative coordination game), 91 s5's incentive notes and a one-line weird angle in the formal-ai digest | 97 (f.1) is the first formal model of it in the dossier |

## 4. Sources never searched, only partly searched, or blocked

Compiled by M2 from the gap rows and null rows named in the evidence column. These are the places where a null result above says least.

| Source | Status | Evidence (row IDs) | Why it matters |
|---|---|---|---|
| MathSciNet | never (no access in any session) | ML-G-034, IL-G-011, IU-G-014 (merged); UP-G-078 | 00 §(a) (DC-15) asks for it; every novelty verdict is 'to our knowledge' only. |
| Google Scholar, including 'cited by' lists | never (no access) | IU-G-014, IL-G-011 (merged) | Citation graphs were taken from Semantic Scholar and OpenAlex only. |
| zbMATH Open | partly: title and ci: queries worked; multi-word, ab: and AND queries failed | IU-N-014, IU-N-015, IU-N-016, IU-N-017, KR-N-011; UP-G-078 | Abstract-level zbMATH coverage of the novelty checks is missing. |
| Chinese-language literature and forums (CNKI, Zhihu) | never | KR-G-024, UP-G-077 (merged); FA-G-074 | Chinese models are in the user's ensemble; independent work there would be invisible. |
| Russian-language and Soviet-era literature (eLibrary.ru; Yudin 1974 original) | never; Yudin is known only second-hand | KR-G-024, UP-G-077 (merged); KR-N-023 | Old upper bounds and remarks may be misattributed. |
| Japanese-language literature | never | UP-G-077 (merged); FA-G-074 | As above. |
| Hungarian sources (Mat. Lapok surveys) | never | KR-G-024 (merged) | Possible early statements of the ratio remark. |
| Lean Zulip archive | never | UP-G-077 (merged); FA-N-020 | Formal discussion of OpenAI family 159 and of FC #142 would be there. |
| Mathstodon | never directly (one post seen through Reddit) | UP-G-077 (merged); BG-G-029; FA-N-020 | Expert remarks on 2026 claims may be there. |
| Licensed copies of Er97c (pp. 50-52) and Va99 (§1.27) | never (only an unofficial scan and an image-only scan) | KR-G-050, SC-G-077, FA-G-090, ML-G-040 (merged); BG-G-109 | Erdos's own wording of the $500/$1000 offers and of r_k. |
| Originals known only second-hand: Behrend 1946 and Salem-Spencer 1942 (PNAS), Behrend 1938, Salem-Spencer 1952, Moser 1953, Rankin 1961, Erdos-Turan 1936 | never opened | LO-G-001; KR-G-062; KR-G-023; LO-G-048; ML-G-045, SC-G-083, LO-G-004 (merged) | Historical statements and constants rest on quotations. |
| Non-arXiv preprint venues: viXra and ai.viXra, HAL, OSF, SSRN, Preprints.org, ResearchGate, ScienceOpen | never | UP-G-077 (merged); FINDINGS X13 (imported) | AI-generated claims increasingly appear there (cf. Zenodo, Project Diderot). |
| Duke Mathematical Journal / Project Euclid advance-publication list | never accessed | BG-G-139, KR-G-006, UP-G-079 (merged) | Decides whether EHPS is refereed. |
| Retraction Watch (Crossref) check of every cited reference | partly: note 04's DOIs only | KR-N-031 | 00 §(a) asks for a scripted check of all references. |
| erdosproblems.com live pages (/142, /3, forum, FAQ, /latex, /history) | not fetched in workflow 2 (robots.txt disallows AI crawlers); earlier fetches used workarounds | FV-N-008, XCA-N-013, XG1-N-015; FA-G-060, KR-G-072 (merged); FV-G-010, ML-G-028 (merged) | All site facts rest on fetches recorded on 2026-11-16 to 2026-11-29; a human fetch is needed. |
| AI trackers: LLM-hunter, agentic-erdos, Somani; Bolton Bailey's AI-review tracker (#8013); the Palomar registry | never read | FA-G-064; FA-N-044; the 90 §7 row added by M2 | AI claims about #142 could be logged there. |
| Conference abstracts, talk slides and interviews | partly (one search, queries not logged) | BG-N-002; KR-G-024 (merged) | Expert credences on r_3's exponent. |
| Books: Bingham-Goldie-Teugels 'Regular Variation' (beyond the table of contents); Beck 'Combinatorial Games' | not read | IU-N-006; BG-G-012 | Regular-variation tools; positional games. |
| Paywalled or blocked pages: Wiley/JLMS (Pollard 1974); AMS PDF of Galambos-Seneta 1973 | blocked (HTTP 403) | XG1-N-013; ML-N-022 | Two secondary quotations stand in for the primaries. |
| The mcode lane's second public repository; the user's earlier atlas status file | deliberately not accessed: the requests would carry the user's account name | XMC-N-012; XCA-N-014 | Privacy rule of this workflow. |
| Full texts of citing papers (citation lists were read at abstract level) | partly | LO-N-001; IL-N-027 to IL-N-030 | A hidden improvement inside a citing paper is not excluded. |

## 5. Where the searches were made

Counts of input rows whose 'where searched' field mentions each source family (a row can count in several).

| Source family | Rows |
|---|---|
| arXiv (API, listings, abstract and HTML pages) | 83 |
| alphaXiv | 24 |
| Semantic Scholar | 9 |
| OpenAlex | 8 |
| Crossref | 9 |
| OEIS | 22 |
| GitHub (API, code search, raw files) | 28 |
| Zenodo | 7 |
| zbMATH Open | 7 |
| MathOverflow | 1 |
| General web search (WebSearch, Tavily, Parallel, Exa, unnamed) | 110 |
| Author pages and journal sites | 8 |
| erdosproblems.com or its caches; teorth database | 12 |
| This project's files (our notes, other models' folders) | 54 |
| Local exhaustive computation | 16 |

## 6. Holes in this register

- **Unlogged searches.** Many rows from notes 01-14 record a search whose query, tool and date were not logged; their nulls are weak.
- **Single-model searchers.** Every search here was run by a claude-opus-5-5 session; no human and no other model family repeated them.
- **Tool failures shaped coverage.** Firecrawl was out of credits on 2026-11-29 and 2026-11-30; arXiv, Semantic Scholar and Parallel rate-limited some calls; zbMATH multi-word queries failed; no PDF library was installed. The T01 rows list the recorded failures; unrecorded ones are unknown.
- **Topic assignment is keyword-based** and can misplace a row; the IDs are complete either way.
- **Positive by-products.** A few rows are not strict nulls (for example BG-N-024, XCA-N-003 to XCA-N-009): the cluster recorded a search that found the target. They are kept because the cluster filed them here.
- **Sources never searched** (§4) are the largest hole: MathSciNet, Google Scholar, non-English and Soviet-era literature, Lean Zulip, Mathstodon and licensed copies of Er97c and Va99.



## 7. Addendum 2026-12-01 (Lane E audit, appended)

Searches by the Lane E audit session (claude-opus-5-5). Times are UTC on 2026-12-01.

| ID | Looked for | Where | Result | What follows |
|---|---|---|---|---|
| LE-N-001 | Any mention of 555tery, `250/73` or the quandle-orbit construction | Full text of arXiv:2611.40206v1 (Elsholtz–Roth), extracted via alphaXiv | No hits; the references begin with Behrend 1946 and the stated previous constant is EHPS | The paper's comparison omits 555tery; see 94 E142-G-1767 and 95 E142-X-570 |
| LE-N-002 | The arXiv abstract pages of 2611.40206 and 2611.39808 | Direct HTTPS to arxiv.org from the build container | Proxy refused the tunnel (HTTP 403) | Tool failure, not absence; the alphaXiv copy was read instead |
| LE-N-003 | The same abstract page | Firecrawl scrape | Not run: the account had no credits | Tool failure, not absence |
