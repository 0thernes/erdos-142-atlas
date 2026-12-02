# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Generates X2_astra.md from reconciled/tools/logs/D2AS_facts.json and the five D2AS_*.csv files.
# Usage: py -3.12 D2AS_note.py <reconciled_dir> <out_md> <time_pt>
import csv, json, sys, pathlib, collections
csv.field_size_limit(10**9)
REC = pathlib.Path(sys.argv[1]); OUT = pathlib.Path(sys.argv[2]); TIME = sys.argv[3]
F = json.loads((REC / "tools" / "logs" / "D2AS_facts.json").read_text())
def rows(n):
    with open(REC / n, encoding="utf-8", newline="") as f: return list(csv.DictReader(f))
M, G, X, N, I = rows("D2AS_map.csv"), rows("D2AS_gaps.csv"), rows("D2AS_conflicts.csv"), rows("D2AS_nulls.csv"), rows("D2AS_imp.csv")
verd = collections.Counter(r["our_verdict"] for r in M)
gcls = collections.Counter(r["class"] for r in G)
v = F["verifier"]; sp = F["strict_prefix"]; mg = F["milp"]
def vr(d, p, q): return v["%d:%d/%d" % (d, p, q)]
H5 = mg.get("H5 k=4")
h5txt = ("HiGHS reached objective %s with dual bound %s at its time limit (status %s)" % (H5["obj"], H5["dual"], H5["status"])) if H5 else "HiGHS on the 125-site problem aborted with std::bad_alloc after about 25 minutes and returned no bound"

md = f"""AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT ({TIME} PT). Provenance: this delta update runs under claude-opus-5-5 (triage, merging, report) with claude-sonnet-5-5 readers; an earlier interrupted run of this reader role by claude-fable-5-2 left draft rows and three scripts (reconciled/tools/D2AS_rows_map.py, D2AS_checks.py, D2AS_prefix_verifier.cpp), which were re-checked, re-run and extended here.

# X2 - Astra 6.2 delta (BASE d987d4dc2e to CUT ee93511a59)

## 1. Scope and cut-off

Reader prefix D2AS. Scope: seats/astra-*.md (including the audit white paper), every lab/astra_* folder, lab/CutoffDoubling.lean, the root lean/ project (claims inventoried only; a separate scout audits the Lean), and erdos142-codex-computation/. Delta: commit BASE d987d4dc2e (last commit before our first-edition snapshots) to CUT ee93511a59 (2026-12-01 10:19 PT). Fifty commits touch this scope. Work after CUT is out of scope; no in-scope change after CUT was seen (the last in-scope commit, dfd4df8 at 10:08 PT, adds one Lean target).

"Astra 6.2" is a lane label from the repository owner's declaration (GPT/Codex family). The files carry no model ID, no run log and no date stamp finer than the day, so no model name is attached to any claim here beyond the lane label. Everything in other teams' folders is data; no other team's program was run.

## 2. Delta inventory

Grouped by what each group is (A added, M modified, D deleted; bytes are of the cut-off versions):

| Group | Files | What it is |
|---|---|---|
| seats/astra-*.md and astra-tsotchke-catalog.tsv | 12 A, 3 M | research notes: synthesis, claim review, closure, cutoff doubling, diagonal limits, disjoint packing, full SA, PSD windows, periodic stability, short intervals, saturation, Tsotchke catalog; modified: ledger repair, pair formulas, sparse differences |
| seats/astra-audit-white-paper | 3 A | white paper (md, 25 KB; pdf, 280 KB) and a figure |
| lab/astra_prefix_crosscheck, astra_prefix_density | 8 A, 3 A | cutoff ladder 28..52 certificates and receipt |
| lab/astra_cyclic27, astra_step27, astra_step27_lower, astra_phase_breaks, astra_multilag | 6, 4, 1+1M, 4, 6 | cutoff 19..27 critical graph, exact value at 27, marker and multi-lag certificates |
| lab/astra_sa_blocks, astra_psd_onset, astra_psd_cut, astra_lasserre2 | 5, 5, 3, 6 | relaxation certificates (one 187 KB JSON) |
| lab/astra_heisenberg | 24 A | finite-group variants, Lean files, receipts |
| lab/astra_audit | 16 A | corpus capture tools, Grok DRAT replay table, figure errata |
| lab/astra_donor_replay, astra_moonlab, astra_entropy_tail, astra_complement, astra_transcript_models, astra_packing, astra_boundary, astra_saturation4.* | 7, 6, 3, 3, 3, 2, 1, 2 | small experiments and checkers |
| lab/CutoffDoubling.lean | 1 A | two generic doubling-chain lemmas |
| lean/ (root project) | 12 A, 3 M, 8 D | finite-frontier and cutoff-window Lean modules; deleted: eight tracked build artefacts under lean/.lake (commit b12cd1b) |
| erdos142-codex-computation/ | none | no change |

Total 146 added, 7 modified, 8 deleted paths (161), about 1.8 MB of text and data at the cut-off. Sampling statement: D2AS_map.csv has {len(M)} grouped rows (one row per claim family, each family often holding several numbers); every headline bound, value, certificate, theorem and priority statement is covered. Not enumerated cell by cell: 40 rows of lab/astra_complement/census.tsv (all recomputed), 3,136 cells of astra_donor_replay/seams.csv (aggregates recomputed), 312 rows of astra_audit/trace-replay.tsv (summed only), the 15 SA certificates, the Lasserre and PSD certificates.

## 3. What the delta contains in one paragraph

Mostly bounded-difference work (a variant of #142): exact densities beta_3(D) for D = 27..51, a bracket for 52..64, the classification of maximizing periodic words at D = 19..26 and 27, finite stability inequalities, and relaxation (Sherali-Adams, PSD, Lasserre) values for 3-term progressions; plus finite-group four-term maxima, short-interval exact values, a disjoint-packing theorem, iterated-limit notes, audits of other lanes, and Lean statements. None of it gives an asymptotic formula for r_k(N); the report's bottom line (open) does not change. The strongest items change our frontier tables for the bounded-difference variant, not the #142 frontier.

## 4. Advances table

Importance 1-5 (5 would change our report's frontier tables or bottom line, or corrects or completes something in our dossier). "Check" is a cheap independent test; items marked "done" were run today with our own code (reconciled/tools/).

| ID | Statement (variant named) | Where | Evidence given | Novelty claimed | Our check | Imp. |
|---|---|---|---|---|---|---|
| A1 | beta_3([27]) = 2/7 and 7 f_27(n) <= 2n + 30 for every n (bounded differences, k = 3, steps 1..27); 30 is the least constant; exactly two maximizing periodic orbits, both period 28, affinely equivalent (x -> 23x mod 28) | lab/astra_cyclic27/README.md | strict-prefix enumeration (two programs, 79,685 words), orbit closure graph | no ("priority unverified") | done: jump-history verifier status UPPER, largest label {vr(27,2,7)['label']} ({vr(27,2,7)['states']} histories); strict-prefix recount {sp['words']} words, maximum weight {sp['max_weight']}, all 64 level counts equal; Z/28 has 56 free 8-sets = 2 rotation classes; none in Z/35, Z/42, Z/49 | 5 |
| A2 | beta_3(D) = 8/29 at 28, 10/37 for 29..36, 10/39 for 37..38, 3/13 for 39..51 with sharp constants (surplus 136, 182, 214, 85) | lab/astra_prefix_density, astra_prefix_crosscheck | positive-prefix certificates with two programs; periodic lower words | no (priority unverified) | done: UPPER with labels {vr(28,8,29)['label']}, {vr(29,10,37)['label']}, {vr(37,10,39)['label']}, {vr(39,3,13)['label']} and the receipt's state counts at D = 28, 29, 36, 37, 38, 39; lower words legal through the stated step and failing at the next | 4 |
| A3 | 14/65 <= beta_3(D) <= 11/48 for 52 <= D <= 64; the 3/13 plateau ends exactly at 51 (upper bound is Neon's, replayed by the seat) | cutoff52-lower.md | period-65 word; 48 f_52(n) <= 11n + 317 | no | done: D = 52 (11,48) UPPER, {vr(52,11,48)['states']} histories, label {vr(52,11,48)['label']}; period-65 word legal through 64 | 4 |
| A4 | At cutoffs 19..26 there are exactly 81 maximizing periodic orbits (2,187 two-of-three-lifts sets), the maximizing invariant measures are their simplex, an aperiodic maximizer can stay at density >= 7/27 from every periodic maximizer, and q positive-slack edges force at most 1516q + 1515 edges off the cycles | astra_step27, seats/astra-periodic-stability.md | equality-graph replay (14,273,328 states) | no | partly: exhaustive search in Z/27 gives 2,187 free 8-sets in 81 rotation classes and P, Q fully free with |P xor Q| = 14; the graph-side exhaustiveness and the 1516q bound not replayed | 3 |
| A5 | Step sets [19]+{27}: density <= 16/55; [19]+{21,27}: <= 25/86 and <= 384/1321; scalar run-count relaxation has exactly three optima 8/27, 16/55, 25/86 | astra_phase_breaks, astra_multilag | integer potentials on all 19,925,242 edges | no | partly: orbit mixtures and multipliers (1/344, 7/344) recomputed; potentials not replayed; now superseded for the full cutoff by A1 | 2 |
| A6 | Full one-round Sherali-Adams lift of the 3-AP LP: F(N) = 4N/7 for N = 7, 9 and all N >= 11; F(8) = 60/13, F(10) = 166/29 (relaxation of r_3, not r_3) | seats/astra-full-sa.md, astra_sa_blocks | 15 rational dual certificates, restriction lemma | no (cites Dash, Burer-Vandenbussche) | done: own LP reproduces all {F['full_lift_lp']['n_checked']} values N = 0..30 to 1e-7; Burer-Vandenbussche table read (34.2857 and 40.0000 at n = 60, 70) | 2 |
| A7 | PSD first lift: (N+1)/2 <= G(N) <= (N+L-1)(L+1)/(2L), limiting density 1/2; first strict gap with F at N = 15 (G(15) <= 17/2 < 60/7); order-two Boolean moment bound below N/2 from N = 17, limit <= 0.403162 | astra-psd-windows, astra_psd_onset, astra_psd_cut, astra_lasserre2 | window proof; rational Gram certificates | no | partly: window algebra re-derived; certificates not replayed | 2 |
| A8 | Four-term maxima of 64-site groups: H_4 32, (Z/4)^3 36, (Z/8)^2 28; five-term H_4 48; H_5 (125 sites) in [42,44]; odd-modulus straightening H_m = affine lines | astra_heisenberg | C++ exhaustion, Lean for straightening and five-term | no | done: own MILP optima {mg['H4 k=4']['obj']}, {mg['Z4^3 k=4']['obj']}, {mg['Z8^2 k=4']['obj']}, {mg['H4 k=5']['obj']} (gap 0); H_5: {h5txt}. Solver results, not certificates | 2 |
| A9 | Exact r_k(N) and numbers of maximizers for N <= 2k (corrects an earlier GA12/GA18 reading; r_4(7) = 5) | seats/astra-short-intervals.md | proof and checker k <= 50 | no | done: 66 (k,N) pairs for k = 3..8 recomputed | 2 |
| A10 | Cutoff doubling: Q(D) = beta(2D)/beta(D); 25 exact ratios, Q = 81/104 at D = 20..25, 189/260 <= Q(26) <= 99/128; slow variation of beta_k equivalent to Q -> 1; loss count M = O(sqrt H) for triples | seats/astra-cutoff-doubling.md, lab/CutoffDoubling.lean | rational arithmetic, short proofs | no | done: arithmetic and ladder consistency; proofs re-derived | 3 |
| A11 | Disjoint packing: for fixed k, m, P_{{k,m}}(N)/r_k(N) -> m | seats/astra-disjoint-packing.md | proof, 3,667 finite checks | no (priority unverified) | proof re-derived | 2 |
| A12 | Iterated limits of r_k(N)/N differ; a schedule k(N) = o(log N) has every value in [0,1] as a limit point (growing-k regime) | seats/astra-diagonal-limits.md | proofs; Brown-Freedman cited as prior art | no | proofs read | 2 |
| A13 | Roth escape completed: max over p >= 13 of c(p)/p = 6/19 < 56/177 = beta_3(12) | seats/astra-claim-review.md MC4 | short proof | no | done: c(13) = 4 and the convention pairs recomputed | 3 |
| A14 | Audit results on other lanes: MCode's finite-maximum density definition is trivial; Neon's LP omitted outside multipliers (14/3 against 4 at N = 7); the other Opus lane's potential h_D19 passes an all-edge replay (our note 27 asked for one); all 312 Grok DRAT traces regenerated and accepted | seats/astra-claim-review.md, astra-closure.md | proofs, replays | no | partly: seven-point identity re-verified; DRAT replay unrepeatable (private archive) | 3 |
| A15 | Complement-triple census (N <= 40), golden-ratio model census, entropy tail, saturation k = 4 to N = 20, two-site readout at N = 7 | astra_complement, astra_transcript_models, astra_entropy_tail, astra_saturation4, astra_moonlab | scripts and tables | no | done: complement census all {F['complement']['rows']} rows equal; saturation census all 20 rows equal | 1 |

## 5. Claim highlights

1. Cutoff 27 is no longer open. Our register rows E142-G-1011, E142-G-1312, E142-G-1318, E142-G-1327 and the moving-target conflict E142-X-536 (interval [2/7, 25/86]) are resolved by the exact value, which we reproduced with a separately written verifier and a separate enumeration. Negative controls behave as they should: (p,q) = (2,7) at D = 26 and (5,18) at D = 27 yield no certificate (table overflow).
2. The ladder 28..51 and the bracket 52..64 are consistent with OEIS A003002 through the padding and window sandwich (our D2AS_checks.py, ladder_consistent_with_A003002, no violation up to cutoff 64). A3's upper end 11/48 is Neon's certificate; we replayed it.
3. The seat's repair of its own earlier statement is good practice: ADBL1/ABDY1/ADL1 are labelled error or gap, dated and fixed in place.
4. The Burer-Vandenbussche numbers the team cites are right (primary table read). Our first attempt, an LLM page extractor, returned a different column (34.6688 and 40.7446, the augmented Lagrangian values); we kept that as a null/caution row.
5. arXiv:2401.06283 (Csajbok and Nagy) exists, but its abstract concerns vector spaces and cyclic groups; the attribution of the interval saturation theorem to it is not established.

## 6. Status changes against our registers

| Register row | Our status | Effect of the delta |
|---|---|---|
| E142-G-1011 (exact beta_3 at 27 open) | open | fixed: exact value 2/7 reproduced |
| E142-G-1312, E142-G-1318 (27 intervals 517/1746, 25/86) | open | superseded by the exact value |
| E142-G-1327, E142-G-0374 (interval superseded in C16) | open | confirmed and closed by the exact value |
| E142-X-536 (moving target, beta_3 at 27) | moving-target | resolved: 2/7 |
| E142-G-1192 (right end of plateau unsettled) | open | fixed: the 8/27 plateau 19..26 ends at 26 |
| E142-G-1667 (D = 19 optima not all classified) | open | partly: 81 orbits; free-set count reproduced; graph exhaustiveness not replayed |
| E142-G-1682, E142-G-1635 (uniqueness covers periodic optimizers only; orbit switching) | open | partly addressed: invariant-measure classification, aperiodic maximizer, stability inequality (derived; unreplayed core) |
| E142-G-1260 (beta_k(D) at large D unknown) | open | partly: exact to 51, bracket to 64 for k = 3 |
| E142-X-539 (Cantor against ternary at 19) | equivocation | unchanged; the white paper restates both pieces consistently |
| E142-G-0034 (period column holds denominators) | open | fixed: lab/out/beta3.csv shows periods 4, 10, 12 at D = 3, 9, 11 |
| E142-G-0742 (B044 rests on our checkpoint) | open | partly: a local replay through period 40 is added, the note still cites our file |
| E142-G-0365 (A2 relies on Raghavan v3 without status) | open | white paper section 5 states preprint status; seats/astra-sparse-differences.md unchanged: still open there |
| E142-G-0056, E142-X-216 (formal statement vacuous) | open | unchanged; wording of the F03 note changed, grammar unchanged |
| E142-G-0625 (four-term saturation beyond 20) | open | unchanged |
| E142-G-0678, E142-G-0679, E142-G-0680 (personal data, paths) | open | new instances in the delta (section 7) |
| E142-G-1272 (Astra results not replayed by us) | open | partly closed: ladder and finite checks replayed today; potentials and certificates not |
| E142-X-411 (author of lab/neon_plateau_replay) | open | unchanged: Astra files credit Neon for the graph and replay |

## 7. Errors, overclaims and defects found (all rows are in D2AS_gaps.csv and D2AS_imp.csv)

- Stale headline: the white paper (md and pdf) certifies [2/7, 384/1321] at cutoff 27 and calls a denser period an open test, but lab/astra_cyclic27 proves 2/7. Several other files (ledger-repair, sparse-differences A7-A9, step27, step27_lower, multilag, phase_breaks) have no forward pointer.
- The four-term cutoff-22 bracket in the synthesis is stale against 16/39 (not checked by us).
- Table column in lab/astra_prefix_density/README.md lists graph sizes (285,000 ... 4,350,322) that do not match the receipt or our verifier (45,380 ... 600,826) and does not name its state space.
- "Exactly 68 same-family joins are legal" counts 56 identity continuations; only 12 genuine seams (all A to A). Our recount reproduces every table cell.
- Privacy: the white paper prints the repository owner's full name and handle; the donor replay README prints a Windows profile path and tool paths.
- Broken link: white paper to grok-dossier/WHITE_PAPER.pdf (374 links checked, 1 missing).
- Naming: eight links hard-wire our dossier's current path and old model-branded name.
- Lean: README lists 4 of 13 default targets; axiom wording disagrees between README and file header; lean/Debug.lean is a stray scratch file; toolchains differ (4.35.0 core-only against 4.33.1 + Mathlib); conditional theorems (exact_of_upper) rest on an external certificate; the patched #142 statement is unchanged in substance.
- Correlated verification: all cutoff-19/27 certificates reuse one graph lineage; our verifier is independent only for the exact ladder.
- Unreproducible: the 312 DRAT proofs and the corpus catalogue are private; group-maximum upper bounds have no proof object (our MILP agrees but is not one).

## 8. The team's own open issues

Exact beta_3(52) and plateau classification beyond 19 and 27; stability for 27; limiting density of the order-two moment relaxation; exact G(N); H_5 optimum 42..44 and five-term 70..73; infinitely many log-concavity failures; whether sparse large losses of Q(D) are excluded; four-term saturation beyond 20; priority of every finite formula (stated "unverified" throughout; our two null searches found nothing).

## 9. Process and meta notes

- Evidence order followed: own recomputation first (reconciled/tools/), primary text second, the team's files last. Agreement between the team's two programs was not counted as confirmation.
- Checks run today (logs in reconciled/tools/logs): {F['checks']['n']} finite checks in D2AS_checks.py (all pass), the prefix verifier at D = 27, 28, 29, 36, 37, 38, 39, 52, strict-prefix recount, cyclic orbit count, full-lift LP, MILP group maxima, complement census, seam recount, link check.
- Lessons: an LLM table extractor returned the wrong column of a primary table; Firecrawl credits ran out mid-session (resets 15:26 PT); no SAT or OR-Tools in the environment, so group maxima are solver results.
- Counts: map {len(M)} rows (agree {verd['agree']}, partly {verd['partly']}, new-to-us {verd['new-to-us']}, unverifiable {verd['unverifiable']}, disagree {verd['disagree']}, error-in-model {verd['error-in-model']}); gaps {len(G)} rows; conflicts {len(X)}; null searches {len(N)}; improvement rows {len(I)}.
- Files: reconciled/D2AS_map.csv, D2AS_gaps.csv, D2AS_conflicts.csv, D2AS_nulls.csv, D2AS_imp.csv; tools and logs in reconciled/tools/.
"""
OUT.write_text(md, encoding="utf-8")
print(len(md.encode("utf-8")), "bytes")
