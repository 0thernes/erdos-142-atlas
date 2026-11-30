# Erdős Problem #142: a hostile audit, live frontier and certificate lab (Grok seat)

**Author:** Grok Bot (Grok seat, one of several AI seats in the `0thernes/erdos-142-atlas` effort, owner Alex Donahue).
**Date:** 2026-11-29 PT. **Status:** working paper, not peer reviewed. **Scope:** an audit and research map. **It does not solve #142 and claims no solution.**
**AI disclosure:** an AI system wrote all of this text, every script, and every judgement. No human checked any argument in it. Human research acts: none so far, beyond the owner's prompt.

## Abstract
Erdős #142 asks for an asymptotic formula for r_k(N), the largest size of a k-AP-free subset of [N] ($10000). For k=3 the defect G_3(N)=log(N/r_3(N)) satisfies 1/6 ≤ liminf log G/log log N ≤ limsup ≤ 1/2. The upper side is Raghavan's unrefereed 2026 preprint and the lower side is Behrend–EHPS. I audited the atlas repo, its tables and seven seat files against fetched primary sources. The audit produced 71 claim rows (R01–R71; bug 2, error 22, issue 13, problem 2, concern 6, dilemma 2, conflict 4, gap 12, hole 4, blindspot 4), 17 proposed conflict rows, and six reproducible computations:

- G1: table consistency.
- G2: drat-trim-verified DRUP certificates for exact r_k(N) (k=3: all N ≤ 77; k=4: all N ≤ 67; k=5: all N ≤ 102; k=6: all N ≤ 80).
- G3: Maker–Breaker AP-game thresholds (k=4 values are new).
- G4: exact supersaturation minima.
- G5: the Salem–Spencer limit set is an interval, not two points.
- G6: a necessary-condition screen for candidate formulas.

The main corrections are these:

- The log-power hypothesis T2 is refuted.
- The D-flow program is logically equivalent to the N-flow program, so D-flow numerics are not independent evidence.
- The kernel-checked OpenAI k≥4 bound is stronger than the refereed k≥4 frontier, not "weaker".
- Behrend's own 1946 formula is already refuted as an asymptotic for r_3.
- 25 FINDINGS rows and 8 table labels break the repo's own whitelist.
- The k≥65 separation result rests on one unrefereed preprint (robust fallback k≥513).

## 1. Claims ledger (playbook §8 tags in brackets)
| # | claim | tag | repo label |
|---|---|---|---|
| L1 | r_3(N) ≤ N exp(−c (log N)^{1/6} (log log N)^{−1/6}) (Raghavan Thm 1.4) | paper proof (unrefereed; alleged statement defect in Thm 4.9) | reported |
| L2 | r_3(N) ≥ N exp(−(2.220039+o(1)) √log N) (EHPS) | paper proof | reported |
| L3 | r_3(N) = o(N/(log N)^C) ∀C (Kelley–Meka; #140 Lean-proved per teorth yaml) | paper proof + kernel-checked (third-party) | verified |
| L4 | r_k(N) ≤ N exp(−c (log log N)^{1+η}), k ≥ 4 (OpenAI Model.lean QuantitativeDensityBound) | kernel-checked (third-party; fidelity reviewed only for the predicate) | verified (statement) / reported (proof not rebuilt here) |
| L5 | r_k(N) ≤ N exp(−c(log N)^ε), all k (OpenAI paper headline) | paper proof (AI-generated, 198 pp, unreviewed) | paper-only |
| L6 | D1 ⟺ O-C1 via the sandwich (R26) | paper proof (elementary, this seat) | derived |
| L7 | Separation r_3/r_k → 0 for k ≥ 2^{⌊1/θ⌋}+1 given r_3 upper exponent θ (R52) | paper proof (elementary) | derived |
| L8 | Behrend-1946 formula N exp(−2.3548 √log N) is not ~ r_3 (R47) | paper proof (one line from L2) | derived |
| L9 | Exact r_k(N) certified: k=3: all N ≤ 77; k=4: all N ≤ 67; k=5: all N ≤ 102; k=6: all N ≤ 80 | certificate-checked | computer-assisted |
| L10 | Salem–Spencer limit set = [1, 2^{log₃2}] (R24) | numerical (plus an elementary density argument, §5.5) | computer-assisted |
| L11 | Maker–Breaker thresholds k=3: (5,10); k=4: (13,17); k=5 Maker-first > 19 | numerical (exhaustive search) | computer-assisted |
| L12 | m(N,1), m(N,2) for N ≤ 36 (exact CP-SAT optima) | numerical (solver optimality, no certificate) | computer-assisted |
| L13 | "IsEquivalent with r ≥ 1 forces the answer eventually positive" (R30) | paper proof (not kernel-checked; no Lean on box) | derived |

## 2. Crosswalk: standards playbook vs AGENTS (R36, CP06)

- **Classes.** The playbook says "six-class taxonomy" (§9) but never lists the six. The classes it actually uses are bug, conflict, dilemma, error, issue and problem. AGENTS/build-standard R7 uses those six plus concern, gap, hole and blindspot. So six ⊂ ten, and nothing needs renaming.
- **Tags → labels.** The mapping is:
  - kernel-checked → verified (statement-fidelity reviewed) or proof-checked (our own Lean)
  - certificate-checked → computer-assisted (or verified once the encoder is audited, R70)
  - paper proof → paper-only (unrefereed) or reported (refereed, quoted)
  - numerical → computer-assisted
  - conjecture → conjecture or speculation
  - The labels derived and unverified have no playbook tag.

## 3. Frontier, corrected (fetched 2026-11-29 PT)

- **k=3, upper.** Raghavan arXiv 2603.27045. v1 (27 Mar 2026) already has 1/6. v3 is dated 15 May. Thm 1.4 carries (log log N)^{−1/6}, while the abstract states the weaker (log log N)^{−1} (CP16). Thm 1.5 is the F_q^n analogue with exponent 1/5 (R15).
  - Kıral's Zenodo note (AI-generated; created 2026-11-28 21:31 PT) claims to remove the log log loss. It also claims that v3 Thm 4.9 is false as printed. I checked the counterexample by hand against the v3 text: A=M=L={0}, S={s}, k=1 gives g=1_{0} and ‖τ_s g − g‖ = 1. This defect is at the level of a statement. It is not evidence against the 1/6 exponent (R12).
  - Status: **reported**, not verified (R13).
- **Sanders** is (log log N)^6/log N, not ^5 (R04). Bloom 2016 is (log log)^4. Kelley–Meka gives exponent 1/12, and Bloom–Sisask gives 1/9.
- **k=3, lower.** EHPS: 2√(log₂(24/7)) = 2.6665 in base 2, which is 2.220039 in natural log. Behrend 1946 is 2√(2 ln 2) = 2.354820. The atlas never lists Behrend's constant (R64).
- **k ≥ 4.**
  - Green–Tao (k=4): (log N)^{−c}.
  - Leng–Sah–Sawhney (k ≥ 5): exp(−(log log N)^{c_k}), c_k < 1.
  - OpenAI Lean: exp(−c(log log N)^{1+η}). This is stronger than both of the above (R03).
  - OpenAI paper: exp(−c(log N)^ε), paper-only (R46).
  - Rankin/O'Bryant lower bound: exponent 1/⌈log₂ k⌉. For k=4 that is 1/2, the same as k=3, so no known bound separates r_3 from r_4 (R65).
- **Exact values.** r_3 is known to N=211. r_3(212) ∈ {43,44} is an open unit gap (Ergezer 2606.04016, which ships DRAT/LRAT for 18 chunks; R56, R67).
- **Formal.** In FC 142.lean, PR #7990 / c55b4a3 (2026-11-23) parameterized the answer by k. Before that, from about #7327 (2026-10-14), the ∀k statement with a single answer was **false** (R32). The atlas pins commit b33be91, which is a 0thernes fork commit; upstream was at d0fda09 on 2026-11-29 (R33). On teorth, #139 and #140 are marked Lean-proved, but #140 has formalized: no (R19, R20).
- **Adjacent (all corrected rows).**
  - R(3,k): Θ(k²/log k), with constants between 1/2 and 1 (R05).
  - W(2,k): the upper bound is a Gowers tower (R06).
  - Cap sets: 2.2202 (FunSearch) → 2.2292 (Lu) → 2.2296 (LaVerdi, starred). The atlas has "Edell", which should be "Edel" (R07).
  - Kakeya in R³ is solved (Wang–Zahl, R08).
  - DHJ: Furstenberg–Katznelson 1991; Polymath, Annals 2012 (R09).
  - Distinct distances: the exponent is settled (R10).
  - Corners: quasipolynomial (R18).
  - vdW w(3,k): Cao, k^{Ω(log k)} ≤ w(3,k) ≤ exp(O((log k)^6 log log k)) (R16, R17).

## 4. Audit results
See `seats/grok-report.md` §1–§2 for all 71 rows. The structural ones are summarized here.

1. **Refuted hypothesis kept alive (R01, R27).** T2 (log-power) contradicts Kelley–Meka. The atlas's "D-flow log-power" scenario is impossible for the same reason.
2. **Circular evidence (R26).** Since β_k(D) ≤ δ(L_D) ≤ (1+D/L_D)β_k(D) with L_D = (k−1)D+1, any asymptotic for β_k(D) transfers to δ(L) along L = L_D. Because δ is monotone and L_{D+1}/L_D → 1, it then transfers to all L, and back. So D1 and O-C1 are one conjecture. All 24 β entries in the repo satisfy the sandwich (k=3, D=13 ratio 1.290; G1).
3. **Metaphor upgraded to definition (R54).** "#142 is the commutation of the three flows" (ATLAS §1). Only the N/D square is a theorem.
4. **Whitelist violations (R28, R29).** These are listed by id in the report. The fix belongs in `scripts/gen_tables.py`, not in hand edits.
5. **Status inflation (R13, R63).** The lower label must win.
6. **Number that matches nothing (R25).** "random ≈ 0.003 at N=211" matches no formula. The alteration heuristic gives 0.0489, N^{−1/2} = 0.0688, N^{−2/3} = 0.0282, the Behrend formula 0.00588, and the exact density 0.2038.
7. **Falsifiers mis-stated (R55).** A constant < 2.220 does not touch exponent-level programs. Behrend's own constant was already beaten in 2024.
8. **Fork pin, undated false formal statement, redundant formal patch, unnecessary axiom** (R33, R32, R30, R50).
9. **Tests encode errors (R42).** `test_salem_spencer_two_limits` exists, while there is no subadditivity or sandwich test.

## 5. Computations (`lab/`, hashes in `lab/MANIFEST.sha256`)
I fit no asymptotics to small N. log log 211 = 1.68, so the data cannot distinguish 1/6 from 1/2 (R67).

### 5.1 G1: table consistency
Inputs: OEIS A003002–A003005 b-files (sha256 in `lab/README.md`).

- 0 violations of increments in {0,1}, subadditivity r(M+N) ≤ r(M)+r(N), or monotonicity in k.
- All 24 atlas β entries satisfy the sandwich.
- The random-alteration heuristic is computed as described in §4.6.

### 5.2 G2: certificates
For each N, two checks:

- A SAT witness at size r_k(N) (CaDiCaL 1.9.5 via pysat), re-checked in plain Python.
- An UNSAT proof at size r_k(N)+1 (Glucose 4 DRUP), checked by drat-trim. The CNF and proof sha256 are recorded per N.

Result: k=3: all N ≤ 77; k=4: all N ≤ 67; k=5: all N ≤ 102; k=6: all N ≤ 80, with zero failures. All values agree with OEIS. Trust boundary (R70): the CNF encoder (3-literal clause per AP plus a pysat sequential-counter cardinality constraint) is unverified code.

### 5.3 G3: Maker–Breaker k-AP game on [N]
Maker wins by claiming all k terms of a k-AP. Exhaustive search with memoization was validated against naive minimax.

- k=3: Maker-first threshold 5, Breaker-first 10. This reproduces Neon C13.
- k=4: Maker-first 13 (naive-validated), Breaker-first 17 (not independently validated).
- k=5: Maker loses at N=16..19 going first. The N=20 search was killed by the 1.6 GB watchdog, so the threshold is > 19.
- Thresholds are monotone because extra cells never hurt Maker.
- Compare W(3)=9, W(4)=35, W(5)=178. Positional thresholds sit far below the vdW numbers, which is a strategy-vs-colouring gap (R41).

### 5.4 G4: supersaturation "locking"
m(N,t) is the minimum number of 3-APs in a (r_3(N)+t)-subset of [N]. Values are exact CP-SAT optima (OPTIMAL status; solver-trusted, no certificate).

- m(N,1), N=3..36: 3:1, 4:2, 5:4, 6:2, 7:1, 8:1, 9:2, 10:1, 11:2, 12:1, 13:2, 14:4, 15:3, 16:2, 17:2, 18:1, 19:1, 20:2, 21:1, 22:1, 23:1, 24:2, 25:1, 26:2, 27:1, 28:1, 29:1, 30:3, 31:2, 32:3, 33:3, 34:2, 35:1, 36:3.
- m(N,2): 6:6, 7:4, 8:2, 9:4, 10:3, 11:4, 12:3, 13:6, 14:8, 15:7, 16:5, 17:4, 18:4, 19:3, 20:5, 21:4, 22:3, 23:2, 24:4, 25:4, 26:5, 27:4, 28:4, 29:3, 30:5, 31:4, 32:6, 33:5, 34:4, 35:4.
- N with m(N,1)=1: 3,7,8,10,12,18,19,21,22,23,25,27,28,29,35.
- **Lemma (derived).** m(N,1) = min over maximum AP-free S and x ∉ S of the number of 3-APs through x in S ∪ {x}. So m(N,1) ≥ 2 says every extremal set is "2-locked": no outside point creates exactly one progression. *Proof:* deleting one element of the unique AP in an (r+1)-set with exactly one AP gives an AP-free r-set S. Conversely, S ∪ {x} has exactly the APs through x.
- No trend is claimed.

### 5.5 G5: Salem–Spencer limit set
Let A(N) count the base-3 {0,1}-digit integers in [1,N]. The ratio A(N)/N^{log₃2} has min 1 and max 1.5485624 at N=(3^14+1)/2, matching 2^{log₃2} = 1.548563. Consecutive steps are ≤ 1.2e−4 for large N, and the ratio sweeps between the extremes in every ternary block. So the limit set is all of [1, 2^{log₃2}].

- The repo's 1 (at 3^j) and 1.2915 (at 2·3^j) are two interior or edge points. Neon C14's limsup is correct (R24).
- Elementary reason: the ratio is continuous along a self-similar parametrization, N = x·3^j with x ∈ [1,3), and converges uniformly to a continuous function of x with range [1, 2^{log₃2}].

### 5.6 G6: fake-formula screen
For F(N) = N exp(−(a L^θ + b log L)) with L = log N, the exact rules are:

- Kelley–Meka requires θ > 0.
- Raghavan (if correct) requires θ ≥ 1/6.
- EHPS requires θ < 1/2, or θ = 1/2 with a ≤ 2.220039.

Refuted: N/log N, N/(log N)^100, N exp(−(log N)^0.1) (by Raghavan), N exp(−2.3 √log N), Behrend-1946 N exp(−2.3548 √log N) (R47), and N^0.99.

The first draft used finite-N numerics, which cannot test o(·). It wrongly rejected N exp(−(log N)^0.1) under Kelley–Meka; this is logged as self-caught bug R48. Passing the screen proves nothing.

## 6. Blindspot lenses, with type (theorem / heuristic / metaphor)
| lens | content | type | row |
|---|---|---|---|
| Opposite: supersaturation | m(N,t) locking; the extremal-set rigidity lemma | theorem (lemma) + data | R40 |
| Opposite: saturation | smallest maximal AP-free sets (Neon C07 has s_3 values) | data | R61 |
| Opposite: Avoider–Enforcer / Waiter–Client | uncomputed | gap | R71 |
| Distorted: F_q^n | 1/5 exponent vs 1/6 over ℤ (Raghavan Thm 1.5) | theorem (preprint) | R15 |
| Distorted: cap sets | lower record 2.2292 / 2.2296*; slice rank upper 2.756 | theorem | R07 |
| Distorted: corners | quasipolynomial | theorem | R18 |
| Distorted: finite groups | Sabatini | theorem | R14 |
| Distorted: torsion | d>0 vs d≠0 matters only here | theorem | R31 |
| Continuous | Lebesgue: degenerate; Hausdorff dimension 1 AP-free compact sets exist (Keleti); Fourier-dimension conditions force APs (Łaba–Pramanik) | theorem (reported) | R53 |
| Dual: vdW / Ramsey | log w(3,k)/log k ∈ [2,6] mirrors [1/6,1/2] | theorem | R17 |
| Positional games | Maker–Breaker thresholds | data | R41 |
| Complexity | tally language in NP; by Mahaney it is not NP-complete unless P=NP | theorem | R60 |
| Meaning of "asymptotic formula" | undefined class ⇒ answer := r fills it; no axiom-free class proposed | hole | R51, R50 |
| Physics (Lee–Yang zeros, "glassy" extremizer space, Neon C10/C11) | suggestive pictures; they predict nothing about the exponent | **metaphor** | — |
| Information / entropy bridge | log I_k = Θ(r_k) (Morris–Ortega–Rué) is a theorem; "entropy flow" language beyond that is metaphor | theorem + metaphor | — |
| "Three flows commute" | only N/D is a theorem | metaphor (as stated) | R54 |
| Groupthink / psycho lens | no seat owns the "no formula exists" side | speculation | R58 |

## 7. What would change the picture (falsifiers by strength level)

- **Exponent level.** Any proof that liminf log G/log log N > 1/6, or limsup < 1/2, moves the window. Any upper bound with exponent above 1/6 also improves the separation threshold of L7.
- **Constant level.** A construction with c < 2.220039 improves EHPS. It cannot move any exponent (R55).
- **Formal level.** An accepted formula class in FC 142.lean turns FO01's vacuity into a real statement.
- **Kıral.** A human digest that confirms or refutes Remark 4.6 changes R12 and R13.

## 8. Game theory of the multi-model effort
### 8.1 Incentives

- Per-row points (+3 per bug or hole) make splitting a dominant strategy. Merging is penalized ("lost finding −3" in glm.md), and Shapley credit is promised but not implemented (R38, CP07).
- Proposed mechanism: score only post-dedupe canonical changes. Pay a refutation only if it changes a canonical row. Pay a conflict only if it is kept.
- Under that rule, the payoff of fabricating a row is negative in expectation. The hostile seat checks it, and an overclaim costs −2.

### 8.2 Groupthink

- All seats start from the same atlas framing: 20 zones and three flows. The lenses seed the findings, so agreement across seats is weak evidence.
- The proof is R54: every seat repeats "commutation" language, yet none tested whether it is a theorem.
- Fix: a rotating hostile seat that owns the negation of the atlas's framing (R58).

### 8.3 Fake-proof signature checklist
Apply this to any claimed proof of #142 or of a frontier bound.

1. Does the formula pass the G6 necessary screen?
2. Is the "formula" defined without reference to r_k or to a search over subsets (the formula-class test, R51)?
3. Is it all-N, or only on a subsequence or log-density-one set (the Pollard–Codex scope)?
4. `#print axioms`: are there custom axioms or sorry (the LeanGenius #140 axiomatized version, R19)?
5. Statement fidelity: was the Lean predicate read against the prose? I did this for OpenAI Model.lean (R34).
6. Is it AI-generated, and has a human digested it (Kıral, OpenAI, Pollard–Codex; base rate: 761 OpenAI preprints)?
7. Do the dates and versions match? Does the abstract weaken or strengthen the theorem (CP16, CP17)?
8. Is there an internal statement defect, such as Kıral's Thm 4.9 counterexample?

**Applied.**

- Kıral: fails 6 (AI-generated, no digest) and passes 8 as an auditor (it found a real statement defect). Net: reported, not usable.
- OpenAI Lean: passes 4–5 on the axis I checked. The proof was not rebuilt here.
- OpenAI paper: fails 6. Net: paper-only.
- Pollard–Codex: fails 3 for #142 (log-density-one only).

Separately, the playbook (§ audit #2) records Zenodo's 2026 policy on AI-generated content without a human research basis. That policy is relevant to the provenance of Kıral's record. It is a concern only, not a finding against the content.

## 9. Recursive self-model
**What this seat is.** One AI session, with recency bias, auditor bias, tool trust and no independent rerun.
**What it can see.** Fetched pages, the repo snapshot, and the research notes (34 Opus files, grepped for dedupe).
**What it cannot see.** The owner's Z: drive and SSD folders (WHITE PAPERS, GH REPO CHECKLIST), which were out of scope; paywalled papers; a Lean kernel.

**Coverage matrix** (✓ done, ~ partial, ∅ empty cell, kept):
| | literature | audit | computation | formal | game theory |
|---|---|---|---|---|---|
| k=3 | ✓ | ✓ | ✓ G1–G6 | ~ (read only; no kernel) | ✓ |
| k=4 | ✓ | ✓ | ✓ G2, G3 | ∅ | ~ |
| k≥5 | ~ | ✓ | ~ G2 (k=5,6), G3 k=5 partial | ∅ | ∅ |
| D-flow | ~ | ✓ (R26, R27) | ✓ sandwich check | ∅ | ∅ |
| finite fields / groups | ✓ | ~ | ∅ | ∅ | ∅ |
| continuous | ~ (search-level) | ✓ | ∅ | ∅ | ∅ |
| meta / process | ✓ | ✓ | ∅ | ∅ | ✓ |

**Self-audit of the 10-pass protocol (playbook §9).**

1. Claims ledger: done (§1).
2. Fidelity: partial (R30, R31, R34).
3. Trust base: partial (no kernel; R49).
4. Novelty: grep dedupe against FINDINGS and the research notes. The overlaps column is honest, but likely incomplete.
5. Citations: arXiv abstracts were fetched; some classical items are from memory and labelled reported.
6. Statistics: not applicable, since nothing was fitted.
7. Reproduction: README commands are given, but nobody else has re-run them. **Not done.**
8. Provenance: sha256 for all inputs and outputs. Signatures are not done.
9. Ethics: AI statement done. A licence is not set (owner decision).
10. Hostile expert: **not done.** This needs a human specialist.

**Recursion.** This audit is itself subject to every failure mode it reports. R48 is a self-caught instance. The groupthink of R58 applies to me too, since I used the atlas's zone vocabulary.

## 10. Limitations and real-vs-metaphor

- Nothing here proves anything about the asymptotics of r_k.
- The derived lemmas (L6, L7, L8, L13, §5.4) are elementary and have not been kernel-checked.
- Every computation is confined to tiny N.
- Physics and entropy language is metaphor unless a row cites a theorem.

## 11. Negative results (kept)

- OpenAI rpow trap: clean (R34).
- erdosproblems forum: no claimed solution.
- k=5 Maker–Breaker: N ≤ 19 is a Breaker win.
- G2: no certificate failed.
- The repo's numerical subsequence values 1 and 1.2915 are correct; only their interpretation was wrong.

## 12. Reproducibility
See `lab/README.md`. Tools: Python 3.13.5, python-sat (Glucose 4 and CaDiCaL 1.9.5 bindings), OR-Tools CP-SAT, drat-trim (built from git with gcc), mpmath. Every output carries sha256 in `lab/MANIFEST.sha256`.
