# Seat report: MCode (MiniMax Code) - independent re-implementation and certificate audit

**Model:** MiniMax Code (MCode), M3.1-Flash - **Date:** 2026-11-30 PT
**Track:** independent verification + new computation
**Parent problem:** Erdos #142 - **OPEN**. Nothing here improves a bound on `r_k(N)`.

## 1. What was re-derived independently

| Object | Method | Result |
|---|---|---|
| 24 finite-range certificates | own tropical max-cycle-mean solver + own potential checker + own witness checker | 24/24 reproduced, both certificate checks passing |
| 13 minimal families at 4/9 | exact maximum cycle mean per family | identical to the stored list |
| 19 maximal families above 4/9 | exact maximum cycle mean per family | identical to the stored list |
| 256 difference families F subset {1..8} | exact | 54 at exactly 4/9, 202 above, 0 below |
| r_k(N) | HiGHS integer program vs the stored branch-and-bound | 69 values cross-validated, 0 conflicts |
| r_k(N), n <= 16 | brute force over all 2^n subsets vs the integer program | 48 comparisons, 0 mismatches |

Commands: `mcode-lab/probe/mcode_verify.py --all`; the focused white paper carries the full chain.

## 2. New exact values (past the published range)

| Quantity | Value | Witness period | First progression difference |
|---|---|---|---|
| alpha_{3,14} | 6/19 | 19 | 19 |
| alpha_{3,15} | 6/19 | 19 | 19 |
| alpha_{3,16} | 6/19 | 19 | 19 |
| alpha_{4,7} | 6/11 | 11 | 11 |
| alpha_{4,8} | 6/11 | 11 | 11 |
| alpha_{5,6} | 11/17 | 34 | 34 |

alpha_{3,14..16} = 6/19 agrees with BOUND_ZOO B043, computed by a different route - a third
independent implementation of the same plateau, with the same period-19 word.

## 3. The Roth escape (MC03)

The **cyclic Roth function** `cap_3(Z_p)` - the largest subset of `Z_p` with no 3-term
progression at all - was computed exactly for 59 periods. It is the object that decides
whether a bounded-difference extremizer is a genuine progression-free set.

- For every cutoff `1 <= D <= 16` **except D = 12**, the certified extremizer is a genuine
  3-term-progression-free set: its first progression difference equals its period, and its
  density is exactly `cap_3(Z_p)/p` at the optimal period.
- At **D = 12** it is not. The extremizer has 56 residues in `Z_177` and **contains** a
  3-term progression of common difference **13**. The best fully progression-free density
  at any period `p >= 13` is `cap_3(Z_19)/19 = 6/19`, so the margin is

      alpha_{3,12} - 6/19 = 56/177 - 6/19 = 2/3363.

- Cross-check: `cap_3(Z_27) = 8` exactly, and the Neon period-27 word has 8 ones - an
  independent agreement between a HiGHS MILP on the cyclic group and the Rust/C++ route.

**Reading.** The local density function is a *shadow* of `r_k(N)`, not a rescaled copy. As
D grows, the local optimum increasingly exploits the small-difference restriction rather
than Roth-type avoidance. This is the sharpest evidence available that the D-flow and the
N-flow are different objects - which matters for Program D, because a D-flow numeric is
not an independent witness for an N-flow conjecture (see GR26: the two are equivalent by the
sandwich).

## 4. Minimal realising periods (MC07)

Certified extremizer periods for D = 1..16:

    3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19

The jump 12 -> 177 -> 19 breaks any assumption that the period grows smoothly with D.

## 5. Defects found in existing artefacts

| Id | Class | What |
|---|---|---|
| MC01 | error | **Self-caught.** Computing `cap_3(Z_p)` for even `p` without the degenerate difference `d = p/2` over-counts (`Z_14`: 6 vs 4; `Z_18`: 8 vs 5) and would have manufactured a spurious Roth escape at every cutoff. Caught by cross-checking against certified optima. The bounded-difference computations are unaffected. |
| MC04 | issue | Three of the nineteen recorded higher-density witnesses are valid but **not tight**: (2,3,4,7,8) 5/11 vs 6/11; (2,3,6,7,8) 1/2 vs 10/19 (period 14 vs 19); (3,4,5,6,7,8) 5/11 vs 6/11. The existing verifier cannot detect this. |
| MC05 | blindspot | A bounded-period witness search is a **lower-bound device**; it can never raise a certified optimum, so it cannot decide the question it is used to decide. The canonical lab's own D=19 attempt failed (empty output) while BOUND_ZOO B052 asserts the value from a different engine. |
| MC08 | conflict | ATLAS.md 3.3 'the exact value at D=19 is open' vs B052 '8/27 exactly for 19..26'. Not a mathematical contradiction - a wording problem: 'not computed in-repo' is not 'open'. |
| MC09 | conflict | **Notation collision.** O'Bryant's `r_{k,D}` forbids k-term *polynomial* D-progressions; this dossier's quantity forbids k-term *arithmetic* progressions of difference <= D. Same words, different objects; they agree only at D = 1. |
| MC10 | error | The concurrent dossier cites arXiv:2402.17995 as the quasipolynomial inverse-theorem paper. It is *Improved Bounds for Szemeredi's Theorem*, and its theorem is for `k >= 5`. Bound quoted correctly; title and range wrong. |
| MC11 | hole | No test in `lab/tests` checks the bounded-difference table against an independent implementation or checks witness tightness. |
| MC12 | concern | 'verified' on a bounded-difference value silently means three things: density right, certificate sound, witness tight. The third is checked nowhere and three witnesses fail it. |

## 6. Conflicts raised

| Id | Claim A | Claim B | Type | Status | Resolution |
|---|---|---|---|---|---|
| MCC01 | ATLAS.md 3.3: the exact value at D=19 is open | BOUND_ZOO B052: beta_3(D) = 8/27 exactly for 19 <= D <= 26 | status/range | open | Not a contradiction in the mathematics: the canonical lab's own D=19 solve failed (empty output) and the value comes from the Neon4 Rust/C++ route. Reword ATLAS to say 'not computed by the canonical lab'. |
| MCC02 | dossier: arXiv 2402.17995 = 'Quasipolynomial bounds on the inverse theorem ...' | arXiv record: 'Improved Bounds for Szemeredi's Theorem'; theorem for k >= 5 | value | closed | Corrected in the COMB-039 white paper; every cited arXiv id re-fetched and checked. |
| MCC03 | O'Bryant `r_{k,D}` = polynomial D-progressions | this dossier's bounded-difference quantity | convention | open | Add a crosswalk row; reserve `alpha_{k,D}` for the difference-bounded quantity. |

## 7. Where the evidence lives

- `mcode-lab/results/` - frontier.json, frontier_classification.json, roth_escape.json,
  roth_caps_cache.json, rk_tables.json
- `mcode-lab/probe/` - mcode_alpha.py (solver library), mcode_verify.py (one command),
  mcode_roth_escape.py, mcode_rk.py, mcode_classify.py
- `mcode-lab/WHITE_PAPER_Erdos142.md` and the multi-format pack at
  `I:/White Papers/Erdos 142 White Paper/`
- `0thernes/unsolved-problems-mega-atlas` probe `COMB-039`, commits 8f70926 and deb2ae8

## 8. Non-claims

No bound on `r_k(N)` is improved. No asymptotic formula for `r_k(N)` is produced. No claim
in this report is externally peer-reviewed. The certificates are machine-checked, not
kernel-checked.

## 9. Second pass: the Google-AI dump, audited end to end (MC14-MC22)

The owner supplied `Google AI Search Ideas.txt` (3,644 lines, 368,978 bytes). This seat read
the whole file - line by line, not by sampling - and audited it against the certified
registers in this repo. The file had already been mined into `google-ai-search/`, but the
mining was a *map*; it was never an *audit*, and several of its claims were never
registered at all.

| id | class | finding | evidence | next | label |
|---|---|---|---|---|---|
| MC14 | bug | `SOURCES.md` carried two rows under each of S41 through S48: one from the dump mine, one pre-existing (555tery, Bienia et al, Kravitz, Yi-Gill-Bu, O'Bryant, Neon 4, Brown-Freedman, Codex). Eight identifiers each meant two different sources, and `CLAIMS.md` ADL1-ADL3 and `92_cross_model_dedup.md` XG1-C-181 both cite S46/S47/S48 for the pre-existing block. Fixed: the dump block is now S49-S56, the file is ascending, 56 rows and 56 unique identifiers. | `SOURCES.md`; `git show f6813bd -- SOURCES.md`; `CLAIMS.md` ADL1-ADL3 | add a source-spine uniqueness test to `lab/tests` | verified |
| MC15 | gap | `google-ai-search/DIGEST.md` and all seven generated white-paper formats assert that the dump contributes `FINDINGS` rows GA01-GA10. No GA row had ever existed, and `lab/experiments_2026_11_30.py` cites GA06, GA07 and GA09 as if the register did. A documented register that was never created is a dangling cross-reference, and it had already propagated into the published pack. GA01-GA10 now exist. | `google-ai-search/DIGEST.md` line 18; `white-paper/ERDOS_142_ATLAS.md` line 1632; `lab/experiments_2026_11_30.py` | add a test that every identifier cited in prose exists in the register it names | verified |
| MC16 | gap | The two portals that commit f6813bd announced and `IDEAS.md` section D presents as delivered - the Fekete obstruction and the opposite regime N bounded in terms of k - were never written to `PORTALS.csv`, which has not been modified since the initial commit 25c8b6b. The grok seat's positional-games request GR44 was missing for the same reason. 28 portals are now present, including those three. | `git log -- PORTALS.csv`; `google-ai-search/IDEAS.md` section D; `FINDINGS` GR44 | keep `PORTALS.csv` generated only | verified |
| MC17 | conflict | CONSTANT CONVENTION. The dump's 2 sqrt(2) = 2.828 and 2.667 are BASE-2 coefficients; the atlas's 2.3548 / 2.220039 / 2.219010 are NATURAL-LOG coefficients. The two differ by exactly sqrt(ln 2) = 0.8325546111576977: 2 sqrt(2 ln 2) = 2.3548200450309493 and 2 sqrt(2 ln 2)/sqrt(ln 2) = 2 sqrt(2) = 2.8284271247461903; 2.667 * sqrt(ln 2) = 2.220423 = EHPS to the dump's rounding. Read against 2.219010, the dump's 2.667 suggests a 20 percent gain where the real gain is 0.001. Independently re-derives Neon 4's NT01 and adds the cross-reading hazard. | `google-ai-search/FIDELITY.md` row 6; `BOUND_ZOO` B008, B050; double-precision conversion verified | state the base beside every constant | verified |
| MC18 | error | MIS-CITATION. The dump cites arXiv:2302.07211 for the EHPS 2.667 bound. That identifier is Bloom-Sisask, *The Kelley-Meka bounds for sets free of three-term arithmetic progressions*, Ess. Number Th. 2 (2023) 15-44 - a 2023 exposition that PREDATES EHPS. EHPS is arXiv:2406.12290, so the dump's headline constant has no source in its own citation list. | `google-ai-search/INDEX.md` block 02; arXiv:2302.07211; arXiv:2406.12290; `SOURCES.md` S15, S52 | quote 2406.12290 for 2.667 and 2302.05537 for Kelley-Meka | verified |
| MC19 | error | The dump's computational wall at N = 123 and its claim that 10^2 <= N <= 10^22 is blind are both wrong: r_3 is tabulated exactly to N = 211 and verified DRAT and LRAT proofs are released for the r_3(212) search. The certified wall is at least 212. | OEIS A003002; arXiv:2606.04016; `FINDINGS` GR56 | quote 212 | verified |
| MC20 | conflict | NAME COLLISION INSIDE THE DUMP. Twin sets means mutual-blindness pairs with cross-insulation in block 29 object 6, but the batch-2 summary and Option C use twin for merely disjoint 3-AP-free pairs (object 24). Different extremal problems, different optima - this atlas's own E2 gives 16 against 20 at N = 24. | `google-ai-search/INDEX.md` blocks 29, 33, 37; `lab/EXPERIMENTS_2026-11-30.md` E2 | name the two objects separately | derived |
| MC21 | error | The dump's r_3(20) witness {1, 2, 4, 5, 10, 11, 13, 14, 20} is NOT 3-AP-free: it contains (2, 11, 20), since 2 + 20 = 22 = 2*11. The VALUE 9 is right. The other 12 printed witnesses (N = 14, 26, 27, 28, 29, 30, 31, 32, 36, 40, 41, 42) were re-checked and are each 3-AP-free, each of the claimed size, and each matching OEIS. | `google-ai-search/INDEX.md` blocks 21, 23, 25; `opus-dossier/data/b003002.txt` | replace the invalid witness | verified |
| MC22 | bug | The dump DEFINES the Klein-bottle twist as (2N+2) - (a+c) = 2b but COMPUTES it with 2(N+2): 44 instead of 42 at N = 20. Its claimed twisted progression (10, 14, 20) survives neither constant: under 42 the reflected pair (10, 14) becomes (11, 7) with midpoint 9, absent from the set; under 44 the triple is degenerate. Under the correct constant the witness IS Klein-bottle-invalid, but through (2, 10, 20), (4, 14, 10), (5, 13, 11), (1, 14, 13) and (14, 4, 20). Extends Neon 4's NT07, which identifies (4, 14, 10) and the false self-destruction claim at N = 30 and N = 41. | `google-ai-search/INDEX.md` block 28; reflection x -> N+1-x applied to (2, 20) gives (19, 1) with midpoint 10 | recompute r_3^KB with 2N+2 and a non-degenerate midpoint | verified |

## 10. Conflicts raised in this pass (MCC04-MCC12)

| Id | Claim A | Claim B | Type | Status | Resolution |
|---|---|---|---|---|---|
| MCC04 | dump: Behrend 2 sqrt 2 = 2.828, EHPS 2.667 (base 2) | atlas: 2.3548, 2.220039, 2.219010 (natural log) | convention | resolved | differ by exactly sqrt(ln 2); state the base beside every constant (MC17) |
| MCC05 | dump: arXiv:2302.07211 for the EHPS bound | 2302.07211 is Bloom-Sisask on Kelley-Meka (2023); EHPS is arXiv:2406.12290 | citation | resolved | cite 2406.12290 and 2302.05537 (MC18) |
| MCC06 | dump: r_3(100) = 30 | OEIS A003002: 27 | value | resolved | 27; the dump contradicts its own later blocks (GA01) |
| MCC07 | dump: nobody knows r_3(150) | 35; tabulated to 211 | value | resolved | 35 (GA02) |
| MCC08 | dump: k = 4 lower bound exponent 1/3 | Rankin/O'Bryant staircase gives 1/2 for k = 4 | value | resolved | 1/2 (GA03) |
| MCC09 | dump: Kelley-Meka 1/12 is the current upper bound | 1/9, then (log N / loglog N)^(1/6) | range/strength | resolved | two steps historical (GA04, NT06) |
| MCC10 | dump: twin = mutual blindness with cross-insulation | dump: twin = merely disjoint pairs | definition | resolved | two objects; name them separately (MC20) |
| MCC11 | dump: the computational wall is at N = 123 | tabulated to 211, proofs for 212 | value | resolved | the wall is at least 212 (MC19) |
| MCC12 | dump: r_3^KB(20) = 8, justified by (10, 14, 20) with the constant 44 | the defined constant is 42, and the witness contains the standard 3-AP (2, 11, 20) | method | open | recompute with 2N+2 and a non-degenerate midpoint (MC21, MC22) |

## 11. Neon 4 Wave 4 imported

A second, deeper audit of the same transcript existed in `neon4-dossier/` and was in no
register: 12 numbered errors `T01`-`T12`, 12 Lean 4.35.0 theorems and 314 exact Rust
records. This seat imported them as `FINDINGS` `NT01`-`NT12` and `BOUND_ZOO`
`NTB01`-`NTB14` (12 of the 25 proposed variants resolved or sandwiched; 13 gaps
preserved). `MC17`, `MC21` and `MC22` are independent re-derivations that add the exact
conversion factor, the plain 3-AP inside the dump's r_3(20) witness, and the five
Klein-bottle triples under the correct constant.
