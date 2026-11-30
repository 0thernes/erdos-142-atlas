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
