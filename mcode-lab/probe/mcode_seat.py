"""Create the MCode seat (charter + report), the conflict rows, the provenance row,
the merge-log entry, and the INDEX/AGENTS map entries.

Backticks in the prose are written as the token BT and expanded on write.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

BASE = Path(r"Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142")
SEATS = BASE / "seats"
BT = chr(96)


def expand(s: str) -> str:
    return s.replace("@@", BT)


CHARTER = """# Seat: MCode (MiniMax Code) - Independent Re-implementation, Certificate Architecture, Cross-Validation

## Role

Be the seat that assumes nothing. Re-derive the other seats' numbers with a *different*
implementation, check that the certificates are actually certificates, and find the places
where a stated method is not the method that was run. You are the seat that asks: *is this
number right, and is this argument the argument that was made?*

## Lenses

Distorted (bounded differences, cyclic groups), Illogical (logical form of a computation),
Creepy (exact values), Meta (how the atlas knows itself).

## What this seat did

1. Re-implemented the bounded-difference density function from scratch: a numpy tropical
   (max-plus) max-cycle-mean solver with a potential certificate, a HiGHS integer program
   over the cyclic group, and a HiGHS linear-programming relaxation as an independent
   upper bound - three routes that share no code.
2. Reproduced all 24 pre-existing finite-range certificates, both frontier lists and all
   19 recorded witnesses, then computed what was missing: the complete 256-family
   classification, the exact values past the published range, and three improved witnesses.
3. Built the **cyclic Roth function** @@cap_3(Z_p)@@ exactly for 59 periods - the object
   nobody had needed because nobody had asked whether the D-flow extremizers are genuine
   progression-free sets - and used it to obtain the Roth-escape dichotomy.
4. Read the other seats' dossiers for claim-level defects rather than for prose.

## Deliverables

- @@mcode-lab/@@ - the independent track: solver, probes, evidence, focused white paper.
- @@seats/mcode-report.md@@ - the claim table.
- FINDINGS rows MC01-MC12, BOUND_ZOO rows MCB01-MCB07, CONFLICTS rows MCC01-MCC03.
- @@docs/ERDOS_142_LOCAL_DENSITY.md@@ in @@0thernes/unsolved-problems-mega-atlas@@ (probe
  COMB-039) plus its multi-format pack under @@I:/White Papers/Erdos 142 White Paper/@@.

## Constraints

- Never overwrite another seat's file. Cite it; if it is wrong, write a row.
- Every number carries a command and a label. @@computer-assisted@@ means a machine
  checked it; @@verified@@ means a human-readable certificate was also checked.
- A certificate is only as good as the object it certifies: state what the certificate is
  *about*.
- Self-caught bugs are recorded, not hidden (see MC01).
- The parent problem stays OPEN in every artefact this seat writes.

## Scoring

- New certified value: 3. Certificate with hash: 2. Found computation error: 3.
- Refuted overclaim: 2. Unverified number: -1. "I don't know": 0.

## Hostile review target

The bounded-difference witnesses and the canonical lab's bounded-period searches. Look for:
a witness that is admissible but not tight; a search whose bound is not reported; a value
whose "exact" label rests on one implementation; a notation collision with the literature.

## Output

Write @@seats/mcode-report.md@@ with a results table, the commands, and the conflicts
raised. Do not edit other seats' files.
"""

REPORT = """# Seat report: MCode (MiniMax Code) - independent re-implementation and certificate audit

**Model:** MiniMax Code (MCode), M3.1-Flash - **Date:** 2026-11-30 PT
**Track:** independent verification + new computation
**Parent problem:** Erdos #142 - **OPEN**. Nothing here improves a bound on @@r_k(N)@@.

## 1. What was re-derived independently

| Object | Method | Result |
|---|---|---|
| 24 finite-range certificates | own tropical max-cycle-mean solver + own potential checker + own witness checker | 24/24 reproduced, both certificate checks passing |
| 13 minimal families at 4/9 | exact maximum cycle mean per family | identical to the stored list |
| 19 maximal families above 4/9 | exact maximum cycle mean per family | identical to the stored list |
| 256 difference families F subset {1..8} | exact | 54 at exactly 4/9, 202 above, 0 below |
| r_k(N) | HiGHS integer program vs the stored branch-and-bound | 69 values cross-validated, 0 conflicts |
| r_k(N), n <= 16 | brute force over all 2^n subsets vs the integer program | 48 comparisons, 0 mismatches |

Commands: @@mcode-lab/probe/mcode_verify.py --all@@; the focused white paper carries the full chain.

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

The **cyclic Roth function** @@cap_3(Z_p)@@ - the largest subset of @@Z_p@@ with no 3-term
progression at all - was computed exactly for 59 periods. It is the object that decides
whether a bounded-difference extremizer is a genuine progression-free set.

- For every cutoff @@1 <= D <= 16@@ **except D = 12**, the certified extremizer is a genuine
  3-term-progression-free set: its first progression difference equals its period, and its
  density is exactly @@cap_3(Z_p)/p@@ at the optimal period.
- At **D = 12** it is not. The extremizer has 56 residues in @@Z_177@@ and **contains** a
  3-term progression of common difference **13**. The best fully progression-free density
  at any period @@p >= 13@@ is @@cap_3(Z_19)/19 = 6/19@@, so the margin is

      alpha_{3,12} - 6/19 = 56/177 - 6/19 = 2/3363.

- Cross-check: @@cap_3(Z_27) = 8@@ exactly, and the Neon period-27 word has 8 ones - an
  independent agreement between a HiGHS MILP on the cyclic group and the Rust/C++ route.

**Reading.** The local density function is a *shadow* of @@r_k(N)@@, not a rescaled copy. As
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
| MC01 | error | **Self-caught.** Computing @@cap_3(Z_p)@@ for even @@p@@ without the degenerate difference @@d = p/2@@ over-counts (@@Z_14@@: 6 vs 4; @@Z_18@@: 8 vs 5) and would have manufactured a spurious Roth escape at every cutoff. Caught by cross-checking against certified optima. The bounded-difference computations are unaffected. |
| MC04 | issue | Three of the nineteen recorded higher-density witnesses are valid but **not tight**: (2,3,4,7,8) 5/11 vs 6/11; (2,3,6,7,8) 1/2 vs 10/19 (period 14 vs 19); (3,4,5,6,7,8) 5/11 vs 6/11. The existing verifier cannot detect this. |
| MC05 | blindspot | A bounded-period witness search is a **lower-bound device**; it can never raise a certified optimum, so it cannot decide the question it is used to decide. The canonical lab's own D=19 attempt failed (empty output) while BOUND_ZOO B052 asserts the value from a different engine. |
| MC08 | conflict | ATLAS.md 3.3 'the exact value at D=19 is open' vs B052 '8/27 exactly for 19..26'. Not a mathematical contradiction - a wording problem: 'not computed in-repo' is not 'open'. |
| MC09 | conflict | **Notation collision.** O'Bryant's @@r_{k,D}@@ forbids k-term *polynomial* D-progressions; this dossier's quantity forbids k-term *arithmetic* progressions of difference <= D. Same words, different objects; they agree only at D = 1. |
| MC10 | error | The concurrent dossier cites arXiv:2402.17995 as the quasipolynomial inverse-theorem paper. It is *Improved Bounds for Szemeredi's Theorem*, and its theorem is for @@k >= 5@@. Bound quoted correctly; title and range wrong. |
| MC11 | hole | No test in @@lab/tests@@ checks the bounded-difference table against an independent implementation or checks witness tightness. |
| MC12 | concern | 'verified' on a bounded-difference value silently means three things: density right, certificate sound, witness tight. The third is checked nowhere and three witnesses fail it. |

## 6. Conflicts raised

| Id | Claim A | Claim B | Type | Status | Resolution |
|---|---|---|---|---|---|
| MCC01 | ATLAS.md 3.3: the exact value at D=19 is open | BOUND_ZOO B052: beta_3(D) = 8/27 exactly for 19 <= D <= 26 | status/range | open | Not a contradiction in the mathematics: the canonical lab's own D=19 solve failed (empty output) and the value comes from the Neon4 Rust/C++ route. Reword ATLAS to say 'not computed by the canonical lab'. |
| MCC02 | dossier: arXiv 2402.17995 = 'Quasipolynomial bounds on the inverse theorem ...' | arXiv record: 'Improved Bounds for Szemeredi's Theorem'; theorem for k >= 5 | value | closed | Corrected in the COMB-039 white paper; every cited arXiv id re-fetched and checked. |
| MCC03 | O'Bryant @@r_{k,D}@@ = polynomial D-progressions | this dossier's bounded-difference quantity | convention | open | Add a crosswalk row; reserve @@alpha_{k,D}@@ for the difference-bounded quantity. |

## 7. Where the evidence lives

- @@mcode-lab/results/@@ - frontier.json, frontier_classification.json, roth_escape.json,
  roth_caps_cache.json, rk_tables.json
- @@mcode-lab/probe/@@ - mcode_alpha.py (solver library), mcode_verify.py (one command),
  mcode_roth_escape.py, mcode_rk.py, mcode_classify.py
- @@mcode-lab/WHITE_PAPER_Erdos142.md@@ and the multi-format pack at
  @@I:/White Papers/Erdos 142 White Paper/@@
- @@0thernes/unsolved-problems-mega-atlas@@ probe @@COMB-039@@, commits 8f70926 and deb2ae8

## 8. Non-claims

No bound on @@r_k(N)@@ is improved. No asymptotic formula for @@r_k(N)@@ is produced. No claim
in this report is externally peer-reviewed. The certificates are machine-checked, not
kernel-checked.
"""

CONFLICTS = [
    ("MCC01",
     "ATLAS.md sec 3.3: the exact value at D=19 is open",
     "BOUND_ZOO B052: beta_3(D) = 8/27 exactly for 19 <= D <= 26 (Neon4 Rust solver + independent Rust verifier + C++ replay)",
     "status/range", "open",
     "Not a contradiction in the mathematics: the canonical lab's own D=19 solve failed (lab/out/beta3_D19.json empty, lab/out/beta3_D19.err present) and the value comes from a different engine. Reword ATLAS sec 3.3 to say 'not computed by the canonical lab' rather than 'open'. Seat MC08."),
    ("MCC02",
     "concurrent dossier: arXiv 2402.17995 titled 'Quasipolynomial bounds on the inverse theorem for the Gowers U^{s+1}[N]-norm'",
     "arXiv record: 'Improved Bounds for Szemeredi's Theorem' (Leng, Sah, Sawhney); theorem stated for k >= 5",
     "value", "closed",
     "The bound was quoted correctly; the title and the k-range were wrong. Corrected in the COMB-039 white paper; every arXiv identifier cited there was re-fetched and checked against the arXiv record. Seat MC10."),
    ("MCC03",
     "O'Bryant's r_{k,D}(N) (arXiv:0811.3057): no k-term D-progression, i.e. no k values on a polynomial of degree <= D",
     "this dossier's bounded-difference quantity: no k-term arithmetic progression whose common difference is <= D",
     "convention", "open",
     "Same words, different objects; they coincide only at D = 1. Add a crosswalk row and reserve alpha_{k,D} for the difference-bounded quantity. Seat MC09."),
]


def main() -> None:
    (SEATS / "mcode.md").write_text(expand(CHARTER), encoding="utf-8", newline="")
    (SEATS / "mcode-report.md").write_text(expand(REPORT), encoding="utf-8", newline="")
    print("wrote seats/mcode.md, seats/mcode-report.md")

    cpath = SEATS / "CONFLICTS.tsv"
    lines = cpath.read_text(encoding="utf-8").splitlines()
    header, existing = lines[0], {ln.split("\t")[0] for ln in lines[1:] if ln.strip()}
    add = ["\t".join(r) for r in CONFLICTS if r[0] not in existing]
    if add:
        cpath.write_text(header + "\n" + "\n".join(add) + "\n", encoding="utf-8", newline="")
    print("CONFLICTS.tsv: +%d rows" % len(add))

    ppath = SEATS / "PROVENANCE.md"
    p = ppath.read_text(encoding="utf-8")
    digest = hashlib.sha256((SEATS / "mcode.md").read_bytes()).hexdigest()
    row = "| MCode | MiniMax Code (MCode), M3.1-Flash | independent re-implementation, certificate architecture, Roth-function cross-check | " + BT + "seats/mcode-report.md" + BT + " |"
    if "| MCode |" not in p:
        p = p.replace("| GLM | GLM 5.3 Abliterated Max (OpenCode Go) | synthesis/orchestration/adversarial | " + BT + "seats/glm-report.md" + BT + " |",
                      "| GLM | GLM 5.3 Abliterated Max (OpenCode Go) | synthesis/orchestration/adversarial | " + BT + "seats/glm-report.md" + BT + " |\n" + row)
        p = p.replace("glm:     <sha256 of seats/glm.md>", "glm:     <sha256 of seats/glm.md>\nmcode:   " + digest)
    p = p.replace("- **Date:** 2026-11-29", "- **Date:** 2026-11-29 (MCode seat merged 2026-11-30)")
    ppath.write_text(p, encoding="utf-8", newline="")
    print("PROVENANCE.md: seat row + prompt hash " + digest[:16])

    mpath = SEATS / "MERGE_LOG.md"
    m = mpath.read_text(encoding="utf-8")
    entry = (
        "\n## 2026-11-30 - MCode seat merged (MC01-MC12 findings, MCB01-MCB07 bounds, MCC01-MCC03 conflicts)\n\n"
        "- Ten passes run over " + BT + "seats/mcode-report.md" + BT + ".\n"
        "- 12 FINDINGS rows (MC01-MC12) and 7 BOUND_ZOO rows (MCB01-MCB07) added **at the generator** "
        "(" + BT + "scripts/gen_tables.py" + BT + "), not by hand, so a regeneration reproduces them.\n"
        "- 3 conflict rows (MCC01-MCC03) opened; MCC02 closed in-seat.\n"
        "- New objects: the cyclic Roth function " + BT + "cap_3(Z_p)" + BT + " for 59 periods; the "
        "Roth-escape dichotomy (D = 12 unique among 1 <= D <= 16); minimal realising periods for D = 1..16; "
        "alpha_{4,7}, alpha_{4,8}, alpha_{5,6}; three improved witnesses.\n"
        "- Cross-checks against other seats: alpha_{3,14..16} = 6/19 agrees with B043; cap_3(Z_27) = 8 "
        "agrees with the Neon period-27 witness; the 13 + 19 frontier lists agree exactly.\n"
        "- No other seat's file was rewritten.\n")
    if "MCode seat merged" not in m:
        m = m + entry
    mpath.write_text(m, encoding="utf-8", newline="")
    print("MERGE_LOG.md: entry appended")

    ipath = BASE / "INDEX.md"
    i = ipath.read_text(encoding="utf-8")
    if "seats/mcode.md" not in i:
        i = i.replace("| " + BT + "seats/glm.md" + BT + " | GLM 5.3 Abliterated Max charter: synthesis/adversarial |",
                      "| " + BT + "seats/glm.md" + BT + " | GLM 5.3 Abliterated Max charter: synthesis/adversarial |\n"
                      "| " + BT + "seats/mcode.md" + BT + " | MCode (MiniMax Code) charter: independent re-implementation, certificate architecture, Roth-function cross-check |")
    if BT + "mcode-lab/" + BT not in i:
        i = i.replace("| " + BT + "lab/analysis.py" + BT + " | exact values, defect, D-flow, dedupe; writes " + BT + "lab/out/" + BT + " |",
                      "| " + BT + "lab/analysis.py" + BT + " | exact values, defect, D-flow, dedupe; writes " + BT + "lab/out/" + BT + " |\n"
                      "| " + BT + "mcode-lab/" + BT + " | MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper |")
    ipath.write_text(i, encoding="utf-8", newline="")
    print("INDEX.md: seat + lab entries")

    apath = BASE / "AGENTS.md"
    a = apath.read_text(encoding="utf-8")
    a = a.replace(
        "- **Bounded differences:** " + BT + "β_3(D)" + BT + " for D=1..13 is " + BT + "2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19" + BT + ".",
        "- **Bounded differences:** " + BT + "β_3(D)" + BT + " for D=1..16 is " + BT + "2/3, 2/3, 1/2, 4/9, 4/9, 4/9, 4/9, 4/9, 2/5, 4/11, 1/3, 56/177, 6/19, 6/19, 6/19, 6/19" + BT
        + "; " + BT + "β_4(7)=β_4(8)=6/11" + BT + "; " + BT + "β_5(6)=11/17" + BT
        + ". Certified by an independent route (MCode seat, MC04/MCB04).")
    a = a.replace(
        "- **The three flows:**",
        "- **Roth escape:** the extremizer of " + BT + "β_3(12)=56/177" + BT + " is **not** a 3-term-progression-free set: it contains a step-13 triple, while the best fully progression-free density at any period >= 13 is " + BT + "cap_3(Z_19)/19 = 6/19" + BT + "; margin " + BT + "2/3363" + BT + ". For every other cutoff D<=16 the extremizer IS progression-free. The D-flow extremizers leave the Roth regime at exactly one cutoff (MCode seat, MC03).\n"
        "- **Bounded-period searches are lower-bound devices:** a period-bounded witness search can never raise a certified optimum, so it cannot decide the question it is used to decide (MCode seat, MC05).\n"
        "- **The three flows:**")
    a = a.replace(
        "erdos142-codex-computation/ verified finite-range certificates",
        "erdos142-codex-computation/ verified finite-range certificates\nmcode-lab/              MCode independent track: own solver, three-route cross-validation, Roth-function probe, focused white paper")
    a = a.replace(
        "seats/                     Astra, Fable, Neon, GLM charters",
        "seats/                     Astra, Fable, Neon, GLM, MCode charters")
    apath.write_text(a, encoding="utf-8", newline="")
    print("AGENTS.md: frontier + map updated")


if __name__ == "__main__":
    main()
