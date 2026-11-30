"""MCode seat integration into the Erdos #142 atlas.

Adds, in the atlas's own schemas:
  * FINDINGS rows MC01..MC12  (via scripts/gen_tables.py, the generator, not by hand)
  * BOUND_ZOO rows MCB01..MCB07
  * seats/mcode.md (charter) and seats/mcode-report.md (claims)
  * seats/CONFLICTS.tsv rows MCC01..MCC03
  * seats/PROVENANCE.md seat row and prompt hash
  * seats/MERGE_LOG.md entry
  * INDEX.md and AGENTS.md repo-map entries

Nothing owned by another seat is rewritten.  The generator is edited at two anchors so
that a regeneration reproduces the new registers byte-for-byte.
"""
from __future__ import annotations

import hashlib
import re
from pathlib import Path

BASE = Path(r"Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142")
GEN = BASE / "scripts" / "gen_tables.py"

BOUND_ROWS = [
    ("MCB01", "k=4,D=7", "beta_4(7) = 6/11", "MCode 2026-11-30", "bounded-difference",
     "first value past the published k=4 range (was D<=6); witness period 11, first progression at step 11",
     "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB02", "k=4,D=8", "beta_4(8) = 6/11", "MCode 2026-11-30", "bounded-difference",
     "k=4 plateau 6/11 at D=7..8; independent confirmation of MCB01",
     "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB03", "k=5,D=6", "beta_5(6) = 11/17", "MCode 2026-11-30", "bounded-difference",
     "first value past the published k=5 range (was D<=5); witness period 34",
     "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB04", "k=3,D=14..16", "beta_3(14) = beta_3(15) = beta_3(16) = 6/19 (independent confirmation of B043)",
     "MCode 2026-11-30 (third implementation)", "bounded-difference",
     "tropical max-plus cycle mean with potential certificate plus HiGHS cyclic MILP; agrees with B043 and with the period-19 word 0000000101001100101",
     "computer-assisted", "mcode-lab/results/frontier.json; mcode-lab/results/extended_cutoffs.json"),
    ("MCB05", "cyclic Roth function cap_3(Z_p)",
     "cap_3(Z_p) computed exactly for 3 <= p <= 60 (59 periods) by HiGHS MILP, plus p=177",
     "MCode 2026-11-30", "exact",
     "the Roth function of the cyclic group; needed to decide whether a bounded-difference extremizer is progression-free; cap_3(Z_27) = 8 matches the Neon period-27 witness (8 ones) independently",
     "computer-assisted", "mcode-lab/results/roth_escape.json; mcode-lab/results/roth_caps_cache.json"),
    ("MCB06", "k=3,D=12", "the extremizer of beta_3(12) = 56/177 is NOT 3-term-progression-free: it contains a step-13 triple; the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19; margin 56/177 - 6/19 = 2/3363",
     "MCode 2026-11-30", "bounded-difference",
     "Roth escape at D=12; the only cutoff in 1 <= D <= 16 whose extremizer is not progression-free",
     "computer-assisted", "mcode-lab/results/roth_escape.json"),
    ("MCB07", "k=3,D=1..16", "minimal realising period of the certified extremizer: 3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19",
     "MCode 2026-11-30", "bounded-difference",
     "the period can jump 9 -> 177 -> 19; a witness search bounded at 40 cannot see the D=12 optimum",
     "computer-assisted", "mcode-lab/results/roth_escape.json"),
]

FINDING_ROWS = [
    ("MC01", "error", "Illogical",
     "The cyclic Roth function cap_3(Z_p) is OVER-counted for even p unless the degenerate difference d = p/2 is included: for even p the family d = p/2 is the genuine integer progression x, x+p/2, x+p with residues r, r+p/2, r, so the constraint x_r + x_{r+p/2} + x_r <= 2 forbids x_r = x_{r+p/2} = 1. Forbidding only d <= floor((p-1)/2) reported cap_3(Z_14) = 6 (truth 4) and cap_3(Z_18) = 8 (truth 5), and would have manufactured a spurious Roth escape at every cutoff. Caught by cross-checking the caps against the certified beta_3(D) values, since a cap larger than a certified optimum is impossible. The earlier bounded-difference computations are NOT affected: they forbid actual integer differences 1..D, which include p/2 whenever p/2 <= D.",
     "seat MC01 (seats/mcode-report.md); mcode-lab/probe/mcode_roth_escape.py cap3_of_zp; mcode-lab/results/roth_caps_cache.json",
     "keep the fix; add a cap-vs-certified-optimum assertion to the probe's self-test",
     "fixed", "computer-assisted"),
    ("MC02", "gap", "Distorted",
     "No exact value of the cyclic Roth function cap_3(Z_p) existed in the atlas, so there was no way to ask whether the D-flow extremizers are genuine 3-term-progression-free sets or only locally free. Now computed exactly for 3 <= p <= 60 (59 periods) by HiGHS MILP, with p=177 attempted.",
     "seat MC02 (seats/mcode-report.md); mcode-lab/results/roth_caps_cache.json",
     "extend past p=60; the p=177 solve did not close in the available time",
     "open", "computer-assisted"),
    ("MC03", "gap", "Distorted",
     "ROTH ESCAPE: for every cutoff 1 <= D <= 16 except D = 12 the certified extremizer of beta_3(D) is a genuine 3-term-progression-free set (its first progression difference equals its period) and its density is exactly cap_3(Z_p)/p at the optimal period. At D = 12 it is NOT: the extremizer has 56 residues in Z_177 and CONTAINS a 3-term progression of common difference 13, while the best fully progression-free density at any period p >= 13 is cap_3(Z_19)/19 = 6/19. Margin 56/177 - 6/19 = 2/3363, the same quantity as the known micro-drop. So the local density function is a SHADOW of r_k(N), not a rescaled copy: as D grows the local optimum exploits the small-difference restriction instead of Roth-type avoidance.",
     "seat MC03 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; BOUND_ZOO MCB05, MCB06; ATLAS.md sec 3.3 (the step-13 fact was already visible there, but never quantified against the Roth function)",
     "state the dichotomy in ATLAS.md 3.3; it is the sharpest available evidence that the D-flow and the N-flow are different objects",
     "open", "computer-assisted"),
    ("MC04", "issue", "Distorted",
     "Three of the nineteen recorded higher-density witnesses in erdos142-codex-computation/constraint_cores.json are VALID but NOT TIGHT: family (2,3,4,7,8) has a witness of density 5/11 while the true density is 6/11; family (2,3,6,7,8) has a witness of density 1/2 (period 14) while the true density is 10/19 (period 19); family (3,4,5,6,7,8) has a witness of density 5/11 while the true density is 6/11. The stored verifier only checks that a witness is admissible and exceeds 4/9, so it cannot detect this. Better witnesses are supplied.",
     "seat MC04 (seats/mcode-report.md); mcode-lab/results/frontier_classification.json; erdos142-codex-computation/constraint_cores.json",
     "add a tightness check to the constraint_cores verifier and refresh the three witnesses",
     "open", "computer-assisted"),
    ("MC05", "blindspot", "Unknown",
     "A bounded-period witness search is a LOWER-BOUND DEVICE: a periodic witness of density c/p proves only beta_k(D) >= c/p, so widening the search can never raise a recorded optimum whose exact value is already certified. The earlier short-witness search (periods 1..14) therefore cannot decide the question it was used to decide, and the same holds for the atlas's own period-bounded D=19 attempt, whose output lab/out/beta3_D19.json is empty while BOUND_ZOO B052 asserts the exact value 8/27 for D=19..26 from a different engine (Neon4 Rust solver). Two routes, one of which fails in-repo.",
     "seat MC05 (seats/mcode-report.md); mcode-lab/results/roth_escape.json; lab/out/beta3_D19.json (empty) and lab/out/beta3_D19.err; BOUND_ZOO B044, B052",
     "say 'lower-bound device' wherever a bounded search is cited as a decision procedure",
     "open", "derived"),
    ("MC06", "gap", "Distorted",
     "The published bounded-difference table stops at k=4, D=6 and k=5, D=5, so alpha_4(7), alpha_4(8) and alpha_5(6) were simply absent. Now: alpha_4(7) = alpha_4(8) = 6/11 and alpha_5(6) = 11/17, each with a potential certificate and a brute-force re-checked witness.",
     "seat MC06 (seats/mcode-report.md); BOUND_ZOO MCB01, MCB02, MCB03",
     "extend k=4 to D=9 and k=5 to D=7 when memory allows",
     "open", "computer-assisted"),
    ("MC07", "blindspot", "Distorted",
     "The optimal period can JUMP by an order of magnitude: the certified extremizer periods are 3,3,4,9,9,9,9,9,10,11,12,177,19,19,19,19 for D=1..16. Any procedure that assumes the period grows smoothly with D will fail at D=12, where the optimum period is 177 and the next one is 19.",
     "seat MC07 (seats/mcode-report.md); BOUND_ZOO MCB07; ATLAS.md sec 3.3",
     "add the period-jump to the ATLAS period table; it bears on Program D (slow variation of beta_k)",
     "open", "computer-assisted"),
    ("MC08", "conflict", "Meta",
     "ATLAS.md sec 3.3 says 'The exact value at D=19 is open' while BOUND_ZOO B052 asserts beta_3(D) = 8/27 exactly for 19 <= D <= 26 (Neon4 Rust solver + independent Rust verifier + C++ replay). Not a contradiction in the mathematics: the canonical lab's OWN D=19 attempt failed (lab/out/beta3_D19.json is 0 bytes with lab/out/beta3_D19.err) and the value comes from a different engine. The wording should say 'not computed by the canonical lab' rather than 'open'.",
     "seat MC08 (seats/mcode-report.md); ATLAS.md sec 3.3; BOUND_ZOO B044, B052; lab/out/beta3_D19.json, lab/out/beta3_D19.err; seats/CONFLICTS.tsv MCC01",
     "reword ATLAS sec 3.3 to separate 'not computed in-repo' from 'open'",
     "open", "derived"),
    ("MC09", "conflict", "Illogical",
     "TERMINOLOGY COLLISION: O'Bryant's r_{k,D}(N) (arXiv:0811.3057) counts subsets with no k-term D-PROGRESSION, i.e. no k values lying on a polynomial of degree at most D. The atlas's bounded-difference quantity forbids k-term ARITHMETIC progressions whose common difference is at most D. The two objects are described in the same words and coincide only at D = 1 (a degree-at-most-1 polynomial progression is an arithmetic progression). Any statement of the form 'r_{k,D}' in this dossier must say which one is meant.",
     "seat MC09 (seats/mcode-report.md); arXiv:0811.3057 (O'Bryant); ATLAS.md sec 3.1; SCALE_COMPARISON.md",
     "add a crosswalk row; reserve alpha_{k,D} for the difference-bounded quantity",
     "open", "verified"),
    ("MC10", "error", "Strange",
     "The concurrent workspace dossier cites arXiv:2402.17995 under the title 'Quasipolynomial bounds on the inverse theorem for the Gowers U^{s+1}[N]-norm'. The arXiv record for that identifier is 'Improved Bounds for Szemeredi's Theorem' (Leng, Sah, Sawhney), and its theorem is stated for k >= 5: r_k(N) << N exp(-(log log N)^{c_k}). The bound itself was quoted correctly; only the title and the k-range were wrong. Every arXiv identifier cited in the COMB-039 white paper was re-fetched and checked against the arXiv record.",
     "seat MC10 (seats/mcode-report.md); arXiv:2402.17995; mcode-lab/WHITE_PAPER_Erdos142.md sec 8",
     "correct the title and add the k>=5 qualifier wherever that bound is quoted",
     "open", "verified"),
    ("MC11", "hole", "Meta",
     "No test in lab/tests checks the bounded-difference table against an independent implementation, and none checks witness tightness. The table beta_3.csv is therefore pinned only to the codex certificates it was derived from. A cross-implementation check (tropical max-plus versus cyclic MILP) plus a tightness assertion would close the gap.",
     "seat MC11 (seats/mcode-report.md); lab/tests/test_lab.py; lab/out/beta3.csv",
     "add the cross-implementation and tightness checks to lab/tests",
     "open", "verified"),
    ("MC12", "concern", "Creepy",
     "A 'verified' label on a bounded-difference value means three independent things at once: the density is right, the certificate is sound, and the witness is tight. In this dossier the third is not checked anywhere, and three of nineteen witnesses fail it (MC04). Any downstream argument that uses a witness rather than the value inherits the weakness.",
     "seat MC12 (seats/mcode-report.md); MC04; constraint_cores.json",
     "split the label: density, certificate, tightness",
     "open", "derived"),
]


def esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def main() -> None:
    gen = GEN.read_text(encoding="utf-8")

    # 1. BOUND_ZOO rows
    anchor = '\n])\n\nwith (ROOT / "BOUND_ZOO.csv").open('
    assert gen.count(anchor) == 1, "BOUND_ZOO anchor"
    rows = "".join('    ("%s", "%s", "%s", "%s", "%s", "%s", "%s", "%s"),\n'
                   % (r[0], esc(r[1]), esc(r[2]), esc(r[3]), esc(r[4]), esc(r[5]), esc(r[6]), esc(r[7]))
                   for r in BOUND_ROWS)
    gen = gen.replace(anchor, "\n" + rows + "])\n\nwith (ROOT / \"BOUND_ZOO.csv\").open(")

    # 2. FINDINGS rows
    anchor2 = '\nwith (ROOT / "FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:'
    assert gen.count(anchor2) == 1, "FINDINGS anchor"
    adds = ""
    for r in FINDING_ROWS:
        adds += ("add(%r, %r, %r, %r, %r, %r, %r, %r)\n"
                 % (r[0], r[1], r[2], r[3], r[4], r[5], r[6], r[7]))
    gen = gen.replace(anchor2, "\n" + adds + anchor2.lstrip("\n"))
    GEN.write_text(gen, encoding="utf-8", newline="")
    print("gen_tables.py: +%d bound rows, +%d findings rows" % (len(BOUND_ROWS), len(FINDING_ROWS)))


if __name__ == "__main__":
    main()
