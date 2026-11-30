"""Insert the Roth-escape section into ATLAS.md (Part I of the white-paper pack)."""
from pathlib import Path

BASE = Path(r"Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142")
BT = chr(96)

SECTION = """### 3.6 The Roth escape: the D-flow extremizers are not Roth sets (new, 2026-11-30, MCode seat)

Section 3.3 records that the @@D = 12@@ extremizer's first newly allowed progression has step 13. It did not say what that means, because the comparison object was missing: **the cyclic Roth function**

    cap_3(Z_p) := the largest subset of Z_p containing no 3-term progression at all,

computed here exactly for 3 <= p <= 60 (59 periods) by HiGHS integer programming, with p = 177 attempted. It answers the question Section 3.3 left open: **is the bounded-difference extremizer a genuine progression-free set, or only locally free?**

**The dichotomy.** For every cutoff @@1 <= D <= 16@@ **except D = 12**, the certified extremizer of @@beta_3(D)@@ is a genuine 3-term-progression-free set: its first progression difference equals its period, and its density is exactly @@cap_3(Z_p)/p@@ at the optimal period. At **D = 12** it is not. The extremizer has 56 residues in @@Z_177@@ and *contains* a 3-term progression of common difference 13, while the best fully progression-free density at any period @@p >= 13@@ is @@cap_3(Z_19)/19 = 6/19@@. Hence

    alpha_{3,12} - max_{p >= 13} cap_3(Z_p)/p = 56/177 - 6/19 = 2/3363,

the same margin as the 56/177 -> 6/19 drop of Section 3.3, reached by a different route.

**Reading.** This is the sharpest available evidence that @@beta_k@@ is a *shadow* of @@r_k@@ and not a rescaled copy. As D grows, the local optimum increasingly exploits the restriction to *small* differences instead of Roth-type avoidance: a set of 56 residues in @@Z_177@@ that is locally 3-AP-free but globally full of progressions. It is a direct, computable instance of the D-flow and the N-flow being different objects - which is exactly what GR26 says when it rules out D-flow numerics as independent evidence for an N-flow conjecture.

**Minimal realising periods.** The certified extremizer periods for @@D = 1..16@@ are

    3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19.

The jump @@12 -> 177 -> 19@@ breaks any assumption that the period grows smoothly with D, and it is the mechanism behind the 2/3363 drop: a change of value of six parts in ten thousand requires a change of periodic structure.

**Two methodological consequences.**

1. *A bounded-period witness search is a lower-bound device.* A periodic witness of density @@c/p@@ proves only @@beta_k(D) >= c/p@@; widening the search can never raise a recorded optimum whose exact value is already certified. The earlier short-witness search (periods 1..14) therefore cannot decide the question it was used to decide, and the same holds for the atlas's own D = 19 attempt, whose output @@lab/out/beta3_D19.json@@ is empty while B052 asserts the value from a different engine.
2. *The optimum's period can exceed any searched bound.* The D = 12 optimum needs period 177, invisible to a search bounded at 40 (or at 14).

**Cross-checks.** @@alpha_{3,14..16} = 6/19@@ agrees with B043, computed by a different route, with the same period-19 word. @@cap_3(Z_27) = 8@@ exactly, and the Neon period-27 word has 8 ones - an independent agreement between a HiGHS MILP on the cyclic group and the Rust/C++ route. All 24 pre-existing certificates, both frontier lists (13 minimal families at 4/9, 19 maximal families above 4/9) and all 19 recorded witnesses were reproduced by a separate solver with separate certificate checkers.

**Limits.** The comparison is exact for periods @@p <= 60@@ and for @@p = 177@@ where the solver resolves it. Periods beyond that are not closed here; Roth's theorem makes @@cap_3(Z_p)/p -> 0@@, but with an ineffective threshold, so no claim is made about the tail. Computing @@cap_3(Z_p)@@ for even @@p@@ requires the degenerate difference @@d = p/2@@ to be included (an arithmetic progression of common difference @@p/2@@ is the genuine integer progression @@x, x+p/2, x+p@@); omitting it over-counts the cap and would manufacture a spurious escape at every cutoff. Values past the published range: @@alpha_{4,7} = alpha_{4,8} = 6/11@@, @@alpha_{5,6} = 11/17@@. Three of the nineteen recorded higher-density witnesses are valid but **not tight** and are superseded in @@mcode-lab/results/frontier_classification.json@@.

Seat: MCode (MiniMax Code). Claims @@MC01-MC13@@ in FINDINGS, @@MCB01-MCB07@@ in BOUND_ZOO, @@MCC01-MCC03@@ in seats/CONFLICTS.tsv; evidence under @@mcode-lab/@@. Erdos #142 remains open; nothing here improves a bound on @@r_k(N)@@.

"""


def main() -> None:
    path = BASE / "ATLAS.md"
    body = path.read_text(encoding="utf-8")
    if "### 3.6 The Roth escape" in body:
        print("section already present")
        return
    anchor = "\n---\n\n## 4. The N-flow: the frontier, corrected"
    assert body.count(anchor) == 1, "anchor count " + str(body.count(anchor))
    section = SECTION.replace("@@", BT)
    body = body.replace(anchor, "\n" + section + anchor)
    path.write_text(body, encoding="utf-8", newline="")
    print("ATLAS.md: inserted section 3.6")


if __name__ == "__main__":
    main()
