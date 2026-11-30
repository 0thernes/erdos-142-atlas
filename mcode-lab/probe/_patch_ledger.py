"""One-off: integrate Track B probe COMB-039 into the claims ledger, the AMS-LaTeX
paper, the FAIR metadata generator, and every probe-enumeration surface.

Every replacement is asserted to occur exactly once; the script aborts otherwise.
"""
import pathlib
import sys

ROOT = pathlib.Path(r"Z:\unsolved-problems-mega-atlas")

EDITS = []


def edit(rel, old, new):
    EDITS.append((rel, old, new))


C11_MD = (
    "| **C11** | `[program-audited]` | The bounded-difference local density function "
    "`alpha_{k,D}` (max density of a set of integers containing no `k`-term progression "
    "whose common difference lies in `{1..D}`) is **exactly computable with machine-checkable "
    "certificates**: all **24** pre-existing certificates reproduced by an independent solver "
    "with two independent certificate checkers; all **256** difference families "
    "`F ⊆ {1..8}` computed exactly (**54** at exactly `4/9`, **202** above, **0** below); "
    "the **13** minimal families attaining `4/9` and **19** maximal families exceeding `4/9` "
    "recomputed by a *different* decision procedure and found identical; new exact values "
    "`alpha_{3,14}=alpha_{3,15}=alpha_{3,16}=6/19`, `alpha_{4,7}=alpha_{4,8}=6/11`, "
    "`alpha_{5,6}=11/17`; **69** `r_k(N)` values cross-validated between HiGHS MILP and an "
    "independent branch-and-bound (**0** conflicts); and a quantified failure of bounded-period "
    "witness search (at `D=12` the optimum `56/177` exceeds the best period-≤40 witness "
    "`6/19` by exactly `2/3363`). **Erdos Problem #142 itself remains OPEN**: no bound on "
    "`r_k(N)` is improved and no asymptotic formula is produced. | "
    "`python research/runs/COMB-039_erdos142_local_density/mcode_verify.py --all` | "
    "PASS (2026-11-30: `VERIFICATION PASSED`; 24/24 certificates, 256/256 families, frontier "
    "identical, 3 witness upgrades, 0 conflicts) | Any independent re-run disagrees on a density, "
    "frontier, or witness; a potential certificate fails on any edge; or an integer programme "
    "over `Z_p` attains a density above a published `alpha_{k,D}`. |"
)

C11_TEX = (
    "C11 & \\tagpa & The bounded-difference local density function $\\alpha_{k,D}$ is exactly "
    "computable with machine-checkable certificates: $24/24$ pre-existing certificates reproduced "
    "by an independent solver with two independent certificate checkers; all $256$ difference "
    "families $F \\subseteq \\{1,\\dots,8\\}$ computed exactly ($54$ at exactly $4/9$, $202$ "
    "above, $0$ below); the $13$ minimal families at $4/9$ and $19$ maximal families above $4/9$ "
    "recomputed by a different decision procedure and identical; new values "
    "$\\alpha_{3,14..16}=6/19$, $\\alpha_{4,7..8}=6/11$, $\\alpha_{5,6}=11/17$; $69$ "
    "$r_k(N)$ values cross-validated MILP-vs-branch-and-bound ($0$ conflicts); bounded-period "
    "witness search shown unsound (at $D=12$: $56/177$ vs $6/19$, gap $2/3363$). "
    "\\textbf{Erdos \\#142 remains OPEN.} & "
    "\\tcode{research/runs/COMB-039_erdos142_local_density/}, "
    "\\tcode{docs/ERDOS_142_LOCAL_DENSITY.md} & Any re-run disagrees on a density, frontier, or "
    "witness; a potential certificate fails on an edge; or a $\\mathbb{Z}_p$ integer programme "
    "attains a density above a published $\\alpha_{k,D}$. \\\\"
)

# ---- CLAIMS.md -------------------------------------------------------------------
edit("CLAIMS.md",
     "exact 1-to-1 parity with `C1`–`C10` below",
     "exact 1-to-1 parity with `C1`–`C11` below")
edit("CLAIMS.md",
     "Three reproducible Track B finite probes certify exact artifacts matching their dataset IDs:",
     "Four reproducible Track B finite probes certify exact artifacts matching their dataset IDs:")
edit("CLAIMS.md",
     "and `COMB-002` 7 Ramsey lower-bound witnesses up to `R(6,6)>101`. | "
     "`python research/runs/LOG-002_antihydra_pilot/antihydra_probe.py && python "
     "research/runs/NT-005_collatz_parity_pilot/collatz_probe.py && python "
     "research/runs/COMB-002_ramsey_witness_pilot/ramsey_probe.py` | PASS (all 3 exact "
     "`RESULTS.json` artifacts & live probe executions verified; `LOG-002`, `NT-005`, "
     "`COMB-002` explicitly remain OPEN)",
     "and `COMB-002` 7 Ramsey lower-bound witnesses up to `R(6,6)>101`, and `COMB-039` the "
     "Erdos #142 bounded-difference local density function (`24/24` certificates, `256/256` "
     "difference families, `13`+ `19` frontier recomputed identically, new "
     "`alpha_{3,14..16}=6/19`, `alpha_{4,7..8}=6/11`, `alpha_{5,6}=11/17`). | "
     "`python research/runs/LOG-002_antihydra_pilot/antihydra_probe.py && python "
     "research/runs/NT-005_collatz_parity_pilot/collatz_probe.py && python "
     "research/runs/COMB-002_ramsey_witness_pilot/ramsey_probe.py && python "
     "research/runs/COMB-039_erdos142_local_density/mcode_verify.py --all` | PASS (all 4 exact "
     "`RESULTS.json` artifacts & live probe executions verified; `LOG-002`, `NT-005`, "
     "`COMB-002`, `COMB-039` explicitly remain OPEN)")
edit("CLAIMS.md",
     "Any claim in this repo falsely marking an overarching Atlas parent ID as solved. |",
     "Any claim in this repo falsely marking an overarching Atlas parent ID as solved. |\n" + C11_MD)

# ---- paper/main.tex ---------------------------------------------------------------
edit("paper/main.tex",
     "three finite Track~B probes (\\code{LOG-002}, \\code{NT-005}, \\code{COMB-002})",
     "four finite Track~B probes (\\code{LOG-002}, \\code{NT-005}, \\code{COMB-002}, "
     "\\code{COMB-039})")
edit("paper/main.tex",
     "and \\code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$. & \\tcode{research/runs/} "
     "(\\tcode{LOG-002}, \\tcode{NT-005}, \\tcode{COMB-002})",
     "and \\code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$, and \\code{COMB-039} the "
     "Erdos~\\#142 bounded-difference local density function. & \\tcode{research/runs/} "
     "(\\tcode{LOG-002}, \\tcode{NT-005}, \\tcode{COMB-002}, \\tcode{COMB-039})")
edit("paper/main.tex",
     "Any claim marking an overarching parent ID solved. \\\\n\\bottomrule",
     "Any claim marking an overarching parent ID solved. \\\\n" + C11_TEX + "\n\\bottomrule")

# ---- parity test ------------------------------------------------------------------
edit("tests/test_properties_and_differential.py",
     '"""Ensure CLAIMS.md and paper/main.tex Table 1 declare the exact same C1..C10 claim IDs."""',
     '"""Ensure CLAIMS.md and paper/main.tex Table 1 declare the exact same C1..C11 claim IDs."""')
edit("tests/test_properties_and_differential.py",
     'assert md_ids == [f"C{i}" for i in range(1, 11)]',
     'assert md_ids == [f"C{i}" for i in range(1, 12)]')

# ---- probe-enumeration surfaces ---------------------------------------------------
edit("AGENTS.md",
     "- `research/runs/` — Three reproducible exact finite Track B probes (`LOG-002` "
     "Antihydra, `NT-005` Collatz, `COMB-002` Ramsey witnesses; all parents remain **OPEN**).",
     "- `research/runs/` — Four reproducible exact finite Track B probes (`LOG-002` "
     "Antihydra, `NT-005` Collatz, `COMB-002` Ramsey witnesses, `COMB-039` Erdos #142 local "
     "density; all parents remain **OPEN**).")
edit("ARCHITECTURE.md",
     "| `research/runs/` | Three exact finite Track B computational pilots "
     "(`LOG-002_antihydra_pilot/`, `NT-005_collatz_parity_pilot/`, "
     "`COMB-002_ramsey_witness_pilot/`) with strict non-claim bounds |",
     "| `research/runs/` | Four exact finite Track B computational pilots "
     "(`LOG-002_antihydra_pilot/`, `NT-005_collatz_parity_pilot/`, "
     "`COMB-002_ramsey_witness_pilot/`, `COMB-039_erdos142_local_density/`) with strict "
     "non-claim bounds |")
edit("ARCHITECTURE.md", "3 Track B probes, rubric sensitivity", "4 Track B probes, rubric sensitivity")
edit("CITATION.cff",
     "3 finite Track B probes (LOG-002, NT-005, COMB-002), a rubric sensitivity diff tool,",
     "4 finite Track B probes (LOG-002, NT-005, COMB-002, COMB-039), a rubric sensitivity diff tool,")
edit(".zenodo.json",
     "3 Track B exact finite probes (LOG-002 Antihydra, NT-005 Collatz, COMB-002 Ramsey witnesses),",
     "4 Track B exact finite probes (LOG-002 Antihydra, NT-005 Collatz, COMB-002 Ramsey witnesses, "
     "COMB-039 Erdos #142 local density),")
edit("README.md",
     "**3 finite Track B probes** (`LOG-002` Antihydra, `NT-005` Collatz, `COMB-002` "
     "Ramsey witnesses) whose parent problems stay open.",
     "**4 finite Track B probes** (`LOG-002` Antihydra, `NT-005` Collatz, `COMB-002` "
     "Ramsey witnesses, `COMB-039` Erdos #142 local density) whose parent problems stay open.")

# ---- FAIR metadata generator ------------------------------------------------------
edit("scripts/generate_fair_metadata.py",
     "3 finite Track B probes (LOG-002, NT-005, COMB-002), ",
     "4 finite Track B probes (LOG-002, NT-005, COMB-002, COMB-039), ")
edit("scripts/generate_fair_metadata.py",
     '        ("research/runs/COMB-002_ramsey_witness_pilot/RESULTS.json", "application/json", '
     '"Track B finite exact probe: COMB-002 constructive Ramsey lower-bound witnesses"),',
     '        ("research/runs/COMB-002_ramsey_witness_pilot/RESULTS.json", "application/json", '
     '"Track B finite exact probe: COMB-002 constructive Ramsey lower-bound witnesses"),\n'
     '        ("research/runs/COMB-039_erdos142_local_density/RESULTS.json", "application/json", '
     '"Track B finite exact probe: COMB-039 Erdos #142 bounded-difference local density function"),\n'
     '        ("docs/ERDOS_142_LOCAL_DENSITY.md", "text/markdown", '
     '"Academic white paper: Erdos #142 local density function, certified witnesses, findings register"),')
edit("scripts/generate_fair_metadata.py",
     '        "../research/runs/COMB-002_ramsey_witness_pilot/RESULTS.json",',
     '        "../research/runs/COMB-002_ramsey_witness_pilot/RESULTS.json",\n'
     '        "../research/runs/COMB-039_erdos142_local_density/RESULTS.json",')

failed = []
for rel, old, new in EDITS:
    path = ROOT / rel
    body = path.read_text(encoding="utf-8")
    count = body.count(old)
    if count != 1:
        failed.append((rel, old[:70], count))
        continue
    path.write_text(body.replace(old, new), encoding="utf-8", newline="")
    print("  patched:", rel, "|", old[:52].replace(chr(10), " "))

if failed:
    print()
    print("FAILED EDITS (expected exactly 1 occurrence):")
    for rel, snippet, count in failed:
        print("  ", rel, "|", repr(snippet), "->", count)
    sys.exit(1)
print()
print("all", len(EDITS), "edits applied")
