"""One-off part 3: paper/main.tex - C7 table row, C11 table row, body paragraph.

LaTeX backslashes are written as single characters inside Python raw strings; the
JavaScript template literal above doubles them so the file receives exactly one.
"""
import pathlib

ROOT = pathlib.Path(r"Z:\unsolved-problems-mega-atlas")
path = ROOT / "paper" / "main.tex"
body = path.read_text(encoding="utf-8")

C11_ROW = (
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
    "attains a density above a published $\\alpha_{k,D}$. \\\\n"
)

EDITS = [
    (
        "C7 table row",
        "and \\code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$. & \\tcode{research/runs/} "
        "(\\tcode{LOG-002}, \\tcode{NT-005}, \\tcode{COMB-002})",
        "and \\code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$, and \\code{COMB-039} the "
        "Erdos~\\#142 bounded-difference local density function. & \\tcode{research/runs/} "
        "(\\tcode{LOG-002}, \\tcode{NT-005}, \\tcode{COMB-002}, \\tcode{COMB-039})",
    ),
    (
        "body paragraph count",
        "Three reproducible Track~B probes certify exact finite artifacts while affirming all "
        "parents remain \\textbf{OPEN}:",
        "Four reproducible Track~B probes certify exact finite artifacts while affirming all "
        "parents remain \\textbf{OPEN}:",
    ),
    (
        "body paragraph item (4)",
        "; renamed from \\code{COMB-001} in v2.9.0 after auditing that \\code{COMB-001} is "
        "Hadwiger's Conjecture).",
        "; renamed from \\code{COMB-001} in v2.9.0 after auditing that \\code{COMB-001} is "
        "Hadwiger's Conjecture); and (4)~\\code{COMB-039} the Erdos~\\#142 bounded-difference "
        "local density function $\\alpha_{k,D}$ (exactly computed and certified by an independent "
        "potential certificate plus a brute-force witness check, $256/256$ difference families "
        "$F \\subseteq \\{1,\\dots,8\\}$ classified, new values "
        "$\\alpha_{3,14..16}=6/19$, $\\alpha_{4,7..8}=6/11$, $\\alpha_{5,6}=11/17$, and a "
        "quantified failure of bounded-period witness search at $D=12$ of exactly $2/3363$; "
        "Erdos~\\#142 itself remains OPEN).",
    ),
    (
        "C11 table row",
        "Any claim marking an overarching parent ID solved. \\\\\n\\bottomrule",
        "Any claim marking an overarching parent ID solved. \\\\\n" + C11_ROW + "\\bottomrule",
    ),
]

for label, old, new in EDITS:
    count = body.count(old)
    if count != 1:
        print("  FAILED:", label, "->", count)
        continue
    body = body.replace(old, new)
    print("  patched:", label)

path.write_text(body, encoding="utf-8", newline="")
print("paper/main.tex written")
