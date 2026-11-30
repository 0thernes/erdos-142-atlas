"""One-off part 2: the two paper/main.tex edits, using raw strings so that
LaTeX sequences such as \tcode and \bottomrule are not read as Python escapes."""
import pathlib
import sys

ROOT = pathlib.Path(r"Z:\unsolved-problems-mega-atlas")
path = ROOT / "paper" / "main.tex"
body = path.read_text(encoding="utf-8")

OLD_C7 = r"""and \code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$. & \tcode{research/runs/} (\tcode{LOG-002}, \tcode{NT-005}, \tcode{COMB-002})"""
NEW_C7 = r"""and \code{COMB-002} $7$ Ramsey witnesses up to $R(6,6)>101$, and \code{COMB-039} the Erdos~\#142 bounded-difference local density function. & \tcode{research/runs/} (\tcode{LOG-002}, \tcode{NT-005}, \tcode{COMB-002}, \tcode{COMB-039})"""

OLD_TAIL = r"""Any claim marking an overarching parent ID solved. \\
\bottomrule"""
NEW_TAIL = r"""Any claim marking an overarching parent ID solved. \\
C11 & \tagpa & The bounded-difference local density function $\alpha_{k,D}$ is exactly computable with machine-checkable certificates: $24/24$ pre-existing certificates reproduced by an independent solver with two independent certificate checkers; all $256$ difference families $F \subseteq \{1,\dots,8\}$ computed exactly ($54$ at exactly $4/9$, $202$ above, $0$ below); the $13$ minimal families at $4/9$ and $19$ maximal families above $4/9$ recomputed by a different decision procedure and identical; new values $\alpha_{3,14..16}=6/19$, $\alpha_{4,7..8}=6/11$, $\alpha_{5,6}=11/17$; $69$ $r_k(N)$ values cross-validated MILP-vs-branch-and-bound ($0$ conflicts); bounded-period witness search shown unsound (at $D=12$: $56/177$ vs $6/19$, gap $2/3363$). \textbf{Erdos \#142 remains OPEN.} & \tcode{research/runs/COMB-039_erdos142_local_density/}, \tcode{docs/ERDOS_142_LOCAL_DENSITY.md} & Any re-run disagrees on a density, frontier, or witness; a potential certificate fails on an edge; or a $\mathbb{Z}_p$ integer programme attains a density above a published $\alpha_{k,D}$. \\
\bottomrule"""

failed = []
for old, new in ((OLD_C7, NEW_C7), (OLD_TAIL, NEW_TAIL)):
    count = body.count(old)
    if count != 1:
        failed.append((old[:60], count))
        continue
    body = body.replace(old, new)
    print("  patched paper/main.tex:", repr(old[:52]))

if failed:
    print("FAILED:", failed)
    sys.exit(1)
path.write_text(body, encoding="utf-8", newline="")
print("paper/main.tex updated")
