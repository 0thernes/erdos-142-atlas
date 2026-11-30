from pathlib import Path

def edit(path, old, new, count=1):
    p = Path(path)
    t = p.read_text(encoding="utf-8")
    n = t.count(old)
    assert n == count, (path, old[:60], n)
    p.write_text(t.replace(old, new), encoding="utf-8")

# VERSION
edit("VERSION", "0.1.0", "0.3.0")

# CITATION
edit("CITATION.cff", 'version: "0.1.0"', 'version: "0.3.0"')
edit("CITATION.cff", 'date-released: "2026-11-29"', 'date-released: "2026-12-01"')
edit("CITATION.cff", "records 154 findings across ten classes", "records 421 findings across ten classes")

# CHANGELOG: insert a 0.3.0 section after the header.
p = Path("CHANGELOG.md")
t = p.read_text(encoding="utf-8")
marker = "## Unreleased\n"
entry = """## 0.3.0 - 2026-12-01

- Exact `beta_3(D)` for `D = 27..38` by the strict-prefix method: `2/7`, `8/29`, `10/37`, `10/39`; `3/13 <= beta_3(39) <= 61/250` (width 43/3250). The D=27 theorem has two maximizing period-28 orbits; the method bypasses the raw De Bruijn memory wall.
- Round-2 Sherali-Adams breaks `1/2` at N=17 and its limit is at most `0.480612`; the five-tier hierarchy is LP1 > SA_R1 > SoS2 > SA_R2 > SoS4 >> r3.
- Opposite-regime boundary correction: at N=7,k=4 two deletions are needed; exact counts for 1 <= N <= 2k. Complement-triple census; r3/r65 positive-density form (1/62 at Raghavan 1/6).
- Tsotchke stack audit: 27 public repos mapped to #142 gaps; 3-body annealer baseline matches r3(N) at 19/21 lengths; Lee-Yang zero fit N^-0.627 (R^2 0.9988).
- Google-AI corrections C1-C19 applied; 421 findings / 104 bounds; white paper 0.3.0 with Appendices J-O.

"""
assert marker in t
t = t.replace(marker, entry + marker, 1)
p.write_text(t, encoding="utf-8")

# README status and cutoff paragraph
edit("README.md", "**Status:** working atlas, v0.1.0, 2026-11-29", "**Status:** working atlas, v0.3.0, 2026-12-01")

old = "Neon's `8/27` plateau ends at step 27. The critical graph has 81 periodic maximizers up to rotation. The cutoff-27 density lies between `2/7` and `384/1321`. All 27 unconditioned run-count inequalities together stop at `25/86`. Conditioning on a neighboring site gives the improvement. The single-gap certificate also gives `16/55` when steps 20 through 26 are allowed. [Orbit classification](lab/astra_step27/README.md) \u00b7 [Scalar certificate](lab/astra_phase_breaks/README.md) \u00b7 [Conditioned certificate and its obstruction](lab/astra_multilag/README.md)"
new = "Neon's `8/27` plateau ends at step 27. The strict-prefix method gives exact `\u03b2\u2083(27)=2/7`, `\u03b2\u2083(28)=8/29`, `\u03b2\u2083(29..36)=10/37`, `\u03b2\u2083(37..38)=10/39`, and `3/13 \u2264 \u03b2\u2083(39) \u2264 61/250`; the D=27 graph has two maximizing period-28 orbits. The cutoff ladder is now exact through 38, with D=39 the open rung. [Cutoff-27 orbits](lab/astra_cyclic27/README.md) \u00b7 [Prefix ladder](lab/astra_prefix_density/README.md) \u00b7 [Orbit classification](lab/astra_step27/README.md) \u00b7 [Scalar certificate](lab/astra_phase_breaks/README.md) \u00b7 [Conditioned certificate](lab/astra_multilag/README.md)"
edit("README.md", old, new)

# README counts line if present
p = Path("README.md")
t = p.read_text(encoding="utf-8")
t = t.replace("154 findings", "421 findings").replace("315 findings", "421 findings")
p.write_text(t, encoding="utf-8")

print("release 0.3.0 metadata updated")
