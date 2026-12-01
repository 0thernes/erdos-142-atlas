from pathlib import Path

p = Path("scripts/build_white_paper.py")
t = p.read_text(encoding="utf-8")

def rep(old, new, count=1):
    global t
    n = t.count(old)
    assert n == count, (old[:50], n)
    t = t.replace(old, new)

rep('VERSION = "0.2.0"\nDATE = "2026-11-30"', 'VERSION = "0.3.0"\nDATE = "2026-12-01"')

rep('''    ("google-ai-search/DIGEST.md", "Appendix I — The Google AI search mine (fidelity, leads, cautions)"),
]''', '''    ("google-ai-search/DIGEST.md", "Appendix I — The Google AI search mine (fidelity, leads, cautions)"),
    ("tsotchke/REPO_MAP.md", "Appendix J — The Tsotchke stack: 27 repos and the #142 fit matrix"),
    ("lab/BETA_DECAY.md", "Appendix K — The beta_3(D) ladder: exact to 38, interval at 39"),
    ("lab/RATIO_NOTE.md", "Appendix L — The r_3/r_j separation and the 1/62 density"),
    ("neon4-dossier/notes/SA_ROUND2_HALF_BARRIER_BREAK.md", "Appendix M — Round-2 SA and the five-tier hierarchy"),
    ("seats/astra-short-intervals.md", "Appendix N — The opposite-regime boundary table"),
    ("lab/astra_complement/README.md", "Appendix O — Complement triples at maximum sets"),
]''')

rep('At cutoff 27 a conditioned certificate gives `2/7 <= beta_3(27) <= 384/1321`.',
    'The strict-prefix method now gives exact `beta_3(D)` for `D = 27..38` (`2/7`, `8/29`, `10/37`, `10/39`) and the two-sided interval `3/13 <= beta_3(39) <= 61/250`.')

rep('A separate constant-moment construction gives `W(N) >= (N+1)/2` for `N >= 7`.',
    'A separate constant-moment construction gives `W(N) >= N/2 + N/(2q)` for `N >= 7` (`q` the least odd integer above `(N-1)/2`), hence `liminf (W(N)-N/2) >= 1`; the 15-site interval is `25/3 <= W(15) <= 433/51`.')

rep('The exact finite optimum over nonuniform moments remains open in general.',
    'The exact finite optimum over nonuniform moments remains open in general. The v0.3.0 pure linear round-two certificate gives limiting density at most `22829073/47500000 < 0.480613`. The hierarchy compares relaxations with separate feasible sets; upper certificates alone do not strictly order their unknown limits.')

rep('The asymptotic formula remains open.\n"""',
    'The asymptotic formula remains open. Appendix J maps 27 Tsotchke repos to the gaps: the annealer baseline matches exact `r_3(N)` at 19 of 21 lengths, and the closest Lee-Yang zero fits `N^-0.627` over the exact rows.\n"""')

p.write_text(t, encoding="utf-8")
print("builder updated")
