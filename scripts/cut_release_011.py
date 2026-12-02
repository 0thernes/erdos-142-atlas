from pathlib import Path

Path("VERSION").write_text("0.11.0\n", encoding="utf-8")

p = Path("CITATION.cff")
t = p.read_text(encoding="utf-8").replace('version: "0.10.0"', 'version: "0.11.0"')
p.write_text(t, encoding="utf-8")

entry = """## December 2, 2026 — v0.11.0 proof-carrying release

- Core Lean proves the full `r_3` table through `N = 48` in default CI; general-`k` tables reach `r_4(0..30)`, `r_5(0..28)`, `r_6(0..32)` with native bitmask kernels and forward-checked soundness.
- Kernel-checked LRAT/RUP soundness with six live CaDiCaL replays, four tamper controls and a zero-TCB `W(2;3) ≤ 9` certificate.
- Roth escape at `D = 12`: word 177 is bounded-difference free and not cyclic-free; `cap_3(Z_13/Z_15/Z_17/Z_19)` upper certificates and the exact `2/3363` margin.
- Constant separation E10 kernel-checked (555tery `2.219010` vs EHPS `2.220039`); Lasserre-2 certificate export; SAT LRAT bridge (54 SAT tests).
- Multi-AI dossier aliases (Antigravity, DeepSeek, all lanes), Pages rebuild, 143 lab + 26 site tests green.

"""
p = Path("CHANGELOG.md")
t = p.read_text(encoding="utf-8")
marker = "# Changelog\n\n"
assert marker in t
p.write_text(t.replace(marker, marker + entry, 1), encoding="utf-8")
print("version 0.11.0 and changelog written")
