from pathlib import Path

p = Path("scripts/build_white_paper.py")
t = p.read_text(encoding="utf-8")
t = t.replace("3/13 <= beta_3(39) <= 61/250", "3/13 <= beta_3(39) <= 4/17")
anchor = '    ("lab/astra_complement/README.md", "Appendix O — Complement triples at maximum sets"),\n]'
new = '    ("lab/astra_complement/README.md", "Appendix O — Complement triples at maximum sets"),\n    ("neon4-dossier/tsotchke-bridge/TSOTCHKE_ERDOS142_BRIDGE.md", "Appendix P — The Tsotchke bridge: five live results"),\n]'
assert anchor in t
t = t.replace(anchor, new)
p.write_text(t, encoding="utf-8")
print("builder: 4/17 + Appendix P")
