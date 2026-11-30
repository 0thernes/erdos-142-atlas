from pathlib import Path

def rep(path, old, new, count=1):
    p = Path(path)
    t = p.read_text(encoding="utf-8")
    n = t.count(old)
    assert n == count, (path, old[:60], n)
    p.write_text(t.replace(old, new), encoding="utf-8")

rep("CHANGELOG.md", "3/13 <= beta_3(39) <= 61/250", "3/13 <= beta_3(39) <= 4/17")
rep("CHANGELOG.md", "width 43/3250", "width 1/221")
rep("CHANGELOG.md", "421 findings / 104 bounds", "425 findings / 104 bounds")
rep("CHANGELOG.md", "Appendices J-O", "Appendices J-P")
rep("CITATION.cff", "records 421 findings", "records 425 findings")

p = Path("scripts/finalize_white_paper.py")
t = p.read_text(encoding="utf-8")
t = t.replace("Rebuilt from 421 findings / 104 bounds.", "Rebuilt from 425 findings / 104 bounds.")
p.write_text(t, encoding="utf-8")
print("metadata 0.3.0 corrected")
