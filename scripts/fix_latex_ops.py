from pathlib import Path

files = list(Path("papers/suite").glob("*.md")) + list(Path("papers/suite/generated").glob("*.md"))
n = 0
for p in files:
    t = p.read_text(encoding="utf-8")
    o = t
    t = t.replace(r"\<=", r"\le").replace(r"\>=", r"\ge").replace(r"\<", "<").replace(r"\>", ">")
    if t != o:
        p.write_text(t, encoding="utf-8")
        n += 1
        print(p, o.count("\\<="), o.count("\\>="), o.count("\\<"), o.count("\\>"))
print("files changed", n)
