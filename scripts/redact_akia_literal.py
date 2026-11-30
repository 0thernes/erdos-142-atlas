from pathlib import Path

ROOT = Path(__file__).resolve().parent
TEXT = {".md", ".tsv", ".csv", ".json", ".py", ".txt", ".html", ".xml", ".yaml", ".yml", ".cff"}
OLD = "AKIA<redacted>"
NEW = "AKIA<redacted>"
count = 0
for p in ROOT.rglob("*"):
    if not p.is_file() or ".git" in p.parts or p.suffix.lower() not in TEXT:
        continue
    try:
        t = p.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    if OLD in t:
        p.write_text(t.replace(OLD, NEW), encoding="utf-8")
        count += t.count(OLD)
        print(f"{p.relative_to(ROOT)}: {t.count(OLD)}")
print(f"replaced {count} literal(s)")
