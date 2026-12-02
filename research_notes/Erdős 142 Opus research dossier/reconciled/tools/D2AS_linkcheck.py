# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Relative-link check for the Astra delta files at commit ee93511a59 (tree listing from git ls-tree, read-only).
import re, sys, posixpath, urllib.parse, pathlib
tree = set(l.strip() for l in open("tree_cut.txt", encoding="utf-8"))
dirs = set()
for t in tree:
    p = posixpath.dirname(t)
    while p:
        dirs.add(p); p = posixpath.dirname(p)
base = pathlib.Path("../d2as_cut")
files = [p for p in base.rglob("*.md")]
files = [p for p in files if str(p.relative_to(base)).replace("\\","/").startswith(("seats/astra","lab/astra","lean/","lab/CutoffDoubling"))]
miss = []
n = 0
for f in sorted(files):
    rel = str(f.relative_to(base)).replace("\\", "/")
    txt = f.read_text(encoding="utf-8", errors="replace")
    for m in re.finditer(r"\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)", txt):
        link = m.group(1)
        if link.startswith(("http://", "https://", "mailto:", "#")): continue
        link = link.split("#")[0]
        if not link: continue
        link = urllib.parse.unquote(link)
        target = posixpath.normpath(posixpath.join(posixpath.dirname(rel), link))
        n += 1
        if target not in tree and target not in dirs:
            miss.append((rel, m.group(1), target))
print("links checked", n, "missing", len(miss))
sys.stdout.reconfigure(encoding="utf-8")
for r in miss: print(r)
