# -*- coding: ascii -*-
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, release-compliance reader), 2026-12-01 PT.
"""D2RC link check (own code, standard library, read-only git).

Reads every Markdown file of the release/packaging/docs scope at the cut-off commit, extracts relative
Markdown links and backticked repository paths, and checks them against `git ls-tree` at the same commit.
Run from the project root:  py -3.12 -B <this file> <out.json>
"""
import json
import posixpath
import re
import subprocess
import sys
import urllib.parse

CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"
SCOPE = ["README.md", "CHANGELOG.md", "LIMITATIONS.md", "PREREGISTRATION.md", "REPLICATION.md", "SECURITY.md",
         "CONTRIBUTING.md", "HARDENING_LOG.md", "INDEX.md", "AUDIT_REVIEW.md", "AUDIT_DELTA.md", "THIRD_PARTY_NOTICES.md",
         "NOTICE"]


def git(*a):
    return subprocess.run(["git", "-c", "core.quotepath=false"] + list(a), stdout=subprocess.PIPE, check=True).stdout


tree = git("ls-tree", "-r", "--name-only", "-z", CUT).decode("utf-8").split("\0")[:-1]
files = set(tree)
dirs = set()
for f in tree:
    p = f
    while "/" in p:
        p = p.rsplit("/", 1)[0]
        dirs.add(p)
scope = list(SCOPE) + [f for f in tree if f.endswith(".md") and (f.startswith("docs/") or f.startswith("repo-checklist/") or f.startswith("site/"))]
LINK = re.compile(r"\]\(([^)\s]+)\)")
TICK = re.compile(r"`([A-Za-z0-9_./-]+\.(?:md|py|tsv|csv|json|lean|yml|yaml|toml|sh|txt|cpp|c|rs|sha256|cff))`")
res = {"cut": CUT, "md_files_scanned": 0, "links_checked": 0, "broken_links": [], "ticks_checked": 0, "broken_ticks": []}
for f in scope:
    if f not in files:
        continue
    text = git("show", "%s:%s" % (CUT, f)).decode("utf-8", "replace")
    res["md_files_scanned"] += 1
    base = posixpath.dirname(f)
    for m in LINK.finditer(text):
        t = m.group(1)
        if re.match(r"^[a-z][a-z0-9+.-]*:", t, re.I) or t.startswith("#") or t.startswith("mailto:"):
            continue
        path = urllib.parse.unquote(t.split("#", 1)[0].split("?", 1)[0])
        if not path:
            continue
        target = posixpath.normpath(posixpath.join(base, path))
        res["links_checked"] += 1
        if target not in files and target not in dirs and target + "/" not in dirs:
            res["broken_links"].append([f, t])
    for m in TICK.finditer(text):
        t = m.group(1)
        if "*" in t or t.startswith("http"):
            continue
        res["ticks_checked"] += 1
        cands = [t, posixpath.normpath(posixpath.join(base, t))]
        if not any(c in files for c in cands) and not any(x.endswith("/" + t) for x in files):
            res["broken_ticks"].append([f, t])
res["n_broken_links"] = len(res["broken_links"])
res["n_broken_ticks"] = len(res["broken_ticks"])
with open(sys.argv[1], "w", encoding="ascii") as fh:
    json.dump(res, fh, indent=1, sort_keys=True)
print("WROTE", sys.argv[1], res["md_files_scanned"], res["links_checked"], res["n_broken_links"], res["ticks_checked"], res["n_broken_ticks"])
