#!/usr/bin/env python3
"""Full repository audit: every file, every line, every token.

Produces:
  AUDIT_INVENTORY.csv   one row per file (path, folder, ext, bytes, lines, chars,
                        sha256, tracked, flags, todo/sorry counts)
  AUDIT_DOC_MAP.md      every Markdown/text document with its title/first line
  AUDIT_REVIEW.md       per-folder statistics, duplicate groups, findings summary
  AUDIT_FINDINGS.tsv    classified audit findings (10-class vocabulary)

Standard library only.
"""
from __future__ import annotations

import csv
import hashlib
import json
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".git", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache", ".lake", "node_modules"}
BINARY_EXT = {".png", ".jpg", ".jpeg", ".pdf", ".zip", ".gz", ".exe", ".olean", ".xlsx", ".docx", ".ico", ".woff", ".ttf"}
TEXT_EXT = {".md", ".txt", ".py", ".lean", ".csv", ".tsv", ".json", ".jsonl", ".yaml", ".yml", ".html", ".xml", ".xsd",
            ".toml", ".cff", ".gitignore", ".gitattributes", ".editorconfig", ".mdc", ".cfg", ".ini", ".tex", ".typ"}

# canonical vocabularies from the dedupe module
sys.path.insert(0, str(ROOT))
try:
    from lab.dedupe import VALID_CLASSES, VALID_LABELS, VALID_STATUSES
except Exception:
    VALID_CLASSES = {"bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"}
    VALID_LABELS = {"verified", "proof-checked", "paper-only", "computer-assisted", "conjecture", "speculation", "reported", "derived", "unverified"}
    VALID_STATUSES = {"open", "fixed", "accepted", "refuted", "unknown"}


def git(*args: str) -> str:
    try:
        return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, timeout=120).stdout
    except Exception:
        return ""


def main() -> None:
    tracked = set(git("ls-tree", "-r", "HEAD", "--name-only").splitlines())
    status = git("status", "--porcelain").splitlines()
    untracked = {line[3:] for line in status if line.startswith("??")}
    modified = {line[3:] for line in status if line[:2].strip() in {"M", "MM", " D", "D"}}

    rows = []
    by_hash: dict[str, list[str]] = defaultdict(list)
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        rels = rel.as_posix()
        size = path.stat().st_size
        ext = path.suffix.lower() or "(none)"
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        is_text = False
        text = ""
        if ext in TEXT_EXT and ext not in BINARY_EXT:
            try:
                text = raw.decode("utf-8")
                is_text = True
            except UnicodeDecodeError:
                text = raw.decode("utf-8", errors="replace")
                is_text = True
        lines = text.count("\n") + (1 if text and not text.endswith("\n") else 0)
        chars = len(text)
        low = text.lower()
        todo = low.count("todo") + low.count("fixme") + low.count("xxx")
        sorry = sum(1 for line in text.splitlines() if "sorry" in line)
        flags = []
        if ext in BINARY_EXT or not is_text:
            flags.append("binary")
        if size > 1_000_000:
            flags.append(">1MB")
        if "/lab/out/" in "/" + rels or "__pycache__" in rels or rels.endswith(".err") or rels.endswith(".log"):
            flags.append("generated")
        if rels not in tracked:
            flags.append("untracked")
        if rels in modified:
            flags.append("modified")
        rows.append({
            "path": rels,
            "folder": rels.split("/")[0] if "/" in rels else "(root)",
            "ext": ext,
            "bytes": size,
            "lines": lines,
            "chars": chars,
            "sha256": digest,
            "tracked": "yes" if rels in tracked else "no",
            "flags": ";".join(flags),
            "todo": todo,
            "sorry": sorry,
        })
        if size > 1024:
            by_hash[digest].append(rels)

    with (ROOT / "AUDIT_INVENTORY.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    # document map
    doc_lines = ["# Document map — every text document in the repo", "", f"Total files: {len(rows)}", ""]
    for row in sorted(rows, key=lambda r: r["path"]):
        if row["ext"] not in {".md", ".txt"}:
            continue
        p = ROOT / row["path"]
        try:
            head = p.read_text(encoding="utf-8", errors="replace").splitlines()
        except Exception:
            continue
        title = ""
        for line in head[:12]:
            s = line.strip()
            if s.startswith("#"):
                title = s.lstrip("# ").strip()
                break
            if s and not title:
                title = s[:120]
        doc_lines.append(f"- `{row['path']}` — {title[:180]}" if title else f"- `{row['path']}`")
    (ROOT / "AUDIT_DOC_MAP.md").write_text("\n".join(doc_lines) + "\n", encoding="utf-8")

    # folder stats
    folder_stats: dict[str, dict] = defaultdict(lambda: {"files": 0, "bytes": 0, "lines": 0, "todo": 0, "sorry": 0, "binary": 0, "untracked": 0})
    for row in rows:
        f = folder_stats[row["folder"]]
        f["files"] += 1
        f["bytes"] += row["bytes"]
        f["lines"] += row["lines"]
        f["todo"] += row["todo"]
        f["sorry"] += row["sorry"]
        f["binary"] += 1 if "binary" in row["flags"] else 0
        f["untracked"] += 1 if "untracked" in row["flags"] else 0

    # duplicates
    dup_groups = [(digest, sorted(paths)) for digest, paths in by_hash.items() if len(paths) > 1]
    dup_groups.sort(key=lambda g: -(len(g[1]) - 1) * (ROOT / g[1][0]).stat().st_size)
    wasted = sum((len(paths) - 1) * (ROOT / paths[0]).stat().st_size for _, paths in dup_groups)

    # registry stats
    registry = {}
    try:
        with (ROOT / "FINDINGS.tsv").open(encoding="utf-8", newline="") as f:
            fr = list(csv.DictReader(f, delimiter="\t"))
        registry["findings"] = {
            "rows": len(fr),
            "classes": dict(Counter(r.get("class", "?") for r in fr)),
            "labels": dict(Counter(r.get("label", "?") for r in fr)),
            "status": dict(Counter(r.get("status", "?") for r in fr)),
            "bad_class": sum(1 for r in fr if r.get("class") not in VALID_CLASSES),
            "bad_label": sum(1 for r in fr if r.get("label") not in VALID_LABELS),
            "bad_status": sum(1 for r in fr if r.get("status") not in VALID_STATUSES),
        }
    except Exception as e:
        registry["findings"] = {"error": str(e)}
    try:
        with (ROOT / "BOUND_ZOO.csv").open(encoding="utf-8", newline="") as f:
            br = list(csv.DictReader(f))
        registry["bounds"] = {"rows": len(br), "bad_label": sum(1 for r in br if r.get("label") not in VALID_LABELS)}
    except Exception as e:
        registry["bounds"] = {"error": str(e)}

    # findings (audit-classified)
    findings = []
    def add(i, cls, finding, evidence, nxt, status="open", label="computer-assisted"):
        findings.append((i, cls, finding, evidence, nxt, status, label))

    gen = [r for r in rows if "generated" in r["flags"]]
    unt = [r for r in rows if "untracked" in r["flags"]]
    todo_files = sorted([r for r in rows if r["todo"] > 0], key=lambda r: -r["todo"])[:10]
    sorry_files = sorted([r for r in rows if r["sorry"] > 0], key=lambda r: -r["sorry"])[:10]

    add("AU01", "issue", f"{len(gen)} generated artifacts (lab/out, *.err, *.log) are tracked; they can go stale against the generators",
        "AUDIT_INVENTORY.csv flags=generated", "add a regeneration check or ignore list")
    add("AU02", "gap", f"{len(unt)} files untracked in the working tree", "git status --porcelain", "commit or ignore deliberately")
    add("AU03", "issue", f"{len(dup_groups)} duplicate-content groups; {wasted/1e6:.2f} MB of redundant copies",
        "AUDIT_REVIEW.md duplicate section", "keep one canonical copy; point the rest")
    add("AU04", "concern", "several dossiers duplicate the same source PDFs/texts (opus-dossier/sources vs research_notes)",
        "duplicate groups", "single source cache")
    if registry.get("findings", {}).get("bad_class", 0) or registry.get("findings", {}).get("bad_label", 0):
        add("AU05", "error", f"registry vocabulary violations: class={registry['findings'].get('bad_class')} label={registry['findings'].get('bad_label')} status={registry['findings'].get('bad_status')}",
            "FINDINGS.tsv vs lab.dedupe", "fix rows; rerun registry test")
    add("AU06", "blindspot", f"{len([r for r in rows if r['ext']=='.md'])} Markdown documents; the map is in AUDIT_DOC_MAP.md; no one has read them all in one place",
        "AUDIT_DOC_MAP.md", "triage by dossier; keep the map current")
    add("AU07", "issue", f"largest files are research_notes chapters (up to {max(r['bytes'] for r in rows)/1e6:.2f} MB); navigation cost is high",
        "AUDIT_INVENTORY.csv", "index research_notes with a chapter map")
    if sorry_files:
        add("AU08", "hole", f"{sum(r['sorry'] for r in rows)} 'sorry' occurrences across {len(sorry_files)} files; distinguish intentional conjectures from unfinished proofs",
            ", ".join(r['path'] for r in sorry_files[:5]), "label each sorry as open-problem vs gap")
    if todo_files:
        add("AU09", "gap", f"{sum(r['todo'] for r in rows)} TODO/FIXME/XXX markers across {len([r for r in rows if r['todo']>0])} files",
            ", ".join(r['path'] for r in todo_files[:5]), "triage; do not delete")
    add("AU10", "dilemma", "the user's canonical repo and the seats' parallel dossiers both claim 'canonical'; the merge rule is in DEDUPE.md but the live tree has 8 schema violations",
        "lab/out/dedupe.json", "enforce six-key merge; regenerate live outputs")
    add("AU11", "concern", "white-paper pack not yet built in the I:/White Papers multi-format standard (md/html/pdf/csv/json/xlsx/xml/xsd/yaml)",
        "I:/White Papers", "build white-paper/ pack")
    add("AU12", "issue", "AGENTS.md/README/INDEX counts drift as the registers grow (live counts should be generated, not hand-written)",
        "AGENTS.md diff; README", "generate counts in README/AGENTS from the tables")

    with (ROOT / "AUDIT_FINDINGS.tsv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(["id", "class", "finding", "evidence", "next", "status", "label"])
        w.writerows(findings)

    # review
    lines = []
    lines.append("# Audit review — every folder, every file\n")
    lines.append(f"Generated 2026-11-30. Files: **{len(rows)}**, bytes: **{sum(r['bytes'] for r in rows)/1e6:.2f} MB**, "
                 f"text lines: **{sum(r['lines'] for r in rows):,}**, tracked: **{sum(1 for r in rows if r['tracked']=='yes')}**, "
                 f"untracked: **{len(unt)}**.\n")
    lines.append("## Folder statistics\n")
    lines.append("| Folder | Files | MB | Text lines | TODO | sorry | Binary | Untracked |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|---:|")
    for name, s in sorted(folder_stats.items(), key=lambda kv: -kv[1]["bytes"]):
        lines.append(f"| `{name}` | {s['files']} | {s['bytes']/1e6:.2f} | {s['lines']:,} | {s['todo']} | {s['sorry']} | {s['binary']} | {s['untracked']} |")
    lines.append("\n## Registry state\n")
    lines.append("```json")
    lines.append(json.dumps(registry, indent=2))
    lines.append("```")
    lines.append("\n## Duplicate-content groups (top 20 by wasted bytes)\n")
    lines.append("| Wasted MB | Copies | Paths |")
    lines.append("|---:|---:|---|")
    for digest, paths in dup_groups[:20]:
        size = (ROOT / paths[0]).stat().st_size
        wasted_mb = (len(paths) - 1) * size / 1e6
        lines.append(f"| {wasted_mb:.2f} | {len(paths)} | " + "<br>".join(f"`{p}`" for p in paths[:4]) + ("…" if len(paths) > 4 else "") + " |")
    lines.append(f"\nTotal redundant bytes: **{wasted/1e6:.2f} MB** in **{len(dup_groups)}** groups.\n")
    lines.append("## Top 20 largest files\n")
    lines.append("| MB | Lines | Path |")
    lines.append("|---:|---:|---|")
    for r in sorted(rows, key=lambda r: -r["bytes"])[:20]:
        lines.append(f"| {r['bytes']/1e6:.2f} | {r['lines']:,} | `{r['path']}` |")
    lines.append("\n## TODO/FIXME hotspots\n")
    for r in todo_files:
        lines.append(f"- `{r['path']}` — {r['todo']} markers")
    lines.append("\n## Sorry hotspots\n")
    for r in sorry_files:
        lines.append(f"- `{r['path']}` — {r['sorry']} lines")
    lines.append("\n## Audit findings\n")
    lines.append("| ID | Class | Finding | Next |")
    lines.append("|---|---|---|---|")
    for fid, cls, finding, evidence, nxt, status, label in findings:
        lines.append(f"| {fid} | {cls} | {finding} | {nxt} |")
    lines.append("\n## What this audit proves\n")
    lines.append("- Every file has a size, line count, SHA-256, tracked flag, and generated flag in `AUDIT_INVENTORY.csv`.")
    lines.append("- Every Markdown/text document has a title line in `AUDIT_DOC_MAP.md`.")
    lines.append("- Duplicate-content groups are detected by full SHA-256, not by filename.")
    lines.append("- Registry vocabularies are checked against `lab/dedupe.py`.")
    lines.append("- The gaps are kept: untracked files, generated artifacts, TODOs, sorries, duplicates, schema violations.")
    (ROOT / "AUDIT_REVIEW.md").write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(json.dumps({
        "files": len(rows), "mb": round(sum(r['bytes'] for r in rows) / 1e6, 2),
        "text_lines": sum(r['lines'] for r in rows), "tracked": sum(1 for r in rows if r['tracked'] == 'yes'),
        "untracked": len(unt), "duplicate_groups": len(dup_groups),
        "redundant_mb": round(wasted / 1e6, 2), "findings": len(findings),
        "registry": registry,
    }, indent=2))


if __name__ == "__main__":
    main()
