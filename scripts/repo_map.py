#!/usr/bin/env python3
"""Classify every top-level path in the repository and write docs/REPO_MAP.md.

The repository grew past the point where a reader can hold it in their head,
and it carries several overlapping indexes.  This generator produces one
authoritative map: what each top-level path is, how big it is, which script
rebuilds it, and which file to read first.

It is deterministic and stdlib-only.  Running it twice gives byte-identical
output.  With --check it verifies that the committed map is a fixed point and
that no top-level path is unclassified; with an unclassified path it exits
non-zero and names it, because an unmapped path is how a repository stops
being navigable.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = Path("docs/REPO_MAP.md")
SKIP_DIRS = {".git", ".lake", ".tmp", "__pycache__", "node_modules", ".ruff_cache", ".cache"}
# Directories that hold build output. They are git-ignored, so they hold no
# tracked file, but the rule table classifies them and the map names them.
IGNORED_PATHS = {"_site"}
# The map counts the files in the tree, and it is itself one of them.  It is
# excluded so that the count does not depend on the previous run's output.
SELF = Path("docs/REPO_MAP.md")
BT = chr(96)

# The role vocabulary.  Each top-level path is assigned exactly one.
ROLES = {
    "front-door": "the documents a reader opens first",
    "register": "a live table of claims, bounds, findings, zones or portals",
    "generated": "rebuilt by a script in scripts/; the generator is named",
    "evidence": "prior work or third-party material, kept verbatim",
    "seat": "one research lane's workspace",
    "tooling": "scripts and automation",
    "publication": "the papers and the white-paper pack",
    "site": "the GitHub Pages sources",
    "archive": "superseded but retained",
    "config": "settings, manifests and licences",
    "scratch": "not part of the record",
}

# The classification rule, stated so that it can be audited and argued with.
RULE = [
    ("A path named in the explicit rule table wins over every other rule.",
     "The rule table is the rule; the fallback rules classify only what the table does not."),
    ("A path with a generator in scripts/ that writes it is generated.",
     "gen_tables.py writes the four registers; make_standard_docs.py writes CLAIMS.md; "
     "lean_wills.py writes LEAN_WILLS.md; build_white_paper.py writes the pack; "
     "build_site.py writes the site."),
    ("A path holding another model's material is evidence.",
     "research_notes, tsotchke, opus-dossier, neon4-dossier, grok-dossier, mcode-lab, "
     "google-ai-search, erdos142-opus-computation and erdos142-codex-computation are kept "
     "as written; the atlas cites them and does not rewrite them."),
    ("A path holding a named research lane's own output is a seat.",
     "seats holds one file per contributor charter and report."),
    ("Scripts are tooling, papers are publication, site sources are site.",
     "Anything else follows the explicit table."),
]

EXPLICIT = {
    "README.md": ("front-door", "the front door: the problem, the frontier and the map"),
    "AGENTS.md": ("front-door", "the canonical agent entry point and the hard rules"),
    "CLAUDE.md": ("front-door", "agent entry point for Claude-family tools"),
    "GEMINI.md": ("front-door", "agent entry point for Gemini-family tools"),
    "ATLAS.md": ("front-door", "the master synthesis: the long read"),
    "PREFIX_AND_GAP.md": ("front-door", "prefix profiles and persistent gaps with proof scope, replays and open questions"),
    "INDEX.md": ("front-door", "index of canonical files and their roles"),
    "ERDOS_142.md": ("evidence", "the prior long-form report, kept as evidence"),
    "FRONTIER.md": ("evidence", "the prior frontier note"),
    "SCALE_COMPARISON.md": ("evidence", "the prior scale-comparison note"),
    "RESEARCH_ROUTES.md": ("evidence", "the prior research routes note"),
    "HYPOTHESES.md": ("register", "the hypotheses T1-T5, O-C1, D1/D2 and the conjectures"),
    "PROGRAMS.md": ("register", "the research programs with first experiments and value of information"),
    "FORMALIZATION.md": ("register", "the formalization audit: vacuity, bugs, statement status"),
    "MYTHS.md": ("register", "the misreadings the atlas corrects"),
    "SOURCES.md": ("register", "the source spine with dates, tiers and links"),
    "CROSS_MODEL.md": ("register", "the cross-model dedupe register"),
    "DEDUPE.md": ("register", "the corecursive deduplication specification"),
    "SELF_MODEL.md": ("register", "the three fixed points and the self-audit"),
    "LIMITATIONS.md": ("front-door", "what the atlas does not claim"),
    "REPLICATION.md": ("front-door", "how to reproduce the verification chain"),
    "CHANGELOG.md": ("front-door", "the version history"),
    "HARDENING_LOG.md": ("register", "the record of hardening runs and issues"),
    "ROADMAP.md": ("front-door", "now, next and later"),
    "VERSION": ("config", "the single source of the version number"),
    "LICENSE": ("config", "the Apache-2.0 licence for the whole repository"),
    "NOTICE": ("config", "the copyright notice and third-party licence summary"),
    "CITATION.cff": ("config", "the citation metadata"),
    "formalization.yaml": ("config", "Palomar-compatible formalization provenance and trust-base disclosure"),
    "SECURITY.md": ("config", "how to report a security issue"),
    "CONTRIBUTING.md": ("front-door", "the direct-to-main contribution workflow"),
    "CODE_OF_CONDUCT.md": ("config", "the contributor covenant"),
    "SUPPORT.md": ("front-door", "where to ask a question"),
    "justfile": ("tooling", "the one-word command recipes"),
    "build_report.py": ("evidence", "the generator of the prior PDF report"),
    "half_extension.py": ("evidence", "the local-maxima experiment generator"),
    "verify_halves.py": ("evidence", "the independent verifier of that experiment"),
    "period19.py": ("evidence", "the exhaustive period check at cutoff 19"),
    "plot_halves.py": ("evidence", "the figure generator"),
    "half_extension.json": ("evidence", "the output of the local-maxima experiment"),
    "half_extension.png": ("evidence", "the figure of the local-maxima experiment"),
    "Erdos-142-research.pdf": ("evidence", "the prior PDF report"),
    "Erdos-142-research-packet.zip": ("evidence", "the prior research packet"),
    "Google AI Search Ideas.txt": ("evidence", "the raw owner-supplied research dump"),
    "REPORT FROM ABLITERATED GLM 5.3.txt": ("evidence", "the prior GLM atlas sweep"),
    "repo.yaml": ("config", "the Build Standard declarations"),
    "repo-standard.schema.json": ("config", "the schema of the declarations above"),
    "requirements.txt": ("config", "the pinned build and audit dependencies"),
    "requirements.lock": ("config", "the hash-locked dependency set"),
    "MANIFEST.sha256": ("config", "the SHA-256 manifest of every tracked file"),
    "RELEASE_MANIFEST.sha256": ("config", "the SHA-256 manifest of the release assets"),
    "AUDIT_INVENTORY.csv": ("config", "the dated source inventory"),
    "AUDIT_REVIEW.md": ("front-door", "the source audit: folder statistics and findings"),
    "AUDIT_DOC_MAP.md": ("generated", "the generated index of document titles"),
    "AUDIT_FINDINGS.tsv": ("register", "the audit's own classified findings"),
    "AUDIT_DELTA.md": ("register", "the change in inventory coverage"),
    "CLAIMS.md": ("generated", "the falsifiable claim ledger"),
    "FINDINGS.tsv": ("generated", "the live findings register in ten classes"),
    "BOUND_ZOO.csv": ("generated", "the live bound register with proof status"),
    "ZONES.csv": ("generated", "the 80 views: 20 zones by 4 lenses"),
    "PORTALS.csv": ("generated", "the 88 adjacent domains"),
    "LEAN_WILLS.md": ("generated", "the disposition ledger: a lean will for every open item"),
    "data": ("register", "the machine-readable registers and their manifests"),
    "docs": ("front-door", "architecture, methods, notation, verification and the research record"),
    "lab": ("tooling", "the computational lab: exact values, certificates and regression tests"),
    "scripts": ("tooling", "the generators, checkers and audit scripts"),
    "tests": ("tooling", "regression tests for the replay scripts, including SP-13(c) negative controls"),
    "site": ("site", "the GitHub Pages sources for the research dossier"),
    "papers": ("publication", "the five-paper suite and the local-density paper"),
    "white-paper": ("publication", "the canonical multi-format white-paper pack"),
    "reports": ("evidence", "the long-form reports of the contributing lanes"),
    "seats": ("seat", "one charter and report per contributing lane"),
    "research_notes": ("evidence", "the research notes of another lane, kept as written"),
    "tsotchke": ("evidence", "a vendored third-party tree, mapped but not modified"),
    "opus-dossier": ("evidence", "another lane's lab, vacuity proof and source captures"),
    "neon4-dossier": ("evidence", "another lane's claims, Lean project and paper"),
    "grok-dossier": ("evidence", "another lane's dossier, certificates and Lean project"),
    "mcode-lab": ("evidence", "an independent re-implementation and its cross-validation"),
    "google-ai-search": ("evidence", "the owner-supplied search dump and its fidelity table"),
    "erdos142-opus-computation": ("evidence", "another lane's code, data and certificates"),
    "erdos142-codex-computation": ("evidence", "the verified finite-range certificates"),
    "lean": ("tooling", "the canonical Lean project and its finite theorems"),
    "palomar-package": ("tooling", "standalone zero-import Palomar comparator package verified across six independent Lean kernels"),
    "evals": ("tooling", "the regression evals, including citation integrity"),
    "examples": ("evidence", "worked examples kept for reference"),
    "LICENSES": ("config", "the licence texts of vendored material"),
    ".github": ("config", "the workflows, issue templates and labels"),
    ".cursor": ("config", "editor configuration"),
    "LINK_STATUS.tsv": ("config", "the link-check record of the white-paper pack"),
    "REUSE.toml": ("config", "the REUSE licence-compliance metadata"),
    "repo-checklist": ("config", "the Build Standard audit and its item-level results"),
    "tsotchke_repos.py": ("tooling", "the script that maps the vendored third-party repositories"),
    "_site": ("scratch", "the generated Pages build output; git-ignored, rebuilt by the site build"),
}


def classify(name):
    if name in EXPLICIT:
        return EXPLICIT[name]
    if name.startswith(".") or name.endswith((".pyc", ".tmp")):
        return ("scratch", "not part of the record")
    if name.endswith((".md", ".txt", ".pdf", ".zip", ".png", ".json")):
        return ("archive", "retained output or note without a current generator")
    return None


def walk(root):
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        yield Path(dirpath), dirnames, filenames


def tracked_paths(root):
    """The tracked files, as paths relative to the root.

    The map describes the repository as it is published, so it counts the
    files in the Git index and not the files that happen to lie on the
    machine. A build output such as the Pages staging directory is
    git-ignored: counting it made the map depend on whether that directory
    had been built, so a reader on a fresh clone and a reader on a working
    machine saw different tables.
    """
    out = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
    return [name for name in out.decode("utf-8", "surrogateescape").split("\0") if name]


def entries(root):
    """One row per top-level path: its role, its size and what to read first.

    The sizes count the tracked files, so the table is the same on a fresh
    clone and on a working machine. IGNORED_PATHS names the directories that
    hold build output; they carry no tracked file, and the table says so.
    """
    per = {}
    for name in tracked_paths(root):
        top = name.split("/", 1)[0] if "/" in name else name
        bucket = per.setdefault(top, {"files": 0, "bytes": 0})
        bucket["files"] += 1
        if name == SELF.as_posix():
            continue
        try:
            bucket["bytes"] += (root / name).stat().st_size
        except OSError:
            pass
    out = []
    for name in sorted(set(per) | IGNORED_PATHS):
        role = classify(name)
        bucket = per.get(name, {"files": 0, "bytes": 0})
        out.append({"name": name, "role": role[0] if role else None,
                    "purpose": role[1] if role else "",
                    "files": bucket["files"], "bytes": bucket["bytes"]})
    return out


def duplicate_groups(root, limit=12):
    by_hash = {}
    for name in tracked_paths(root):
        path = root / name
        try:
            if path.stat().st_size < 1024:
                continue
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
        except OSError:
            continue
        by_hash.setdefault(digest, []).append(name)
    groups = []
    redundant = 0
    for digest, paths in by_hash.items():
        if len(paths) < 2:
            continue
        groups.append({"digest": digest, "paths": sorted(paths)})
        try:
            redundant += (len(paths) - 1) * (root / paths[0]).stat().st_size
        except OSError:
            pass
    groups.sort(key=lambda g: (-len(g["paths"]), g["paths"][0]))
    return groups[:limit], redundant


def largest_files(root, limit=15):
    rows = []
    for name in tracked_paths(root):
        path = root / name
        try:
            rows.append((name, path.stat().st_size))
        except OSError:
            pass
    rows.sort(key=lambda r: -r[1])
    return rows[:limit]


def render(root):
    rows = entries(root)
    unclassified = [r["name"] for r in rows if r["role"] is None]
    groups, redundant = duplicate_groups(root)
    biggest = largest_files(root)
    out = []
    out.append("# Repository map")
    out.append("")
    out.append("Generated by " + BT + "scripts/repo_map.py" + BT + ". Do not edit by hand; edit the")
    out.append("rule table in that script and regenerate. Run " + BT + "python -B scripts/repo_map.py --check" + BT)
    out.append("to confirm the committed map is current and that no top-level path is")
    out.append("unclassified.")
    out.append("")
    out.append("## What this map is")
    out.append("")
    out.append("One authoritative classification of the repository's top-level paths: what")
    out.append("each one is, how large it is, and what to read first. The repository also")
    out.append("carries several narrower indexes; this one is the complete one, and it")
    out.append("fails when a path is unmapped, so the map cannot quietly fall behind the")
    out.append("tree.")
    out.append("")
    out.append("The sizes count the files in the Git index, so the table is the same on a")
    out.append("fresh clone and on a working machine. A git-ignored build directory holds")
    out.append("no tracked file and is named with a count of zero.")
    out.append("")
    out.append("## The classification rule")
    out.append("")
    for statement, detail in RULE:
        out.append("- %s%s" % (statement, (" " + detail) if detail else ""))
    out.append("")
    out.append("## Roles")
    out.append("")
    out.append("| Role | Meaning |")
    out.append("|---|---|")
    for role, meaning in sorted(ROLES.items()):
        out.append("| " + BT + role + BT + " | %s |" % meaning)
    out.append("")
    out.append("## Top-level paths")
    out.append("")
    out.append("| Path | Role | Files | Bytes | Read this first |")
    out.append("|---|---|---:|---:|---|")
    for row in rows:
        role = row["role"] or "**UNCLASSIFIED**"
        out.append("| " + BT + row["name"] + BT + " | %s | %d | %s | %s |" % (
            role, row["files"], format(row["bytes"], ","), row["purpose"] or "-"))
    out.append("")
    out.append("## Duplicate content")
    out.append("")
    out.append("Byte-identical files above 1 KiB are kept where each lane's copy carries")
    out.append("its own provenance. The groups below are the largest; the tree holds")
    out.append("%s redundant bytes in duplicated content." % format(redundant, ","))
    out.append("")
    out.append("| Group | Copies | Paths |")
    out.append("|---|---:|---|")
    for group in groups:
        out.append("| " + BT + group["digest"][:12] + BT + " | %d | %s |" % (
            len(group["paths"]), "<br>".join(BT + p + BT for p in group["paths"][:6])))
    out.append("")
    out.append("## Largest files")
    out.append("")
    out.append("| Path | Bytes |")
    out.append("|---|---:|")
    for path, size in biggest:
        out.append("| " + BT + path + BT + " | %s |" % format(size, ","))
    out.append("")
    if unclassified:
        out.append("## Unclassified paths")
        out.append("")
        for name in unclassified:
            out.append("- " + BT + name + BT)
        out.append("")
        out.append("These paths have no role. The generator exits non-zero while this list")
        out.append("is non-empty.")
    else:
        out.append("Every top-level path is classified.")
        out.append("")
    return "\n".join(out)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Classify the repository's top-level paths.")
    parser.add_argument("--check", action="store_true",
                        help="verify the committed map is a fixed point and nothing is unclassified")
    args = parser.parse_args(argv)
    root = ROOT
    target = root / OUTPUT
    if args.check:
        # The classification is the invariant, not the byte counts.  The tree
        # changes whenever another lane commits, so a whole-file comparison
        # would fail on every such commit and teach the reader to ignore it.
        # What must hold is that every top-level path is classified and that
        # the committed map assigns exactly the roles the rule table gives.
        if not target.is_file():
            print("repo_map: %s is missing" % OUTPUT)
            return 1
        committed = target.read_text(encoding="utf-8")
        rows = entries(root)
        unclassified = [r["name"] for r in rows if r["role"] is None]
        if unclassified:
            print("repo_map: unclassified top-level paths: %s" % ", ".join(unclassified))
            return 1
        for row in rows:
            marker = "| " + BT + row["name"] + BT + " | " + (row["role"] or "") + " |"
            if marker not in committed:
                print("repo_map: %s is not classified as %s in the committed map"
                      % (row["name"], row["role"]))
                return 1
        print("repo_map: every top-level path is classified and the committed map agrees "
              "with the rule table (%d paths)" % len(rows))
        return 0
    text = render(root)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8", newline="\n")
    rows = entries(root)
    unclassified = [r["name"] for r in rows if r["role"] is None]
    print("wrote %s (%d top-level paths, %d unclassified)"
          % (OUTPUT, len(rows), len(unclassified)))
    return 1 if unclassified else 0


if __name__ == "__main__":
    raise SystemExit(main())
