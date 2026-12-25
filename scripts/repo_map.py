#!/usr/bin/env python3
"""Classify every top-level path in the repository and write docs/REPO_MAP.md.

The repository grew past the point where a reader can hold it in their head,
and it carries several overlapping indexes.  This generator produces one
authoritative map: what each top-level path is, how big it is, which script
rebuilds it, and which file to read first.

Generate from a single staged Git tree. The role check is separate from
size statistics, which describe the snapshot used for generation.
"""
from __future__ import annotations

import argparse
import subprocess
from pathlib import Path

if __package__:
    from .make_manifest import hash_blobs
else:
    from make_manifest import hash_blobs

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = Path("docs/REPO_MAP.md")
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
    ".editorconfig": ("config", "editor whitespace and encoding settings"),
    ".env.example": ("config", "an example of local environment settings"),
    ".gitattributes": ("config", "Git file and line-ending rules"),
    ".gitignore": ("config", "files excluded from version control"),
    ".gitleaks.toml": ("config", "rules for scanning the tree for exposed credentials"),
    ".python-version": ("config", "the Python version used by the project"),
    ".zenodo.json": ("config", "the shared metadata template for future Zenodo releases"),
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
    "atlas-suite": ("site", "the public four-atlas views, shared catalogue ledger and refresh tooling"),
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
    if name.endswith((".pyc", ".tmp")):
        return ("scratch", "not part of the record")
    if name.endswith((".md", ".txt", ".pdf", ".zip", ".png", ".json")):
        return ("archive", "retained output or note without a current generator")
    return None


def staged_files(root):
    """Read names, byte counts and object IDs from the same Git index snapshot."""
    tree = subprocess.check_output(["git", "write-tree"], cwd=root).strip().decode("ascii")
    listing = subprocess.check_output(["git", "ls-tree", "-rlz", tree], cwd=root)
    files = {}
    for entry in listing.split(b"\0"):
        if not entry:
            continue
        header, path = entry.split(b"\t", 1)
        _, kind, oid, size = header.split()
        name = path.decode("utf-8")
        if kind != b"blob":
            raise ValueError(f"Expected a Git blob for {name}")
        files[name] = (oid, int(size))
    return files


def entries(files):
    per = {}
    for name, (_, size) in files.items():
        top = name.partition("/")[0]
        row = per.setdefault(top, {"files": 0, "bytes": 0})
        row["files"] += 1
        if name != SELF.as_posix():
            row["bytes"] += size
    rows = []
    for name in sorted(set(per) | IGNORED_PATHS):
        role, purpose = classify(name) or (None, "")
        rows.append({"name": name, "role": role, "purpose": purpose,
                     **per.get(name, {"files": 0, "bytes": 0})})
    return rows


def duplicate_groups(root, files, limit=12):
    """Identify duplicates by blob ID, then stream only the reported groups for SHA-256."""
    by_oid = {}
    for name, (oid, size) in files.items():
        if name != SELF.as_posix() and size >= 1024:
            by_oid.setdefault(oid, []).append(name)
    groups = [(oid, sorted(paths)) for oid, paths in by_oid.items() if len(paths) > 1]
    groups.sort(key=lambda item: (-len(item[1]), item[1][0]))
    redundant = sum((len(paths) - 1) * files[paths[0]][1] for _, paths in groups)
    shown = groups[:limit]
    digests, _ = hash_blobs([oid for oid, _ in shown], root=root) if shown else ({}, {})
    return [{"digest": digests[oid], "paths": paths} for oid, paths in shown], redundant


def render(root, files=None):
    if files is None:
        files = staged_files(root)
    rows = entries(files)
    unclassified = [r["name"] for r in rows if r["role"] is None]
    groups, redundant = duplicate_groups(root, files)
    sizes = [(name, size) for name, (_, size) in files.items() if name != SELF.as_posix()]
    biggest = sorted(sizes, key=lambda pair: (-pair[1], pair[0]))[:15]
    out = []
    out.append("# Repository map")
    out.append("")
    out.append("Stage the source changes, then run " + BT + "python -B scripts/repo_map.py" + BT)
    out.append("to regenerate this file. Edit the rule table in the script to change a role.")
    out.append("")
    out.append("Run " + BT + "python -B scripts/repo_map.py --check" + BT + " to verify the top-level roles.")
    out.append("File counts, byte totals and duplicate groups describe the staged Git tree")
    out.append("at generation time. The role check does not compare those statistics.")
    out.append("The map counts itself as one file and excludes its own bytes. Ignored")
    out.append("build directories have no tracked files. Unstaged edits are excluded.")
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
    out.append("Byte-identical files of at least 1 KiB are kept where each lane's copy carries")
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
                        help="verify each top-level classification, independently of size changes")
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
        names = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
        rows = entries({p.decode("utf-8"): (None, 0) for p in names.split(b"\0") if p})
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
    files = staged_files(root)
    text = render(root, files)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8", newline="\n")
    rows = entries(files)
    unclassified = [r["name"] for r in rows if r["role"] is None]
    print("wrote %s (%d top-level paths, %d unclassified)"
          % (OUTPUT, len(rows), len(unclassified)))
    return 1 if unclassified else 0


if __name__ == "__main__":
    raise SystemExit(main())
