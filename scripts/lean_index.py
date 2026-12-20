#!/usr/bin/env python3
"""Lean 4 source index for the Erdős #142 Atlas.

Scans every .lean file in the working tree and records, per file:

* the owning Lake project (or none),
* that project's pinned toolchain, read from its lean-toolchain file,
* whether the file imports Mathlib or FormalConjectures,
* the number of theorem/lemma declarations it contains,
* the number of *real* sorry terms, with line number and enclosing
  declaration,
* whether it uses native_decide or declares a custom axiom.

Every count is computed on comment-stripped source.  The lexer is shared with
the CI fence audit (scripts/lean_source.py), so this index and
scripts/lean_sorry_fence_audit.py cannot disagree about what counts as code:
line comments, nested block comments, doc blocks, string literals, character
literals and raw strings are all masked out before anything is counted.

This is a *static* scan.  It does not run the Lean kernel, does not build
anything, and does not require Lean or lake to be installed.

Outputs (both regenerated deterministically, byte for byte):

* docs/LEAN_INDEX.md  - the human-readable index,
* docs/LEAN_FENCE.tsv - the machine-readable per-file fence table.
"""
from __future__ import annotations

import argparse
import ast
import os
import re
import subprocess
import sys
from pathlib import Path

if __package__:
    from .lean_source import ADMIT, NAME, NATIVE_DECIDE, SORRY, axiom_names, keyword_view, mask_noncode
else:
    from lean_source import ADMIT, NAME, NATIVE_DECIDE, SORRY, axiom_names, keyword_view, mask_noncode

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".git", ".lake", ".tmp", ".cache", "target", "node_modules", "__pycache__"}

BT = chr(96)


def q(text):
    """Wrap text in Markdown code ticks."""
    return BT + text + BT


# ---------------------------------------------------------------- lexing ----

MODIFIERS = r"(?:private|protected|noncomputable|unsafe|partial|nonrec)"
DECL_LINE_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?"
    r"(?:" + MODIFIERS + r"[ \t]+)*"
    r"(?P<kind>theorem|lemma)(?:[ \t]+|(?=«))"
    r"(?P<name>" + NAME + r")"
)
BLOCK_LINE_RE = re.compile(r"^[ \t]*(?P<kind>namespace|section)[ \t]+(?P<name>[^\s]+)")
END_LINE_RE = re.compile(r"^[ \t]*end(?:[ \t]+(?P<name>[^\s]+))?(?![A-Za-z0-9_'])")
IMPORT_LINE_RE = re.compile(r"^[ \t]*import[ \t]+(?P<module>[^\s]+)", re.M)

MATHLIB_RE = re.compile(r"^Mathlib(\.|$)")
FORMAL_CONJECTURES_RE = re.compile(r"^FormalConjectures(ForMathlib)?(\.|$)")

# ---------------------------------------------------------------- projects ----

LAKEFILE_NAMES = ("lakefile.toml", "lakefile.lean")


def read_toolchain(project_dir):
    """Return the pinned toolchain channel of a Lake project, or "" if absent."""
    path = project_dir / "lean-toolchain"
    if not path.is_file():
        return ""
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""
    return text.strip()


def parse_lakefile_toml(project_dir):
    """Parse a lakefile.toml into (lean_lib, lean_exe, require) records."""
    path = project_dir / "lakefile.toml"
    try:
        import tomllib

        with path.open("rb") as handle:
            data = tomllib.load(handle)
    except Exception:
        return [], [], []
    libs = []
    for entry in data.get("lean_lib", []) or []:
        libs.append(
            {
                "name": str(entry.get("name", "")),
                "srcDir": str(entry.get("srcDir", "") or ""),
            }
        )
    exes = []
    for entry in data.get("lean_exe", []) or []:
        exes.append(
            {
                "name": str(entry.get("name", "")),
                "root": str(entry.get("root", "") or entry.get("name", "")),
                "srcDir": str(entry.get("srcDir", "") or ""),
            }
        )
    requires = [str(entry.get("name", "")) for entry in (data.get("require", []) or [])]
    return libs, exes, requires


def parse_lakefile_lean(project_dir):
    """Crude fallback parser for a lakefile.lean (no TOML available)."""
    path = project_dir / "lakefile.lean"
    try:
        text = path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return [], [], []
    libs = []
    exes = []
    requires = []
    for block in re.finditer(
        r"\[\[lean_(lib|exe)\]\](.*?)(?=\n\[\[|\Z)", text, flags=re.S
    ):
        kind = block.group(1)
        body = block.group(2)
        name = re.search(r'name\s*:?=\s*"([^"]*)"', body)
        root = re.search(r'root\s*:?=\s*"([^"]*)"', body)
        src = re.search(r'srcDir\s*:?=\s*"([^"]*)"', body)
        record = {
            "name": name.group(1) if name else "",
            "root": (root.group(1) if root else (name.group(1) if name else "")),
            "srcDir": src.group(1) if src else "",
        }
        (libs if kind == "lib" else exes).append(record)
    for match in re.finditer(r'require\s+"([^"]+)"', text):
        requires.append(match.group(1))
    return libs, exes, requires


def discover_projects(root):
    """Locate every Lake project in the tree and read its build configuration."""
    projects = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames if name not in SKIP_DIRS)
        names = set(filenames)
        if not set(LAKEFILE_NAMES) & names:
            continue
        project_dir = Path(dirpath)
        ident = project_dir.relative_to(root).as_posix()
        if "lakefile.toml" in names:
            libs, exes, requires = parse_lakefile_toml(project_dir)
        else:
            libs, exes, requires = parse_lakefile_lean(project_dir)
        projects.append(
            {
                "ident": ident,
                "dir": project_dir,
                "toolchain": read_toolchain(project_dir),
                "libs": libs,
                "exes": exes,
                "requires": requires,
            }
        )
    projects.sort(key=lambda item: item["ident"])
    return projects


def module_paths(project, root):
    """Map repo-relative module path -> build target description for a project.

    Keys are relative to the repository root, not to the project directory:
    a Lake library may declare a srcDir outside its own project (the "lean"
    project points at ../lab/...), and those modules are still repo paths.
    """
    base = project["dir"].resolve()
    repo = Path(root).resolve()
    modules = {}

    def resolve(src_dir):
        return (base / src_dir).resolve() if src_dir else base

    def repo_relative(path):
        try:
            return path.resolve().relative_to(repo).as_posix()
        except ValueError:
            return None

    for lib in project["libs"]:
        name = lib.get("name", "")
        if not name:
            continue
        src = resolve(lib.get("srcDir", ""))
        root_file = (src / (name + ".lean")).resolve()
        rel = repo_relative(root_file)
        if rel:
            modules[rel] = "lean_lib " + name
        sub = src / name
        if sub.is_dir():
            for candidate in sorted(sub.rglob("*.lean")):
                rel = repo_relative(candidate)
                if rel:
                    modules.setdefault(rel, "lean_lib " + name)
    for exe in project["exes"]:
        root_name = exe.get("root") or exe.get("name", "")
        if not root_name:
            continue
        src = resolve(exe.get("srcDir", ""))
        root_file = (src / (root_name + ".lean")).resolve()
        rel = repo_relative(root_file)
        if rel:
            modules.setdefault(rel, "lean_exe " + exe.get("name", root_name))
    return modules


# --------------------------------------------------------------- scanning ----


def scan_declarations(code, keywords=None):
    """Return (declarations, sorries) found in comment-stripped Lean source.

    A sorry is attached to the innermost declaration that is open at its
    position.  Openness is tracked with an indentation stack: a declaration at
    column C closes every open declaration at column >= C.  The result is a
    static approximation - it is a lexical reading of the source, not a parse
    tree.
    """
    declarations = []
    sorries = []
    blocks = []
    decl_stack = []

    if keywords is None:
        keywords = keyword_view(code)
    for number, (line, visible) in enumerate(zip(code.split("\n"), keywords.split("\n")), start=1):
        block = BLOCK_LINE_RE.match(line)
        if block:
            blocks.append((block.group("kind"), block.group("name")))
        else:
            end = END_LINE_RE.match(line)
            if end and blocks:
                name = end.group("name")
                if name:
                    for index in range(len(blocks) - 1, -1, -1):
                        if blocks[index][1] == name:
                            del blocks[index]
                            break
                else:
                    blocks.pop()

        decl = DECL_LINE_RE.match(line)
        if decl:
            namespace = [name for kind, name in blocks if kind == "namespace"]
            qualified = ".".join(namespace + [decl.group("name")])
            column = len(line) - len(line.lstrip())
            while decl_stack and decl_stack[-1][0] >= column:
                decl_stack.pop()
            decl_stack.append((column, qualified))
            declarations.append(
                {
                    "line": number,
                    "kind": decl.group("kind"),
                    "name": decl.group("name"),
                    "qualified": qualified,
                }
            )

        for _ in SORRY.finditer(visible):
            enclosing = decl_stack[-1][1] if decl_stack else ""
            column = len(line) - len(line.lstrip())
            sorries.append(
                {
                    "line": number,
                    "column": column,
                    "enclosing": enclosing,
                    "enclosing_kind": "",
                }
            )

    kinds = {item["qualified"]: item["kind"] for item in declarations}
    for item in sorries:
        item["enclosing_kind"] = kinds.get(item["enclosing"], "")
    return declarations, sorries


def analyse_source(code):
    """Compute every per-file fact from comment-stripped Lean source."""
    keywords = keyword_view(code)
    declarations, sorries = scan_declarations(code, keywords)
    imports = [match.group("module") for match in IMPORT_LINE_RE.finditer(code)]
    axioms = axiom_names(code, keywords)
    return {
        "declarations": declarations,
        "sorries": sorries,
        "imports": imports,
        "mathlib": any(MATHLIB_RE.match(module) for module in imports),
        "formal_conjectures": any(
            FORMAL_CONJECTURES_RE.match(module) for module in imports
        ),
        "native_decide": len(NATIVE_DECIDE.findall(keywords)),
        "custom_axioms": axioms,
        "admits": len(ADMIT.findall(keywords)),
    }


# ------------------------------------------------------------ enumeration ----


def enumerate_lean_files(root):
    """Return repo-relative POSIX paths of every .lean file outside build output."""
    names = set()
    if (root / ".git").exists():
        try:
            result = subprocess.run(
                [
                    "git",
                    "-c",
                    "core.quotepath=false",
                    "ls-files",
                    "-z",
                    "--cached",
                    "--others",
                    "--exclude-standard",
                    "--",
                    "*.lean",
                ],
                cwd=root,
                check=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
            )
        except (OSError, subprocess.CalledProcessError):
            result = None
        if result is not None:
            names = set(
                os.fsdecode(item) for item in result.stdout.split(b"\0") if item
            )
    if not names:
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = sorted(name for name in dirnames if name not in SKIP_DIRS)
            for name in sorted(filenames):
                if name.endswith(".lean"):
                    full = Path(dirpath) / name
                    names.add(full.relative_to(root).as_posix())
    return sorted(
        name
        for name in names
        if ".lake" not in Path(name).parts and (root / name).is_file()
    )


# ------------------------------------------------------ CI compile drivers ----

FIVE_FRONTS = ".github/workflows/five-fronts.yml"


def five_fronts_references(root, workflow):
    """Read the literal module lists without importing or executing the runner."""
    if "working-directory: lab/five_fronts" not in workflow:
        return set()
    runner = root / "lab/five_fronts/replay.py"
    if not runner.is_file():
        return set()
    literals = [
        ast.literal_eval(stmt.value)
        for stmt in ast.parse(runner.read_text(encoding="utf-8")).body
        if isinstance(stmt, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == "STUDIES" for t in stmt.targets
        )
    ]
    if len(literals) != 1:
        raise ValueError("Expected one literal STUDIES mapping in the Five Fronts runner")
    groups = set(re.findall(r"replay\.py ([a-z]+)\s*$", workflow, re.M))
    if 'replay.py "$project"' in workflow:
        for loop in re.findall(r"for project in ([a-z ]+); do", workflow):
            groups.update(loop.split())
    return {
        "lab/five_fronts/" + group + "/" + module.replace(".", "/") + ".lean"
        for group, modules in literals[0].items()
        if group in groups or "all" in groups
        for module in modules.split()
    }


CI_DRIVERS = (
    FIVE_FRONTS,
    ".github/workflows/ci.yml",
    "grok-dossier/lean-ci/run_all.sh",
    "grok-dossier/lean-ci/check_full_ci.py",
    "grok-dossier/lean-ci/check_statements.py",
    "grok-dossier/lean-core/run.sh",
    "scripts/verify_frontier_lean.py",
)


def ci_driver_info(root, projects):
    """Map each CI compile driver to the toolchain it pins."""
    project_toolchains = {p["ident"]: p["toolchain"] for p in projects}
    info = {}
    for driver in CI_DRIVERS:
        path = root / driver
        if not path.is_file():
            continue
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        tokens = sorted(
            set(re.findall(r"leanprover/lean4:v[0-9][0-9A-Za-z.\-]*", text))
        )
        toolchain = tokens[0] if tokens else ""
        if not toolchain:
            for ident, value in project_toolchains.items():
                if ident in driver:
                    toolchain = value
                    break
        info[driver] = {
            "text": text,
            "toolchain": toolchain,
            "dir": path.parent.relative_to(root).as_posix(),
        }
    return info


def ci_references(driver_text, relative, all_paths, driver_dir):
    """True when a CI driver mentions the file.

    A path suffix of at least two components is accepted.  A bare basename is
    accepted only when that basename is unique among the indexed files, or
    when the candidate lives in the driver's own directory - so a driver that
    says "TamperMustFail.lean" is credited with the copy next to it and not
    with the other copy of the same name.
    """
    parts = Path(relative).parts
    for index in range(len(parts) - 1):
        if "/".join(parts[index:]) in driver_text:
            return True
    if len(parts) == 1:
        return parts[0] in driver_text
    basename = parts[-1]
    if basename not in driver_text:
        return False
    siblings = [other for other in all_paths if Path(other).name == basename]
    if len(siblings) == 1:
        return True
    return "/".join(parts[:-1]) == driver_dir


# ------------------------------------------------------- recorded evidence ----

AXIOM_EVIDENCE_RE = re.compile(
    r"'(?P<name>[^']+)'\s+(?P<status>depends on axioms:\s*\[[^\]]*\]"
    r"|does not depend on any axioms)"
)
EVIDENCE_SUFFIXES = (".log", ".txt", ".out")


def collect_recorded_axioms(root):
    """Collect axiom reports the repository already recorded on disk.

    The map is keyed by the fully qualified declaration name printed by
    #print axioms.  Values record the reported axiom list and the file it
    came from, so a reader can check the evidence.
    """
    recorded = {}
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(name for name in dirnames if name not in SKIP_DIRS)
        for name in sorted(filenames):
            if not name.endswith(EVIDENCE_SUFFIXES):
                continue
            path = Path(dirpath) / name
            try:
                if path.stat().st_size > 4 * 1024 * 1024:
                    continue
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            if "depends on axioms" not in text:
                continue
            source = path.relative_to(root).as_posix()
            for match in AXIOM_EVIDENCE_RE.finditer(text):
                key = match.group("name")
                if key not in recorded:
                    recorded[key] = {
                        "status": match.group("status").strip(),
                        "source": source,
                    }
    return recorded


# ------------------------------------------------------------------ output ----

TSV_COLUMNS = (
    "path",
    "project",
    "toolchain",
    "mathlib",
    "declarations",
    "sorry",
    "native_decide",
    "custom_axiom",
    "in_lake_project",
)


def project_of(relative, projects, modules):
    """Assign a file to its Lake project.

    A file that is a module of a declared lean_lib/lean_exe belongs to that
    project.  Otherwise a file inside a project directory belongs to that
    project but is not a declared build target.  Everything else belongs to no
    Lake project.
    """
    for project in projects:
        target = modules.get(project["ident"], {}).get(relative)
        if target:
            return project, target
    best = None
    for project in projects:
        ident = project["ident"]
        prefix = "" if ident == "." else ident + "/"
        if relative.startswith(prefix):
            if best is None or len(ident) > len(best["ident"]):
                best = project
    if best is None:
        return None, ""
    return best, ""


def build_records(root, files, projects):
    modules = {
        project["ident"]: module_paths(project, root) for project in projects
    }
    drivers = ci_driver_info(root, projects)
    five_paths = five_fronts_references(root, drivers[FIVE_FRONTS]["text"]) if FIVE_FRONTS in drivers else set()
    records = []
    for relative in files:
        project, target = project_of(relative, projects, modules)
        record = {
            "path": relative,
            "project": project["ident"] if project else "",
            "toolchain": project["toolchain"] if project else "",
            "mathlib": False,
            "formal_conjectures": False,
            "declaration_count": 0,
            "sorry_count": 0,
            "native_decide": 0,
            "custom_axioms": [],
            "admits": 0,
            "sorries": [],
            "in_lake_project": bool(project),
            "target": target,
            "ci": "",
            "note": "",
            "readable": True,
            "comment_only": False,
        }
        path = root / relative
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            record["readable"] = False
            record["note"] = "unreadable: not valid UTF-8 (" + error.reason + ")"
            records.append(record)
            continue
        except OSError as error:
            record["readable"] = False
            record["note"] = "unreadable: " + (error.strerror or str(error))
            records.append(record)
            continue

        masked = mask_noncode(text)
        record["comment_only"] = not masked.strip()
        facts = analyse_source(masked)
        record["mathlib"] = facts["mathlib"]
        record["formal_conjectures"] = facts["formal_conjectures"]
        record["declaration_count"] = len(facts["declarations"])
        record["sorry_count"] = len(facts["sorries"])
        record["sorries"] = facts["sorries"]
        record["native_decide"] = facts["native_decide"]
        record["custom_axioms"] = facts["custom_axioms"]
        record["admits"] = facts["admits"]

        notes = []
        if record["comment_only"]:
            notes.append("no code: every line is inside a block or line comment")
        if target:
            notes.append("lake target (" + target + ")")
        elif record["in_lake_project"]:
            notes.append("in project dir; not a declared lake target")
        else:
            notes.append("not in any Lake project")
        if facts["formal_conjectures"]:
            notes.append("imports FormalConjectures")
        if record["admits"]:
            notes.append(str(record["admits"]) + " admit")
        if record["native_decide"]:
            notes.append(str(record["native_decide"]) + " native_decide")
        if record["custom_axioms"]:
            notes.append("custom axiom: " + ", ".join(record["custom_axioms"]))
        if not record["in_lake_project"]:
            hits = []
            for driver, details in drivers.items():
                referenced = (
                    relative in five_paths if driver == FIVE_FRONTS
                    else ci_references(details["text"], relative, files, details["dir"])
                )
                if referenced:
                    token = details["toolchain"] or "toolchain not pinned here"
                    hits.append(driver + " (" + token + ")")
            record["ci"] = "; ".join(hits)
            if hits:
                notes.append("CI driver reference: " + record["ci"])
        record["note"] = "; ".join(notes)
        records.append(record)
    records.sort(
        key=lambda item: (0 if item["project"] else 1, item["project"], item["path"])
    )
    return records


def render_tsv(records):
    lines = ["\t".join(TSV_COLUMNS)]
    for record in records:
        lines.append(
            "\t".join(
                [
                    record["path"],
                    record["project"] or "-",
                    record["toolchain"] or "-",
                    "yes" if record["mathlib"] else "no",
                    str(record["declaration_count"]),
                    str(record["sorry_count"]),
                    str(record["native_decide"]),
                    "yes" if record["custom_axioms"] else "no",
                    "yes" if record["in_lake_project"] else "no",
                ]
            )
        )
    return "\n".join(lines) + "\n"


def render_markdown(records, projects, recorded_axioms):
    total_files = len(records)
    total_declarations = sum(record["declaration_count"] for record in records)
    files_with_sorry = sum(1 for record in records if record["sorry_count"])
    total_sorries = sum(record["sorry_count"] for record in records)
    files_mathlib = sum(1 for record in records if record["mathlib"])
    files_fc = sum(1 for record in records if record["formal_conjectures"])
    unreadable = [record for record in records if not record["readable"]]
    with_axiom = sum(1 for record in records if record["custom_axioms"])
    with_native = sum(1 for record in records if record["native_decide"])
    with_admit = sum(1 for record in records if record["admits"])
    loose = [record for record in records if not record["in_lake_project"]]

    out = []
    add = out.append

    add("# Lean Source Index - Erdős #142 Atlas")
    add("")
    add("## What this index is")
    add("")
    add(
        "A complete, deterministic inventory of every Lean source file in this "
        "repository: which Lake project owns it, which toolchain pins it, "
        "whether it reaches Mathlib or FormalConjectures, how many "
        + q("theorem")
        + "/"
        + q("lemma")
        + " declarations it contains, and where the real "
        + q("sorry")
        + " holes are."
    )
    add("")
    add(
        "Every count is computed on **comment-stripped** source. Lean comments "
        "("
        + q("--")
        + " to end of line, "
        + q("/- ... -/")
        + " blocks including nested ones, "
        + q("/-! ... -/")
        + " doc blocks) and string, character and raw-string literals are "
        "masked out before anything is counted, using the shared lexer "
        + q("scripts/lean_source.py")
        + " that the CI fence audit ("
        + q("scripts/lean_sorry_fence_audit.py")
        + ") also uses. A "
        + q("sorry")
        + " mentioned in a docstring is therefore not a "
        + q("sorry")
        + "; a "
        + q("sorry")
        + " inside a string literal is not a "
        + q("sorry")
        + "."
    )
    add("")
    add("## How to regenerate")
    add("")
    add(BT * 3)
    add("python -B scripts/lean_index.py")
    add(BT * 3)
    add("")
    add(
        "The script is stdlib-only, needs neither Lean nor "
        + q("lake")
        + ", and is deterministic: two runs produce byte-identical "
        + q("docs/LEAN_INDEX.md")
        + " and "
        + q("docs/LEAN_FENCE.tsv")
        + ". Rows are sorted by project, then by path; files that belong to no "
        "Lake project are listed last."
    )
    add("")
    add("## The claim this index supports")
    add("")
    add(
        "> This index reports what the repository contains; it does not "
        "re-run the kernel."
    )
    add("")
    add(
        "Read this as an inventory of the source tree, not as a proof of "
        "anything. A file listed with zero "
        + q("sorry")
        + " here has not been elaborated, type-checked or kernel-checked by "
        "this script."
    )
    add("")
    add("## Summary")
    add("")
    add("| Metric | Value |")
    add("| --- | --- |")
    add("| " + q(".lean") + " files indexed | " + str(total_files) + " |")
    add("| Lake projects | " + str(len(projects)) + " |")
    add("| Files in no Lake project | " + str(len(loose)) + " |")
    add(
        "| "
        + q("theorem")
        + " + "
        + q("lemma")
        + " declarations | "
        + str(total_declarations)
        + " |"
    )
    add(
        "| Files with at least one real "
        + q("sorry")
        + " | "
        + str(files_with_sorry)
        + " |"
    )
    add("| Real " + q("sorry") + " occurrences | " + str(total_sorries) + " |")
    add("| Files importing Mathlib | " + str(files_mathlib) + " |")
    add("| Files importing FormalConjectures | " + str(files_fc) + " |")
    add(
        "| Files using "
        + q("native_decide")
        + " | "
        + str(with_native)
        + " |"
    )
    add(
        "| Files declaring a custom "
        + q("axiom")
        + " | "
        + str(with_axiom)
        + " |"
    )
    add("| Files using " + q("admit") + " | " + str(with_admit) + " |")
    add("| Files that could not be read | " + str(len(unreadable)) + " |")
    add("")
    add("## Per-project summary")
    add("")
    add(
        "| Project | Toolchain | Mathlib | Files | Declarations | "
        + q("sorry")
        + " |"
    )
    add("| --- | --- | --- | --- | --- | --- |")
    for project in projects:
        members = [r for r in records if r["project"] == project["ident"]]
        project_mathlib = any(r["mathlib"] for r in members)
        add(
            "| "
            + q(project["ident"])
            + " | "
            + q(project["toolchain"] or "unpinned")
            + " | "
            + ("yes" if project_mathlib else "no")
            + " | "
            + str(len(members))
            + " | "
            + str(sum(r["declaration_count"] for r in members))
            + " | "
            + str(sum(r["sorry_count"] for r in members))
            + " |"
        )
    add(
        "| _(no Lake project)_ | _(none)_ | "
        + ("yes" if any(r["mathlib"] for r in loose) else "no")
        + " | "
        + str(len(loose))
        + " | "
        + str(sum(r["declaration_count"] for r in loose))
        + " | "
        + str(sum(r["sorry_count"] for r in loose))
        + " |"
    )
    add("")
    for project in projects:
        requires = ", ".join(project["requires"]) or "none"
        add("- " + q(project["ident"]) + " requires: " + requires)
    add("")
    add("## Per-file index")
    add("")
    add(
        "| Path | Project | Toolchain | Declarations | "
        + q("sorry")
        + " | Mathlib | Note |"
    )
    add("| --- | --- | --- | --- | --- | --- | --- |")
    for record in records:
        project_cell = (
            q(record["project"]) if record["project"] else "_(none)_"
        )
        toolchain_cell = (
            q(record["toolchain"]) if record["toolchain"] else "_(none)_"
        )
        add(
            "| "
            + q(record["path"])
            + " | "
            + project_cell
            + " | "
            + toolchain_cell
            + " | "
            + str(record["declaration_count"])
            + " | "
            + str(record["sorry_count"])
            + " | "
            + ("yes" if record["mathlib"] else "no")
            + " | "
            + record["note"]
            + " |"
        )
    add("")
    add("## Every real " + q("sorry"))
    add("")
    if total_sorries == 0:
        add(
            "No real "
            + q("sorry")
            + " was found in any indexed file."
        )
    else:
        add(
            str(total_sorries)
            + " real "
            + q("sorry")
            + " occurrence(s) in "
            + str(files_with_sorry)
            + " file(s). Every one is listed below with its line number and "
            "the declaration that encloses it."
        )
        add("")
        add(
            "| File | Line | Enclosing declaration | Recorded axiom status |"
        )
        add("| --- | --- | --- | --- |")
        for record in records:
            for entry in record["sorries"]:
                if entry["enclosing"]:
                    enclosing = (
                        q(entry["enclosing_kind"])
                        + " "
                        + q(entry["enclosing"])
                    )
                else:
                    enclosing = "_(file scope)_"
                evidence = recorded_axioms.get(entry["enclosing"])
                if evidence is None and "." in entry["enclosing"]:
                    evidence = recorded_axioms.get(entry["enclosing"].split(".")[-1])
                if evidence:
                    status = (
                        evidence["status"]
                        + " _(recorded in "
                        + q(evidence["source"])
                        + ")_"
                    )
                else:
                    status = "_not recorded by the repository_"
                add(
                    "| "
                    + q(record["path"])
                    + " | "
                    + str(entry["line"])
                    + " | "
                    + enclosing
                    + " | "
                    + status
                    + " |"
                )
    add("")
    add("## Files with no code")
    add("")
    comment_only = [record for record in records if record["comment_only"]]
    if not comment_only:
        add("Every indexed file contains at least one line of Lean code.")
    else:
        add(
            str(len(comment_only))
            + " file(s) contain no Lean code at all: every line sits inside a "
            "block comment or a line comment. Text that looks like a theorem "
            "or a " + q("sorry") + " in such a file is not Lean code, so this "
            "index counts neither."
        )
        add("")
        for record in comment_only:
            add("- " + q(record["path"]))
    add("")
    add("## Files not in any Lake project")
    add("")
    if not loose:
        add(
            "Every indexed "
            + q(".lean")
            + " file belongs to a Lake project."
        )
    else:
        add(
            str(len(loose))
            + " files lie outside the detected Lake projects. This table lists references "
            "in the build scripts and workflows inspected by the index. For Five Fronts, "
            "the index reads the module lists in "
            + q("lab/five_fronts/replay.py")
            + " and the selected projects in "
            + q(FIVE_FRONTS)
            + ". Check the logs for the revision in question to establish whether a build passed. "
            "A blank entry leaves the build status undetermined."
        )
        add("")
        add(
            "| Path | Declarations | "
            + q("sorry")
            + " | Mathlib | CI driver reference |"
        )
        add("| --- | --- | --- | --- | --- |")
        for record in loose:
            add(
                "| "
                + q(record["path"])
                + " | "
                + str(record["declaration_count"])
                + " | "
                + str(record["sorry_count"])
                + " | "
                + ("yes" if record["mathlib"] else "no")
                + " | "
                + (record["ci"] or "_not referenced by a CI driver_")
                + " |"
            )
    add("")
    add("## Limits")
    add("")
    add(
        "- This is a **static lexical scan**, not a kernel run. Nothing here "
        "was elaborated, type-checked, or replayed by the Lean kernel."
    )
    add(
        "- A file listed as clean (no "
        + q("sorry")
        + ", no custom "
        + q("axiom")
        + ", no "
        + q("native_decide")
        + ") may still fail to compile. Absence of "
        + q("sorry")
        + " is a necessary, not a sufficient, condition for a checked proof."
    )
    add(
        "- A "
        + q("sorry")
        + " that is not visible to this scan - for example one introduced by a "
        "macro, a "
        + q("variable")
        + " elaboration, or a syntax extension Lean can only resolve by "
        "elaborating - would not be reported. The scan reads source text, not "
        "the elaborated term."
    )
    add(
        "- Declaration counting is lexical: a "
        + q("theorem")
        + " or "
        + q("lemma")
        + " written at the start of a line is counted, and "
        + q("example")
        + " statements are not counted as declarations. Macro-generated "
        "declarations are not counted."
    )
    add(
        "- The enclosing declaration of a "
        + q("sorry")
        + " is resolved with an indentation stack, so it is the innermost "
        "declaration open at that point. It is a good approximation, not a "
        "parse."
    )
    add(
        "- Toolchain versions are read from each project's "
        + q("lean-toolchain")
        + " file. They say which compiler the project pins, not which "
        "compiler was actually available when the recorded results were "
        "produced."
    )
    add(
        "- Recorded axiom status is only what the repository already wrote "
        "down, in "
        + q("*.log")
        + " / "
        + q("*.txt")
        + " evidence files. A declaration with no recorded report is marked "
        "*not recorded*, which is not the same as *axiom-free*."
    )
    add(
        "- A recorded axiom report is matched by **declaration name**, not by "
        "file. The same name can appear in more than one file with different "
        "proofs, so the report may describe a different file's version of "
        "that declaration. Each row names the evidence file it came from; "
        "check that file before relying on the report."
    )
    add("")
    add("## Provenance")
    add("")
    add(
        "- Enumeration: every "
        + q(".lean")
        + " file Git knows about (tracked, plus untracked-but-not-ignored), "
        "excluding "
        + q(".lake")
        + " build output. "
        + str(total_files)
        + " files."
    )
    add(
        "- Lexer: "
        + q("scripts/lean_source.py::mask_noncode")
        + ", the same masking used by "
        + q("scripts/lean_sorry_fence_audit.py")
        + "."
    )
    add(
        "- Machine-readable twin of this document: "
        + q("docs/LEAN_FENCE.tsv")
        + " (one row per "
        + q(".lean")
        + " file)."
    )
    add("")
    return "\n".join(out)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Index every Lean source file in the Erdős #142 Atlas."
    )
    parser.add_argument(
        "--root",
        default=str(ROOT),
        help="Repository root to index (default: the repository this script lives in).",
    )
    args = parser.parse_args(argv)
    root = Path(args.root).resolve()

    projects = discover_projects(root)
    files = enumerate_lean_files(root)
    records = build_records(root, files, projects)
    recorded_axioms = collect_recorded_axioms(root)

    docs = root / "docs"
    docs.mkdir(parents=True, exist_ok=True)
    tsv_path = docs / "LEAN_FENCE.tsv"
    md_path = docs / "LEAN_INDEX.md"
    tsv_path.write_text(render_tsv(records), encoding="utf-8", newline="\n")
    md_path.write_text(
        render_markdown(records, projects, recorded_axioms),
        encoding="utf-8",
        newline="\n",
    )

    for record in records:
        if not record["readable"]:
            print(
                "WARNING: " + record["path"] + ": " + record["note"],
                file=sys.stderr,
            )

    print(
        "Lean index: "
        + str(len(records))
        + " .lean files in "
        + str(len(projects))
        + " Lake projects; "
        + str(sum(r["declaration_count"] for r in records))
        + " declarations; "
        + str(sum(r["sorry_count"] for r in records))
        + " real sorry in "
        + str(sum(1 for r in records if r["sorry_count"]))
        + " files; "
        + str(sum(1 for r in records if r["mathlib"]))
        + " files import Mathlib."
    )
    print("Wrote " + tsv_path.relative_to(root).as_posix())
    print("Wrote " + md_path.relative_to(root).as_posix())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
