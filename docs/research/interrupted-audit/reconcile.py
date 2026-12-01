"""Reconcile metadata of the recovered Dec 1 notes against three immutable atlas trees."""

import argparse
import ast
import csv
import hashlib
import io
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path

BASE = "d987d4dc2e20fb2fe99de6f43d66ee288b38039f"
CUT = "ee93511a59c48e3d012e2c9e012a917b5d8029d5"
AUDIT = "2a9b2539b9341bda77b62a458202681eabd9aa01"
DOSSIER = "research_notes/Erdős 142 Opus research dossier"
ROOT = Path(__file__).resolve().parents[3]
SCOUTS = [
    "CODE_defects",
    "CODE_inventory",
    "LB_backlog",
    "LB_backlog_map",
    "SAT_backlog",
]
SCOUT_IDS = {30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 42}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def tree(ref):
    out = {}
    for item in git("ls-tree", "-rz", ref).split(b"\0"):
        if item:
            info, path = item.split(b"\t", 1)
            out[path.decode()] = info.split()[2]
    return out


def read_table(data, sep=","):
    return list(
        csv.DictReader(io.StringIO(data.decode("utf-8-sig"), newline=""), delimiter=sep)
    )


def write_table(path, header, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t", lineterminator="\n")
        out.writerow(header)
        out.writerows([value if value != "" else "-" for value in row] for row in rows)


def change(before, after):
    if before is None:
        return "added" if after is not None else "absent"
    if after is None:
        return "removed"
    return "same" if before == after else "modified"


def main(notes, output):
    output.mkdir(parents=True, exist_ok=True)
    base, cut, now = map(tree, (BASE, CUT, AUDIT))
    names = sorted(base.keys() | cut.keys() | now.keys())
    paths_rx = re.compile(
        r"(?<![\w./-])(?:"
        + "|".join(re.escape(p) for p in sorted(names, key=len, reverse=True))
        + r")(?![\w/-]|\.[\w])"
    )
    reconciled = notes / "reconciled"
    delta = sorted(reconciled.glob("D2*.csv"))
    tables = delta + [reconciled / (s + ".csv") for s in SCOUTS]
    readers = sorted(notes.glob("X2_*.md"))
    scouts = [
        p for p in sorted(notes.glob("[0-9][0-9]_*.md")) if int(p.name[:2]) in SCOUT_IDS
    ]
    other = [
        reconciled / p
        for p in [
            "DV_plan.md",
            "STYLE_lint_spec.md",
            "LBSketches.lean",
            "LBSketches2.lean",
            "LBTamper.lean",
            "tools/DV_plan_build.py",
        ]
    ]
    assert (len(delta), len(readers), len(scouts)) == (57, 11, 11)
    sources = {p: p.read_bytes() for p in tables + readers + scouts + other}
    data = {p: read_table(sources[p]) for p in tables}
    saved_ids = {r["id"] for r in data[reconciled / "LB_backlog.csv"]}
    registers = {}
    keys = defaultdict(set)
    lineage = defaultdict(set)
    saved_id_rx = re.compile(r"(?<![\w-])D2[A-Z]{2}-[A-Z]-\d+(?![\w-])")
    for source, idcol in [
        ("FINDINGS.tsv", "id"),
        ("BOUND_ZOO.csv", "id"),
        (DOSSIER + "/93_claims_ledger.csv", "global_id"),
        (DOSSIER + "/94_gaps_registry.csv", "global_id"),
        (DOSSIER + "/95_conflicts_register.csv", "global_id"),
        (DOSSIER + "/92_merge_log.csv", "map_row"),
    ]:
        for r in read_table(
            git("show", AUDIT + ":" + source), "\t" if source.endswith(".tsv") else ","
        ):
            obj = r[idcol]
            registers.setdefault(obj, set()).add(Path(source).stem)
            if r.get("dedup_key"):
                keys[r["dedup_key"]].add(obj)
            for field in ("merged_from", "origins", "map_row"):
                for id_ in saved_id_rx.findall(r.get(field, "")):
                    lineage[id_].add(obj)
    ids_rx = re.compile(
        r"(?<![\w-])(?:E142-[CGX]-\d+|LB-[A-Z]\d+|[A-Z][A-Z0-9]*\d+[A-Z]*)(?![\w-])"
    )
    key_ids = defaultdict(list)
    for p in delta:
        for r in data[p]:
            if r.get("dedup_key"):
                key_ids[r["dedup_key"]].append(r["local_id"])
    key_group = {k: v[0] for k, v in key_ids.items() if len(v) > 1}
    paths_rows, paths_docs = defaultdict(set), defaultdict(set)
    outputs, inventory = [], []
    for p, b in sources.items():
        name = p.relative_to(notes).as_posix()
        inventory.append((name, len(b), digest(b), len(data[p]) if p in data else ""))
        if p not in data:
            for path in set(paths_rx.findall(b.decode("utf-8-sig"))):
                paths_docs[path].add(name)
    for p, rows in data.items():
        for i, r in enumerate(rows, 1):
            assert None not in r and all(x is not None for x in r.values()), (p, i)
            locator = (
                r.get("local_id")
                or r.get("id")
                or r.get("source_id")
                or r.get("path")
                or ""
            )
            # Only the explicit linkage fields create ID links. IDs in descriptive prose do not.
            link_text = " ".join(
                r.get(k, "")
                for k in (
                    "our_reference",
                    "glm_finding_ids",
                    "source_id",
                    "backlog_ids",
                    "depends_on",
                )
            )
            refs = set(ids_rx.findall(link_text))
            refs.update(
                token
                for token in re.findall(
                    r"(?<![\w-])[A-Z][A-Z0-9_-]*(?![\w-])", link_text
                )
                if token in registers or token in saved_ids
            )
            lead_paths = sorted(
                set(
                    paths_rx.findall(
                        " ".join(
                            r.get(k, "")
                            for k in (
                                "artifact",
                                "file",
                                "path",
                                "source_refs",
                                "sources",
                                "evidence",
                                "evidence_today",
                                "already_formalized_where",
                            )
                        )
                    )
                )
            )
            for path in lead_paths:
                paths_rows[path].add((p.name, i))
            known = sorted(ref for ref in refs if ref in registers or ref in saved_ids)
            unknown = sorted(refs - set(known))
            dedup = r.get("dedup_key", "")
            shared = sorted(keys.get(dedup, ()))
            status = next(
                (
                    r[k]
                    for k in (
                        "our_verdict",
                        "verify_status",
                        "status",
                        "severity",
                        "level",
                        "best_level",
                    )
                    if r.get(k)
                ),
                "",
            )
            if p.stem == "CODE_inventory":
                status = "inventory"
            if p.stem == "SAT_backlog":
                status = "proposal"
            if p.stem.endswith("_nulls"):
                status = "search log"
            fields = json.dumps(
                r, sort_keys=True, ensure_ascii=False, separators=(",", ":")
            ).encode()
            outputs.append(
                (
                    p.name,
                    i,
                    locator,
                    digest(fields),
                    status,
                    ";".join(known),
                    ";".join(unknown),
                    key_group.get(dedup, ""),
                    ";".join(shared),
                    ";".join(sorted(lineage.get(locator, ()))),
                    ";".join(lead_paths),
                )
            )
    # The planner's RAW declaration is a literal. Read it as data without running draft code.
    planner = ast.parse(sources[other[-1]].decode("utf-8-sig"))
    (raw,) = (
        ast.literal_eval(st.value)
        for st in planner.body
        if isinstance(st, ast.Assign)
        and isinstance(st.targets[0], ast.Name)
        and st.targets[0].id == "RAW"
    )
    plan = sources[other[0]].decode("utf-8-sig")
    advances = dict(
        re.findall(r"^\| (DA-\d+) \| [^\n]*? \| ([^|]*) \|$", plan, re.MULTILINE)
    )
    mapping = [
        (
            lane,
            local,
            ";".join(targets),
            ";".join(
                sorted(
                    {
                        "queued"
                        if advances[t].strip().startswith("check ")
                        else "deferred"
                        for t in targets
                    }
                )
            ),
        )
        for lane, items in raw.items()
        for local, targets in items.items()
    ]
    assert len(advances) == 66 and len(mapping) == 127
    assert len(outputs) == sum(len(rr) for rr in data.values())
    write_table(
        output / "inputs.tsv",
        ["local_source", "bytes", "sha256", "csv_records"],
        sorted(inventory),
    )
    write_table(
        output / "rows.tsv",
        [
            "source_csv",
            "data_record",
            "source_id",
            "record_sha256",
            "reader_status",
            "known_explicit_ids",
            "unmatched_id_tokens",
            "shared_draft_key_group",
            "same_key_in_pinned_registers",
            "explicit_draft_id_in_pinned_lineage",
            "literal_artifact_paths",
        ],
        outputs,
    )
    write_table(
        output / "paths.tsv",
        [
            "repo_path",
            "base_to_cut",
            "cut_to_audit",
            "csv_records_naming_path",
            "note_or_plan_files_naming_path",
        ],
        [
            (
                p,
                change(base.get(p), cut.get(p)),
                change(cut.get(p), now.get(p)),
                len(paths_rows[p]),
                ";".join(sorted(paths_docs[p])),
            )
            for p in names
        ],
    )
    write_table(
        output / "advances.tsv",
        ["reader", "reader_item", "triage_groups", "saved_plan_selection"],
        mapping,
    )
    print(
        f"{len(inventory)} inputs, {len(outputs)} CSV records, {len(mapping)} proposal rows, {len(advances)} triage groups, {len(names)} distinct paths"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "notes",
        type=Path,
        help="directory containing the recovered X2 notes and reconciled/",
    )
    parser.add_argument(
        "output", type=Path, help="directory for the four metadata tables"
    )
    args = parser.parse_args()
    main(args.notes, args.output)
