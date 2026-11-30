# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Count rows in the Erdos 142 dossier registers (read-only).

Preserved in the finalize pass (2026-11-30 PT) from the report writer's ephemeral session
scratchpad (original SHA-256 a62112c19dcd3a319bb8798b0ae62ee15b457bcd2076c64edac9c1858d1eea68).
Changes: default paths resolve from this file's location; the JSON output starts with the
banner and author keys; without <out_json> the JSON is printed instead of written. The
counting logic is unchanged.

Usage: py -3.12 -I -B count_registers.py [<notes_folder> [<out_json>]]
Reads only; writes only <out_json> when given.
"""
import csv
import glob
import json
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
NOTES_DEFAULT = HERE.parents[3]
BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = ("Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report "
          "synchronizer), 2026-11-30 PT.")


def read_csv(path):
    with open(path, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def main():
    notes = sys.argv[1] if len(sys.argv) > 1 else str(NOTES_DEFAULT)
    out = sys.argv[2] if len(sys.argv) > 2 else None
    rec = os.path.join(notes, "reconciled")
    res = {}

    # 93 claims ledger
    claims = read_csv(os.path.join(notes, "93_claims_ledger.csv"))
    res["claims_total"] = len(claims)
    res["claims_by_tag"] = Counter(r["claim_tag"] for r in claims)
    res["claims_by_status"] = Counter(r["verify_status"] for r in claims)
    res["claims_by_glm"] = Counter(r["glm_label"] for r in claims)
    res["claims_by_type"] = Counter(r["dedup_key"].split("|")[0] for r in claims)
    tx = defaultdict(Counter)
    for r in claims:
        tx[r["claim_tag"]][r["verify_status"]] += 1
    res["claims_tag_x_status"] = {k: dict(v) for k, v in tx.items()}
    res["claims_merged_multi"] = sum(1 for r in claims if r.get("merged_from") and ";" in r["merged_from"])

    # raw cluster claims
    raw_claims = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "*_claims.csv"))):
        raw_claims[os.path.basename(p)] = len(read_csv(p))
    res["raw_claims_files"] = raw_claims
    res["raw_claims_total"] = sum(raw_claims.values())

    # 94 gaps registry
    gaps = read_csv(os.path.join(notes, "94_gaps_registry.csv"))
    res["gaps_total"] = len(gaps)
    res["gaps_by_class"] = Counter(r["class"] for r in gaps)
    res["gaps_by_status"] = Counter(r["status"] for r in gaps)
    res["gaps_by_severity"] = Counter(r["severity"] for r in gaps)
    cs = defaultdict(Counter)
    cse = defaultdict(Counter)
    for r in gaps:
        cs[r["class"]][r["status"]] += 1
        cse[r["class"]][r["severity"]] += 1
    res["gaps_class_x_status"] = {k: dict(v) for k, v in cs.items()}
    res["gaps_class_x_severity"] = {k: dict(v) for k, v in cse.items()}
    res["gaps_open_or_unknown"] = sum(1 for r in gaps if r["status"] in ("open", "unknown"))
    res["gaps_high"] = [
        {"id": r["global_id"], "class": r["class"], "status": r["status"], "title": r["title"]}
        for r in gaps if r["severity"] == "high"
    ]
    res["gaps_imported_glm"] = sum(1 for r in gaps if "Imported from GLM" in r["title"])

    raw_gaps = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "*_gaps.csv"))):
        raw_gaps[os.path.basename(p)] = len(read_csv(p))
    res["raw_gaps_files"] = raw_gaps
    res["raw_gaps_total"] = sum(raw_gaps.values())

    # 95 conflicts register
    conf = read_csv(os.path.join(notes, "95_conflicts_register.csv"))
    res["conflicts_total"] = len(conf)
    res["conflicts_by_status"] = Counter(r["status"] for r in conf)
    res["conflicts_open"] = [
        {"id": r["global_id"], "topic": r["topic"]} for r in conf if r["status"] == "open"
    ]
    raw_conf = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "*_conflicts.csv"))):
        raw_conf[os.path.basename(p)] = len(read_csv(p))
    res["raw_conflicts_files"] = raw_conf
    res["raw_conflicts_total"] = sum(raw_conf.values())

    # nulls
    raw_nulls = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "*_nulls.csv"))):
        raw_nulls[os.path.basename(p)] = len(read_csv(p))
    res["raw_nulls_files"] = raw_nulls
    res["raw_nulls_total"] = sum(raw_nulls.values())
    # merged null rows from 96 md: table rows in section 3 start with '| T'
    n96 = 0
    topics = Counter()
    with open(os.path.join(notes, "96_null_search_register.md"), encoding="utf-8") as fh:
        in3 = False
        for line in fh:
            if line.startswith("## 3."):
                in3 = True
            elif line.startswith("## 4."):
                in3 = False
            if in3 and re.match(r"^\| T\d\d\.", line):
                n96 += 1
                topics[line.split("|")[1].strip().split(".")[0]] += 1
    res["nulls_merged_rows_96"] = n96
    res["nulls_by_topic_96"] = dict(sorted(topics.items()))

    # 92 merge log
    ml = read_csv(os.path.join(notes, "92_merge_log.csv"))
    res["mergelog_total"] = len(ml)
    byc = defaultdict(Counter)
    byd = defaultdict(Counter)
    for r in ml:
        pref = r["map_row"].split("-")[0]
        byc[pref][r["verdict"]] += 1
        d = r["decision"].lower()
        if d.startswith("adopted"):
            dn = "adopted"
        elif d.startswith("not adopted") or d.startswith("not-adopted"):
            dn = "not adopted"
        elif d.startswith("open"):
            dn = "open"
        else:
            dn = d
        byd[pref][dn] += 1
    res["mergelog_verdicts_by_prefix"] = {k: dict(v) for k, v in byc.items()}
    res["mergelog_decisions_by_prefix"] = {k: dict(v) for k, v in byd.items()}
    res["mergelog_verdicts_all"] = dict(Counter(r["verdict"] for r in ml))

    # map files
    maps = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "X*_map.csv"))):
        rows = read_csv(p)
        maps[os.path.basename(p)] = {"rows": len(rows), "verdicts": dict(Counter(r.get("verdict", "") for r in rows))}
    res["maps"] = maps

    # per-cluster status counts from raw files
    per = {}
    for kind, col in (("claims", "verify_status"), ("gaps", "status"), ("conflicts", "status")):
        for p in sorted(glob.glob(os.path.join(glob.escape(rec), f"*_{kind}.csv"))):
            rows = read_csv(p)
            if rows and col in rows[0]:
                per[os.path.basename(p)] = dict(Counter(r[col] for r in rows))
    res["per_file_status"] = per
    gclass = {}
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "*_gaps.csv"))):
        rows = read_csv(p)
        if rows and "class" in rows[0]:
            gclass[os.path.basename(p)] = dict(Counter(r["class"] for r in rows))
    res["per_file_gap_class"] = gclass

    # convert Counters
    def conv(o):
        if isinstance(o, Counter):
            return dict(o)
        if isinstance(o, dict):
            return {k: conv(v) for k, v in o.items()}
        if isinstance(o, list):
            return [conv(x) for x in o]
        return o

    body = conv(res)
    payload = {"banner": BANNER, "author": AUTHOR}
    for k in sorted(body):
        payload[k] = body[k]
    text = json.dumps(payload, ensure_ascii=True, indent=1)
    if out:
        with open(out, "w", encoding="ascii", newline="\n") as fh:
            fh.write(text + "\n")
    else:
        print(text)
    print("ok", res["claims_total"], res["gaps_total"], res["conflicts_total"], res["raw_nulls_total"], n96,
          res["mergelog_total"], file=sys.stderr)


if __name__ == "__main__":
    main()
