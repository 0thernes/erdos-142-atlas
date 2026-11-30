# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Fill the generated tables of the Erdos 142 report from the dossier registers (read-only inputs).

A marker line '<!-- GEN:name -->' is replaced by '<!-- BEGIN GEN:name -->', the table and
'<!-- END GEN:name -->'; an existing BEGIN/END block is regenerated in place, so the script can
be re-run on a filled report.

Preserved in the finalize pass (2026-11-30 PT) from the report writer's ephemeral session
scratchpad (original SHA-256 3bca8761e095a44d4c2efa629c3aa4e5236a92e0681c4718d696f76ce4e40b46).
Changes: default paths resolve from this file's location; existing GEN blocks are regenerated;
asterisks in table cells are escaped so that GitHub does not render them as emphasis (QA-B-23);
the hash table names the preserved scripts by their project paths and stamps the time in PT.
The table logic is otherwise unchanged.

Usage: py -3.12 -I -B fill_tables.py [<notes_folder> <report_md>]
"""
import csv
import datetime
import glob
import hashlib
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path
from zoneinfo import ZoneInfo

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
NOTES_DEFAULT = HERE.parents[3]
ROOT = HERE.parents[5]
REPORT_DEFAULT = ROOT / "reports" / "Erd\u0151s 142 Opus research dossier.md"
ELL = "\u2026"
DASH = "\u2013"

CLASSES = ["bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"]
STATUSES_G = ["open", "unknown", "accepted", "fixed", "refuted"]
SEV = ["high", "medium", "low"]


def read_csv(path):
    with open(path, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def esc(s, n=None):
    s = " ".join(str(s).split())
    s = s.replace("|", "\\|")
    if n and len(s) > n:
        s = s[: n - 1].rstrip()
        if s.endswith("\\"):
            s = s[:-1].rstrip()
        s = s + ELL
    return s.replace("*", "\\*")


def fmt(n):
    return f"{n:,}"


def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def main():
    if len(sys.argv) > 2:
        notes, report = sys.argv[1], sys.argv[2]
    else:
        notes, report = str(NOTES_DEFAULT), str(REPORT_DEFAULT)
    rec = os.path.join(notes, "reconciled")
    gen = {}

    claims = read_csv(os.path.join(notes, "93_claims_ledger.csv"))
    tags = ["kernel-checked", "certificate-checked", "paper proof", "numerical", "conjecture", "documentary"]
    sts = ["confirmed", "corrected", "refuted", "unverified", "not-checked"]
    tx = defaultdict(Counter)
    for r in claims:
        tx[r["claim_tag"]][r["verify_status"]] += 1
    lines = ["| Claim tag | " + " | ".join(sts) + " | Total |", "|---|" + "---:|" * (len(sts) + 1)]
    coltot = Counter()
    for t in tags:
        row = [tx[t][s] for s in sts]
        coltot.update({s: tx[t][s] for s in sts})
        lines.append(f"| {t} | " + " | ".join(fmt(x) for x in row) + f" | {fmt(sum(row))} |")
    lines.append("| **all** | " + " | ".join(f"**{fmt(coltot[s])}**" for s in sts) + f" | **{fmt(len(claims))}** |")
    gen["claims_counts"] = "\n".join(lines)

    ref = [r for r in claims if r["verify_status"] == "refuted"]
    lines = ["| ID | Refuted claim, kept with its original wording (shortened) | Tag |", "|---|---|---|"]
    for r in ref:
        lines.append(f"| {r['global_id']} | {esc(r['statement'], 190)} | {r['claim_tag']} |")
    gen["claims_refuted"] = "\n".join(lines)

    gaps = read_csv(os.path.join(notes, "94_gaps_registry.csv"))
    cs = defaultdict(Counter)
    csev = defaultdict(Counter)
    for r in gaps:
        cs[r["class"]][r["status"]] += 1
        csev[r["class"]][r["severity"]] += 1
    hdr = "| Class | Rows | " + " | ".join(STATUSES_G) + " | high | medium | low |"
    lines = [hdr, "|---|" + "---:|" * (1 + len(STATUSES_G) + 3)]
    tot = Counter()
    for c in CLASSES:
        n = sum(cs[c].values())
        tot["rows"] += n
        vals = [cs[c][s] for s in STATUSES_G] + [csev[c][v] for v in SEV]
        for k, v in zip(STATUSES_G + SEV, vals):
            tot[k] += v
        lines.append(f"| {c} | {fmt(n)} | " + " | ".join(fmt(v) for v in vals) + " |")
    lines.append(f"| **all ten classes** | **{fmt(tot['rows'])}** | " + " | ".join(f"**{fmt(tot[k])}**" for k in STATUSES_G + SEV) + " |")
    gen["gap_class_counts"] = "\n".join(lines)

    hi = [r for r in gaps if r["severity"] == "high"]
    lines = ["| ID | Class | Status | Title (shortened; full text in the CSV) |", "|---|---|---|---|"]
    for r in hi:
        lines.append(f"| {r['global_id']} | {r['class']} | {r['status']} | {esc(r['title'], 150)} |")
    gen["gap_high"] = "\n".join(lines)

    conf = read_csv(os.path.join(notes, "95_conflicts_register.csv"))
    cst = Counter(r["status"] for r in conf)
    order = ["resolved", "open", "source-dependent", "moving-target", "equivocation"]
    lines = ["| Status | Conflicts |", "|---|---:|"] + [f"| {s} | {fmt(cst[s])} |" for s in order] + [f"| **total** | **{fmt(len(conf))}** |"]
    gen["conflict_status"] = "\n".join(lines)
    op = [r for r in conf if r["status"] == "open"]
    lines = ["| ID | Open conflict (topic as registered) |", "|---|---|"]
    for r in op:
        lines.append(f"| {r['global_id']} | {esc(r['topic'], 140)} |")
    gen["conflict_open"] = "\n".join(lines)

    ml = read_csv(os.path.join(notes, "92_merge_log.csv"))
    groups = {"GLM atlas (XG1 + XG2)": ("XG1", "XG2"), "Codex lane / Astra 6.2 seat (XCA)": ("XCA",),
              "other Claude Opus lane (XOO)": ("XOO",), "Neon 4, Gemini (XNE)": ("XNE",), "mcode-lab, MiniMax Code (XMC)": ("XMC",)}
    vs = ["agree", "partly", "new-to-us", "unverifiable", "disagree", "error-in-model"]
    lines = ["| Collection | Map rows | " + " | ".join(vs) + " | adopted | not adopted | open | error or disagree share |",
             "|---|" + "---:|" * (1 + len(vs) + 4)]
    tv = Counter()
    for name, prefs in groups.items():
        rows = [r for r in ml if r["map_row"].split("-")[0] in prefs]
        v = Counter(r["verdict"] for r in rows)
        d = Counter()
        for r in rows:
            x = r["decision"].strip().lower()
            if x.startswith("adopted"):
                d["adopted"] += 1
            elif x.startswith("not adopted") or x.startswith("not-adopted"):
                d["not adopted"] += 1
            elif x.startswith("open"):
                d["open"] += 1
            else:
                d["other"] += 1
        tv.update(v)
        tv["rows"] += len(rows)
        for k in ("adopted", "not adopted", "open"):
            tv["d_" + k] += d[k]
        share = (v["error-in-model"] + v["disagree"]) / len(rows) if rows else 0
        lines.append(f"| {name} | {fmt(len(rows))} | " + " | ".join(fmt(v[k]) for k in vs) +
                     f" | {fmt(d['adopted'])} | {fmt(d['not adopted'])} | {fmt(d['open'])} | {share*100:.1f}% |")
    share = (tv["error-in-model"] + tv["disagree"]) / tv["rows"]
    lines.append(f"| **all** | **{fmt(tv['rows'])}** | " + " | ".join(f"**{fmt(tv[k])}**" for k in vs) +
                 f" | **{fmt(tv['d_adopted'])}** | **{fmt(tv['d_not adopted'])}** | **{fmt(tv['d_open'])}** | {share*100:.1f}% |")
    gen["mergelog"] = "\n".join(lines)

    # nulls by topic, names parsed from 96 summary table
    names = {}
    counts = Counter()
    with open(os.path.join(notes, "96_null_search_register.md"), encoding="utf-8") as fh:
        sec = None
        for line in fh:
            if line.startswith("## "):
                sec = line[:6]
            m = re.match(r"^\| (T\d\d) \| ([^|]+) \| (\d+) \|", line)
            if sec and sec.startswith("## 2.") and m:
                names[m.group(1)] = m.group(2).strip()
            if sec and sec.startswith("## 3.") and re.match(r"^\| T\d\d\.", line):
                counts[line.split("|")[1].strip().split(".")[0]] += 1
    lines = ["| Topic | Name | Merged null rows |", "|---|---|---:|"]
    for t in sorted(counts):
        lines.append(f"| {t} | {esc(names.get(t, ''))} | {fmt(counts[t])} |")
    lines.append(f"| **all** | | **{fmt(sum(counts.values()))}** |")
    gen["nulls"] = "\n".join(lines)

    # inputs per prefix
    data = defaultdict(dict)
    for kind in ("claims", "gaps", "conflicts", "nulls"):
        for p in sorted(glob.glob(os.path.join(glob.escape(rec), f"*_{kind}.csv"))):
            pfx = os.path.basename(p).split("_")[0]
            data[pfx][kind] = len(read_csv(p))
    for p in sorted(glob.glob(os.path.join(glob.escape(rec), "X*_map.csv"))):
        pfx = os.path.basename(p).split("_")[0]
        data[pfx]["map"] = len(read_csv(p))
    role = {"AC": "cluster analogues-connections", "BG": "cluster beliefs-blockbusting", "CO": "cluster computation",
            "DL": "post-snapshot delta", "FA": "cluster formal-ai", "FV": "note 25 (formal variants)",
            "IL": "note 26a (imported lower bounds)", "IU": "note 26b (imported upper bounds)",
            "KR": "cluster k4plus-ratio-sources", "LO": "cluster k3-lower", "ML": "cluster meaning-asymptotic",
            "PL": "note 27 (plateau)", "SC": "cluster structure-critique", "SY": "note 97 (synthesis)",
            "UP": "cluster k3-upper", "XCA": "map Codex/Astra", "XG1": "map GLM (a)", "XG2": "map GLM (b)",
            "XMC": "map mcode-lab", "XNE": "map Neon 4", "XOO": "map other Opus lane"}
    lines = ["| Prefix | Role | claims | gaps | conflicts | nulls | map rows |", "|---|---|---:|---:|---:|---:|---:|"]
    t = Counter()
    for pfx in sorted(data):
        d = data[pfx]
        for k in ("claims", "gaps", "conflicts", "nulls", "map"):
            t[k] += d.get(k, 0)
        lines.append(f"| {pfx} | {role.get(pfx, '')} | " + " | ".join(fmt(d[k]) if k in d else DASH for k in ("claims", "gaps", "conflicts", "nulls", "map")) + " |")
    lines.append("| **all** | | " + " | ".join(f"**{fmt(t[k])}**" for k in ("claims", "gaps", "conflicts", "nulls", "map")) + " |")
    gen["inputs"] = "\n".join(lines)

    def sha(p):
        h = hashlib.sha256()
        with open(p, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
        return h.hexdigest()

    here = HERE.parent
    items = [(f"{rel(here / n)} ({what})", here / n) for n, what in (
        ("fill_tables.py", "this report's table generator"),
        ("count_registers.py", "this report's counting script"),
        ("check_tables.py", "table-shape check"),
        ("assert_numbers.py", "prose-count assertions"),
        ("sync_report_prose.py", "finalize-pass prose synchroniser"))]
    items += [(rel(os.path.join(notes, n)), os.path.join(notes, n)) for n in (
        "93_claims_ledger.csv", "94_gaps_registry.csv", "95_conflicts_register.csv", "96_null_search_register.md",
        "92_merge_log.csv")]
    lines = ["| File | SHA-256 at generation time |", "|---|---|"]
    for label, p in items:
        lines.append(f"| `{label}` | `{sha(p)}` |")
    now = datetime.datetime.now(ZoneInfo("America/Los_Angeles")).strftime("%Y-%m-%d %H:%M")
    lines.append("")
    lines.append(f"Tables marked as generated were produced by `fill_tables.py` at {now} PT from the registers above, "
                 "which were read only.")
    gen["script_hashes"] = "\n".join(lines)

    with open(report, encoding="utf-8", newline="") as fh:
        text = fh.read()
    filled, missing = [], []
    for name, table in gen.items():
        block = f"<!-- BEGIN GEN:{name} -->\n{table}\n<!-- END GEN:{name} -->"
        pat = re.compile(r"<!-- BEGIN GEN:" + re.escape(name) + r" -->.*?<!-- END GEN:" + re.escape(name) + r" -->", re.S)
        marker = f"<!-- GEN:{name} -->"
        if pat.search(text):
            text = pat.sub(lambda m: block, text, count=1)
            filled.append(name)
        elif marker in text:
            text = text.replace(marker, block)
            filled.append(name)
        else:
            missing.append(name)
    with open(report, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(text)
    left = re.findall(r"<!-- GEN:[a-z_]+ -->", text)
    print("filled", sorted(filled), "missing", missing, "left", left)


if __name__ == "__main__":
    main()
