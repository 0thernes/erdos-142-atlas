# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Builds reconciled/D2AS_map.csv, D2AS_gaps.csv, D2AS_conflicts.csv, D2AS_nulls.csv, D2AS_imp.csv from the row data in
# D2AS_rows_map.py and D2AS_rows_extra.py, and checks them against the registers 93, 94 and 95.
# Usage (from reconciled/tools): py -3.12 D2AS_build.py [--out DIR] [--dossier DIR]
import csv, pathlib, re, sys, json
csv.field_size_limit(10**9)
HERE = pathlib.Path(__file__).resolve().parent
args = sys.argv[1:]
def opt(name, default):
    return pathlib.Path(args[args.index(name) + 1]) if name in args else default
OUT = opt("--out", HERE.parent)
DOSSIER = opt("--dossier", HERE.parent.parent)
sys.path.insert(0, str(HERE))
from D2AS_rows_extra import MAP, GAPS, GAP_HDR, CONFLICTS, CONF_HDR, NULLS, NULL_HDR, IMP, IMP_HDR

def load(name):
    with open(DOSSIER / name, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))
claims = load("93_claims_ledger.csv"); gaps_reg = load("94_gaps_registry.csv"); conf_reg = load("95_conflicts_register.csv")
key_of = {r["global_id"]: r["dedup_key"] for r in claims}
ids = set(key_of) | {r["global_id"] for r in gaps_reg} | {r["global_id"] for r in conf_reg}

CLASSES = {"bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"}
VERDICTS = {"agree", "partly", "disagree", "error-in-model", "new-to-us", "unverifiable"}
GSTAT = {"open", "fixed", "accepted", "refuted", "unknown"}
XSTAT = {"resolved", "open", "source-dependent", "moving-target", "equivocation"}
MODEL = "Astra 6.2 (GPT/Codex lane, as labelled in the repository; the files carry no model ID)"
problems = []

def ascii_ok(s, where):
    try:
        s.encode("ascii")
    except UnicodeEncodeError:
        problems.append("non-ascii in " + where)

def norm_decision(d):
    d = d.strip()
    if d.startswith("adopted; open:"):
        d = "open:" + d[len("adopted; open:"):]
    if d not in ("adopted", "reverted") and not d.startswith(("not adopted:", "open:")):
        problems.append("bad merge_decision: " + d[:60])
    return d

def write(name, hdr, rows):
    with open(OUT / name, "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(hdr)
        w.writerows(rows)
    return len(rows)

# ---- map
map_rows = []
for n, r in enumerate(MAP, 1):
    art, loc, claim, key, verdict, ref, ev, cls, dec = r
    if key.startswith("@"):
        k = key[1:]
        if k not in key_of:
            problems.append("unknown ledger id " + k); key = "META|k=-|unresolved|" + k
        else:
            key = key_of[k]
    for t in re.findall(r"E142-[CGX]-\d{4}", ref):
        if t not in ids: problems.append("unknown reference " + t)
    if verdict not in VERDICTS: problems.append("bad verdict %d %s" % (n, verdict))
    if cls and cls not in CLASSES: problems.append("bad class %d %s" % (n, cls))
    if not re.match(r"^(BOUND|VALUE|DENSITY|STATUS|FORMAL|COMPUTE|CONSTRUCT|HIST|SOURCE|METHOD|ANALOGY|HYP|META)\|k=[^|]*\|[^|]*\|[^|]*\|.+$", key):
        problems.append("bad dedup_key grammar %d %s" % (n, key[:80]))
    row = ["D2AS-M-%03d" % n, MODEL, loc, claim, key, verdict, ref, ev, cls, norm_decision(dec)]
    for c in row: ascii_ok(c, "map row %d" % n)
    map_rows.append(row)
nm = write("D2AS_map.csv", ["local_id", "model", "artifact", "model_claim", "dedup_key", "our_verdict", "our_reference", "evidence", "finding_class", "merge_decision"], map_rows)

# ---- gaps
grows = []
for n, g in enumerate(GAPS, 1):
    cls, title, detail, origin, status, nxt, linked, glm, cluster = g
    if cls not in CLASSES: problems.append("gap class %d %s" % (n, cls))
    if status not in GSTAT: problems.append("gap status %d %s" % (n, status))
    row = ["D2AS-G-%03d" % n, cls, title, detail, origin, status, nxt, linked, glm, cluster]
    for c in row: ascii_ok(c, "gap row %d" % n)
    grows.append(row)
ng = write("D2AS_gaps.csv", GAP_HDR, grows)

# ---- conflicts
crows = []
for n, c in enumerate(CONFLICTS, 1):
    topic, a, b, res, status, ev, cluster = c
    if status not in XSTAT: problems.append("conflict status %d" % n)
    row = ["D2AS-X-%03d" % n, topic, a, b, res, status, ev, cluster]
    for x in row: ascii_ok(x, "conflict row %d" % n)
    crows.append(row)
nc = write("D2AS_conflicts.csv", CONF_HDR, crows)

# ---- nulls
nrows = []
for n, c in enumerate(NULLS, 1):
    row = ["D2AS-N-%03d" % n] + list(c)
    for x in row: ascii_ok(x, "null row %d" % n)
    nrows.append(row)
nn = write("D2AS_nulls.csv", NULL_HDR, nrows)

# ---- improvements
irows = []
for n, i in enumerate(IMP, 1):
    file, loc, cls, sev, prob, fix, eff, kind = i
    if cls not in CLASSES: problems.append("imp class %d %s" % (n, cls))
    if kind not in {"edit", "add", "generate", "move", "delete"}: problems.append("imp kind %d" % n)
    row = ["D2AS-I-%03d" % n, file, loc, cls, sev, prob, fix, eff, kind]
    for x in row: ascii_ok(x, "imp row %d" % n)
    irows.append(row)
ni = write("D2AS_imp.csv", ["id", "file", "location", "class", "severity", "problem", "fix", "effort", "change_kind"], irows)

print(json.dumps({"map": nm, "gaps": ng, "conflicts": nc, "nulls": nn, "imp": ni, "problems": problems}, indent=1))
sys.exit(1 if problems else 0)
