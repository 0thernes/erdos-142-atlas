#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Facts, generated tables and figures for the E142 paper series.

Reads only tracked repository files. Writes papers/suite/generated/*.md (tables that the
paper sources include), papers/suite/generated/facts.json (every number the papers quote
from the registers, with its source path) and papers/suite/figures/*.pdf|png.
Deterministic apart from the commit id it records. Needs matplotlib and graphviz `dot`
(papers/suite/requirements.txt).
"""
import csv, json, re, subprocess, sys, importlib.util, shutil
import os
import tempfile
import xml.etree.ElementTree as ET
from contextlib import contextmanager
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_sorry_fence_audit import audit_all
SUITE = Path(os.environ.get("E142_STAGED_SUITE", ROOT / "papers/suite"))
GEN = SUITE / "generated"; FIG = SUITE / "figures"
GEN.mkdir(exist_ok=True); FIG.mkdir(exist_ok=True)

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
plt.rcParams.update({"font.family": "DejaVu Serif", "font.size": 8, "pdf.fonttype": 42,
                     "svg.hashsalt": "e142", "figure.dpi": 150})
META = {"Creator": "papers/suite/tools/suite_data.py", "CreationDate": None}

spec = importlib.util.spec_from_file_location("moi", ROOT / "grok-dossier/tools/make_open_issues.py")
moi = importlib.util.module_from_spec(spec); spec.loader.exec_module(moi)

def tsv(p):
    with open(ROOT / p, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))
def csvr(p):
    with open(ROOT / p, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))
def git(*a):
    return subprocess.run(["git", "-c", "core.quotepath=false", *a], cwd=ROOT, capture_output=True, text=True, encoding="utf-8", check=True).stdout.strip()
SUB = str.maketrans("0123456789kKDNmjR", "₀₁₂₃₄₅₆₇₈₉ₖₖDNₘⱼR")
def typo(s):
    """Register text is ASCII; print it with the paper glyphs (≤ ≥ → ≠, β₃, r₃, Erdős)."""
    s = re.sub(r"(?<![<>=!])<=(?!=)", "≤", s); s = re.sub(r"(?<![<>=!])>=(?!=)", "≥", s)
    s = re.sub(r"(?<![-<])->", "→", s); s = s.replace("!=", "≠")
    s = re.sub(r"\b(beta|alpha)_\{?([0-9k])\}?", lambda m: {"beta": "β", "alpha": "α"}[m.group(1)] + m.group(2).translate(SUB), s)
    s = re.sub(r"\b(r|s|cap)_\{?([0-9k])\}?(?![\w,])", lambda m: m.group(1) + m.group(2).translate(SUB), s)
    s = re.sub(r"\bErdos\b(?! 142\\)", "Erdős", s)
    s = re.sub(r"\bSzemeredi\b", "Szemerédi", s)
    s = re.sub(r"\bFolner\b", "Følner", s)
    s = re.sub(r"\bRenyi\b", "Rényi", s)
    s = re.sub(r"\bKiral\b", "Kıral", s)
    s = re.sub(r"\b(beta|delta|alpha)\(", lambda m: {"beta": "β(", "delta": "δ(", "alpha": "α("}[m.group(1)], s)
    s = re.sub(r"\b([A-Za-z]+)_\{([^}]*)\}", r"⟦\1_{\2}⟧", s)
    s = re.sub(r"\b([A-Z])_([A-Z0-9])\b", r"⟦\1_\2⟧", s)
    return s
def esc(s, n=None):
    s = typo(s or "")
    s = (s or "").replace("\\", "\\\\").replace("|", "\\|").replace("\n", " ").replace("\r", " ").replace("^", "\\^").replace("~", "\\~").replace("*", "\\*")
    s = s.replace("<=", "≤").replace(">=", "≥")
    s = re.sub(r"AKIA[0-9A-Z]{16}", "AKIA-shaped token (elided)", s)
    s = s.replace("$", "\\$")
    if n and len(s) > n:
        s = s[: n - 1].rstrip()
        if s.count("⟦") > s.count("⟧"): s = s[: s.rindex("⟦")].rstrip()
        s += "…"
    return re.sub(r"⟦([^⟧]*)⟧", lambda m: "$" + m.group(1).replace("\\\\", "\\") + "$", s)

F = {}           # facts
SRC = {}         # fact -> source
def fact(k, v, src):
    F[k] = v; SRC[k] = src

findings = tsv("FINDINGS.tsv")
zoo = csvr("BOUND_ZOO.csv"); zones = csvr("ZONES.csv"); portals = csvr("PORTALS.csv")
sweep = tsv("grok-dossier/open_issues_sweep.tsv"); errata = tsv("grok-dossier/errata_status.tsv")
alex = tsv("grok-dossier/alex_only.tsv"); res = {r["id"]: r for r in tsv("grok-dossier/resolutions.tsv")}
conf = tsv("seats/CONFLICTS.tsv"); seen = {r["id"] for r in conf}
conf += [r for r in tsv("seats/grok-google-ai-conflicts.tsv") if r["id"] not in seen]
ledger = tsv("seats/grok-results-ledger.tsv")
dd = json.loads((ROOT / "lab/out/dedupe.json").read_text(encoding="utf-8"))
cov = csvr("lab/out/coverage.csv")
for r in sweep + conf:
    if r["id"] in res:
        r["src_status"] = r["status"]; r["status"] = res[r["id"]]["status"]; r["decision"] = res[r["id"]]["decision"]

fact("commit", git("rev-parse", "--short", "HEAD"), "git rev-parse HEAD (build time)")
manifest_paths = {
    "tree": "MANIFEST.sha256", "release": "RELEASE_MANIFEST.sha256",
    "data": "data/MANIFEST.sha256", "dossier": "grok-dossier/MANIFEST.sha256",
    "lab": "grok-dossier/lab/MANIFEST.sha256",
}
manifest_counts = {}
for key, path in manifest_paths.items():
    content = subprocess.check_output(["git", "show", f"{F['commit']}:{path}"], cwd=ROOT)
    entries = [line for line in content.splitlines() if line and not line.startswith(b"#")]
    if not entries or any(not re.fullmatch(rb"[0-9a-f]{64}  .+", line) for line in entries):
        raise ValueError(f"Malformed digest list in {path}")
    manifest_counts[key] = len(entries)
fact("manifest_rows", manifest_counts, ", ".join(manifest_paths.values()))
fact("version", (ROOT / "VERSION").read_text().strip(), "VERSION")
fact("tracked_files", len(git("ls-files").splitlines()), "git ls-files")
fact("commits", int(git("rev-list", "--count", "HEAD") or 0), "git rev-list --count HEAD")
fact("tags", git("tag", "--list", "v*").split(), "git tag --list v*")
fact("findings_rows", len(findings), "FINDINGS.tsv")
fence = audit_all()
fact("lean_fence", {key: fence[key] for key in
                    ("proved_files", "proved_theorems", "proved_sorries", "fenced_files", "fenced_sorries")},
     "scripts/lean_sorry_fence_audit.py at the paper's checked-out source revision")
fact("findings_by_class", dict(sorted(Counter(r["class"] for r in findings).items())), "FINDINGS.tsv class")
fact("findings_by_label", dict(sorted(Counter(r["label"] for r in findings).items())), "FINDINGS.tsv label")
fact("findings_by_status", dict(sorted(Counter(r["status"] for r in findings).items())), "FINDINGS.tsv status")
fact("findings_by_zone", dict(sorted(Counter(r["zone"] for r in findings).items())), "FINDINGS.tsv zone")
owners = Counter(moi.owner(r["id"]) for r in findings)
fact("findings_by_owner", dict(sorted(owners.items())), "FINDINGS.tsv ids, owner rule of grok-dossier/tools/make_open_issues.py")
fact("bound_zoo_rows", len(zoo), "BOUND_ZOO.csv")
fact("bound_zoo_by_type", dict(sorted(Counter(r["type"] for r in zoo).items())), "BOUND_ZOO.csv type")
fact("bound_zoo_by_label", dict(sorted(Counter(r["label"] for r in zoo).items())), "BOUND_ZOO.csv label")
fact("zones_rows", len(zones), "ZONES.csv"); fact("portals_rows", len(portals), "PORTALS.csv")
fact("zones_by_status", dict(sorted(Counter(r["status"] for r in zones).items())), "ZONES.csv status")
fact("portals_by_type", dict(sorted(Counter(r["type"] for r in portals).items())), "PORTALS.csv type")
fact("portals_by_distance", dict(sorted(Counter(r["distance"] for r in portals).items())), "PORTALS.csv distance")
fact("conflicts_unique", len(conf), "seats/CONFLICTS.tsv + seats/grok-google-ai-conflicts.tsv (unique ids)")
fact("conflicts_by_type", dict(sorted(Counter(r["type"] for r in conf).items())), "conflict files, type")
fact("ledger_rows", len(ledger), "seats/grok-results-ledger.tsv")
fact("ledger_by_status", dict(sorted(Counter(r.get("status", "") for r in ledger).items())), "seats/grok-results-ledger.tsv status")
fact("dedupe_counts", dd["counts"], "lab/out/dedupe.json counts")
fact("dedupe_strata", dd["stratification"]["counts"], "lab/out/dedupe.json stratification")
fact("dedupe_schema_violations", [v["id"] + ":" + ",".join(v["errors"]) for v in dd["schema_violations_claims"]], "lab/out/dedupe.json schema_violations_claims")
fact("dedupe_cycles", [c["nodes"] for c in dd["cycles"]], "lab/out/dedupe.json cycles")
def cats(rows):
    c = Counter(moi.cat(r["status"]) for r in rows); return {"closed": c["closed"], "handed off": c["handed off"], "open": c["open"]}
fact("register_sweep", cats(sweep) | {"items": len(sweep)}, "grok-dossier/open_issues_sweep.tsv + resolutions.tsv")
fact("register_errata", cats(errata) | {"items": len(errata)}, "grok-dossier/errata_status.tsv")
fact("register_conflicts", cats(conf) | {"items": len(conf)}, "conflict files + resolutions.tsv")
fact("register_findings_closed", sum(r["status"] in moi.CLOSED for r in findings), "FINDINGS.tsv status")
fact("alex_only", len(alex), "grok-dossier/alex_only.tsv")
fact("baseline_v037", moi.BASELINE, "grok-dossier/tools/make_open_issues.py BASELINE")

# cross-reference graph among register ids
ids = {r["id"] for r in findings} | {r["id"] for r in conf} | {r["id"] for r in errata} | {r["id"] for r in sweep} | {r["id"] for r in alex}
TOK = re.compile(r"\b([A-Z]{1,5}\d{1,3}[A-Z]?)\b")
edges = set(); corrects = set()
for r in findings:
    text = " ".join([r["finding"], r["evidence"], r["next"]])
    for t in set(TOK.findall(text)):
        if t in ids and t != r["id"]:
            edges.add((r["id"], t))
    for m in re.finditer(r"Corrects?:\s*([^.;]*)", text):
        for t in TOK.findall(m.group(1)):
            if t in ids and t != r["id"]:
                corrects.add((r["id"], t))
fact("xref_edges", len(edges), "FINDINGS.tsv text: id mentions that resolve to a register id")
fact("xref_corrects_edges", len(corrects), "FINDINGS.tsv text: 'Corrects:' mentions")
grp = lambda i: moi.owner(i) if i in {r["id"] for r in findings} else ("Conflicts" if i in {r["id"] for r in conf} else ("Errata" if re.fullmatch(r"E\d+", i) else ("Sweep" if i.startswith("OI") else "Alex-only")))
edges = sorted(edges); corrects = sorted(corrects)  # deterministic order for ties and graph output
agg = Counter((grp(a), grp(b)) for a, b in edges)
fact("xref_group_edges", {f"{a} -> {b}": n for (a, b), n in sorted(agg.items())}, "aggregated from xref_edges")
indeg = Counter(b for _, b in edges)
fact("xref_most_cited", sorted(indeg.items(), key=lambda x: (-x[1], x[0]))[:12], "xref_edges in-degree")

# ---------- generated markdown tables ----------
def table(head, rows):
    L = ["| " + " | ".join(head) + " |", "|" + "|".join("---" for _ in head) + "|"]
    L += ["| " + " | ".join(str(c) for c in r) + " |" for r in rows]
    return "\n".join(L) + "\n"
def write(name, text):
    (GEN / name).write_text(text, encoding="utf-8", newline="\n")

cl = sorted({r["class"] for r in findings}); lb = sorted({r["label"] for r in findings})
m = Counter((r["class"], r["label"]) for r in findings)
write("t_class_label.md", "Table: Findings register rows by class (rows) and label (columns). Source: `FINDINGS.tsv` at the build commit; generated by `papers/suite/tools/suite_data.py`.\n\n" +
      table(["class"] + lb + ["total"], [[c] + [m[(c, l)] or "·" for l in lb] + [sum(m[(c, l)] for l in lb)] for c in cl] + [["total"] + [sum(m[(c, l)] for c in cl) for l in lb] + [len(findings)]]))
ost = Counter((moi.owner(r["id"]), r["status"]) for r in findings); sts = sorted({r["status"] for r in findings})
write("t_owner_status.md", "Table: Findings register rows by owning lane and status. Owner follows the id-prefix rule in `grok-dossier/tools/make_open_issues.py`. Source: `FINDINGS.tsv`.\n\n" +
      table(["owner"] + sts + ["total"], [[o] + [ost[(o, s)] or "·" for s in sts] + [owners[o]] for o in sorted(owners)]))
zt = Counter((r["type"], r["label"]) for r in zoo); zty = sorted({r["type"] for r in zoo}); zl = sorted({r["label"] for r in zoo})
write("t_zoo.md", "Table: Bound-zoo rows by bound type and label. Source: `BOUND_ZOO.csv`.\n\n" +
      table(["type"] + zl + ["total"], [[t] + [zt[(t, l)] or "·" for l in zl] + [sum(zt[(t, l)] for l in zl)] for t in zty]))
pt = Counter((r["type"], r["distance"]) for r in portals); pty = sorted({r["type"] for r in portals}); pd = sorted({r["distance"] for r in portals})
write("t_portals.md", "Table: Portals (adjacent problems) by type and distance. Source: `PORTALS.csv`.\n\n" +
      table(["type"] + pd + ["total"], [[t] + [pt[(t, d)] or "·" for d in pd] + [sum(pt[(t, d)] for d in pd)] for t in pty]))
write("t_zones.md", "Table: The atlas zones (lenses). Source: `ZONES.csv`.\n\n" +
      table(["zone", "lens", "core question", "yield", "status"], [[esc(r["zone"]), esc(r["lens"], 40), esc(r["core_question"], 70), r["yield"], esc(r["status"], 20)] for r in zones]))
write("t_conflict_types.md", "Table: Conflict rows (unique ids) by type and register status at this build. Sources: `seats/CONFLICTS.tsv`, `seats/grok-google-ai-conflicts.tsv`, `grok-dossier/resolutions.tsv`.\n\n" +
      table(["type", "closed", "handed off", "open", "total"], [[esc(t)] + [sum(1 for r in conf if r["type"] == t and moi.cat(r["status"]) == c) for c in ("closed", "handed off", "open")] + [sum(1 for r in conf if r["type"] == t)] for t in sorted({r["type"] for r in conf})]))
write("t_register_summary.md", "Table: Register parts at this build against the v0.3.7 baseline. Closed = fixed, decided with a recorded reason, accepted, refuted or not fixable; handed off = correction recorded, owner lane must edit its own file. Source: `grok-dossier/OPEN_ISSUES_REGISTER.md` inputs.\n\n" +
      table(["part", "items", "closed", "handed off", "open", "unknown", "not closed at v0.3.7"],
            [["sweep items", F["register_sweep"]["items"], F["register_sweep"]["closed"], F["register_sweep"]["handed off"], F["register_sweep"]["open"], "—", moi.BASELINE["A"]],
             ["errata", F["register_errata"]["items"], F["register_errata"]["closed"], F["register_errata"]["handed off"], F["register_errata"]["open"], "—", moi.BASELINE["B"]],
             ["conflicts (unique)", F["register_conflicts"]["items"], F["register_conflicts"]["closed"], F["register_conflicts"]["handed off"], F["register_conflicts"]["open"], "—", str(moi.BASELINE["C"]) + " (6 counted twice)"],
             ["findings rows", len(findings), F["register_findings_closed"], "—", F["findings_by_status"].get("open", 0), F["findings_by_status"].get("unknown", 0), moi.BASELINE["D"]],
             ["Alex-only actions", len(alex), 0, 0, len(alex), "—", moi.BASELINE["E"]]]))
write("t_sweep.md", "Table: Every sweep item with its register status and v0.4.0 decision. Source: `grok-dossier/open_issues_sweep.tsv`, `grok-dossier/resolutions.tsv`.\n\n" +
      table(["id", "class", "status", "owner", "item", "decision or next step"], [[r["id"], r["class"], r["status"], esc(r["owner"], 40), esc(r["item"], 150), esc(r.get("decision") or r["next"], 170)] for r in sweep]))
write("t_errata.md", "Table: Consolidated errata and their status. Source: `grok-dossier/errata_status.tsv`.\n\n" +
      table(["id", "recorded", "status", "owner", "note"], [[r["id"], r["recorded"], r["status"], esc(r["owner"], 40), esc(r["note"], 170)] for r in errata]))
write("t_conflicts.md", "Table: Every conflict whose source row is not closed, with its recorded decision. Sources: conflict files, `grok-dossier/resolutions.tsv`.\n\n" +
      table(["id", "type", "register status", "decision"], [[r["id"], esc(r["type"]), r["status"], esc(r.get("decision", r["resolution"]), 200)] for r in conf if r.get("src_status", r["status"]) not in moi.CLOSED]))
write("t_alex.md", "Table: Actions only the owner can take. Source: `grok-dossier/alex_only.tsv`.\n\n" +
      table(["id", "action", "why only the owner"], [[r["id"], esc(r["item"]), esc(r["why_alex_only"])] for r in alex]))
openf = [r for r in findings if r["status"] == "open"]
oc = Counter((moi.owner(r["id"]), r["class"]) for r in openf); ocl = sorted({r["class"] for r in openf})
write("t_open_findings.md", "Table: Findings with status open, by owning lane and class. Source: `FINDINGS.tsv`.\n\n" +
      table(["owner"] + ocl + ["total"], [[o] + [oc[(o, c)] or "·" for c in ocl] + [sum(oc[(o, c)] for c in ocl)] for o in sorted({moi.owner(r["id"]) for r in openf})]))
write("t_xref.md", "Table: Register cross-references aggregated by group (an edge is a row whose text names another register id). Source: `FINDINGS.tsv` text; ids from all register files.\n\n" +
      table(["from", "to", "edges"], [[a, b, n] for (a, b), n in sorted(agg.items(), key=lambda x: (-x[1], x[0]))[:20]]))
write("t_most_cited.md", "Table: The register ids most often named by other findings rows. Source: `FINDINGS.tsv` text.\n\n" +
      table(["id", "named by", "first words of the row"], [[i, n, esc(next((r["finding"] for r in findings if r["id"] == i), next((r.get("claim_a", "") for r in conf if r["id"] == i), next((r["note"] for r in errata if r["id"] == i), ""))), 90)] for i, n in sorted(indeg.items(), key=lambda x: (-x[1], x[0]))[:12]]))
inv = Counter()
for p in git("ls-files").splitlines():
    top = p.split("/")[0] if "/" in p else "(root files)"
    inv[top] += 1
write("t_inventory.md", "Table: Tracked files by top-level directory. Source: `git ls-files` at the build commit.\n\n" +
      table(["directory", "files"], [[f"`{d}`", n] for d, n in sorted(inv.items(), key=lambda x: (-x[1], x[0]))]))
fact("inventory", dict(sorted(inv.items())), "git ls-files")

# ---------- figures ----------
def save(fig, name):
    fig.tight_layout(); fig.savefig(FIG / f"{name}.pdf", metadata=META, bbox_inches="tight"); fig.savefig(FIG / f"{name}.png", dpi=160, metadata={"Software": "suite_data.py"}, bbox_inches="tight"); plt.close(fig)

import numpy as np
fig, ax = plt.subplots(figsize=(6.2, 2.9))
M = np.array([[m[(c, l)] for l in lb] for c in cl])
im = ax.imshow(M, cmap="Blues"); ax.set_xticks(range(len(lb)), lb, rotation=35, ha="right"); ax.set_yticks(range(len(cl)), cl)
for i in range(len(cl)):
    for j in range(len(lb)):
        if M[i, j]: ax.text(j, i, M[i, j], ha="center", va="center", fontsize=6, color="white" if M[i, j] > M.max() / 2 else "black")
ax.set_title(f"Findings register: class × label (n = {len(findings)}, FINDINGS.tsv)"); save(fig, "fig_class_label")

fig, ax = plt.subplots(figsize=(6.2, 2.6))
on = sorted(owners); bottom = np.zeros(len(on)); colors = {"open": "#d95f02", "fixed": "#1b9e77", "accepted": "#7570b3", "refuted": "#666666", "unknown": "#e7298a"}
for s in sts:
    v = np.array([ost[(o, s)] for o in on]); ax.barh(on, v, left=bottom, label=s, color=colors.get(s, "#aaaaaa")); bottom += v
ax.invert_yaxis(); ax.legend(fontsize=6, ncol=5, loc="lower right"); ax.set_xlabel("rows"); ax.set_title("Findings rows by owning lane and status (FINDINGS.tsv)"); save(fig, "fig_owner_status")

seats_c = [c for c in cov[0].keys() if c not in ("zone", "total")]
fig, ax = plt.subplots(figsize=(6.2, 4.2))
C = np.array([[int(r[s]) for s in seats_c] for r in cov]); zn = [r["zone"] for r in cov]
ax.imshow(C, cmap="Greens", aspect="auto"); ax.set_xticks(range(len(seats_c)), seats_c); ax.set_yticks(range(len(zn)), zn, fontsize=6)
for i in range(len(zn)):
    for j in range(len(seats_c)):
        if C[i, j]: ax.text(j, i, C[i, j], ha="center", va="center", fontsize=5.5)
ax.set_title("Coverage: claims per zone and seat (lab/out/coverage.csv)"); save(fig, "fig_coverage")

lad = json.loads((ROOT / "grok-dossier/beta_ladder/ladder.json").read_text())["rows"]
from fractions import Fraction
lad_ext = (
    list(lad)
    + [{"D": d, "beta": "3/13"} for d in range(39, 52)]
    + [{"D": d, "beta": "14/65"} for d in range(52, 65)]
    + [{"D": d, "beta": "14/69"} for d in range(65, 69)]
    + [{"D": d, "beta": "1/5"} for d in range(69, 85)]
)
Ds = [r["D"] for r in lad_ext]; bs = [float(Fraction(r["beta"])) for r in lad_ext]
fig, ax = plt.subplots(figsize=(6.4, 2.7))
ax.step(Ds, bs, where="post", color="#1f78b4"); ax.plot(Ds, bs, "o", ms=2.0, color="#1f78b4")
prev = None
for r in lad_ext:
    if r["beta"] != prev: ax.annotate(r["beta"], (r["D"], float(Fraction(r["beta"]))), fontsize=5.2, xytext=(2, 3), textcoords="offset points")
    prev = r["beta"]
ax.set_xlabel("cutoff D"); ax.set_ylabel(r"$\beta_3(D)$"); ax.set_title(rf"Exact $\beta_3(D)$, $D\leq 84$ (Raff–Zeilberger, Neon, Astra, Grok; v{F['version']} Edition 7.11)"); save(fig, "fig_beta3")

lc = json.loads((SUITE / "data/lc_table.json").read_text())
fig, ax = plt.subplots(figsize=(6.2, 2.4))
for row in lc:
    ax.plot(row[0], row[5], "o", ms=3, color="#d95f02" if row[6] == "FAIL" else "#1b9e77")
ax.axhline(1, color="k", lw=0.6); ax.set_yscale("log"); ax.set_xlabel("N"); ax.set_ylabel(r"$\rho$ (log scale)")
ax.set_title(r"Top-coefficient ratio $\rho(N)$, $58\leq N\leq 100$ & $N=104$; orange = log-concavity fails (lc_table.json)"); save(fig, "fig_lc")

fig, ax = plt.subplots(figsize=(6.2, 2.3))
parts = [("sweep", F["register_sweep"]), ("errata", F["register_errata"]), ("conflicts", F["register_conflicts"])]
names = [p for p, _ in parts]; b0 = np.zeros(3)
for c, col in (("closed", "#1b9e77"), ("handed off", "#7570b3"), ("open", "#d95f02")):
    v = np.array([d[c] for _, d in parts]); ax.barh(names, v, left=b0, color=col, label=c); b0 += v
ax.barh(names, [moi.BASELINE["A"], moi.BASELINE["B"], moi.BASELINE["C"]], fill=False, edgecolor="k", ls="--", lw=0.7, label="not closed at v0.3.7")
ax.invert_yaxis(); ax.legend(fontsize=6, ncol=4, loc="upper center", bbox_to_anchor=(0.5, -0.22), frameon=False); ax.set_xlabel("items"); ax.set_title("Register status at this build (OPEN_ISSUES_REGISTER inputs)"); save(fig, "fig_register")

@contextmanager
def graphviz_environment():
    if os.name != "nt" or os.environ.get("PANGOCAIRO_BACKEND", "fc") != "fc":
        # On a POSIX fontconfig host the same ligature problem occurs (twelve
        # out-of-page "fi" rectangles in P4 with Graphviz 2.43, TeX Live 2023).
        # common/fonts.conf includes the system file and turns liga/clig off.
        system = Path("/etc/fonts/fonts.conf")
        if os.name != "nt" and system.is_file() and "FONTCONFIG_FILE" not in os.environ:
            yield {**os.environ, "FONTCONFIG_FILE": str(Path(__file__).resolve().parents[1] / "common/fonts.conf")}
            return
        yield None  # Inherit the installed renderer or the explicitly selected backend.
        return
    with tempfile.TemporaryDirectory(prefix="e142-graphviz-") as directory:
        config = ET.Element("fontconfig")
        # Keep a caller's font directories, aliases, substitutions and cache settings.
        base = os.environ.get("FONTCONFIG_FILE")
        search = [Path(p) for p in os.environ.get("FONTCONFIG_PATH", "").split(os.pathsep) if p]
        if base or search:
            name = Path(base or "fonts.conf")
            inherited = next((p / name for p in [*search, Path.cwd()] if (p / name).is_file()), name)
            ET.SubElement(config, "include").text = inherited.as_posix()
        fonts = [Path(matplotlib.get_data_path()) / "fonts/ttf"]
        if "WINDIR" in os.environ:
            fonts.append(Path(os.environ["WINDIR"]) / "Fonts")
        if "LOCALAPPDATA" in os.environ:
            fonts.append(Path(os.environ["LOCALAPPDATA"]) / "Microsoft/Windows/Fonts")
        for folder in fonts:
            if folder.is_dir():
                ET.SubElement(config, "dir").text = folder.as_posix()
        ET.SubElement(config, "cachedir").text = (Path(directory) / "cache").as_posix()
        # Cairo's PDF replacement text for ligatures can land outside the embedded figure.
        match = ET.SubElement(config, "match", target="font")
        edit = ET.SubElement(match, "edit", name="fontfeatures", mode="append")
        for feature in ("liga off", "clig off"):
            ET.SubElement(edit, "string").text = feature
        path = Path(directory) / "e142-fonts.conf"
        ET.ElementTree(config).write(path, encoding="utf-8", xml_declaration=True)
        yield {**os.environ, "PANGOCAIRO_BACKEND": "fc", "FONTCONFIG_FILE": str(path)}


def dot(name, src):
    source = FIG / f"{name}.dot"
    if shutil.which("dot") is None:
        if (not source.is_file() or source.read_text(encoding="utf-8") != src
                or not all((FIG / f"{name}.{ext}").is_file() for ext in ("pdf", "png"))):
            raise RuntimeError(f"Graphviz dot is required to render the changed figure {name}")
        print(f"Reusing unchanged Graphviz figure {name}")
        return
    source.write_text(src, encoding="utf-8")
    with graphviz_environment() as env:
        subprocess.run(["dot", "-Tpdf", "-o", str(FIG / f"{name}.pdf"), str(source)], check=True, env=env)
        subprocess.run(["dot", "-Tpng", "-Gdpi=150", "-o", str(FIG / f"{name}.png"), str(source)], check=True, env=env)

ent = [("Seat", "id prefix, model, role", "AGENTS.md, seats/"), ("Finding", "id, class, zone, finding,\\nevidence, next, status, label", "FINDINGS.tsv"),
       ("Bound", "id, object, bound, author_year,\\ntype, shape, label, source", "BOUND_ZOO.csv"), ("Zone", "zone, lens, core_question,\\nyield, status", "ZONES.csv"),
       ("Portal", "domain, tunnel, distance,\\ntype, risk, first_experiment", "PORTALS.csv"), ("Conflict", "id, claim_a, claim_b,\\ntype, status, resolution", "seats/CONFLICTS.tsv"),
       ("Erratum", "id, recorded, status,\\nowner, note, checked_at", "errata_status.tsv"), ("SweepItem", "id, class, label, status,\\nowner, item, evidence, next", "open_issues_sweep.tsv"),
       ("Decision", "id, part, status, decision", "resolutions.tsv"), ("AlexAction", "id, item, why_alex_only", "alex_only.tsv"),
       ("Source", "tier, citation, URL/DOI/arXiv", "SOURCES.md"), ("Artifact", "path, sha256", "MANIFEST.sha256"),
       ("Certificate", "path, verifier, expected", "P2 Table, docs/verification.md"), ("Release", "tag, commit, notes", "git tags, CHANGELOG.md"),
       ("Paper", "series id, edition, PDF", "papers/suite/"), ("Claim", "dedupe node: stratum,\\nfingerprint, supports, contradicts", "lab/out/dedupe.json")]
rel = [("Seat", "Finding", "authors (id prefix)"), ("Finding", "Zone", "in zone"), ("Finding", "Finding", "Corrects: / names"), ("Conflict", "Finding", "claim_a, claim_b cite"),
       ("Erratum", "Finding", "recorded as rows"), ("SweepItem", "Erratum", "tracks"), ("Decision", "SweepItem", "decides"), ("Decision", "Conflict", "decides"),
       ("Finding", "Source", "evidence cites"), ("Bound", "Source", "source"), ("Finding", "Artifact", "evidence path"), ("Certificate", "Artifact", "is an"),
       ("Artifact", "Release", "hashed at"), ("Paper", "Release", "built at"), ("Paper", "Finding", "cites by id"), ("Claim", "Finding", "dedupe of"),
       ("Claim", "Bound", "dedupe of"), ("Portal", "Zone", "adjacent to"), ("AlexAction", "SweepItem", "unblocks")]
s = ['digraph ER { graph [rankdir=TB, fontsize=9, fontname="DejaVu Serif", nodesep=0.2, ranksep=0.45]; node [shape=record, fontsize=7.5, fontname="DejaVu Serif"]; edge [fontsize=6.5, fontname="DejaVu Serif", arrowsize=0.5];']
for n, a, src in ent:
    s.append(f'{n} [label="{{{n}|{a}|{src}}}"];')
for a, b, l in rel:
    s.append(f'{a} -> {b} [label="{l}"];')
dot("fig_er", "\n".join(s) + "}")

deps = tsv("papers/suite/data/theorem_deps.tsv")
s = ['digraph T { graph [rankdir=LR, fontsize=9, fontname="DejaVu Serif", nodesep=0.08, ranksep=0.6]; node [fontsize=7.5, fontname="DejaVu Serif", shape=box, style=rounded]; edge [fontsize=6, arrowsize=0.5];']
nodes = {d["src"] for d in deps} | {d["dst"] for d in deps}
NAMES = {"L5.1": "Lemma 5.1\\nexistence of beta_k(D)", "L5.2": "Lemma 5.2\\nstrict-prefix reduction", "T5.3": "Thm 5.3\\nsandwich", "T5.4": "Thm 5.4\\nfinite certificate", "T5.5": "Thm 5.5\\nno power law",
         "T5.6": "Thm 5.6\\ncertified ladder", "P5.7": "Prop 5.7\\nD=12 Roth escape", "P5.8": "Prop 5.8\\nratio r_3/r_m", "C5.9": "Cor 5.9\\nsome liminf r_j/r_(j+1) = 0", "T5.10": "Thm 5.10\\nSA_1 = 4N/7",
         "T5.11": "Thm 5.11\\nfirst PSD separation", "L5.12": "Lemma 5.12\\nsubadditivity of U", "T5.13": "Thm 5.13\\nSA_2 = 6/13 & Rook-SA", "P5.14": "Prop 5.14\\nLasserre L_2 & L_3", "P5.15": "Prop 5.15\\nripple identity",
         "P5.16": "Prop 5.16\\nopposite regime N<=2k", "T5.17": "Thm 5.17\\nsaturation", "T5.18": "Thm 5.18\\nlibrary bridge", "P5.19": "Prop 5.19\\ntautology", "P5.20": "Prop 5.20\\nrounding & error", "P5.21": "Prop 5.21\\nOrder-64 & non-abelian", "P5.22": "Prop 5.22\\nMB & AE games"}
for n in sorted(nodes):
    ext = "(external)" in n or "(computed)" in n or "(kernel)" in n
    shape = "note" if "(external)" in n else ("cylinder" if "(computed)" in n else ("component" if "(kernel)" in n else ("octagon" if n.startswith("E") and "(" in n else "box")))
    s.append(f'"{n}" [label="{NAMES.get(n, n)}", shape={shape}{", style=filled, fillcolor=\"#eeeeee\"" if ext else ""}];')
for d in deps:
    st = {"uses": "solid", "certifies": "dashed", "refutes": "bold", "corrects": "bold", "formalizes": "dotted", "brackets": "dotted"}[d["kind"]]
    s.append(f'"{d["src"]}" -> "{d["dst"]}" [style={st}, label="{d["kind"]}"];')
dot("fig_theorem_deps", "\n".join(s) + "}")

groups = sorted({g for e in agg for g in e})
s = ['digraph X { graph [layout=circo, fontsize=9, fontname="DejaVu Serif"]; node [fontsize=8, fontname="DejaVu Serif", shape=ellipse]; edge [fontsize=6.5, arrowsize=0.5];']
for g in groups:
    s.append(f'"{g}" [label="{g}\\n({owners.get(g, "")} rows)"];' if g in owners else f'"{g}";')
for (a, b), n in agg.items():
    if n >= 2:
        s.append(f'"{a}" -> "{b}" [label="{n}", penwidth={min(4, 0.5 + n / 15):.2f}];')
dot("fig_xref", "\n".join(s) + "}")

lanes = [("Canonical atlas", ["ATLAS.md", "FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv", "CLAIMS.md", "lab/", "scripts/", "lean/", "docs/"]),
         ("Seat dossiers", ["grok-dossier/", "neon4-dossier/", "mcode-lab/", "opus-dossier/", "google-ai-search/", "seats/"]),
         ("Prior work kept in place", ["erdos142-codex-computation/", "erdos142-opus-computation/", "research_notes/", "reports/", "REPORT FROM ABLITERATED GLM 5.3.txt"]),
         ("Papers", ["papers/suite/ (P1-P5)", "white-paper/ (Astra edition)", "papers/local-density/", "7 standalone AMS-LaTeX monographs", "seats/astra-audit-white-paper/"]),
         ("Standards and checks", ["repo-checklist/", "repo.yaml", ".github/workflows/", "evals/", "MANIFEST.sha256"])]
s = ['digraph R { graph [rankdir=LR, fontsize=9, fontname="DejaVu Serif", ranksep=0.4, nodesep=0.12]; node [fontsize=7.5, fontname="DejaVu Serif", shape=box]; edge [arrowsize=0.4];', '"0thernes/erdos-142-atlas" [shape=doubleoctagon];']
for lane, items in lanes:
    s.append(f'"{lane}" [style="rounded,filled", fillcolor="#e8f0fe"]; "0thernes/erdos-142-atlas" -> "{lane}";')
    for it in items:
        key = it.split(" ")[0].rstrip("/")
        n = inv.get(key.split("/")[0], None) if "/" in it or key in inv else None
        lab = f"{it}\\n{n} files" if n and it.endswith("/") and key in inv else it
        s.append(f'"{it}" [label="{lab}"]; "{lane}" -> "{it}";')
dot("fig_taxonomy", "\n".join(s) + "}")

# Claims of P1 -> the evidence that checks them (Lean modules, certificate verifiers), from the Lean coverage table.
cov = tsv("grok-dossier/lean-coverage/coverage.tsv")
lean_def = defaultdict(set)
for f in [p for p in git("ls-files", "*.lean").splitlines() if p]:
    if "/.lake/" in f:
        continue
    for m in re.finditer(r"^\s*(?:private\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][\w.']*)", (ROOT / f).read_text(encoding="utf-8", errors="replace"), re.M):
        lean_def[m.group(1).split(".")[-1]].add(f)
NS_HINT = {"Cutoff23Plateau": "lean/Cutoff23Plateau.lean", "GrokStmt": "grok-dossier/lean-ci/proofs/", "GrokU": "grok-dossier/lean-ci/proofs/", "GrokThm517": "grok-dossier/lean-ci/proofs/GrokThm517.lean", "GrokConstants": "grok-dossier/lean-ci/proofs/GrokConstants.lean", "GrokProp515": "grok-dossier/lean-ci/proofs/GrokProp515.lean", "GrokSaturation": "grok-dossier/lean-ci/proofs/GrokSaturation.lean", "BehrendRounding": "grok-dossier/lean-ci/proofs/BehrendRounding.lean", "GrokBeta3Upper": "grok-dossier/lean-ci/proofs/GrokBeta3Upper.lean", "GrokFinite": "grok-dossier/lean-core/", "Period78": "lab/cutoff22-lower/",
           "Cutoff22Block": "lab/cutoff22-future/BlockInduction.lean", "GrokFV142Variants": "GrokFV142Variants.lean",
           "MakerBreaker3AP": "lean/MakerBreaker3AP.lean", "MakerBreaker4AP": "lean/MakerBreaker4AP.lean", "MakerBreaker5AP": "lean/MakerBreaker5APFinal.lean",
           "Order64Abelian": "lean/Order64Abelian.lean", "Order64AbelianExt": "lean/Order64AbelianExt.lean", "Order64LRAT": "lean/Order64LRAT.lean", "Exponent4GroupBound": "lean/Exponent4GroupBound.lean", "Z4RankObstruction": "lean/Z4RankObstruction.lean", "HeisenbergH5": "lean/HeisenbergH5.lean", "H5AffineCap": "lean/H5AffineCap.lean",
           "LeanLRAT": "lean/LeanLRAT.lean", "Lasserre2Cert": "lean/Lasserre2Cert.lean",
           "StrictPrefixReduction": "lean/StrictPrefixReduction.lean", "StrictPrefixCertEngine": "lean/StrictPrefixCertEngine.lean", "GeneralCompression": "lean/GeneralCompression.lean",
           "Cutoff52Plateau": "lean/Cutoff52Plateau.lean", "Cutoff65Plateau": "lean/Cutoff65Plateau.lean", "Cutoff69Plateau": "lean/Cutoff69Plateau.lean", "Cutoff27Plateau": "lean/Cutoff27Plateau.lean", "Cutoff5_25": "lean/Cutoff5_25.lean",
           "K6RothEscape": "lean/K6RothEscape.lean", "RothEscapeCascade": "lean/RothEscapeCascade.lean", "HigherCutoffsFrontier": "lean/HigherCutoffsFrontier.lean", "CutoffFrontierExt": "lean/CutoffFrontierExt.lean",
           "RothEscapeD13": "lean/RothEscapeD13.lean", "RothEscapeD12": "lean/RothEscapeD12.lean", "OppositeRegime": "lean/OppositeRegime.lean",
           "Neon4Erdos142": "neon4-dossier/lean/Neon4Erdos142/",
           "SheraliAdams1": "lean/SheraliAdams1Certs.lean", "PSDSeparation": "lean/PSDSeparation.lean",
           "SheraliAdamsBarrier": "lean/SheraliAdamsBarrier.lean", "SAHierarchyBlindness": "lean/SAHierarchyBlindness.lean", "SheraliAdamsHierarchyBarrier": "lean/SheraliAdamsHierarchyBarrier.lean", "SheraliAdamsUniversal": "lean/SheraliAdamsUniversal.lean",
           "SA2DualSoundness": "lean/SA2DualSoundness.lean", "SA2CertsKernel": "lean/SA2CertsKernel.lean", "SA2FullCerts": "lean/SA2FullCerts.lean",
           "MaxCardBitmask": "lean/MaxCardBitmask.lean", "MaxCardBitFast": "lean/MaxCardBitFast.lean", "MaxCardBitFast47": "lean/MaxCardBitFast47.lean", "MaxCardBitFast48": "lean/MaxCardBitFast48.lean", "GrokMaxCardBitFast49": "lean/GrokMaxCardBitFast49.lean", "MaxCardHigherK": "lean/MaxCardHigherK.lean",
           "LratSoundness": "lean/LratSoundness.lean", "RothEscape": "lean/RothEscape.lean",
           "SA2ExactLimit": "lean/SA2ExactLimit.lean", "SA2ExactSixThirteenths": "lean/SA2ExactSixThirteenths.lean", "SAHierarchyExact": "lean/SAHierarchyExact.lean", "RookFolnerSA": "lean/RookFolnerSA.lean", "PrimeBaseSaturation": "lean/PrimeBaseSaturation.lean", "Lasserre3CyclicSOS": "lean/Lasserre3CyclicSOS.lean", "Order64AbelianComplete": "lean/Order64AbelianComplete.lean", "NonAbelianInfiniteAP4": "lean/NonAbelianInfiniteAP4.lean", "NonAbelianOrder32": "lean/NonAbelianOrder32Splitting.lean", "ErdosSelfridgeKAP": "lean/ErdosSelfridgeKAP.lean", "MakerBreakerKAPMaster": "lean/MakerBreakerKAPMaster.lean", "SaturationEnergyGap": "lean/SaturationEnergyGap.lean", "Extraspecial3APEscape": "lean/Extraspecial3APEscape.lean", "NonAbelianOrder16Atlas": "lean/NonAbelianOrder16Atlas.lean", "Order64CommutatorStaircase": "lean/Order64CommutatorStaircase.lean", "Order64N8Engine": "lean/Order64N8Engine.lean", "Staircase64Q8Z4Z2": "lean/Staircase64Q8Z4Z2.lean", "AvoiderEnforcerOscillation": "lean/AvoiderEnforcerOscillation.lean", "AvoiderEnforcerTheory": "lean/AvoiderEnforcerTheory.lean", "SaturationK4Exact": "lean/SaturationK4Exact.lean", "SaturationK4Theory": "lean/SaturationK4Theory.lean", "FormalAudit": "FormalAudit.lean", "StrictPrefix28": "StrictPrefix28.lean", "FiveTermCutoffs": "FiveTermCutoffs.lean", "CyclicDensity": "CyclicDensity.lean"}
def evidence_files(text):
    base = {Path(f).name: f for fs in lean_def.values() for f in fs}
    out = {f if "/" in f else base.get(f, f) for f in re.findall(r"[\w./-]+\.lean", text)}
    for ns, ident in re.findall(r"\b(" + "|".join(NS_HINT) + r")\.([A-Za-z_][\w']*)", text):
        out |= {f for f in lean_def.get(ident, ()) if NS_HINT[ns] in f}
    return out
STATUS_COL = {"proved": "#1b9e77", "decide": "#66c2a5", "partial": "#fdb863", "statement": "#fee0b6", "open": "#e66101",
              "not formalizable now": "#d9d9d9", "not formalizable": "#f0f0f0"}
CHECKERS = [("C++", "C++ certificate verifiers"), ("Python", "exact-rational Python verifiers"),
            ("cake_lpr", "SAT proofs checked by cake_lpr\n(formally verified checker)"), ("floating-point", "floating-point solver output\n(no certificate)"),
            ("numerical", "floating-point solver output\n(no certificate)"), ("unrefereed", "external unrefereed bound"),
            ("Published analytic estimates", "published analytic bounds\n(Kelley-Meka and O'Bryant)")]
s = ['digraph CE { graph [rankdir=LR, fontsize=9, fontname="DejaVu Serif", nodesep=0.06, ranksep=0.9]; node [fontsize=7, fontname="DejaVu Serif", shape=box, style="rounded,filled", height=0.2]; edge [arrowsize=0.4, color="#555555"];']
ev_nodes = {}
for r in cov:
    if r["status"] == "not formalizable":
        continue
    s.append(f'"{r["id"]}" [fillcolor="{STATUS_COL.get(r["status"], "#ffffff")}", label="{r["id"]} ({r["status"]})"];')
    for f in sorted(evidence_files(r["lean"])):
        ev_nodes[f] = "lean"; s.append(f'"{r["id"]}" -> "{f}";')
    for key, label in CHECKERS:
        if key in r["note"] or key in r["lean"]:
            ev_nodes[label] = "checker"; s.append(f'"{r["id"]}" -> "{label}" [style=dashed];')
for n, kind in sorted(ev_nodes.items()):
    s.append(f'"{n}" [shape={"component" if kind == "lean" else "cylinder"}, fillcolor="{"#e8f0fe" if kind == "lean" else "#f7f7f7"}"];')
dot("fig_claim_evidence", "\n".join(s) + "}")
fact("claim_evidence_claims", sum(1 for r in cov if r["status"] != "not formalizable"), "grok-dossier/lean-coverage/coverage.tsv")
fact("claim_evidence_lean_files", sum(1 for k in ev_nodes.values() if k == "lean"), "grok-dossier/lean-coverage/coverage.tsv + git ls-files *.lean")

(GEN / "facts.json").write_text(json.dumps({"facts": F, "sources": SRC}, indent=1, ensure_ascii=False, sort_keys=True), encoding="utf-8")
print("facts:", len(F), "tables:", len(list(GEN.glob("t_*.md"))), "figures:", len(list(FIG.glob("*.pdf"))))
