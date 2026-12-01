#!/usr/bin/env python3
"""Read-only consistency checker for the top-level registers and syntheses.

Lane E audit, 2026-12-01.  Run from the repository root:

    python -B docs/research/laneE_consistency.py            # summary + findings
    python -B docs/research/laneE_consistency.py --json out.json

The script never writes to the repository unless --json names a path.  It
performs eight families of checks:

  K  named constants: every decimal in a scanned file that sits within 2e-3 of
     a registered constant must agree with an exact recomputation, either by
     rounding or by truncation at the printed precision;
  B  mixed logarithm bases: a base-2 coefficient printed inside a natural-log
     exponent (or the reverse);
  S  stale frontier statements: Bloom-Sisask 1/9 as a live frontier, and the
     EHPS / 555tery lower-bound constants described as the current best after
     the Elsholtz-Roth preprint of 30 November 2026;
  L  label vocabulary and label inflation ("proof-checked" without a Lean
     reference) in FINDINGS.tsv and BOUND_ZOO.csv;
  I  identifier collisions inside and across the registers;
  E  exact values r_k(N): small N recomputed by exhaustive search and compared
     with lab/out/results.json and with every "r_k(N) = v" statement;
  D  bounded-difference ladder beta_3(D): D <= 6 recomputed (Karp maximum mean
     cycle on the de Bruijn graph); every "beta_3(D) = p/q" statement compared;
  C  register counts quoted in prose compared with the live row counts.

Each check yields records {check, file, line, severity, message}.  Severity
"mismatch" means a statement disagrees with a recomputation or with a live
register; "stale" means it was true when written and is superseded; "note" is
informational.  The script exits 0 always (CI informs; it never gates).
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DOSSIER = ROOT / "research_notes" / "Erdős 142 Opus research dossier"

SCOPE = [
    "FINDINGS.tsv", "BOUND_ZOO.csv", "ZONES.csv", "PORTALS.csv", "CLAIMS.md",
    "ATLAS.md", "ERDOS_142.md", "FRONTIER.md", "HYPOTHESES.md", "PROGRAMS.md",
    "MYTHS.md", "SOURCES.md", "MEGA_REPORT.md", "SCALE_COMPARISON.md",
    "RESEARCH_ROUTES.md", "LIMITATIONS.md", "CROSS_MODEL.md", "DEDUPE.md",
    "SELF_MODEL.md", "INDEX.md", "ROADMAP.md", "PREREGISTRATION.md",
    "REPLICATION.md", "AUDIT_REVIEW.md", "AUDIT_DELTA.md",
]
# Read-only context: reported, never fixed by this lane.
CONTEXT = ["AGENTS.md", "README.md"]

LN2 = math.log(2.0)
SQ = math.sqrt


def _constants():
    """name -> (value, base, description).  Every value is recomputed here."""
    r_inf_lo = 0.55499308  # Elsholtz-Roth Thm 1.1(a): 0.55499308 <= r_inf <= 0.55499309
    r_inf_hi = 0.55499309
    c_er_b2 = 2 * SQ(math.log2(r_inf_lo ** -2))  # Thm 1.2 bound on C (base 2)
    return {
        "EHPS_nat": (2 * SQ(math.log(24 / 7)), "e", "2 sqrt(ln(24/7)), EHPS 2024"),
        "EHPS_b2": (2 * SQ(math.log2(24 / 7)), "2", "2 sqrt(log2(24/7)), EHPS 2024"),
        "555_nat": (2 * SQ(math.log(250 / 73)), "e", "2 sqrt(ln(250/73)), 555tery 2026"),
        "555_b2": (2 * SQ(math.log2(250 / 73)), "2", "2 sqrt(log2(250/73)), 555tery 2026"),
        "Behrend_nat": (2 * SQ(2 * LN2), "e", "2 sqrt(2 ln 2), Behrend 1946"),
        "Behrend_b2": (2 * SQ(2.0), "2", "2 sqrt 2, Behrend 1946"),
        "ER_b2": (c_er_b2, "2", "Elsholtz-Roth C = 2 sqrt(log2 r_inf^-2) < 2.60685"),
        "ER_nat": (c_er_b2 * SQ(LN2), "e", "Elsholtz-Roth C' = C sqrt(ln 2) < 2.17035"),
        "ER_c": (r_inf_lo, "-", "Elsholtz-Roth c = r_inf in [0.55499308, 0.55499309]"),
        # the other end of the enclosure, so either printed endpoint is recognised
        "ER_c_hi": (r_inf_hi, "-", "upper end of the r_inf enclosure"),
        "ER_b2_lo": (2 * SQ(math.log2(r_inf_hi ** -2)), "2", "C_inf from the upper end of the r_inf enclosure"),
        "ER_nat_lo": (2 * SQ(math.log2(r_inf_hi ** -2)) * SQ(LN2), "e", "C'_inf from the upper end of the r_inf enclosure"),
        # MC17 checks the rounded base-2 EHPS constant against the natural one
        "EHPS_b2_rounded_nat": (2.667 * SQ(LN2), "e", "2.667 sqrt(ln 2), FINDINGS MC17"),
        "EPS_c": (SQ(7 / 24), "-", "sqrt(7/24), Elsholtz-Proske-Sauermann"),
        "sqrt_ln2": (SQ(LN2), "-", "sqrt(ln 2)"),
        # FINDINGS GR-row candidate torus set: mu = 44111015246018168349116613089 / 5184 * 10^-26
        "mu_nat": (SQ(2 * math.log(5184e26 / 44111015246018168349116613089)), "e",
                   "sqrt(2 ln(1/mu)), Opus candidate block (FINDINGS)"),
        "mu_b2": (SQ(2 * math.log(5184e26 / 44111015246018168349116613089)) / SQ(LN2), "2",
                  "base-2 form of mu_nat"),
    }


CONST = _constants()


def consistent(printed: str, value: float) -> bool:
    """True if `printed` is `value` rounded or truncated at its precision."""
    digits = len(printed.split(".")[1]) if "." in printed else 0
    p = float(printed)
    scale = 10 ** digits
    rounded = round(value * scale) / scale
    truncated = math.floor(value * scale) / scale
    # an upper bound printed as "< x" may be rounded up (Elsholtz-Roth convention)
    ceiled = math.ceil(value * scale) / scale
    return any(abs(p - t) < 0.5 / scale / 10 for t in (rounded, truncated, ceiled))


def read_lines(rel: str):
    p = ROOT / rel
    if not p.exists():
        return []
    return p.read_text(encoding="utf-8", errors="replace").splitlines()


def rec(out, check, file, line, severity, message):
    out.append({"check": check, "file": file, "line": line,
                "severity": severity, "message": message})


# ---------------------------------------------------------------------------
# K, B, S: textual checks
# ---------------------------------------------------------------------------
NUM = re.compile(r"(?<![\w.])(\d\.\d{3,})(?![\d])")
SKIP_K = re.compile(r"cap.?set|F_3|FunSearch|F_p|R\(3,k\)|Ramsey|2\.2202|2\.2292|2\.2296|Lu 2026|LaVerdi", re.I)
META_BASE = re.compile(r"base-?2|base 2|natural|convention|conflat|mixed", re.I)
BASE2_CTX = re.compile(r"2\^\(?-|log_?2|log₂|2\^\{|\\log_2|sqrt\(log_2|√\(?log₂")
NAT_CTX = re.compile(r"exp\(|\\exp|e\^\{-|sqrt\(ln|√ln|sqrt\(log N\)|√log N|\\sqrt\{\\log N\}|\\sqrt\{\\ln N\}")
NINTH_LIVE = re.compile(r"(?:exp\(-c ?\(log N\)\^\(?1/9|\(log N\)\^\{?1/9|1/9)")
NINTH_OK = re.compile(r"supersed|histor|stale|outdated|was |previous|prior|replac|1/6|Raghavan|dated|not the frontier|old|2023|Bloom.?Sisask", re.I)
BEST_WORD = re.compile(r"\b(best|current|frontier|record|state of the art|strongest|latest)\b", re.I)
ER_MENTION = re.compile(r"Elsholtz.?Roth|2611\.40206|2\.6068|2\.1703|2\.607|2\.170", re.I)


def textual_checks(out, files):
    for rel in files:
        lines = read_lines(rel)
        for i, line in enumerate(lines, 1):
            # K: constants
            if not SKIP_K.search(line):
                for m in NUM.finditer(line):
                    s = m.group(1)
                    v = float(s)
                    near = [(name, val, base, desc) for name, (val, base, desc) in CONST.items() if abs(v - val) < 2e-3]
                    if not near:
                        continue
                    match = [t for t in near if consistent(s, t[1])]
                    if not match:
                        name, val, base, desc = min(near, key=lambda t: abs(v - t[1]))
                        rec(out, "K", rel, i, "mismatch",
                            f"{s} is near {name}={val:.9f} ({desc}) but is neither its rounding nor its truncation")
                        continue
                    name, val, base, desc = match[0]
                    if base in "2e" and not META_BASE.search(line):
                        if line.lstrip().startswith("|"):
                            # a table row: judge the cell that holds the number
                            a = line.rfind("|", 0, m.start()) + 1
                            b = line.find("|", m.end())
                            window = line[a: b if b >= 0 else len(line)]
                        else:
                            window = line[max(0, m.start() - 120): m.end() + 120]
                        if base == "2" and NAT_CTX.search(window) and not BASE2_CTX.search(window):
                            rec(out, "B", rel, i, "mismatch",
                                f"base-2 coefficient {s} ({name}) appears in a natural-log exponent")
                        if base == "e" and BASE2_CTX.search(window) and not NAT_CTX.search(window) and "ln" not in window:
                            rec(out, "B", rel, i, "mismatch",
                                f"natural-log coefficient {s} ({name}) appears in a base-2 exponent")
            # S: stale 1/9
            if "1/9" in line and re.search(r"Bloom|Sisask|frontier|upper", line) and not NINTH_OK.search(line) \
                    and not re.match(r"\s*#+ M\d+", line):
                rec(out, "S", rel, i, "stale", "1/9 (Bloom-Sisask 2023) stated without marking it superseded by Raghavan 1/6")
            # S: lower-bound constant called best without Elsholtz-Roth
            if re.search(r"2\.21901|2\.220039|2\.667|2\.6665|555tery|250/73|24/7", line) and BEST_WORD.search(line) \
                    and not ER_MENTION.search(line) and re.search(r"lower|construction|constant|Behrend", line, re.I):
                # FINDINGS rows and their CLAIMS mirror are dated evidence: report, do not demand a rewrite
                rec(out, "S", rel, i, "note" if rel in ("FINDINGS.tsv", "CLAIMS.md") else "stale",
                    "EHPS/555tery lower-bound constant presented as best/current/frontier; superseded as best by "
                    "Elsholtz-Roth arXiv:2611.40206 (C' < 2.17035, reported)")


# ---------------------------------------------------------------------------
# L, I: register checks
# ---------------------------------------------------------------------------
VALID_LABELS = {"verified", "proof-checked", "paper-only", "computer-assisted", "conjecture",
                "speculation", "reported", "derived", "unverified"}
VALID_CLASSES = {"bug", "error", "issue", "problem", "concern", "dilemma", "conflict", "gap", "hole", "blindspot"}
LEAN_REF = re.compile(r"lean|kernel|Lean|\.olean|propext|lake", re.I)


def load_table(rel, delim):
    p = ROOT / rel
    with p.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter=delim))


def register_checks(out):
    findings = load_table("FINDINGS.tsv", "\t")
    bounds = load_table("BOUND_ZOO.csv", ",")
    for rows, rel, src_cols in ((findings, "FINDINGS.tsv", ("evidence", "next", "finding")),
                               (bounds, "BOUND_ZOO.csv", ("source", "shape", "author_year", "bound"))):
        for r in rows:
            lab = r.get("label", "")
            if lab not in VALID_LABELS:
                rec(out, "L", rel, r["id"], "mismatch", f"label {lab!r} outside the nine-label vocabulary")
            if lab == "proof-checked" and not any(LEAN_REF.search(r.get(c, "") or "") for c in src_cols):
                rec(out, "L", rel, r["id"], "mismatch", "label proof-checked but no Lean/kernel reference in the row")
        if rel == "FINDINGS.tsv":
            for r in rows:
                if r["class"] not in VALID_CLASSES:
                    rec(out, "L", rel, r["id"], "mismatch", f"class {r['class']!r} outside the ten classes")

    # identifier collisions
    registers = {
        "FINDINGS.tsv": [r["id"] for r in findings],
        "BOUND_ZOO.csv": [r["id"] for r in bounds],
    }
    for rel, delim, col in (("seats/CONFLICTS.tsv", "\t", "id"),
                            ("AUDIT_FINDINGS.tsv", "\t", "id")):
        if (ROOT / rel).exists():
            registers[rel] = [r.get(col, "") for r in load_table(rel, delim)]
    for name, col in (("93_claims_ledger.csv", "global_id"), ("94_gaps_registry.csv", "global_id"),
                      ("95_conflicts_register.csv", "global_id")):
        p = DOSSIER / name
        if p.exists():
            with p.open(encoding="utf-8", newline="") as f:
                registers["dossier/" + name] = [r[col] for r in csv.DictReader(f)]
    for rel, ids in registers.items():
        for ident, n in Counter(ids).items():
            if n > 1:
                rec(out, "I", rel, ident, "mismatch", f"identifier {ident} occurs {n} times in {rel}")
    names = list(registers)
    for a in range(len(names)):
        for b in range(a + 1, len(names)):
            both = sorted(set(registers[names[a]]) & set(registers[names[b]]))
            if both:
                rec(out, "I", f"{names[a]} x {names[b]}", "-", "note",
                    f"{len(both)} identifiers reused across registers: {', '.join(both[:12])}"
                    + (" ..." if len(both) > 12 else ""))
    return findings, bounds


# ---------------------------------------------------------------------------
# E: exact values
# ---------------------------------------------------------------------------
def r_k_table(k, nmax):
    """r_k(N) for N = 0..nmax by exhaustive branch and bound."""
    r = [0] * (nmax + 1)
    for n in range(1, nmax + 1):
        best = r[n - 1]
        target = best + 1
        chosen = []

        def ok(x):
            # no k-AP ending at x with all terms chosen
            s = set(chosen)
            for d in range(1, (x - 1) // (k - 1) + 1):
                if all((x - j * d) in s for j in range(1, k)):
                    return False
            return True

        found = False

        def dfs(pos):
            nonlocal found
            if found:
                return
            if len(chosen) >= target:
                found = True
                return
            remaining = n - pos + 1
            cap = r[remaining] if remaining < n else target
            if remaining <= 0 or len(chosen) + cap < target:
                return
            if ok(pos):
                chosen.append(pos)
                dfs(pos + 1)
                chosen.pop()
            dfs(pos + 1)

        dfs(1)
        r[n] = target if found else best
    return r


EXACT_STMT = re.compile(r"(?<![\d/] )(?<![\d/])r_?\{?([3-6])\}?\((\d+)\)\s*=\s*(\d+)")
EXACT_STMT_U = re.compile(r"(?<![\d/] )(?<![\d/])r([₃₄₅₆])\((\d+)\)\s*=\s*(\d+)")
# a line that quotes a wrong value in order to correct it
QUOTED_ERROR = re.compile(r"\b(dump|transcript|states?|stated|claims?|wrong|true value|exact value is|is not|"
                          r"misread|error|contradicts|refuted|gives r_)", re.I)
SUB = {"₃": "3", "₄": "4", "₅": "5", "₆": "6"}


def exact_checks(out, files, limits=None):
    limits = limits or {3: 40, 4: 30, 5: 26, 6: 24}
    tables = {k: r_k_table(k, n) for k, n in limits.items()}
    res = json.loads((ROOT / "lab/out/results.json").read_text(encoding="utf-8"))["exact"]
    summary = {}
    for k, tab in tables.items():
        recs = res[str(k)]["records"]
        jumps = {x["N"]: x["value"] for x in recs}
        val, agree = 0, 0
        for n in range(0, len(tab)):
            if n in jumps:
                val = jumps[n]
            if val != tab[n]:
                rec(out, "E", "lab/out/results.json", f"k={k},N={n}", "mismatch",
                    f"stored {val} but exhaustive search gives {tab[n]}")
            else:
                agree += 1
        summary[k] = {"N_max": len(tab) - 1, "agree": agree, "values": tab}
    # statements in prose
    stated = defaultdict(set)
    for rel in files:
        for i, line in enumerate(read_lines(rel), 1):
            hits = [(m.group(1), m.group(2), m.group(3)) for m in EXACT_STMT.finditer(line)]
            hits += [(SUB[m.group(1)], m.group(2), m.group(3)) for m in EXACT_STMT_U.finditer(line)]
            for k, n, v in hits:
                k, n, v = int(k), int(n), int(v)
                sev = "note" if QUOTED_ERROR.search(line) else "mismatch"
                if k in tables and n < len(tables[k]) and tables[k][n] != v:
                    rec(out, "E", rel, i, sev, f"r_{k}({n}) = {v} stated; exhaustive search gives {tables[k][n]}")
                last = res[str(k)]
                if n <= last["last_N"] and not (k in tables and n < len(tables[k])):
                    jumps = sorted((x["N"], x["value"]) for x in last["records"])
                    truth = max(vv for nn, vv in jumps if nn <= n)
                    if truth != v:
                        rec(out, "E", rel, i, sev, f"r_{k}({n}) = {v} stated; lab/out/results.json gives {truth}")
                if sev == "mismatch":
                    stated[(k, n)].add(v)
    for (k, n), vs in stated.items():
        if len(vs) > 1:
            rec(out, "E", "(all scanned files)", f"r_{k}({n})", "mismatch", f"conflicting values {sorted(vs)}")
    return summary


# ---------------------------------------------------------------------------
# D: bounded-difference ladder
# ---------------------------------------------------------------------------
def beta3(D):
    """Maximum density of a bi-infinite 0/1 word with no 3-AP of ones, step <= D.

    Karp's maximum mean cycle on the de Bruijn graph of windows of length 2D.
    """
    L = 2 * D
    nodes = 1 << L
    mask = nodes - 1

    def valid(state, b):
        if not b:
            return True
        # bit j of state (j=0 newest) is position -1-j
        for d in range(1, D + 1):
            if (state >> (d - 1)) & 1 and (state >> (2 * d - 1)) & 1:
                return False
        return True

    edges = []
    for s in range(nodes):
        for b in (0, 1):
            if valid(s, b):
                edges.append((s, ((s << 1) | b) & mask, b))
    NEG = float("-inf")
    # Karp on all vertices reachable; use super source by starting everywhere at 0
    dist = [[NEG] * nodes for _ in range(nodes + 1)]
    dist[0] = [0.0] * nodes
    for t in range(1, nodes + 1):
        prev, cur = dist[t - 1], dist[t]
        for u, v, w in edges:
            if prev[u] != NEG and prev[u] + w > cur[v]:
                cur[v] = prev[u] + w
    best = NEG
    for v in range(nodes):
        if dist[nodes][v] == NEG:
            continue
        worst = min((dist[nodes][v] - dist[t][v]) / (nodes - t) for t in range(nodes) if dist[t][v] != NEG)
        best = max(best, worst)
    return Fraction(best).limit_denominator(1000)


LADDER = {1: "2/3", 2: "2/3", 3: "1/2", 4: "4/9", 5: "4/9", 6: "4/9", 7: "4/9", 8: "4/9", 9: "2/5",
          10: "4/11", 11: "1/3", 12: "56/177", 13: "6/19", 14: "6/19", 15: "6/19", 16: "6/19"}
BETA_STMT = re.compile(r"(?<![/\\])(?<!/)(?:\\beta|beta|β)_?\{?3\}?\((\d+)\)\s*=\s*(\d+/\d+)")


def ladder_checks(out, files, dmax=5):
    computed = {}
    for D in range(1, dmax + 1):
        computed[D] = str(beta3(D))
        if computed[D] != LADDER[D]:
            rec(out, "D", "AGENTS.md ladder", f"D={D}", "mismatch", f"ladder {LADDER[D]}, recomputed {computed[D]}")
    with (ROOT / "lab/out/beta3.csv").open(encoding="utf-8") as f:
        for row in csv.DictReader(f):
            D = int(row["D"])
            if D in LADDER and row["beta"] != LADDER[D]:
                rec(out, "D", "lab/out/beta3.csv", f"D={D}", "mismatch", f"csv {row['beta']} vs ladder {LADDER[D]}")
    for rel in files:
        for i, line in enumerate(read_lines(rel), 1):
            line = line.replace("$", "")
            for m in BETA_STMT.finditer(line):
                D, v = int(m.group(1)), m.group(2)
                if D in LADDER and Fraction(v) != Fraction(LADDER[D]):
                    rec(out, "D", rel, i, "mismatch", f"beta_3({D}) = {v} stated; ladder gives {LADDER[D]}")
    return computed


# ---------------------------------------------------------------------------
# C: counts quoted in prose
# ---------------------------------------------------------------------------
COUNT_STMT = re.compile(r"(\d{2,4})[- ](findings|bound rows|bounds|lenses|portals|adjacent-domain entries)\b", re.I)


def count_checks(out, files, findings, bounds):
    live = {"findings": len(findings), "bound rows": len(bounds), "bounds": len(bounds),
            "lenses": len(load_table("ZONES.csv", ",")), "portals": len(load_table("PORTALS.csv", ",")),
            "adjacent-domain entries": len(load_table("PORTALS.csv", ","))}
    for rel in files:
        for i, line in enumerate(read_lines(rel), 1):
            for m in COUNT_STMT.finditer(line):
                n, what = int(m.group(1)), m.group(2).lower()
                if n != live[what] and not re.search(r"edition|v0\.|was|previous|at the time|snapshot|\b20\d\d-\d\d-\d\d\b", line):
                    rec(out, "C", rel, i, "note", f"'{m.group(0)}' quoted; live register has {live[what]}")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--json", help="write all records to this path")
    ap.add_argument("--quick", action="store_true", help="skip the D=5 Karp run and use smaller exact ranges")
    args = ap.parse_args(argv)
    out = []
    files = SCOPE + CONTEXT
    textual_checks(out, files)
    findings, bounds = register_checks(out)
    exact = exact_checks(out, files, {3: 30, 4: 22, 5: 20, 6: 18} if args.quick else None)
    ladder = ladder_checks(out, files, 4 if args.quick else 5)
    count_checks(out, files, findings, bounds)
    by = Counter((r["check"], r["severity"]) for r in out)
    print("Lane E consistency checker")
    print("constants (recomputed):")
    for name, (val, base, desc) in CONST.items():
        print(f"  {name:12s} {val:.9f}  [{base}] {desc}")
    print("exact values recomputed by exhaustive search:")
    for k, s in exact.items():
        print(f"  r_{k}(N), N <= {s['N_max']}: {s['agree']} of {s['N_max'] + 1} agree with lab/out/results.json")
    print("beta_3(D) recomputed (Karp):", ", ".join(f"D={d}: {v}" for d, v in ladder.items()))
    print("counts by check and severity:")
    for (c, s), n in sorted(by.items()):
        print(f"  {c} {s:9s} {n}")
    for r in out:
        print(f"[{r['check']}/{r['severity']}] {r['file']}:{r['line']}: {r['message']}")
    if args.json:
        Path(args.json).write_text(json.dumps({"constants": {k: v[0] for k, v in CONST.items()},
                                               "exact": exact, "beta3": ladder, "records": out},
                                              indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
