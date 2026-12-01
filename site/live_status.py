#!/usr/bin/env python3
"""Read live Atlas registers and return the current-status facts for the site builder.

The 30 November 2026 dossier narrative is left as written. This module supplies
the numbers that change: bounds from BOUND_ZOO.csv, Lean coverage, findings
counts, and the certificates inventory. The builder fails if an expected
register row is missing, rather than inventing a figure.
"""
from __future__ import annotations

import csv
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

ZOO_IDS = {
    "behrend_lower": "B050",
    "beta4_22": "AST422",
    "beta4_23_26": "AST423B",
    "beta4_27_34": "AST427B",
    "beta3_39_51": "ASB14",
    "beta3_52": "NW6B1",
    "beta3_19_26": "B052",
}


def _tsv(path: Path) -> list[dict[str, str]]:
    if not path.is_file():
        raise SystemExit("missing register: " + str(path.relative_to(ROOT)))
    text = path.read_text(encoding="utf-8").replace("\r\n", "\n")
    lines = [ln for ln in text.split("\n") if ln.strip() and not ln.startswith("#")]
    if not lines:
        raise SystemExit("empty register: " + str(path.relative_to(ROOT)))
    header = lines[0].split("\t")
    rows = []
    for ln in lines[1:]:
        parts = ln.split("\t")
        if len(parts) < len(header):
            parts = parts + [""] * (len(header) - len(parts))
        rows.append(dict(zip(header, parts[: len(header)])))
    return rows


def _zoo() -> dict[str, dict[str, str]]:
    path = ROOT / "BOUND_ZOO.csv"
    if not path.is_file():
        raise SystemExit("missing BOUND_ZOO.csv")
    out = {}
    with path.open(newline="", encoding="utf-8") as fh:
        for row in csv.DictReader(fh):
            out[row["id"]] = row
    return out


def cake_lpr_count() -> tuple[int, int]:
    """Count unique, complete archived receipts without treating inventory as a replay."""
    base = ROOT / "grok-dossier"
    results = base / "lab" / "verified_sat" / "results.jsonl"
    claimed = 0
    inventory = base / "certs" / "inventory.tsv"
    if inventory.is_file():
        for row in _tsv(inventory):
            if row.get("id") == "SAT312":
                match = re.search(r"\b([0-9]+) cases\b", row.get("claim", ""))
                if match:
                    claimed = int(match[1])
                break
    if not results.is_file():
        return 0, claimed

    # Each nontrivial case in the archived input ledgers has a matching receipt
    # identified by (k, interval length, forbidden cardinality).
    expected = set()
    for k in (3, 4, 5, 6):
        ledger = base / "lab" / f"g2_k{k}.jsonl"
        for line in ledger.read_text(encoding="utf-8").splitlines():
            case = json.loads(line)
            if "cnf_sha256" in case:
                key = (case["k"], case["N"], case["claimed_r"] + 1)
                if key in expected or case["k"] != k:
                    raise ValueError(f"Inconsistent SAT input ledger entry in {ledger.name}: {key}")
                expected.add(key)
    if claimed and claimed != len(expected):
        raise ValueError(f"SAT inventory gives {claimed} cases; input ledgers contain {len(expected)}")

    seen = set()
    verified = 0
    for number, line in enumerate(results.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        row = json.loads(line)
        key = (row.get("k"), row.get("N"), row.get("threshold"))
        if not all(type(value) is int for value in key):
            raise ValueError(f"Malformed SAT receipt key on line {number}")
        if key not in expected:
            raise ValueError(f"Unknown SAT receipt case on line {number}: {key}")
        if key in seen:
            raise ValueError(f"Duplicate SAT receipt key on line {number}: {key}")
        seen.add(key)
        if (
            type(row.get("claimed_r")) is int and row["claimed_r"] + 1 == key[2]
            and row.get("cnf_sha256_match") is True
            and row.get("drup_sha256_match") is True
            and row.get("drat_trim") == "VERIFIED"
            and row.get("cake_lpr") == "s VERIFIED UNSAT"
            and re.fullmatch(r"[0-9a-f]{64}", str(row.get("lrat_sha256", "")))
        ):
            verified += 1
    return verified, len(expected)


def frontier_witness(root: Path) -> dict | None:
    """Select the passing N=212, target-43 assignment. A failed target-44 control proves no upper bound."""
    path = root / "grok-dossier/lab/r3_212/model-replay.json"
    if not path.is_file():
        return None
    rows = json.loads(path.read_text(encoding="utf-8"))["instances"]
    candidates = [r for r in rows if (r["length"], r["target"]) == (212, 43)]
    if len(candidates) > 1:
        raise ValueError("Ambiguous model receipts for N=212, target=43.")
    if not candidates:
        return None
    row = candidates[0]
    if (type(row["false_clauses"]) is not int or row["false_clauses"] != 0
            or type(row["clauses"]) is not int or row["clauses"] <= 0
            or not all(re.fullmatch(r"[0-9a-f]{64}", str(row.get(k, ""))) for k in ("model_sha256", "cnf_sha256"))):
        return None
    return row


def sat_coverage() -> list[dict]:
    """Per-family coverage of the formally verified SAT and CNF traces.

    Every number is read from the archived receipts.  Nothing is invented, and
    a missing archive is an error rather than an empty row.
    """
    rows: list[dict] = []
    base = ROOT / "grok-dossier" / "lab" / "verified_sat" / "results.jsonl"
    if not base.is_file():
        raise SystemExit("missing SAT receipt archive: %s" % base.relative_to(ROOT))
    by_k: dict[int, list[dict]] = {}
    for number, line in enumerate(base.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        row = json.loads(line)
        key = row.get("k")
        if not isinstance(key, int):
            raise SystemExit("malformed SAT receipt on line %d" % number)
        by_k.setdefault(key, []).append(row)
    for k in sorted(by_k):
        items = by_k[k]
        verified = sum(1 for r in items if r.get("cake_lpr") == "s VERIFIED UNSAT")
        sizes = [r["N"] for r in items if isinstance(r.get("N"), int)]
        rows.append({
            "family": "r_%d(N) upper bounds" % k,
            "cases": len(items),
            "verified": verified,
            "range": "%d to %d" % (min(sizes), max(sizes)),
            "status": "verified" if verified == len(items) else "partial",
        })
    cyc = ROOT / "grok-dossier" / "certs" / "cyclic_k4_d22" / "results.jsonl"
    if not cyc.is_file():
        raise SystemExit("missing cyclic receipt archive: %s" % cyc.relative_to(ROOT))
    items = [json.loads(line) for line in cyc.read_text(encoding="utf-8").splitlines() if line.strip()]
    verified = sum(1 for r in items if r.get("cake_lpr") == "s VERIFIED UNSAT")
    periods = [r["P"] for r in items if isinstance(r.get("P"), int)]
    rows.append({
        "family": "four-term cutoff 22, cyclic words",
        "cases": len(items),
        "verified": verified,
        "range": "period %d to %d" % (min(periods), max(periods)),
        "status": "verified" if verified == len(items) else "partial",
    })
    return rows


def facts() -> dict:
    zoo = _zoo()
    missing = [zid for zid in ZOO_IDS.values() if zid not in zoo]
    if missing:
        raise SystemExit("BOUND_ZOO.csv missing expected id(s): " + ", ".join(missing))

    coverage = _tsv(ROOT / "grok-dossier" / "lean-coverage" / "coverage.tsv")
    cov_counts = Counter((row.get("status") or "").strip() for row in coverage)
    findings = _tsv(ROOT / "FINDINGS.tsv")
    find_status = Counter((row.get("status") or "").strip() for row in findings)
    find_class = Counter((row.get("class") or "").strip() for row in findings)
    inventory = _tsv(ROOT / "grok-dossier" / "certs" / "inventory.tsv")

    verified, claimed = cake_lpr_count()

    def bound(key: str) -> dict[str, str]:
        row = zoo[ZOO_IDS[key]]
        return {
            "id": row["id"],
            "object": row["object"],
            "bound": row["bound"],
            "label": row.get("label") or "",
            "type": row.get("type") or "",
        }

    return {
        "behrend_lower": bound("behrend_lower"),
        "r3_212_model": frontier_witness(ROOT),
        "beta4_22": bound("beta4_22"),
        "beta4_23_26": bound("beta4_23_26"),
        "beta4_27_34": bound("beta4_27_34"),
        "beta3_39_51": bound("beta3_39_51"),
        "beta3_52": bound("beta3_52"),
        "beta3_19_26": bound("beta3_19_26"),
        "coverage_rows": coverage,
        "coverage_counts": dict(cov_counts),
        "coverage_total": len(coverage),
        "findings_total": len(findings),
        "findings_status": dict(find_status),
        "findings_class": dict(find_class),
        "inventory": inventory,
        "cake_verified": verified,
        "cake_claimed": claimed,
        "sat_coverage": sat_coverage(),
    }


if __name__ == "__main__":
    import pprint

    f = facts()
    slim = {k: v for k, v in f.items() if k not in {"coverage_rows", "inventory"}}
    pprint.pp(slim)
    print("coverage rows", f["coverage_total"], "inventory", len(f["inventory"]))
