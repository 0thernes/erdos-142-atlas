#!/usr/bin/env python3
"""Build or check the computational-certificate inventory (Grok seat).

A row is a computational claim together with its certificate kind:
witness, cake_lpr (LRAT checked), computer-assisted (upper certificate /
periodic word), or unchecked. Run from the repository root:

    python3 -B grok-dossier/certs/inventory.py          # write inventory.tsv
    python3 -B grok-dossier/certs/inventory.py --check  # exit 1 if stale
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent / "inventory.tsv"
CYC = Path(__file__).resolve().parent / "cyclic_k4_d22" / "results.jsonl"
FIELDS = ["id", "claim", "kind", "label", "evidence", "note"]


def rows() -> list[dict[str, str]]:
    out: list[dict[str, str]] = []
    sat = ROOT / "grok-dossier/lab/verified_sat/results.jsonl"
    recs = [json.loads(line) for line in sat.read_text(encoding="utf-8").splitlines() if line.strip()]
    if len(recs) != 312:
        raise SystemExit(f"expected 312 cake_lpr receipts, found {len(recs)}")
    bad = [r for r in recs if r.get("cake_lpr") != "s VERIFIED UNSAT" or r.get("drat_trim") != "VERIFIED"]
    if bad:
        raise SystemExit(f"{len(bad)} SAT receipts are not fully verified")
    byk: dict[int, int] = {}
    for r in recs:
        byk[r["k"]] = byk.get(r["k"], 0) + 1
    out.append({
        "id": "SAT312",
        "claim": "finite r_k(N) upper bounds, 312 cases",
        "kind": "cake_lpr",
        "label": "verified",
        "evidence": "grok-dossier/lab/verified_sat/results.jsonl (commit aad99fa replay)",
        "note": "counts by k=3,4,5,6: " + ",".join(str(byk[k]) for k in sorted(byk)) +
                "; cake_lpr returned s VERIFIED UNSAT on every row; encoding audit is separate",
    })
    sa_dir = ROOT / "neon4-dossier/lab/results"
    sa_files = sorted(sa_dir.glob("sa_round2_cert_N*.json"))
    out.append({
        "id": "SA_R2",
        "claim": "pure linear second-round SA dual certificates, N=16..19 (Neon)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "neon4-dossier/lab/verify_sa_round2_certs.py; " +
                    ", ".join(p.name for p in sa_files),
        "note": f"{len(sa_files)} committed JSON certificates; cheap CI re-verifies them",
    })
    grok_sa_dir = ROOT / "grok-dossier/tsotchke-lab/sa_r2"
    grok_sa = sorted(grok_sa_dir.glob("sa_round2_cert_grok_N*.json"))
    out.append({
        "id": "SA_R2_GROK",
        "claim": "pure linear second-round SA dual certificates, N=17 and 20..26 (Grok)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "neon4-dossier/lab/verify_sa_round2_certs.py (same rational verifier); " +
                    ", ".join(p.name for p in grok_sa),
        "note": f"{len(grok_sa)} committed JSON certificates, independently generated; "
                "cheap CI re-verifies them and requires U(N)<N/2 for N>=17",
    })
    out.append({
        "id": "B4_22",
        "claim": "beta_4(22)=16/39, sharp intercept 236",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff22-lower/Period78.lean; lab/cutoff22-future; GrokWitness.word78_admissible",
        "note": "period-78 lower witness (32 sites) plus an all-length upper certificate; Lean checks the word and the density deduction under the upper inequality",
    })
    out.append({
        "id": "B4_23_26",
        "claim": "beta_4(D)=11/27 for 23<=D<=26, sharp intercept 166",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff23-26; lean/Cutoff23Plateau.lean; GrokWitness.word27_admissible",
        "note": "period-27 word of weight 11, admissible through cutoff 26",
    })
    out.append({
        "id": "B4_22_2355",
        "claim": "beta_4(22)<=23/55 (valid, not tight)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff22-23-55; three agreeing programs",
        "note": "superseded as the density by 16/39; remains a correct weaker upper certificate",
    })
    out.append({
        "id": "W20_34",
        "claim": "20-site 4-AP-free subset of a 34-site interval, forcing intercept 236",
        "kind": "witness",
        "label": "proof-checked",
        "evidence": "lean/CertificateGap.lean: cutoff22_witness34; GrokWitness.sites20_free",
        "note": "kernel-checked in both Mathlib and core Lean",
    })
    out.append({
        "id": "R3_43_MODEL",
        "claim": "Ergezer's 43-site witness satisfies the actual N=211 and N=212 target-43 CNFs",
        "kind": "witness",
        "label": "computer-assisted",
        "evidence": "grok-dossier/lab/r3_212/model-replay.json; grok-dossier/lab/r3_212/check_model.py",
        "note": "All 549147 and 552951 clauses respectively hold under complete site and counter assignments. The target-44 negative model control leaves that instance open.",
    })
    out.append({
        "id": "R3_212",
        "claim": "r_3(212) in {43,44}",
        "kind": "unchecked",
        "label": "reported",
        "evidence": "BOUND_ZOO B017 (Ergezer 2026); GrokChallenges.r3_212_in_window",
        "note": "no DRAT/LRAT proof from this repository. kissat and CaDiCaL both returned UNKNOWN after a 14400s wall-clock limit (started 02:50–02:51 UTC, exited 18:41 UTC, 1 Dec 2026) on r3_212_44.cnf (8594 vars, 575257 clauses), without proof output. A proof-producing rerun is not feasible in a comparable ~4h window: the decision itself did not finish. Nothing is claimed.",
    })

    # Period 23-48 cyclic words vs 11/27 at cutoff 22 (cake_lpr receipts; no LRAT in git).
    if CYC.exists():
        import importlib.util
        spec = importlib.util.spec_from_file_location(
            "check_cyc", Path(__file__).resolve().parent / "cyclic_k4_d22" / "check_receipts.py")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        recs = mod.load(CYC)
        errs = mod.check(recs)
        note = (
            f"{len(recs)} CaDiCaL + cake_lpr receipts for P=23..48; every row is "
            "s VERIFIED UNSAT. LRAT traces are not committed (P=46 is about 1.09 GiB). "
            "This does not change beta_4(22)=16/39; it upgrades the earlier unchecked "
            "cyclic_lower.py search. Reproduce: see cyclic_k4_d22/README.md."
        )
        if errs:
            note = "INVALID RECEIPTS: " + "; ".join(errs)
        out.append({
            "id": "CYC_K4_D22",
            "claim": "no period-23..48 cyclic word beats 11/27 at four-term cutoff 22",
            "kind": "cake_lpr",
            "label": "verified" if not errs else "unchecked",
            "evidence": "grok-dossier/certs/cyclic_k4_d22/results.jsonl; grok-dossier/certs/cyclic_k4_d22/README.md; grok-dossier/certs/cyclic_k4_d22/prove_cyclic.py",
            "note": note,
        })

    return out


def write(path: Path, data: list[dict[str, str]]) -> None:
    with path.open("w", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(data)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    data = rows()
    if args.check:
        if not OUT.exists():
            print(f"missing {OUT}", file=sys.stderr)
            return 1
        current = OUT.read_text(encoding="utf-8")
        from io import StringIO
        buf = StringIO()
        w = csv.DictWriter(buf, fieldnames=FIELDS, delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(data)
        if current != buf.getvalue():
            print("inventory.tsv is stale; rerun grok-dossier/certs/inventory.py", file=sys.stderr)
            return 1
        cyc_ok = any(r.get("id") == "CYC_K4_D22" for r in data)
        extra = ", plus cyclic k=4 D=22 periods 23-48" if cyc_ok else ""
        print(f"CERTS_OK: {len(data)} inventory rows, 312 cake_lpr receipts all VERIFIED{extra}")
        return 0
    write(OUT, data)
    print(f"wrote {OUT} ({len(data)} rows)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
