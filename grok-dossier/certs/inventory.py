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


    out.append({
        "id": "LC_TOP",
        "claim": "top-coefficient log-concavity of the 3-AP independence polynomial fails at N=58,59,63,64,65,74",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "papers/suite/data/lc_table.json; grok-dossier/lean-ci/proofs/GrokLogConcave.lean; grok-dossier/certs/check_lc_certs.py; grok-dossier/lab/verified_sat/results.jsonl",
        "note": "The six FAIL rows satisfy c_{r-1}^2 < c_{r-2} c_r (kernel-checked). The r3(N) values used match OEIS A003002 and the k=3 cake_lpr receipts (claimed_r, threshold=r3+1, s VERIFIED UNSAT). Those receipts are upper bounds; this row does not itself exhibit a maximum AP-free witness. Coefficient counts remain computer-assisted (OEIS A334187 and independent counters).",
    })
    out.append({
        "id": "BETA3_8_27",
        "claim": "beta_3(D)=8/27 for 19<=D<=26",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/neon_plateau_replay/README.md; lab/neon_plateau_replay/replay.py; lab/neon_plateau_replay/transcript.txt",
        "note": "Independent C++ replay of Neon's cutoff-19 upper potential and the period-27 word through cutoff 26. Reproduce: python -B lab/neon_plateau_replay/replay.py. Not an unrestricted r3 bound.",
    })
    out.append({
        "id": "BETA3_3_13",
        "claim": "beta_3(D)=3/13 for 39<=D<=51, with earlier exact plateaus 8/29 (D=28), 10/37 (D=29-36), 10/39 (D=37-38)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/astra_prefix_crosscheck/cutoff39.md; lab/astra_prefix_crosscheck/receipt.tsv; lab/astra_prefix_crosscheck/README.md",
        "note": "Astra's prefix certificates; Grok ladder.json agrees through D=38. The receipt records exact upper/lower meetings at 8/29, 10/37 and 10/39, and the 3/13 meeting for D=39-51 is documented in cutoff39.md. Not an unrestricted r3 bound.",
    })

    out.append({
        "id": "S4_CERTS",
        "claim": "s_4(n) census certificates: unique minima at n=25 (size 9) and n=33 (size 11); SAT projection counts for n=25..35; s_4(n) table for n=45..54",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/saturation4_certificates/README.md; lab/saturation4_certificates/receipts.json; lab/saturation4_certificates/check_data.py; lab/saturation4_certificates/replay.py; lab/saturation4_certificates/proofs/",
        "note": "Grok independently re-ran check_data.py --recount and digest-only replay.py on 1 December 2026 (US Pacific); both exited 0 (11 reflection counts and 21 witnesses; five DRUP formula/trace hashes match receipts). The five archived traces now have a separate cake_lpr row (S4_DRUP). The two CaDiCaL decisions excluding size <=12 on 45 sites and <=13 on 46 sites have no archived proof trace, as the lane README states. Historical priority is unverified. Not an r_4 bound.",
    })
    out.append({
        "id": "S4_DRUP",
        "claim": "five archived s_4 DRUP traces are UNSAT: s4-25-atmost-8, s4-25-atmost-9-other, s4-26-atmost-9, s4-27-atmost-9, s4-33-atmost-11-other",
        "kind": "cake_lpr",
        "label": "verified",
        "evidence": "lab/saturation4_certificates/proofs/; lab/saturation4_certificates/receipts.json; lab/saturation4_certificates/replay.py",
        "note": "Grok independently re-ran replay.py --drat-trim/--cake-lpr on 1 December 2026 (US Pacific). All five traces printed 'VERIFIED UNSAT (two checkers)' and the process exited 0. Local checker SHA-256: drat-trim b6974d090765ed6191d94fede7a082e58b5020c655865a27a2ad98214f6a3f74, cake_lpr 688e465d65451c089fb6509785b4e929e8725d81e3cb1d689b3ec5c600f96ea9 (these differ from the lane README pins d1305faa... and 29e02af7...). This does not certify the s_4(45) and s_4(46) solver decisions, which have no archived traces, nor the Python census counts (see S4_CERTS). Not an r_4 bound.",
    })
    out.append({
        "id": "CUTOFF27_P54",
        "claim": "period-54 cutoff-27 optimum is 18 (weight 19 excluded)",
        "kind": "computer-assisted",
        "label": "computer-assisted",
        "evidence": "lab/cutoff27-period54/verify_period54.py; lab/cutoff27-period54/README.md; lean/Cutoff27Period54.lean",
        "note": "Grok independently re-ran verify_period54.py on 1 December 2026 (US Pacific); it exited 0 and reported period-54 optimum 18, weight 19 excluded in 88452 pairs of coset supports, and legal coset counts by weight {5: 2754, 6: 1836, 7: 324, 8: 0}. This is a periodic/cutoff statement, not an unrestricted r_4 bound. The Lean file is another lane's; it was not recompiled in this pass.",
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
