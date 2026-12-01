#!/usr/bin/env python3
"""Reproduce the period 23–48 vs 11/27 UNSAT proofs at four-term cutoff 22.

For each period P in 23..48, the instance asks for a cyclic 0/1 word of
length P and weight at least floor(11 P / 27)+1 that avoids every 4-term
progression of difference 1..22 on the cycle. CaDiCaL writes an LRAT trace
and cake_lpr checks it. Receipts (hashes, sizes, solver lines) are written
to results.jsonl. The LRAT traces themselves are not part of the repository.

This script needs pysat, CaDiCaL, and cake_lpr. See README.md for the
command used on 1 December 2026.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory

from pysat.card import CardEnc, EncType
from pysat.formula import CNF
import check_receipts


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    buffer = memoryview(bytearray(min(path.stat().st_size, 8 * 1024 * 1024)))
    with path.open("rb", buffering=0) as stream:
        while size := stream.readinto(buffer):
            digest.update(buffer[:size])
    return digest.hexdigest()


def solve_one(P: int, k: int, D: int, out: Path, cadical: Path, cake: Path, archived: dict | None = None) -> dict:
    w = (11 * P) // 27 + 1
    f = CNF()
    seen: set[tuple[int, ...]] = set()
    for a in range(P):
        for d in range(1, D + 1):
            c = tuple(sorted({(a + j * d) % P for j in range(k)}))
            if c in seen:
                continue
            seen.add(c)
            f.append([-(x + 1) for x in c])
    enc = CardEnc.atleast(lits=list(range(1, P + 1)), bound=w, top_id=P, encoding=EncType.totalizer)
    f.extend(enc.clauses)
    cnf = out / f"P{P}_w{w}.cnf"
    lines = [f"p cnf {f.nv} {len(f.clauses)}"]
    for cl in f.clauses:
        lines.append(" ".join(map(str, cl)) + " 0")
    cnf.write_bytes(("\n".join(lines) + "\n").encode("ascii"))
    cnf_digest = sha256(cnf)
    if archived is not None and cnf_digest != archived["cnf_sha256"]:
        raise ValueError(f"P={P}: generated CNF differs from the archived instance")
    lrat = out / f"P{P}_w{w}.lrat"
    # Publish an empty trace alongside the failed receipt if a solver emits nothing.
    lrat.write_bytes(b"")
    logp = out / f"P{P}_w{w}.log"
    lim = 300 if P <= 40 else 1200
    t0 = time.monotonic()
    with logp.open("wb") as log_stream:
        proc = subprocess.run(
            [str(cadical), "--lrat=true", "--no-binary", "--unsat", "-t", str(lim), str(cnf), str(lrat)],
            stdout=log_stream, stderr=subprocess.STDOUT, check=False,
        )
    solve_s = time.monotonic() - t0
    statuses = [line for line in logp.read_text(errors="replace").splitlines() if line.startswith("s ")]
    if proc.returncode == 20 and statuses == ["s UNSATISFIABLE"]:
        sat = "UNSATISFIABLE"
    elif proc.returncode == 10 and statuses == ["s SATISFIABLE"]:
        sat = "SATISFIABLE"
    else:
        sat = "UNKNOWN"
    cake_line = ""
    cake_exit = None
    cake_s = 0.0
    if sat == "UNSATISFIABLE" and lrat.exists() and lrat.stat().st_size:
        t1 = time.monotonic()
        cproc = subprocess.run([str(cake), str(cnf), str(lrat), "--CML_HEAP_SIZE=2048", "--CML_STACK_SIZE=256"],
                               capture_output=True, text=True, check=False)
        cake_s = time.monotonic() - t1
        cake_exit = cproc.returncode
        statuses = [line for line in cproc.stdout.splitlines() if line.startswith("s ")]
        if cake_exit == 0 and statuses == ["s VERIFIED UNSAT"]:
            cake_line = "s VERIFIED UNSAT"
        else:
            cake_line = f"checker rejected proof (exit {cake_exit}): {(cproc.stdout + cproc.stderr).strip()}"
    rec = {
        "k": k,
        "D": D,
        "P": P,
        "w": w,
        "vars": f.nv,
        "clauses": len(f.clauses),
        "cnf_bytes": cnf.stat().st_size,
        "lrat_bytes": lrat.stat().st_size if lrat.exists() else 0,
        "solve_s": round(solve_s, 2),
        "cake_s": round(cake_s, 2),
        "cadical": sat,
        "cake_lpr": cake_line,
        "cnf_sha256": cnf_digest,
        "lrat_sha256": sha256(lrat) if lrat.exists() and lrat.stat().st_size else "",
        "cadical_exit": proc.returncode,
        "cake_exit": cake_exit,
    }
    if archived is not None:
        rec["archived_lrat_match"] = rec["lrat_sha256"] == archived["lrat_sha256"]
    return rec


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=Path("/tmp/cyc_k4_d22"))
    ap.add_argument("--cadical", type=Path, required=True)
    ap.add_argument("--cake-lpr", type=Path, required=True)
    ap.add_argument("--from-P", type=int, default=23)
    ap.add_argument("--to-P", type=int, default=48)
    args = ap.parse_args(argv)
    if not 23 <= args.from_P <= args.to_P <= 48:
        ap.error("the period range must satisfy 23 <= from-P <= to-P <= 48")
    if args.out.resolve() == Path(__file__).resolve().parent:
        ap.error("use a separate output directory to preserve the archived receipts")
    archived = check_receipts.load()
    errors = check_receipts.check(archived)
    if errors:
        ap.error("invalid committed archive: " + "; ".join(errors))
    by_period = {row["P"]: row for row in archived}
    args.out.mkdir(parents=True, exist_ok=True)
    recs = []
    with TemporaryDirectory(dir=args.out) as tmp:
        stage = Path(tmp)
        for P in range(args.from_P, args.to_P + 1):
            rec = solve_one(P, 4, 22, stage, args.cadical, args.cake_lpr, by_period[P])
            recs.append(rec)
            print(json.dumps(rec), flush=True)
            for artifact in stage.iterdir():
                artifact.replace(args.out / artifact.name)
        receipt = stage / "results.jsonl"
        receipt.write_text("".join(json.dumps(r) + "\n" for r in recs), encoding="utf-8", newline="\n")
        receipt.replace(args.out / receipt.name)
    print("DONE", len(recs), file=sys.stderr)
    return 0 if all(r["cake_lpr"] == "s VERIFIED UNSAT" for r in recs) else 1


if __name__ == "__main__":
    raise SystemExit(main())
