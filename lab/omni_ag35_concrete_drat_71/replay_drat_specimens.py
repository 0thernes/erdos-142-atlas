#!/usr/bin/env python3
"""
Standalone independent replay verifier for archived ASCII DRAT specimens
in `drat_specimens/`. Runs `drat-trim` on every `pair_XXXX.cnf` / `pair_XXXX.drat`
pair, computes SHA-256 digests, and writes `drat_specimens_replay_receipt.json`.
"""
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SPEC_DIR = ROOT / "drat_specimens"
RECEIPT_PATH = ROOT / "drat_specimens_replay_receipt.json"
DRAT_TRIM = os.environ.get("DRAT_TRIM_BIN", "/root/e142_omni/drat-trim")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    cnfs = sorted(SPEC_DIR.glob("pair_*.cnf"))
    if not cnfs:
        print(f"ERROR: No pair_*.cnf files found in {SPEC_DIR}", file=sys.stderr)
        return 1

    records = []
    t0 = time.time()
    all_ok = True

    for cnf in cnfs:
        drat = cnf.with_suffix(".drat")
        if not drat.exists():
            print(f"ERROR: Missing {drat}", file=sys.stderr)
            return 1

        ts = time.time()
        proc = subprocess.run(
            [DRAT_TRIM, str(cnf), str(drat)],
            capture_output=True,
            text=True,
        )
        dt = time.time() - ts
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        verified = (proc.returncode == 0) and ("s VERIFIED" in out)
        if not verified:
            all_ok = False
        rec = {
            "specimen": cnf.stem,
            "cnf_bytes": cnf.stat().st_size,
            "drat_bytes": drat.stat().st_size,
            "cnf_sha256": sha256_file(cnf),
            "drat_sha256": sha256_file(drat),
            "drat_trim_rc": proc.returncode,
            "verified": verified,
            "trim_sec": round(dt, 4),
        }
        records.append(rec)
        print(
            f"[{len(records):2d}/{len(cnfs)}] {cnf.stem}: "
            f"verified={verified} rc={proc.returncode} time={dt:.2f}s"
        )

    merkle_hasher = hashlib.sha256()
    for r in records:
        merkle_hasher.update(
            f"{r['specimen']}:{r['cnf_sha256']}:{r['drat_sha256']}:{r['verified']}\n".encode()
        )

    receipt = {
        "status": "passed" if all_ok else "failed",
        "completed_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "drat_trim_bin": DRAT_TRIM,
        "total_specimens": len(records),
        "verified_specimens": sum(1 for r in records if r["verified"]),
        "total_elapsed_sec": round(time.time() - t0, 3),
        "specimens_merkle_sha256": merkle_hasher.hexdigest(),
        "specimens": records,
    }
    RECEIPT_PATH.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        f"DONE: {receipt['verified_specimens']}/{receipt['total_specimens']} "
        f"specimens VERIFIED in {receipt['total_elapsed_sec']}s -> {RECEIPT_PATH.name}"
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
