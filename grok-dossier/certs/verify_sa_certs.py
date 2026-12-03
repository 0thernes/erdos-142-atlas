#!/usr/bin/env python3
"""Re-verify committed Neon and Grok SA_R2 dual certificates."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VERIFIER = ROOT / "neon4-dossier/lab/verify_sa_round2_certs.py"


def files() -> list[Path]:
    neon_dir = ROOT / "neon4-dossier/lab/results"
    neon = sorted(
        p for p in neon_dir.iterdir()
        if p.name.startswith(("sa_round2_cert_N", "sa_round2_cert_neon_N")) and p.name.endswith(".json")
    )
    grok = sorted((ROOT / "grok-dossier/tsotchke-lab/sa_r2").glob("sa_round2_cert_grok_N*.json"))
    return neon + grok


def main() -> int:
    paths = files()
    if len(paths) < 12:
        print(f"expected at least 12 certificates, found {len(paths)}", file=sys.stderr)
        return 1
    cmd = [sys.executable, "-B", str(VERIFIER), "--require-below-half", *[str(p) for p in paths]]
    return subprocess.call(cmd)


if __name__ == "__main__":
    raise SystemExit(main())
