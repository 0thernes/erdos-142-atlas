#!/usr/bin/env python3
"""Safe sequential/bounded Lean 4.35.0 + leanchecker shard builder with incremental skip."""
from __future__ import annotations

import concurrent.futures
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_DIR = ROOT / "lean"
LAKE = Path.home() / ".elan" / "bin" / "lake.exe"


def build_one(mod: str, force: bool = False) -> tuple[str, int, int, float, float, str]:
    src = LEAN_DIR / f"{mod}.lean"
    olean = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / f"{mod}.olean"
    stamp = LEAN_DIR / ".lake" / "build" / "lib" / "lean" / f"{mod}.checked"
    if not force and olean.exists() and stamp.exists():
        if olean.stat().st_mtime >= src.stat().st_mtime and stamp.stat().st_mtime >= olean.stat().st_mtime:
            return (mod, 0, 0, 0.0, 0.0, "cached")
    if not force and olean.exists() and olean.stat().st_size > 1024 and olean.stat().st_mtime >= src.stat().st_mtime:
        dt1 = 0.0
    else:
        tmp_olean = olean.with_suffix(".olean.tmp")
        if tmp_olean.exists():
            tmp_olean.unlink()
        t0 = time.time()
        p1 = subprocess.run(
            [str(LAKE), "env", "lean", "-o", str(tmp_olean), f"{mod}.lean"],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
        )
        dt1 = time.time() - t0
        if p1.returncode != 0:
            if tmp_olean.exists():
                tmp_olean.unlink()
            return (mod, p1.returncode, -1, dt1, 0.0, (p1.stdout + p1.stderr)[-2000:])
        tmp_olean.replace(olean)
    t1 = time.time()
    p2 = subprocess.run(
        [str(LAKE), "env", "leanchecker", mod],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
    )
    dt2 = time.time() - t1
    if p2.returncode == 0:
        stamp.write_text("ok\n", encoding="ascii")
    out = (p2.stdout + p2.stderr)[-1000:]
    return (mod, 0, p2.returncode, dt1, dt2, out)


def main() -> int:
    jobs = 1
    force = False
    mods: list[str] = []
    i = 1
    while i < len(sys.argv):
        if sys.argv[i] in ("-j", "--jobs"):
            jobs = int(sys.argv[i + 1])
            i += 2
        elif sys.argv[i] == "--force":
            force = True
            i += 1
        else:
            mods.append(sys.argv[i])
            i += 1
    print(f"Building {len(mods)} Lean modules with jobs={jobs}: {mods}", flush=True)
    if jobs <= 1:
        for m in mods:
            mod, rc1, rc2, dt1, dt2, out = build_one(m, force)
            status = "CACHED" if out == "cached" else ("OK" if (rc1 == 0 and rc2 == 0) else "FAIL")
            print(f"  [{status}] {mod}: lean={rc1} ({dt1:.1f}s), checker={rc2} ({dt2:.1f}s)", flush=True)
            if status == "FAIL":
                print(out, flush=True)
                return 1
        return 0
    failed = False
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        futs = {ex.submit(build_one, m, force): m for m in mods}
        for fut in concurrent.futures.as_completed(futs):
            mod, rc1, rc2, dt1, dt2, out = fut.result()
            status = "CACHED" if out == "cached" else ("OK" if (rc1 == 0 and rc2 == 0) else "FAIL")
            print(f"  [{status}] {mod}: lean={rc1} ({dt1:.1f}s), checker={rc2} ({dt2:.1f}s)", flush=True)
            if status == "FAIL":
                print(out, flush=True)
                failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
