"""Re-elaborate every Lean file in lean/ from source, one at a time.

Runs `lake env lean <file>` for each `lean/*.lean` (sorted), each in its own
child process and records exit status, wall time,
peak RSS, `sorry` warnings and the axiom lines printed by `#print axioms`.

Usage (from the repository root, with Lean 4.35.0's bin on PATH):
    python3 -B lab/cloud_replay_20261201/replay_lean.py lab/cloud_replay_20261201/out
"""
import hashlib, os, resource, subprocess, sys, time
from pathlib import Path

CAP = None  # no address-space cap: Lean reserves large virtual mappings; peak RSS is recorded instead

def limit():
    if CAP is None:
        return
    resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))

def main(out):
    out = Path(out); (out / "logs").mkdir(parents=True, exist_ok=True)
    lean_dir = Path("lean")
    rows = ["file\tsha256\texit\twall_s\tmax_rss_mib\tsorry_warnings\taxiom_lines\tsorryAx_lines\terrors"]
    for f in sorted(lean_dir.glob("*.lean")):
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        t0 = time.monotonic()
        p = subprocess.run(["lake", "env", "lean", f.name], cwd=lean_dir,
                           capture_output=True, text=True, preexec_fn=limit)
        wall = time.monotonic() - t0
        rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss  # high-water mark over all children so far
        log = p.stdout + p.stderr
        (out / "logs" / (f.stem + ".log")).write_text(log)
        sha = hashlib.sha256(f.read_bytes()).hexdigest()
        rows.append("\t".join(map(str, [
            f.name, sha, p.returncode, f"{wall:.1f}", rss // 1024,
            log.count("declaration uses `sorry`") + log.count("declaration uses 'sorry'"), log.count("depends on axioms"),
            log.count("sorryAx"), sum(1 for l in log.splitlines() if ": error" in l)])))
        print(rows[-1], flush=True)
    (out / "replay.tsv").write_text("\n".join(rows) + "\n")

if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "lab/cloud_replay_20261201/out")
