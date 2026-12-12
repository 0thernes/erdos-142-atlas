"""Check both proof packages. Pass --mathlib to compile and audit Lean as well."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
STUDIES = (("prefix_profiles", 10, 47), ("adjacent_persistence", 5, 24))


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def compare(folder, command, expected):
    proc = subprocess.run(
        [sys.executable, "-I", "-B", "-X", "utf8", *command],
        cwd=folder, check=True, stdout=subprocess.PIPE, encoding="utf8"
    )
    require(proc.stdout.strip() == expected.strip(), f"{folder.name}: output drift in {command[0]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Built pinned Mathlib checkout")
    parser.add_argument("--lean", default="lean", help="Absolute Lean executable or name in PATH")
    args = parser.parse_args()
    guide = (ROOT / "PREFIX_AND_GAP.md").read_text(encoding="utf8")
    links = re.findall(r"\]\(([^)]+)\)", guide)
    local = [t for t in links if not t.startswith("https://")]
    require(local and all((ROOT / t).is_file() for t in local), "Missing guide links")
    print(f"Checked {len(set(local))} local guide destinations")
    for name, modules, count in STUDIES:
        folder = ROOT / "lab" / name
        transcript = (folder / "replay.txt").read_text(encoding="utf8")
        expected = (folder / "finite.txt").read_text(encoding="utf8")
        marker = f"PASS {count} public theorem declarations in {modules} modules"
        require(transcript.rstrip().endswith(marker), f"{name}: incorrect replay summary")
        rows = re.findall(r"^([a-f0-9]{64}) (\w+\.lean) (\d+)$", transcript, re.M)
        hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in folder.glob("*.lean")}
        require(len(rows) == len(hashes) == modules, f"{name}: module count changed")
        require(sum(int(n) for _, _, n in rows) == count, f"{name}: declaration count changed")
        require(hashes == {f: h for h, f, _ in rows}, f"{name}: Lean source drift")
        require(expected.strip() in transcript, f"{name}: inconsistent finite transcript")
        if args.mathlib:
            compare(folder, ["replay.py", str(args.mathlib.resolve()), "--lean", args.lean], transcript)
            print(f"{name}: finite tests, Lean compilation and axiom audit passed")
        else:
            compare(folder, ["check.py"], expected)
            print(f"{name}: finite tests and {modules} recorded source hashes passed")
    if not args.mathlib:
        print("Lean was not invoked. Use --mathlib and --lean for the full replay.")


if __name__ == "__main__":
    main()
