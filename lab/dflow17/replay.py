"""Recompute the two six-term proofs. Creates executables only in a temp directory."""
from pathlib import Path
import difflib
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def run(command):
    return subprocess.run(command, check=True, cwd=ROOT, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE).stdout


def compare(name, output):
    actual = output.splitlines()
    expected = (ROOT / name).read_text(encoding="utf-8").splitlines()
    if actual != expected:
        raise SystemExit("\n".join(difflib.unified_diff(expected, actual, name, "replay")))
    print("PASS", name)


def main():
    with tempfile.TemporaryDirectory(dir=ROOT) as temp:
        for stem in ("erase89", "verify_stability"):
            exe = str(Path(temp) / (stem + (".exe" if os.name == "nt" else "")))
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O3", "-pipe",
                            str(ROOT / (stem + ".cpp")), "-o", exe], check=True, cwd=temp)
            compare(stem + ".txt", run([exe]))


if __name__ == "__main__":
    main()
