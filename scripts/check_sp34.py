"""Replay the SP-34 papers from a checkout. Requires Python 3.10+ and Lean 4.35."""
from pathlib import Path
from subprocess import check_output, STDOUT
from fractions import Fraction
import os
import sys

ROOT = Path(__file__).resolve().parents[1]
CASES = (
    ("uniform_doubling", "Doubling", "verify.py", "checks.txt", 9),
    ("five_thirds", "Envelope", "check_mesh.py", "checks53.txt", 4),
)


def replay(folder, paper, checker, log, count):
    path = ROOT / "lab" / folder

    def run(*command):
        return check_output(command, cwd=path, stderr=STDOUT, encoding="utf-8",
                            env=dict(os.environ, PYTHONOPTIMIZE="", PYTHONUTF8="1"))

    version = run("lean", "-v")
    if not version.startswith("Lean (version 4.35.0,"):
        raise RuntimeError(f"Unexpected toolchain in {path}: {version}")
    lean = run("lean", "-j1", "-DwarningAsError=true", paper + ".lean")
    reports = lean.splitlines()
    if len(reports) != count:
        raise ValueError(f"Expected {count} Lean dependency reports for {paper}")
    for line in reports:
        head, sep, deps = line.partition(" depends on axioms: [")
        if not sep or not head or not deps.endswith("]") or not set(deps[:-1].split(", ")) <= {
                "propext", "choice", "Classical.choice", "Quot.sound"}:
            raise ValueError(f"Unexpected Lean report: {line}")
    actual = reports + run(sys.executable, "-B", checker).splitlines()
    expected = (path / log).read_text(encoding="utf-8").splitlines()[1:]
    if actual != expected:
        raise ValueError(f"Replay differs from {log} in {folder}\n" + "\n".join(actual))
    print(f"{folder} passed {count} dependency reports and matched its exact checks.")


def profile(k, size):
    """Enumerate each admissible subset once, grouped by its last point."""
    ends = [[] for _ in range(size)]
    for last in range(size):
        for step in range(1, last // (k - 1) + 1):
            ends[last].append(sum(1 << (last - step * j) for j in range(1, k)))
    best = [0] * (size + 1)

    def visit(mask, start, count):
        for last in range(start, size):
            if any(mask & prev == prev for prev in ends[last]):
                continue
            best[last + 1] = max(best[last + 1], count + 1)
            visit(mask | (1 << last), last + 1, count + 1)

    visit(0, 0, 0)
    for n in range(1, size + 1):
        best[n] = max(best[n], best[n - 1])
    return best


def check_question():
    for k in (3, 4):
        r = profile(k, 20)
        ratios = {n: Fraction(r[2 * n], r[n]) for n in range(1, 11)}
        worst = min(ratios.values())
        print(f"k={k}, 1 <= N <= 10, minimum {worst} at",
              [n for n in ratios if ratios[n] == worst])
        if worst < Fraction(5, 4) or (k == 3 and (r[5], r[10]) != (4, 5)):
            raise ValueError(f"Review the finite comparison for k={k}: {r}")
    print("The finite search gives no lower bound for untested lengths.")


if __name__ == "__main__":
    check_question()
    for case in CASES:
        replay(*case)
