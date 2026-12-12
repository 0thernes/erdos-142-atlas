"""Replay the discrete implications and independent small exact checks."""
from fractions import Fraction
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "+leanprover/lean4:v4.35.0"
AUDITS = {
    "Windows": ["AdjacentWindows." + name for name in
                ("positive", "subadd", "mono", "window", "fixed_window", "power_windows")],
    "Switch": ["AdjacentSwitch.tail_or_recurring_switch"],
}


def require(condition, context):
    if not condition:
        raise ValueError(context)


def sanity():
    for k, a in [(4097, 12), (513, 9), (65, 6)]:
        b = (k - 1).bit_length()  # ceil(log2(k))
        require(b == a + 1 and Fraction(1, b) < Fraction(1, a), k)
        require((k - 2).bit_length() == a, "preceding power of two")
    require(3 * 3**8 < 4**8 and 4**7 > 3**8 and 4**16 < (2**7) * (3**16),
            "ceiling losses in the model")
    # Each mask is a subset of [0,n). Test APs by bit intersections.
    values = {}
    for k in range(3, 8):
        row = [0]
        for n in range(1, 15):
            forbid = [sum(1 << (a + i*d) for i in range(k))
                      for d in range(1, n) for a in range(n - (k-1)*d)]
            row.append(max(bin(s).count("1") for s in range(1 << n)
                           if all(s & f != f for f in forbid)))
        require(row[1] == 1 and row[k] == k-1, (k, row))
        for y in range(1, 15):
            for x in range(1, y+1):
                require(row[x] <= row[y] <= row[x]+row[y-x], (k, x, y))
                require(row[y]*x <= 2*row[x]*y, (k, x, y))
        values[k] = row
    require(values[3][9] == 5 and values[3][10] == 5, "small r3 values")
    # Non-vacuous exact test of the staggered lemma for synthetic profiles.
    # d0(n)=1/n, d1(n)=ceil(n/c)/n, d2(n)=1. The middle profile
    # moves the successful cell. These are not claimed as AP extrema.
    winners = set()
    for c in (1, 2, 5, 11, 16, 100, 1024):
        x, y, z, D = 300, 400, 510, 4
        require((4 * D)**2 * z < z*x, "endpoint separation")
        middle = lambda n: (n+c-1)//c
        good = (all(D <= middle(n) for n in range(x, y+1)),
                all(D*middle(n) <= n for n in range(y, z+1)))
        require(any(good), (c, good))
        winners.add(good)
    require({(True, False), (False, True)} <= winners, "one-sided controls")
    print("Exact checks passed: three exponent gaps, model rounding, 70 interval maxima, both cells.")


def replay():
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        for module, targets in AUDITS.items():
            src = ROOT / (module + ".lean")
            require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b",
                                  src.read_text(encoding="utf-8")), module)
            args = ["lean", PIN, "-DwarningAsError=true", "-o",
                    str(Path(tmp) / (module + ".olean")), src.name]
            result = subprocess.run(args, cwd=ROOT, env=env, check=True,
                                    stdout=subprocess.PIPE, text=True, encoding="utf-8")
            for name in targets:
                expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                require(expected in result.stdout.splitlines(), (name, result.stdout))
                print(expected)
        subprocess.run(["leanchecker", PIN, *AUDITS], check=True, cwd=tmp, env=env)
        print("leanchecker passed for both modules. Real analytic estimates remain external.")


if __name__ == "__main__":
    sanity()
    replay()
