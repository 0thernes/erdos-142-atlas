#!/usr/bin/env python3
"""Finite cross-checks and optional clean Lean 4.35.0 rebuild for item 20."""
# SPDX-License-Identifier: Apache-2.0 OR MIT
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {
    "PathBound": ["projection", "saturation"],
    "Compress": ["compress"],
    "Branch": ["forkBound", "branching"],
    "Center": ["centerBound"],
    "Six": ["windowBound", "sixSaturation"],
    "Five": ["five"],
}


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def algebra():
    # Compare changes in two rows with the same recorded values. An
    # additional missing index in the last row must have zero change.
    from fractions import Fraction as Q
    for h, t, s, u, w in [(-1, 1, 3, 2, 1), (1, 2, 3, 4, 2), (2, 1, 3, 5, 4)]:
        z = (1 - Q(u, s)) / (1 - Q(u, w))
        check((1 - Q(h, u)) * z + Q(h, u) * (1 - Q(u, t)) == 0, "two-row identity")
        check(t != u and s * w != 0, "backward decoding")

    # Every displayed linear identity is determined by these basis tests.
    for a, b, d in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        c, cp = a + b, a + d
        D, E = d - b, b + cp
        U, W = a + D, E - a
        F = c + 2 * U
        check(D == cp - c and E == d + c, "D,E")
        check(U == cp - b and W == b + d, "U,W")
        check(F == 3 * cp - W and F - 2 * d == 3 * a - b, "F")
        check(2 * a == c + cp - W, "joint labels")
        X = [a + j * b for j in range(5)]
        Y = [a + j * d for j in range(5)]
        f1, f2 = X[4] - Y[4], X[4] - 2 * Y[4]
        g1, g2 = 4 * X[3] - 3 * Y[4], 4 * X[3] - 6 * Y[4]
        check(f1 == 4 * (X[1] - Y[1]), "initial value")
        check(g1 == 3 * f1 + a and g2 == 3 * f2 + a, "odd rows")
        check(3 * f2 == g1 - 4 * Y[3] and 6 * X[2] == g2 + 8 * Y[3], "even rows")
    print("Exact linear identities passed for all four projection arguments.")


def intervals(limit=13):
    for k in range(4, 8):
        counts = []
        for n in range(1, limit + 1):
            full = (1 << n) - 1
            aps = [sum(1 << (a + i * d) for i in range(k))
                   for d in range(1, (n - 1) // (k - 1) + 1)
                   for a in range(n - (k - 1) * d)]
            count = 0
            for A in range(full + 1):
                covered = A
                for ap in aps:
                    diff = ap & ~A
                    if not diff:
                        break
                    if not (diff & (diff - 1)):
                        covered |= diff
                else:
                    if covered != full:
                        continue
                    count += 1
                    m = bin(A).count("1")
                    check((n + m) ** 12 <= 2 ** 12 * m ** 23, (k, n, A))
                    if k == 5:
                        # Exact, slightly stronger than the simplified N-alone corollary.
                        check((n + 2 * m) ** 10 <= 3 ** 10 * m ** 19, (k, n, A))
                    if k >= 6:
                        check((n + 2 * m) ** 4 <= 3 ** 4 * m ** 7, (k, n, A))
            check(count, "no maximal set found")
            counts.append(count)
        print(f"k={k}, N=1..{limit}, {sum(counts)} maximal sets: {counts}")


def replay(lean):
    version = subprocess.check_output([lean, "--version"], encoding="utf-8")
    print(version.strip())
    check("version 4.35.0," in version, "Use Lean 4.35.0 for the recorded replay.")
    with tempfile.TemporaryDirectory(prefix="item20-", dir=ROOT) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for module, names in MODULES.items():
            path = ROOT / (module + ".lean")
            source = path.read_text(encoding="utf-8")
            check(not re.search(r"\b(sorry|admit|native_decide|axiom)\b", source),
                  "unexpected declaration or tactic in " + module)
            out = subprocess.run([lean, "-j1", "-o",
                                  str(Path(tmp) / (module + ".olean")), path.name],
                                 cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, encoding="utf-8")
            print(out.stdout.strip())
            out.check_returncode()
            check("warning:" not in out.stdout, "warning from " + module)
            for name in names:
                match = re.search(r"'SlotBound\." + name + r"' depends on axioms:\s*\[([^]]*)\]",
                                  out.stdout)
                check(match and set(match[1].split(", ")) <=
                      {"propext", "Classical.choice", "Quot.sound"}, module + "." + name)
        print("All six modules compiled. All reported theorem dependencies passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", nargs="?", const="lean", help="also compile all proofs")
    args = parser.parse_args()
    algebra()
    intervals()
    if args.lean:
        replay(args.lean)
