"""Replay the post-publication Lean supplement. Uses Python 3.10+ and elan."""
from pathlib import Path
from itertools import product
import os
import sys
import re
import hashlib
import tempfile
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "+leanprover/lean4:v4.35.0"
LAB = HERE.parent
if not (LAB / "adjacent_windows" / "Windows.lean").is_file():
    LAB = HERE.parent / "atlas" / "lab"
MAIN = LAB / "power_profiles"
if not MAIN.is_dir():
    MAIN = HERE.parent / "joint"
FILES = {
    "Windows": LAB / "adjacent_windows",
    "Gap": LAB / "adjacent_persistence",
    **{f: MAIN for f in ("Fusion", "Profile", "Transition", "Drift", "Mass")},
    **{f: HERE for f in ("Representation", "Future", "CommonGap", "Frequency")},
}
AUDIT = {
    "Adjacent": "transfer_short transfer",
    "PowerFusion": "common_windows",
    "ProfileBridge": "same",
    "FutureGap": "minimum monotone all_future comparison certificate recovery surplus coupled simultaneous",
    "ProfileFrequency": "recurrent alternative normalized rational_frequency",
}


def need(x, msg):
    if not x:
        raise RuntimeError(msg)


def finite():
    # Search all masks on 18 sites. The future minimum is truncated at 18
    # only in this regression test. The Lean minimum is over all later lengths.
    n = 18
    checked = 0
    earlier = None
    for k in range(3, 9):
        aps = [sum(1 << (a + t*d) for t in range(k))
               for d in range(1, n) for a in range(n - (k-1)*d)]
        r = [0]*(n+1)
        for mask in range(1 << n):
            m = mask.bit_length()
            if mask.bit_count() > r[m] and all(mask & ap != ap for ap in aps):
                r[m] = mask.bit_count()
        for m in range(1, n+1):
            r[m] = max(r[m], r[m-1])
        if earlier is not None:
            diff = [a-b for a, b in zip(r, earlier)]
            for L in range(1, n+1):
                floor = min(diff[L:])
                need(earlier[L] <= r[L]-floor <= 2*earlier[L], (k, L))
                for N in range(L, n+1):
                    need(earlier[N]+r[L] <= r[N]+2*earlier[L], (k, L, N))
                    if 2*L-1 <= n:
                        need(earlier[N]+r[L] <= r[N]+earlier[2*L-1], (k, L, N))
                    checked += 1
        earlier = r
    print("Passed", checked, "future transfers through 18 sites for five adjacent pairs.")
    # Every nonempty subset of three labels occurs as a possible mark set.
    schedules = 0
    for marks in product(range(1, 8), repeat=5):
        for i in range(5):
            if all(v.bit_count() >= 2 for v in marks[i:]):
                best = max(sum((v >> j) & 1 for v in marks) for j in range(3))
                need(3*best >= 10-i, (marks, i))
                schedules += 1
    print("Passed", schedules, "schedule and terminal-interval checks.")


def main():
    finite()
    with tempfile.TemporaryDirectory(dir=HERE) as td:
        env = dict(os.environ, LEAN_PATH=td, LEAN_SRC_PATH=td)

        def run(prog, *args):
            proc = subprocess.run([prog, PIN, *args], cwd=td, env=env, encoding="utf-8",
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            need(proc.returncode == 0, proc.stdout)
            return proc.stdout

        print(run("lean", "--version").strip())
        for module, folder in FILES.items():
            name = module + ".lean"
            raw = (folder / name).read_bytes().replace(b"\r\n", b"\n")
            need(not re.search(rb"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b", raw), name)
            (Path(td) / name).write_bytes(raw)
            run("lean", "-DwarningAsError=true", "-o", module + ".olean", name)
            print("Pass", name, hashlib.sha256(raw).hexdigest())
        names = [ns + "." + name for ns, targets in AUDIT.items() for name in targets.split()]
        src = "".join("import " + f + "\n" for f in FILES)
        src += "".join("#print axioms " + n + "\n" for n in names)
        (Path(td) / "Audit.lean").write_bytes(src.encode())
        logs = run("lean", "-DwarningAsError=true", "Audit.lean").splitlines()
        for n in names:
            lines = [v for v in logs if v.startswith("'" + n + "' ")]
            need(len(lines) == 1, (n, logs))
            row = lines[0]
            if not row.endswith("does not depend on any axioms"):
                need("depends on axioms: [" in row and row.endswith("]"), row)
                need(set(row.split("[")[-1][:-1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, row)
            print(row)
        run("leanchecker", *FILES)
        print("leanchecker passed all", len(FILES), "modules.")


if __name__ == "__main__":
    main()
