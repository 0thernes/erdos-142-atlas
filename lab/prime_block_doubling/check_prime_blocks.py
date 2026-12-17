"""Independent small exact tests, followed by a clean Lean 4.35.0 replay."""
from pathlib import Path
from itertools import combinations, combinations_with_replacement
import hashlib
import math
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
DEPENDENCY = HERE.parent / "uniform_variation/UniformVariation.lean"
if not DEPENDENCY.exists():
    DEPENDENCY = HERE / "UniformVariation.lean"
DEP_HASH = "b6507b7c141dbbf2664223c30369e2c9c57bb032890fc2819d57eeb40b472b89"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def exact(k, n):
    forbidden = [sum(1 << (a+i*d) for i in range(k))
                 for d in range(1, n+1) for a in range(n-(k-1)*d)]
    for size in range(n, -1, -1):
        for xs in combinations(range(n), size):
            mask = sum(1 << x for x in xs)
            if all(mask & ap != ap for ap in forbidden):
                return size
    raise RuntimeError("Missing empty set")


def examples():
    primes = [p for p in range(2, 257)
              if all(p % d for d in range(2, math.isqrt(p)+1))]
    witnesses = {}
    for triple in combinations_with_replacement(primes, 3):
        witnesses.setdefault(sum(triple), triple)
    for k in range(9, 257):
        p, q, t = witnesses[k-3+k%2]
        require(p+q+t+2-k%2 == k-1 and (p-1)+(q-1)+(t-1-k%2) == k-6, k)
    for k in range(6, 19):
        for n in range(1, 11):
            r, t = exact(k, n), exact(k, 2*n)
            require(t >= r > 0 and r*r <= t*(t-r), (k, n, "golden"))
            require(k < 7 or 5*r <= 3*t, (k, n, "seven"))
            require(k < 8 or 12*r <= 7*t, (k, n, "eight"))
            require(k < 9 or 2*(k-6)*r <= (k-5)*t, (k, n, "three"))
            for p in primes:
                if p > k:
                    break
                c = p-1-int(p == k)
                require(2*c*r <= (c+1)*t, (k, n, p))
    require(exact(6, 3) == 3 and exact(6, 6) == 5, "ceiling witness")
    print("130 exact interval pairs and 248 prime representations checked.", flush=True)


def replay():
    dependency = DEPENDENCY.read_bytes()
    require(hashlib.sha256(dependency).hexdigest() == DEP_HASH, "UniformVariation hash")
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, LEAN_PATH=d, LEAN_NUM_THREADS="1",
                   ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0")
        def run(*cmd):
            p = subprocess.run(cmd, cwd=d, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            if p.returncode:
                raise RuntimeError(p.stdout)
            return p.stdout
        version = run("lean", "--version").strip()
        print(version, flush=True)
        require("version 4.35.0," in version, "toolchain version")
        for name, raw in [("UniformVariation", dependency),
                          ("PrimeBlocks", (HERE/"PrimeBlocks.lean").read_bytes())]:
            (Path(d)/(name+".lean")).write_bytes(raw)
            report = run("lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", name+".lean")
            require("sorryAx" not in report, name)
            if name == "PrimeBlocks":
                for thm in ("join", "golden", "amplify", "onePrime", "threePrimes", "uniform", "seven", "eight"):
                    line = f"'PrimeBlocks.{thm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    require(line in report.splitlines(), report)
                    print(line)
            run("leanchecker", name)
            print("Kernel replay passed for", name, flush=True)


if __name__ == "__main__":
    examples()
    replay()
