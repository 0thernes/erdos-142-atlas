# SPDX-License-Identifier: Apache-2.0
"""Run the parallel team's pinned checker on both five-stage witnesses."""
import hashlib
import importlib.util
import lzma
from pathlib import Path
import sys

import enclose


def replay(script):
    raw = script.read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != "7d14de97dd2e57f5c09b6c01764e9c51407181dfeddb56e813a9f0495968eef3":
        raise ValueError("Use independent.py from Atlas commit 43d018d")
    spec = importlib.util.spec_from_file_location("team_quadratic", script)
    team = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(team)
    for name, rate, den, sign in (("profile", 5603029833, 10**10, 1),
                                  ("upper", 560302983399, 10**12, -1)):
        path = Path(__file__).with_name(name+".txt.xz")
        with lzma.open(path, "rt", encoding="ascii") as f:
            b = [int(x) for x in f]
        n = (len(b)-2)//3
        if n <= 0 or len(b) != 3*n+2 or team.D != enclose.DEN:
            raise ValueError("unexpected profile layout")
        team.Q, team.R, team.Z = n, den, enclose.SCALE
        team.N, team.H = 3*n, 4*n
        team.E, team.A = 2*team.H*team.D**2, n*team.D
        traces = []
        for i in range(3*n):
            j = i + int(i >= n)
            traces.extend(b[j:j+2])
        team.verify(traces, enclose.CUTS, rate, sign)
        print("PASS", name, rate, den)


if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1]/"behrend_4c"/"independent.py"
    replay(Path(sys.argv[1]) if len(sys.argv) > 1 else default)
