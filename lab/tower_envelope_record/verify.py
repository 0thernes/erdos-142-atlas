"""Replay from the pinned 9-step record witness and verify every band of Certificate.lean."""
from fractions import Fraction as F
from pathlib import Path
import sys

from check import N, COUNT, require, corner_bounds, read_witness, show_constant, log_bounds
from mass import scan, REF
from dual import build

ROOT = Path(__file__).resolve().parent
DEN = 10**11
LO = 58050965917
HI = 58050965990
POKULEVSKII_CEILING = 58050965873


def validate(rows):
    require(len(rows) == 514 and REF * DEN == 58050965000, "parameters")
    require(LO > POKULEVSKII_CEILING, "must strictly beat Pokulevskii operator ceiling")
    last = 0
    left, right = [], []
    for row in rows:
        i, j, m, M, r, s, u, v, x, y, z = row
        require(i == last and i < j <= N and 0 < m <= M and r <= s, "bad box")
        require(1000 * m + min(u, v) > 0, "nonpositive test")
        require(60000 * z <= 1000 * m + v and 1000 * M + v <= 11 * 10**12, "depth three")
        last = j
        left.append(10**8 * (r + x) - 917000 * M - LO * u)
        right.append(990000 * m + HI * v - 10**8 * (s + y))
    require(last == N and min(left) > 0 and min(right) > 0, "certificate failed")
    print("bands", len(rows), "scaled minimum slacks", min(left), min(right))
    _, upper = log_bounds(F(DEN, LO))
    lower2, _ = log_bounds(F(2))
    require(8 * upper < F("2.50536707478")**2 * lower2, "base two")
    require(8 * upper < F("2.08585491075")**2, "natural")
    show_constant(F(LO, DEN))
    show_constant(F(HI, DEN))


def render(rows):
    lines = ["  ⟨" + ", ".join(map(str, row)) + "⟩" for row in rows]
    return "def bands : List Band := [\n" + ",\n".join(lines) + "\n]\n"


def main(path):
    corner_bounds()
    w = read_witness(path)
    cols = list(scan(w))
    print("witness and exact masses", COUNT)
    _, _, rows = build(w, cols)
    validate(rows)
    source = (ROOT / "Certificate.lean").read_text(encoding="utf8")
    require(source.count("def bands :") == 1 and render(rows) in source, "Lean input drift")
    print("PASS all 514 bands match Certificate.lean (strictly beats Pokulevskii ceiling by +{}*10^-11)".format(LO - POKULEVSKII_CEILING))


if __name__ == "__main__":
    main(Path(sys.argv[1] if len(sys.argv) > 1 else "record_witness.bin"))
