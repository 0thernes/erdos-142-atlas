"""Check the center-weighted 15-site upper certificate and modular lower moments."""

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "astra_sa_blocks"))
from check import model, require


def check_upper():
    raw = (HERE / "center.json").read_bytes()
    record = json.loads(raw)
    n = record["n"]
    z = record["direction"]
    require(n == 15 and z == [17] + [-2] * 7 + [-3] + [-2] * 7, "unexpected cut")
    variables, rows = model(n)
    coefficients = {}
    for v in variables:
        i = v[0] + 1
        if len(v) == 1:
            coefficients[v] = -2 * z[0] * z[i] - z[i] ** 2
        else:
            coefficients[v] = -2 * z[i] * z[v[1] + 1]
    rows["center"] = (coefficients, z[0] ** 2)

    denominator = record["denominator"]
    require(type(denominator) is int and denominator > 0, "invalid denominator")
    totals = Counter()
    right = 0
    seen = set()
    for name, weight in record["terms"]:
        require(name not in seen and type(weight) is int and weight > 0, "invalid term")
        seen.add(name)
        row, rhs = rows[name]
        right += weight * rhs
        for variable, coefficient in row.items():
            totals[variable] += weight * coefficient
    require("center" in seen, "missing PSD cut")
    for v in variables:
        require(totals[v] == (denominator if len(v) == 1 else 0), "dual column mismatch")
    upper = Fraction(right, denominator)
    require(upper == Fraction(record["upper"]) == Fraction(433, 51), "upper bound mismatch")
    return upper, len(seen), hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()


def check_modular_point(n):
    max_step = (n - 1) // 2
    q = max_step + 1 if max_step % 2 == 0 else max_step + 2
    # Common denominator 4q. Between different labels store u/2.
    denom = 4 * q
    singleton = 2 * (q + 1)
    variables, rows = model(n)
    values = {}
    for v in variables:
        same = len(v) == 1 or (v[0] - v[1]) % q == 0
        values[v] = singleton if same else singleton // 2
    for row, rhs in rows.values():
        require(sum(values[v] * coefficient for v, coefficient in row.items()) <= denom * rhs,
                f"failed modular linear constraint at {n}")
    # Y - x x^T on the q distinct labels has diagonal u-u^2 and off-diagonal u/2-u^2.
    # Check the stated projection identity by its two entries, including diagonal.
    u = Fraction(singleton, denom)
    require(u - u*u == (u/2) * (1 - Fraction(1, q)), "diagonal of Schur complement")
    require(u/2 - u*u == -u/(2*q), "off-diagonal of Schur complement")
    return n * u


if __name__ == "__main__":
    upper, num, digest = check_upper()
    examples = {n: check_modular_point(n) for n in range(15, 33)}
    require(examples[15] == Fraction(25, 3), "15-site lower bound")
    print(f"N=15: {examples[15]} <= G(15) <= {upper}; exact interval width {upper - examples[15]}")
    print(f"{num} positive terms; SHA-256 of LF certificate {digest}")
    print("Modular lower construction checked at every N=15..32.")
