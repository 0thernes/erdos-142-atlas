"""Fast regressions for the Lean input. Full witness reconstruction is separate."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import re
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve()
LAB = HERE.parent.parent if HERE.parent.name == "tests" else HERE.parent
TOWER = LAB / "tower_envelope"


def bands_test(case):
    # Only the isolated subprocess imports the package's short module names.
    import check as c
    import dual
    import verify

    source = Path("Certificate.lean").read_text(encoding="utf8")
    marker = "def bands : List Band := [\n"
    case.assertEqual(source.count(marker), 1)
    body = source.split(marker)[1].split("\n]\n", 1)[0]
    rows = []
    for line in body.splitlines():
        case.assertRegex(line, r"^  ⟨-?[0-9]+(?:, -?[0-9]+){10}⟩,?$")
        rows.append(tuple(map(int, re.findall(r"-?[0-9]+", line))))
    case.assertEqual(len(rows), 514)
    case.assertIn(verify.render(rows), source)
    verify.validate(rows)
    case.assertEqual((verify.LO, verify.HI, verify.DEN), (58050965794, 58050965873, 10**11))
    case.assertEqual(len(c.corner_bounds()), 5)
    cuts = sorted(set(range(0, 32769, 64)) | {21646, 21774})
    case.assertEqual(cuts, dual.partition(64))
    case.assertEqual([row[:2] for row in rows], list(zip(cuts, cuts[1:])))

    def integral(z):
        # Primitive of 1/2 + min(z, 1/4), continuous at the seam.
        return z*(1+z)/2 if z <= F(1,4) else 3*z/4-F(1,32)

    for i, j, *_, z in rows:
        corners = [c.endpoints(c.S0 + F(x, c.N), t)
                   for x in (i, j) for t in (c.T0, c.T1)]
        for a, b, e, d in corners:
            case.assertTrue(c.S0 <= a <= b <= c.S1 and c.S0 <= e <= d <= c.S1)
        A, B, E, D = zip(*corners)
        upper = ((integral(max(B))-integral(min(A)))/(6*c.a)
                 + (integral(max(D))-integral(min(E)))/(12*c.a))
        case.assertEqual(upper, dual.depth_three(i,j))
        case.assertEqual(ceil(10**9*upper), z, (i,j))

    for column, value, message in (
        (8, -10**12, "certificate failed"),   # lower image
        (9, 10**12, "certificate failed"),    # upper image
        (0, 1, "bad box"),                    # missing first grid cell
        (10, 10**12, "depth three"),
        (6, -10**16, "nonpositive test"),
    ):
        altered = list(rows)
        first = list(rows[0])
        first[column] = value
        altered[0] = tuple(first)
        with case.assertRaisesRegex(ValueError, message):
            verify.validate(altered)
    with case.assertRaisesRegex(ValueError, "parameters"):
        verify.validate(rows[:-1])
    print("PASS 514 rows and 6 rejected corruptions")


class TowerEnvelopeTests(unittest.TestCase):
    def run_check(self, mode, expected):
        result = subprocess.run([sys.executable, "-I", "-B", str(HERE), mode],
                                cwd=TOWER, capture_output=True, text=True, timeout=90)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(expected, result.stdout)

    def test_endpoints(self):
        self.run_check("--spots", "PASS 51 endpoint and child checks")

    def test_integer_certificate(self):
        self.run_check("--bands", "PASS 514 rows and 6 rejected corruptions")


if __name__ == "__main__":
    if sys.argv[1:] in (["--spots"], ["--bands"]):
        sys.path.insert(0, str(Path.cwd()))
        if sys.argv[1] == "--spots":
            import runpy
            runpy.run_path("test_check.py", run_name="__main__")
        else:
            bands_test(unittest.TestCase())
    else:
        unittest.main()
