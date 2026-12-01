"""Negative controls for the portable Sherali–Adams replay."""
import copy
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import cert2sexp
import check_grok_cert as check


class CertificateControls(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.folder = Path(self.temp.name)
        self.cert = check.LAB / "sa_r2/sa_round2_cert_grok_N17.json"
        self.saved = check.LAB / "results/G17.eshkol.txt"
        self.original = json.loads(self.cert.read_bytes())

    def test_bad_archive_fields(self):
        receipt = self.folder / "receipt.txt"
        row = self.saved.read_text()
        for old, new in (("rhs 82863234", "rhs 82863235"), ("slack 86", "slack 87"),
                         ("upper 2071583", "upper 2071584"), ("deg>3-nonzero 0", "deg>3-nonzero 1"),
                         ("match #f", "match #t"), ("per-site<1/2 #t", "per-site<1/2 #f")):
            with self.subTest(field=old):
                receipt.write_text(row.replace(old, new))
                with self.assertRaisesRegex(ValueError, "archived Eshkol"):
                    check.replay(17, "unused", self.cert, receipt)

    def test_malformed_result(self):
        row = self.saved.read_text().strip()
        for bad in ("", row[:-1], row+"\n"+row):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check.result(bad)

    def test_live_result_and_exit_status(self):
        good = self.saved.read_text().replace("recorded 0 match #f", "recorded 2071583/250000 match #t")
        for rc, row in ((1, good), (0, ""), (0, good.replace("match #t","match #f")),
                        (0, good.replace("slack 86","slack 87")), (0, good+"\n"+good)):
            with self.subTest(rc=rc, row=row):
                runs = [subprocess.CompletedProcess([], 0), subprocess.CompletedProcess([], rc, row, "")]
                with patch.object(check.subprocess, "run", side_effect=runs), self.assertRaises(ValueError):
                    check.replay(17, "test-runtime", self.cert, self.saved)

    def test_invalid_term(self):
        for weight in (-1, 0, 1.5, True):
            data = copy.deepcopy(self.original)
            data["terms"][0]["w"] = weight
            with self.subTest(weight=weight), self.assertRaises(ValueError):
                cert2sexp.convert(data, io.StringIO())

    def test_neon_checks_polynomial(self):
        for modify in ("weight", "invalid progression"):
            altered = copy.deepcopy(self.original)
            if modify == "weight":
                altered["terms"][0]["w"] = -1
            else:
                altered["terms"][0]["tag"][1] = [0, 1, 3]
            path = self.folder / "tampered.json"
            path.write_text(json.dumps(altered))
            with self.subTest(modify=modify), self.assertRaises(ValueError):
                check.replay(17, "unused", path, self.saved)

    @unittest.skipUnless(os.environ.get("ESHKOL_RUN"), "set ESHKOL_RUN for live degree-four control")
    def test_real_degree_four_column(self):
        script = (check.HERE / "verify_sa2.esk").read_text()
        marker = "  (define slack 0)"
        self.assertEqual(script.count(marker), 1)
        # Mask 15 is x0*x1*x2*x3. It leaves every valid low-degree column,
        # the right-hand side and the absorbed slack untouched.
        (self.folder / "verify_sa2.esk").write_text(script.replace(marker, "  (acc! 1 15 1)\n"+marker))
        sexp = self.folder / "input.sexp"
        with sexp.open("w") as stream:
            cert2sexp.convert(self.original, stream)
        result = subprocess.run([shutil.which(os.environ["ESHKOL_RUN"]), "-r", self.folder / "verify_sa2.esk"],
                                env={**os.environ, "SA2_CERT": str(sexp)}, cwd=self.folder,
                                text=True, stdout=subprocess.PIPE, check=True)
        row = check.result(result.stdout)
        self.assertEqual(row[4], 1)
        self.assertEqual((row[2], row[3], row[7], row[8]), (82863234, 86, True, True))
        current = subprocess.CompletedProcess([], 0, result.stdout, "")
        with patch.object(check.subprocess, "run", side_effect=[current, current]):
            with self.assertRaisesRegex(ValueError, "live Eshkol"):
                check.replay(17, "test-runtime", self.cert, self.saved)


if __name__ == "__main__":
    unittest.main()
