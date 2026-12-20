"""Rejection tests using the real review packet and dependency reports."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest

from check_statements import PACKET, STUDY, check_packet, names, validate


class StatementTests(unittest.TestCase):
    def test_packet(self):
        check_packet()
        with TemporaryDirectory() as d:
            temp = Path(d)
            for name in PACKET + ("RawCount.txt",):
                shutil.copyfile(STUDY / name, temp / name)
            for name in PACKET + ("RawCount.txt",):
                with self.subTest(name=name):
                    path = temp / name
                    original = path.read_bytes()
                    path.write_bytes(original + b"\n")
                    with self.assertRaises(ValueError):
                        check_packet(temp)
                    path.write_bytes(original)
            check_packet(temp)

    def test_dependency_boundary(self):
        # No axioms are needed to prove True. The separate Lean file supplies
        # the expected types even when every declaration name still matches.
        expected = names("AtlasStatements")
        self.assertEqual(len(expected), 16)
        reports = [f"'{n}' does not depend on any axioms" for n in expected]
        validate("\n".join(reports), expected)
        for bad in (reports[:-1], reports[::-1], reports + reports[:1],
                    reports[:-1] + [f"'{expected[-1]}' depends on axioms: [sorryAx]"]):
            with self.assertRaises(ValueError):
                validate("\n".join(bad), expected)


if __name__ == "__main__":
    unittest.main()
