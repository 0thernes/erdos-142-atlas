"""The secret scanner in both auditors must match real credentials, not labels.

A24 in the Build Standard asks for "no secrets, build output or huge files
committed". The scanner that answers it lived in two files,
``scripts/Audit-Repo.ps1`` and ``scripts/audit-repo.sh``, which held
byte-identical patterns. Every prefixed alternative except the AWS key one
required no left boundary, so the pattern matched ordinary research labels
whose name merely ended in ``sk-``. The label
``bitmask-code-banned-1ull-2b-a-popcount-banned`` in the Opus lane's D2GS map
is such a case: it made A24 fail on every run, which FINDINGS.tsv row MC30
recorded and left open.

These tests pin the boundary rule, pin that the two scanners cannot drift, and
pin that real credentials are still detected.
"""

import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
POWERSHELL = ROOT / "scripts" / "Audit-Repo.ps1"
BASH = ROOT / "scripts" / "audit-repo.sh"

# The AWS key rule, with its boundaries, and every prefixed alternative.
PATTERN = re.compile(
    r"(^|[^A-Za-z0-9_])AKIA[0-9A-Z]{16}($|[^A-Za-z0-9_])"
    r"|-----BEGIN [A-Z ]*PRIVATE KEY-----"
    r"|(^|[^A-Za-z0-9_])ghp_[A-Za-z0-9]{36}"
    r"|(^|[^A-Za-z0-9_])github_pat_[A-Za-z0-9_]{40,}"
    r"|(^|[^A-Za-z0-9_])sk-[A-Za-z0-9_-]{32,}"
    r"|(^|[^A-Za-z0-9_])xox[baprs]-[A-Za-z0-9-]{10,}"
)


def scanner_pattern(text: str) -> str:
    """Return the scanner pattern embedded in an auditor source file."""
    marker = "AKIA[0-9A-Z]{16}"
    start = text.index(marker)
    open_quote = text.rindex("'", 0, start)
    close_quote = text.index("'", start)
    return text[open_quote + 1:close_quote]


class SecretScanPatternTests(unittest.TestCase):
    def test_both_auditors_use_the_same_pattern(self):
        ps = scanner_pattern(POWERSHELL.read_text(encoding="utf-8"))
        sh = scanner_pattern(BASH.read_text(encoding="utf-8"))
        self.assertEqual(ps, sh, "the two auditors drifted apart")

    def test_both_auditors_use_the_pinned_pattern(self):
        for path in (POWERSHELL, BASH):
            with self.subTest(path=path.name):
                self.assertEqual(
                    scanner_pattern(path.read_text(encoding="utf-8")), PATTERN.pattern
                )

    def test_research_labels_are_not_secrets(self):
        # The label that broke A24. The ``sk-`` sits inside a longer word, so
        # the left boundary rule has to reject it.
        for label in (
            "bitmask-code-banned-1ull-2b-a-popcount-banned",
            "Grok verdict W: bitmask-code-banned-1ull-2b-a-popcount-banned",
            "task-skip-0123456789abcdefghijklmnopqrstuv",
        ):
            with self.subTest(label=label):
                self.assertIsNone(PATTERN.search(label))

    def test_real_credentials_are_detected(self):
        # The credential shapes are assembled at run time. A literal of this
        # shape in the source tree would trip the very scanner under test,
        # which is the reason the auditors exclude their own files.
        for secret in (
            'key="' + "AKIA" + "IOSFODNN7EXAMPLE" + '"',
            "AKIA" + "IOSFODNN7EXAMPLE",
            "ghp" + "_" + "a" * 36,
            "github" + "_pat_" + "b" * 40,
            "sk" + "-" + "c" * 32,
            "xox" + "b-" + "1234567890" + "-abcdefghij",
            "-----BEGIN RSA " + "PRIVATE KEY-----",
        ):
            with self.subTest(secret=secret[:24]):
                self.assertIsNotNone(PATTERN.search(secret))

    def test_credentials_at_the_start_of_a_line_are_detected(self):
        self.assertIsNotNone(PATTERN.search("sk" + "-" + "d" * 32))
        self.assertIsNotNone(PATTERN.search("ghp" + "_" + "e" * 36))


if __name__ == "__main__":
    unittest.main()