# SPDX-License-Identifier: Apache-2.0
"""Positive and negative controls for scripts/text_hygiene.py (standard library only)."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import text_hygiene as th  # noqa: E402


class MojibakeControls(unittest.TestCase):
    def test_double_decoded_utf8_is_caught(self):
        for good in ("Erdős", "é", "—", "≤", "β₃", "×", "Å", "Ã"):
            bad = good.encode("utf-8").decode("cp1252", errors="replace")
            if bad != good and len(bad) > 1 and "\ufffd" not in bad:
                self.assertTrue(th.MOJIBAKE.search(bad), (good, bad))

    def test_correct_text_is_clean(self):
        for text in ("Erdős #142 — r₃(N) ≤ N·2^{−C√log N}", "Ångström", "naïve café", "Â alone"):
            self.assertIsNone(th.MOJIBAKE.search(text), text)


class LinkControls(unittest.TestCase):
    tree = {"README.md", "docs/architecture.md", "lab/analysis.py", "papers/suite/README.md"}
    dirs = {"docs", "lab", "papers", "papers/suite"}

    def ok(self, rel, target):
        return th.link_target_ok(rel, target, self.tree, self.dirs)

    def test_existing_targets(self):
        self.assertTrue(self.ok("README.md", "docs/architecture.md"))
        self.assertTrue(self.ok("docs/architecture.md", "../lab/analysis.py#L3"))
        self.assertTrue(self.ok("README.md", "papers/suite/"))
        self.assertTrue(self.ok("README.md", "<docs/architecture.md>"))
        self.assertTrue(self.ok("README.md", "https://example.org/x"))
        self.assertTrue(self.ok("README.md", "#start-here"))

    def test_missing_targets(self):
        self.assertFalse(self.ok("README.md", "docs/missing.md"))
        self.assertFalse(self.ok("docs/architecture.md", "lab/analysis.py"))
        self.assertFalse(self.ok("README.md", "../outside.md"))

    def test_escaped_paths(self):
        tree = {"reports/Erdős 142 dossier.md"}
        self.assertTrue(th.link_target_ok("README.md", "reports/Erd%C5%91s%20142%20dossier.md", tree, {"reports"}))


class PathAndSecretControls(unittest.TestCase):
    def test_local_paths(self):
        for text in (r"C:\Users\someone\x.py", "C:/Users/someone/x", r"Z:\Tools\bin\x", "/home/alice/repo/"):
            self.assertTrue(th.LOCAL_PATH.search(text), text)
        for text in ("see docs/architecture.md", "/home/runner/work/x", "on Z: in the repo", r"\begin{x}"):
            self.assertIsNone(th.LOCAL_PATH.search(text), text)

    def test_secret_shapes_and_allowlist(self):
        fake = "ghp_" + "a" * 36
        self.assertTrue(th.SECRETS[1][1].search(fake))
        self.assertTrue(th.SECRET_ALLOW.search("AKIA<redacted>"))
        self.assertIsNone(th.SECRETS[0][1].search("AKIA<redacted>"))

    def test_email_allowlist(self):
        self.assertTrue(th.EMAIL_OK.search("test@example.invalid"))
        self.assertTrue(th.EMAIL_OK.search("noreply@anthropic.com"))
        self.assertIsNone(th.EMAIL_OK.search("person@university.edu"))


class RepositoryScan(unittest.TestCase):
    def test_scan_of_this_file_is_clean_for_encoding(self):
        hits = th.scan(["scripts/text_hygiene.py"], {"mojibake", "replacement-char", "not-utf8", "mixed-eol"})
        self.assertEqual(hits, [])


if __name__ == "__main__":
    unittest.main()
