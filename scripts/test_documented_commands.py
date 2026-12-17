"""Every command and file the orientation documents name must exist.

docs/ERGONOMICS.md tells a newcomer how to run the repository. A command that
is named there and does not exist is a broken instruction, and the cost of
finding that out is the reader's time. This test reads the document, takes
the commands and the file paths it names, and checks them against the
justfile and the tree.
"""

import pathlib
import re
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = [ROOT / "docs" / "ERGONOMICS.md", ROOT / "README.md"]
JUSTFILE = ROOT / "justfile"

RECIPE = re.compile(r"\bjust ([a-z][a-z0-9_-]*)")
SCRIPT = re.compile(r"\b((?:scripts|lab|site|papers|docs|seats|lean|grok-dossier|neon4-dossier|mcode-lab|erdos142-codex-computation|erdos142-opus-computation|research_notes|reports|white-paper|evals|data|repo-checklist)/[A-Za-z0-9_./-]+\.[A-Za-z0-9]+)")


def local_paths(text: str) -> list[str]:
    """A path inside an HTTP URL may belong to a different repository."""
    local = re.sub(r"""(?i)\bhttps?://[^\s<>"'`\[\]()]+""", " ", text)
    return SCRIPT.findall(local)


def recipes() -> set[str]:
    names = set()
    for line in JUSTFILE.read_text(encoding="utf-8").splitlines():
        match = re.match(r"^([a-z][a-z0-9_-]*):", line)
        if match:
            names.add(match.group(1))
    return names


class DocumentedCommandsTests(unittest.TestCase):
    def test_external_paths_do_not_mask_local_ones(self):
        text = ("[proof](https://github.com/author/project/blob/abc/lab/product/paper.pdf) "
                "and <http://example.org/site/remote.html>\n"
                "[local](docs/guide.md) and `lab/product/missing.py`")
        self.assertEqual(local_paths(text), ["docs/guide.md", "lab/product/missing.py"])

    def test_named_recipes_exist(self):
        known = recipes()
        self.assertTrue(known, "no recipes were read from the justfile")
        for doc in DOCS:
            if not doc.is_file():
                continue
            for name in RECIPE.findall(doc.read_text(encoding="utf-8")):
                with self.subTest(doc=doc.name, recipe=name):
                    self.assertIn(name, known)

    def test_named_files_exist(self):
        for doc in DOCS:
            if not doc.is_file():
                continue
            for rel in local_paths(doc.read_text(encoding="utf-8")):
                rel = rel.rstrip(".,;:)")
                # A path may name a directory entry or a file that a lane adds
                # later; only a path that looks absolute in the text is checked.
                with self.subTest(doc=doc.name, path=rel):
                    self.assertTrue((ROOT / rel).exists(), "%s names a missing path: %s" % (doc.name, rel))


if __name__ == "__main__":
    unittest.main()
