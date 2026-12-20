"""Check documented commands, paths and release citation instructions.

docs/ERGONOMICS.md tells a newcomer how to run the repository. A command that
is named there and does not exist is a broken instruction, and the cost of
finding that out is the reader's time. This test reads the document, takes
the commands and the file paths it names, and checks them against the
justfile and the tree.
"""

import hashlib
import json
import subprocess
import tempfile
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


class RepositoryMapTests(unittest.TestCase):
    def test_staged_counts_and_duplicate_hashes(self):
        if __package__:
            from . import repo_map
        else:
            import repo_map
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            payload = b"x" * 1024
            for name in ["README.md", "folder with spaces/copy", "third"]:
                path = root / name
                path.parent.mkdir(exist_ok=True)
                path.write_bytes(payload)
            (root / "short").write_bytes(payload[:-1])
            (root / "small").write_bytes(payload[:-1])
            (root / "docs").mkdir()
            (root / repo_map.SELF).write_bytes(payload)
            subprocess.run(["git", "add", "-f", "."], cwd=root, check=True)
            (root / "third").unlink()
            (root / "README.md").write_bytes(b"edited")
            (root / "new").write_bytes(payload)
            files = repo_map.staged_files(root)
            self.assertNotIn("new", files)
            self.assertEqual(files["README.md"][1], 1024)
            rows = {r["name"]: r for r in repo_map.entries(files)}
            self.assertEqual((rows["docs"]["files"], rows["docs"]["bytes"]), (1, 0))
            groups, size = repo_map.duplicate_groups(root, files)
            self.assertEqual(size, 2048)
            self.assertEqual(groups, [{"paths": ["README.md", "folder with spaces/copy", "third"],
                                       "digest": hashlib.sha256(payload).hexdigest()}])
            self.assertEqual(repo_map.duplicate_groups(root, files, limit=0), ([], size))

    def test_dotfiles_require_a_classification(self):
        if __package__:
            from . import repo_map
        else:
            import repo_map
        self.assertEqual(repo_map.classify(".zenodo.json")[0], "config")
        self.assertIsNone(repo_map.classify(".new-unclassified-directory"))


class CitationInstructionsTests(unittest.TestCase):
    def test_shared_zenodo_metadata_is_not_a_frozen_edition(self):
        # This template is reused by both Atlas releases and study-specific tags.
        # A version string in the title once mislabelled unrelated deposits.
        data = json.loads((ROOT / ".zenodo.json").read_text(encoding="utf-8"))
        self.assertFalse({"version", "publication_date", "doi"} & data.keys())
        for key in ("title", "description", "notes"):
            with self.subTest(field=key):
                text = data[key]
                self.assertTrue(text.strip())
                self.assertNotRegex(text, r"(?i)\b(?:v?\d+\.\d+\.\d+|edition\s+\d+)\b")
                self.assertNotRegex(text, r"(?i)\b[\d,]+\s+(?:Lean\s+)?(?:source\s+)?files\b")
                self.assertNotRegex(text, r"(?i)\ball formal theorems are independently checked\b")

    def test_atlas_citation_points_to_the_collection(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("https://doi.org/10.5281/zenodo.25240523", readme)
        self.assertNotRegex(readme, r"(?i)\bno (?:monorepo-level )?DOI (?:yet|has been minted)\b")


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
