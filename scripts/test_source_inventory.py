"""Exercise immutable source, working-tree scope, and parser diagnostics."""
import lzma
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from audit_inventory import committed_files, inspect_bytes, working_files


class SourceInventoryTests(unittest.TestCase):
    def test_snapshot_retains_committed_bytes_and_paths(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            isolated = {k: v for k, v in os.environ.items() if not k.upper().startswith("GIT_")}
            isolated.update(GIT_DIR=str(root / ".git"), GIT_WORK_TREE=str(root))
            with patch.dict(os.environ, isolated, clear=True):
                def git(*args):
                    return subprocess.run(["git", *args], cwd=root, check=True, capture_output=True)

                git("init", "-q")
                name = "Erdős √.cpp"
                (root / name).write_bytes(b"int x;\n")
                (root / "alias.cpp").write_bytes(b"int x;\n")
                (root / ".gitignore").write_bytes(b"ignored/\n")
                (root / "removed.rs").write_bytes(b"fn main() {}\n")
                git("add", "--", name, "alias.cpp", ".gitignore", "removed.rs")
                git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "-c", "commit.gpgsign=false", "commit", "-qm", "source snapshot")
                (root / name).write_bytes(b"int y;\n")
                (root / "removed.rs").unlink()
                (root / "visible.py").write_bytes(b"pass\n")
                (root / "ignored").mkdir()
                (root / "ignored" / "scratch.py").write_bytes(b"oops")
                original = {n: data for n, data, _, _ in committed_files(root, "HEAD")}
                working = {n: (data, tracked, flags) for n, data, tracked, flags in working_files(root)}
                self.assertEqual(original[name], b"int x;\n")
                self.assertEqual(original["alias.cpp"], original[name])
                self.assertEqual(working[name], (b"int y;\n", True, ["modified"]))
                self.assertIn("missing", working["removed.rs"][2])
                self.assertIsNone(working["removed.rs"][0])
                self.assertEqual(working["visible.py"], (b"pass\n", False, []))
                self.assertEqual(set(working) - set(original), {"visible.py"})
                with self.assertRaises(subprocess.CalledProcessError):
                    list(committed_files(root, "no-such-audit-revision"))

    def test_compilation_and_tokenization_are_distinct_from_execution(self):
        text, method, error, count = inspect_bytes("example.py", b"raise Exception('offline')\n")
        self.assertIn("raise", text)
        self.assertEqual(method, "Python compile+tokenize")
        self.assertEqual(error, "")
        self.assertGreater(count, 4)
        self.assertIn("SyntaxError", inspect_bytes("invalid.py", b"def (:\n")[2])

    def test_native_text_archive_failures_and_json_line_numbers(self):
        self.assertEqual(inspect_bytes("solver.cpp", b"int i;\n")[1:3], ("text", ""))
        self.assertEqual(inspect_bytes("plot.pdf", b"%PDF-1.7")[1], "binary")
        for name, raw in (("empty.json", b""), ("bad.zip", b"abcd"), ("archive.txt", b"x\0y"),
                          ("invalid.json", b"[NaN]"), ("bad.md", bytes([255]))):
            with self.subTest(name=name):
                self.assertTrue(inspect_bytes(name, raw)[2])
        self.assertIn("line 2", inspect_bytes("log.jsonl", b"{}\n{\n")[2])

    def test_xz_certificate_and_member_boundaries(self):
        certificate = Path(__file__).resolve().parents[1] / "lab/cutoff22-future/cutoff22.ap4.xz"
        self.assertEqual(inspect_bytes(certificate.name, certificate.read_bytes()),
                         ("", "XZ stream integrity", "", 0))

        # Highly compressible payload exercises repeated bounded output reads.
        stream = lzma.compress(b"checkpoint\n" * 100_000, check=lzma.CHECK_CRC64)
        second = lzma.compress(b"", check=lzma.CHECK_CRC32)
        damaged = bytearray(stream)
        damaged[len(stream) // 2] ^= 0x80
        for raw in (stream, second, stream + second, stream + bytes(8) + second + bytes(4)):
            with self.subTest(valid_size=len(raw)):
                self.assertEqual(inspect_bytes("certificate.xz", raw), ("", "XZ stream integrity", "", 0))
        for raw in (b"", stream[:-1], bytes(damaged), stream + b"garbage", stream + bytes(3),
                    bytes(4) + stream, stream + bytes(4) + second[:-1], stream + second + b"bad"):
            with self.subTest(invalid_size=len(raw)):
                _, method, diagnostic, _ = inspect_bytes("certificate.xz", raw)
                self.assertEqual(method, "XZ stream integrity")
                self.assertTrue(diagnostic)
