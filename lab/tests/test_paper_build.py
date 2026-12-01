"""A failed build or partial preview must not replace the published edition."""
import importlib.util
import os
import shutil
import subprocess
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[2] / "papers/suite/build.py"
SPEC = importlib.util.spec_from_file_location("paper_suite_build", SCRIPT)
build = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(build)


class ProofTypesettingTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("pandoc"), "requires the paper typesetter Pandoc")
    def test_proof_preserves_natbib_citations_and_a_single_qed(self):
        source = r"*Proof.* By [@rankin1961; @obryant2011], the claim follows. $\square$"
        result = subprocess.run(
            ["pandoc", "--from", "markdown", "--to", "latex", "--natbib", "--lua-filter",
             str(SCRIPT.parent / "common/amsthm.lua")], input=source, text=True,
            capture_output=True, check=True,
        ).stdout
        self.assertIn(r"\begin{proof}", result)
        self.assertRegex(result, r"\\citep\{rankin1961,\s*obryant2011\}")
        self.assertIn(r"\end{proof}", result)
        self.assertNotIn(r"\square", result)


class EditionBuildTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.suite = self.root / "papers/suite"
        for subfolder in ("figures", "generated"):
            (self.suite / subfolder).mkdir(parents=True)
        self.first = Path(build.PAPERS["p1"][0] + ".md")
        for relative in build.products(self.suite):
            path = self.suite / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"published")

    def invoke(self, volumes, worker):
        with patch.object(build, "ROOT", self.root), patch.object(build, "SOURCE_SUITE", self.suite), \
                patch.object(build.sys, "argv", ["build.py", *volumes]), \
                patch.dict(os.environ, {"E142_STAGED_SUITE": ""}), patch.object(build, "run", worker):
            build.main()

    def test_preview_isolated_and_failed_render_preserves_publication(self):
        def edit_stage(command, env):
            (Path(env["E142_STAGED_SUITE"]) / self.first).write_bytes(b"new text")

        self.invoke(["p1"], edit_stage)
        preview, = (self.root / ".tmp").glob("paper-preview-*/suite")
        self.assertEqual((preview / self.first).read_bytes(), b"new text")
        self.assertEqual((self.suite / self.first).read_bytes(), b"published")

        def fail_after_render(command, env):
            edit_stage(command, env)
            raise ValueError("simulated PDF failure")

        with self.assertRaisesRegex(ValueError, "PDF failure"):
            self.invoke([], fail_after_render)
        self.assertEqual((self.suite / self.first).read_bytes(), b"published")

    def test_preview_regenerates_coverage_from_tsv_in_private_stage(self):
        canonical = self.suite / "generated/lean_coverage.md"
        canonical.write_text("old paper table", encoding="utf-8")
        coverage = self.root / "grok-dossier/lean-coverage"
        coverage.mkdir(parents=True)
        generator = coverage / "lean_coverage.py"
        shutil.copyfile(SCRIPT.parents[2] / "grok-dossier/lean-coverage/lean_coverage.py", generator)
        (coverage / "coverage.tsv").write_text(
            "id\tstatement\tstatus\tlean\tnote\tsince\n"
            "B3.22U\tbound 23/55\tpartial\t-\tcomputed\tv0.5.0\n", encoding="utf-8")
        dossier = coverage / "COVERAGE.md"
        dossier.write_text("old dossier", encoding="utf-8")

        def preview_worker(command, env):
            stage = Path(env["E142_STAGED_SUITE"])

            def run_generator(step):
                if Path(step[1]) == generator:
                    subprocess.run(step, check=True, capture_output=True)

            with patch.object(build, "SUITE", stage), patch.object(build, "run", run_generator), \
                    patch.object(build, "build", return_value=1), patch.object(build, "record_pages"):
                build.render_volumes(["p2"])

        self.invoke(["p2"], preview_worker)
        preview, = (self.root / ".tmp").glob("paper-preview-*/suite/generated/lean_coverage.md")
        self.assertIn("| B3.22U | bound 23/55 |", preview.read_text(encoding="utf-8"))
        self.assertEqual(canonical.read_text(encoding="utf-8"), "old paper table")
        self.assertEqual(dossier.read_text(encoding="utf-8"), "old dossier")

    def test_failed_second_install_restores_first_and_preserves_concurrent_changes(self):
        stage = self.root / "staged"
        shutil.copytree(self.suite, stage)
        original = {p: build.fingerprint(self.suite / p) for p in build.products(self.suite)}
        first, second = sorted(original)[:2]
        for relative in (first, second):
            (stage / relative).write_bytes(b"new")
        replace = Path.replace

        def fail_second(source, target):
            if source == stage / second:
                raise OSError("simulated write failure")
            return replace(source, target)

        with patch.object(Path, "replace", fail_second), self.assertRaises(OSError):
            build.install(stage, self.suite, original, self.root / "backup")
        self.assertEqual((self.suite / first).read_bytes(), b"published")
        self.assertEqual((self.suite / second).read_bytes(), b"published")
        (stage / first).write_bytes(b"new")
        (self.suite / second).write_bytes(b"parallel edit")
        with self.assertRaisesRegex(RuntimeError, "changed during rendering"):
            build.install(stage, self.suite, original, self.root / "retry")
        self.assertEqual((self.suite / first).read_bytes(), b"published")
        self.assertEqual((self.suite / second).read_bytes(), b"parallel edit")
