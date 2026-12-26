"""Regression tests for an internally consistent edition that has drifted from its sources."""
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from unittest.mock import patch as patch_for_legacy_archive

from lxml import etree
from paper_snapshot import BASE_INPUTS, SOURCE_LIST, paper_snapshot

from verify_academic_pack import (
    FORMATS, STEM, check_all_chapters, check_distribution_files, check_edition, check_rendered_html,
    check_html_navigation, check_pdf_navigation,
    check_index_files, compare, table, zip_check,
)


class MathGlyphTests(unittest.TestCase):
    def test_canonical_overlay_preserves_math_identity(self):
        from build_white_paper import math_sign_counts
        expected=math_sign_counts("\u2262")
        self.assertEqual(expected,math_sign_counts("\u2261\u0338"))
        self.assertTrue(expected-math_sign_counts("\u2261"))
        self.assertTrue(expected-math_sign_counts("\u2261 \u0338"))
        self.assertTrue(expected-math_sign_counts("\u2260"))
        self.assertEqual(math_sign_counts("\u2262\u2262")["\u2262"],2)

    def test_html_entity_math_audit(self):
        from build_white_paper import ContentAudit
        audit=ContentAudit()
        audit.feed("<html><body><math><mo>&#x2262;</mo></math></body></html>")
        self.assertEqual(audit.signs["\u2262"],1)


class FormalizationMetadataTests(unittest.TestCase):
    """Compare the public trust disclosure to sources independently of the paper date."""

    def setUp(self):
        import yaml

        self.root = Path(__file__).resolve().parents[1]
        self.record = yaml.safe_load(self.text("formalization.yaml"))

    def text(self, name):
        return (self.root / name).read_text(encoding="utf-8")

    def local_file(self, name):
        path = self.root / name
        self.assertTrue(path.resolve().is_relative_to(self.root) and path.is_file(), name)

    def check_record(self, record):
        import re
        import tomllib
        from lean_source import keyword_view, mask_noncode

        self.assertEqual(record["version"], self.text("VERSION").strip())
        projects = {p["path"]: p for p in record["lean_projects"]}
        self.assertEqual(len(projects), len(record["lean_projects"]))
        main = projects["lean/"]
        lake = tomllib.loads(self.text("lean/lakefile.toml"))
        self.assertEqual(main["default_targets"], len(lake["defaultTargets"]))
        self.assertEqual(main["lean_lib_targets"], len(lake["lean_lib"]))
        for path, project in projects.items():
            self.assertEqual(project["toolchain"], self.text(path + "lean-toolchain").strip(), path)
            for key in ("challenge_file", "solution_file", "comparator_config", "statement_fidelity_file"):
                if key in project:
                    self.local_file(project[key])
            for key in ("axiom_audit_files", "negative_tamper_files"):
                for name in project.get(key, []):
                    self.local_file(name)
        for name in record["standalone_controls"]:
            self.local_file(name)
        audits = sorted(p.relative_to(self.root).as_posix()
                        for p in (self.root / "lean").glob("Verify*Axioms.lean"))
        self.assertTrue(audits)
        self.assertEqual(sorted(main["axiom_audit_files"]), audits)
        directives = sum(len(re.findall(r"^\s*#print\s+axioms\b",
                                        keyword_view(mask_noncode(self.text(name))), flags=re.M))
                         for name in audits)
        metrics = record["corpus_metrics"]
        self.assertEqual(metrics["root_print_axioms_directives"], directives)
        for key in ("index", "sources", "allowlist", "fence_audit_script",
                    "statement_fidelity_table", "algorithms_reference", "coverage_table"):
            self.local_file(metrics[key])
        examples = record["evidence_examples"]
        self.assertEqual([row["status"] for row in examples], ["proof-checked", "computer-assisted"])
        for row in examples:
            for key in ("source", "latex", "pdf"):
                self.local_file(row[key])
            self.assertIn(r"\begin{document}", self.text(row["latex"]))
            with (self.root / row["pdf"]).open("rb") as paper:
                self.assertEqual(paper.read(5), b"%PDF-")
        self.local_file(examples[1]["instructions"])
        strict = examples[0]
        self.local_file(strict["competitor_statement"])
        self.local_file(strict["replay"])
        receipt = self.text(strict["receipt"])
        for theorem in (strict["theorem"], "all_finite_competitors"):
            self.assertIn(f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]", receipt)
        # The receipt pins source bytes. It cannot replace a clean Lean replay.
        rows = re.findall(r"^(\w+\.lean) ([0-9a-f]{64})$", receipt, re.M)
        folder = (self.root / strict["source"]).parent
        self.assertTrue(rows)
        self.assertEqual(sorted(name for name, digest in rows), sorted(p.name for p in folder.glob("*.lean")))
        for name, digest in rows:
            raw = (folder / name).read_bytes().replace(b"\r\n", b"\n")
            self.assertEqual(hashlib.sha256(raw).hexdigest(), digest, name)

    def test_manifest_matches_sources(self):
        self.check_record(self.record)

    def test_stale_manifest_fails(self):
        from copy import deepcopy

        for field in ("version", "lean_lib_targets", "control", "audit", "directives", "paper", "theorem"):
            with self.subTest(field=field):
                data = deepcopy(self.record)
                main = next(p for p in data["lean_projects"] if p["path"] == "lean/")
                if field == "version":
                    data["version"] = "0.0.0"
                elif field == "lean_lib_targets":
                    main["lean_lib_targets"] -= 1
                elif field == "control":
                    data["standalone_controls"][0] = "missing/Tamper.lean"
                elif field == "audit":
                    main["axiom_audit_files"].pop()
                elif field == "directives":
                    data["corpus_metrics"]["root_print_axioms_directives"] -= 1
                elif field == "paper":
                    data["evidence_examples"][1]["pdf"] = "VERSION"
                else:
                    data["evidence_examples"][0]["theorem"] = "Missing.target"
                with self.assertRaises(AssertionError):
                    self.check_record(data)


class CutoffComparisonTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(__file__).resolve().parents[1]
        self.frontier = (self.root / "papers/suite/FRONTIER-ADDENDUM.md").read_text(encoding="utf-8")

    def test_published_cutoffs_match_the_register_and_abstract(self):
        from build_white_paper import cutoff_totals, read_registers

        # The period-89 computation supplied the sixth new six-term entry in December.
        _, bounds = read_registers(self.root)
        row, = [b for b in bounds if b["id"] == "DF17B1"]
        self.assertIn("beta_6(11)", row["object"])
        self.assertTrue(row["bound"].startswith("58/89 exact."))
        limits, count = cutoff_totals(self.frontier)
        self.assertEqual((limits, count), ([84, 34, 24, 11], 118))
        abstract = (self.root / "docs/research/ATLAS_ABSTRACT.md").read_text(encoding="utf-8")
        self.assertIn("$D=" + ",".join(map(str, limits)) + "$", abstract)
        self.assertIn(f"**{count} additional exact entries**", abstract)
        self.assertIn(f"={count}$ additional exact", self.frontier)
        self.assertIn(f"**{count} exact entries**", (self.root / "ATLAS.md").read_text(encoding="utf-8"))

    def test_reject_stale_or_duplicate_frontier_rows(self):
        from build_white_paper import cutoff_totals

        row = "| 6 | 5 | 11 | 6 |"
        for bad in ("| 6 | 4 | 11 | 7 |", "| 6 | 5 | 10 | 6 |", "", row + "\n" + row):
            with self.subTest(replacement=bad), self.assertRaises(ValueError):
                cutoff_totals(self.frontier.replace(row, bad, 1))


class EvidenceScopeTests(unittest.TestCase):
    """Check the scope of register claims against signatures, separately from Lean replay."""

    @classmethod
    def setUpClass(cls):
        from build_white_paper import read_registers
        from lean_source import mask_noncode

        root = Path(__file__).resolve().parents[1]
        cls.findings, cls.bounds = read_registers(root)

        def lean(path):
            return " ".join(mask_noncode((root / path).read_text(encoding="utf-8")).split())

        cls.cap = lean("lab/capset_world_record/CapSetTransfer.lean")
        cls.folder = root / "lab/ag3q_farkas_records"
        cls.ag = lean("lab/ag3q_farkas_records/FiniteFieldBridge.lean")
        cls.order19 = lean("lab/ag3q_farkas_records/Order19.lean")
        cls.dp = json.loads((root / "lab/ag3q_farkas_records/dp_cert_q19_b733.json").read_bytes())

    def entry(self, rows, key):
        matches = [row for row in rows if row["id"] == key]
        self.assertEqual(len(matches), 1, key)
        return matches[0]

    def test_cyclic_gap_scope_and_values(self):
        from fractions import Fraction
        from lean_source import mask_noncode
        import re
        root = Path(__file__).resolve().parents[1]
        for p, capacity in [(23, 6), (29, 8)]:
            row = self.entry(self.bounds, f"A16C{p}")
            text = (root / "lab/angle16_kernel" / f"Gap{p}.lean").read_text("utf8")
            gap = re.search(r"theorem gap\s*:\s*Angle16\.Gap (\d+) (\d+) (\d+) (\d+) (\d+) :=",
                            mask_noncode(text))
            self.assertIsNotNone(gap)
            prime, n, q, d, v = map(int, gap.groups())
            self.assertEqual(prime, p)
            self.assertLess(capacity, Fraction(n, q))
            self.assertLess(Fraction(n, q), Fraction(v, d))
            self.assertLess(Fraction(v, d), capacity+1)
            self.assertIn(f"{capacity} ≤ L3+ ≤ {n}/{q} < {v}/{d} ≤ L2+ ≤ L2 < {capacity+1}", row["bound"])
            self.assertEqual(row["label"], "proof-checked")
        for code, status, label in [("A16F2", "fixed", "proof-checked"),
                                    ("A16F4", "refuted", "proof-checked"),
                                    ("A16F5", "open", "computer-assisted")]:
            row = self.entry(self.findings, code)
            self.assertEqual((row["status"], row["label"]), (status, label))
        self.assertIn("floor(L_2", self.entry(self.bounds, "NW18B5")["bound"])

    def check_cap(self, row, finding):
        from fractions import Fraction
        import re

        theorem = re.search(
            r"\btheorem capset_world_record_1d_end_to_end \(\w+ : LuRecursiveCapSetStep\) : "
            r"CapGrowthAtLeast (\d+) (\d+) :=", self.cap)
        self.assertIsNotNone(theorem)
        self.assertIn("def LuRecursiveCapSetStep : Prop := ∀ rc : RoundCert, "
                      "(rc = round0 ∨ rc = round1 ∨ rc = round2) →", self.cap)
        endpoint = Fraction(*map(int, theorem.groups()))
        self.assertEqual(row["type"], "lower")
        self.assertIn("If LuRecursiveCapSetStep holds for round0, round1 and round2", row["bound"])
        self.assertIn("Under LuRecursiveCapSetStep for its three rounds", finding["finding"])
        for text in (row["bound"], finding["finding"]):
            values = re.findall(r"C_4 ≥ (\d+\.\d+)", text)
            self.assertEqual([Fraction(v) for v in values], [endpoint])
        for text in (row["shape"], finding["finding"]):
            self.assertRegex(text, r"two-dimensional matrix target 2\.2297163382\b[^.]*Python count")
        self.assertIn("needs analytic transfer", row["shape"])
        self.assertIn("priority claim is withdrawn", finding["finding"])
        self.assertIn("conditional", finding["finding"])

    def check_affine(self, row, finding):
        self.assertEqual(row["type"], "upper")
        for name, q, num, den in (("7_12", 300, 7, 12), ("059", 600, 59, 100),
                                  ("0595", 15000, 119, 200)):
            self.assertIn(
                f"theorem r_ag3_le_{name} (hq : {q} ≤ fOrder F) (A : Pt3 F → Bool) "
                "(hA : IsLineFree3 F A) : countBool3 F A ≤ fOrder F * fOrder F * fOrder F "
                f"- (2 * fOrder F * fOrder F + ({num} * fOrder F) / {den}) - 1 :=", self.ag)
            if q == 15000:
                self.assertIn(f"q ≥ {q}", row["bound"])
                self.assertIn(f"|A| ≤ q³ − 2q² − floor({num}q/{den}) − 1", row["bound"])
            else:
                self.assertIn(f"{num}/{den} for q ≥ {q}", row["shape"])
        self.assertIn("theorem r_ag3_19_le_6126 (hq : fOrder F = 19) (A : Pt3 F → Bool) "
                      "(hA : IsLineFree3 F A) : countBool3 F A ≤ 6126 :=", self.ag)
        q, b, bound = (self.dp[k] for k in ("q", "b", "bound"))
        self.assertEqual((q, b, bound), (19, 733, 6125))
        self.assertEqual(bound, q**3 - b - 1)
        self.assertIn("theorem r_ag3_19_le_6125 {F : Type} [FiniteField F] (hq : fOrder F = 19) "
                      "(A : Pt3 F → Bool) (hA : IsLineFree3 F A) : countBool3 F A ≤ 6125 :=", self.order19)
        self.assertIn("theorem concrete_fin19_le_6125 (A : Pt3 (Fin 19) → Bool) "
                      "(hA : @IsLineFree3 (Fin 19) ff19 A) : @countBool3 (Fin 19) ff19 A ≤ 6125 :=", self.order19)
        self.assertIn(f"Ten finite Lean bounds at nine orders include r_19 ≤ {bound}.", row["bound"])
        self.assertIn("parity-affine bound is 6126.", row["shape"])
        self.assertIn(f"residue certificate and a separate integer computation give {bound}.", row["shape"])
        for references in (row["source"], finding["evidence"]):
            self.assertIn("lab/ag3q_farkas_records/Order19.lean", references)
        self.assertIn("0.595901… is paper-only", row["shape"])
        text = finding["finding"]
        self.assertIn("At q = 19 the parity-affine proof gives 6126 and the residue proof gives 6125.", text)
        self.assertIn(f"integer calculation gives {bound}.", text)
        self.assertIn("0.595901… comes from the paper", text)
        self.assertIn("one component of the computer-assisted value 70", text)

    def test_affine_certificate_replay(self):
        import importlib.util

        script = self.folder / "verify_ag3q_records.py"
        spec = importlib.util.spec_from_file_location("affine_check", script)
        checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(checker)
        path = self.folder / "dp_cert_q19_b733.json"
        data = checker.load_q19(path)
        self.assertEqual(checker.check_q19(data), (6125, -23686266408))
        for k in ("q", "b", "bound", "s_min", "s_hi", "exact_rhs"):
            with self.subTest(field=k), self.assertRaises(ValueError):
                checker.check_q19({**data, k: data[k] + 1})
        for k, value in (("mu", data["mu"][:-1]), ("nu", data["nu"] + [data["nu"][0]]),
                         ("gsq", float(data["gsq"])), ("l0", True), ("other", 1)):
            with self.subTest(field=k), self.assertRaises(ValueError):
                checker.check_q19({**data, k: value})
        with self.assertRaises(ValueError):
            checker.check_q19({**data, "mu": [-10**40] + data["mu"][1:]})
        with TemporaryDirectory() as tmp:
            duplicate = Path(tmp) / path.name
            with self.assertRaises(FileNotFoundError):
                checker.load_q19(duplicate)
            duplicate.write_text('{"q":19,"q":19}', encoding="utf-8")
            with self.assertRaises(ValueError):
                checker.load_q19(duplicate)
        lean = self.folder / "Order19.lean"
        checker.verify_residues(data, lean)
        with TemporaryDirectory() as tmp:
            trial = Path(tmp) / lean.name
            for old, new in (("h0 := 100000048", "h0 := 100000049"),
                             ("env0 : Envelope := ⟨", "env0 : Envelope := ⟨123")):
                raw = lean.read_text(encoding="utf-8")
                self.assertIn(old, raw)
                trial.write_text(raw.replace(old, new, 1), encoding="utf-8")
                with self.assertRaises(ValueError):
                    checker.verify_residues(data, trial)
        reference = {5: 73, 7: 242, 9: None, 11: 1085, 13: 1855, 17: 4329,
                     19: 6130, 23: 11100, 25: None}
        self.assertEqual({q: checker.prime_comparison(q) for q in reference}, reference)

    def test_affine_cli_requires_certificate(self):
        import sys

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("verify_ag3q_records.py", "ParityFarkasCerts.lean", "Order19.lean"):
                (root / name).write_bytes((self.folder / name).read_bytes())
            cmd = [sys.executable, "-I", "-B", "-Xutf8", str(root / "verify_ag3q_records.py")]
            bad = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("dp_cert_q19_b733.json", bad.stderr)
            certificate = "dp_cert_q19_b733.json"
            (root / certificate).write_bytes((self.folder / certificate).read_bytes())
            good = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8")
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertIn("bound=6125 exact_rhs=-23686266408", good.stdout)
            self.assertIn("All certificate checks passed.", good.stdout)
            self.assertIn("214 entries, 6616 transitions", good.stdout)
            optimized = subprocess.run([cmd[0], "-O", *cmd[1:]], capture_output=True, text=True, encoding="utf-8")
            self.assertNotEqual(optimized.returncode, 0)
            self.assertIn("without -O", optimized.stderr)

    def test_affine_tables_match_theorems_and_comparison(self):
        import re

        source = (self.folder / "FiniteFieldBridge.lean").read_text(encoding="utf-8")
        source += (self.folder / "Order19.lean").read_text(encoding="utf-8")
        proofs = re.findall(r"^theorem r_ag3_(\d+)_le_(\d+)\b", source, re.MULTILINE)
        self.assertEqual(len(proofs), 10)
        baseline = {5: 73, 7: 242, 9: None, 11: 1085, 13: 1855, 17: 4329,
                    19: 6130, 23: 11100, 25: None}
        expected = set()
        for q, bound in proofs:
            q, bound = int(q), int(bound)
            ref = baseline[q]
            expected.add((q, q**3 - bound - 1, bound, ref, None if ref is None else ref - bound))
        self.assertEqual(len(expected), 10)

        def numbers(cells):
            return tuple(int(n[0]) if (n := re.search(r"\d+", cell)) is not None
                         else None for cell in cells)

        md = (self.folder / "README.md").read_text(encoding="utf-8")
        rows = [line for line in md.splitlines() if re.match(r"^\| \d+ \| \d+ \|", line)]
        self.assertEqual(len(rows), 10)
        self.assertEqual({numbers(row.split("|")[1:6]) for row in rows}, expected)
        tex = (self.folder / "AG3QFarkasRecords.tex").read_text(encoding="utf-8")
        rows = [line.split("&") for line in tex.splitlines() if re.match(r"^\$\d+\$\s*&", line)]
        self.assertEqual(len(rows), 10)
        self.assertEqual({numbers([row[i] for i in (0, 2, 4, 5, 6)]) for row in rows}, expected)
        for row in rows:
            q, cube, blocker, minimum, upper = numbers(row[:5])
            self.assertEqual((cube, minimum, upper), (q**3, blocker + 1, cube - minimum))
        self.assertIn("Corollary~1.4", tex)
        self.assertIn("Theorems~1.5 and~1.6", tex)

    def test_conditional_cap_growth(self):
        self.check_cap(self.entry(self.bounds, "CAP27R"), self.entry(self.findings, "CAPSET27"))

    def test_affine_lean_integer_and_paper_bounds(self):
        self.check_affine(self.entry(self.bounds, "AG3Q27"), self.entry(self.findings, "AG3Q27F"))

    def test_reject_duplicate_or_missing_records(self):
        for rows, key in ((self.bounds, "CAP27R"), (self.findings, "AG3Q27F")):
            row = self.entry(rows, key)
            for copies in (0, 2):
                with self.subTest(key=key, copies=copies), self.assertRaises(AssertionError):
                    self.entry([row] * copies, key)

    def test_reject_overstatements(self):
        for check, key, fid, field, old, new in (
            (self.check_cap, "CAP27R", "CAPSET27", "bound", "≥", ">"),
            (self.check_cap, "CAP27R", "CAPSET27", "finding", "Under LuRecursiveCapSetStep", "Always"),
            (self.check_affine, "AG3Q27", "AG3Q27F", "bound", "6125", "6124"),
            (self.check_affine, "AG3Q27", "AG3Q27F", "shape", "paper-only", "proof-checked"),
            (self.check_affine, "AG3Q27", "AG3Q27F", "finding", "6125", "6126"),
            (self.check_affine, "AG3Q27", "AG3Q27F", "bound", "15000", "1500"),
            (self.check_cap, "CAP27R", "CAPSET27", "shape", "Python count", "Lean count"),
        ):
            with self.subTest(key=key, field=field):
                row = self.entry(self.bounds, key).copy()
                finding = self.entry(self.findings, fid).copy()
                record = finding if field == "finding" else row
                self.assertIn(old, record[field])
                record[field] = record[field].replace(old, new)
                with self.assertRaises(AssertionError):
                    check(row, finding)


class FormulaRenderingTests(unittest.TestCase):
    def test_refresh_preserves_locally_edited_reader_guide(self):
        from build_white_paper import publish

        with TemporaryDirectory() as directory:
            root = Path(directory)
            stage, published = root / "stage", root / "published"
            stage.mkdir()
            published.mkdir()
            for folder, value in ((stage, "from old edition"), (published, "current content")):
                (folder / "INDEX.md").write_text(value)
                (folder / "README.md").write_text(value)
            with patch("build_white_paper.OUT", published), self.assertRaisesRegex(ValueError, "reader's guide"):
                publish(stage)
            self.assertEqual((published / "README.md").read_text(), "current content")
            self.assertEqual((published / "INDEX.md").read_text(), "current content")

    def test_citation_with_code_label_and_literal_markdown(self):
        from build_white_paper import md_to_html, source_links

        example = "[`lab/astra_cyclic27`](lab/astra_cyclic27/README.md)"
        literal = "`[literal](missing.md)`\n\n```md\n[another](missing.md)\n```"
        doc = etree.HTML(md_to_html(source_links(example + "\n\n" + literal)))
        self.assertEqual(doc.xpath("//a/@href"), [
            "https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_cyclic27/README.md"])
        self.assertEqual(doc.xpath("//a/code/text()"), ["lab/astra_cyclic27"])
        self.assertIn("[another](missing.md)", doc.xpath("//pre/code/text()")[0])

    def test_old_research_inputs_remain_verifiable_after_checkout_changes(self):
        from build_white_paper import source_links
        with TemporaryDirectory() as directory:
            repo = Path(directory)
            env = {k: v for k, v in os.environ.items() if k not in {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"}}
            def git(*args):
                return subprocess.check_output(["git", "-C", str(repo), *args], env=env).decode().strip()
            git("init", "--quiet")
            for name in BASE_INPUTS | {"docs/appendix.md"}:
                p = repo / name
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("initial\n", encoding="utf-8")
            (repo / SOURCE_LIST).write_text(json.dumps([["docs/appendix.md", "Appendix A"]]))
            (repo / "FINDINGS.tsv").write_text("id\tclaim\nA1\tcertified lower bound\n", encoding="utf-8")
            git("add", ".")
            git("-c", "user.name=Atlas test", "-c", "user.email=test@example.invalid", "commit", "-qm", "first")
            pin = git("rev-parse", "HEAD")
            (repo / "FINDINGS.tsv").write_text("id\tclaim\nA1\taltered theorem\n", encoding="utf-8")
            git("add", "FINDINGS.tsv")
            git("-c", "user.name=Atlas test", "-c", "user.email=test@example.invalid", "commit", "-qm", "second")
            (repo / "docs/appendix.md").write_text("uncommitted theorem\n", encoding="utf-8")
            with paper_snapshot(repo, pin, recorded=True) as snapshot:
                self.assertEqual(snapshot.drift(repo), ["FINDINGS.tsv", "docs/appendix.md"])
                _, recorded = table(snapshot.root / "FINDINGS.tsv", "\t")
                _, tampered = table(repo / "FINDINGS.tsv", "\t")
                compare([{"id": "A1", "claim": "certified lower bound"}], recorded, "published rows")
                with self.assertRaisesRegex(ValueError, "row 1 differs"):
                    compare(tampered, recorded, "tampered export agrees with the newer checkout")
                link = source_links("[evidence](appendix.md)", "docs", snapshot)
                self.assertIn(f"/blob/{pin}/docs/appendix.md", link)
                with self.assertRaisesRegex(ValueError, "Broken source link"):
                    source_links("[missing](missing)", "docs", snapshot)
            # An existing commit created from the newer tree has no branch, tag or HEAD ancestry.
            orphan = git("-c", "user.name=Atlas test", "-c", "user.email=test@example.invalid",
                         "commit-tree", "HEAD^{tree}", "-m", "unreachable")
            with self.assertRaisesRegex(ValueError, "unreachable"):
                with paper_snapshot(repo, orphan, recorded=True):
                    self.fail("accepted an unreachable commit")
            for invalid in ("0" * 40, "HEAD", pin[:10], ""):
                with self.subTest(invalid=invalid), self.assertRaisesRegex(ValueError, "commit"):
                    with paper_snapshot(repo, invalid, recorded=True):
                        self.fail("accepted missing or abbreviated source revision")

    def test_contents_link_must_reach_its_named_heading(self):
        from build_white_paper import md_to_html

        doc = etree.HTML(md_to_html('## Contents\n\n- [Part I — The atlas](#atlas-part-i)\n\n'
                                    '## Part I — The atlas\n\n<a name="atlas-part-i"></a>\n\nBody.\n'))
        self.assertEqual(check_html_navigation(doc, ["Part I — The atlas"]), [("atlas-part-i", "Part I — The atlas")])
        doc.xpath('//li/a')[0].set("href", "#other")
        with self.assertRaisesRegex(ValueError, "Contents destination"):
            check_html_navigation(doc, ["Part I — The atlas"])

    def test_pdf_bookmark_must_reach_the_printed_link_position(self):
        from pypdf import PdfReader, PdfWriter
        from pypdf.generic import Fit

        name, title = "atlas-part-i", "Part I — The atlas"
        for top in (65, 42):
            writer = PdfWriter()
            writer.add_blank_page(200, 150)
            writer.add_blank_page(200, 150)
            writer.add_named_destination(name, 1, fit=Fit.xyz(0, 65, 0))
            writer.add_outline_item(title=title, page_number=1, fit=Fit.xyz(0, top, 0))
            writer.add_annotation(0, {"/Type": "/Annot", "/Subtype": "/Link", "/Rect": [10, 10, 20, 20],
                                      "/A": {"/S": "/GoTo", "/D": name}})
            stream = BytesIO()
            writer.write(stream)
            pdf = PdfReader(stream)
            if top == 65:
                check_pdf_navigation(pdf, [(name, title)], set())
                with self.assertRaisesRegex(ValueError, "PDF citation destinations"):
                    check_pdf_navigation(pdf, [(name, title)], {"https://example.org/proof"})
            else:
                with self.assertRaisesRegex(ValueError, "bookmark destination differs"):
                    check_pdf_navigation(pdf, [(name, title)], set())

    def test_table_math_code_currency_and_changed_denominator(self):
        from build_white_paper import md_to_html

        source = r"""A $5 fee, escaped \$2, and [source](https://example.org/proof).

| Variable | Value |
|---|---|
| \(x_2\) | $\frac{3}{7}$ |

```text
$$x_9$$
```
"""
        doc = etree.HTML(md_to_html(source))
        self.assertEqual(doc.xpath("//a/@href"), ["https://example.org/proof"])
        self.assertIn("A $5 fee, escaped $2", doc.xpath("//p")[0].text)
        self.assertEqual(doc.xpath("//pre/code/text()"), ["$$x_9$$\n"])
        self.assertEqual(len(doc.xpath("//td/math//msub")), 1)
        self.assertEqual(check_rendered_html(source, doc), {"mathml_equations": 2, "tables": 1, "table_rows": 2})
        doc.xpath("//mfrac/*[2]//mn")[0].text = "8"
        with self.assertRaisesRegex(ValueError, "Rendered article"):
            check_rendered_html(source, doc)

    def test_table_arity_preserves_the_probability_and_control(self):
        from build_white_paper import md_to_html

        prefix = "| Tool | Experiment |\n|---|---|\n"
        with self.assertRaisesRegex(ValueError, "4 cells under 2 headers"):
            md_to_html(prefix + "| Moonlab | S(A)=|A|−2T(A). Classical control 69.74691%. |")
        with self.assertRaisesRegex(ValueError, "boundaries differ in GitHub Markdown"):
            md_to_html(prefix + "| Masks | `|A|` and its cardinality |")
        source = prefix + (
            r"| Moonlab | $S(A)=\lvert A\rvert-2T(A)$. Classical control 69.74691%. [Proof](https://example.org). |"
            "\n| Short |\n" + r"| Code | literal \| and code `A` |")
        doc = etree.HTML(md_to_html(source))
        cells = doc.xpath("//tbody/tr/td")
        self.assertEqual(len(cells), 6)
        self.assertIn("69.74691%", "".join(cells[1].itertext()))
        self.assertEqual("".join(cells[5].itertext()), "literal | and code A")
        self.assertEqual(check_rendered_html(source, doc)["table_rows"], 4)
        cells[1].find("a").set("href", "https://example.org/another-paper")
        with self.assertRaisesRegex(ValueError, "Rendered article"):
            check_rendered_html(source, doc)
        cells[1].find("a").set("href", "https://example.org")
        cells[1].find("math").tail = ". "
        with self.assertRaisesRegex(ValueError, "Rendered article"):
            check_rendered_html(source, doc)

    def test_display_equations_inside_prose_and_lists(self):
        from build_white_paper import md_to_html

        source = r"""The prize is $10,000. Compare $f_{k,D}(n) \ge \sqrt{n}$.

1. A bound with a distinct negated sign:
   $$\ell_i \not\leq \frac{15}{20} \le 1.$$

For an independent control,
$$
\sum_{v\in A} d(v).
$$
End of control. Literal code `$$x_i$$`.
"""
        document = etree.HTML(md_to_html(source))
        inline = document.xpath('//math[@display="inline"]')
        display = document.xpath('//math[@display="block"]')
        self.assertEqual((len(inline), len(display)), (1, 2))
        self.assertTrue(inline[0].xpath('.//msub') and inline[0].xpath('.//msqrt'))
        self.assertEqual([''.join(n.itertext()) for n in display[0].xpath('.//mfrac/*')], ['15', '20'])
        self.assertEqual(''.join(display[0].xpath('.//msub')[0].itertext()), 'ℓi')
        operators = display[0].xpath('.//mo/text()')
        self.assertIn('≰', operators)
        self.assertIn('≤', operators)
        self.assertIn('∑', ''.join(display[1].itertext()))
        self.assertEqual(document.xpath('//code/text()'), ['$$x_i$$'])
        prose = ''.join(document.xpath('//body//text()[not(ancestor::math) and not(ancestor::code)]'))
        self.assertIn('$10,000', prose)
        self.assertNotIn('$$', prose)


class EditionTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.repo = Path(temp.name)
        (self.repo / "scripts").mkdir()
        (self.repo / "docs").mkdir()
        (self.repo / "VERSION").write_text("1.2.3")
        (self.repo / "CITATION.cff").write_text('version: "1.2.3"\ndate-released: 2026-12-01\n')
        self.meta = {"version": "1.2.3", "date": "2026-12-01"}
        self.front = "**Version:** 1.2.3 · **Date:** 2026-12-01  \n\n## Abstract\n"
        self.index = self.repo / "INDEX.md"
        self.index.write_text("Version 1.2.3 · 2026-12-01 · 4 findings and 2 bounds.\n", encoding="utf-8")
        (self.repo / "ATLAS.md").write_text("# The atlas\n\nMain body.\n", encoding="utf-8")
        (self.repo / "scripts/white_paper_sources.json").write_text(json.dumps([
            ["docs/one.md", "Appendix A"], ["docs/two.md", "Appendix B"],
        ]))
        (self.repo / "docs/one.md").write_text("# One\n\n[Proof](two.md#proof).", encoding="utf-8")
        (self.repo / "docs/two.md").write_text("# Two\n\nCertificate text.", encoding="utf-8")
        link = "https://github.com/0thernes/erdos-142-atlas/blob/main/docs/two.md#proof"
        self.raw = ("## Part I — The atlas\n\nMain body.\n\n---\n\n# Appendix A\n\n"
                    f"[Proof]({link}).\n\n---\n\n# Appendix B\n\nCertificate text.\n\n---\n")

    def edition(self):
        check_edition(self.repo, self.repo, self.meta, self.front, 4, 2)

    def test_stale_edition(self):
        self.edition()
        self.meta["version"] = "1.2.2"
        with self.assertRaisesRegex(ValueError, "edition and checkout"):
            self.edition()

    def test_date_or_index_drift(self):
        self.front = self.front.replace("2026-12-01", "2026-11-30")
        with self.assertRaisesRegex(ValueError, "Markdown edition"):
            self.edition()
        self.front = self.front.replace("2026-11-30", "2026-12-01")
        self.index.write_text(self.index.read_text(encoding="utf-8").replace("4 findings", "3 findings"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Index edition"):
            self.edition()

    def test_all_chapters_and_citation_destinations(self):
        self.assertEqual(check_all_chapters(self.repo, self.raw), 3)
        for changed, message in [
            (self.raw.replace("Certificate text.", "Old text."), "Full source text"),
            (self.raw.replace("two.md#proof", "two.md#other"), "Citations"),
            (self.raw.replace("Main body.", "Changed body."), "ATLAS.md"),
            (self.raw.replace("# Appendix A", "# Removed"), "Expected one heading"),
            (self.raw.replace("# Appendix A", "# Swap").replace("# Appendix B", "# Appendix A").replace("# Swap", "# Appendix B"), "out of order"),
        ]:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                check_all_chapters(self.repo, changed)

    def test_archive_and_directory_both_omit_finalization_record(self):
        with patch_for_legacy_archive.object(Path, "is_file", return_value=True):
            with self.assertRaisesRegex(ValueError, "Final edition lacks"):
                zip_check(self.repo, True)

    def test_plain_edition_and_explicit_legacy_mode(self):
        self.assertIsNone(zip_check(self.repo, False))
        with self.assertRaisesRegex(ValueError, "Final ZIP is required"):
            zip_check(self.repo, True)

    def test_plain_edition_must_include_attribution(self):
        from verify_academic_pack import manifest
        for name in [*(f"{STEM}.{ext}" for ext in FORMATS), "INDEX.md", "MANIFEST.sha256",
                     "CHANGELOG.md", "HARDENING_LOG.md", "LINK_STATUS.tsv", "README.md", "LICENSE"]:
            (self.repo / name).touch()
        with self.assertRaisesRegex(ValueError, "NOTICE"):
            manifest(self.repo)

    def test_index_format_digest_and_size(self):
        rows = []
        for ext in sorted(FORMATS):
            artifact = self.repo / f"{STEM}.{ext}"
            payload = ext.encode()
            artifact.write_bytes(payload)
            prefix = hashlib.sha256(payload).hexdigest()[:16]
            rows.append(f"| [{artifact.name}]({artifact.name}) | {len(payload)} | `{prefix}` |")
        self.index.write_text("\n".join(rows), encoding="utf-8")
        check_index_files(self.repo)
        (self.repo / f"{STEM}.txt").write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError, "Index entry for ERDOS_142_ATLAS.txt"):
            check_index_files(self.repo)

    def test_archive_attribution_matches_source(self):
        guide = self.repo / "white-paper"
        pack = self.repo / "export"
        guide.mkdir()
        pack.mkdir()
        for name, parent in (("README.md", guide), ("LICENSE", self.repo), ("NOTICE", self.repo)):
            (parent / name).write_text(name)
            (pack / name).write_text(name)
        check_distribution_files(self.repo, pack)
        (pack / "NOTICE").write_text("old attribution")
        with self.assertRaisesRegex(ValueError, "Distributed copy of NOTICE"):
            check_distribution_files(self.repo, pack)


if __name__ == "__main__":
    unittest.main()
