"""Regression tests for the atlas prose scanner against Markdown and TeX source."""
import importlib.util
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[2] / "scripts" / "lint_math_prose.py"
spec = importlib.util.spec_from_file_location("lint_math_prose", SCRIPT)
scanner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scanner)


class MathProse(unittest.TestCase):
    def check(self, source, expected=(), *, tex=False):
        findings = [(number, kind) for number, kind, _ in scanner.lint(source, tex=tex)]
        self.assertEqual(findings, list(expected))

    def test_baseline_keeps_a_paper_specific_reason(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "baseline.json"
            path.write_text('{"files":{"paper.tex":{"reason":"PDF metadata"}}}', encoding="utf-8")
            with patch.object(scanner, "BASELINE", path):
                scanner.write_baseline({"paper.tex": {"ascii-operator": 1}})
                self.assertEqual(scanner.load_baseline()["files"]["paper.tex"],
                                 {"reason": "PDF metadata", "counts": {"ascii-operator": 1}})

    def test_fenced_diagrams_and_powershell(self):
        self.check("~~~~mermaid\nA --> B\n```\n~~~\nErdos\n~~~~\n"
                   "```powershell\n$x -> $env:TEMP\n```\nErdos", [(10, "ascii-Erdos")])

    def test_indented_code_and_paragraph_continuation(self):
        self.check("\n    Erdos ->\n\nAfterward\n    N<=24", [(5, "ascii-operator")])

    def test_inline_code_preserves_neighbouring_prose(self):
        self.check("``Erdos `code`\n N<=24`` and Erdos.\n\n`unmatched\n\nN>=2",
                   [(2, "ascii-Erdos"), (6, "ascii-operator")])

    def test_html_comment_and_mathml(self):
        self.check("Erdos <!-- N ->\nErdos -->\n<math><mo>=</mo>\n<mi>Erdos</mi></math>N->M",
                   [(1, "ascii-Erdos"), (4, "ascii-operator")])

    def test_urls_paths_and_link_labels(self):
        self.check("[Erdos](folder/Erdos_(chapter_1).pdf) and https://a.b/Erdos\n"
                   r"Z:\Work Files\Erdos\proofs.txt mentions Erdos." "\n"
                   "Read lab/Erdos/run.py then N>=2.",
                   [(1, "ascii-Erdos"), (2, "ascii-Erdos"), (3, "ascii-operator")])

    def test_currency_and_unpaired_math(self):
        self.check(r"The prizes were $10,000, \$1,000 and $2.50. The value is $2 + 3$." "\n"
                   "$x is unclosed", [(2, "odd-dollar")])

    def test_prize_notation_and_unclosed_numeric_expression(self):
        self.check('**$1000**, "$10,000", $500/$1000, US$5M and $10000/open.\n'
                   '$5x is missing its closing delimiter.', [(2, "odd-dollar")])

    def test_git_status_cell_and_question_in_prose(self):
        self.check("| sample | untracked / ?? |\n| path | ?? |\nWhy ??",
                   [(3, "double-question")])

    def test_path_cannot_swallow_prose_before_a_ratio(self):
        self.check(r"Read C:\tools\one.txt. Erdos estimates k/n.", [(1, "ascii-Erdos")])

    def test_display_inline_and_github_math(self):
        self.check("$$\nErdos <= 7\n$$\n" r"\[ x -> y \] and \( r>=2 \)" "\n"
                   "$x\n<=y$ and $`a -> b`$ followed by N>=2.", [(6, "ascii-operator")])

    def test_tex_environments_and_comments(self):
        self.check(r"""\begin{align*}
Erdos &<= 3
\end{align*} Erdos % x -> y
The rate is 5\%, N<=24.""", [(3, "ascii-Erdos"), (4, "ascii-operator")], tex=True)

    def test_real_text_receives_each_diagnostic_at_its_source_line(self):
        self.check("Erdős: n ≤ 2.\nErdos??\nInvalid \ufffd and N->M.",
                   [(2, "double-question"), (2, "ascii-Erdos"),
                    (3, "replacement-char"), (3, "ascii-operator")])

    def test_typeset_filenames_and_link_labels(self):
        self.check(r"\texttt{Erdos-\allowbreak{}142.pdf} and \href{Erdos}{Erdos}.",
                   [(1, "ascii-Erdos")], tex=True)


if __name__ == "__main__":
    unittest.main()
