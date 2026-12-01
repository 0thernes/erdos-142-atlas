"""CI enforcement of the prose and structure lint.

The lint is a report and a gate.  The report names every typography and
structure finding; the gate refuses a structural error, which breaks a
builder or a renderer, anywhere in the repository, and refuses a prose
finding that is not recorded in the recorded baseline.

The baseline exists because the repository holds prose debt in files that
belong to other seats and in text that quotes source material verbatim.
Rewriting those would destroy evidence.  Each baseline entry names its file,
its reason and its count, so the debt is visible, audited, and can only
shrink when somebody fixes the prose on purpose.
"""
from __future__ import annotations

import importlib.util
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
SCRIPT = ROOT / "scripts" / "lint_math_prose.py"


def _load():
    spec = importlib.util.spec_from_file_location("lint_math_prose", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


LINT = _load()


class ProseAndStructure(unittest.TestCase):
    def test_no_structural_error_in_the_repository(self) -> None:
        """An unclosed fence or an unbalanced environment breaks a builder."""
        structural = []
        for path in LINT.tracked_files():
            source = path.read_text(encoding="utf-8")
            for _, kind, _ in LINT.lint(source, tex=path.suffix == ".tex"):
                if kind in LINT.STRUCTURAL:
                    structural.append("%s: %s" % (path.name, kind))
        self.assertEqual([], structural, "structural errors: %s" % structural[:10])

    def test_prose_matches_the_recorded_baseline(self) -> None:
        """Prose debt may not grow without a deliberate decision."""
        findings = LINT.scan()
        counts = LINT.prose_counts(findings)
        problems = LINT.baseline_failures(counts, LINT.load_baseline())
        self.assertEqual([], problems, "prose differs from the baseline: %s" % problems[:10])

    def test_every_baseline_entry_states_a_reason(self) -> None:
        baseline = LINT.load_baseline()
        self.assertTrue(baseline.get("files"), "the baseline records no file")
        for rel, entry in baseline["files"].items():
            self.assertTrue(entry.get("reason", "").strip(),
                            "%s has no reason recorded" % rel)
            self.assertTrue(entry.get("counts"), "%s has no counts recorded" % rel)

    def test_the_baseline_is_a_fixed_point(self) -> None:
        """The committed baseline must match the current findings exactly."""
        counts = LINT.prose_counts(LINT.scan())
        expected = {rel: dict(sorted(entry["counts"].items()))
                    for rel, entry in LINT.load_baseline().get("files", {}).items()}
        self.assertEqual(expected, counts)

    def test_a_money_amount_is_not_mathematics(self) -> None:
        """A prize amount and a ticker carry a literal dollar sign."""
        self.assertEqual([], list(LINT.lint("The prize was **$10,000** in 1979.")))
        self.assertEqual([], list(LINT.lint("Pay with $TSOTCHKE tokens.")))
        self.assertIn("odd-dollar", {kind for _, kind, _ in LINT.lint("Assume $2x + y.")})
        self.assertEqual([], list(LINT.lint('Estimates were "$500"/$1000 and $5M.')))

    def test_git_porcelain_marker_is_distinct_from_corrupt_prose(self) -> None:
        self.assertEqual([], list(LINT.lint("| state | untracked / ?? |")))
        self.assertEqual(["double-question"], [kind for _, kind, _ in LINT.lint("term??")])

    def test_a_verbatim_quote_is_not_prose_to_rewrite(self) -> None:
        """A quoted source statement keeps its own spelling."""
        quoted = "The row states 'lim SA_R2(N)/N <= 0.47588195'."
        self.assertEqual([], list(LINT.lint(quoted)))

    def test_apostrophes_do_not_hide_prose(self) -> None:
        issues = list(LINT.lint("It's Erdos; don't change the name."))
        self.assertEqual([(n, k) for n, k, _ in issues], [(1, "ascii-Erdos")])

    def test_unmatched_tex_closing_and_literal_examples(self) -> None:
        self.assertEqual([(n, k) for n, k, _ in LINT.lint(r"\end{align}", tex=True)],
                         [(1, "unbalanced-tex-env")])
        self.assertEqual([], list(LINT.lint(r"\verb|\end{align}|", tex=True)))
        self.assertEqual([], list(LINT.lint("```tex\n\\begin{align}\n```")))


if __name__ == "__main__":
    unittest.main()
