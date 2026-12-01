"""Output and witness controls for the two positive-language replay commands."""

from contextlib import redirect_stdout
import importlib.util
from io import StringIO
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


LADDER = Path(__file__).resolve().parents[2] / "grok-dossier" / "beta_ladder"


def load_script(name):
    spec = importlib.util.spec_from_file_location(name, LADDER / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


THREE = load_script("verify")
HIGHER = load_script("verify_k")
THREE_ROW = {"D": 1, "beta": "2/3", "witness": "011", "period": 3, "states": 3, "max_score": 2}
HIGHER_ROW = {"k": 4, "D": 4, "beta": "3/5", "witness": "11100", "py_states": 65, "py_max": 10}


def replay(module, rows, *argv):
    name = "ladder.json" if module is THREE else "k_ladder.json"
    output = StringIO()
    with tempfile.TemporaryDirectory() as folder:
        (Path(folder) / name).write_text(json.dumps({"rows": rows}), encoding="utf-8")
        with patch.object(module, "HERE", Path(folder)), redirect_stdout(output):
            module.main(list(argv))
    return output.getvalue()


class LadderReplayTests(unittest.TestCase):
    def test_rejects_empty_nonbinary_and_nonstrings(self):
        for module, row, word in [(THREE, THREE_ROW, "x11"), (HIGHER, HIGHER_ROW, "111x0")]:
            for bad in [word, "", None, 101, list(row["witness"]), row["witness"] + "\n"]:
                with self.subTest(script=module.__name__, word=bad):
                    with self.assertRaisesRegex(SystemExit, "1 rows failed"):
                        replay(module, [dict(row, witness=bad)])
            with self.assertRaisesRegex(SystemExit, "nonempty"):
                replay(module, [])

    def test_triple_summary_and_period(self):
        heavy = dict(THREE_ROW, states=600001)
        summary = replay(THREE, [THREE_ROW, heavy])
        self.assertIn("lower_passed=2 python_upper_passed=1 python_upper_skipped=1 c_only_upper=0", summary)
        with self.assertRaisesRegex(SystemExit, "1 rows failed"):
            replay(THREE, [heavy], "--full")
        with self.assertRaisesRegex(SystemExit, "1 rows failed"):
            replay(THREE, [dict(THREE_ROW, period=6)])

    def test_general_summary_separates_c_only_and_skipped(self):
        c_only = {key: value for key, value in HIGHER_ROW.items() if not key.startswith("py_")}
        with self.assertRaisesRegex(SystemExit, "missing recorded"):
            replay(HIGHER, [c_only])
        c_only["upper_c_only"] = "recorded C label"
        heavy = dict(HIGHER_ROW, py_states=400001)
        summary = replay(HIGHER, [HIGHER_ROW, heavy, c_only])
        self.assertIn("lower_passed=3 python_upper_passed=1 python_upper_skipped=1 c_only_upper=1", summary)
        full = replay(HIGHER, [HIGHER_ROW, c_only], "--full")
        self.assertIn("lower_passed=2 python_upper_passed=1 python_upper_skipped=0 c_only_upper=1", full)
        with self.assertRaisesRegex(SystemExit, "1 rows failed"):
            replay(HIGHER, [heavy], "--full")
