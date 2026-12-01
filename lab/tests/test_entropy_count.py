"""Verify the exact entropy counter against a direct enumerator and stored evidence."""
import importlib.util
import json
from pathlib import Path
import unittest

LAB = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("atlas_entropy", LAB / "entropy_count.py")
assert spec and spec.loader
entropy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(entropy)


def exhaustive(n):
    """A separate reference: test every subset against each explicit triple."""
    triples = [
        (1 << a) | (1 << (a + d)) | (1 << (a + 2 * d))
        for a in range(n)
        for d in range(1, (n - 1 - a) // 2 + 1)
    ]
    return sum(
        not any((mask & triple) == triple for triple in triples)
        for mask in range(1 << n)
    )


class EntropyCounterTests(unittest.TestCase):
    def test_every_prefix_including_empty(self):
        self.assertEqual(entropy.count_all(12), [exhaustive(n) for n in range(13)])
        self.assertEqual(entropy.count_all(0), [1])
        with self.assertRaises(ValueError):
            entropy.count_all(-1)

    def test_independent_receipt_and_large_prefix_values(self):
        neon = LAB.parent / "neon4-dossier/lab/results/probe_spinglass_fourier_games.json"
        rows = json.loads(neon.read_text(encoding="utf-8"))["P2A_partition_lee_yang"]["rows"]
        got = entropy.count_all(36)
        self.assertEqual({r["n"]: got[r["n"]] for r in rows}, {r["n"]: r["I3_exact"] for r in rows})
        self.assertEqual([got[n] for n in (28, 30, 32, 34, 36)],
                         [425859, 880288, 1794256, 3623774, 7207773])
