"""Positive-prefix dump interoperability and independent finite-word controls."""

import itertools
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "grok-dossier" / "lab" / "prefix_cert"


def encode(k, d, p, q, labels):
    header = struct.pack("<4iQ", k, d, p, q, len(labels))
    body = b"".join(
        struct.pack("<QQi", mask & ((1 << 64) - 1), mask >> 64, score)
        for mask, score in labels
    )
    return header + body


def admissible(positions, k, d):
    return all(
        any(start + i * step not in positions for i in range(1, k))
        for start in positions for step in range(1, d + 1)
    )


def reference(k, d, p, q):
    """Build a tiny positive-prefix graph with sets of integer coordinates."""
    width = (k - 1) * d
    initial = frozenset([0])
    labels, queue = {initial: q - p}, [initial]

    def transitions(history):
        for gap in range(1, 2 + (labels[history] - 1) // p):
            extended = history | {gap}
            if admissible(extended, k, d):
                yield frozenset(x - gap for x in extended if gap - x < width), gap

    while queue:
        history = queue.pop()
        for successor, gap in transitions(history):
            score = labels[history] + q - p * gap
            if score > labels.get(successor, 0):
                if score > 100:
                    raise AssertionError("Test instance has no small certificate")
                labels[successor] = score
                queue.append(successor)
    edges = sum(1 for h in labels for _ in transitions(h))
    return [(sum(1 << -x for x in h), s) for h, s in labels.items()], edges


@unittest.skipUnless(shutil.which("g++"), "requires g++ with C++17 support")
class PrefixDumpTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.folder = Path(cls.temp.name)
        exe_suffix = ".exe" if os.name == "nt" else ""
        cls.verifier = cls.folder / ("verify_dump" + exe_suffix)
        cls.generator = cls.folder / ("grok_prefix" + exe_suffix)
        compiler = Path(shutil.which("g++"))
        cls.env = os.environ.copy()
        cls.env["PATH"] = str(compiler.parent) + os.pathsep + cls.env["PATH"]
        for exe in (cls.verifier, cls.generator):
            subprocess.run(
                [compiler, "-O2", "-std=c++17", SOURCE / (exe.stem + ".cpp"), "-o", exe],
                check=True, env=cls.env, timeout=120,
            )

    def replay(self, blob):
        dump = self.folder / "certificate.bin"
        dump.write_bytes(blob)
        return subprocess.run([self.verifier, dump], capture_output=True, text=True,
                              env=self.env, timeout=10)

    def test_tiny_graphs_and_finite_optima(self):
        for k, d, p, q in [(2, 1, 1, 2), (3, 1, 2, 3), (3, 3, 1, 2), (4, 2, 3, 4)]:
            with self.subTest(k=k, d=d):
                labels, edges = reference(k, d, p, q)
                maximum = max(s for _, s in labels)
                result = self.replay(encode(k, d, p, q, labels[::-1]))
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn(f"histories={len(labels)} edges={edges} max_label={maximum}", result.stdout)
                for length in range(10):
                    optimum = max(
                        sum(word) for word in itertools.product(range(2), repeat=length)
                        if admissible({i for i, bit in enumerate(word) if bit}, k, d)
                    )
                    self.assertLessEqual(q * optimum, p * length + maximum)

    def test_exhaustive_two_history_label_assignments(self):
        # At k=3,D=1 only masks 01 and 11 are possible. A gap of one
        # takes 01 to 11 and is forbidden at 11. Every larger gap resets.
        accepted = 0
        for p, delta, first, second in itertools.product(range(1, 4), range(1, 4),
                                                         range(1, 5), range(5)):
            labels = {1: first}
            if second:
                labels[3] = second
            q = p + delta
            valid = first >= delta
            for mask, score in labels.items():
                for gap in range(1, 2 + (score - 1) // p):
                    if gap == 1 and mask == 3:
                        continue
                    target = 3 if gap == 1 else 1
                    valid &= target in labels and labels[target] >= score + q - p * gap
            with self.subTest(p=p, q=q, labels=labels):
                result = self.replay(encode(3, 1, p, q, list(labels.items())))
                self.assertEqual(result.returncode, 0 if valid else 1, result.stdout)
            accepted += valid
        self.assertEqual(accepted, 8)

    def test_scaled_false_bound_and_valid_large_labels(self):
        p, q, maximum = 1_000_000_000, 1_800_000_000, 1_600_000_000
        positions = {0, 1, 3, 4, 6, 7}
        self.assertTrue(admissible(positions, 3, 1))
        self.assertGreater(q * len(positions), 9 * p + maximum)
        result = self.replay(encode(3, 1, p, q, [(1, maximum), (3, maximum)]))
        self.assertEqual(result.returncode, 1)
        self.assertIn("INEQUALITY FAILS", result.stdout)
        result = self.replay(encode(3, 1, p, 1_500_000_000, [(1, p // 2), (3, p)]))
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_multiword_boundary_and_missing_successor(self):
        for width in (63, 64, 65, 127, 128):
            with self.subTest(width=width):
                labels = [((1 << length) - 1, length) for length in range(1, width + 1)]
                result = self.replay(encode(width + 1, 1, width, width + 1, labels))
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn(f"edges={width - 1} max_label={width}", result.stdout)
                self.assertEqual(self.replay(encode(width + 1, 1, width, width + 1, labels[:-1])).returncode, 1)

    def test_grouped_reset_gaps_keep_exact_multiplicity(self):
        result = self.replay(encode(2, 1, 1, 2, [(1, 2**31 - 1)]))
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("edges=2147483646 max_label=2147483647", result.stdout)

    def test_invalid_framing_parameters_and_labels(self):
        valid = encode(3, 1, 2, 3, [(1, 1), (3, 2)])
        cases = [valid[:-1], valid + b"x", struct.pack("<4iQ", 3, 1, 2, 3, 2**64 - 1)]
        for args in [(3, 0, 2, 3), (3, 65, 2, 3), (1, 1, 2, 3), (3, 1, 0, 3), (3, 1, 3, 3)]:
            cases.append(encode(*args, [(1, 1)]))
        for rows in [[], [(1, 0)], [(1, -1)], [(2, 1)], [(5, 1)], [(1, 1), (1, 2)]]:
            cases.append(encode(3, 1, 2, 3, rows))
        for blob in cases:
            with self.subTest(blob=blob):
                self.assertIn(self.replay(blob).returncode, (1, 2))

    def test_generator_reports_limits_and_output_errors(self):
        for args, code in [
            (["3", "0", "1", "2", "10", "800"], 2),
            (["3", "3", "1", "2", "64", "800"], 2),
            (["3", "3", "1x", "2", "10", "800"], 2),
            (["3", "3", "1", "2", "10", "-1"], 2),
            (["3", "3", "1", "65537", "10", "800"], 1),
            (["3", "3", "1", "2", "1", "800"], 1),
            (["3", "3", "1", "2", "10", "800", self.folder], 2),
        ]:
            with self.subTest(args=args):
                result = subprocess.run([self.generator, *args], capture_output=True, text=True,
                                        env=self.env, timeout=10)
                self.assertEqual(result.returncode, code, result.stdout + result.stderr)

    def test_producer_consumer_agreement(self):
        dump = self.folder / "produced.bin"
        producer = subprocess.run([self.generator, "3", "3", "1", "2", "10", "800", dump],
                                  capture_output=True, text=True, env=self.env, timeout=10)
        self.assertEqual(producer.returncode, 0, producer.stderr)
        result = self.replay(dump.read_bytes())
        self.assertEqual(result.returncode, 0, result.stdout)
        states, maximum, edges = re.search(
            r"states=(\d+) visits=\d+ max_surplus=(\d+) verified_edges=(\d+)", producer.stdout
        ).groups()
        self.assertIn(f"histories={states} edges={edges} max_label={maximum}", result.stdout)
