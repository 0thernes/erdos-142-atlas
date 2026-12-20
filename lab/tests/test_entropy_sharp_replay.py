# SPDX-License-Identifier: Apache-2.0
"""Check the published counting evidence from a reader's working directory."""
from pathlib import Path
import subprocess
import sys
import unittest


class CountingEvidence(unittest.TestCase):
    def test_replay_record_and_rational_examples(self):
        script = Path(__file__).resolve().parents[1] / "entropy_sharp" / "audit_replay.py"
        subprocess.run([sys.executable, "-B", str(script)], check=True)
