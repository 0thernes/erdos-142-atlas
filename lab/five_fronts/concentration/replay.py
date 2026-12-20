"""Delegate to the isolated replay for this study."""
import subprocess
import sys
from pathlib import Path
if __name__ == '__main__':
    if len(sys.argv) != 1:
        raise SystemExit('Partial builds are unsupported. Run this script with no arguments.')
    subprocess.run([sys.executable, '-I', '-B', str(Path(__file__).resolve().parents[1]/'replay.py'), 'concentration'], check=True)
