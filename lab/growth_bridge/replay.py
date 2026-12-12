"""Check all three source modules and their common extremal function in isolation."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
IMPORTS = ("uniform_doubling/Doubling.lean", "five_thirds/Envelope.lean",
           "interval_growth/IntervalGrowth.lean")
REPORTS = ("boolean_eq_predicate", "predicate_eq_interval",
           "boolean_eq_interval", "comparisons")


def replay(lab=HERE.parent):
    with TemporaryDirectory(prefix="sp34-") as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_PATH=directory, LEAN_NUM_THREADS="1")

        def run(*args):
            result = subprocess.run(args, cwd=work, env=env, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{args} returned {result.returncode}\n{result.stdout}")
            return result.stdout.strip()

        shutil.copyfile(lab / "uniform_doubling/lean-toolchain", work / "lean-toolchain")
        version = run("lean", "-v")
        if not version.startswith("Lean (version 4.35.0,"):
            raise RuntimeError(f"Unexpected toolchain {version}")
        sources = [lab / path for path in IMPORTS] + [HERE / "GrowthBridge.lean"]
        for source in sources:
            shutil.copyfile(source, work / source.name)
            result = run("lean", "-j1", "-DwarningAsError=true",
                         "-o", source.stem + ".olean", source.name)
            print(f"Compiled {source.name}", flush=True)
        expected = [f"'GrowthBridge.{name}' depends on axioms: [propext, choice, Quot.sound]"
                    for name in REPORTS]
        if result.splitlines() != expected:
            raise ValueError(f"Unexpected bridge dependency reports\n{result}")
        print(result, flush=True)
        run("leanchecker", "GrowthBridge")
        print("leanchecker accepted GrowthBridge.")


if __name__ == "__main__":
    replay()
