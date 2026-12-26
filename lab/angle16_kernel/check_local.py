"""Build the independent local obstruction and replay it with the kernel."""
from pathlib import Path
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    here = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="local-limit-") as path:
        for name in ("lean-toolchain", "LocalLimit.lean"):
            shutil.copyfile(here / name, Path(path) / name)
        env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1")
        version = subprocess.check_output(["lean", "--version"], cwd=path, env=env, encoding="utf8")
        if "version 4.35.0," not in version and "version 4.35.0 " not in version:
            raise RuntimeError(version)
        output = subprocess.check_output(
            ["lean", "-j1", "-DwarningAsError=true", "-o", "LocalLimit.olean", "LocalLimit.lean"],
            encoding="utf8", cwd=path, env=env)
        print(output, flush=True)
        expected = ["'Angle16.Local." + name +
                    "' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in ("witness", "local_limit", "fails_global")]
        if output.splitlines() != expected:
            raise RuntimeError("Unexpected local limit audit")
        subprocess.run(["leanchecker", "--fresh", "LocalLimit"], check=True, cwd=path, env=env)
        print("Local witness, limitation and global countertest verified.")


if __name__ == "__main__":
    main()
