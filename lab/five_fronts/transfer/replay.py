"""Run only with an existing Mathlib build and Lean 4.35.0."""
from pathlib import Path
from hashlib import sha256
import os, subprocess as sp, sys
base = Path(__file__).resolve().parent
math = Path(os.environ["MATHLIB_DIR"]).resolve()
if sp.check_output(["git", "-C", str(math), "rev-parse", "HEAD"]).decode().strip()!="56a005855ea17e0b0958f73ec801ae140b0a1679":
    raise ValueError("Unexpected Mathlib revision")
depsdir=math/".lake/packages"
dirs = [math]+sorted((depsdir if depsdir.is_dir() else math.parent).iterdir())
paths = [base]+[d/".lake/build/lib/lean" for d in dirs if (d/".lake/build/lib/lean").is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), TEMP=str(base), TMP=str(base))
cmd = ["elan","run","leanprover/lean4:v4.35.0"]
deps = {"Defs":"7e164ee60163dee81577f4af34db72cade8d5c4eb221f75f63f9869a3570a19c", "LatticeBridge":"85fd1637f847c49bfe73f8935daf8af65f344688aec1bd9eeba31e4e9daa80e0"}
for stem in (sys.argv[1:] or [*deps,"SignedHeight","Transfer"]):
    root=base
    rel=Path("RowMemoryBehrend", stem) if stem in deps else Path(stem)
    file=root/rel.with_suffix(".lean")
    digest=sha256(file.read_bytes().replace(b"\r\n",b"\n")).hexdigest()
    if stem in deps and digest!=deps[stem]:
        raise ValueError((stem,digest))
    out=base/rel.with_suffix(".olean")
    out.parent.mkdir(parents=True,exist_ok=True)
    print(rel,digest,flush=True)
    result=sp.run([*cmd,"lean","-j1","-DwarningAsError=true","-R",str(root),"-o",str(out),str(file)],env=env,cwd=base,stdout=sp.PIPE,stderr=sp.STDOUT)
    (base/(stem+".log")).write_bytes(result.stdout)
    print(result.stdout.decode("utf-8","replace")[:4500], flush=True)
    result.check_returncode()
if not sys.argv[1:]:
    sp.run([*cmd,"leanchecker","--fresh","Transfer"],cwd=base,env=env,check=True)
    print("Lean compilation and kernel replay passed.")
