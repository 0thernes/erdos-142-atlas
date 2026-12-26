"""Replay the sealed proofs without modifying the source packet."""
import hashlib,json,shutil,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
root=P.parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_manifest(base, file, expected=None):
    path=base/file
    if expected: assert sha(path)==expected
    rows={}
    for line in path.read_text(encoding="utf-8").splitlines():
        h,n=line.split("  ",1)
        p=base/n
        assert n not in rows and p.resolve().is_relative_to(base)
        assert sha(p)==h,n
        rows[n]=h
    return rows
primary=P/"primary"; review=P/"independent-review"
check_manifest(primary,"SHA256SUMS","0745337c9575bafcbd7d4cf23236494e2197ab96e43e29d62a85f5731bee5179")
check_manifest(review,"SHA256SUMS","b7f01129157d6bb7e48ef3ac38db2050cc180f08335840456bd6894a2af6548f")
all_rows=check_manifest(P,"MANIFEST.sha256")
actual_files={x.relative_to(P).as_posix() for x in P.rglob("*") if x.is_file() and x.name!="MANIFEST.sha256" and "__pycache__" not in x.parts}
assert set(all_rows)==actual_files
# The primary replay writes its receipt. Run in isolated temporary copy.
with tempfile.TemporaryDirectory(prefix="even-radix-replay-") as td:
    target=Path(td)/"primary"
    shutil.copytree(primary,target)
    subprocess.run([sys.executable,"-B",str(target/"verify.py")],check=True)
    assert json.loads((target/"replay.json").read_text())==json.loads((primary/"replay.json").read_text())
assert (primary/"paper.pdf").read_bytes().startswith(b"%PDF-")
# Independent exact counterpart with only old-commit lookup replaced by hash-bound
# tracked ordinary bytes, supporting shallow checkout and source archive.
source=(review/"verify.py").read_text(encoding="utf-8")
old="raw=subprocess.check_output(['git','-C',str(a.repo),'show',w['commit']+':'+w['path']])"
new="raw=(a.repo/w['path']).read_bytes()\n    assert hashlib.sha1(f'blob {len(raw)}\\0'.encode()+raw).hexdigest()==w['git_blob']"
assert source.count(old)==1
assert source.replace(old,new)==(P/"verify-portable.py").read_text(encoding="utf-8")
got=subprocess.check_output([sys.executable,"-B",str(P/"verify-portable.py"),"--primary",str(primary),"--repo",str(root)],text=True)
assert json.loads(got)==json.loads((review/"result.json").read_text())
for n,h in all_rows.items():assert sha(P/n)==h
print("Even-radix primary and independent exact replay passed; scoped finite-interface theorem only.")
