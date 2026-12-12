# SPDX-License-Identifier: Apache-2.0
"""Replay in isolation with Lean v4.35.0 and Python >= 3.9."""
from pathlib import Path
import os, subprocess, sys, hashlib, re
root=Path(__file__).resolve().parent
os.chdir(root)
lean = sys.argv[1] if len(sys.argv)>1 else "lean"
env = {k:v for k,v in os.environ.items() if k.upper() != "LEAN_PATH"}
def run(args):
    p=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        sys.stdout.buffer.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout.replace(b'\r\n',b'\n')
def check(f, data):
    if Path(f).read_bytes().replace(b'\r\n',b'\n')!=data:
        raise ValueError('mismatch in '+f)
def sha(data):
    return hashlib.sha256(data).hexdigest()
v=run([lean,"--version"]).decode().strip()
if not re.search(r"version 4\.35\.0\b",v):
    raise SystemExit(v)
print(v,flush=True)
source=Path("PrimeWindows.lean").read_bytes()
if re.search(rb'\b(sorry|admit|native_decide|axiom)\b|^import ',source,flags=re.M):
    raise SystemExit("unexpected dependency")
log=run([lean,"-j1","-DwarningAsError=true","PrimeWindows.lean"])
check("axioms.txt",log)
names=[]
for line in log.decode().splitlines():
    m=re.fullmatch("'([^']+)' depends on axioms: \\[(.*)\\]",line)
    if m:
        if set(m[2].split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise ValueError(line)
    else:
        m=re.fullmatch("'([^']+)' does not depend on any axioms",line)
        if not m: raise ValueError(line)
    names.append(m[1])
for n in ["prime_lift","discrepancy","comparison","relative_asymptotic","event_bound","relative_one","sharp_event","cell_energy","mass2_exact","pearson"]:
    if names.count("UniformDoubling."+n)!=1: raise ValueError(n)
print('PASS Lean',len(names),'dependency reports',sha(source),flush=True)
check("check.json",run([sys.executable,'-B','check.py']))
print("PASS independent integer replay including Pearson and endpoint controls")
