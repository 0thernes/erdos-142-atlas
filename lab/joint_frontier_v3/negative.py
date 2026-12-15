"""Negative control on the base-five admissibility check in a temporary copy."""
import subprocess,tempfile
from pathlib import Path

base=Path(__file__).resolve().parent
src=(base/'Radix.lean').read_text(encoding='utf8')
valid='def G4 : List Nat := [1,2,3]'
if src.count(valid)!=1:
    raise SystemExit('Unexpected alphabet declaration')
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/'lean-toolchain').write_bytes((base/'lean-toolchain').read_bytes())
    (p/'Mutant.lean').write_text(src.replace(valid,valid.replace('[1,','[0,')),encoding='utf8')
    r=subprocess.run(['lean','-j1','Mutant.lean'],cwd=p,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding='utf8',errors='replace',timeout=240)
    if r.returncode!=1 or 'baseTest 4 5 G4 = true' not in r.stdout or 'is false' not in r.stdout:
        raise SystemExit('Unexpected outcome\n'+r.stdout)
    print("Expected failure confirmed at baseTest 4 5 G4 for the mutation 1 -> 0.")
