"""Replay Lean and leanchecker sequentially in a clean directory. Python >=3.10."""
from pathlib import Path
import tempfile, os, subprocess, sys, re, json, hashlib

base=Path(__file__).resolve().parent
os.chdir(base)
def invoke(args,env=None):
    p=subprocess.run(args,encoding="utf8",errors="replace",stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,timeout=2400,env=env)
    if p.returncode or re.search(r'(?i)\b(error|warning|sorryAx|ofReduceBool)\b',p.stdout):
        raise SystemExit(str(args)+" failed\n"+p.stdout)
    return p.stdout.strip()

def digest(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()

def main():
    if not __debug__:
        raise SystemExit('Do not run with optimizations')
    v=invoke(['lean','--version'])
    if 'version 4.35.0,' not in v:
        raise SystemExit(v)
    result={'lean':v, 'files':{}}
    with tempfile.TemporaryDirectory() as d:
        for name,expected in [('Radix',9),('Higher',6),('Twelve',8),('LogTransfer',3)]:
            src=name+'.lean'
            code=Path(src).read_text(encoding='utf8')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool)\b',code):
                raise SystemExit('Review forbidden token in '+src)
            out=invoke(['lean','-j1','-o',str(Path(d)/(name+'.olean')),src],dict(os.environ,LEAN_PATH=d))
            roots=[x for x in out.splitlines() if x.startswith("'") and 'axiom' in x]
            if len(roots)!=expected:
                raise SystemExit(src+' unexpected roots\n'+out)
            for line in roots:
                if 'does not depend on any axioms' in line:
                    continue
                names=set(line.rsplit('[',1)[-1].rstrip(']').split(', '))
                if names-{'propext','Classical.choice','Quot.sound'}:
                    raise SystemExit(line)
            k=invoke(['leanchecker',name],dict(os.environ,LEAN_PATH=d))
            result['files'][src]={'sha256':digest(src),'compiler_exit':0,'leanchecker_exit':0,
                                  'axiom_reports':roots,'checker':k}
    cert=json.loads(invoke([sys.executable,'verify_digits.py']))
    result['digits']=cert
    result['overlap']=invoke([sys.executable,'audit/overlaps.py'])
    print(json.dumps(result,indent=2,ensure_ascii=False))

if __name__=="__main__":
    main()
