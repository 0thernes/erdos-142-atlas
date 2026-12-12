"""Rebuild the paper's Lean modules in isolation with a pinned local Mathlib checkout.
Python 3.10+. Use --mathlib PATH where PATH includes .lake/build/lib/lean.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess as sp, sys, tempfile

base = Path(__file__).resolve().parent
revision = "56a005855ea17e0b0958f73ec801ae140b0a1679"
modules = ["GridStep","GridForced","GridMain","Lattice","GridLower","GapBudget","RunCost","Window","LowerLCM","Propagation","NoCover"]
standard = {"propext", "Quot.sound", "Classical.choice"}

def run(args, cwd, env=None):
    res = sp.run(args,cwd=cwd,env=env,encoding="utf8",errors="replace",
                 stdout=sp.PIPE,stderr=sp.STDOUT,timeout=1200)
    if res.returncode or re.search(r"(?im)\b(error|warning|sorryAx|ofReduceBool)\b",res.stdout):
        raise SystemExit(str(args) + "\n" + res.stdout)
    return res.stdout.strip()

def check(ok, msg):
    if not ok:
        raise SystemExit(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify(ml,sat,lean_only):
    check(run(["git","rev-parse","HEAD"],ml)==revision,"Unexpected Mathlib revision")
    tool = run(["lean","--version"],base)
    check("version 4.35.0," in tool,"Unexpected Lean version")
    paths = os.pathsep.join(str(q/".lake/build/lib/lean") for q in [ml, *sorted((ml/".lake/packages").iterdir())] if (q/".lake/build/lib/lean").is_dir())
    report = {"lean":tool, "mathlib":revision,"modules":{}}
    with tempfile.TemporaryDirectory(dir=base) as td:
        path=Path(td)
        (path/"lean-toolchain").write_bytes((base/"lean-toolchain").read_bytes())
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([td,paths]))
        for name in modules:
            f=base/(name+".lean")
            source=f.read_text(encoding="utf8")
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|ofReduceBool)\b",source),name+" forbidden token")
            (path/f.name).write_bytes(f.read_bytes())
            out=run(["lean","-j1","-o",name+".olean",f.name],path,env)
            roots=[x for x in out.splitlines() if x.startswith("'") and "axiom" in x]
            check(len(roots)==len(re.findall(r"^#print axioms ",source,re.M))>0,name+" missing reports")
            for line in roots:
                if "does not depend on any axioms" in line:
                    continue
                check(set(line.rsplit("[",1)[-1].rstrip("]").split(", "))<=standard,line)
            result=run(["leanchecker",name],path,env)
            report["modules"][name]={"sha256":sha(f),"axiom_reports":roots,
                                     "compile_exit":0,"leanchecker_exit":0,"checker":result}
            print(name,"passed",len(roots),"reports",file=sys.stderr,flush=True)
    if not lean_only:
        report["computations"] = {}
        for script in ["tests","SmallPrime","Census"] + (["SecondCheck","ClassCheck"] if sat else []):
            source = base / (script + ".py")
            answer = base / (script + ".txt")
            out = sp.check_output([sys.executable,"-X","utf8","-B",source.name], cwd=base,
                                  encoding="utf8", timeout=3600).strip()
            check(out==answer.read_text(encoding="utf8").strip(),script+" transcript mismatch")
            report["computations"][script] = {"source_sha256":sha(source),"transcript_sha256":sha(answer)}
            print(script,"passed",file=sys.stderr,flush=True)
    return report

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--mathlib",type=Path,required=True)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--sat",action="store_true",help="Also replay independent python-sat formulations")
    ap.add_argument("--lean-only",action="store_true")
    args=ap.parse_args()
    check(not (args.sat and args.lean_only),"Choose --sat or --lean-only")
    report=verify(args.mathlib.resolve(),args.sat,args.lean_only)
    payload=(json.dumps(report,indent=2,ensure_ascii=False)+"\n").encode("utf8")
    if args.output:
        args.output.write_bytes(payload)
    else:
        sys.stdout.buffer.write(payload)
