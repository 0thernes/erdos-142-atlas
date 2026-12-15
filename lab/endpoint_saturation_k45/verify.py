# SPDX-License-Identifier: MIT OR Apache-2.0
"""Independent release replay. Python 3.9+, Node.js, Lean 4.35.0 and optional Tectonic."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path
root=Path(os.path.abspath(__file__)).parent
def run(args,cwd):
    p=subprocess.run(args,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=600)
    out=p.stdout.decode('utf8',errors='replace')
    print(out,flush=True)
    if p.returncode: raise SystemExit(p.returncode)
    return out
def check(cond,why):
    if not cond: raise SystemExit(why)
def swh(kind,data):
    return hashlib.sha1(kind.encode()+b' '+str(len(data)).encode()+b'\0'+data).hexdigest()
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--pdf',action='store_true')
    args=p.parse_args()
    manifest=root/'Endpoint142-manifest.json'
    if manifest.exists():
        d=json.loads(manifest.read_text(encoding='utf8'))
        tree=b''
        names=[entry['filename'] for entry in d['files']]
        check(names==sorted(set(names)),'file order or duplicate')
        for f in d['files']:
            name=f['filename']
            check(re.fullmatch(r'[A-Za-z0-9_.-]+',name) and name not in ['.','..'],'bad path')
            data=(root/name).read_bytes()
            key=swh('blob',data)
            check('swh:1:cnt:'+key==f['swhid'] and len(data)==f['bytes'] and
              hashlib.sha256(data).hexdigest()==f['sha256'],'changed file '+name)
            tree+=b'100644 '+name.encode()+b'\0'+bytes.fromhex(key)
        check('swh:1:dir:'+swh('tree',tree)==d['directory_swhid'],'directory mismatch')
        print('Manifest OK',d['directory_swhid'])
    with tempfile.TemporaryDirectory(prefix='endpoint142-') as wd:
        for f in ['Endpoint142.tex','Endpoint142.lean','EndpointCheck.mjs','Review142.mjs','verify_three_halves.js','verify_endpoint_lift.js']:
            shutil.copyfile(root/f,Path(wd)/f)
        tex=(Path(wd)/'Endpoint142.tex').read_text(encoding='utf8')
        lean=(Path(wd)/'Endpoint142.lean').read_text(encoding='utf8')
        rows=re.findall(r'^([45]) & (\d+) & (\d+) & (\d+) & \\texttt\{([0-9a-f]+)\}',tex,re.M)
        checks=re.findall(r'^theorem row(\d+) : TopRow (\d+) (\d+) (\d+) (\d+) (\d+) :=\s+certifyTop (\[.*?\]) (\[.*?\]) ',lean,re.M)
        check(len(rows)==len(checks)==47,'row count mismatch')
        for line,(a,b) in enumerate(zip(rows,checks)):
            k,l,r,w,mask=a
            number,K,L,R,P,Q,A,D=b
            check([k,l,r]==[K,L,R] and str(line)==number,'row bounds differ')
            check((P,Q)==(('15','22') if k=='4' else ('11','14')),'wrong comparison')
            digits=json.loads(A)
            steps=json.loads(D)
            check(len(digits)==int(w) and sum(1<<i for i in digits)==int(mask,16),'mask mismatch')
            check(len(steps)==int(r)+1,'step count')
            for x,d in enumerate(steps):
                check(x in digits or (d and all(x+i*d in digits for i in range(1,int(k)))),'coverage error')
        print('All 47 printed masks match Lean witnesses.')
        G=set(json.loads(re.search(r'def G5 : List Nat := (\[.*?\])',lean).group(1)))
        starts={d:[a for a in range(45) if all((a+i*d)%45 in G for i in range(4))]
             for d in range(1,23)}
        starts={d:v for d,v in starts.items() if v}
        ds=re.findall(r'^d&([0-9&]+)',tex,re.M)
        ts=re.findall(r'^T_d&(.+)',tex,re.M)
        check(len(ds)==len(ts)==2,'missing intersection table')
        printed={}
        for heads,entries in zip(ds,ts):
            keys=[int(x) for x in heads.split('&')]
            vals=re.findall(r'\\\{([\d,]+)\\\}',entries)
            check(len(keys)==len(vals)==5,'column count')
            for key,val in zip(keys,vals):
                printed[key]=[int(x) for x in val.split(',')]
        check(printed==starts,'four-term intersection table')
        check(all((a+4*d)%45 not in G for d,aa in starts.items() for a in aa),'five-term AP')
        print('Radix-45 intersection table verified.')
        run(['node','--version'],wd)
        for f in ['EndpointCheck.mjs','Review142.mjs']:
            check('PASS' in run(['node',f],wd),'missing test result')
        for historic in ['verify_endpoint_lift.js','verify_three_halves.js']:
            q=subprocess.run(['node',historic],cwd=wd,stdout=subprocess.PIPE,check=True,timeout=600)
            records=json.loads(q.stdout)
            check([r['k'] for r in records]==[4,5],'earlier project check')
            print(historic,'passed', [r['constant'] for r in records])
        v=run([args.lean,'--version'],wd)
        check('version 4.35.0,' in v,'use Lean 4.35.0')
        s=run([args.lean,'-DwarningAsError=true','Endpoint142.lean','-o','Endpoint142.olean'],wd)
        for theorem in ['four','five','fourPowers','fivePowers','fourPrefactor','fivePrefactor']:
            check("'Endpoint142."+theorem+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in s,'unexpected dependencies '+theorem)
        check("'Endpoint142.comparisons' does not depend on any axioms" in s,'power check failed')
        if args.pdf:
            run(['tectonic','--keep-logs','Endpoint142.tex'],wd)
            log=(Path(wd)/'Endpoint142.log').read_text('utf8', errors='replace')
            check(not re.search(r'Overfull|Underfull|LaTeX Warning:|Package .+? Warning:',log),'check TeX log')
            check((Path(wd)/'Endpoint142.pdf').stat().st_size>0,'no PDF')
        print('Replay passed')
if __name__=='__main__': main()
