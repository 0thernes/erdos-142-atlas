"""Build the integer comparisons with Lean 4.35.0, using only standard Python."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess, tempfile, sys, re, time

HERE=Path(__file__).resolve().parent
REV='56a005855ea17e0b0958f73ec801ae140b0a1679'
HASHES={'UniformVariation':'b6507b7c141dbbf2664223c30369e2c9c57bb032890fc2819d57eeb40b472b89',
        'PrimeBlocks':'c522ba175964bb6b8462bbde202a91fa7d96d694160d03f8969d5115544fb283',
        'Mathlib.Tactic.NormNum.Prime':'297b67690a57f171d3a63e1ad7aea3bcbd244aa42ec092d71aeb5367f663b211',
        'Mathlib.NumberTheory.Bertrand':'7eab7ffd816cf6ec845b9641ed693724b51549b8ef344d4c5e04725688a8f190'}
CHECKS={'HalfPrime':['trim','localBound'],'Remainder':['remainder'],
        'Endpoint':['endpoint'],'Internal':['uniform','recover']}

def require(ok,reason):
    if not ok:raise RuntimeError(reason)

def source_hash(name, data):
    # These two upstream Git blobs use LF. Recognize a full Windows checkout
    # only when every newline is CRLF and there is no other carriage return.
    if name.startswith('Mathlib.') and b'\r' in data:
        lf = data.replace(b'\r\n', b'\n')
        if b'\r' not in lf and lf.replace(b'\n', b'\r\n') == data:
            data = lf
    return hashlib.sha256(data).hexdigest()

def artifacts(out,name):
    return [[str(out/(name+'.'+s)) for s in suffixes] for suffixes in
        (('olean','olean.server','olean.private'),('ir.sig','ir'))]

def replay(a,out):
    m=a.mathlib.resolve()
    rev=subprocess.check_output(['git','-C',str(m),'rev-parse','HEAD'],text=True).strip()
    require(rev==REV,'mathlib revision mismatch')
    paths=[out]
    for cache in ([a.overlay.resolve()] if a.overlay else [])+[m]:
        paths.append(cache/'.lake/build/lib/lean')
        paths.extend(sorted(d for d in (cache/'.lake/packages').glob('*/.lake/build/lib/lean') if d.is_dir()))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1',
             ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0',TEMP=str(out),TMP=str(out))
    version=subprocess.check_output([a.lean,'--version'],env=env,text=True)
    require('version 4.35.0' in version,version)
    print(version.strip(),flush=True)
    deps={}
    results={}
    for name in ['UniformVariation','PrimeBlocks','HalfPrime','Remainder','Endpoint',
                 'Mathlib.Tactic.NormNum.Prime','Mathlib.NumberTheory.Bertrand','Internal']:
        lib=name.startswith('Mathlib.')
        base=m if lib else HERE
        if not lib and name in HASHES and not (base/(name+'.lean')).is_file():
            sub='uniform_variation' if name=='UniformVariation' else 'prime_block_doubling'
            base=(a.lab or HERE.parent)/sub
        rel=name.replace('.','/')+'.lean'
        data=(base/rel).read_bytes()
        sha=source_hash(name, data)
        if name in HASHES: require(sha==HASHES[name],f'{name} changed, check LF line endings and revision')
        if name in CHECKS:
            require(not re.search(rb'\b(sorry|admit|axiom|native_decide)\b',data),name)
        args=[a.lean,'-j1','-o',str(out/(name+'.olean'))]
        if lib or name=='Internal':
            setup=out/(name+'.setup.json')
            setup.write_text(json.dumps(dict(name=name,isModule=lib,importArts=deps,
                                             dynlibs=[],plugins=[],options={})),encoding='utf-8')
            args.extend(['--setup',str(setup)])
        if not lib:args.append('-DwarningAsError=true')
        print('Building',name,sha,flush=True)
        for attempt in range(4):
            p=subprocess.run(args+[rel],cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            msg=p.stdout.decode('utf-8',errors='replace')
            if p.returncode==0 or 'failed to read file' not in msg or attempt==3:break
            print('Retry after read error',msg[:240],flush=True)
            time.sleep(15*(attempt+1))
        if p.returncode:print(msg,flush=True)
        require(p.returncode==0 and 'sorryAx' not in msg,name+' failed')
        if lib:deps[name]=artifacts(out,name)
        results[name]=dict(sha256=sha)
        for thm in CHECKS.get(name,[]):
            key='HalfPrime.'+thm
            hit=re.search(re.escape("'"+key+"' depends on axioms: [")+r'([^\]]*)\]',msg)
            require(hit and set(hit[1].split(', '))=={'propext','Classical.choice','Quot.sound'},key+' missing or unexpected axioms')
            results[name][thm]=hit[1]
            print(hit[0],flush=True)
    subprocess.run([sys.executable,'-B',str(HERE/'test_half_prime.py')],check=True)
    actual = dict(lean=version.strip(), mathlib=rev, modules=results)
    reference = json.loads((HERE / 'replay.json').read_text(encoding='utf-8'))
    for field in ('mathlib', 'modules'):
        require(actual[field] == reference[field], 'reference mismatch in ' + field)
    if a.receipt:
        with a.receipt.open('x', encoding='utf-8', newline='\n') as output:
            output.write(json.dumps(actual, indent=2) + '\n')
    print('PASS: eight modules built, six axiom reports verified and finite tests passed.')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--mathlib',required=True,type=Path)
    p.add_argument('--overlay',type=Path,help='Optional matching Mathlib checkout with supplemental cached modules')
    p.add_argument('--lean',default='lean')
    p.add_argument('--lab',type=Path)
    p.add_argument('--scratch',type=Path,default=HERE)
    p.add_argument('--receipt',type=Path)
    args=p.parse_args()
    if args.receipt and args.receipt.exists():
        p.error('choose a new receipt path, existing files are preserved')
    with tempfile.TemporaryDirectory(prefix='half-prime-',dir=args.scratch.resolve()) as work:
        replay(args,Path(work))
if __name__=='__main__':main()
