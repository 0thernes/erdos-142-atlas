"""Recreate the six-checker receipt for the SP-13 proof. No network access."""
import datetime, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGETS = ['Probe.' + name for name in ('sharp','distinguish','suffix','recover','separate',
    'Count.normalize','Count.decode_lang','Count.unbounded','Count.state_count',
    'Count.recognition','Count.antichain')]
ALLOWED = {'propext','Classical.choice','Quot.sound'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(value,why):
    if not value:
        raise RuntimeError(why)

def audit(build):
    home = Path(os.environ.get('ELAN_HOME', Path.home()/'.elan'))
    prefix = Path(os.environ.get('PROBE_TOOLCHAIN', home/'toolchains/leanprover--lean4---v4.35.0'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[build,prefix/'lib/lean'])),
               PATH=str(prefix/'bin')+os.pathsep+os.environ['PATH'])
    source = (ROOT/'Probe.lean').read_bytes()
    require(not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe)\b',source),'unexpected trust shortcut')
    (build/'Probe.lean').write_bytes(source)
    receipt = dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),source_sha256=sha(source),
                   targets=TARGETS,checks=[])
    def invoke(name,*args,reject=False):
        tool = shutil.which(name,path=env['PATH'])
        require(tool,name+' missing')
        p = subprocess.run([tool,*args],env=env,cwd=build,capture_output=True,timeout=900)
        output = (p.stdout if name!='leanexport' else b'')+p.stderr
        text = output.decode('utf8','replace').strip().replace(str(build),'.')
        print(name,p.returncode,text[:450],flush=True)
        receipt['checks'].append(dict(tool=name,sha256=sha(Path(tool).read_bytes()),exit=p.returncode,
                                      text=text[:1300],negative=reject))
        require((p.returncode==1 if reject else p.returncode==0),name+' unexpected exit')
        return p.stdout
    require(b'version 4.35.0' in invoke('lean','--version'),'wrong version')
    ax=invoke('lean','-j1','-DwarningAsError=true','-o','Probe.olean','Probe.lean').decode()
    for target in TARGETS:
        m=re.search("'"+re.escape(target)+r"' depends on axioms: \[(.*?)\]",ax)
        require(m and set(m[1].split(', '))<=ALLOWED,'unverified axiom list '+target)
    for checker in ('leanchecker','leanchecker-paranoid'):
        invoke(checker,'--fresh','Probe')
    export=invoke('leanexport','Probe','--',*TARGETS)
    require(len(export)>1000,'empty export')
    receipt['export_sha256']=sha(export)
    receipt['export_bytes']=len(export)
    file=build/'proof.ndjson'
    file.write_bytes(export)
    for checker in ('con-leche','con-ron'):
        invoke(checker,'proof.ndjson')
        require(re.search(r'accepted [1-9][0-9]* declarations',receipt['checks'][-1]['text']),checker+' acceptance')
    config=dict(export_file_path='proof.ndjson',use_stdin=False,permitted_axioms=sorted(ALLOWED),
                unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
                pp_decl_names=[],pp_options={'all':False},pp_to_stdout=True,print_success_message=True)
    (build/'nanoda.json').write_text(json.dumps(config),encoding='utf8')
    invoke('nanoda_bin','nanoda.json')
    msg=receipt['checks'][-1]['text']
    require(re.search(r'Checked [1-9][0-9]* declarations with no errors\s*$',msg),'missing clean Nanoda result')
    require(set(re.findall(r'^axiom ([A-Za-z]+(?:\.[A-Za-z]+)*)',msg,re.M))==ALLOWED,'Nanoda axioms')
    variants = [
        ('Narrow', 'Reads n D w ↔ w ≤ n*(D-w)', 'Reads n D w ↔ w < n*(D-w)'),
        ('TooFew', 'I n D ((n+1)*D) ≤ M n D hd ^ (n+3)', 'I n D ((n+1)*D) ≤ M n D hd ^ 1'),
        ('AllTails', '∀ G, Minimal n D w S G ↔ Minimal n D w T G',
                     '∀ G, Tail n D w S G ↔ Tail n D w T G')]
    for name,original,mutant in variants:
        require(source.count(original.encode())==1, name+' must modify exactly one occurrence')
        bad=source.replace(original.encode(),mutant.encode()).split(b'#print axioms')[0]
        file=build/(name+'.lean')
        file.write_bytes(bad)
        invoke('lean','-j1','-DwarningAsError=true',file.name,reject=True)
        entry=receipt['checks'][-1]
        entry.update(control=name,variant_sha256=sha(bad))
        msg=entry['text'].lower()
        require('mismatch' in msg and 'unexpected token' not in msg,name+' not rejected by type checking')
    require(source==(ROOT/'Probe.lean').read_bytes(),'source changed')
    (ROOT/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8',newline='\n')

if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        audit(Path(tmp))
