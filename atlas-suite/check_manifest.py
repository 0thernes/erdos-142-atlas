"""Verify or write the suite manifest from the Git index, not untracked local material."""
from pathlib import Path
import hashlib,subprocess,argparse
D=Path(__file__).resolve().parent
R=D.parent
def expected():
    names=subprocess.check_output(['git','-C',str(R),'ls-files','-z','--','atlas-suite/']).decode().strip('\0').split('\0')
    if not names or len(set(names))!=len(names):raise ValueError('invalid tracked paths')
    out={}
    for n in sorted(names):
        if n=='atlas-suite/SHA256SUMS':continue
        p=(R/n).resolve()
        if not p.is_relative_to(D) or not p.is_file():raise ValueError('unsafe or missing path: '+n)
        # Compare against Git index bytes too, so a local CRLF conversion cannot silently seal a different payload.
        raw=subprocess.check_output(['git','-C',str(R),'show',':'+n])
        if raw!=p.read_bytes():raise ValueError('tracked bytes differ: '+n)
        out[n.removeprefix('atlas-suite/')]=hashlib.sha256(raw).hexdigest()
    # Pages must be reproducible from a clean clone. Reject any packet member
    # omitted by ignore rules even if it exists in a contributor's working tree.
    packets=D/'proof-packets'
    for manifest in sorted(packets.glob('*/SHA256SUMS')):
        key=manifest.relative_to(D).as_posix()
        if key not in out:raise ValueError('untracked proof packet manifest: '+key)
        seen=set()
        for line in manifest.read_text(encoding='utf8').splitlines():
            digest,name=line.split('  ',1)
            member=(manifest.parent/name).resolve()
            if not member.is_relative_to(manifest.parent.resolve()):
                raise ValueError('unsafe proof packet path: '+name)
            rel=member.relative_to(D).as_posix()
            if rel in seen or out.get(rel)!=digest:
                raise ValueError('untracked, duplicate or mismatched proof packet member: '+rel)
            seen.add(rel)
    return ''.join(h+'  '+n+'\n' for n,h in out.items()).encode()
def main():
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group(required=True);g.add_argument('--check',action='store_true');g.add_argument('--write',action='store_true');a=ap.parse_args()
    b=expected();p=D/'SHA256SUMS'
    if a.check:
        if p.read_bytes()!=b:raise SystemExit('Suite manifest stale')
    else:p.write_bytes(b)
    print('Verified',len(b.splitlines()),'exact Git-index suite members')
if __name__=='__main__':main()
