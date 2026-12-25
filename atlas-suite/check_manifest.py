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
    return ''.join(h+'  '+n+'\n' for n,h in out.items()).encode()
def main():
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group(required=True);g.add_argument('--check',action='store_true');g.add_argument('--write',action='store_true');a=ap.parse_args()
    b=expected();p=D/'SHA256SUMS'
    if a.check:
        if p.read_bytes()!=b:raise SystemExit('Suite manifest stale')
    else:p.write_bytes(b)
    print('Verified',len(b.splitlines()),'exact Git-index suite members')
if __name__=='__main__':main()
