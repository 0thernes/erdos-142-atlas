"""Public-portable read-only integrity check for the HTML snapshot.

Run from canonical atlas-suite:
  python check-super-atlas.py
  python check-super-atlas.py --head
Option --root validates a staged candidate against an atlas-suite checkout.
No network unless --head. Does not rewrite data or replace catalogue review.
"""
from pathlib import Path
from html.parser import HTMLParser
import argparse,hashlib,json,re,subprocess,sys,urllib.parse
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--html',type=Path,default=P/'Erdos-142-Super-Atlas.html')
ap.add_argument('--root',type=Path,default=P)
ap.add_argument('--head',action='store_true')
args=ap.parse_args();root=args.root.resolve();fail=[];checks=0
def ck(ok,msg):
 global checks
 checks+=1
 if not ok:fail.append(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def resolve(base,path):
 q=(base/path).resolve()
 if not q.is_relative_to(root):raise ValueError('path outside atlas-suite: '+str(path))
 return q
class Scan(HTMLParser):
 def __init__(self):super().__init__();self.links=[];self.ids=[]
 def handle_starttag(self,tag,attrs):
  d=dict(attrs)
  if 'id' in d:self.ids.append(d['id'])
  if tag=='a' and 'href' in d:self.links.append(d['href'])
s=args.html.read_text('utf8');p=Scan();p.feed(s)
m=re.search(r'<script type="application/json" id="atlasData">(.*?)</script>',s,re.S)
if not m:raise SystemExit('Missing structured snapshot data')
data=json.loads(m[1]);snapshot=data['snapshot']
ck(snapshot['publicationCandidate'] is True,'not public candidate data')
ck(len(p.ids)==len(set(p.ids)),'duplicate static IDs')
ck(not re.search(r'(?i)(?:[A-Z]:\\\\|\.\./Dot-|@gmail\.com|ghp_|@0thernes\.art)',s),'private path or credential-like text')
seen={}
for rec in data['evidence']:
 try:
  mf=resolve(root,rec['manifest']);artifact=resolve(root,rec['artifact'])
  ck(mf.is_file() and sha(mf)==rec['sha256'],rec['id']+' manifest hash')
  if mf not in seen:
   entries={}
   for line in mf.read_text('utf-8-sig').splitlines():
    if not line.strip():continue
    h,name=line.split(maxsplit=1);name=name.lstrip(' *');q=resolve(mf.parent,name)
    ck(q.is_file() and sha(q)==h.lower(),str(q.relative_to(root))+' source hash')
    entries[q]=h.lower()
   seen[mf]=entries
  ck(artifact in seen[mf],rec['id']+' artifact not bound by manifest')
 except (ValueError,FileNotFoundError) as e:fail.append(rec['id']+': '+str(e))
for href in p.links:
 u=urllib.parse.urlsplit(href)
 if href.startswith('#'):ck(href[1:] in p.ids,'broken static anchor '+href)
 elif u.scheme:ck(u.scheme=='https' and not u.username and not u.password,'unexpected external scheme '+href)
 else:
  try:ck(not u.netloc and resolve(root,urllib.parse.unquote(u.path)).is_file(),'missing public link '+href)
  except ValueError as e:fail.append(str(e))
if args.head:
 try:
  now=subprocess.check_output(['gh','api','repos/teorth/optimizationproblems/commits/main','--jq','.sha'],text=True).strip()
  ck(now==snapshot['catalogueCommit'],'STALE catalogue HEAD: '+now+' != '+snapshot['catalogueCommit'])
  head_status='checked: '+now
 except (OSError,subprocess.SubprocessError) as e:fail.append('HEAD check failed: '+str(e));head_status='unavailable'
else:head_status='not checked; offline integrity only'
print(json.dumps({'checks':checks,'failures':fail,'catalogueCommit':snapshot['catalogueCommit'],'catalogueHeadStatus':head_status,'htmlSha256':sha(args.html)},indent=2))
sys.exit(1 if fail else 0)
