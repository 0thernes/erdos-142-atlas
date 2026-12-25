from pathlib import Path
import hashlib,json,re,subprocess,sys,unittest
from html.parser import HTMLParser
from urllib.parse import urlsplit
D=Path(__file__).resolve().parent
class Doc(HTMLParser):
    def __init__(self,t):super().__init__();self.links=[];self.ids=[];self.feed(t)
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if 'href' in a:self.links.append(a['href'])
        if 'id' in a:self.ids.append(a['id'])
class Audit(unittest.TestCase):
    def setUp(self):self.d=json.loads((D/'ledger.json').read_text(encoding='utf8'));self.names=['index.html','machinery.html','obstruction.html','isr.html','triple.html','ledger.json']
    def test_source_pin(self):self.assertEqual(self.d['sourceSnapshotSha256'],hashlib.sha256((D/'catalogue-snapshot.json').read_bytes()).hexdigest())
    def test_status(self):
        self.assertEqual([x['value'] for x in self.d['claims']],['2.230432363468','0.758076596813','2.505331884734'])
        self.assertTrue(all(x['marker']=='starred' for x in self.d['claims']))
        self.assertEqual(self.d['pullRequests']['1466']['state'],'merged')
        self.assertEqual(self.d['pullRequests']['1469']['state'],'merged')
        self.assertEqual(self.d['pullRequests']['1458']['state'],'open')
    def test_roles(self):
        self.assertEqual(len({r['repo'] for r in self.d['roles'].values()}),4)
        self.assertEqual(set(self.d['roles']),{'machinery','obstruction','isr','triple'})
    def test_boundary(self):
        for n in self.names:
            t=(D/n).read_text(encoding='utf8')
            self.assertIsNone(re.search(r'[A-Za-z]:\\(?:[^\\]+\\)+',t),n)
            for bad in ['access_token','dpapi','private numerical trial']:
                self.assertNotIn(bad,t,n)
    def test_local_links(self):
        for n in self.names[:-1]:
            d=Doc((D/n).read_text(encoding='utf8'))
            self.assertEqual(len(d.ids),len(set(d.ids)))
            for l in d.links:
                u=urlsplit(l)
                if u.scheme:self.assertEqual(u.scheme,'https')
                else:self.assertTrue((D/u.path).is_file(),l)
    def test_shared_projection(self):
        for k in self.d['roles']:
            p=(D/'roles'/k/'index.html').read_text(encoding='utf8')
            for x in self.d['claims']:self.assertIn(x['value'],p)
            self.assertIn(self.d['catalogue']['commit'],p)
            for n in ['README.md','index.html']:
                self.assertIn(hashlib.sha256((D/'roles'/k/n).read_bytes()).hexdigest()+'  '+n,(D/'roles'/k/'SHA256SUMS').read_text())
    def test_proof_packets_git_bound(self):
        root=D.parent
        tracked=set(subprocess.check_output(['git','-C',str(root),'ls-files','-z','--','atlas-suite/proof-packets/']).decode().split('\0'))
        idx=json.loads((D/'proof-packets'/'index.json').read_text(encoding='utf8'))
        count=0
        for packet in idx['packets']:
            group=D/'proof-packets'/packet['slug']
            man=group/'SHA256SUMS'
            self.assertIn(man.relative_to(root).as_posix(),tracked)
            self.assertEqual(hashlib.sha256(man.read_bytes()).hexdigest(),packet['manifestSha256'])
            lines=man.read_text(encoding='utf8').splitlines()
            self.assertEqual(len(lines),packet['members'])
            for row in lines:
                digest,rel=row.split('  ',1)
                path=(group/rel).resolve()
                self.assertTrue(path.is_relative_to(group.resolve()))
                self.assertIn(path.relative_to(root).as_posix(),tracked)
                self.assertEqual(hashlib.sha256(path.read_bytes()).hexdigest(),digest)
                count+=1
        self.assertGreater(count,0)
    def test_super_atlas_integrity(self):
        out=subprocess.run([sys.executable,str(D/'check-super-atlas.py')],check=True,capture_output=True,text=True)
        receipt=json.loads(out.stdout)
        self.assertEqual(receipt['failures'],[])
        self.assertEqual(receipt['catalogueCommit'],self.d['catalogue']['commit'])
        self.assertGreater(receipt['checks'],100)
        self.assertIn('Erdos-142-Super-Atlas.html',Doc((D/'index.html').read_text(encoding='utf8')).links)
    def test_deterministic(self):
        h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
        files=[D/n for n in self.names]+[p for p in (D/'roles').rglob('*') if p.is_file()]
        old={p:h(p) for p in files}
        for script in ['build_suite.py','build_roles.py']:subprocess.run([sys.executable,str(D/script)],check=True,capture_output=True)
        self.assertEqual(old,{p:h(p) for p in files})
if __name__=='__main__':unittest.main(verbosity=2)
