import copy,hashlib,json,tempfile,unittest
from pathlib import Path
from catalogue_contract import load_review
from capture_catalogue import diff,parse_rows
D=Path(__file__).resolve().parent
class Contract(unittest.TestCase):
    def setUp(self):
        self.snap=json.loads((D/'catalogue-snapshot.json').read_bytes())
        self.review=json.loads((D/'reviewed-evidence.json').read_bytes())
    def mutated(self,modify,rebind=True):
        snap,rev=copy.deepcopy(self.snap),copy.deepcopy(self.review);modify(snap,rev)
        with tempfile.TemporaryDirectory(prefix='atlas-contract-') as tmp:
            p=Path(tmp);raw=(json.dumps(snap,ensure_ascii=False)+'\n').encode()
            if rebind:rev['snapshotSha256']=hashlib.sha256(raw).hexdigest()
            (p/'catalogue-snapshot.json').write_bytes(raw)
            (p/'reviewed-evidence.json').write_text(json.dumps(rev),encoding='utf8')
            return load_review(p)
    def edit_claim(self,s,r,fn):
        x=r['claims'][0]
        row=next(y for y in s['tables']['4a']['rows'] if y['reference']==x['catalogueLabel'])
        fn(row);x['row']=copy.deepcopy(row)
    def test_current(self): self.assertEqual(len(load_review(D)[1]['claims']),3)
    def test_changed_snapshot_without_review(self):
        with self.assertRaisesRegex(ValueError,'not reviewed'):self.mutated(lambda s,r:s['catalogue'].update(commit='0'*40),False)
    def test_wrong_row(self):
        def mod(s,r):
            row=next(x for x in s['tables']['4a']['rows'] if x['reference']=='[Don2026-4a-var]')
            row['value']='wrong'
        with self.assertRaisesRegex(ValueError,'row differs'):self.mutated(mod)
    def test_decimal_substring_not_enough(self):
        with self.assertRaisesRegex(ValueError,'Exact displayed value'):
            self.mutated(lambda s,r:self.edit_claim(s,r,lambda x:x.update(value='12.230432363468*')))
    def test_star_removal(self):
        with self.assertRaisesRegex(ValueError,'Marker changed'):
            self.mutated(lambda s,r:self.edit_claim(s,r,lambda x:x.update(value='2.230432363468')))
    def test_direction_change(self):
        with self.assertRaisesRegex(ValueError,'Wrong direction'):
            self.mutated(lambda s,r:self.edit_claim(s,r,lambda x:x.update(direction='upper')))
    def test_repo_drift(self):
        with self.assertRaisesRegex(ValueError,'ownership map'):
            self.mutated(lambda s,r:r['roles']['machinery'].update(repo='unrelated-repo'))
    def test_false_merge(self):
        def mod(s,r):s['pullRequests']['1469']['state']='open';r['pullRequests']['1469']='open'
        with self.assertRaisesRegex(ValueError,'Merge not established'):self.mutated(mod)
    def test_status_promotion(self):
        with self.assertRaisesRegex(ValueError,'status promotion'):self.mutated(lambda s,r:r['claims'][0].update(marker='unstarred'))
    def test_unrelated_head(self):
        s=copy.deepcopy(self.snap);s['catalogue']['commit']='a'*40
        for t in s['tables'].values():t['url']=t['url'].replace(self.snap['catalogue']['commit'],'a'*40)
        r=diff(self.snap,s);self.assertTrue(r['headOnly']);self.assertFalse(r['material'])
    def test_table_blob_change(self):
        s=copy.deepcopy(self.snap);s['tables']['4c']['blob']='b'*40
        r=diff(self.snap,s);self.assertTrue(r['material']);self.assertIn('4c',r['tables'])
    def test_pr_merge_change(self):
        s=copy.deepcopy(self.snap);s['pullRequests']['1458']['state']='merged';self.assertTrue(diff(self.snap,s)['material'])
    def test_transient_mergeability(self):
        s=copy.deepcopy(self.snap);s['pullRequests']['1458']['mergeableState']='unknown'
        r=diff(self.snap,s);self.assertFalse(r['material']);self.assertFalse(r['operationalChanges'])
    def test_operational_change(self):
        s=copy.deepcopy(self.snap);s['pullRequests']['1458']['mergeableState']='clean'
        r=diff(self.snap,s);self.assertFalse(r['material']);self.assertIn('1458',r['operationalChanges'])
    def test_parse_direction(self):
        b=b"## Known upper bounds\n| $1$ | [a] | comment |\n## Known lower bounds\n| $0$ | [b] | comment |\n"
        a=parse_rows(b);self.assertEqual([x['direction'] for x in a],['upper','lower'])
    def test_optional_trailing_separator_and_escaped_pipe(self):
        b=b"## Known upper bounds\n| $1$ | [a] |\n## Known lower bounds\n| $\\|A\\|$ | [b] | comment"
        a=parse_rows(b)
        self.assertEqual([x['reference'] for x in a],['[a]','[b]'])
        self.assertEqual(a[1]['value'],r'$\|A\|$')
    def test_missing_direction(self):
        with self.assertRaisesRegex(ValueError,'Unclassified'):parse_rows(b"| $1$ | x | y |")
    def test_added_row_reported(self):
        s=copy.deepcopy(self.snap);s['tables']['4b']['blob']='f'*40
        row={'value':'$1$','reference':'[TEST]','lineSha256':'f'*64,'direction':'lower'};s['tables']['4b']['rows'].append(row)
        self.assertEqual(diff(self.snap,s)['tables']['4b']['added'],[row])
if __name__=='__main__':unittest.main(verbosity=2)
