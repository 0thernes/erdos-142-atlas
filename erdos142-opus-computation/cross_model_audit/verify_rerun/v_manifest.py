# Verifier script (independent reproducibility check, 2026-11-29).
# Recomputes SHA-256 of every file listed in ../MANIFEST.sha256 and lists files present
# in the audit folder that the manifest does not cover.
import hashlib, os, sys, json

here = os.path.dirname(os.path.abspath(__file__))
audit = os.path.dirname(here)
man = os.path.join(audit, 'MANIFEST.sha256')
ok = bad = missing = 0
listed = set()
rows = []
with open(man, encoding='utf-8') as f:
    for line in f:
        line = line.rstrip('\n')
        if not line or line.startswith('#'):
            continue
        h, rel = line.split('  ', 1)
        p = os.path.normpath(os.path.join(audit, rel))
        listed.add(os.path.normcase(p))
        if not os.path.exists(p):
            missing += 1
            rows.append(('MISSING', rel))
            continue
        hh = hashlib.sha256(open(p, 'rb').read()).hexdigest()
        if hh == h:
            ok += 1
        else:
            bad += 1
            rows.append(('MISMATCH', rel, h, hh))
unlisted = []
for dp, dn, fn in os.walk(audit):
    for n in fn:
        p = os.path.normcase(os.path.join(dp, n))
        if p in listed or os.path.basename(p) == 'manifest.sha256':
            continue
        unlisted.append(os.path.relpath(os.path.join(dp, n), audit))
print(json.dumps({'ok': ok, 'mismatch': bad, 'missing': missing, 'problems': rows,
                  'unlisted_files': sorted(unlisted)}, indent=1))
