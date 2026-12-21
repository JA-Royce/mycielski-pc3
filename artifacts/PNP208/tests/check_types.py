"""Verify the reference hashes and the exact type strings fed to Lean."""
from pathlib import Path
import hashlib,json,re
d=Path(__file__).resolve().parents[1]
a=(d.parents[1]/'Lean/AuditPC.lean').read_text()
H=lambda s:hashlib.sha256(s).hexdigest()
for n in [751,752,753,756,758,761,763]:
 f,=(d/'sources').glob('L-pcx-%d.*.json'%n)
 x=json.loads(f.read_bytes())
 s=x['formal_statement']
 assert x['id']=='L-pcx-%d'%n
 assert 'sha256:'+H(s.encode())==x['statement_hash']
 assert 'example : '+s+' :=\n  PEqualNP.Outside.L_pcx_%d\n'%n in a
 print(x['id'],x['status'],H(s.encode()),'exact type verified')
assert H((d.parents[1]/'Lean/PEqualNP/Defs/ProofComplexityPC3.lean').read_bytes())=='ea824ed822b3603466ed20ddbb2787929d8c3373c84517730868aa3ad8286ce7'
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', '\n'.join(f.read_text() for f in (d.parents[1]/'Lean').glob('*208.lean')))
g, = (d.parent/'PNP209/data').glob('L-pcx-762.*.json')
v = json.loads(g.read_bytes())
stmt = v['formal_statement']
assert v['id']=='L-pcx-762' and v['statement_hash']=='sha256:'+H(stmt.encode())
assert 'example : '+stmt+' :=\n  PEqualNP.Outside.L_pcx_762' in (d.parents[1]/'Lean/Audit209.lean').read_text()
print('PC3 reference definitions and L-pcx-762 verified')
