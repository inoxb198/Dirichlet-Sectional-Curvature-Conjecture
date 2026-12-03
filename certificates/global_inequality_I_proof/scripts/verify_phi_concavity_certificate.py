from fractions import Fraction as F
from pathlib import Path
src=Path('/mnt/data/certify_phi_concavity.py').read_text()
ns={}
exec(src.split('start=time.time(); st=[0,None,0];print(\'start\',flush=True)')[0],ns)
numup=ns['numerator_upper']
rows=[]
for line in Path('/mnt/data/phi_concavity_leaves.txt').read_text().splitlines():
 if not line.strip(): continue
 l,u,dep=line.split(); l=F(l);u=F(u);dep=int(dep)
 assert F(1,20)<=l<u<=10
 up=numup(l,u)
 assert up<0,(l,u,float(up))
 rows.append((l,u,dep,up))
rows.sort()
cur=F(1,20)
for l,u,d,v in rows:
 assert l==cur,('gap',cur,l)
 cur=u
assert cur==10
print('PASS phi concavity interval certificate')
print('leaves',len(rows),'max depth',max(r[2] for r in rows),'max certified numerator upper',float(max(r[3] for r in rows)))
