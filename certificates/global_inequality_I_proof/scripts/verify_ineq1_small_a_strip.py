from fractions import Fraction as Q
from pathlib import Path
from collections import defaultdict
src=Path('/mnt/data/certify_ineq1_small_a_strip.py').read_text()
ns={}
exec(src.split('# Split the compact b domain')[0],ns)
lb=ns['lb']
cases=[('ineq1_small_a_01_1_leaves.txt',(Q(0),Q(1,20),Q(1,10),Q(1))),('ineq1_small_a_1_10_leaves.txt',(Q(0),Q(1,20),Q(1),Q(10))),('ineq1_small_a_10_100_leaves.txt',(Q(0),Q(1,20),Q(10),Q(100)))]
for name,root in cases:
 rows=[]
 for line in Path('/mnt/data/'+name).read_text().splitlines():
  if not line.strip(): continue
  p=line.split(); al,au,bl,bu=map(Q,p[:4]); dep=int(p[4])
  assert root[0]<=al<au<=root[1] and root[2]<=bl<bu<=root[3], (name,p)
  x=lb(al,au,bl,bu)
  assert x>0,(name,p,float(x))
  rows.append((al,au,bl,bu,dep,x))
 xs=sorted({root[0],root[1]}|{r[0] for r in rows}|{r[1] for r in rows})
 for xl,xu in zip(xs,xs[1:]):
  mid=(xl+xu)/2; bs=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1]);cur=root[2]
  for bl,bu in bs:
   assert bl==cur,(name,'gap/overlap',xl,xu,cur,bl)
   cur=bu
  assert cur==root[3],(name,'end gap',xl,xu,cur,root[3])
 print('PASS',name,'leaves',len(rows),'maxdepth',max(r[4] for r in rows),'minlb',float(min(r[5] for r in rows)))
