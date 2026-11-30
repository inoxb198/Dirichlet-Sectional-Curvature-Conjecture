from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,'/mnt/data')
import certify_ineq1_mid100 as c
for fn,root in [
 ('ineq1_a005_01_b01_100_leaves.txt',(Q(1,20),Q(1,10),Q(1,10),Q(100))),
 ('ineq1_square005_01_leaves.txt',(Q(1,20),Q(1,10),Q(1,20),Q(1,10))),
]:
 rows=[]
 for line in Path('/mnt/data/'+fn).read_text().splitlines():
  if not line.strip() or line.startswith('#') or line.startswith('All accepted'): continue
  p=line.split(); al,au,bl,bu=map(Q,p[:4]); dep=int(p[4])
  assert root[0]<=al<au<=root[1] and root[2]<=bl<bu<=root[3], (fn,p)
  lb=c.I_lower(al,au,bl,bu)
  assert lb>0,(fn,p,float(lb))
  rows.append((al,au,bl,bu,dep,lb))
 xs=sorted({root[0],root[1]}|{r[0] for r in rows}|{r[1] for r in rows})
 for xl,xu in zip(xs,xs[1:]):
  mid=(xl+xu)/2; bs=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1]); cur=root[2]
  for bl,bu in bs:
   assert bl==cur,(fn,'gap',xl,xu,cur,bl);cur=bu
  assert cur==root[3],(fn,'end gap',xl,xu,cur)
 print('PASS',fn,'leaves',len(rows),'maxdepth',max(r[4] for r in rows),'minlb',float(min(r[5] for r in rows)))
