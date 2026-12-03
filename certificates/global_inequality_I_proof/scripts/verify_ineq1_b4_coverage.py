from fractions import Fraction as Q
from pathlib import Path
import sys
if hasattr(sys,'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
sys.path.insert(0,'/mnt/data')
import certify_I_over_b4_corrected as c0
import certify_I_over_b4_corrected_pairing_unlimited as c1

def verify(path,root,fun,depth_pos=5):
 rows=[]
 for line in Path(path).read_text().splitlines():
  if not line.strip():continue
  p=line.split()
  al,au,bl,bu=map(Q,p[:4]); dep=int(p[depth_pos])
  lb=fun(al,au,bl,bu)
  assert root[0]<=al<au<=root[1] and root[2]<=bl<bu<=root[3], (path,p)
  if lb<=0: raise RuntimeError(f'bad lower {path} {p} exact {lb}, dec {float(lb)}')
  rows.append((al,au,bl,bu,dep,lb))
 xs=sorted(set([root[0],root[1]]+[r[0] for r in rows]+[r[1] for r in rows]))
 for xl,xu in zip(xs,xs[1:]):
  mid=(xl+xu)/2; bs=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1]);cur=root[2]
  for bl,bu in bs:
   if bl!=cur:raise RuntimeError(f'gap {path} slab {xl,xu} at {cur}, next {bl}')
   cur=bu
  if cur!=root[3]:raise RuntimeError(f'endgap {path} slab {xl,xu} at {cur}, expected {root[3]}')
 print('PASS',Path(path).name,'leaves',len(rows),'maxdep',max(r[4] for r in rows),'minlb',float(min(r[5] for r in rows)))

verify('/mnt/data/ineq1_b4_corrected_01_100_leaves.txt',(Q(1,10),Q(100),Q(0),Q(1,20)),c0.H_lower)
verify('/mnt/data/ineq1_b4_pairing_leaves.txt',(Q(1,10),Q(100),Q(1,20),Q(1,10)),c1.H_lower)
