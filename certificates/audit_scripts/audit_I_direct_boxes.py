"""Independent exact-fraction verifier for direct-I box certificates.
No import of the producer's `I_lower` function is used.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
N=20; P=2
BERN={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
def rising(m,j):
 z=1
 for k in range(j): z*=m+k
 return z
def em(y,m):
 z=F(1,(m-1)*y**(m-1))+F(1,2*y**m)
 for r in range(1,P+1): z+=BERN[2*r]*F(rising(m,2*r-1),factorial(2*r))/y**(m+2*r-1)
 nxt=BERN[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2))/y**(m+2*P+1)
 assert nxt>0
 return z,z+nxt
@lru_cache(None)
def S(x,m):
 p=sum((F(1,(x+k)**m) for k in range(N)),F(0));lo,hi=em(x+N,m);return p+lo,p+hi
@lru_cache(None)
def f(x):
 lo,hi=S(x,2);return F(1,hi),F(1,lo)
@lru_cache(None)
def ph(x):
 l2,u2=S(x,2);l3,u3=S(x,3);return 2*l3/u2**2,2*u3/l2**2
def bound(al,au,bl,bu):
 D=f(al+bl)[0]-f(al)[1]-f(bl)[1]
 if D<=0:return None
 gap=ph(au+bu)[1]-ph(bl)[0]
 if gap<0:return None
 return D**2-ph(au)[1]*f(bu)[1]*gap

def load(path, root):
 rows=[]
 for no,line in enumerate(Path(path).read_text().splitlines(),1):
  if not line.strip() or line.lstrip().startswith('#') or line.startswith('All accepted'):continue
  p=line.split()
  al,au,bl,bu=map(F,p[:4]); dep=int(p[4])
  assert root[0]<=al<au<=root[1] and root[2]<=bl<bu<=root[3],(path,no,p)
  lb=bound(al,au,bl,bu)
  assert lb is not None and lb>0,(path,no,p,None if lb is None else float(lb))
  rows.append((al,au,bl,bu,dep,lb))
 assert rows
 # Sweep all x-slabs using start/end events; on each slab active rectangles must tile b.
 endpoints=sorted({root[0],root[1]}|{r[0] for r in rows}|{r[1] for r in rows})
 starts={}; ends={}
 for idx,r in enumerate(rows):
  starts.setdefault(r[0],[]).append(idx);ends.setdefault(r[1],[]).append(idx)
 active=set()
 for k,(x0,x1) in enumerate(zip(endpoints,endpoints[1:])):
  for i in ends.get(x0,[]): active.discard(i)
  for i in starts.get(x0,[]): active.add(i)
  assert x0<x1
  intervals=sorted((rows[i][2],rows[i][3]) for i in active)
  cur=root[2]
  for lo,hi in intervals:
   assert lo==cur,(path,'coverage gap/overlap',x0,x1,cur,lo)
   cur=hi
  assert cur==root[3],(path,'coverage end',x0,x1,cur,root[3])
 # closed boxes plus checked open slabs imply coverage at the partition boundaries
 print('PASS',Path(path).name,'boxes',len(rows),'max_depth',max(r[4] for r in rows),'min_exact_lb_decimal',f'{float(min(r[5] for r in rows)):.15g}')

load(ROOT/'global_inequality_I_proof'/'leaves'/'ineq1_a005_01_b01_100_leaves.txt',(F(1,20),F(1,10),F(1,10),F(100)))
load(ROOT/'global_inequality_I_proof'/'leaves'/'ineq1_mid100_leaves.txt',(F(1,10),F(100),F(1,10),F(100)))
print('endpoint cache:',S.cache_info().currsize,'S evaluations; f:',f.cache_info().currsize,'phi:',ph.cache_info().currsize)
