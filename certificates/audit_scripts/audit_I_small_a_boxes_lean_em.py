"""Independent exact-fraction audit of the rescaled small-a certificate I/a^2."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
N=20;P=2
B={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
def rising(m,j):
 z=1
 for i in range(j):z*=m+i
 return z
def tail(y,m):
 z=F(1,(m-1)*y**(m-1))+F(1,2*y**m)
 for r in range(1,P+1):z+=B[2*r]*F(rising(m,2*r-1),factorial(2*r)*y**(m+2*r-1))
 nxt=B[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2)*y**(m+2*P+1))
 return (z,z+nxt) if nxt>=0 else (z+nxt,z)
@lru_cache(None)
def S(x,m):
 part=sum((F(1,(x+k)**m) for k in range(N)),F(0));lo,hi=tail(x+N,m);return part+lo,part+hi
def Si(l,u,m):return S(u,m)[0],S(l,m)[1]
@lru_cache(None)
def fpt(x):
 l,u=S(x,2);return F(1,u),F(1,l)
@lru_cache(None)
def phpt(x):
 l2,u2=S(x,2);l3,u3=S(x,3);return 2*l3/u2**2,2*u3/l2**2
@lru_cache(None)
def phppt(x):
 l2,u2=S(x,2);l3,u3=S(x,3);l4,u4=S(x,4)
 return 8*l3**2/u2**3-6*u4/l2**2,8*u3**2/l2**3-6*l4/u2**2

def lb(al,au,bl,bu):
 U=phpt(bl)[0]+au*(phppt(au+bu)[0]-2)/2
 if U<=0:return None
 fbhi=fpt(bu)[1]
 Vhi=F(2) if al==0 else phpt(al)[1]/al
 Whi=phppt(bl)[1] if al==0 else (phpt(bl+al)[1]-phpt(bl)[0])/al
 return U**2-Vhi*fbhi*Whi

def audit(name,bl,bu):
 path=ROOT/'global_inequality_I_proof'/'leaves'/name
 root=(F(0),F(1,20),bl,bu);rows=[]
 for no,line in enumerate(path.read_text().splitlines(),1):
  if not line.strip() or line.startswith('#'):continue
  p=line.split();al,au,blo,bhi=map(F,p[:4]);dep=int(p[4])
  assert root[0]<=al<au<=root[1] and root[2]<=blo<bhi<=root[3],(name,no,p)
  z=lb(al,au,blo,bhi)
  assert z is not None and z>0,(name,no,p,None if z is None else float(z))
  rows.append((al,au,blo,bhi,dep,z))
 xs=sorted({root[0],root[1]}|{r[0] for r in rows}|{r[1] for r in rows})
 for x0,x1 in zip(xs,xs[1:]):
  mid=(x0+x1)/2; iv=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1]);cur=root[2]
  for l,u in iv:assert l==cur,(name,'gap',x0,x1,cur,l);cur=u
  assert cur==root[3],(name,'endgap',x0,x1,cur,root[3])
 print('PASS',name,'boxes',len(rows),'max_depth',max(r[4] for r in rows),'min_lb_decimal',f'{float(min(r[5] for r in rows)):.12g}')

audit('ineq1_small_a_01_1_leaves.txt',F(1,10),F(1))
audit('ineq1_small_a_1_10_leaves.txt',F(1),F(10))
audit('ineq1_small_a_10_100_leaves.txt',F(10),F(100))
print('unique rational endpoint enclosures:',S.cache_info().currsize)
