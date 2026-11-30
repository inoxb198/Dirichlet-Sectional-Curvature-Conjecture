from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import sympy as sp, time
N=20; P=4; MAX_DEPTH=60
BERN={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
def rising(m,k):
 z=1
 for j in range(k):z*=m+j
 return z

def tail(y,m):
 z=F(1,(m-1)*y**(m-1))+F(1,2*y**m)
 for r in range(1,P+1):
  z+=BERN[2*r]*F(rising(m,2*r-1),factorial(2*r)*y**(m+2*r-1))
 nxt=BERN[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2)*y**(m+2*P+1))
 return (z,z+nxt) if nxt>=0 else (z+nxt,z)
@lru_cache(None)
def S(x,m):
 part=sum((F(1,(x+k)**m) for k in range(N)),F(0))
 lo,hi=tail(x+N,m)
 return part+lo,part+hi
@lru_cache(None)
def bounds_interval(l,u,m):
 return S(u,m)[0],S(l,m)[1]

def numerator_upper(l,u):
 l2,u2=bounds_interval(l,u,2); l3,u3=bounds_interval(l,u,3); l4,u4=bounds_interval(l,u,4); l5,u5=bounds_interval(l,u,5)
 return u5*u2*u2-3*l3*l4*l2+2*u3*u3*u3

def certify(l,u,dep=0,stats=None):
 if stats is None:stats=[0,None,0]
 Nup=numerator_upper(l,u)
 if Nup<0:
  stats[0]+=1; stats[1]=Nup if stats[1] is None else max(stats[1],Nup); stats[2]=max(stats[2],dep); return [(l,u,dep)]
 if dep>=MAX_DEPTH: raise RuntimeError(f'failed {l,u} dep={dep} upper={float(Nup)}')
 m=(l+u)/2
 return certify(l,m,dep+1,stats)+certify(m,u,dep+1,stats)

start=time.time(); st=[0,None,0];print('start',flush=True)
leaf=certify(F(1,20),F(10),0,st)
print('PASS',len(leaf),'maxdepth',st[2],'max upper',float(st[1]),'time',time.time()-start)
with open('/mnt/data/phi_concavity_leaves.txt','w') as f:
 for l,u,d in leaf:f.write(f'{l} {u} {d}\n')
