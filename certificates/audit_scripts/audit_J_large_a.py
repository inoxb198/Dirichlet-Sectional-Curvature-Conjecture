"""Independent exact-rational audit of J(b)-3b(1-phi(100))>0 certificate."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
N=20;P=2;B={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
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
@lru_cache(None)
def f(x):
 l,u=S(x,2);return F(1,u),F(1,l)
@lru_cache(None)
def ph(x):
 l2,u2=S(x,2);l3,u3=S(x,3);return 2*l3/u2**2,2*u3/l2**2
r100=1-ph(F(100))[0]
path=ROOT/'global_inequality_I_proof'/'leaves'/'J_large_a_leaves.txt'; rows=[]
for no,line in enumerate(path.read_text().splitlines(),1):
 if not line.strip():continue
 p=line.split();l,u=map(F,p[:2]);d=int(p[2].split('=')[1])
 assert F(1,10)<=l<u<=100
 hl=l-f(l)[1]
 lb=hl*hl-f(u)[1]*(1-ph(l)[0])-3*u*r100
 assert lb>0,(no,l,u,float(lb))
 rows.append((l,u,d,lb))
rows.sort();cur=F(1,10)
for l,u,d,lb in rows:
 assert l==cur,('gap/overlap',cur,l);cur=u
assert cur==100
print('INDEPENDENT PASS J-tail cover')
print('intervals',len(rows),'max depth',max(r[2] for r in rows),'min_lb_decimal',f'{float(min(r[3] for r in rows)):.12g}')
print('epsilon_upper_for_phi100_decimal',f'{float(r100):.12g}')
