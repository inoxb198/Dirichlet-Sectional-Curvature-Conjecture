"""Independent exact-rational audit of the compact phi''<0 certificate."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
N=20;P=4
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
 p=sum((F(1,(x+k)**m) for k in range(N)),F(0));lo,hi=tail(x+N,m);return p+lo,p+hi
def Siv(l,u,m):return S(u,m)[0],S(l,m)[1]
def wupper(l,u):
 l2,u2=Siv(l,u,2);l3,u3=Siv(l,u,3);l4,u4=Siv(l,u,4);l5,u5=Siv(l,u,5)
 return u5*u2*u2-3*l3*l4*l2+2*u3**3
p=ROOT/'global_inequality_I_proof'/'leaves'/'phi_concavity_leaves.txt'
rows=[]
for no,line in enumerate(p.read_text().splitlines(),1):
 if not line.strip():continue
 l,u,d=line.split();l=F(l);u=F(u);d=int(d)
 assert F(1,20)<=l<u<=10,(no,l,u)
 z=wupper(l,u);assert z<0,(no,l,u,float(z))
 rows.append((l,u,d,z))
rows.sort();cur=F(1,20)
for l,u,d,z in rows:
 assert l==cur,('gap/overlap',cur,l)
 cur=u
assert cur==10
print('INDEPENDENT PASS phi-concavity compact interval')
print('intervals',len(rows),'max depth',max(x[2] for x in rows))
print('all exact upper bounds are negative: PASS')
print('closest-to-zero upper-bound diagnostic:',f'{float(max(x[3] for x in rows)):.15g}')
