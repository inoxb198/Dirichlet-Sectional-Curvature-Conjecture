"""Exact fixed-point interval Taylor/Bernstein certificate for I(a,b)/(a^2 b^4)>0 on [0,1/10]^2.
All arithmetic is integer fixed-point with outward rounding; inputs are exact EM rational enclosures.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
import sympy as sp
SCALE=10**80
Interval=tuple[int,int] # endpoints represent /SCALE
Z=(0,0)
def floor_q(q:F)->int: return q.numerator//q.denominator
def ceil_q(q:F)->int: return -floor_q(-q)
def fromq(lo:F,hi:F=None):
    if hi is None: hi=lo
    return (floor_q(lo*SCALE), ceil_q(hi*SCALE))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[1],-x[0])
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    vals=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1])
    return (min(vals)//SCALE, ceil_q(F(max(vals),SCALE)))
def scalef(x,q:F):
    vals=(F(x[0])*q,F(x[1])*q)
    return (floor_q(min(vals)),ceil_q(max(vals)))
def scaleint(x,k:int):
    vals=(x[0]*k,x[1]*k)
    return (min(vals),max(vals))
def tofrac(x): return (F(x[0],SCALE),F(x[1],SCALE))
def rising(s,k):
    r=1
    for j in range(k): r*=s+j
    return r
N_ZETA=30; P=8
BERN={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
@lru_cache(None)
def zeta_iv(s:int):
    N=N_ZETA
    partial=sum((F(1,k**s) for k in range(1,N)),F(0))
    tail=F(1,(s-1)*N**(s-1))+F(1,2*N**s)
    for r in range(1,P+1):
        tail += BERN[2*r]*F(rising(s,2*r-1),factorial(2*r))/F(N**(s+2*r-1))
    nxt=BERN[2*P+2]*F(rising(s,2*P+1),factorial(2*P+2))/F(N**(s+2*P+1))
    if nxt>=0: lo,hi=partial+tail,partial+tail+nxt
    else: lo,hi=partial+tail+nxt,partial+tail
    return fromq(lo,hi)
DEG=56
qcoef=[Z for _ in range(DEG-1)]; qcoef[0]=fromq(F(1))
dcoef={m:scalef(zeta_iv(m),F(((-1)**m)*(m-1))) for m in range(2,DEG-1)}
for n in range(1,DEG-1):
    z=Z
    for m in range(1,n+1):
        dm=dcoef.get(m,Z)
        z=add(z,mul(dm,qcoef[n-m]))
    qcoef[n]=neg(z)
c=[Z for _ in range(DEG+1)]
for k in range(2,DEG+1): c[k]=qcoef[k-2]
Delta=[[Z for _ in range(d+1)] for d in range(DEG+1)]
Phi=[[Z for _ in range(d+1)] for d in range(DEG+1)]
Fb=[[Z for _ in range(d+1)] for d in range(DEG+1)]
Gap=[[Z for _ in range(d+1)] for d in range(DEG+1)]
for k in range(2,DEG+1):
    for i in range(1,k): Delta[k][i]=scaleint(c[k],comb(k,i))
    Phi[k-1][k-1]=scaleint(c[k],k)
    Fb[k][0]=c[k]
    for i in range(1,k): Gap[k-1][i]=scaleint(c[k],k*comb(k-1,i))
Ih=[[Z for _ in range(d+1)] for d in range(DEG+1)]
for d1 in range(2,DEG+1):
  for d2 in range(2,DEG-d1+1):
    d=d1+d2
    for i1 in range(1,d1):
      x=Delta[d1][i1]
      for i2 in range(1,d2):
        y=Delta[d2][i2]
        idx=i1+i2
        Ih[d][idx]=add(Ih[d][idx],mul(x,y))
for dp in range(1,DEG+1):
  x=Phi[dp][dp]
  if x==Z: continue
  for df in range(2,DEG-dp+1):
    y=Fb[df][0]
    if y==Z: continue
    xy=mul(x,y)
    for dg in range(1,DEG-dp-df+1):
      d=dp+df+dg
      for ig in range(1,dg+1):
        z=Gap[dg][ig]
        if z==Z: continue
        idx=dp+ig
        Ih[d][idx]=sub(Ih[d][idx],mul(xy,z))
M=50; r=F(1,10)
H=[[Z for _ in range(M+1)] for _ in range(M+1)]
for i in range(M+1):
 for j in range(M+1-i):
  H[i][j]=Ih[i+j+6][i+2]
bern_min=None; bern_max=None
# weighted exact transform, doing integer outward rounding per term
for k in range(M+1):
 for ell in range(M+1):
  blo=bhi=0
  for i in range(k+1):
   for j in range(ell+1):
    if i+j>M: continue
    h=H[i][j]
    if h==Z: continue
    w=r**(i+j)*F(comb(k,i),comb(M,i))*F(comb(ell,j),comb(M,j))
    lo,hi=h
    terms=(F(lo)*w,F(hi)*w)
    blo += floor_q(min(terms)); bhi += ceil_q(max(terms))
  bern_min=blo if bern_min is None else min(bern_min,blo)
  bern_max=bhi if bern_max is None else max(bern_max,bhi)
minfrac=F(bern_min,SCALE); maxfrac=F(bern_max,SCALE)
R=F(3,20); ratio=r/R; n=M+1
Tail=R**-6*ratio**n*(F(n+1)/(1-ratio)+ratio/(1-ratio)**2)
print('Taylor degree:',M,'box: [0,1/10]^2')
print('min Bernstein lower:',float(minfrac),' > 8?',minfrac>8)
print('max Bernstein upper:',float(maxfrac))
print('Cauchy tail bound:',float(Tail),' < 1/10?',Tail<F(1,10))
print('certified H lower:',float(minfrac-Tail))
assert minfrac>8
assert Tail<F(1,10)
print('PASS: H=I/(a^2 b^4)>7.9 on [0,1/10]^2')
