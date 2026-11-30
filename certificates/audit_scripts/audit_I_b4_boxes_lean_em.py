"""Independent rational audit of the small-b I/b^4 box certificates.
Recomputes the F,kappa,omega series enclosures, special-function endpoint
bounds and the exact identity lower bound without importing producer modules.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path
import sympy as sp
ROOT = Path(__file__).resolve().parents[1]
N=30; P=2; M=32; NST=24
BERN={2*r:F(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}
def rising(m,j):
 z=1
 for i in range(j):z*=m+i
 return z

def em_tail(y,m):
 z=F(1,(m-1)*y**(m-1))+F(1,2*y**m)
 for r in range(1,P+1):
  z+=BERN[2*r]*F(rising(m,2*r-1),factorial(2*r)*y**(m+2*r-1))
 nxt=BERN[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2)*y**(m+2*P+1))
 return (z,z+nxt) if nxt>=0 else (z+nxt,z)
@lru_cache(None)
def Spt(x,m):
 part=sum((F(1,(x+k)**m) for k in range(N)),F(0));lo,hi=em_tail(x+N,m);return part+lo,part+hi

def Siv(l,u,m):return Spt(u,m)[0],Spt(l,m)[1]
@lru_cache(None)
def fpt(x):
 l,u=Spt(x,2);return F(1,u),F(1,l)
@lru_cache(None)
def phpt(x):
 l2,u2=Spt(x,2);l3,u3=Spt(x,3);return 2*l3/u2**2,2*u3/l2**2
@lru_cache(None)
def phppt(x):
 l2,u2=Spt(x,2);l3,u3=Spt(x,3);l4,u4=Spt(x,4)
 return 8*l3**2/u2**3-6*u4/l2**2, 8*u3**2/l2**3-6*l4/u2**2

def pp2iv(l,u):
 l2,u2=Siv(l,u,2);l3,u3=Siv(l,u,3);l4,u4=Siv(l,u,4);l5,u5=Siv(l,u,5)
 return 24*l5/u2**2-72*u3*u4/l2**3+48*l3**3/u2**4, 24*u5/l2**2-72*l3*l4/u2**3+48*u3**3/l2**4

def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def sub(x,y):return add(x,neg(y))
def mul(x,y):
 z=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]);return min(z),max(z)
def scale(x,c):return mul(x,(c,c))
def divpos(x,y):
 assert y[0]>0
 return mul(x,(1/y[1],1/y[0]))
def sqpos(x):
 assert x[0]>=0
 return x[0]**2,x[1]**2

def zeta(m):return Spt(F(1),m)
def qseries(bl,bu,weighted):
 lo=F(0);hi=F(0)
 for m in range(2,NST+1):
  zl,zu=zeta(m);coef=m*(m-1) if weighted else m-1;exp=m-2
  if exp==0: blo,bhi=F(1),F(1)
  else: blo,bhi=bl**exp,bu**exp
  term=(coef*zl*blo,coef*zu*bhi)
  if m%2==0:lo+=term[0];hi+=term[1]
  else:lo-=term[1];hi-=term[0]
 m=NST+1;zl,zu=zeta(m);coef=m*(m-1) if weighted else m-1
 first=coef*zu*bu**(m-2);ratio=3*bu
 assert ratio < 1
 return lo-first/(1-ratio),hi+first/(1-ratio)

def F_k_omega(bl,bu):
 q2=qseries(bl,bu,False);q3=qseries(bl,bu,True)
 b2=(bl*bl,bu*bu);Qiv=add((F(1),F(1)),mul(b2,q2))
 Fiv=divpos((F(1),F(1)),Qiv)
 kap=neg(divpos(q2,Qiv))
 om=neg(add(scale(divpos(q2,Qiv),F(2)),divpos(q3,sqpos(Qiv))))
 return Fiv,kap,om

def lower_first_style(al,au,bl,bu):
 P=(phpt(al)[0],phpt(au)[1]) # phi increasing
 Fiv,kap,om=F_k_omega(bl,bu);q=(-kap[1],-kap[0])
 # K=integral (1-t)phi'(a+bt)dt, L=integral phi'(a+bt)dt
 K=(phppt(au+bu)[0]/2,phppt(al)[1]/2)
 L=(phppt(au+bu)[0],phppt(al)[1]) # phi' decreasing globally
 pp=pp2iv(al,au+bu);Vlo=max(F(0),-pp[1]/6)
 pos1=mul(sqpos(P),q);pos2=(P[0]*Vlo,P[1]*Vlo)
 pos3=mul(mul(mul(P,(bl,bu)),q),L)
 diff=sub(K,Fiv);sq=(F(0),max(diff[0]**2,diff[1]**2)) if diff[0]<=0<=diff[1] else (min(diff[0]**2,diff[1]**2),max(diff[0]**2,diff[1]**2))
 nt=mul(mul(mul(P,Fiv),(bl,bu)),om)
 return pos1[0]+pos2[0]+pos3[0]+sq[0]+nt[0]

def V_pair_lower(al,au,bl,bu):
 # Right-endpoint lower Riemann sum of the positive paired integrand, divided by largest b.
 total=F(0)
 for j in range(M//2):
  tr=F(j+1,M); w=1-2*tr
  if w==0:continue
  first=phppt(au+bu*tr)[0]
  second=phppt(al+bl*(1-tr))[1]
  diff=first-second
  if diff>0: total+=w*diff/M
 return total/bu

def KL_pair_iv(al,au,bl,bu):
 # Independent endpoint Riemann bounds for decreasing phi' and (1-t)phi'.
 klo=khi=llo=lhi=F(0)
 for j in range(M):
  tl=F(j,M); tr=F(j+1,M)
  x_hi=au+bu*tr; x_lo=al+bl*tl
  klo+=(1-tr)*phppt(x_hi)[0]/M
  khi+=(1-tl)*phppt(x_lo)[1]/M
  llo+=phppt(x_hi)[0]/M
  lhi+=phppt(x_lo)[1]/M
 return (klo,khi),(llo,lhi)

def lower_pair_style(al,au,bl,bu):
 P=(phpt(al)[0],phpt(au)[1]);Fiv,kap,om=F_k_omega(bl,bu);q=(-kap[1],-kap[0])
 K,L=KL_pair_iv(al,au,bl,bu)
 V=V_pair_lower(al,au,bl,bu)
 pos1=mul(sqpos(P),q);pos2=(P[0]*V,P[1]*V);pos3=mul(mul(mul(P,(bl,bu)),q),L)
 diff=sub(K,Fiv);sq=(F(0),max(diff[0]**2,diff[1]**2)) if diff[0]<=0<=diff[1] else (min(diff[0]**2,diff[1]**2),max(diff[0]**2,diff[1]**2))
 nt=mul(mul(mul(P,Fiv),(bl,bu)),om)
 return pos1[0]+pos2[0]+pos3[0]+sq[0]+nt[0]

def load(path,root,fn):
 rows=[]
 for no,line in enumerate(Path(path).read_text().splitlines(),1):
  if not line.strip() or line.startswith('#'):continue
  p=line.split();al,au,bl,bu=map(F,p[:4]);depth=int(p[-1])
  assert root[0]<=al<au<=root[1] and root[2]<=bl<bu<=root[3],(path,no,p[:4])
  lb=fn(al,au,bl,bu)
  assert lb>0,(path,no,p[:4],float(lb))
  rows.append((al,au,bl,bu,depth,lb))
 assert rows
 xs=sorted({root[0],root[1]}|{r[0] for r in rows}|{r[1] for r in rows})
 for xl,xu in zip(xs,xs[1:]):
  mid=(xl+xu)/2;bs=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1]);cur=root[2]
  for l,u in bs:
   assert l==cur,(path,'gap/overlap',xl,xu,cur,l)
   cur=u
  assert cur==root[3],(path,'coverage end',xl,xu,cur,root[3])
 print('PASS',Path(path).name,'boxes',len(rows),'max_depth',max(r[4] for r in rows),'min_lb_decimal',f'{float(min(r[5] for r in rows)):.12g}')

root=(F(1,10),F(100),F(0),F(1,20))
load(ROOT/'global_inequality_I_proof'/'leaves'/'ineq1_b4_corrected_01_100_leaves.txt',root,lower_first_style)
root2=(F(1,10),F(100),F(1,20),F(1,10))
load(ROOT/'global_inequality_I_proof'/'leaves'/'ineq1_b4_pairing_leaves.txt',root2,lower_pair_style)
print('unique exact endpoint enclosures:',Spt.cache_info().currsize,'S; q-series zetas cached through m',NST+1)
