"""Exact-rational certificate for I(a,b)>0 on 0<a<=1/20, 1/10<=b<=100,
using the rescaled expression I/a^2 and the certified concavity phi''<0.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
import sympy as sp, time
N=20; P=4; MAX_DEPTH=55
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
 partial=sum((F(1,(x+k)**m) for k in range(N)),F(0))
 lo,hi=tail(x+N,m)
 return partial+lo,partial+hi
@lru_cache(None)
def S_int(l,u,m):
 return S(u,m)[0], S(l,m)[1]

def f_int(l,u):
 l2,u2=S_int(l,u,2);return 1/u2,1/l2

def phi_int(l,u):
 l2,u2=S_int(l,u,2);l3,u3=S_int(l,u,3)
 return 2*l3/(u2*u2),2*u3/(l2*l2)

def phip_int(l,u):
 l2,u2=S_int(l,u,2);l3,u3=S_int(l,u,3);l4,u4=S_int(l,u,4)
 lo=8*l3*l3/(u2**3)-6*u4/(l2*l2)
 hi=8*u3*u3/(l2**3)-6*l4/(u2*u2)
 return lo,hi

def lb(al,au,bl,bu):
 # U=Delta/a >= phi(b)+a/2*(phi'(a+b)-2), using phi' decreasing and phi(x)<2x.
 phib_lo,_=phi_int(bl,bl)
 pp_lo,_=phip_int(bu+au,bu+au)
 U=phib_lo + au*(pp_lo-2)/2
 if U<=0:return F(-1)
 _,fb_hi=f_int(bu,bu)
 # V=phi(a)/a decreases in a by concavity phi(0)=0, phi''<0.
 if al==0:
  V_hi=F(2)  # lim_{a->0+} phi(a)/a=2
 else:
  _,phi_al_hi=phi_int(al,al)
  V_hi=phi_al_hi/al
 # W=(phi(a+b)-phi(b))/a is the average of phi' over [b,b+a];
 # it decreases in both a and b because phi' is decreasing.
 if al==0:
  _,W_hi=phip_int(bl,bl)
 else:
  _,phibplus_hi=phi_int(bl+al,bl+al)
  phib_lower,_=phi_int(bl,bl)
  W_hi=(phibplus_hi-phib_lower)/al
 return U*U - V_hi*fb_hi*W_hi

def cert(al,au,bl,bu,stats,dep=0):
 z=lb(al,au,bl,bu)
 if z>0:
  stats[0]+=1;stats[1]=z if stats[1] is None else min(stats[1],z);stats[2]=max(stats[2],dep)
  return [(al,au,bl,bu,dep)]
 if dep>=MAX_DEPTH:raise RuntimeError(f'fail {al,au,bl,bu} depth={dep} lb={float(z)}')
 wa=(au-al)/max(al,F(1,10000)); wb=(bu-bl)/max(bl,F(1,100))
 if wa>=wb:
  mid=(al+au)/2;return cert(al,mid,bl,bu,stats,dep+1)+cert(mid,au,bl,bu,stats,dep+1)
 mid=(bl+bu)/2;return cert(al,au,bl,mid,stats,dep+1)+cert(al,au,mid,bu,stats,dep+1)

# Split the compact b domain into decades so that simple interval enclosures stay sharp.
cases=[('01_1',F(1,10),F(1)),('1_10',F(1),F(10)),('10_100',F(10),F(100))]
all_count=0; global_min=None; global_depth=0; start=time.time()
for nm,bl,bu in cases:
 t=time.time();stats=[0,None,0];print('START',nm,flush=True)
 leaves=cert(F(0),F(1,20),bl,bu,stats)
 path=f'/mnt/data/ineq1_small_a_{nm}_leaves.txt'
 with open(path,'w') as out:
  for row in leaves:out.write(' '.join(map(str,row[:4]))+' '+str(row[4])+'\n')
 all_count+=len(leaves);global_min=stats[1] if global_min is None else min(global_min,stats[1]);global_depth=max(global_depth,stats[2])
 print('PASS',nm,'leaves',len(leaves),'depth',stats[2],'minlb',float(stats[1]),'sec',round(time.time()-t,2),flush=True)
print('TOTAL PASS leaves',all_count,'depth',global_depth,'minlb',float(global_min),'sec',round(time.time()-start,2),flush=True)
