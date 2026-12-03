"""Exact-rational interval certificate for I(a,b)/b^4 on a in [1/10,100], b in [0,1/10].
Uses the exact cancellation-free representation in terms of F=f(b)/b^2,
κ=(F-1)/b^2, ω=(phi(b)-2b)/b^3 and integral averages of phi', phi''.
All decisions are Fraction comparisons. This is a genuine interval enclosure, not point sampling.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
import sympy as sp, time

N=30; P=5; MAX_DEPTH=55
Bern={2*r:Q(int(sp.bernoulli(2*r).p),int(sp.bernoulli(2*r).q)) for r in range(1,P+2)}

def rising(m,k):
    r=1
    for j in range(k): r*=m+j
    return r

def em_tail(y,m):
    z=Q(1,(m-1)*y**(m-1))+Q(1,2*y**m)
    for r in range(1,P+1):
        z+=Bern[2*r]*Q(rising(m,2*r-1),factorial(2*r)*y**(m+2*r-1))
    nxt=Bern[2*P+2]*Q(rising(m,2*P+1),factorial(2*P+2)*y**(m+2*P+1))
    return (z,z+nxt) if nxt>=0 else (z+nxt,z)

@lru_cache(None)
def S_point(x:Q,m:int):
    part=sum((Q(1,(x+k)**m) for k in range(N)),Q(0))
    lo,hi=em_tail(x+N,m)
    return part+lo,part+hi

def S_iv(l:Q,u:Q,m:int):
    # Hurwitz zeta S_m(x) is decreasing on (0,infinity)
    return S_point(u,m)[0], S_point(l,m)[1]

# interval primitives
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    v=(x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]); return min(v),max(v)
def divpos(x,y):
    assert y[0]>0
    return mul(x,(1/y[1],1/y[0]))
def scale(x,c): return mul(x,(c,c))
def sq_pos(x):
    assert x[0]>=0
    return (x[0]*x[0],x[1]*x[1])
def power_pos(x,k):
    assert x[0]>=0
    return (x[0]**k,x[1]**k)

@lru_cache(None)
def f_iv_point(x):
    l2,u2=S_point(x,2); return Q(1,u2),Q(1,l2)
@lru_cache(None)
def phi_iv_point(x):
    l2,u2=S_point(x,2); l3,u3=S_point(x,3)
    return Q(2)*l3/u2**2,Q(2)*u3/l2**2
@lru_cache(None)
def phip_iv_point(x):
    l2,u2=S_point(x,2); l3,u3=S_point(x,3); l4,u4=S_point(x,4)
    return Q(8)*l3**2/u2**3-Q(6)*u4/l2**2, Q(8)*u3**2/l2**3-Q(6)*l4/u2**2

def phi_iv(l,u):
    return phi_iv_point(l)[0],phi_iv_point(u)[1]
def phip_iv(l,u):
    # phi''<0, so phi' decreases
    return phip_iv_point(u)[0],phip_iv_point(l)[1]

def phipp_iv(l,u):
    # phi''=24*S5/S2^2 -72*S3*S4/S2^3 +48*S3^3/S2^4
    l2,u2=S_iv(l,u,2); l3,u3=S_iv(l,u,3); l4,u4=S_iv(l,u,4); l5,u5=S_iv(l,u,5)
    lo=Q(24)*l5/u2**2-Q(72)*u3*u4/l2**3+Q(48)*l3**3/u2**4
    hi=Q(24)*u5/l2**2-Q(72)*l3*l4/u2**3+Q(48)*u3**3/l2**4
    return lo,hi

# q2=(Q(b)-1)/b^2 and q3=Q'(b)/b, where Q(b)=b^2*psi1(b).
# Alternating series terms. On 0<=b<=0.1, magnitudes decrease; use interval term bounds and a geometric bound for the omitted tail.
@lru_cache(None)
def zeta_iv(m:int):
    lo,hi=S_point(Q(1),2) if False else (Q(0),Q(0))
    # zeta(m)=S_m(1), with exact-rational EM enclosure
    return S_point(Q(1),m)

def qseries_iv(bl:Q,bu:Q, weighted:bool):
    # weighted=False: sum (-1)^m (m-1) zeta(m) b^(m-2)
    # weighted=True:  sum (-1)^m m(m-1) zeta(m) b^(m-2)
    Nterm=24
    lo=Q(0); hi=Q(0)
    for m in range(2,Nterm+1):
        zl,zu=zeta_iv(m)
        coef=(m*(m-1) if weighted else (m-1))
        cl,cu=Q(coef)*zl,Q(coef)*zu
        exp=m-2
        if exp==0: blo=bhi=Q(1)
        else: blo,bhi=bl**exp,bu**exp
        term=(cl*blo,cu*bhi)
        if m%2==0: lo+=term[0]; hi+=term[1]
        else: lo-=term[1]; hi-=term[0]
    m=Nterm+1; zl,zu=zeta_iv(m); coef=(m*(m-1) if weighted else m-1)
    first=Q(coef)*zu*bu**(m-2)
    # term ratio <= 2*bu for q2 and <= 3*bu for q3; use conservative 3*bu <= 0.3
    rat=3*bu
    tail=first/(1-rat)
    return lo-tail,hi+tail

def F_k_omega(bl:Q,bu:Q):
    q2=qseries_iv(bl,bu,False)
    q3=qseries_iv(bl,bu,True)
    b2=(bl*bl,bu*bu)
    b2q=mul(b2,q2)
    Qiv=add((Q(1),Q(1)),b2q)
    F=divpos((Q(1),Q(1)),Qiv)
    kappa=neg(divpos(q2,Qiv))
    omega=neg(add(scale(divpos(q2,Qiv),Q(2)),divpos(q3,sq_pos(Qiv))))
    return F,kappa,omega

# Cancellation-free identity I/b^4 = -p^2*kappa -p*q*b*kappa +2p*K1 +(K-F)^2 -p*F*L +p*F*b*omega.
def H_lower(al:Q,au:Q,bl:Q,bu:Q):
    p=phi_iv(al,au)
    q=phip_iv(al,au)
    # K=integral_0^1 (1-t) phi'(a+bt)dt; phi' decreases
    K=(phip_iv_point(au+bu)[0]/2, phip_iv_point(al)[1]/2)
    # Bounds on phi'' on all possible a+b*t; K1 and L are positive-weight averages.
    pp=phipp_iv(al,au+bu)
    K1=(pp[0]/6,pp[1]/6)
    L=(pp[0]/2,pp[1]/2)
    F,kap,om=F_k_omega(bl,bu)
    b=(bl,bu)
    terms=[]
    terms.append(mul(sq_pos(p),neg(kap)))
    terms.append(mul(mul(mul(p,q),b),neg(kap)))
    terms.append(scale(mul(p,K1),Q(2)))
    # (K-F)^2: lower is 0 if intervals overlap; else square distance to zero
    diff=sub(K,F)
    if diff[0]<=0<=diff[1]: sq=(Q(0),max(diff[0]**2,diff[1]**2))
    else: sq=(min(diff[0]**2,diff[1]**2),max(diff[0]**2,diff[1]**2))
    terms.append(sq)
    terms.append(neg(mul(mul(p,F),L)))
    terms.append(mul(mul(mul(p,F),b),om))
    ans=(Q(0),Q(0))
    for x in terms: ans=add(ans,x)
    return ans[0]

MAX_DEPTH=40
NODES=0; LEAVES=[]; MINLB=None; MAXD=0

def cert(al,au,bl,bu,dep=0):
    global NODES, LEAVES, MINLB, MAXD
    NODES+=1
    lb=H_lower(al,au,bl,bu)
    if lb>0:
        LEAVES.append((al,au,bl,bu,lb,dep)); MINLB=lb if MINLB is None else min(MINLB,lb); MAXD=max(MAXD,dep)
        return
    if dep>=MAX_DEPTH:
        raise RuntimeError(f'FAIL box a={al,au}, b={bl,bu}, dep={dep}, lower={float(lb)}')
    wa=(au-al)/al
    wb=(bu-bl)/max(bu,Q(1,10000))
    if wa>=wb:
        mid=(al+au)/2; cert(al,mid,bl,bu,dep+1); cert(mid,au,bl,bu,dep+1)
    else:
        mid=(bl+bu)/2; cert(al,au,bl,mid,dep+1); cert(al,au,mid,bu,dep+1)

if __name__=='__main__':
    start=time.time()
    # split a logarithmically into decade-like boxes, b adaptively includes b=0
    cases=[(Q(1,10),Q(1,5)),(Q(1,5),Q(1,2)),(Q(1,2),Q(1)),(Q(1),Q(2)),(Q(2),Q(5)),(Q(5),Q(10)),(Q(10),Q(100))]
    for al,au in cases:
        print('START a',float(al),float(au),flush=True)
        cert(al,au,Q(0),Q(1,10),0)
        print('PASS leaves',len(LEAVES),'nodes',NODES,'depth',MAXD,'minlb',float(MINLB),'time',round(time.time()-start,2),flush=True)
    with open('/mnt/data/ineq1_over_b4_leaves.txt','w') as f:
        for r in LEAVES:f.write(' '.join(map(str,r[:4]))+' '+str(r[4])+' '+str(r[5])+'\n')
    print('FINAL PASS',len(LEAVES),'nodes',NODES,'maxdepth',MAXD,'minlb',float(MINLB),flush=True)
