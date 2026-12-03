"""Corrected exact-rational enclosure for H(a,b)=I(a,b)/b^4.
Assumes proven phi''<0. Uses f(b)=b^2 F(b), phi(b)=2b+b^3 omega(b).
All interval decisions use fractions.Fraction.
"""
from fractions import Fraction as Q
from functools import lru_cache
import sys
sys.path.insert(0,'/mnt/data')
import certify_I_over_b4_v2 as base

@lru_cache(None)
def H_lower(al:Q, au:Q, bl:Q, bu:Q):
    P=base.phi_iv(al,au)
    F,kappa,omega=base.F_k_omega(bl,bu)
    # q=(1-F)/b^2 = -kappa > 0
    q=(-kappa[1],-kappa[0])
    # K = integral_0^1 (1-t) phi'(a+b t) dt
    K=(base.phip_iv_point(au+bu)[0]/2, base.phip_iv_point(al)[1]/2)
    # L = integral_0^1 phi'(a+b t) dt
    L=base.phip_iv(al,au+bu)
    # V = - integral_0^1 t(1-t) phi''(a+b t) dt >= 0
    pp=base.phipp_iv(al,au+bu)
    Vlo=max(Q(0),-pp[1]/6)  # if interval proves phi''<0, this is a valid lower bound
    # Exact identity: H=P^2 q + P V + P*b*q*L +(K-F)^2+P*F*b*omega.
    pos1=base.mul(base.sq_pos(P), q)
    pos2=(P[0]*Vlo,P[1]*Vlo)
    pos3=base.mul(base.mul(base.mul(P,(bl,bu)),q),L)
    diff=base.sub(K,F)
    if diff[0]<=0<=diff[1]: sq=(Q(0),max(diff[0]**2,diff[1]**2))
    else: sq=(min(diff[0]**2,diff[1]**2),max(diff[0]**2,diff[1]**2))
    negterm=base.mul(base.mul(base.mul(P,F),(bl,bu)),omega)
    return pos1[0]+pos2[0]+pos3[0]+sq[0]+negterm[0]

MAX_DEPTH=45
NODES=LEAVES=0; MINLB=None; MAXD=0

def cert(al,au,bl,bu,dep=0):
    global NODES,LEAVES,MINLB,MAXD
    NODES+=1
    lb=H_lower(al,au,bl,bu)
    if lb>0:
        LEAVES+=1; MINLB=lb if MINLB is None else min(MINLB,lb); MAXD=max(MAXD,dep)
        return [(al,au,bl,bu,lb,dep)]
    if dep>=MAX_DEPTH: raise RuntimeError(f'FAIL {(al,au,bl,bu)} depth={dep} lower={float(lb)}')
    wa=(au-al)/max(al,Q(1,10000)); wb=(bu-bl)/max(bu,Q(1,10000))
    if wa>=wb:
        mid=(al+au)/2; return cert(al,mid,bl,bu,dep+1)+cert(mid,au,bl,bu,dep+1)
    mid=(bl+bu)/2; return cert(al,au,bl,mid,dep+1)+cert(al,au,mid,bu,dep+1)

if __name__=='__main__':
 import time
 start=time.time()
 for box in [(Q(1,10),Q(1,5),Q(0),Q(1,20)),(Q(1,5),Q(1,2),Q(0),Q(1,20)),(Q(1,2),Q(1),Q(0),Q(1,20)),(Q(1),Q(2),Q(0),Q(1,20)),(Q(2),Q(5),Q(0),Q(1,20)),(Q(5),Q(10),Q(0),Q(1,20)),(Q(10),Q(100),Q(0),Q(1,20))]:
  print('START',tuple(map(float,box)),flush=True)
  rows=cert(*box)
  print('PASS',len(rows),'nodes total',NODES,'depth',MAXD,'minlb',float(min(x[4] for x in rows)),'sec',round(time.time()-start,2),flush=True)
  with open('/mnt/data/corrected_b4_'+str(float(box[0]))+'_'+str(float(box[1]))+'.txt','w') as f:
   for r in rows:f.write(' '.join(map(str,r[:4]))+' '+str(r[4])+' '+str(r[5])+'\n')
 print('FINAL',LEAVES,NODES,MAXD,float(MINLB),round(time.time()-start,2))
