"""Exact-rational interval proof for I(a,b)/b^4 using a cancellation-free paired formula.
Uses phi'<0? Precisely phi'>0 and phi''<0, so phi' decreases.
All arithmetic is rational intervals; analytic inputs: Euler-Maclaurin bounds and phi''<0.
"""
from fractions import Fraction as Q
import sys
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
sys.path.insert(0,'/mnt/data'); import certify_I_over_b4_v2 as base
M=32  # even

def KL_iv(al,au,bl,bu):
    klo=khi=llo=lhi=Q(0)
    for j in range(M):
        tr=Q(j+1,M); tl=Q(j,M)
        # K = int (1-t) phi'(a+b t) dt; integrand positive decreasing.
        x_hi=au+bu*tr; x_lo=al+bl*tl
        klo+=(1-tr)*base.phip_iv_point(x_hi)[0]/M
        khi+=(1-tl)*base.phip_iv_point(x_lo)[1]/M
        llo+=base.phip_iv_point(x_hi)[0]/M
        lhi+=base.phip_iv_point(x_lo)[1]/M
    return (klo,khi),(llo,lhi)

def V_lower(al,au,bl,bu):
    # V=(2K-L)/b = (1/b) int_0^{1/2}(1-2t)[phi'(a+bt)-phi'(a+b(1-t))]dt.
    # The integrand is positive and decreasing in t because phi''<0.
    # Lower endpoint enclosure at each right endpoint; first term lower, second term upper.
    total=Q(0)
    for j in range(M//2):
        tr=Q(j+1,M)
        w=1-2*tr
        if w==0: continue
        first=base.phip_iv_point(au+bu*tr)[0]
        second=base.phip_iv_point(al+bl*(1-tr))[1]
        diff=first-second
        if diff>0: total += w*diff/M
    return total/bu if bu>0 else Q(0)

def H_lower(al,au,bl,bu):
    P=base.phi_iv(al,au)
    F,kappa,omega=base.F_k_omega(bl,bu)
    q=(-kappa[1],-kappa[0])
    K,L=KL_iv(al,au,bl,bu)
    V=V_lower(al,au,bl,bu)
    pos1=base.mul(base.sq_pos(P),q)
    pos2=(P[0]*V,P[1]*V)
    pos3=base.mul(base.mul(base.mul(P,(bl,bu)),q),L)
    diff=base.sub(K,F)
    if diff[0]<=0<=diff[1]: sq=(Q(0),max(diff[0]**2,diff[1]**2))
    else: sq=(min(diff[0]**2,diff[1]**2),max(diff[0]**2,diff[1]**2))
    negterm=base.mul(base.mul(base.mul(P,F),(bl,bu)),omega)
    return pos1[0]+pos2[0]+pos3[0]+sq[0]+negterm[0]

MAX_DEPTH=45

def cert(al,au,bl,bu,dep=0,rows=None,stats=None):
    if rows is None: rows=[]
    if stats is None: stats={'nodes':0,'depth':0,'min':None}
    stats['nodes']+=1; z=H_lower(al,au,bl,bu)
    if z>0:
        rows.append((al,au,bl,bu,z,dep));stats['depth']=max(stats['depth'],dep);stats['min']=z if stats['min'] is None else min(z,stats['min']);return rows,stats
    if dep>=MAX_DEPTH:raise RuntimeError(f'FAIL {(al,au,bl,bu)} depth={dep} lower={float(z)}')
    wa=(au-al)/max(al,Q(1,1000)); wb=(bu-bl)/max(bu,Q(1,1000))
    if wa>=wb:
        m=(al+au)/2;cert(al,m,bl,bu,dep+1,rows,stats);cert(m,au,bl,bu,dep+1,rows,stats)
    else:
        m=(bl+bu)/2;cert(al,au,bl,m,dep+1,rows,stats);cert(al,au,m,bu,dep+1,rows,stats)
    return rows,stats

if __name__=='__main__':
 import time
 start=time.time();cases=[(Q(1,10),Q(1,5),Q(1,20),Q(1,10)),(Q(1,5),Q(1,2),Q(1,20),Q(1,10)),(Q(1,2),Q(1),Q(1,20),Q(1,10)),(Q(1),Q(2),Q(1,20),Q(1,10)),(Q(2),Q(5),Q(1,20),Q(1,10)),(Q(5),Q(10),Q(1,20),Q(1,10)),(Q(10),Q(100),Q(1,20),Q(1,10))]
 allrows=[]
 for al,au,bl,bu in cases:
  print('START',tuple(map(float,(al,au,bl,bu))),flush=True)
  rows,st=cert(al,au,bl,bu);allrows.extend(rows)
  print('PASS',len(rows),'nodes',st['nodes'],'depth',st['depth'],'min',float(st['min']),'sec',round(time.time()-start,3),flush=True)
 with open('/mnt/data/ineq1_b4_pairing_leaves.txt','w') as o:
  for r in allrows:o.write(' '.join(map(str,r[:4]))+' '+str(r[4])+' '+str(r[5])+'\n')
 print('FINAL',len(allrows),'sec',round(time.time()-start,3))
