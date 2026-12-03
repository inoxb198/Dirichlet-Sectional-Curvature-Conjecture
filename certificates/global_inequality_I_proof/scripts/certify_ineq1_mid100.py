from fractions import Fraction as Q
from functools import lru_cache

N=20
MAX_DEPTH=45

def em_tail_bounds(y:Q,m:int):
    if m==2:
        base=1/y+Q(1,2)/y**2+Q(1,6)/y**3-Q(1,30)/y**5
        nxt=Q(1,42)/y**7
    elif m==3:
        base=Q(1,2)/y**2+Q(1,2)/y**3+Q(1,4)/y**4-Q(1,12)/y**6+Q(1,12)/y**8-Q(3,20)/y**10
        nxt=Q(5,12)/y**12
    else: raise ValueError(m)
    return base,base+nxt

@lru_cache(None)
def S_bounds(x:Q,m:int):
    partial=sum((Q(1)/(x+k)**m for k in range(N)),Q(0))
    lo,hi=em_tail_bounds(x+N,m)
    return partial+lo,partial+hi

@lru_cache(None)
def f_bounds(x:Q):
    l2,u2=S_bounds(x,2)
    return 1/u2,1/l2

@lru_cache(None)
def phi_bounds(x:Q):
    l2,u2=S_bounds(x,2); l3,u3=S_bounds(x,3)
    return 2*l3/(u2*u2),2*u3/(l2*l2)

def delta_lower(a:Q,b:Q):
    fl,_=f_bounds(a+b); _,fa=f_bounds(a); _,fb=f_bounds(b)
    return fl-fa-fb

def delta_upper(a:Q,b:Q):
    _,fu=f_bounds(a+b); fa,_=f_bounds(a); fb,_=f_bounds(b)
    return fu-fa-fb

def I_lower(al,au,bl,bu):
    D=delta_lower(al,bl)
    if D<=0: return Q(-1)
    _, phia=phi_bounds(au)
    _, fb=f_bounds(bu)
    # upper enclosure of phi(a+b)-phi(b)
    _, phis=phi_bounds(au+bu)
    phib,_=phi_bounds(bl)
    gap=phis-phib
    if gap<0: return Q(-1)
    return D*D-phia*fb*gap

def certify(al,au,bl,bu,dep=0):
    lb=I_lower(al,au,bl,bu)
    if lb>0: return [(al,au,bl,bu,lb,dep)]
    if dep>=MAX_DEPTH:
        raise RuntimeError(f'failed box {al},{au} x {bl},{bu} depth {dep}; lb={float(lb)}')
    # split larger relative width
    wa=(au-al)/max(al, Q(1,100))
    wb=(bu-bl)/max(bl, Q(1,100))
    if wa>=wb:
        mid=(al+au)/2
        return certify(al,mid,bl,bu,dep+1)+certify(mid,au,bl,bu,dep+1)
    mid=(bl+bu)/2
    return certify(al,au,bl,mid,dep+1)+certify(al,au,mid,bu,dep+1)

def main():
    leaves=certify(Q(1,10),Q(100),Q(1,10),Q(100))
    print('Inequality I compact certificate [0.1,10]^2')
    print('leaves',len(leaves),'max_depth',max(z[-1] for z in leaves))
    print('min_lower_diagnostic',float(min(z[4] for z in leaves)))
    with open('/mnt/data/ineq1_mid100_leaves.txt','w') as out:
        out.write('All accepted leaf endpoints; lower bounds recomputed exactly by certify_ineq1_mid.py\n')
        for x in leaves:
            out.write(' '.join(map(str,x[:4]))+' '+str(x[5])+'\n')

if __name__=='__main__': main()
