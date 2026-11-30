from fractions import Fraction as Q
from functools import lru_cache
N=20
MAX_DEPTH=45

def tail_bounds(y:Q,m:int):
    if m==2:
        base=1/y+Q(1,2)/y**2+Q(1,6)/y**3-Q(1,30)/y**5; nxt=Q(1,42)/y**7
    elif m==3:
        base=Q(1,2)/y**2+Q(1,2)/y**3+Q(1,4)/y**4-Q(1,12)/y**6+Q(1,12)/y**8-Q(3,20)/y**10; nxt=Q(5,12)/y**12
    else: raise ValueError(m)
    return base,base+nxt
@lru_cache(None)
def S_bounds(x:Q,m:int):
    part=sum((1/(x+k)**m for k in range(N)),Q(0))
    l,u=tail_bounds(x+N,m)
    return part+l,part+u
@lru_cache(None)
def f_bounds(x:Q):
    l,u=S_bounds(x,2); return 1/u,1/l
@lru_cache(None)
def phi_bounds(x:Q):
    l2,u2=S_bounds(x,2); l3,u3=S_bounds(x,3)
    return 2*l3/(u2*u2),2*u3/(l2*l2)

# Prove J(b)-3*b*(1-phi(100))>0, J=h^2-f(1-phi).
def lb(l:Q,u:Q):
    _,flhi=f_bounds(l); _,fu=f_bounds(u)
    phil,_=phi_bounds(l); ph100l,_=phi_bounds(Q(100))
    h_l=l-flhi
    r100=1-ph100l
    return h_l*h_l-fu*(1-phil)-3*u*r100

def cert(l,u,dep=0):
    z=lb(l,u)
    if z>0:return [(l,u,z,dep)]
    if dep>=MAX_DEPTH: raise RuntimeError((l,u,dep,float(z)))
    m=(l+u)/2
    return cert(l,m,dep+1)+cert(m,u,dep+1)

def main():
    leaves=cert(Q(1,10),Q(100))
    print('J(b)-3 b(1-phi(100)) certificate [0.1,100]')
    print('leaves',len(leaves),'max_depth',max(x[3] for x in leaves),'min lower',float(min(x[2] for x in leaves)))
    with open('/mnt/data/J_large_a_leaves.txt','w') as out:
        for l,u,z,d in leaves: out.write(f'{l} {u} depth={d}\n')
if __name__=='__main__':main()
