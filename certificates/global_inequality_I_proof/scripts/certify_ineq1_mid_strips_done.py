from fractions import Fraction as Q
import sys, time
sys.path.insert(0,'/mnt/data')
import certify_ineq1_mid100 as base
MAX_DEPTH=45

def cert(al,au,bl,bu,dep=0):
    lb=base.I_lower(al,au,bl,bu)
    if lb>0:
        return [(al,au,bl,bu,lb,dep)]
    if dep>=MAX_DEPTH:
        raise RuntimeError(f'uncertified box {(al,au,bl,bu)} depth={dep} lower={float(lb)}')
    wa=(au-al)/max(al,Q(1,100))
    wb=(bu-bl)/max(bl,Q(1,100))
    if wa>=wb:
        mid=(al+au)/2
        return cert(al,mid,bl,bu,dep+1)+cert(mid,au,bl,bu,dep+1)
    mid=(bl+bu)/2
    return cert(al,au,bl,mid,dep+1)+cert(al,au,mid,bu,dep+1)

cases=[
 ('a005_01_b01_100',(Q(1,20),Q(1,10),Q(1,10),Q(100))),
 ('square005_01',(Q(1,20),Q(1,10),Q(1,20),Q(1,10))),
]
for name,box in cases:
    t=time.time(); print('start',name,flush=True)
    leaves=cert(*box)
    p=f'/mnt/data/ineq1_{name}_leaves.txt'
    with open(p,'w') as out:
        out.write('# al au bl bu depth; lower bound is recomputed exactly by verify_ineq1_mid_strips.py\n')
        for row in leaves: out.write(' '.join(map(str,row[:4]))+' '+str(row[-1])+'\n')
    print(name,'PASS','leaves',len(leaves),'depth',max(x[-1] for x in leaves),
          'min_lower',float(min(x[4] for x in leaves)),'seconds',round(time.time()-t,2),flush=True)
