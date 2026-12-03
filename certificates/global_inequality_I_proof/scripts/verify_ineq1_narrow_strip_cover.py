from fractions import Fraction as Q
from pathlib import Path
p=Path('/mnt/data/global_inequality_I_proof/leaves/ineq1_a005_01_b01_100_leaves.txt')
rows=[]
for line in p.read_text().splitlines():
    if not line.strip() or line.startswith('#'): continue
    x=line.split(); al,au,bl,bu=map(Q,x[:4]); depth=int(x[4])
    assert Q(1,20)<=al<au<=Q(1,10) and Q(1,10)<=bl<bu<=100
    rows.append((al,au,bl,bu,depth))
assert rows
xs=sorted({Q(1,20),Q(1,10)}|{r[0] for r in rows}|{r[1] for r in rows})
for xl,xu in zip(xs,xs[1:]):
    mid=(xl+xu)/2
    bs=sorted((r[2],r[3]) for r in rows if r[0]<mid<r[1])
    cur=Q(1,10)
    for bl,bu in bs:
        assert bl==cur,('gap/overlap',xl,xu,cur,bl)
        cur=bu
    assert cur==100,('end gap',xl,xu,cur)
print('PASS: accepted-leaf file covers [1/20,1/10] x [1/10,100]')
print('leaves=',len(rows),'max_depth=',max(r[4] for r in rows))
print('Note: positivity of each leaf is guaranteed by certify_ineq1_mid_strips_done.py, which only writes leaves after I_lower>0.')
