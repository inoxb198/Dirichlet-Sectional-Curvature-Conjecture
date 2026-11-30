from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,'/mnt/data')
import certify_ineq1_mid100 as c
p=Path('/mnt/data/ineq1_mid100_leaves.txt')
rows=[]
for line in p.read_text().splitlines()[1:]:
    if not line.strip(): continue
    x1,x2,y1,y2,depth=line.split()
    row=(Q(x1),Q(x2),Q(y1),Q(y2),int(depth))
    rows.append(row)
assert rows
root=(Q(1,10),Q(100),Q(1,10),Q(100))
min_lb=None
for i,(al,au,bl,bu,d) in enumerate(rows):
    assert root[0] <= al < au <= root[1] and root[2] <= bl < bu <= root[3]
    lb=c.I_lower(al,au,bl,bu)
    if lb<=0: raise AssertionError(f'nonpositive box {i}, lb={lb}')
    min_lb=lb if min_lb is None or lb<min_lb else min_lb
# Check coverage on each open a-slab: the b intervals for boxes spanning its midpoint exactly cover the root b interval.
xs=sorted(set([r[0] for r in rows]+[r[1] for r in rows]))
for xl,xu in zip(xs,xs[1:]):
    if xl==xu: continue
    mid=(xl+xu)/2
    bs=sorted((bl,bu) for al,au,bl,bu,d in rows if al < mid < au)
    cur=root[2]
    for bl,bu in bs:
        if bl != cur: raise AssertionError(f'coverage gap/overlap in a-slab {xl},{xu}, at b={cur}, next={bl}')
        cur=bu
    if cur != root[3]: raise AssertionError(f'coverage ends early in a-slab {xl},{xu}: {cur}')
# Boundary coverage follows from closed boxes and adjacency of the checked slabs.
print('leaf_count',len(rows))
print('max_depth',max(r[4] for r in rows))
print('min_lower_bound_exact',min_lb)
print('min_lower_bound_decimal',float(min_lb))
print('coverage','PASS: all open a-slabs cover the full b interval; boxes are closed and contained in root')
