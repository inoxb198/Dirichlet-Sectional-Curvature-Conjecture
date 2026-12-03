from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,'/mnt/data')
import certify_J_large_a as c
rows=[]
for line in Path('/mnt/data/J_large_a_leaves.txt').read_text().splitlines():
    if not line.strip(): continue
    parts=line.split()
    l,u=Q(parts[0]),Q(parts[1])
    dep=int(parts[2].split('=')[1])
    rows.append((l,u,dep))
assert rows
rows.sort()
cur=Q(1,10); lower=None
for l,u,d in rows:
    assert Q(1,10)<=l<u<=100
    assert l==cur, ('gap/overlap',cur,l)
    cur=u
    lb=c.lb(l,u)
    assert lb>0, (l,u,lb)
    lower=lb if lower is None or lb<lower else lower
assert cur==100
print('J-tail interval certificate PASS')
print('leaves',len(rows),'max_depth',max(d for l,u,d in rows))
print('minimum_exact_lower_bound',lower)
print('minimum_decimal_diagnostic',float(lower))
