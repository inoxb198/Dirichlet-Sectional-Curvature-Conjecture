#!/usr/bin/env python3
"""Generate outward-rounded rational upper bounds for the compact phi'' numerator.

All arithmetic uses fractions.Fraction. The endpoint formulas use exactly N=20
partial terms and the proved low-order signed-tail enclosures for S2,S3,S4,S5.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/global_inequality_I_proof"
LEAVES = CERT / "leaves/phi_concavity_leaves.txt"
OUT = CERT / "phi_second_concavity_corner_data.tsv"
N = 20
SCALE = 10**18

def main(x, m):
    if m == 2:
        return 1/x + F(1,2)/x**2 + F(1,6)/x**3 - F(1,30)/x**5
    if m == 3:
        return F(1,2)/x**2 + F(1,2)/x**3 + F(1,4)/x**4 - F(1,12)/x**6
    if m == 4:
        return F(1,3)/x**3 + F(1,2)/x**4 + F(1,3)/x**5 - F(1,6)/x**7
    if m == 5:
        return F(1,4)/x**4 + F(1,2)/x**5 + F(5,12)/x**6 - F(7,24)/x**8
    raise ValueError(m)

def bound(x, m):
    return {2:F(1,42)/x**7, 3:F(1,12)/x**8,
            4:F(2,9)/x**9, 5:F(1,2)/x**10}[m]

@lru_cache(None)
def s_bounds(x, m):
    partial = sum((F(1, (x+k)**m) for k in range(N)), F(0))
    y = x + N
    return partial + main(y,m), partial + main(y,m) + bound(y,m)

def interval_s(l, u, m):
    # Each reciprocal-power series is decreasing; lower at u and upper at l.
    return s_bounds(u,m)[0], s_bounds(l,m)[1]

def ceil_ticks(q):
    return -((-q.numerator * SCALE) // q.denominator)

def frac(q):
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"

def read_leaves():
    rows=[]
    for no,line in enumerate(LEAVES.read_text().splitlines(),1):
        if not line.strip(): continue
        p=line.split(); lo,hi=F(p[0]),F(p[1]); depth=int(p[2])
        if not (F(1,20) <= lo < hi <= F(10)):
            raise ValueError(f"leaf {no} outside root: {lo}, {hi}")
        rows.append((lo,hi,depth))
    rows.sort()
    cur=F(1,20)
    for lo,hi,_ in rows:
        if lo != cur: raise ValueError(f"gap/overlap: expected {cur}, found {lo}")
        cur=hi
    if cur != 10: raise ValueError(f"cover ends at {cur}, not 10")
    return rows

def main_run():
    rows=read_leaves()
    digest=sha256(LEAVES.read_bytes()).hexdigest()
    out=[f"# version=1\tN={N}\tgrid={SCALE}\tsource_sha256={digest}\tcount={len(rows)}\n",
         "lo\thi\tdepth\tW_upper_ticks\n"]
    values=[]
    for i,(lo,hi,depth) in enumerate(rows):
        l2,u2=interval_s(lo,hi,2)
        l3,u3=interval_s(lo,hi,3)
        l4,u4=interval_s(lo,hi,4)
        l5,u5=interval_s(lo,hi,5)
        W=u5*u2*u2 - 3*l3*l4*l2 + 2*u3**3
        if W >= 0: raise ValueError(f"row {i}: W upper nonnegative: {W}")
        ticks=ceil_ticks(W)
        if ticks >= 0: raise ValueError(f"row {i}: rounded upper is nonnegative: {ticks}")
        if F(ticks,SCALE) < W: raise AssertionError("ceil direction error")
        values.append(W)
        out.append(f"{frac(lo)}\t{frac(hi)}\t{depth}\t{ticks}\n")
    OUT.write_text(''.join(out))
    print("PASS: exact-rational compact phi'' corner table")
    print(f"leaves={len(rows)} max_depth={max(d for _,_,d in rows)}")
    print(f"all exact W-upper margins negative; closest upper={float(max(values)):.15g}")
    print(f"source_sha256={digest}")
    print(f"output={OUT.relative_to(ROOT)} ({OUT.stat().st_size} bytes)")

if __name__ == '__main__': main_run()
