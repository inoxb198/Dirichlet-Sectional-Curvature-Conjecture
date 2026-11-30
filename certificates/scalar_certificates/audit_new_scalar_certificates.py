#!/usr/bin/env python3
"""Independent audit of the increment and phi/h terminal-box certificates.

This verifier uses its own endpoint-enclosure implementation (N=30 terms,
Euler--Maclaurin through B_8 with the B_10 signed remainder interval), rather
than importing either certificate generator. All pass/fail tests are exact
Fraction comparisons. It also verifies interval/rectangle coverage.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from pathlib import Path

ROOT=Path(__file__).resolve().parent
B={2:F(1,6),4:F(-1,30),6:F(1,42),8:F(-1,30),10:F(5,66)}
N=30; P=4

def rising(m,k):
    z=1
    for j in range(k): z*=m+j
    return z

@lru_cache(None)
def S_bounds(m,x):
    partial=sum((F(1)/(x+k)**m for k in range(N)),F(0))
    y=x+N
    tail=y**(1-m)/F(m-1)+F(1,2)*y**(-m)
    for r in range(1,P+1):
        tail += B[2*r]*F(rising(m,2*r-1),factorial(2*r))*y**(-m-2*r+1)
    rem=B[2*P+2]*F(rising(m,2*P+1),factorial(2*P+2))*y**(-m-2*P-1)
    assert rem>0
    return partial+tail, partial+tail+rem

@lru_cache(None)
def value_bounds(x):
    s2lo,s2hi=S_bounds(2,x); s3lo,s3hi=S_bounds(3,x)
    flo,fhi=F(1)/s2hi,F(1)/s2lo
    philo=2*s3lo/(s2hi*s2hi); phihi=2*s3hi/(s2lo*s2lo)
    return flo,fhi,philo,phihi

def lower_increment_box(a0,a1,b0,b1):
    dlow=value_bounds(a0+b0)[0]-value_bounds(a0)[1]-value_bounds(b0)[1]
    product_hi=value_bounds(a1)[3]*value_bounds(b1)[3]
    return dlow-F(2,5)*product_hi

def group_root(x0,x1,y0,y1,grid):
    for i in range(len(grid)-1):
      for j in range(i,len(grid)-1):
        if grid[i] <= x0 < x1 <= grid[i+1] and grid[j] <= y0 < y1 <= grid[j+1]:
          return (grid[i],grid[i+1],grid[j],grid[j+1])
    raise AssertionError(f'leaf not contained in a prescribed root: {(x0,x1,y0,y1)}')

def audit_rectangle_cover(rows, root):
    xlo,xhi,ylo,yhi=root
    xs=sorted({xlo,xhi,*[r[0] for r in rows],*[r[1] for r in rows]})
    assert xs[0]==xlo and xs[-1]==xhi
    for xa,xb in zip(xs,xs[1:]):
        if xa==xb: continue
        active=sorted((r[2],r[3]) for r in rows if r[0] <= xa and xb <= r[1])
        assert active, f'empty slab {(xa,xb)} in root {root}'
        cur=ylo
        for lo,hi in active:
            assert lo==cur, f'gap/overlap in slab {(xa,xb)}: expected {cur}, saw {(lo,hi)}'
            assert hi>lo
            cur=hi
        assert cur==yhi, f'right endpoint mismatch in slab {(xa,xb)}: {cur} != {yhi}'

def audit_increment():
    path=ROOT/'increment_2_5_leaves.txt'
    rows=[]
    for line in path.read_text().splitlines():
        x0,x1,y0,y1,dep=line.split()
        row=(F(x0),F(x1),F(y0),F(y1),int(dep))
        x0,x1,y0,y1,_=row
        assert F(1,100) <= x0 < x1 <= F(100)
        assert F(1,100) <= y0 < y1 <= F(100)
        low=lower_increment_box(x0,x1,y0,y1)
        assert low>0, f'failed leaf: {row}, lower={float(low)}'
        rows.append(row)
    grid=[F(1,100),F(1,10),F(1),F(10),F(100)]
    roots={}
    for row in rows:
        root=group_root(*row[:4],grid)
        roots.setdefault(root,[]).append(row)
    expected={(grid[i],grid[i+1],grid[j],grid[j+1]) for i in range(4) for j in range(i,4)}
    assert set(roots)==expected
    for root,leafrows in roots.items(): audit_rectangle_cover(leafrows,root)
    print(f'PASS increment certificate: {len(rows)} boxes, all exact lower bounds > 0, all 10 root rectangles tiled.')


def audit_phi_h():
    path=ROOT/'phi_h_comparison_leaves.txt'
    rows=[]; minlo=None
    for line in path.read_text().splitlines():
        parts=line.split()
        l,u,dep=F(parts[0]),F(parts[1]),int(parts[2])
        low=F(12,5)*(l-value_bounds(l)[1])-value_bounds(u)[3]
        assert low>0, f'failed phi/h leaf {(l,u,dep)}'
        if minlo is None or low<minlo: minlo=low
        rows.append((l,u,dep))
    rows.sort()
    assert rows and rows[0][0]==F(1,100) and rows[-1][1]==F(100)
    for i in range(len(rows)-1): assert rows[i][1]==rows[i+1][0], f'gap/overlap near {rows[i][1]}'
    assert all(l<u for l,u,_ in rows)
    print(f'PASS phi<h certificate: {len(rows)} intervals, contiguous cover, all exact lower bounds > 0, min diagnostic={float(minlo):.12g}.')

if __name__=='__main__':
    audit_increment(); audit_phi_h()
