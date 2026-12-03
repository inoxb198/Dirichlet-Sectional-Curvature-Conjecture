#!/usr/bin/env python3
"""Generate exact rational corner constants for direct-I archive boxes.

This script is an independent staging tool for the Lean proof-carrying leaf
schema.  It evaluates the *same mathematical enclosures* with Python Fraction
arithmetic, outward-rounds the four constants to a 1e-18 rational grid, and
checks each exact corner margin.  It does not prove the resulting data inside
Lean; `SeriesScalarPositivityLeaf` still requires kernel-checked endpoint
comparison fields.  The output is deterministic and contains no floats.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import csv

ROOT = Path(__file__).resolve().parents[1]
LEAF_DIR = ROOT / "certificates/global_inequality_I_proof/leaves"
OUT = ROOT / "certificates/global_inequality_I_proof/series_scalar_corner_data.tsv"
N = 20
SCALE = 10**18


def square_main(x):
    return 1/x + F(1, 2)/x**2 + F(1, 6)/x**3 - F(1, 30)/x**5

def square_bound(x):
    return F(1, 42)/x**7

def cube_main(x):
    return F(1, 2)/x**2 + F(1, 2)/x**3 + F(1, 4)/x**4 - F(1, 12)/x**6

def cube_bound(x):
    return F(1, 12)/x**8

@lru_cache(None)
def s_bounds(x, m):
    partial = sum((F(1, (x+k)**m) for k in range(N)), F(0))
    y = x + N
    if m == 2:
        lo, rem = square_main(y), square_bound(y)
    elif m == 3:
        lo, rem = cube_main(y), cube_bound(y)
    else:
        raise ValueError(m)
    return partial + lo, partial + lo + rem

@lru_cache(None)
def f_bounds(x):
    lo, hi = s_bounds(x, 2)
    return F(1, 1)/hi, F(1, 1)/lo

@lru_cache(None)
def phi_bounds(x):
    l2, u2 = s_bounds(x, 2)
    l3, u3 = s_bounds(x, 3)
    return 2*l3/u2**2, 2*u3/l2**2

def floor_ticks(x):
    return x.numerator * SCALE // x.denominator

def ceil_ticks(x):
    return -((-x.numerator * SCALE) // x.denominator)

def frac_text(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"

def parse_boxes(name, expected_root):
    path = LEAF_DIR / name
    rows=[]
    for ln, line in enumerate(path.read_text().splitlines(), 1):
        if not line.strip() or line.lstrip().startswith('#') or line.startswith('All accepted'):
            continue
        parts=line.split()
        xlo,xhi,ylo,yhi=map(F,parts[:4])
        # These two archive files contain a depth column after the four box endpoints.
        depth=int(parts[4])
        if not (expected_root[0] <= xlo < xhi <= expected_root[1] and
                expected_root[2] <= ylo < yhi <= expected_root[3]):
            raise ValueError(f"{name}:{ln}: box outside the documented root")
        rows.append((xlo,xhi,ylo,yhi,depth))
    if not rows:
        raise ValueError(f"no rows in {path}")
    return path,rows

def make_record(region, index, row):
    xlo,xhi,ylo,yhi,depth=row
    # Lower bound for Δ uses its lower-left corner; φ and f/gap use upper/lower
    # corners justified by the Lean monotonicity bridge.
    D = f_bounds(xlo+ylo)[0] - f_bounds(xlo)[1] - f_bounds(ylo)[1]
    P = phi_bounds(xhi)[1]
    Fup = f_bounds(yhi)[1]
    G = phi_bounds(xhi+yhi)[1] - phi_bounds(ylo)[0]
    if not (D > 0 and P >= 0 and Fup >= 0 and G >= 0):
        raise ValueError((region,index,"corner assumptions fail",D,P,Fup,G))
    exact_margin = D**2 - P*Fup*G
    if exact_margin <= 0:
        raise ValueError((region,index,"exact corner margin is non-positive", exact_margin))
    d,p,f,g = floor_ticks(D), ceil_ticks(P), ceil_ticks(Fup), ceil_ticks(G)
    # Since D is rounded down and P,F,G are rounded up, this is the exact
    # common-denominator numerator of the rational corner margin.
    rounded_margin_num = d*d*SCALE - p*f*g
    if rounded_margin_num <= 0:
        raise ValueError((region,index,"outward-rounded corner margin is non-positive", rounded_margin_num))
    # Recheck rounding direction and exact rational margin independently.
    assert F(d,SCALE) <= D <= F(d+1,SCALE)
    assert P <= F(p,SCALE) and Fup <= F(f,SCALE) and G <= F(g,SCALE)
    assert F(rounded_margin_num,SCALE**3) == F(d,SCALE)**2-F(p,SCALE)*F(f,SCALE)*F(g,SCALE)
    return [region,index,frac_text(xlo),frac_text(xhi),frac_text(ylo),frac_text(yhi),depth,d,p,f,g,rounded_margin_num]

def main():
    specs = [
        ("mid100", "ineq1_mid100_leaves.txt", (F(1,10),F(100),F(1,10),F(100))),
        ("a005", "ineq1_a005_01_b01_100_leaves.txt", (F(1,20),F(1,10),F(1,10),F(100))),
    ]
    out_rows=[]; metadata=[]
    for region, filename, root in specs:
        path, rows = parse_boxes(filename, root)
        digest=sha256(path.read_bytes()).hexdigest()
        metadata.append((region, filename, len(rows), digest))
        for i,row in enumerate(rows):
            out_rows.append(make_record(region, i, row))
    with OUT.open('w', newline='') as f:
        f.write(f"# version=1\tN={N}\tgrid={SCALE}\tfields=region,index,xlo,xhi,ylo,yhi,depth,D_ticks,P_ticks,F_ticks,G_ticks,margin_num\n")
        for region, filename, count, digest in metadata:
            f.write(f"# source={filename}\trows={count}\tsha256={digest}\n")
        writer=csv.writer(f, delimiter='\t', lineterminator='\n')
        writer.writerow(["region","index","xlo","xhi","ylo","yhi","depth","D_ticks","P_ticks","F_ticks","G_ticks","margin_num"])
        writer.writerows(out_rows)
    print(f"Wrote {len(out_rows)} exact-rational leaf rows to {OUT.relative_to(ROOT)}")
    print(f"Series evaluations cached: {s_bounds.cache_info().currsize}; f: {f_bounds.cache_info().currsize}; phi: {phi_bounds.cache_info().currsize}")
    print("All rows have outward-directed 1e-18 rounding and strictly positive exact rounded margins.")
    print("This is a data-generation/audit result, not a Lean kernel proof.")

if __name__ == "__main__":
    main()
