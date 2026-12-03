#!/usr/bin/env python3
"""Independent exact-rational audit of the compact phi'' corner table.

Uses Fraction only. Reconstructs the signed-tail expressions independently from
its generator, verifies the exact source digest and interval partition, and
checks every stored ceil-rounded upper margin.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
import csv

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificates/global_inequality_I_proof"
LEAF_FILE = CERT / "leaves/phi_concavity_leaves.txt"
DATA_FILE = CERT / "phi_second_concavity_corner_data.tsv"
SCALE = 10**18
N = 20

EXPECTED_SOURCE = "19c319de15898eabce000793f0880080f422203af6aa3dc50306d891a093e7fc"
EXPECTED_COUNT = 17207

def main_term(x: F, m: int) -> F:
    if m == 2:
        return 1/x + F(1,2)/x**2 + F(1,6)/x**3 - F(1,30)/x**5
    if m == 3:
        return F(1,2)/x**2 + F(1,2)/x**3 + F(1,4)/x**4 - F(1,12)/x**6
    if m == 4:
        return F(1,3)/x**3 + F(1,2)/x**4 + F(1,3)/x**5 - F(1,6)/x**7
    if m == 5:
        return F(1,4)/x**4 + F(1,2)/x**5 + F(5,12)/x**6 - F(7,24)/x**8
    raise ValueError(m)

def tail_bound(x: F, m: int) -> F:
    return {2:F(1,42)/x**7, 3:F(1,12)/x**8,
            4:F(2,9)/x**9, 5:F(1,2)/x**10}[m]

@lru_cache(maxsize=None)
def enclosure(x: F, m: int) -> tuple[F,F]:
    head = sum((1/(x+k)**m for k in range(N)), F(0))
    tail_x = x + N
    lower = head + main_term(tail_x, m)
    upper = lower + tail_bound(tail_x, m)
    return lower, upper

def ceil_scaled(q: F) -> int:
    return -((-q.numerator*SCALE)//q.denominator)

def main() -> None:
    source_hash = sha256(LEAF_FILE.read_bytes()).hexdigest()
    assert source_hash == EXPECTED_SOURCE, (source_hash, EXPECTED_SOURCE)
    source_rows=[]
    for line in LEAF_FILE.read_text().splitlines():
        if line.strip():
            lo_s, hi_s, depth_s = line.split()
            source_rows.append((F(lo_s), F(hi_s), int(depth_s)))
    assert len(source_rows)==EXPECTED_COUNT
    cursor=F(1,20)
    for i,(lo,hi,depth) in enumerate(source_rows):
        assert lo==cursor, f"source partition mismatch at {i}: {lo} != {cursor}"
        assert lo<hi and hi<=10
        cursor=hi
    assert cursor==10

    raw = [line for line in DATA_FILE.read_text().splitlines() if line.strip() and not line.startswith("#")]
    rdr=csv.DictReader(raw,delimiter="\t")
    count=0; worst=None; min_tick=None
    for row,src in zip(rdr,source_rows, strict=True):
        lo,hi,depth=src
        assert (F(row['lo']),F(row['hi']),int(row['depth']))==src, (count,"row/source mismatch")
        l2,u2=enclosure(lo,2); l3,u3=enclosure(lo,3); l4,u4=enclosure(lo,4); l5,u5=enclosure(lo,5)
        lower2,_=enclosure(hi,2); lower3,_=enclosure(hi,3); lower4,_=enclosure(hi,4)
        w_upper=u5*u2*u2 - 3*lower3*lower4*lower2 + 2*u3**3
        ticks=int(row['W_upper_ticks'])
        assert w_upper < 0, (count, "exact W bound not negative")
        assert ticks < 0, (count, "rounded upper not negative")
        assert F(ticks,SCALE) >= w_upper, (count, "ceil rounding goes inward")
        assert ticks == ceil_scaled(w_upper), (count, "stored tick is not exact ceil")
        worst=w_upper if worst is None else max(worst,w_upper)
        min_tick=ticks if min_tick is None else max(min_tick,ticks)
        count+=1
    assert count==EXPECTED_COUNT
    print("PASS: independent exact-rational phi'' corner-table audit")
    print(f"PASS: source SHA-256 {source_hash}")
    print(f"PASS: {count} leaves partition [1/20,10] without gaps or overlaps")
    print("PASS: all S2/S3/S4/S5 finite-head + signed-tail endpoint calculations")
    print("PASS: every W upper margin is negative and every 1e-18 ceiling is exact")
    print(f"closest exact W upper = {float(worst):.15g}; closest tick = {min_tick}")
    print("LIMIT: this audits rational data, not Lean elaboration or the special-function/geometric theorems.")

if __name__ == '__main__': main()
