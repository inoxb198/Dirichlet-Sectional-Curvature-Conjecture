"""Regression test for v22 signed-EM interval enclosures of phi'.

The Lean proof is the theorem in PhiPrimeIntervalEnclosureV22.lean. This script
independently checks the endpoint formulas as exact Fractions and samples the
resulting enclosure against high-precision Hurwitz-zeta values. It is a
regression test, not a replacement for Lean kernel checking.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import random
import sys
import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "certificates" / "audit_scripts"))
import audit_I_small_a_boxes_lean_em as base  # exact EM endpoint functions

mp.mp.dps = 80
random.seed(22023)

@lru_cache(None)
def phi_prime_interval(lo: F, hi: F):
    # Lean endpoint convention: N=20, P=2, signed EM tails.
    L2_hi = base.S(hi, 2)[0]
    U2_lo = base.S(lo, 2)[1]
    L3_hi = base.S(hi, 3)[0]
    U3_lo = base.S(lo, 3)[1]
    L4_hi = base.S(hi, 4)[0]
    U4_lo = base.S(lo, 4)[1]
    lower = 8 * L3_hi**2 / U2_lo**3 - 6 * U4_lo / L2_hi**2
    upper = 8 * U3_lo**2 / L2_hi**3 - 6 * L4_hi / U2_lo**2
    assert lower <= upper, (lo, hi, lower, upper)
    return lower, upper

def mpq(q: F):
    return mp.mpf(q.numerator) / q.denominator

def true_phi_prime(xq: F):
    x = mpq(xq)
    s2 = mp.zeta(2, x)
    s3 = mp.zeta(3, x)
    s4 = mp.zeta(4, x)
    return 8 * s3**2 / s2**3 - 6 * s4 / s2**2

# Test point and non-degenerate interval enclosures over several scales.
intervals = [
    (F(1, 20), F(1, 20)), (F(1, 10), F(11, 100)),
    (F(1, 5), F(1, 4)), (F(1, 2), F(3, 5)),
    (F(1), F(11, 10)), (F(2), F(5, 2)),
    (F(10), F(11)), (F(100), F(101)),
]
# Include a random selection of actual small-a leaves' relevant [bLo,aHi+bHi]
leaf_path = ROOT / "certificates" / "global_inequality_I_proof" / "leaves" / "ineq1_small_a_01_1_leaves.txt"
rows = []
for line in leaf_path.read_text().splitlines():
    if not line.strip() or line.startswith("#"):
        continue
    al, au, blo, bhi, *_ = line.split()
    rows.append(tuple(map(F, (blo, F(au) + F(bhi)))) )
for lo, hi in random.sample(rows, 40):
    if hi < lo:
        lo, hi = hi, lo
    intervals.append((lo, hi))

for lo, hi in intervals:
    lb, ub = phi_prime_interval(lo, hi)
    probes = {lo, hi, (lo + hi) / 2}
    if lo != hi:
        probes.add((2 * lo + hi) / 3)
        probes.add((lo + 2 * hi) / 3)
    for x in probes:
        y = true_phi_prime(x)
        # Convert exact rational bounds only at the final numeric comparison.
        assert mpq(lb) <= y + mp.mpf("1e-65"), (lo, hi, x, lb, y)
        assert y <= mpq(ub) + mp.mpf("1e-65"), (lo, hi, x, y, ub)

print(f"PASS v22 phi-prime interval regression: {len(intervals)} intervals; "
      f"{sum(3 if lo == hi else 5 for lo, hi in intervals)} point checks;")
print("all endpoint expressions evaluated as exact Fractions; sampled values "
      "checked at 80-digit precision")
print("LIMIT: numerical regression only; Lean theorem must be kernel-checked "
      "under the pinned toolchain")
