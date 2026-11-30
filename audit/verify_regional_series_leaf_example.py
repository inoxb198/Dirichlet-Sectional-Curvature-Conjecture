"""Independent exact-Fraction audit for RegionalSeriesLeafExamples.lean.

Recomputes the N=20 signed Euler--Maclaurin endpoint bounds used by the first
archived direct-I leaf and checks each outward-rounded Lean constant and the
positive rational corner margin.  It does not replace Lean kernel checking.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

N = 20
SCALE = 10**18
ROOT = Path(__file__).resolve().parents[1]
LEAF = ROOT / "certificates/global_inequality_I_proof/leaves/ineq1_mid100_leaves.txt"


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
        lo, tail = square_main(y), square_bound(y)
    elif m == 3:
        lo, tail = cube_main(y), cube_bound(y)
    else:
        raise ValueError(m)
    return partial + lo, partial + lo + tail


@lru_cache(None)
def f_bounds(x):
    lo, hi = s_bounds(x, 2)
    return 1/hi, 1/lo


@lru_cache(None)
def phi_bounds(x):
    l2, u2 = s_bounds(x, 2)
    l3, u3 = s_bounds(x, 3)
    return 2*l3/u2**2, 2*u3/l2**2


def floor_grid(x):
    return F((x.numerator*SCALE)//x.denominator, SCALE)


def ceil_grid(x):
    return F(-((-x.numerator*SCALE)//x.denominator), SCALE)


def main():
    rows = [line.split() for line in LEAF.read_text().splitlines() if line.strip()]
    al, au, bl, bu = map(F, rows[1][:4])
    assert (al, au, bl, bu) == (
        F(1, 10), F(263143, 2621440), F(1, 10), F(132071, 1310720)
    )
    D = f_bounds(al+bl)[0] - f_bounds(al)[1] - f_bounds(bl)[1]
    P = phi_bounds(au)[1]
    Fup = f_bounds(bu)[1]
    G = phi_bounds(au+bu)[1] - phi_bounds(bl)[0]
    constants = (floor_grid(D), ceil_grid(P), ceil_grid(Fup), ceil_grid(G))
    expected = (
        F(9176322676742353, 500000000000000000),
        F(195272672711496013, 1000000000000000000),
        F(2001505519766153, 200000000000000000),
        F(171662838226991547, 1000000000000000000),
    )
    assert constants == expected, (constants, expected)
    d, p, f, g = constants
    margin = d*d - p*f*max(g, F(0))
    assert d > 0 and p >= 0 and f >= 0 and margin > 0
    # Direction of rounding is critical for soundness.
    assert d <= D and P <= p and Fup <= f and G <= g
    print("PASS: first archived direct-I leaf constants match Lean source")
    print("PASS: all four rounded corner bounds are outward-directed exact rationals")
    print("PASS: exact rational corner margin is strictly positive")
    print("margin numerator bits:", margin.numerator.bit_length())
    print("margin denominator bits:", margin.denominator.bit_length())
    print("NOTE: this is an independent rational-data audit, not a Lean build.")


if __name__ == "__main__":
    main()
