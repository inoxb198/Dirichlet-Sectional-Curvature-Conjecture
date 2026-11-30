#!/usr/bin/env python3
"""Exact-rational certificate for Delta(a,b) > (2/5) phi(a) phi(b).

The compact square [1/100,100]^2 is covered by adaptive rational boxes.
Each box is accepted only if an exact Fraction lower bound is positive.
The remaining small-parameter and unbounded regimes are handled analytically
in proof_tail_inequality.md, using the previously established global bounds
phi''<0, phi < (12/5)h, and 1-phi(x) <= 1/(10 x^2) for x>=100.

No floating-point arithmetic is used for bounds, comparisons, or splitting.
The displayed decimal minimum at the end is diagnostic only.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from time import time

# Bernoulli numbers B_2,...,B_18, as exact rationals.
BERN = {
    2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30),
    10: F(5, 66), 12: F(-691, 2730), 14: F(7, 6),
    16: F(-3617, 510), 18: F(43867, 798),
}
N_TERMS = 20
P_EM = 8


def rising(m: int, k: int) -> int:
    z = 1
    for j in range(k):
        z *= m + j
    return z


@lru_cache(None)
def tail_em(m: int, y: F) -> tuple[F, F]:
    """Euler--Maclaurin enclosure for S_m(y)=sum_{k>=0}(y+k)^(-m).

    Truncate after B_16. For positive y, the Hurwitz-zeta EM remainder has
    the sign of the first omitted term and magnitude at most that term.
    Since B_18>0, the remainder is in [0, first_omitted_term].
    """
    z = y ** (1 - m) / F(m - 1) + F(1, 2) * y ** (-m)
    for r in range(1, P_EM + 1):
        z += (BERN[2 * r] * F(rising(m, 2 * r - 1), factorial(2 * r))
              * y ** (-m - 2 * r + 1))
    omitted = (BERN[2 * P_EM + 2]
               * F(rising(m, 2 * P_EM + 1), factorial(2 * P_EM + 2))
               * y ** (-m - 2 * P_EM - 1))
    assert omitted > 0
    return z, z + omitted


@lru_cache(None)
def Sm(m: int, x: F) -> tuple[F, F]:
    """Exact-rational interval enclosure for S_m(x), x rational positive."""
    partial = sum((F(1) / (x + k) ** m for k in range(N_TERMS)), F(0))
    lo, hi = tail_em(m, x + N_TERMS)
    return partial + lo, partial + hi


@lru_cache(None)
def scalar_bounds(x: F) -> tuple[F, F, F, F]:
    """Return (f_lo,f_hi,phi_lo,phi_hi) for f=1/S_2, phi=2S_3/S_2^2."""
    s2_lo, s2_hi = Sm(2, x)
    s3_lo, s3_hi = Sm(3, x)
    f_lo, f_hi = F(1) / s2_hi, F(1) / s2_lo
    phi_lo = 2 * s3_lo / (s2_hi * s2_hi)
    phi_hi = 2 * s3_hi / (s2_lo * s2_lo)
    return f_lo, f_hi, phi_lo, phi_hi


def phi_prime_lower(x: F) -> F:
    """A rational lower bound for phi'(x)=8S3^2/S2^3-6S4/S2^2."""
    s2_lo, s2_hi = Sm(2, x)
    s3_lo, _ = Sm(3, x)
    _, s4_hi = Sm(4, x)
    return 8 * s3_lo * s3_lo / (s2_hi ** 3) - 6 * s4_hi / (s2_lo ** 2)


# Pointwise rational checks used in the analytic small/tail regimes.
assert phi_prime_lower(F(11, 100)) > F(3, 2)
assert scalar_bounds(F(1, 10))[2] > F(1, 20)
assert scalar_bounds(F(10))[2] > F(9, 10)


BOXES_CHECKED = 0
MAX_DEPTH = 0
ACCEPTED = 0
MIN_ACCEPTED_LOWER = None
LEAVES = []
START = time()


def certify_box(a0: F, a1: F, b0: F, b1: F, depth: int = 0) -> None:
    """Certify every point in [a0,a1]x[b0,b1] by monotone-corner bounds."""
    global BOXES_CHECKED, MAX_DEPTH, ACCEPTED, MIN_ACCEPTED_LOWER, LEAVES
    BOXES_CHECKED += 1
    MAX_DEPTH = max(MAX_DEPTH, depth)

    # Delta increases in both variables:
    # d/da Delta = phi(a+b)-phi(a)>0, likewise for d/db.
    delta_lower = (scalar_bounds(a0 + b0)[0]
                   - scalar_bounds(a0)[1]
                   - scalar_bounds(b0)[1])
    # phi increases; hence its product is bounded above at the upper-right corner.
    product_upper = scalar_bounds(a1)[3] * scalar_bounds(b1)[3]
    exact_lower = delta_lower - F(2, 5) * product_upper

    if exact_lower > 0:
        ACCEPTED += 1
        LEAVES.append((a0, a1, b0, b1, depth))
        if MIN_ACCEPTED_LOWER is None or exact_lower < MIN_ACCEPTED_LOWER:
            MIN_ACCEPTED_LOWER = exact_lower
        return

    if depth >= 40:
        raise RuntimeError(
            "Certificate failed to close at depth 40: "
            f"box=({a0},{a1})x({b0},{b1}), lower={float(exact_lower)}"
        )

    # Choose the dimension of larger relative width, comparing ratios exactly.
    if a1 / a0 >= b1 / b0:
        mid = (a0 + a1) / 2
        certify_box(a0, mid, b0, b1, depth + 1)
        certify_box(mid, a1, b0, b1, depth + 1)
    else:
        mid = (b0 + b1) / 2
        certify_box(a0, a1, b0, mid, depth + 1)
        certify_box(a0, a1, mid, b1, depth + 1)


def main() -> None:
    global START
    START = time()
    # Roots with i<=j certify the upper-triangular set of scale rectangles;
    # symmetry Delta(a,b)=Delta(b,a), phi(a)phi(b)=phi(b)phi(a) certifies
    # the reflected rectangles. Their union is exactly [1/100,100]^2.
    grid = [F(1, 100), F(1, 10), F(1), F(10), F(100)]
    for i in range(len(grid) - 1):
        for j in range(i, len(grid) - 1):
            certify_box(grid[i], grid[i + 1], grid[j], grid[j + 1])

    assert ACCEPTED > 0 and MIN_ACCEPTED_LOWER is not None
    leaf_path = __import__("pathlib").Path(__file__).with_name("increment_2_5_leaves.txt")
    leaf_path.write_text("\n".join(" ".join(map(str, row)) for row in LEAVES) + "\n")
    print("PASS: Delta(a,b) > (2/5) phi(a) phi(b) on [1/100,100]^2")
    print(f"Saved terminal-box endpoints: {leaf_path.name}")
    print(f"Accepted terminal boxes: {ACCEPTED}")
    print(f"Boxes checked including internal nodes: {BOXES_CHECKED}")
    print(f"Maximum recursion depth: {MAX_DEPTH}")
    print(f"Minimum accepted exact-rational lower bound > 0; diagnostic decimal: {float(MIN_ACCEPTED_LOWER):.12g}")
    print(f"Scalar endpoint enclosures cached: {scalar_bounds.cache_info().currsize}")
    print(f"Elapsed seconds (diagnostic): {time() - START:.3f}")


if __name__ == "__main__":
    main()
