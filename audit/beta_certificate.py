#!/usr/bin/env python3
"""Exact-rational checker for K(a,b) > -1/2 on the Fisher--Rao Beta manifold.

No third-party packages are required. All endpoint calculations and all signs
used to accept/reject boxes use fractions.Fraction (exact rational arithmetic).
The only floating-point operations are for human-readable timing/decimal output.

Analytic inputs:
  * Euler--Maclaurin/Hurwitz-zeta enclosures stated in the accompanying note.
  * phi increasing, 0 < phi < 1; r' increasing with 1/2 < r' < 1.

The script certifies the finite boxes [1/100,10]^2 and [10,1000]x[1/100,10],
proves a one-dimensional auxiliary inequality on [0,1/100]x[1/100,35/100],
and certifies the limiting mixed-asymptotic gap on [1/100,10].
The remaining regions are handled analytically in the accompanying note.
"""
from fractions import Fraction as Q
from functools import lru_cache
from time import perf_counter

# ---------------- exact scalar enclosures from Hurwitz-zeta EM bounds --------
# p(x) = psi'(x) = zeta(2,x)
# v(x) = -psi''(x) = 2 zeta(3,x)
# w(x) = psi'''(x) = 6 zeta(4,x)
# Shift by ten terms so each EM tail is evaluated at y=x+10 >= 10.

@lru_cache(maxsize=None)
def pvw_enclosure(x: Q):
    assert x > 0
    ps = sum((Q(1) / (x + k) ** 2 for k in range(10)), Q(0))
    vs = sum((Q(2) / (x + k) ** 3 for k in range(10)), Q(0))
    ws = sum((Q(6) / (x + k) ** 4 for k in range(10)), Q(0))
    y = x + 10

    # If P=1/y+1/(2y^2)+1/(6y^3), then
    # P-1/(30y^5) < psi'(y) < P.
    P = 1 / y + 1 / (2 * y**2) + 1 / (6 * y**3)
    p_lo, p_hi = ps + P - 1 / (30 * y**5), ps + P

    # V < -psi''(y) < V+1/(6y^8).
    V = 1 / y**2 + 1 / y**3 + 1 / (2 * y**4) - 1 / (6 * y**6)
    v_lo, v_hi = vs + V, vs + V + 1 / (6 * y**8)

    # W < psi'''(y) < W+4/(3y^9).
    W = 2 / y**3 + 3 / y**4 + 2 / y**5 - 1 / y**7
    w_lo, w_hi = ws + W, ws + W + Q(4, 3) / y**9
    return p_lo, p_hi, v_lo, v_hi, w_lo, w_hi


@lru_cache(maxsize=None)
def functions_at(x: Q):
    """Enclosures (f,phi,r), where f=1/p, phi=v/p^2, r=p/v."""
    p_lo, p_hi, v_lo, v_hi, _, _ = pvw_enclosure(x)
    f = (1 / p_hi, 1 / p_lo)
    phi = (v_lo / p_hi**2, v_hi / p_lo**2)
    r = (p_lo / v_hi, p_hi / v_lo)
    return f, phi, r


@lru_cache(maxsize=None)
def rprime_at(x: Q):
    """Enclosure for r'(x)=-1+p(x)w(x)/v(x)^2."""
    p_lo, p_hi, v_lo, v_hi, w_lo, w_hi = pvw_enclosure(x)
    return (-1 + p_lo * w_lo / v_hi**2,
            -1 + p_hi * w_hi / v_lo**2)


# ---------------------- compact-box gap certificates ------------------------
# Let Delta=f(a+b)-f(a)-f(b), H=r(a+b)-r(a)-r(b),
# P=phi(a)phi(b)phi(a+b), G=2 Delta^2-P H.
# We prove G>0, equivalent to K>-1/2.
# Delta and H are increasing in each coordinate, as is P. This permits corner
# bounds rather than dependency-heavy natural interval evaluation.

def gap_box_lower(a_lo: Q, a_hi: Q, b_lo: Q, b_hi: Q):
    fa_lo, pa_lo, ra_lo = functions_at(a_lo)
    fb_lo, pb_lo, rb_lo = functions_at(b_lo)
    fs_lo, ps_lo, rs_lo = functions_at(a_lo + b_lo)

    fa_hi, pa_hi, ra_hi = functions_at(a_hi)
    fb_hi, pb_hi, rb_hi = functions_at(b_hi)
    fs_hi, ps_hi, rs_hi = functions_at(a_hi + b_hi)

    delta_lower = fs_lo[0] - fa_lo[1] - fb_lo[1]
    H_upper = rs_hi[1] - ra_hi[0] - rb_hi[0]
    P_upper = pa_hi[1] * pb_hi[1] * ps_hi[1]
    if delta_lower <= 0 or H_upper <= 0:
        return None
    return 2 * delta_lower**2 - P_upper * H_upper


def certify_gap_rectangle(a_lo: Q, a_hi: Q, b_lo: Q, b_hi: Q,
                          max_nodes: int = 1_000_000):
    """Adaptive exact-rational bisection; returns certificate summary."""
    stack = [(a_lo, a_hi, b_lo, b_hi, 0)]
    nodes = leaves = max_depth = 0
    min_lower = None
    start = perf_counter()
    while stack:
        al, au, bl, bu, depth = stack.pop()
        nodes += 1
        max_depth = max(max_depth, depth)
        lower = gap_box_lower(al, au, bl, bu)
        if lower is not None and lower > 0:
            leaves += 1
            if min_lower is None or lower < min_lower:
                min_lower = lower
            continue
        if nodes >= max_nodes:
            raise RuntimeError(f"gap certificate exceeded max_nodes at {(al, au, bl, bu)}")
        # Choose split dimension using exact rational relative widths.
        wa = (au - al) / (al + au)
        wb = (bu - bl) / (bl + bu)
        if wa >= wb:
            mid = (al + au) / 2
            stack.append((mid, au, bl, bu, depth + 1))
            stack.append((al, mid, bl, bu, depth + 1))
        else:
            mid = (bl + bu) / 2
            stack.append((al, au, mid, bu, depth + 1))
            stack.append((al, au, bl, mid, depth + 1))
    assert min_lower is not None and min_lower > 0
    return {
        "nodes": nodes, "leaves": leaves, "max_depth": max_depth,
        "min_lower": min_lower, "seconds": perf_counter() - start,
    }


# ----------------------- small-shape auxiliary gap -------------------------
# For 0<=a<=.01 and .01<=b<=.35, define
# S(a,b)=(phi(b)-a)^2-phi(b)(r'(a+b)-1/2).
# A lower bound on each box follows from phi increasing and r' increasing.

def S_box_lower(a_lo: Q, a_hi: Q, b_lo: Q, b_hi: Q):
    z_lo = functions_at(b_lo)[1][0]
    z_hi = functions_at(b_hi)[1][1]
    R_hi = rprime_at(a_hi + b_hi)[1] - Q(1, 2)
    # Minimize q(z)=(z-a_hi)^2-z*R_hi over [z_lo,z_hi].
    z_star = a_hi + R_hi / 2
    z_min = min(max(z_star, z_lo), z_hi)
    return (z_min - a_hi)**2 - z_min * R_hi


def certify_S_rectangle(max_nodes: int = 100_000):
    a_lo, a_hi, b_lo, b_hi = Q(0), Q(1, 100), Q(1, 100), Q(35, 100)
    # The enclosure verifies phi(.01)>.01, ensuring z-a_hi>0 throughout.
    assert functions_at(b_lo)[1][0] > a_hi
    stack = [(a_lo, a_hi, b_lo, b_hi, 0)]
    nodes = leaves = max_depth = 0
    min_lower = None
    start = perf_counter()
    while stack:
        al, au, bl, bu, depth = stack.pop()
        nodes += 1
        max_depth = max(max_depth, depth)
        lower = S_box_lower(al, au, bl, bu)
        if lower > 0:
            leaves += 1
            if min_lower is None or lower < min_lower:
                min_lower = lower
            continue
        if nodes >= max_nodes:
            raise RuntimeError(f"S certificate exceeded max_nodes at {(al, au, bl, bu)}")
        wa = (au - al) / Q(1, 100) if al == 0 else (au - al) / (al + au)
        wb = (bu - bl) / (bl + bu)
        if wa >= wb:
            mid = (al + au) / 2
            stack.append((mid, au, bl, bu, depth + 1))
            stack.append((al, mid, bl, bu, depth + 1))
        else:
            mid = (bl + bu) / 2
            stack.append((al, au, mid, bu, depth + 1))
            stack.append((al, au, bl, mid, depth + 1))
    assert min_lower is not None and min_lower > 0
    return {
        "nodes": nodes, "leaves": leaves, "max_depth": max_depth,
        "min_lower": min_lower, "seconds": perf_counter() - start,
    }


# -------------------------- mixed-tail limit -------------------------------
# For a>=M, b in [.01,10], G(a,b) approaches
# G_inf(b)=2(b-f(b))^2-phi(b)(b-r(b)). The three constituent functions
# b-f(b), b-r(b), phi(b) are increasing.

def Ginf_box_lower(b_lo: Q, b_hi: Q):
    f_lo = functions_at(b_lo)[0]
    f_hi = functions_at(b_hi)[0]
    phi_hi = functions_at(b_hi)[1][1]
    r_hi = functions_at(b_hi)[2]
    B_lower = b_lo - f_lo[1]
    C_upper = b_hi - r_hi[0]
    if B_lower <= 0 or C_upper <= 0:
        return None
    return 2 * B_lower**2 - phi_hi * C_upper


def certify_Ginf(max_nodes: int = 100_000):
    stack = [(Q(1, 100), Q(10), 0)]
    nodes = leaves = max_depth = 0
    min_lower = None
    start = perf_counter()
    while stack:
        lo, hi, depth = stack.pop()
        nodes += 1
        max_depth = max(max_depth, depth)
        lower = Ginf_box_lower(lo, hi)
        if lower is not None and lower > 0:
            leaves += 1
            if min_lower is None or lower < min_lower:
                min_lower = lower
            continue
        if nodes >= max_nodes:
            raise RuntimeError(f"G_inf certificate exceeded max_nodes at {(lo, hi)}")
        mid = (lo + hi) / 2
        stack.append((mid, hi, depth + 1))
        stack.append((lo, mid, depth + 1))
    assert min_lower is not None and min_lower > Q(1, 25_000)
    return {
        "nodes": nodes, "leaves": leaves, "max_depth": max_depth,
        "min_lower": min_lower, "seconds": perf_counter() - start,
    }


def fmt(result):
    return (f"nodes={result['nodes']}, leaves={result['leaves']}, "
            f"depth={result['max_depth']}, min_lower={float(result['min_lower']):.12g}, "
            f"seconds={result['seconds']:.3f}")


def main():
    t0 = perf_counter()
    # Analytic large-large tail after including both the Delta and H errors.
    # For m >= 10:
    # G >= (19/450 - 221/8000 - 33/51200) / m^2.
    large_large_margin = Q(19, 450) - Q(221, 8000) - Q(33, 51200)
    assert large_large_margin == Q(32147, 2304000) and large_large_margin > 0
    print("LARGE-LARGE ANALYTIC MARGIN:", large_large_margin)
    # Pointwise rational enclosures also verify the thresholds used in the
    # analytic small-shape arguments.
    phi_001 = functions_at(Q(1, 100))[1]
    phi_035 = functions_at(Q(35, 100))[1]
    assert phi_001[0] > Q(1, 100)
    assert phi_035[0] > Q(11, 20)

    print("phi(0.01) enclosure:", float(phi_001[0]), float(phi_001[1]))
    print("phi(0.35) enclosure:", float(phi_035[0]), float(phi_035[1]))

    compact = certify_gap_rectangle(Q(1, 100), Q(10), Q(1, 100), Q(10))
    print("COMPACT [0.01,10]^2:", fmt(compact))

    mixed = certify_gap_rectangle(Q(10), Q(1000), Q(1, 100), Q(10))
    print("MIXED [10,1000] x [0.01,10]:", fmt(mixed))

    small_strip = certify_S_rectangle()
    print("SMALL STRIP S>0:", fmt(small_strip))

    mixed_limit = certify_Ginf()
    print("MIXED LIMIT G_inf>0:", fmt(mixed_limit))

    # Exact-rational postconditions. These conservative rational margins,
    # rather than the float-formatted diagnostics above, are the assertions
    # relied upon in the accompanying proof note.
    assert compact["min_lower"] > Q(35, 1_000_000_000)  # 3.5e-8
    assert mixed["min_lower"] > Q(1, 50_000_000)       # 2.0e-8
    assert small_strip["min_lower"] > Q(25_191, 1_000_000_000)  # 2.5191e-5
    assert mixed_limit["min_lower"] > Q(1, 25_000)              # 4.0e-5
    print("EXACT RATIONAL MARGINS PASSED:")
    print("  compact G lower bound > 35/1,000,000,000")
    print("  mixed G lower bound   > 1/50,000,000")
    print("  small-strip S bound   > 25,191/1,000,000,000")
    print("  mixed-limit G_inf     > 1/25,000")
    print("  large-large G margin  > 32147/2304000 / m^2 for m >= 10")
    print(f"ALL CERTIFICATES PASSED in {perf_counter()-t0:.3f}s")

if __name__ == "__main__":
    main()
