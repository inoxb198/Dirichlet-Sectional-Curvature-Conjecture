"""Exact rational regression for the explicit graph frame/normal split.

The two-coordinate case uses Q=9+16=25, A=144, and F=169, so that
F=Q+A and all square roots entering the frame are rational:
sqrt(9)=3, sqrt(16)=4, sqrt(144)=12, sqrt(169)=13.
This tests the coordinate identities used by the Lean pointwise reconstruction,
not Lean elaboration or the analytic relationship among f, phi, and chi.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(20261023)
fi = [Q(9), Q(16)]
roots = [Q(3), Q(4)]
A, rootA = Q(144), Q(12)
F, rootF = Q(169), Q(13)
assert sum(fi) + A == F

for _ in range(250):
    W = [Q(rng.randint(-1000, 1000), rng.randint(1, 31)) for _ in range(2)]
    Wt = Q(rng.randint(-1000, 1000), rng.randint(1, 31))
    beta = (Wt * rootF - sum(W[i] * roots[i] for i in range(2))) / rootA
    gamma = [roots[i] * W[i] - beta * fi[i] / rootA for i in range(2)]
    # Spatial coordinate reconstruction: gamma_i/sqrt(f_i) + beta*sqrt(f_i)/sqrt(A).
    rec_spatial = [gamma[i] / roots[i] + beta * roots[i] / rootA for i in range(2)]
    # Time coordinate reconstruction, where tangent frame i has time entry 1/sqrt(F).
    rec_time = sum(gamma) / rootF + beta * rootF / rootA
    assert rec_spatial == W, (W, beta, gamma, rec_spatial)
    assert rec_time == Wt, (W, Wt, beta, gamma, rec_time)

# Check the sign convention beta = -<W,N>, where <N,N>=-1.
for _ in range(250):
    W = [Q(rng.randint(-1000, 1000), rng.randint(1, 31)) for _ in range(2)]
    Wt = Q(rng.randint(-1000, 1000), rng.randint(1, 31))
    normal = [roots[i] / rootA for i in range(2)] + [rootF / rootA]
    minkowski_pair = sum(W[i] * normal[i] for i in range(2)) - Wt * normal[2]
    beta = (Wt * rootF - sum(W[i] * roots[i] for i in range(2))) / rootA
    assert beta == -minkowski_pair
    assert sum(z * z for z in normal[:-1]) - normal[-1] ** 2 == -1

print("PASS explicit frame/normal reconstruction: 250 exact-rational vectors")
print("PASS timelike-normal coefficient sign and unit norm: 250 exact-rational vectors")
print("LIMIT: coordinate algebra only; no Lean elaboration or graph derivative constructor")
