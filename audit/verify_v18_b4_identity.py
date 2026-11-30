#!/usr/bin/env python3
"""Exact-rational regression test for the b^-4 cancellation identity.

This checks the algebraic normal form, independently of the Lean source. It is
not a substitute for elaboration or for proving the analytic leaf bounds.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(0xB4042026)

def qrand(lo=-7, hi=7):
    den = rng.randint(1, 11)
    return Q(rng.randint(lo, hi), den)

for n in range(500):
    b = Q(rng.randint(1, 12), rng.randint(1, 9))
    p = qrand(1, 8)
    F = Q(rng.randint(1, 10), rng.randint(1, 15))
    q = (1 - F) / b**2
    omega = qrand(-8, 8)
    K = qrand(-8, 8)
    L = qrand(-8, 8)
    V = (2*K-L)/b
    phi_b = 2*b + b**3*omega
    phi_a_plus_b = p + b*L
    D = b*p + b**2*(K-F)
    f_b = b**2*F
    I = D**2 - p*f_b*(phi_a_plus_b-phi_b)
    lhs = I/b**4
    rhs = p**2*q + p*V + p*b*q*L + (K-F)**2 + p*F*b*omega
    assert lhs == rhs, (n, lhs, rhs)

print("PASS exact b^-4 cancellation identity: 500 rational parameter cases")
print("LIMIT: algebraic identity only; no analytic interval bounds or Lean kernel checks")
