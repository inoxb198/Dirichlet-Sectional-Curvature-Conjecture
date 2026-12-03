#!/usr/bin/env python3
"""Independent symbolic check of reciprocal-power-series derivative algebra.

This script checks only the algebra after assuming S2'=-2*S3, S3'=-3*S4,
S4'=-4*S5. It is not a Lean elaboration or a proof of termwise differentiation.
"""
import sympy as sp

S2, S3, S4, S5 = sp.symbols("S2 S3 S4 S5", positive=True, nonzero=True)
S2p, S3p, S4p = -2*S3, -3*S4, -4*S5

f1 = 2*S3/S2**2
f2_expected = -6*S4/S2**2 + 8*S3**2/S2**3
f3_expected = 24*S5/S2**2 - 72*S3*S4/S2**3 + 48*S3**3/S2**4

# Replace derivatives by the recurrence of the reciprocal-power series.
f1_derivative = sp.diff(2*sp.Symbol("u")/sp.Symbol("v")**2, sp.Symbol("u"))
# Use a total derivative operator over the algebraic symbols S2,...,S5.
def D(expr):
    return sp.diff(expr, S2)*S2p + sp.diff(expr, S3)*S3p + sp.diff(expr, S4)*S4p

checks = [
    (sp.simplify(D(1/S2) - f1), "(1/S2)' = 2*S3/S2^2"),
    (sp.simplify(D(f1) - f2_expected), "(1/S2)'' formula"),
    (sp.simplify(D(f2_expected) - f3_expected), "(1/S2)''' formula"),
]
for residual, label in checks:
    if residual != 0:
        raise SystemExit(f"FAIL: {label}: residual={residual}")
    print(f"PASS: {label}")
print("LIMIT: this checks algebra only, not real-series convergence, termwise differentiation, Lean elaboration, or special-function identification.")
