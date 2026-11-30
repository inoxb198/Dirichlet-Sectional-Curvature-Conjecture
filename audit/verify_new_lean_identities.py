#!/usr/bin/env python3
"""Independent symbolic audit of the added Schur and increment identities.

This checks algebraic normalization only. It does not parse or compile Lean and
is not a substitute for kernel verification.
"""
import sympy as sp

A, d, q, u, p, m = sp.symbols("A d q u p m", nonzero=True, real=True)
# Difference identity used in SchurScalar.lean.
left = m + d/A*(u+p)**2 - d*u**2/(A+d*q)
right = (m - p**2/q) + ((A+d*q)/(A*q))*(p + d*q*u/(A+d*q))**2
schur_residual = sp.factor(left - right)
assert schur_residual == 0, schur_residual

# Equality case in the scalar Schur lower bound.
equality = (d*q*u/(A+d*q))**2/q + d/A*(u - d*q*u/(A+d*q))**2 - d*u**2/(A+d*q)
equality_residual = sp.factor(equality)
assert equality_residual == 0, equality_residual

# Exact Schur denominator cancellation.
D, N, C, U = sp.symbols("D N C U", nonzero=True, real=True)
tail_residual = sp.factor(C*U*D/(A*D+N) - C*U/(A+N/D))
assert tail_residual == 0, tail_residual

# Pointwise weighted Cauchy--Schwarz factorization used by the Finset lemma.
c, eta, z0 = sp.symbols("c eta z0", nonzero=True, real=True)
cs_residual = sp.factor((c*z0)**2 - (c**2/eta)*(eta*z0**2))
assert cs_residual == 0, cs_residual

# Increment split identity.
x, y, z = sp.symbols("x y z", real=True)
f = sp.Function("f")
increment = lambda a, b: f(a+b) - f(a) - f(b)
split_residual = sp.simplify((f(x+y+z)-f(x)-f(y)-f(z)) - (increment(x,y)+increment(x+y,z)))
assert split_residual == 0, split_residual

print("PASS: Schur sum-of-squares identity normalizes to zero.")
print("PASS: sharpness/equality identity normalizes to zero.")
print("PASS: Schur denominator cancellation normalizes to zero.")
print("PASS: pointwise weighted Cauchy--Schwarz factorization normalizes to zero.")
print("PASS: three-coordinate increment split normalizes to zero.")
print("LIMIT: symbolic identities are not Lean elaboration/kernel checks.")
