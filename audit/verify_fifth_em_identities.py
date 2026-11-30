#!/usr/bin/env python3
"""Independent symbolic audit of the exact S5 telescoping residual identities."""
import sympy as sp
x = sp.symbols('x', positive=True)
M = lambda z: 1/(4*z**4) + 1/(2*z**5) + sp.Rational(5,12)/z**6 - sp.Rational(7,24)/z**8
B = lambda z: sp.Rational(1,2)/z**10
R = sp.factor(1/x**5 - (M(x)-M(x+1)))
R_expected = (2*x+1)*(60*x**4+120*x**3+102*x**2+42*x+7)/(24*x**8*(x+1)**8)
G = sp.factor(B(x)-B(x+1)-R)
G_expected = (2*x+1)*(198*x**6+594*x**5+839*x**4+688*x**3+341*x**2+96*x+12)/(24*x**10*(x+1)**10)
assert sp.simplify(R-R_expected) == 0
assert sp.simplify(G-G_expected) == 0
assert sp.Poly(sp.together(R_expected*24*x**8*(x+1)**8).expand(),x).all_coeffs()
assert all(c > 0 for c in sp.Poly(60*x**4+120*x**3+102*x**2+42*x+7,x).all_coeffs())
assert all(c > 0 for c in sp.Poly(198*x**6+594*x**5+839*x**4+688*x**3+341*x**2+96*x+12,x).all_coeffs())
print('PASS: exact S5 Euler–Maclaurin one-step residual identity')
print('PASS: exact telescoping B6 remainder-gap identity')
print('PASS: both residual numerators have strictly positive integer coefficients')
print('LIMIT: symbolic identity audit is independent validation, not Lean elaboration.')
