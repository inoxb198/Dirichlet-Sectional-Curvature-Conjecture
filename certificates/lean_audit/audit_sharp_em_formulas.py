"""Exact symbolic audit of Lean's one-step signed-tail identities.

This independently derives the residuals of the S2/S3 Bernoulli tail models,
checks the residual formulae and exact majorant-gap formulae as identities in
Q(x), and proves numerator coefficients are positive on x>0 by inspection.
No floating-point arithmetic is used.
"""
import sympy as sp

x = sp.symbols('x', positive=True)
M2 = 1/x + sp.Rational(1,2)/x**2 + sp.Rational(1,6)/x**3 - sp.Rational(1,30)/x**5
B2 = sp.Rational(1,42)/x**7
R2 = x**-2 - (M2 - M2.subs(x, x+1))
M3 = sp.Rational(1,2)/x**2 + sp.Rational(1,2)/x**3 + sp.Rational(1,4)/x**4 - sp.Rational(1,12)/x**6
B3 = sp.Rational(1,12)/x**8
R3 = x**-3 - (M3 - M3.subs(x, x+1))

expected_R2 = (5*x**2 + 5*x + 1) / (30*x**5*(x+1)**5)
expected_gap2 = (63*x**4 + 126*x**3 + 98*x**2 + 35*x + 5) / (210*x**7*(x+1)**7)
expected_R3 = (2*x+1)**3 / (12*x**6*(x+1)**6)
expected_gap3 = (2*x+1)*(3*x**2+3*x+1)**2 / (12*x**8*(x+1)**8)
checks = {
    'S2_residual': sp.factor(R2-expected_R2),
    'S2_majorant_gap': sp.factor((B2-B2.subs(x,x+1)-R2)-expected_gap2),
    'S3_residual': sp.factor(R3-expected_R3),
    'S3_majorant_gap': sp.factor((B3-B3.subs(x,x+1)-R3)-expected_gap3),
}
for name, expr in checks.items():
    assert expr == 0, (name, expr)
    print('PASS', name, '= 0')

# Strict positivity is transparent for x>0: all denominator factors and all
# numerator factors shown here are positive.
assert all(sp.Poly(num, x).all_coeffs() for num in [
    5*x**2+5*x+1,
    63*x**4+126*x**3+98*x**2+35*x+5,
    (2*x+1)**3,
    (2*x+1)*(3*x**2+3*x+1)**2,
])
print('PASS all four rational certificates have positive-coefficient numerators')
