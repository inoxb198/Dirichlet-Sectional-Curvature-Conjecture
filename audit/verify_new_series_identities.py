"""Exact symbolic audit of elementary series-precision identities.

This is a SymPy diagnostic for algebraic identities only. It is not a Lean
parser, does not check infinite-series inequalities, and is not a proof of the
special-function results.
"""
import sympy as sp

z, x = sp.symbols('z x', positive=True, finite=True)
checks = {
    'forward square telescope': 1/z**2 - ((1/z - 1/(z + 1)) + 1/(z**2*(z + 1))),
    'square upper-bound denominator': 1/x**2 + 1/x - (x + 1)/x**2,
    'inverse bound cancellation': (x**2/(x + 1))*((x + 1)/x**2) - 1,
    'cube telescope decomposition': (1/(z - 1)**2 - 1/z**2) - (2*z - 1)/(z**2*(z - 1)**2),
}
for name, expr in checks.items():
    reduced = sp.cancel(expr)
    if reduced != 0:
        raise SystemExit(f'FAIL: {name}: {reduced}')
    print(f'PASS: {name} normalizes to zero.')
print('LIMIT: these checks establish algebraic identities only, not inequalities or Lean elaboration.')
