"""Exact symbolic regression for v22's graph-defect/normal path formulae.

This validates algebraic formulae on polynomial toy models; it is not a Lean
proof and does not replace elaborating DirichletGraphDefectPathV22.lean.
"""
from fractions import Fraction as F
import random
import sympy as sp

random.seed(22024)
t = sp.symbols('t', real=True)
x = sp.symbols('x', real=True)
passed = 0

# A strictly positive polynomial on positive x, with nonzero defect for n >= 2.
f = x**2 + x + 1
phi = sp.diff(f, x)
for n in range(2, 8):
    alpha = [sp.Rational(random.randint(1, 9), random.randint(1, 5)) for _ in range(n)]
    i = random.randrange(n)
    e = [1 if j == i else 0 for j in range(n)]
    S = sum(alpha)
    path = f.subs(x, t + S) - sum(f.subs(x, t*e[j] + alpha[j]) for j in range(n))
    A0 = sp.simplify(path.subs(t, 0))
    assert A0 > 0
    path_deriv = sp.simplify(sp.diff(path, t).subs(t, 0))
    target = sp.simplify(phi.subs(x, S) - phi.subs(x, alpha[i]))
    assert sp.simplify(path_deriv - target) == 0, (n, alpha, i, path_deriv, target)

    # Test the tangent-frame path derivative: d(1/sqrt(f(x+tv)))/dt
    # is chiDD(x)*v, where chiDD=-phi/(2 f^(3/2)).
    for k in range(n):
        ek = [1 if j == k else 0 for j in range(n)]
        for j in range(n):
            tangent = ek[j] / sp.sqrt(f.subs(x, t*e[j] + alpha[j]))
            actual = sp.simplify(sp.diff(tangent, t).subs(t, 0))
            chiDDj = -phi.subs(x, alpha[j]) / (2 * sp.sqrt(f.subs(x, alpha[j]))**3)
            expected = sp.simplify(chiDDj * e[j] * ek[j])
            assert sp.simplify(actual - expected) == 0, (n, alpha, i, k, j, actual, expected)
        tangent_time = sum(ek) / sp.sqrt(f.subs(x, t + S))
        actual_time = sp.simplify(sp.diff(tangent_time, t).subs(t, 0))
        chiDDsum = -phi.subs(x, S) / (2 * sp.sqrt(f.subs(x, S))**3)
        expected_time = sp.simplify(chiDDsum * sum(ek) * sum(e))
        assert sp.simplify(actual_time - expected_time) == 0, (n, alpha, i, k, actual_time, expected_time)

    # Test the spatial and time normal derivative quotient rule used in Lean.
    A = A0
    Ap = target
    for j in range(n):
        numerator = sp.sqrt(f.subs(x, t*e[j] + alpha[j]))
        denominator = sp.sqrt(path)
        normal = numerator / denominator
        actual = sp.simplify(sp.diff(normal, t).subs(t, 0))
        numerator0 = sp.sqrt(f.subs(x, alpha[j]))
        numeratorPrime = sp.simplify(phi.subs(x, alpha[j]) * e[j] /
                                     (2 * sp.sqrt(f.subs(x, alpha[j]))))
        denominator0 = sp.sqrt(A)
        denominatorPrime = Ap / (2 * sp.sqrt(A))
        expected = sp.simplify((numeratorPrime*denominator0 -
                                numerator0*denominatorPrime) / denominator0**2)
        assert sp.simplify(actual - expected) == 0, (n, alpha, i, j, actual, expected)

    numerator = sp.sqrt(f.subs(x, t + S))
    denominator = sp.sqrt(path)
    normal = numerator / denominator
    actual = sp.simplify(sp.diff(normal, t).subs(t, 0))
    numerator0 = sp.sqrt(f.subs(x, S))
    numeratorPrime = phi.subs(x, S) / (2 * sp.sqrt(f.subs(x, S)))
    denominator0 = sp.sqrt(A)
    denominatorPrime = Ap / (2 * sp.sqrt(A))
    expected = sp.simplify((numeratorPrime*denominator0 -
                            numerator0*denominatorPrime) / denominator0**2)
    assert sp.simplify(actual - expected) == 0, (n, alpha, i, actual, expected)
    passed += 1

print(f"PASS v22 graph path derivative regression: {passed} rational polynomial configurations")
print("Checked the defect derivative, all tangent-frame inverse-square-root derivatives, and all spatial/time normal quotients exactly.")
print("LIMIT: symbolic regression only; Lean elaboration/kernel check remains required.")
