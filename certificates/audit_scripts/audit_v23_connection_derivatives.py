#!/usr/bin/env python3
"""Exact symbolic regression for v23's concrete Gauss--Weingarten connection and second-form derivatives.

This validates the algebraic formulae for dirichletGraphSecondFormDerivative
and dirichletGraphConnectionDerivative on polynomial toy models against SymPy's
automatic differentiation.
"""
from fractions import Fraction as F
import random
import sympy as sp

random.seed(23024)
t = sp.symbols('t', real=True)
x = sp.symbols('x', real=True)
passed = 0

f = x**2 + x + 1
phi = sp.diff(f, x)
chiDD = -phi / (2 * sp.sqrt(f)**3)
chiDDD = sp.diff(chiDD, x)

for n in range(2, 6):
    alpha = [sp.Rational(random.randint(1, 9), random.randint(1, 5)) for _ in range(n)]
    i = random.randrange(n)
    j = random.randrange(n)
    k = random.randrange(n)
    m = random.randrange(n)

    e = [1 if l == i else 0 for l in range(n)]
    ej = [1 if l == j else 0 for l in range(n)]
    ek = [1 if l == k else 0 for l in range(n)]
    em = [1 if l == m else 0 for l in range(n)]

    S = sum(alpha)
    path_defect = f.subs(x, t + S) - sum(f.subs(x, t*e[l] + alpha[l]) for l in range(n))
    A0 = path_defect.subs(t, 0)
    assert A0 > 0

    W_spatial = [chiDD.subs(x, t*e[l] + alpha[l]) * ej[l] * ek[l] for l in range(n)]
    W_time = chiDD.subs(x, t + S) * sum(ej) * sum(ek)

    num = W_time * sp.sqrt(f.subs(x, t + S)) - sum(W_spatial[l] * sp.sqrt(f.subs(x, t*e[l] + alpha[l])) for l in range(n))
    den = sp.sqrt(path_defect)
    second_form_path = num / den

    # Actual SymPy derivative of second_form_path at t=0
    actual_second_form_deriv = sp.simplify(sp.diff(second_form_path, t).subs(t, 0))

    # Formula from DirichletGraphGaussWeingartenPathV23.lean:
    W_time_deriv = chiDDD.subs(x, S) * sum(ej) * sum(ek) * sum(e)
    sqrt_f_sum_deriv = phi.subs(x, S) / (2 * sp.sqrt(f.subs(x, S)))
    term1_prime = W_time_deriv * sp.sqrt(f.subs(x, S)) + W_time.subs(t, 0) * sqrt_f_sum_deriv

    term2_prime = 0
    for l in range(n):
        W_sp_deriv = chiDDD.subs(x, alpha[l]) * ej[l] * ek[l] * e[l]
        sqrt_f_sp_deriv = phi.subs(x, alpha[l]) * e[l] / (2 * sp.sqrt(f.subs(x, alpha[l])))
        term2_prime += W_sp_deriv * sp.sqrt(f.subs(x, alpha[l])) + W_spatial[l].subs(t, 0) * sqrt_f_sp_deriv

    num_prime0 = term1_prime - term2_prime
    num0 = num.subs(t, 0)
    den0 = sp.sqrt(A0)
    den_prime0 = (phi.subs(x, S) - phi.subs(x, alpha[i])) / (2 * sp.sqrt(A0))

    expected_second_form_deriv = sp.simplify((num_prime0 * den0 - num0 * den_prime0) / den0**2)
    assert sp.simplify(actual_second_form_deriv - expected_second_form_deriv) == 0, (n, alpha, i, j, k)

    # Connection path:
    f_m = f.subs(x, t*e[m] + alpha[m])
    termA = sp.sqrt(f_m) * W_spatial[m]
    termB = second_form_path * f_m / den
    conn_path = termA - termB

    actual_conn_deriv = sp.simplify(sp.diff(conn_path, t).subs(t, 0))

    sqrt_f_m_prime = phi.subs(x, alpha[m]) * e[m] / (2 * sp.sqrt(f.subs(x, alpha[m])))
    W_m_prime = chiDDD.subs(x, alpha[m]) * ej[m] * ek[m] * e[m]
    termA_prime = sqrt_f_m_prime * W_spatial[m].subs(t, 0) + sp.sqrt(f.subs(x, alpha[m])) * W_m_prime

    f_m_prime = phi.subs(x, alpha[m]) * e[m]
    numB_prime = expected_second_form_deriv * f.subs(x, alpha[m]) + second_form_path.subs(t, 0) * f_m_prime
    numB0 = second_form_path.subs(t, 0) * f.subs(x, alpha[m])
    termB_prime = (numB_prime * den0 - numB0 * den_prime0) / den0**2

    expected_conn_deriv = sp.simplify(termA_prime - termB_prime)
    assert sp.simplify(actual_conn_deriv - expected_conn_deriv) == 0, (n, alpha, i, j, k, m)

    passed += 1

print(f"PASS v23 connection and second-form path derivative regression: {passed} configurations")
print("Verified secondFormDerivative and connectionDerivative against exact symbolic differentiation.")
