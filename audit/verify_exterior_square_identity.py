#!/usr/bin/env python3
"""Exact-rational regression checks for the exterior-square derivation.

This script checks small finite instances of the matrix identity (ES) and the
sharp Schur minimizer using Fraction arithmetic. The universal identity is
proved in proofs/v16_exterior_square_and_lorentzian_chain.md; finite examples
are a regression check, not a substitute for that algebraic derivation or a
Lean-kernel check.
"""
from fractions import Fraction as F
from random import Random


def delta(i: int, j: int) -> F:
    return F(int(i == j))


def check_entry_identity(seed: int = 7) -> None:
    rng = Random(seed)
    # Symbolic coefficient expansion: the only order-A^{-2} term is
    # p_i p_k p_j p_l - p_i p_l p_j p_k, which cancels by commutativity.
    # Verify its four-index specialization for a wide exact-rational sample.
    for _ in range(1000):
        A = F(rng.randint(1, 9), rng.randint(1, 9))
        d = [F(rng.randint(-5, 5), rng.randint(1, 9)) for _ in range(4)]
        p = [F(rng.randint(-5, 5), rng.randint(1, 9)) for _ in range(4)]
        i, j, k, l = (rng.randrange(4) for _ in range(4))

        def C(a: int, b: int) -> F:
            return d[a] * delta(a, b) - p[a] * p[b] / A

        compound = C(i, k) * C(j, l) - C(i, l) * C(j, k)
        expanded = (
            d[i] * d[j] * (delta(i, k) * delta(j, l) - delta(i, l) * delta(j, k))
            - (
                d[i] * delta(i, k) * p[j] * p[l]
                + p[i] * p[k] * d[j] * delta(j, l)
                - d[i] * delta(i, l) * p[j] * p[k]
                - p[i] * p[l] * d[j] * delta(j, k)
            ) / A
        )
        assert compound == expanded, (A, d, p, i, j, k, l)


def check_full_quadratic_identity() -> None:
    rng = Random(20261023)
    cases = 0
    for n in range(2, 8):
        for _ in range(20):
            A = F(rng.randint(1, 9), rng.randint(1, 7))
            d = [F(rng.randint(-4, 7), rng.randint(1, 7)) for _ in range(n)]
            p = [F(rng.randint(-5, 5), rng.randint(1, 7)) for _ in range(n)]
            x = [[F(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    x[i][j] = F(rng.randint(-5, 5), rng.randint(1, 7))
                    x[j][i] = -x[i][j]

            pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
            Cmat = [[d[i] * delta(i, j) - p[i] * p[j] / A
                     for j in range(n)] for i in range(n)]
            q_entry = F(0)
            for i, j in pairs:
                for k, l in pairs:
                    wedge = Cmat[i][k] * Cmat[j][l] - Cmat[i][l] * Cmat[j][k]
                    Hentry = (2 * A if (i, j) == (k, l) else F(0)) - wedge
                    q_entry += Hentry * x[i][j] * x[k][l]

            q_squares = sum(
                ((2 * A - d[i] * d[j]) * x[i][j] ** 2 for i, j in pairs), F(0)
            )
            q_squares += sum(
                (d[i] / A) * sum((p[j] * x[i][j] for j in range(n)), F(0)) ** 2
                for i in range(n)
            )
            assert q_entry == q_squares, (n, q_entry, q_squares)
            cases += 1
    print(f"PASS full exterior-square identity: {cases} exact-rational finite cases")



def check_full_ordered_contraction_identity() -> None:
    """Check the v17 all-ordered-index contraction normalization exactly."""
    rng = Random(1723)
    cases = 0
    for n in range(2, 7):
        for _ in range(8):
            A = F(rng.randint(1, 9), rng.randint(1, 8))
            d = [F(rng.randint(1, 7), rng.randint(1, 8)) for _ in range(n)]
            p = [F(rng.randint(-5, 5), rng.randint(1, 8)) for _ in range(n)]
            raw = [[F(rng.randint(-5, 5), rng.randint(1, 8)) for _ in range(n)]
                   for _ in range(n)]
            s = [[raw[i][j] - raw[j][i] for j in range(n)] for i in range(n)]
            Cmat = [[d[i] * delta(i, j) - p[i] * p[j] / A
                     for j in range(n)] for i in range(n)]
            lhs = F(0)
            for i in range(n):
                for j in range(n):
                    for k in range(n):
                        for l in range(n):
                            compound = Cmat[i][k] * Cmat[j][l] - Cmat[i][l] * Cmat[j][k]
                            id_wedge = delta(i, k) * delta(j, l) - delta(i, l) * delta(j, k)
                            gap = 2 * A * id_wedge - compound
                            lhs += s[i][j] * gap * s[k][l]
            diagonal_mass = sum(
                ((2 * A - d[i] * d[j]) * s[i][j] ** 2
                 for i in range(n) for j in range(n)), F(0))
            row_mass = sum(
                (d[i] * sum((p[j] * s[i][j] for j in range(n)), F(0)) ** 2
                 for i in range(n)), F(0))
            rhs = 2 * diagonal_mass + F(4, 1) / A * row_mass
            assert lhs == rhs, (n, lhs, rhs)
            cases += 1
    print(f"PASS full ordered-index contraction identity: {cases} exact-rational finite cases")


def check_sharp_schur_minimizer(seed: int = 31) -> None:
    rng = Random(seed)
    for _ in range(250):
        A = F(rng.randint(1, 7), rng.randint(1, 5))
        d = F(rng.randint(1, 7), rng.randint(1, 5))
        eta = [F(rng.randint(1, 9), rng.randint(1, 5)) for _ in range(4)]
        p = [F(rng.randint(-4, 4), rng.randint(1, 5)) for _ in eta]
        u = F(rng.randint(-5, 5), rng.randint(1, 5))
        Q = sum((p[j] ** 2 / eta[j] for j in range(len(eta))), F(0))
        z = [-d * u * p[j] / (eta[j] * (A + d * Q)) for j in range(len(eta))]
        lhs = sum((eta[j] * z[j] ** 2 for j in range(len(eta))), F(0))
        lhs += d / A * (u + sum((p[j] * z[j] for j in range(len(eta))), F(0))) ** 2
        rhs = d * u ** 2 / (A + d * Q)
        assert lhs == rhs, (lhs, rhs)
    print("PASS sharp Schur minimizer: 250 exact-rational equality cases")


if __name__ == "__main__":
    check_entry_identity()
    print("PASS compound rank-one entry identity: 1000 exact-rational cases")
    check_full_quadratic_identity()
    check_full_ordered_contraction_identity()
    check_sharp_schur_minimizer()
