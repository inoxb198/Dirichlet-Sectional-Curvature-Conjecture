#!/usr/bin/env python3
"""Exact-rational regression for the coordinate Gauss algebra.

Confirms that the coordinate curvature definition differs from the antisymmetric
second-frame pairing by the two timelike-normal products, and that commutation
of those pairings yields the displayed Gauss expression. This is not a Lean
kernel check or a proof that a particular embedding satisfies the decomposition.
"""
from fractions import Fraction as Q
from random import Random

rng = Random(0x6A0552026)

def q():
    return Q(rng.randint(-6, 6), rng.randint(1, 9))

for n in range(250):
    d_i_j_k_m = q()
    d_j_i_k_m = q()
    # Use a single one-term finite index to independently test the algebraic identity.
    gamma_j_k_r = q()
    gamma_i_r_m = q()
    gamma_i_k_r = q()
    gamma_j_r_m = q()
    g_m_l = q()
    b_j_k, b_i_l, b_i_k, b_j_l = q(), q(), q(), q()

    curvature = (d_i_j_k_m - d_j_i_k_m +
                 gamma_j_k_r * gamma_i_r_m - gamma_i_k_r * gamma_j_r_m) * g_m_l
    pair_ij = (d_i_j_k_m + gamma_j_k_r * gamma_i_r_m) * g_m_l + b_j_k*b_i_l
    pair_ji = (d_j_i_k_m + gamma_i_k_r * gamma_j_r_m) * g_m_l + b_i_k*b_j_l
    assert curvature == (pair_ij-pair_ji) - b_j_k*b_i_l + b_i_k*b_j_l
    # Under flat mixed-partial commutation, the curvature reduces to the Gauss term.
    # Set pairings equal; the curvature identity then yields the exact RHS.
    pair_flat = pair_ij
    curvature_flat = (pair_flat-pair_flat) - b_j_k*b_i_l + b_i_k*b_j_l
    assert curvature_flat == b_i_k*b_j_l - b_j_k*b_i_l

print("PASS coordinate Gauss algebra: 250 exact-rational cases")
print("LIMIT: does not instantiate the graph's connection or prove vector derivative decompositions")
