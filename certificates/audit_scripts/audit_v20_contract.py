#!/usr/bin/env python3
"""Source/data contract audit for the v20 curvature package.

This deliberately does not claim Lean parsing or kernel checking. It checks the
exact rational data emitted by the exporter, their algebraic margin formulae,
the expected leaf counts, and that the end-to-end root imports the new generic
path-differentiation module. All margin calculations use Fraction exactly.
"""
from fractions import Fraction as F
from pathlib import Path
import csv

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT.parent


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def q(s):
    return F(s)

small_a = rows(ROOT / "v20_leaf_constants" / "small_a_scaled_leaves.tsv")
assert len(small_a) == 10567, len(small_a)
expected_a = {"small_a_01_1": 10533, "small_a_1_10": 33, "small_a_10_100": 1}
for region, count in expected_a.items():
    rs = [r for r in small_a if r["region"] == region]
    assert len(rs) == count, (region, len(rs))
for r in small_a:
    delta, phi, fup, gap, margin = map(q, (
        r["delta_ratio_lower"], r["phi_ratio_upper"], r["f_upper"],
        r["gap_ratio_upper"], r["formal_schema_margin"]))
    exact_margin = delta**2 - phi * fup * max(gap, F(0))
    assert delta > 0 and phi >= 0 and fup >= 0
    assert margin == exact_margin and margin > 0, (r["region"], r["leaf_index"])

small_b = rows(ROOT / "v20_leaf_constants" / "small_b4_component_leaves.tsv")
assert len(small_b) == 29, len(small_b)
expected_b = {"b4_low": 11, "b4_high": 18}
for region, count in expected_b.items():
    rs = [r for r in small_b if r["region"] == region]
    assert len(rs) == count, (region, len(rs))
for r in small_b:
    p, q0, v, b, ell, sq, corr, margin = map(q, (
        r["p_lower"], r["q_lower"], r["v_lower"], r["b_lower"],
        r["l_lower"], r["square_lower"], r["correction_lower"],
        r["schema_margin"]))
    exact_margin = p**2*q0 + p*v + p*b*q0*ell + sq + corr
    assert p > 0 and q0 >= 0 and v >= 0 and b >= 0 and ell >= 0 and sq >= 0
    assert margin == exact_margin and margin > 0, (r["region"], r["leaf_index"])

root = (PKG / "lean4" / "CurvatureFormalizationEndToEnd.lean").read_text()
assert "import CurvatureFormalization.FiniteExteriorSquare" in root
assert "import CurvatureFormalization.GaussWeingartenDifferentiateV20" in root
geom = (PKG / "lean4" / "CurvatureFormalization" / "GaussWeingartenDifferentiateV20.lean").read_text()
for token in ("differentiate_first_frame_decomposition",
              "normal_derivative_pairing_of_pathwise_orthogonality",
              "GaussWeingartenPathData.coordinate_gauss_equation"):
    assert token in geom, token
assert "second_frame_decomposition := ?_" in geom

print("PASS v20 rational leaf contract: small-a rows=10567, all exact margins positive")
print("PASS v20 rational leaf contract: small-b rows=29, all exact margins positive")
print("PASS source integration contract: exterior-square + pathwise Gauss modules imported")
print("LIMIT: this is a data/source contract audit only; it is not a Lean parser or kernel check")
