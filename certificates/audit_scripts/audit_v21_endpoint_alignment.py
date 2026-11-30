#!/usr/bin/env python3
"""Regression audit for the v21 Lean/rational endpoint bridge.

This checks source/data correspondence and archived exact-rational margins.
It intentionally does not purport to parse Lean or replace kernel checking.
"""
from fractions import Fraction as F
from pathlib import Path
import csv

ROOT = Path(__file__).resolve().parents[1]
PKG = ROOT.parent
LEAN = PKG / "lean4" / "CurvatureFormalization"

series = (LEAN / "SeriesCertifiedLeaves.lean").read_text()
endpoint = (LEAN / "DirectIScalarEndpointAudit.lean").read_text()

# Endpoint bridge must use the same signed-tail EM functions as the rational
# qSeries endpoint evaluator; old telescoping endpoints are explicitly not used.
assert "series_model_EM_enclosure_on_interval" in series
assert "rcases series_model_enclosure_on_interval" not in series
assert "squareSeriesEMUpperAt" in series and "squareSeriesEMLowerAt" in series
assert "cubeSeriesEMUpperAt" in series and "cubeSeriesEMLowerAt" in series

# Delta is certified at the lower-left corner then transported by monotonicity.
assert "box.xLo : ℝ) + (box.yLo : ℝ)" in series
assert "seriesFUpper (box.xLo : ℝ)" in series
assert "seriesFUpper (box.yLo : ℝ)" in series
assert "BetaCurvature.additiveIncrement_mono_left" in series
assert "BetaCurvature.additiveIncrement_mono_right" in series
# Phi upper and gap use upper/lower monotone endpoints, not a box-wide
# independent endpoint subtraction with the wrong direction.
assert "seriesPhiUpper (box.xHi : ℝ) (box.xHi : ℝ)" in series
assert "seriesPhiUpper ((box.xHi : ℝ) + (box.yHi : ℝ))" in series
assert "seriesPhiLower (box.yLo : ℝ) (box.yLo : ℝ)" in series
assert "BetaCurvature.phiSeriesModel_le_of_le_positive" in series

# The rational bridge uses precisely the same endpoints, at N2=N3=20.
for needle in (
    "qSeriesFLower (box.xLo + box.yLo) 20",
    "qSeriesFUpper box.xLo 20",
    "qSeriesFUpper box.yLo 20",
    "qSeriesPhiUpper box.xHi 20 20",
    "qSeriesFUpper box.yHi 20",
    "qSeriesPhiUpper (box.xHi + box.yHi) 20 20",
    "qSeriesPhiLower box.yLo 20 20",
):
    assert needle in endpoint, needle

# Recompute every exported rational schema margin, not using float arithmetic.
def tsv_rows(name):
    with (ROOT / "v20_leaf_constants" / name).open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def q(s):
    return F(s)

small_a = tsv_rows("small_a_scaled_leaves.tsv")
assert len(small_a) == 10_567
expected_a = {"small_a_01_1": 10_533, "small_a_1_10": 33, "small_a_10_100": 1}
for region, count in expected_a.items():
    assert sum(r["region"] == region for r in small_a) == count
for r in small_a:
    d, p, fu, g, stored = map(q, (r["delta_ratio_lower"], r["phi_ratio_upper"],
                                  r["f_upper"], r["gap_ratio_upper"],
                                  r["formal_schema_margin"]))
    calc = d*d - p*fu*max(g, F(0))
    assert d > 0 and p >= 0 and fu >= 0 and stored == calc and calc > 0, r["leaf_index"]

small_b = tsv_rows("small_b4_component_leaves.tsv")
assert len(small_b) == 29
expected_b = {"b4_low": 11, "b4_high": 18}
for region, count in expected_b.items():
    assert sum(r["region"] == region for r in small_b) == count
for r in small_b:
    p, q0, v, b, ell, sq, corr, stored = map(q, (r["p_lower"], r["q_lower"],
        r["v_lower"], r["b_lower"], r["l_lower"], r["square_lower"],
        r["correction_lower"], r["schema_margin"]))
    calc = p*p*q0 + p*v + p*b*q0*ell + sq + corr
    assert p > 0 and q0 >= 0 and v >= 0 and b >= 0 and ell >= 0 and sq >= 0
    assert stored == calc and calc > 0, r["leaf_index"]

print("PASS endpoint source alignment: EM endpoints, lower-left Delta, monotone Phi/gap")
print("PASS exact small-a schema margins: 10,567/10,567 positive")
print("PASS exact small-b schema margins: 29/29 positive")
print("LIMIT: source-text and rational-data audit only; not Lean parsing or kernel proof")
