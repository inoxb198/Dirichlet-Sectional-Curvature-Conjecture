#!/usr/bin/env python3
"""Concise exact-rational summary of the v20 exported leaf tables.

This validates table arithmetic/counts only; analytic pointwise fields must
still be proved in Lean before these tables can instantiate certificate trees.
"""
from fractions import Fraction as F
from pathlib import Path
import csv
ROOT = Path(__file__).resolve().parents[1]

def read(name):
    with (ROOT / "v20_leaf_constants" / name).open(newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))
def summarize(tag, rows, key):
    margins = [F(r[key]) for r in rows]
    assert margins and min(margins) > 0
    print(f"{tag}: rows={len(rows)} min_exact_margin={min(margins)}")
    for region in sorted(set(r["region"] for r in rows)):
        rs=[r for r in rows if r["region"]==region]
        ms=[F(r[key]) for r in rs]
        print(f"  {region}: rows={len(rs)} min_exact_margin={min(ms)}")
A=read("small_a_scaled_leaves.tsv")
B=read("small_b4_component_leaves.tsv")
assert len(A)==10567 and len(B)==29
for r in A:
    d,p,f,g,m=map(F,(r["delta_ratio_lower"],r["phi_ratio_upper"],r["f_upper"],r["gap_ratio_upper"],r["formal_schema_margin"]))
    assert d>0 and p>=0 and f>=0 and m==d*d-p*f*max(g,F(0)) and m>0
for r in B:
    p,q,v,b,l,s,c,m=map(F,(r["p_lower"],r["q_lower"],r["v_lower"],r["b_lower"],r["l_lower"],r["square_lower"],r["correction_lower"],r["schema_margin"]))
    assert p>0 and min(q,v,b,l,s)>=0 and m==p*p*q+p*v+p*b*q*l+s+c and m>0
summarize("small-a exact rational schema margins",A,"formal_schema_margin")
summarize("small-b exact rational schema margins",B,"schema_margin")
print("LIMIT: these margins are rational audit data, not proofs of their pointwise analytic enclosure fields.")
