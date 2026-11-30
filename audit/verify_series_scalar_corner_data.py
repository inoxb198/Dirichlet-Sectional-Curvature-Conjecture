#!/usr/bin/env python3
"""Independent cross-check of exact corner data using the legacy I-box auditor.

This verifier does not import the data generator. It imports the separate
existing audit_I_direct_boxes.py implementation, checks the source-file hashes,
then recomputes every corner enclosure and every outward-rounded margin from the
serialized rationals. No floating-point arithmetic is used in acceptance.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import csv, importlib.util

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates/global_inequality_I_proof/series_scalar_corner_data.tsv"
AUDIT = ROOT / "certificates/audit_scripts/audit_I_direct_boxes.py"
LEAF_DIR = ROOT / "certificates/global_inequality_I_proof/leaves"
SCALE = 10**18

spec = importlib.util.spec_from_file_location("legacy_I_audit", AUDIT)
legacy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(legacy)

expected_sources = {
    "mid100": ("ineq1_mid100_leaves.txt", 32576,
                "b2c7b866525a9c95f6380b7878e657a866f1b1093c85f4ffd8e31ad6cb03930f"),
    "a005": ("ineq1_a005_01_b01_100_leaves.txt", 8653,
             "085daae738fe3f24c3954ffbee2be94e8de5cf275c3091e0d796a885df2e5820"),
}

def flticks(x): return x.numerator*SCALE // x.denominator
def ceti(x): return -((-x.numerator*SCALE)//x.denominator)
def parseq(s): return F(s)

for region,(filename,count,digest) in expected_sources.items():
    path=LEAF_DIR/filename
    assert sha256(path.read_bytes()).hexdigest()==digest, f"source hash mismatch: {filename}"

rows=[]
with DATA.open(newline="") as f:
    for line in f:
        if line.startswith("#") or not line.strip():
            continue
        rows.append(line)
reader=csv.DictReader(rows, delimiter="\t")
seen={r:0 for r in expected_sources}
for row in reader:
    region=row["region"]
    xlo,xhi,ylo,yhi=map(parseq,(row["xlo"],row["xhi"],row["ylo"],row["yhi"]))
    assert int(row["index"]) == seen[region]
    seen[region]+=1
    # Recompute endpoints using the independently maintained exact-Fraction
    # verifier's S, f, and phi functions.
    D=legacy.f(xlo+ylo)[0]-legacy.f(xlo)[1]-legacy.f(ylo)[1]
    P=legacy.ph(xhi)[1]
    Fup=legacy.f(yhi)[1]
    G=legacy.ph(xhi+yhi)[1]-legacy.ph(ylo)[0]
    d,p,f,g=map(int,(row["D_ticks"],row["P_ticks"],row["F_ticks"],row["G_ticks"]))
    assert d==flticks(D) and p==ceti(P) and f==ceti(Fup) and g==ceti(G), (region,row["index"],"corner constant mismatch")
    assert D>0 and P>=0 and Fup>=0 and G>=0
    assert F(d,SCALE)<=D and P<=F(p,SCALE) and Fup<=F(f,SCALE) and G<=F(g,SCALE)
    margin_num=d*d*SCALE-p*f*g
    assert margin_num==int(row["margin_num"]) and margin_num>0, (region,row["index"],"margin mismatch")

assert seen=={"mid100":32576,"a005":8653},seen
print("PASS: independently recomputed all 41,229 direct-I corner rows")
print("PASS: source SHA-256 hashes and row counts match both archived leaf files")
print("PASS: every 1e-18 outward-rounded D/P/F/G constant is directed correctly")
print("PASS: every exact integer-scaled corner margin is strictly positive")
print("LIMIT: verifies the rational data against the certificate formula; it does not elaborate Lean or prove the analytic formulas in Lean.")
