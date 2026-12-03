#!/usr/bin/env python3
"""Emit Lean declarations for a chunk of exact direct-I scalar leaf data.

Input: series_scalar_corner_data.tsv created by generate_series_scalar_corner_data.py.
Output: a source module of concrete `SeriesScalarPositivityLeaf` definitions.
Each per-field rational comparison is discharged in the generated source with
`norm_num` over the exact definitions of the finite sum and signed tail.

This script intentionally emits leaf declarations only. The full cover theorem
still needs a generated proof pairing these certs with the archived split tree,
and the generated file must be compiled with Lean/Mathlib before being treated
as verified. Use --limit 1 for a lightweight source-generation smoke test.
"""
import argparse
import csv
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "certificates/global_inequality_I_proof/series_scalar_corner_data.tsv"

NORM_NUM_DEFS = [
    "seriesBoxDeltaLower", "seriesFLower", "seriesFUpper",
    "seriesBoxPhiUpper", "seriesPhiUpper", "seriesPhiLower",
    "seriesBoxFUpper", "seriesBoxGapUpper",
    "squareSeriesEMUpperAt", "squareSeriesEMLowerAt",
    "cubeSeriesEMUpperAt", "cubeSeriesEMLowerAt",
    "squareSeriesPartial", "cubeSeriesPartial",
    "reciprocalSquareTerm", "reciprocalCubeTerm",
    "squareEMMain", "squareEMBound", "cubeEMMain", "cubeEMBound",
]

def qlit(s: str) -> str:
    x=Fraction(s)
    if x.denominator == 1:
        return f"({x.numerator} : ℚ)"
    return f"(({x.numerator} : ℚ) / ({x.denominator} : ℚ))"

def read_rows(region):
    out=[]
    with DATA.open(newline="") as f:
        filtered=(line for line in f if line.strip() and not line.startswith("#"))
        reader=csv.DictReader(filtered, delimiter="\t")
        for row in reader:
            if row["region"] == region:
                out.append(row)
    return out

def emit_row(region, row):
    idx=int(row["index"])
    name=f"archiveI_{region}_leaf_{idx:05d}"
    box=f"{name}Box"
    box_def=(
        f"def {box} : RationalBox where\n"
        f"  xLo := {qlit(row['xlo'])}\n"
        f"  xHi := {qlit(row['xhi'])}\n"
        f"  yLo := {qlit(row['ylo'])}\n"
        f"  yHi := {qlit(row['yhi'])}\n"
    )
    S=10**18
    fields=(
        f"  refine {{ N₂ := 20, N₃ := 20,\n"
        f"    deltaLower := ({int(row['D_ticks'])} : ℚ) / ({S} : ℚ),\n"
        f"    phiUpper := ({int(row['P_ticks'])} : ℚ) / ({S} : ℚ),\n"
        f"    fUpper := ({int(row['F_ticks'])} : ℚ) / ({S} : ℚ),\n"
        f"    gapUpper := ({int(row['G_ticks'])} : ℚ) / ({S} : ℚ) }}\n"
        f"  <;> norm_num [{', '.join(NORM_NUM_DEFS + [box])}]\n"
    )
    cert=(
        f"/-- Generated from exact rational direct-I archive row {idx} ({region}). -/\n"
        f"def {name} : SeriesScalarPositivityLeaf {box} := by\n"
        f"{fields}"
    )
    return box_def+"\n"+cert+"\n"

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--region",choices=["mid100","a005"],required=True)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--limit",type=int,default=1)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    rows=read_rows(args.region)
    if args.start<0 or args.limit<1 or args.start>=len(rows):
        raise SystemExit("invalid --start/--limit for selected region")
    selected=rows[args.start:args.start+args.limit]
    header=(
        "import CurvatureFormalization.SeriesCertifiedLeaves\n\n"
        "/-!\nGenerated proof candidates for exact rational scalar leaves.\n"
        "Compile this module with the pinned Lean/Mathlib project before relying on it.\n"
        "- /\n\n"
        "namespace CurvatureFormalization\nopen BetaCurvature\n\n"
    )
    # Fix doc-comment terminator spacing (kept readable in generated source).
    header=header.replace("- /", "-/")
    body="".join(emit_row(args.region,r) for r in selected)
    tail="\nend CurvatureFormalization\n"
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(header+body+tail)
    print(f"Wrote {len(selected)} leaf declarations for {args.region} to {args.out}")
    print("Generated source has not been Lean-compiled; it is a proof-source generator, not a verification result.")

if __name__=="__main__": main()
