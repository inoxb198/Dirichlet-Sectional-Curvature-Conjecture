"""Regenerate the small-a exact rational leaf table using the P=2 EM bound.
The selected truncation matches squareEMMain/Bound and cubeEMMain/Bound in Lean.
This table is still input data: the row constants do not prove their analytic
pointwise enclosures until the corresponding Lean endpoint lemmas are replayed.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy, csv, sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"v20_leaf_constants"/"small_a_scaled_leaves.tsv"
SCALE=10**28

def qstr(x):
    x=F(x); return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"
def round_down(x):
    x=F(x); return F((x.numerator*SCALE)//x.denominator,SCALE)
def round_up(x):
    x=F(x); return F(-((-x.numerator*SCALE)//x.denominator),SCALE)
def read_leaves(name):
    rows=[]
    for n,line in enumerate((ROOT/"global_inequality_I_proof"/"leaves"/name).read_text().splitlines(),1):
        if not line.strip() or line.lstrip().startswith('#'): continue
        cols=line.split()
        if len(cols)<5: raise ValueError(f"malformed leaf line {n}: {line!r}")
        al,au,bl,bu=map(F,cols[:4]); depth=int(cols[4]) if len(cols)==5 else None
        rows.append((al,au,bl,bu,depth))
    return rows

a=runpy.run_path(str(ROOT/"audit_scripts"/"audit_I_small_a_boxes_lean_em.py"))
specs=[("small_a_01_1","ineq1_small_a_01_1_leaves.txt"),
       ("small_a_1_10","ineq1_small_a_1_10_leaves.txt"),
       ("small_a_10_100","ineq1_small_a_10_100_leaves.txt")]
OUT.parent.mkdir(parents=True,exist_ok=True)
with OUT.open("w",newline="") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(["region","leaf_index","a_lo","a_hi","b_lo","b_hi","depth",
                "delta_ratio_lower","phi_ratio_upper","f_upper","gap_ratio_upper",
                "formal_schema_margin","audited_raw_margin"])
    for region,name in specs:
        for idx,(al,au,bl,bh,depth) in enumerate(read_leaves(name),1):
            # Lower bound on Delta/a by first-order Taylor with the explicit
            # monotonicity/concavity endpoint bounds used in the audit.
            U=round_down(a["phpt"](bl)[0]+au*(a["phppt"](au+bh)[0]-2)/2)
            fup=round_up(a["fpt"](bh)[1])
            phiup=F(2) if al==0 else round_up(a["phpt"](al)[1]/al)
            gapx=a["phppt"](bl)[1] if al==0 else (a["phpt"](bl+al)[1]-a["phpt"](bl)[0])/al
            gapup=round_up(gapx)
            margin=U**2-phiup*fup*max(gapup,F(0))
            audited=a["lb"](al,au,bl,bh)
            if U<=0 or phiup<0 or fup<0 or margin<=0 or audited is None or audited<=0:
                raise AssertionError((region,idx,U,phiup,fup,gapup,margin,audited))
            w.writerow([region,idx,qstr(al),qstr(au),qstr(bl),qstr(bh),depth if depth is not None else "NA",
                        qstr(U),qstr(phiup),qstr(fup),qstr(gapup),qstr(margin),f"{float(audited):.16g}"])
        print(f"WROTE {region}: {idx} leaves",flush=True)
print(f"WROTE {OUT} ({sum(1 for _ in OUT.open())-1} leaves)",flush=True)
