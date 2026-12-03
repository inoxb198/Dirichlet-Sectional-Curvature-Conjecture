"""Regenerate only small-b exact rational table against Lean's P=2 EM tail.
Runs the independent exact audit once to warm the cached interval endpoints.
The emitted table remains data, not a Lean proof of the pointwise fields.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy, csv, sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"v20_leaf_constants"/"small_b4_component_leaves.tsv"
SCALE=10**28

def round_down(x):
    x=F(x); return F((x.numerator*SCALE)//x.denominator,SCALE)
def qstr(x):
    x=F(x); return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"

a=runpy.run_path(str(ROOT/"audit_scripts"/"audit_I_b4_boxes_lean_em.py"))

def read_leaves(name):
    rows=[]
    for line in (ROOT/"global_inequality_I_proof"/"leaves"/name).read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'): continue
        cols=line.split(); al,au,bl,bu=map(F,cols[:4]); depth=int(cols[-1])
        rows.append((al,au,bl,bu,depth))
    return rows
specs=[
  ("b4_low","ineq1_b4_corrected_01_100_leaves.txt",a["lower_first_style"]),
  ("b4_high","ineq1_b4_pairing_leaves.txt",a["lower_pair_style"]),
]
OUT.parent.mkdir(parents=True,exist_ok=True)
with OUT.open("w",newline="") as f:
    w=csv.writer(f,delimiter="\t",lineterminator="\n")
    w.writerow(["region","leaf_index","a_lo","a_hi","b_lo","b_hi","depth",
                "p_lower","q_lower","v_lower","b_lower","l_lower",
                "square_lower","correction_lower","schema_margin","audited_margin"])
    for region,name,lower_fn in specs:
        for idx,(al,au,bl,bu,depth) in enumerate(read_leaves(name),1):
            P=(a["phpt"](al)[0],a["phpt"](au)[1])
            Fiv,kap,om=a["F_k_omega"](bl,bu)
            q=(-kap[1],-kap[0])
            if region=="b4_low":
                K=(a["phppt"](au+bu)[0]/2,a["phppt"](al)[1]/2)
                L=(a["phppt"](au+bu)[0],a["phppt"](al)[1])
                pp=a["pp2iv"](al,au+bu)
                Vlo=max(F(0),-pp[1]/6)
            else:
                K,L=a["KL_pair_iv"](al,au,bl,bu)
                Vlo=a["V_pair_lower"](al,au,bl,bu)
            diff=a["sub"](K,Fiv)
            if diff[0]<=0<=diff[1]: sq=F(0)
            else: sq=min(diff[0]**2,diff[1]**2)
            correction=a["mul"](a["mul"](a["mul"](P,Fiv),(bl,bu)),om)[0]
            p,q0,v,b0,l=(round_down(P[0]),round_down(q[0]),round_down(Vlo),round_down(bl),round_down(L[0]))
            sq=round_down(sq); correction=round_down(correction)
            margin=p**2*q0+p*v+p*b0*q0*l+sq+correction
            audited=lower_fn(al,au,bl,bu)
            if p<=0 or q0<0 or v<0 or b0<0 or l<0 or sq<0 or margin<=0 or audited<=0 or margin>audited:
                raise AssertionError((region,idx,p,q0,v,b0,l,sq,correction,margin,audited))
            w.writerow([region,idx,qstr(al),qstr(au),qstr(bl),qstr(bu),depth,
                        qstr(p),qstr(q0),qstr(v),qstr(b0),qstr(l),qstr(sq),qstr(correction),
                        qstr(margin),f"{float(audited):.16g}"])
        print(f"WROTE {region}: {idx} leaves",flush=True)
print(f"WROTE {OUT} ({sum(1 for _ in OUT.open())-1} leaves)",flush=True)
