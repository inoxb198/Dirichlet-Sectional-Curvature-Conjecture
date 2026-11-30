#!/usr/bin/env python3
"""Generate kernel-checkable Lean checks for every archived direct-I corner margin.

The TSV values use D,P,F,G ticks on the common grid 10^18.  The stored integer
margin is required to equal D^2*10^18 - P*F*G exactly.  Rows are reordered by
the actual ArchiveCertificateData DFS tree order, and a Lean native_decide
lemma checks that the row boxes equal the archive's leaf list.

This checks the arithmetic margins and exact mapping of rows to cover leaves.
It does NOT by itself prove the four endpoint-enclosure fields for each leaf.
"""
from __future__ import annotations
import csv, re, hashlib
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TSV = ROOT / "certificates/global_inequality_I_proof/series_scalar_corner_data.tsv"
ARCHIVE = ROOT / "lean4/ArchiveCertificateData.lean"
OUT = ROOT / "lean4/CurvatureFormalization/DirectIScalarMarginAudit.lean"
GRID = 10**18
CHUNK = 512

TOKEN_PATTERN = re.compile(r'(?:RationalBoxBisection\.(splitX|splitY|leaf))|([()])|(_)(?=\s|\))')

def parse_fraction(s: str) -> Fraction:
    if "/" in s:
        a,b=s.split("/",1)
        return Fraction(int(a),int(b))
    return Fraction(int(s))

def lean_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"

def extract_definition(src: str, name: str) -> str:
    start=src.index(f"def {name} :")
    start=src.index(":=",start)+2
    nxt=src.find("\ndef ", start)
    return src[start:nxt if nxt >= 0 else len(src)]

def parse_tree(src: str, name: str):
    text=extract_definition(src,name)
    tokens=[next(g for g in m.groups() if g is not None) for m in TOKEN_PATTERN.finditer(text)]
    pos=0
    def node():
        nonlocal pos
        tok=tokens[pos]; pos += 1
        if tok == "(":
            t=node()
            assert tokens[pos] == ")", (pos, tokens[pos])
            pos += 1
            return t
        if tok == "leaf":
            for _ in range(4):
                assert tokens[pos] == "_", (pos, tokens[pos])
                pos += 1
            return ("leaf",)
        assert tok in ("splitX","splitY"), (pos,tok)
        left=node(); right=node()
        return (tok,left,right)
    t=node()
    assert pos == len(tokens), (name,pos,len(tokens),tokens[pos:pos+10])
    return t

def tree_leaves(tree, box):
    out=[]
    def walk(t,b):
        xlo,xhi,ylo,yhi=b
        if t[0] == "leaf":
            out.append(b); return
        if t[0] == "splitX":
            mid=(xlo+xhi)/2
            walk(t[1],(xlo,mid,ylo,yhi)); walk(t[2],(mid,xhi,ylo,yhi))
        else:
            mid=(ylo+yhi)/2
            walk(t[1],(xlo,xhi,ylo,mid)); walk(t[2],(xlo,xhi,mid,yhi))
    walk(tree,box)
    return out

def qtuple(row):
    return tuple(parse_fraction(row[k]) for k in ("xlo","xhi","ylo","yhi"))

def chunked(xs, n):
    return [xs[i:i+n] for i in range(0,len(xs),n)]

def gen_region(region, rows, tree_name, box):
    tree=parse_tree(archive_text, tree_name)
    leaves=tree_leaves(tree,box)
    bybox={qtuple(r):r for r in rows}
    assert len(bybox)==len(rows), f"duplicate row box in {region}"
    assert len(leaves)==len(rows), (region,len(leaves),len(rows))
    assert set(leaves)==set(bybox), f"row boxes do not match tree leaves for {region}"
    ordered=[bybox[b] for b in leaves]
    for r in ordered:
        d,p,f,g,m=[int(r[k]) for k in ("D_ticks","P_ticks","F_ticks","G_ticks","margin_num")]
        assert d*d*GRID > p*f*g
        assert m == d*d*GRID-p*f*g
        assert all(v>0 for v in (d,p,f,g,m))
    chunks=chunked(ordered,CHUNK)
    prefix= "mid100" if region=="mid100" else "a005"
    lines=[]
    names=[]
    for ci,ch in enumerate(chunks):
        nm=f"{prefix}RowsChunk{ci:03d}"
        names.append(nm)
        lines.append(f"def {nm} : List DirectIScalarCornerRecord := [")
        for r in ch:
            xl,xh,yl,yh=qtuple(r)
            boxterm=("{ xLo := "+lean_rat(xl)+", xHi := "+lean_rat(xh)+
                     ", yLo := "+lean_rat(yl)+", yHi := "+lean_rat(yh)+" }")
            vals=[r['index'],r['D_ticks'],r['P_ticks'],r['F_ticks'],r['G_ticks'],r['margin_num']]
            lines.append("  ⟨"+boxterm+", "+", ".join(vals)+"⟩,")
        lines.append("]")
        lines.append(f"theorem {nm}_valid : {nm}.all directICornerMarginOK = true := by native_decide")
    rowsnm=f"{prefix}Rows"
    lines.append(f"def {rowsnm} : List DirectIScalarCornerRecord :=")
    lines.append("  "+" ++\n  ".join(names))
    theorem=f"{rowsnm}_all_margins_valid"
    proofs=", ".join(n+"_valid" for n in names)
    lines.append(f"theorem {theorem} : {rowsnm}.all directICornerMarginOK = true := by")
    lines.append(f"  simp only [ {rowsnm}, List.all_append, {proofs} ]")
    # data boxes have been emitted in tree DFS order
    tree_const = "ArchiveCertificateData."+tree_name
    box_thm=f"{rowsnm}_boxes_match_archive"
    lines.append(f"def {rowsnm}Boxes : List RationalBox := {rowsnm}.map DirectIScalarCornerRecord.box")
    lines.append(f"theorem {box_thm} : {rowsnm}Boxes = archiveBoxLeaves {tree_const} := by native_decide")
    valid_prop=f"{rowsnm}_records_have_positive_margins"
    lines.append(f"theorem {valid_prop} : ∀ r ∈ {rowsnm}, DirectIScalarCornerRecord.ValidMargin r := by")
    lines.append(f"  exact (directICornerMarginCheck_spec {rowsnm}).mp {theorem}")
    return "\n".join(lines)+"\n", theorem, box_thm, valid_prop, names

archive_text=ARCHIVE.read_text(encoding='utf-8')
with TSV.open(newline='',encoding='utf-8') as f:
    rows=list(csv.DictReader((line for line in f if not line.startswith('#')),delimiter='\t'))
assert len(rows)==41229
assert hashlib.sha256((ROOT/'certificates/global_inequality_I_proof/leaves/ineq1_mid100_leaves.txt').read_bytes()).hexdigest() == 'b2c7b866525a9c95f6380b7878e657a866f1b1093c85f4ffd8e31ad6cb03930f'
assert hashlib.sha256((ROOT/'certificates/global_inequality_I_proof/leaves/ineq1_a005_01_b01_100_leaves.txt').read_bytes()).hexdigest() == '085daae738fe3f24c3954ffbee2be94e8de5cf275c3091e0d796a885df2e5820'
rows_mid=[r for r in rows if r['region']=='mid100']
rows_a=[r for r in rows if r['region']=='a005']
assert len(rows_mid)==32576 and len(rows_a)==8653
header=r'''import Mathlib
import CurvatureFormalization.SplitCover
import ArchiveCertificateData

/-!
# Exact Lean audit of the archived direct-I rational margin table

For every row, ticks D,P,F,G represent rationals divided by 10^18. The
certified margin numerator is required to equal D^2*10^18 - P*F*G exactly.
The chunks below are checked by `native_decide`, and the ordered row boxes are
checked against the exact leaf list of each archived rational subdivision tree.

This closes the finite rational-arithmetic and row-to-leaf matching obligations.
It does not yet prove the four analytic endpoint enclosures (`delta_corner_bound`,
`phi_corner_bound`, `f_corner_bound`, `gap_corner_bound`) for every row.
-/

namespace CurvatureFormalization

open ArchiveCertificateData

structure DirectIScalarCornerRecord where
  box : RationalBox
  sourceIndex : Nat
  deltaTicks : Nat
  phiTicks : Nat
  fTicks : Nat
  gapTicks : Nat
  marginNumerator : Nat
  deriving DecidableEq, Repr

namespace DirectIScalarCornerRecord

def grid : Nat := 1000000000000000000

def ValidMargin (r : DirectIScalarCornerRecord) : Prop :=
  0 < r.deltaTicks ∧ 0 < r.phiTicks ∧ 0 < r.fTicks ∧ 0 < r.gapTicks ∧
  0 < r.marginNumerator ∧
  r.marginNumerator = r.deltaTicks * r.deltaTicks * grid -
    r.phiTicks * r.fTicks * r.gapTicks

def marginOK (r : DirectIScalarCornerRecord) : Bool := decide (ValidMargin r)

theorem normalizedCornerMargin_pos (r : DirectIScalarCornerRecord)
    (h : ValidMargin r) :
    0 < ((r.deltaTicks : ℚ) / (grid : ℚ)) ^ 2 -
      ((r.phiTicks : ℚ) / (grid : ℚ)) * ((r.fTicks : ℚ) / (grid : ℚ)) *
        ((r.gapTicks : ℚ) / (grid : ℚ)) := by
  rcases h with ⟨hd, hp, hf, hg, hm, hEq⟩
  have hNatGt : r.deltaTicks * r.deltaTicks * grid >
      r.phiTicks * r.fTicks * r.gapTicks := by
    omega
  have hRatGt : (r.deltaTicks : ℚ) * (r.deltaTicks : ℚ) * (grid : ℚ) >
      (r.phiTicks : ℚ) * (r.fTicks : ℚ) * (r.gapTicks : ℚ) := by
    exact_mod_cast hNatGt
  have hnumRat : 0 <
      (r.deltaTicks : ℚ) ^ 2 * (grid : ℚ) -
        (r.phiTicks : ℚ) * (r.fTicks : ℚ) * (r.gapTicks : ℚ) := by
    nlinarith [hRatGt]
  have hgrid : (0 : ℚ) < grid := by norm_num [grid]
  have hgridne : (grid : ℚ) ≠ 0 := ne_of_gt hgrid
  have hidentity :
      ((r.deltaTicks : ℚ) / (grid : ℚ)) ^ 2 -
        ((r.phiTicks : ℚ) / (grid : ℚ)) * ((r.fTicks : ℚ) / (grid : ℚ)) *
          ((r.gapTicks : ℚ) / (grid : ℚ)) =
      ((r.deltaTicks : ℚ) ^ 2 * (grid : ℚ) -
        (r.phiTicks : ℚ) * (r.fTicks : ℚ) * (r.gapTicks : ℚ)) /
        (grid : ℚ) ^ 3 := by
    field_simp [hgridne]
    <;> ring
  rw [hidentity]
  exact div_pos hnumRat (pow_pos hgrid 3)

end DirectIScalarCornerRecord

/-- Boolean checker used to run the exact finite audit through `native_decide`. -/
def directICornerMarginOK (r : DirectIScalarCornerRecord) : Bool :=
  DirectIScalarCornerRecord.marginOK r

theorem directICornerMarginCheck_spec (rows : List DirectIScalarCornerRecord) :
    rows.all directICornerMarginOK = true ↔
      ∀ r ∈ rows, DirectIScalarCornerRecord.ValidMargin r := by
  induction rows with
  | nil => simp [directICornerMarginOK, DirectIScalarCornerRecord.marginOK,
      DirectIScalarCornerRecord.ValidMargin]
  | cons r rs ih =>
      simp [directICornerMarginOK, DirectIScalarCornerRecord.marginOK,
        DirectIScalarCornerRecord.ValidMargin, ih, and_assoc, and_left_comm, and_comm,
        List.mem_cons]

/-- Enumerate every terminal box in depth-first left-to-right order. -/
def archiveBoxLeaves {xLo xHi yLo yHi : ℚ} :
    ArchiveCertificateData.RationalBoxBisection xLo xHi yLo yHi → List RationalBox
  | .leaf xl xh yl yh =>
      [{ xLo := xl, xHi := xh, yLo := yl, yHi := yh }]
  | .splitX left right => archiveBoxLeaves left ++ archiveBoxLeaves right
  | .splitY lower upper => archiveBoxLeaves lower ++ archiveBoxLeaves upper
'''
code=[header]
# Region definitions are placed in their own namespaces to keep theorem names distinct.
for region, rrows, tree_name, bounds in [
    ('mid100',rows_mid,'auxiliaryIMid100Cover',tuple(Fraction(x) for x in ['1/10','100','1/10','100'])),
    ('a005',rows_a,'auxiliaryIA005Cover',tuple(Fraction(x) for x in ['1/20','1/10','1/10','100']))]:
    block, allthm, boxthm, propthm, names=gen_region(region,rrows,tree_name,bounds)
    code.append(f"\nnamespace {region}\n\n"+block+f"\nend {region}\n")
code.append(r'''
/-- All 32,576 compact-region corner-margin records satisfy the exact integer identity. -/
theorem mid100_corner_margin_table_valid :
    mid100.mid100Rows.all directICornerMarginOK = true :=
  mid100.mid100Rows_all_margins_valid

/-- All 8,653 mixed-strip corner-margin records satisfy the exact integer identity. -/
theorem a005_corner_margin_table_valid :
    a005.a005Rows.all directICornerMarginOK = true :=
  a005.a005Rows_all_margins_valid

/-- Every compact-region data row is paired with the corresponding tree leaf, in order. -/
theorem mid100_table_boxes_match_archive :
    mid100.mid100RowsBoxes =
      archiveBoxLeaves
        ArchiveCertificateData.auxiliaryIMid100Cover :=
  mid100.mid100RowsBoxes_match_archive

/-- Every mixed-strip data row is paired with the corresponding tree leaf, in order. -/
theorem a005_table_boxes_match_archive :
    a005.a005RowsBoxes =
      archiveBoxLeaves
        ArchiveCertificateData.auxiliaryIA005Cover :=
  a005.a005RowsBoxes_match_archive

end CurvatureFormalization
''')
OUT.write_text(''.join(code),encoding='utf-8')
print(f'generated {OUT} ({OUT.stat().st_size} bytes)')
print('mid100 rows',len(rows_mid),'chunks',len(chunked(rows_mid,CHUNK)))
print('a005 rows',len(rows_a),'chunks',len(chunked(rows_a,CHUNK)))
