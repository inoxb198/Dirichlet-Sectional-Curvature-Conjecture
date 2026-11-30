#!/usr/bin/env python3
"""Generate SmallAScaledDataV23.lean and SmallAScaledEndpointReplayV23.lean
from certificates/v20_leaf_constants/small_a_scaled_leaves.tsv, ordered to match
the archived bisection trees in ArchiveCertificateData.lean.
"""
from __future__ import annotations
import csv, re, sys
from fractions import Fraction as F
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

ROOT = Path(__file__).resolve().parents[1]
TSV = ROOT / "certificates/v20_leaf_constants/small_a_scaled_leaves.tsv"
ARCHIVE = ROOT / "lean4/ArchiveCertificateData.lean"
OUT_DATA = ROOT / "lean4/CurvatureFormalization/SmallAScaledDataV23.lean"
OUT_REPLAY = ROOT / "lean4/CurvatureFormalization/SmallAScaledEndpointReplayV23.lean"
CHUNK = 512
BLOCK = 64

TOKEN_PATTERN = re.compile(r'(?:RationalBoxBisection\.(splitX|splitY|leaf))|([()])|(_)(?=\s|\))')

def parse_fraction(s: str) -> F:
    return F(s)

def qlit(q: F) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"

def extract_definition(src: str, name: str) -> str:
    start = src.index(f"def {name} :")
    start = src.index(":=", start) + 2
    nxt = src.find("\ndef ", start)
    if nxt < 0:
        nxt = src.find("\ntheorem ", start)
    return src[start:nxt if nxt >= 0 else len(src)]

def parse_tree(src: str, name: str):
    text = extract_definition(src, name)
    tokens = [next(g for g in m.groups() if g is not None) for m in TOKEN_PATTERN.finditer(text)]
    pos = 0
    def node():
        nonlocal pos
        tok = tokens[pos]; pos += 1
        if tok == "(":
            t = node()
            assert tokens[pos] == ")", (pos, tokens[pos])
            pos += 1
            return t
        if tok == "leaf":
            pos += 4
            return ("leaf",)
        assert tok in ("splitX", "splitY"), (pos, tok)
        left = node(); right = node()
        return (tok, left, right)
    t = node()
    assert pos == len(tokens), (name, pos, len(tokens))
    return t

def tree_leaves(tree, box):
    out = []
    def walk(t, b):
        xlo, xhi, ylo, yhi = b
        if t[0] == "leaf":
            out.append(b); return
        if t[0] == "splitX":
            mid = (xlo + xhi) / 2
            walk(t[1], (xlo, mid, ylo, yhi)); walk(t[2], (mid, xhi, ylo, yhi))
        else:
            mid = (ylo + yhi) / 2
            walk(t[1], (xlo, xhi, ylo, mid)); walk(t[2], (xlo, xhi, mid, yhi))
    walk(tree, box)
    return out

archive_text = ARCHIVE.read_text(encoding="utf-8")
with TSV.open(newline="", encoding="utf-8") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
assert len(rows) == 10567

specs = [
    ("smallA01", "small_a_01_1", "auxiliaryISmallA01To1Cover", (F(0), F(1, 20), F(1, 10), F(1))),
    ("smallA1To10", "small_a_1_10", "auxiliaryISmallA1To10Cover", (F(0), F(1, 20), F(1), F(10))),
    ("smallA10To100", "small_a_10_100", "auxiliaryISmallA10To100Cover", (F(0), F(1, 20), F(10), F(100))),
]

data_lines = [
    "import CurvatureFormalization.SmallAScaledEndpointAuditV23\n\n",
    "/-! Generated exact-rational records for the 10,567 small-`a` leaves.\n",
    "Regenerate with `python3 audit/generate_lean_small_a_replay_v23.py`. -/\n\n",
    "namespace CurvatureFormalization\n\n",
]

replay_lines = [
    "import CurvatureFormalization.SmallAScaledDataV23\n\n",
    "/-! Kernel-checkable replay of all 10,567 small-`a` leaves across the three archived covers.\n",
    "Regenerate with `python3 audit/generate_lean_small_a_replay_v23.py`. -/\n\n",
    "namespace CurvatureFormalization\n\n",
]

for prefix, region_key, tree_name, root_box in specs:
    rrows = [r for r in rows if r["region"] == region_key]
    tree = parse_tree(archive_text, tree_name)
    leaves = tree_leaves(tree, root_box)
    bybox = {tuple(map(parse_fraction, (r["a_lo"], r["a_hi"], r["b_lo"], r["b_hi"]))): r for r in rrows}
    assert len(bybox) == len(rrows) == len(leaves), (prefix, len(bybox), len(leaves))
    assert set(bybox) == set(leaves)
    ordered = [bybox[b] for b in leaves]

    nchunks = (len(ordered) + CHUNK - 1) // CHUNK
    chunk_names = []
    chunk_thms = []
    for ci in range(nchunks):
        ch = ordered[ci * CHUNK : (ci + 1) * CHUNK]
        cname = f"{prefix}RowsChunk{ci:03d}"
        chunk_names.append(cname)
        data_lines.append(f"def {cname} : List SmallAScaledRecord := [\n")
        for r in ch:
            xl, xh, yl, yh = map(parse_fraction, (r["a_lo"], r["a_hi"], r["b_lo"], r["b_hi"]))
            dlo = parse_fraction(r["delta_ratio_lower"])
            phi = parse_fraction(r["phi_ratio_upper"])
            fhi = parse_fraction(r["f_upper"])
            ghi = parse_fraction(r["gap_ratio_upper"])
            box_str = f"{{ xLo := {qlit(xl)}, xHi := {qlit(xh)}, yLo := {qlit(yl)}, yHi := {qlit(yh)} }}"
            data_lines.append(f"  ⟨{box_str}, {qlit(dlo)}, {qlit(phi)}, {qlit(fhi)}, {qlit(ghi)}⟩,\n")
        data_lines.append("]\n\n")

        clen = len(ch)
        nblocks = clen // BLOCK
        slice_thms = []
        for b in range(nblocks):
            sname = f"{prefix}_chunk{ci:03d}_slice{b:02d}_valid"
            slice_thms.append(sname)
            replay_lines.append(
                f"theorem {sname} :\n"
                f"    (({cname}.drop ({BLOCK} * {b})).take {BLOCK}).all smallAScaledInputOK = true := by native_decide\n"
            )
        tname = f"{prefix}_chunk{ci:03d}_tail_valid"
        replay_lines.append(
            f"theorem {tname} :\n"
            f"    ({cname}.drop ({BLOCK} * {nblocks})).all smallAScaledInputOK = true := by native_decide\n"
        )
        cthm = f"{prefix}_chunk{ci:03d}_all_valid"
        chunk_thms.append(cthm)
        replay_lines.append(f"theorem {cthm} : {cname}.all smallAScaledInputOK = true := by\n")
        replay_lines.append(f"  apply all_true_of_blocks64 smallAScaledInputOK {cname} {nblocks}\n")
        replay_lines.append("  · intro i hi\n    interval_cases i\n")
        for sname in slice_thms:
            replay_lines.append(f"    · exact {sname}\n")
        replay_lines.append(f"  · exact {tname}\n\n")

    list_name = f"{prefix}Rows"
    data_lines.append(f"def {list_name} : List SmallAScaledRecord :=\n  " + " ++\n  ".join(chunk_names) + "\n\n")

    all_thm = f"{list_name}_all_valid"
    replay_lines.append(f"theorem {all_thm} : {list_name}.all smallAScaledInputOK = true := by\n")
    replay_lines.append(f"  simp only [{list_name}, List.all_append, {', '.join(chunk_thms)}]\n\n")

    match_thm = f"{list_name}_boxes_match_archive"
    replay_lines.append("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n")
    replay_lines.append(
        f"theorem {match_thm} :\n"
        f"    {list_name}.map SmallAScaledRecord.box =\n"
        f"      archiveBoxLeaves ArchiveCertificateData.{tree_name} := by\n"
        f"  native_decide\n\n"
    )

    cert_thm = f"{prefix}_all_leaves_certified"
    replay_lines.append(
        f"theorem {cert_thm} :\n"
        f"    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf\n"
        f"      ArchiveCertificateData.{tree_name} :=\n"
        f"  allLeavesHaveSmallAScaledScalarLeaf_of_verified_rows\n"
        f"    ArchiveCertificateData.{tree_name} {list_name} {all_thm} {match_thm}\n\n"
    )

replay_lines.append(r'''/-- Unconditional regional positivity on `(0, 1/20] × [1/10, 1]`. -/
theorem auxiliaryI_positive_on_smallA01 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      (1 : ℝ) / 10 ≤ b → b ≤ 1 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA01_from_scaled_leaves smallA01_all_leaves_certified

/-- Unconditional regional positivity on `(0, 1/20] × [1, 10]`. -/
theorem auxiliaryI_positive_on_smallA1To10 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      1 ≤ b → b ≤ 10 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA1To10_from_scaled_leaves smallA1To10_all_leaves_certified

/-- Unconditional regional positivity on `(0, 1/20] × [10, 100]`. -/
theorem auxiliaryI_positive_on_smallA10To100 :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_on_smallA10To100_from_scaled_leaves smallA10To100_all_leaves_certified

end CurvatureFormalization
''')

data_lines.append("end CurvatureFormalization\n")
OUT_DATA.write_text("".join(data_lines), encoding="utf-8")
OUT_REPLAY.write_text("".join(replay_lines), encoding="utf-8")
print(f"Generated {OUT_DATA.relative_to(ROOT)} ({OUT_DATA.stat().st_size:,} bytes)")
print(f"Generated {OUT_REPLAY.relative_to(ROOT)} ({OUT_REPLAY.stat().st_size:,} bytes)")
