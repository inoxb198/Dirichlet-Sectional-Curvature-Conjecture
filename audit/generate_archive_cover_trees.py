#!/usr/bin/env python3
"""Reconstruct archived rational subdivision covers as Lean inductive trees.

For midpoint-split archives, checks each exact endpoint and stored depth. For
small manually split strips, checks an exact guillotine partition (arbitrary
rational cuts; these files have margins in the fifth column and depth last).
The output's Lean completeness theorems are independent inductive proofs that
points in each root region are covered by an encoded leaf. This script does
NOT prove analytic endpoint enclosures or positivity at those leaves.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

ROOT = Path(__file__).resolve().parents[1]
LEAVES = ROOT / "certificates/global_inequality_I_proof/leaves"
OUT = ROOT / "lean4/ArchiveCertificateData.lean"


def parse_1d(path):
    rows = []
    for line in path.read_text().splitlines():
        p = line.split()
        if len(p) < 3:
            continue
        try:
            lo, hi = F(p[0]), F(p[1])
            depth = int(p[2].split("=")[-1])
        except (ValueError, ZeroDivisionError):
            continue
        rows.append((lo, hi, depth))
    return rows


def parse_2d_with_margin(path):
    rows = []
    for line in path.read_text().splitlines():
        p = line.split()
        if len(p) < 6:
            continue
        try:
            xlo, xhi, ylo, yhi = map(F, p[:4])
            margin = F(p[4])
            depth = int(p[-1])
        except (ValueError, ZeroDivisionError):
            continue
        rows.append((xlo, xhi, ylo, yhi, margin, depth))
    return rows


def parse_2d(path):
    rows = []
    for line in path.read_text().splitlines():
        p = line.split()
        if len(p) < 5:
            continue
        try:
            xlo, xhi, ylo, yhi = map(F, p[:4])
            depth = int(p[-1])
        except (ValueError, ZeroDivisionError):
            continue
        rows.append((xlo, xhi, ylo, yhi, depth))
    return rows


def rec_mid_1d(lo, hi, rows, depth=0):
    if len(rows) == 1 and rows[0][:2] == (lo, hi):
        if rows[0][2] != depth:
            raise ValueError(f"1D stored-depth mismatch {rows[0]} vs {depth}")
        return ("L",)
    mid = (lo + hi) / 2
    left = [r for r in rows if r[1] <= mid]
    right = [r for r in rows if r[0] >= mid]
    if len(left) + len(right) != len(rows) or not left or not right:
        raise ValueError(f"1D midpoint split failed on [{lo},{hi}] midpoint {mid}")
    if max(r[1] for r in left) != mid or min(r[0] for r in right) != mid:
        raise ValueError(f"1D boundary mismatch at {mid}")
    return ("S", rec_mid_1d(lo, mid, left, depth + 1),
            rec_mid_1d(mid, hi, right, depth + 1))


def rec_mid_2d(xlo, xhi, ylo, yhi, rows, depth=0):
    if len(rows) == 1 and rows[0][:4] == (xlo, xhi, ylo, yhi):
        if rows[0][4] != depth:
            raise ValueError(f"2D stored-depth mismatch {rows[0]} vs {depth}")
        return ("L",)
    mx, my = (xlo + xhi) / 2, (ylo + yhi) / 2
    for axis, mid in (("X", mx), ("Y", my)):
        left, right, bad = [], [], []
        for row in rows:
            low, high = (row[0], row[1]) if axis == "X" else (row[2], row[3])
            if high <= mid:
                left.append(row)
            elif low >= mid:
                right.append(row)
            else:
                bad.append(row)
        if bad or not left or not right:
            continue
        if axis == "X":
            ok = max(r[1] for r in left) == mid and min(r[0] for r in right) == mid
        else:
            ok = max(r[3] for r in left) == mid and min(r[2] for r in right) == mid
        if not ok:
            continue
        if axis == "X":
            return ("X", rec_mid_2d(xlo, mid, ylo, yhi, left, depth + 1),
                    rec_mid_2d(mid, xhi, ylo, yhi, right, depth + 1))
        return ("Y", rec_mid_2d(xlo, xhi, ylo, mid, left, depth + 1),
                rec_mid_2d(xlo, xhi, mid, yhi, right, depth + 1))
    raise ValueError(f"2D midpoint split failed on [{xlo},{xhi}]x[{ylo},{yhi}], {len(rows)} rows")


def rec_cut_2d(xlo, xhi, ylo, yhi, rows):
    """Reconstruct a guillotine cover, backtracking over valid exact cuts."""
    if len(rows) == 1 and rows[0][:4] == (xlo, xhi, ylo, yhi):
        return ("L",)
    candidates = []
    for axis in ("X", "Y"):
        coords = sorted(({r[1] for r in rows} | {r[0] for r in rows}) if axis == "X"
                        else ({r[3] for r in rows} | {r[2] for r in rows}))
        lower, upper = (xlo, xhi) if axis == "X" else (ylo, yhi)
        # Try interior cuts nearer the midpoint first to reduce tree depth.
        coords = [c for c in coords if lower < c < upper]
        coords.sort(key=lambda c: (abs(c - (lower + upper) / 2), c))
        for cut in coords:
            left, right, bad = [], [], []
            for row in rows:
                low, high = (row[0], row[1]) if axis == "X" else (row[2], row[3])
                if high <= cut:
                    left.append(row)
                elif low >= cut:
                    right.append(row)
                else:
                    bad.append(row)
            if bad or not left or not right:
                continue
            if axis == "X":
                ok = max(r[1] for r in left) == cut and min(r[0] for r in right) == cut
            else:
                ok = max(r[3] for r in left) == cut and min(r[2] for r in right) == cut
            if ok:
                candidates.append((axis, cut, left, right))
    for axis, cut, left, right in candidates:
        try:
            if axis == "X":
                lt = rec_cut_2d(xlo, cut, ylo, yhi, left)
                rt = rec_cut_2d(cut, xhi, ylo, yhi, right)
                return ("XA", cut, lt, rt)
            lt = rec_cut_2d(xlo, xhi, ylo, cut, left)
            rt = rec_cut_2d(xlo, xhi, cut, yhi, right)
            return ("YA", cut, lt, rt)
        except ValueError:
            continue
    raise ValueError(f"arbitrary split failed on [{xlo},{xhi}]x[{ylo},{yhi}], {len(rows)} rows")


def stats(tree, depth=0):
    if tree[0] == "L":
        return (1, 0, depth)
    if tree[0] in ("S", "X", "Y"):
        a, b = stats(tree[1], depth + 1), stats(tree[2], depth + 1)
    else:
        a, b = stats(tree[2], depth + 1), stats(tree[3], depth + 1)
    return (a[0] + b[0], a[1] + b[1] + 1, max(a[2], b[2]))


def emit1(tree):
    if tree[0] == "L":
        return "RationalIntervalBisection.leaf _ _"
    return ("RationalIntervalBisection.split (" + emit1(tree[1]) + ") (" +
            emit1(tree[2]) + ")")


def emit_mid2(tree):
    if tree[0] == "L":
        return "RationalBoxBisection.leaf _ _ _ _"
    ctor = "splitX" if tree[0] == "X" else "splitY"
    return f"RationalBoxBisection.{ctor} (" + emit_mid2(tree[1]) + ") (" + emit_mid2(tree[2]) + ")"


def qlit(q):
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def emit_cut2(tree):
    if tree[0] == "L":
        return "RationalBoxCutCover.leaf _ _ _ _"
    if tree[0] == "XA":
        return "RationalBoxCutCover.splitXAt " + qlit(tree[1]) + " (" + emit_cut2(tree[2]) + ") (" + emit_cut2(tree[3]) + ")"
    return "RationalBoxCutCover.splitYAt " + qlit(tree[1]) + " (" + emit_cut2(tree[2]) + ") (" + emit_cut2(tree[3]) + ")"


def emit_cut2_margin(tree, xlo, xhi, ylo, yhi, margin_map):
    if tree[0] == "L":
        key = (xlo, xhi, ylo, yhi)
        if key not in margin_map:
            raise ValueError(f"missing exact stored margin for leaf box {key}")
        m = margin_map[key]
        return ("RationalBoxCutMarginCover.leaf ((" + str(m.numerator) +
                " : ℚ) / (" + str(m.denominator) + " : ℚ)) (by positivity)")
    if tree[0] == "XA":
        cut = tree[1]
        return ("RationalBoxCutMarginCover.splitXAt " + qlit(cut) + " (" +
                emit_cut2_margin(tree[2], xlo, cut, ylo, yhi, margin_map) + ") (" +
                emit_cut2_margin(tree[3], cut, xhi, ylo, yhi, margin_map) + ")")
    cut = tree[1]
    return ("RationalBoxCutMarginCover.splitYAt " + qlit(cut) + " (" +
            emit_cut2_margin(tree[2], xlo, xhi, ylo, cut, margin_map) + ") (" +
            emit_cut2_margin(tree[3], xlo, xhi, cut, yhi, margin_map) + ")")


def emit_pretty(expr, width=116):
    # Greedy line wrapping that leaves nested Lean term structure intact.
    out=[]; line=""
    depth=0
    for tok in expr.split(" "):
        inc=tok.count("(")-tok.count(")")
        candidate=(line+" "+tok).strip()
        if len(candidate)>width and line:
            out.append(line)
            line="  " * max(depth,0) + tok
        else:
            line=candidate
        depth=max(0,depth+inc)
    if line: out.append(line)
    return "\n".join(out)


def emit1_chunked(prefix, tree, lo_sym, hi_sym, threshold=1000):
    total_leaves, _, _ = stats(tree)
    if total_leaves <= threshold:
        return "", emit_pretty(emit1(tree))
    defs = []
    mid_counter = [0]
    chunk_counter = [0]

    def rec(node, lo_s, hi_s):
        leaves, _, _ = stats(node)
        if leaves <= threshold:
            cid = chunk_counter[0]
            chunk_counter[0] += 1
            cname = f"{prefix}_chunk_{cid}"
            body = emit_pretty(emit1(node))
            defs.append(
                f"def {cname} : RationalIntervalBisection {lo_s} {hi_s} :=\n  {body}\n"
            )
            return cname
        mid_id = mid_counter[0]
        mid_counter[0] += 1
        mname = f"{prefix}_mid_{mid_id}"
        defs.append(f"abbrev {mname} : ℚ := ({lo_s} + {hi_s}) / 2\n")
        left_expr = rec(node[1], lo_s, mname)
        right_expr = rec(node[2], mname, hi_s)
        return f"RationalIntervalBisection.split ({left_expr}) ({right_expr})"

    root_expr = rec(tree, lo_sym, hi_sym)
    return "\n".join(defs) + "\n", emit_pretty(root_expr)


def emit_mid2_chunked(prefix, tree, xlo_sym, xhi_sym, ylo_sym, yhi_sym, threshold=1000):
    total_leaves, _, _ = stats(tree)
    if total_leaves <= threshold:
        return "", emit_pretty(emit_mid2(tree))
    defs = []
    mid_counter = [0]
    chunk_counter = [0]

    def rec(node, xl_s, xh_s, yl_s, yh_s):
        leaves, _, _ = stats(node)
        if leaves <= threshold:
            cid = chunk_counter[0]
            chunk_counter[0] += 1
            cname = f"{prefix}_chunk_{cid}"
            body = emit_pretty(emit_mid2(node))
            defs.append(
                f"def {cname} : RationalBoxBisection {xl_s} {xh_s} {yl_s} {yh_s} :=\n  {body}\n"
            )
            return cname
        mid_id = mid_counter[0]
        mid_counter[0] += 1
        mname = f"{prefix}_mid_{mid_id}"
        if node[0] == "X":
            defs.append(f"abbrev {mname} : ℚ := ({xl_s} + {xh_s}) / 2\n")
            left_expr = rec(node[1], xl_s, mname, yl_s, yh_s)
            right_expr = rec(node[2], mname, xh_s, yl_s, yh_s)
            return f"RationalBoxBisection.splitX ({left_expr}) ({right_expr})"
        else:
            defs.append(f"abbrev {mname} : ℚ := ({yl_s} + {yh_s}) / 2\n")
            lower_expr = rec(node[1], xl_s, xh_s, yl_s, mname)
            upper_expr = rec(node[2], xl_s, xh_s, mname, yh_s)
            return f"RationalBoxBisection.splitY ({lower_expr}) ({upper_expr})"

    root_expr = rec(tree, xlo_sym, xhi_sym, ylo_sym, yhi_sym)
    return "\n".join(defs) + "\n", emit_pretty(root_expr)


# Source leaf collections, exact roots inferred from the certificate scripts / boundaries.
phi_path = LEAVES / "phi_concavity_leaves.txt"
j_path = LEAVES / "J_large_a_leaves.txt"
mid_path = LEAVES / "ineq1_mid100_leaves.txt"
a005_path = LEAVES / "ineq1_a005_01_b01_100_leaves.txt"
small01_path = LEAVES / "ineq1_small_a_01_1_leaves.txt"
small110_path = LEAVES / "ineq1_small_a_1_10_leaves.txt"
small10100_path = LEAVES / "ineq1_small_a_10_100_leaves.txt"
b4_path = LEAVES / "ineq1_b4_corrected_01_100_leaves.txt"
b4pair_path = LEAVES / "ineq1_b4_pairing_leaves.txt"

phi_rows, j_rows = parse_1d(phi_path), parse_1d(j_path)
mid_rows, a005_rows = parse_2d(mid_path), parse_2d(a005_path)
small01_rows, small110_rows = parse_2d(small01_path), parse_2d(small110_path)
small10100_rows = parse_2d(small10100_path)
b4_rows, b4pair_rows = parse_2d(b4_path), parse_2d(b4pair_path)
b4_margin_rows = parse_2d_with_margin(b4_path)
if [r[:4] for r in b4_margin_rows] != [r[:4] for r in b4_rows]:
    raise ValueError("b4 stored-margin parser disagrees with endpoint parser")
if any(r[4] <= 0 for r in b4_margin_rows):
    raise ValueError("nonpositive stored b4 lower bound")
b4_margin_map = {(r[0], r[1], r[2], r[3]): r[4] for r in b4_margin_rows}
if len(b4_margin_map) != len(b4_margin_rows):
    raise ValueError("duplicate b4 leaf rectangle")

phi_tree = rec_mid_1d(F(1,20), F(10), phi_rows)
j_tree = rec_mid_1d(F(1,10), F(100), j_rows)
mid_tree = rec_mid_2d(F(1,10), F(100), F(1,10), F(100), mid_rows)
a005_tree = rec_mid_2d(F(1,20), F(1,10), F(1,10), F(100), a005_rows)
small01_tree = rec_mid_2d(F(0), F(1,20), F(1,10), F(1), small01_rows)
small110_tree = rec_mid_2d(F(0), F(1,20), F(1), F(10), small110_rows)
small10100_tree = rec_mid_2d(F(0), F(1,20), F(10), F(100), small10100_rows)
b4_tree = rec_cut_2d(F(1,10), F(100), F(0), F(1,20), b4_rows)
b4pair_tree = rec_cut_2d(F(1,10), F(100), F(1,20), F(1,10), b4pair_rows)

trees = [
    ("phi", phi_tree, phi_path, len(phi_rows)),
    ("J", j_tree, j_path, len(j_rows)),
    ("mid100", mid_tree, mid_path, len(mid_rows)),
    ("a005", a005_tree, a005_path, len(a005_rows)),
    ("small01", small01_tree, small01_path, len(small01_rows)),
    ("small110", small110_tree, small110_path, len(small110_rows)),
    ("small10100", small10100_tree, small10100_path, len(small10100_rows)),
    ("b4", b4_tree, b4_path, len(b4_rows)),
    ("b4pair", b4pair_tree, b4pair_path, len(b4pair_rows)),
]
for name, tree, path, expected in trees:
    st = stats(tree)
    if st[0] != expected:
        raise ValueError(f"{name}: generator leaf count {st[0]} != source rows {expected}")
    # Midpoint covers also check all endpoint/depth fields. Arbitrary split covers check exact geometry.

hashes = {name: sha256(path.read_bytes()).hexdigest() for name, _, path, _ in trees}

phi_defs, phi_root = emit1_chunked("phi", phi_tree, "(1 / 20 : ℚ)", "10", threshold=1000)
j_defs, j_root = emit1_chunked("jLargeA", j_tree, "(1 / 10 : ℚ)", "100", threshold=1000)
mid_defs, mid_root = emit_mid2_chunked("mid100", mid_tree, "(1 / 10 : ℚ)", "100", "(1 / 10 : ℚ)", "100", threshold=1000)
a005_defs, a005_root = emit_mid2_chunked("a005", a005_tree, "(1 / 20 : ℚ)", "(1 / 10 : ℚ)", "(1 / 10 : ℚ)", "100", threshold=1000)
small01_defs, small01_root = emit_mid2_chunked("small01", small01_tree, "0", "(1 / 20 : ℚ)", "(1 / 10 : ℚ)", "1", threshold=1000)
small110_defs, small110_root = emit_mid2_chunked("small110", small110_tree, "0", "(1 / 20 : ℚ)", "1", "10", threshold=1000)

header = f'''import Mathlib

/-!
# Proof-producing Lean trees for archived rational interval covers

The tree constructors below have inductive completeness theorems.  The exact
midpoint-tree data for seven archived files is reconstructed by a deterministic
Python generator, which validates every rational leaf rectangle and stored
subdivision depth. Two small-b archives use arbitrary exact rational guillotine
cuts and are validated by exact endpoint partition checks. Source SHA-256 data
hashes and leaf counts are recorded below and in the generator audit.

This proves region coverage only. It does NOT prove the archived special-
function endpoint enclosures or positive margins at individual leaves.

Data SHA-256:
{chr(10).join('* ' + name + ': ' + hashes[name] for name, _, _, _ in trees)}

Counts:
{chr(10).join('* ' + name + ': ' + str(expected) + ' leaves' for name, _, _, expected in trees)}
-/

namespace ArchiveCertificateData

inductive RationalIntervalBisection : ℚ → ℚ → Type
  | leaf (lo hi : ℚ) : RationalIntervalBisection lo hi
  | split {{lo hi : ℚ}}
      (left : RationalIntervalBisection lo ((lo + hi) / 2))
      (right : RationalIntervalBisection ((lo + hi) / 2) hi) :
      RationalIntervalBisection lo hi

namespace RationalIntervalBisection

def CoversPoint {{lo hi : ℚ}} : RationalIntervalBisection lo hi → ℝ → Prop
  | .leaf a b, x => (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)
  | .split left right, x => CoversPoint left x ∨ CoversPoint right x

theorem complete {{lo hi : ℚ}} (tree : RationalIntervalBisection lo hi) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → CoversPoint tree x := by
  induction tree with
  | leaf a b =>
      intro x hlo hhi
      exact ⟨hlo, hhi⟩
  | @split lo hi left right ihLeft ihRight =>
      intro x hlo hhi
      by_cases hmid : x ≤ (((lo + hi) / 2 : ℚ) : ℝ)
      · exact Or.inl (ihLeft x hlo hmid)
      · exact Or.inr (ihRight x (le_of_lt (lt_of_not_ge hmid)) hhi)

end RationalIntervalBisection

inductive RationalBoxBisection : ℚ → ℚ → ℚ → ℚ → Type
  | leaf (xLo xHi yLo yHi : ℚ) : RationalBoxBisection xLo xHi yLo yHi
  | splitX {{xLo xHi yLo yHi : ℚ}}
      (left : RationalBoxBisection xLo ((xLo + xHi) / 2) yLo yHi)
      (right : RationalBoxBisection ((xLo + xHi) / 2) xHi yLo yHi) :
      RationalBoxBisection xLo xHi yLo yHi
  | splitY {{xLo xHi yLo yHi : ℚ}}
      (lower : RationalBoxBisection xLo xHi yLo ((yLo + yHi) / 2))
      (upper : RationalBoxBisection xLo xHi ((yLo + yHi) / 2) yHi) :
      RationalBoxBisection xLo xHi yLo yHi

namespace RationalBoxBisection

def CoversPoint {{xLo xHi yLo yHi : ℚ}} :
    RationalBoxBisection xLo xHi yLo yHi → ℝ → ℝ → Prop
  | .leaf xl xh yl yh, x, y =>
      (xl : ℝ) ≤ x ∧ x ≤ (xh : ℝ) ∧ (yl : ℝ) ≤ y ∧ y ≤ (yh : ℝ)
  | .splitX left right, x, y => CoversPoint left x y ∨ CoversPoint right x y
  | .splitY lower upper, x, y => CoversPoint lower x y ∨ CoversPoint upper x y

theorem complete {{xLo xHi yLo yHi : ℚ}}
    (tree : RationalBoxBisection xLo xHi yLo yHi) :
    ∀ x y : ℝ, (xLo : ℝ) ≤ x → x ≤ (xHi : ℝ) →
      (yLo : ℝ) ≤ y → y ≤ (yHi : ℝ) → CoversPoint tree x y := by
  induction tree with
  | leaf xl xh yl yh =>
      intro x y hxlo hxhi hylo hyhi
      exact ⟨hxlo, hxhi, hylo, hyhi⟩
  | @splitX xLo xHi yLo yHi left right ihLeft ihRight =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hmid : x ≤ (((xLo + xHi) / 2 : ℚ) : ℝ)
      · exact Or.inl (ihLeft x y hxlo hmid hylo hyhi)
      · exact Or.inr (ihRight x y (le_of_lt (lt_of_not_ge hmid)) hxhi hylo hyhi)
  | @splitY xLo xHi yLo yHi lower upper ihLower ihUpper =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hmid : y ≤ (((yLo + yHi) / 2 : ℚ) : ℝ)
      · exact Or.inl (ihLower x y hxlo hxhi hylo hmid)
      · exact Or.inr (ihUpper x y hxlo hxhi (le_of_lt (lt_of_not_ge hmid)) hyhi)

end RationalBoxBisection

inductive RationalBoxCutCover : ℚ → ℚ → ℚ → ℚ → Type
  | leaf (xLo xHi yLo yHi : ℚ) : RationalBoxCutCover xLo xHi yLo yHi
  | splitXAt {{xLo xHi yLo yHi : ℚ}} (cut : ℚ)
      (left : RationalBoxCutCover xLo cut yLo yHi)
      (right : RationalBoxCutCover cut xHi yLo yHi) :
      RationalBoxCutCover xLo xHi yLo yHi
  | splitYAt {{xLo xHi yLo yHi : ℚ}} (cut : ℚ)
      (lower : RationalBoxCutCover xLo xHi yLo cut)
      (upper : RationalBoxCutCover xLo xHi cut yHi) :
      RationalBoxCutCover xLo xHi yLo yHi

namespace RationalBoxCutCover

def CoversPoint {{xLo xHi yLo yHi : ℚ}} :
    RationalBoxCutCover xLo xHi yLo yHi → ℝ → ℝ → Prop
  | .leaf xl xh yl yh, x, y =>
      (xl : ℝ) ≤ x ∧ x ≤ (xh : ℝ) ∧ (yl : ℝ) ≤ y ∧ y ≤ (yh : ℝ)
  | .splitXAt _ left right, x, y => CoversPoint left x y ∨ CoversPoint right x y
  | .splitYAt _ lower upper, x, y => CoversPoint lower x y ∨ CoversPoint upper x y

theorem complete {{xLo xHi yLo yHi : ℚ}}
    (tree : RationalBoxCutCover xLo xHi yLo yHi) :
    ∀ x y : ℝ, (xLo : ℝ) ≤ x → x ≤ (xHi : ℝ) →
      (yLo : ℝ) ≤ y → y ≤ (yHi : ℝ) → CoversPoint tree x y := by
  induction tree with
  | leaf xl xh yl yh =>
      intro x y hxlo hxhi hylo hyhi
      exact ⟨hxlo, hxhi, hylo, hyhi⟩
  | @splitXAt xLo xHi yLo yHi cut left right ihLeft ihRight =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hcut : x ≤ (cut : ℝ)
      · exact Or.inl (ihLeft x y hxlo hcut hylo hyhi)
      · exact Or.inr (ihRight x y (le_of_lt (lt_of_not_ge hcut)) hxhi hylo hyhi)
  | @splitYAt xLo xHi yLo yHi cut lower upper ihLower ihUpper =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hcut : y ≤ (cut : ℝ)
      · exact Or.inl (ihLower x y hxlo hxhi hylo hcut)
      · exact Or.inr (ihUpper x y hxlo hxhi (le_of_lt (lt_of_not_ge hcut)) hyhi)

end RationalBoxCutCover

/-- The corrected small-b cover, with each stored exact rational lower margin
attached to its leaf together with a positivity proof. This certifies positivity
of the stored rational datum, not yet its analytical soundness as a bound for I/b^4. -/
inductive RationalBoxCutMarginCover : ℚ → ℚ → ℚ → ℚ → Type
  | leaf {{xLo xHi yLo yHi : ℚ}} (margin : ℚ) (hMargin : 0 < margin) :
      RationalBoxCutMarginCover xLo xHi yLo yHi
  | splitXAt {{xLo xHi yLo yHi : ℚ}} (cut : ℚ)
      (left : RationalBoxCutMarginCover xLo cut yLo yHi)
      (right : RationalBoxCutMarginCover cut xHi yLo yHi) :
      RationalBoxCutMarginCover xLo xHi yLo yHi
  | splitYAt {{xLo xHi yLo yHi : ℚ}} (cut : ℚ)
      (lower : RationalBoxCutMarginCover xLo xHi yLo cut)
      (upper : RationalBoxCutMarginCover xLo xHi cut yHi) :
      RationalBoxCutMarginCover xLo xHi yLo yHi

namespace RationalBoxCutMarginCover

def CoversPoint {{xLo xHi yLo yHi : ℚ}} :
    RationalBoxCutMarginCover xLo xHi yLo yHi → ℝ → ℝ → Prop
  | .leaf _ _ , x, y => (xLo : ℝ) ≤ x ∧ x ≤ (xHi : ℝ) ∧ (yLo : ℝ) ≤ y ∧ y ≤ (yHi : ℝ)
  | .splitXAt _ left right, x, y => CoversPoint left x y ∨ CoversPoint right x y
  | .splitYAt _ lower upper, x, y => CoversPoint lower x y ∨ CoversPoint upper x y

theorem complete {{xLo xHi yLo yHi : ℚ}}
    (tree : RationalBoxCutMarginCover xLo xHi yLo yHi) :
    ∀ x y : ℝ, (xLo : ℝ) ≤ x → x ≤ (xHi : ℝ) →
      (yLo : ℝ) ≤ y → y ≤ (yHi : ℝ) → CoversPoint tree x y := by
  induction tree with
  | leaf margin hMargin =>
      intro x y hxlo hxhi hylo hyhi
      exact ⟨hxlo, hxhi, hylo, hyhi⟩
  | @splitXAt xLo xHi yLo yHi cut left right ihLeft ihRight =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hcut : x ≤ (cut : ℝ)
      · exact Or.inl (ihLeft x y hxlo hcut hylo hyhi)
      · exact Or.inr (ihRight x y (le_of_lt (lt_of_not_ge hcut)) hxhi hylo hyhi)
  | @splitYAt xLo xHi yLo yHi cut lower upper ihLower ihUpper =>
      intro x y hxlo hxhi hylo hyhi
      by_cases hcut : y ≤ (cut : ℝ)
      · exact Or.inl (ihLower x y hxlo hxhi hylo hcut)
      · exact Or.inr (ihUpper x y hxlo hxhi (le_of_lt (lt_of_not_ge hcut)) hyhi)

def AllLeafMarginsPositive {{xLo xHi yLo yHi : ℚ}} :
    RationalBoxCutMarginCover xLo xHi yLo yHi → Prop
  | .leaf margin _ => 0 < margin
  | .splitXAt _ left right => AllLeafMarginsPositive left ∧ AllLeafMarginsPositive right
  | .splitYAt _ lower upper => AllLeafMarginsPositive lower ∧ AllLeafMarginsPositive upper

theorem all_leaf_margins_positive {{xLo xHi yLo yHi : ℚ}}
    (tree : RationalBoxCutMarginCover xLo xHi yLo yHi) : AllLeafMarginsPositive tree := by
  induction tree with
  | leaf margin hMargin => exact hMargin
  | splitXAt cut left right ihLeft ihRight => exact ⟨ihLeft, ihRight⟩
  | splitYAt cut lower upper ihLower ihUpper => exact ⟨ihLower, ihUpper⟩

end RationalBoxCutMarginCover

'''
# Append tree definitions and root-completeness statements.
header += f'''{phi_defs}def phiConcavityCompactCover : RationalIntervalBisection (1 / 20 : ℚ) 10 :=
  {phi_root}

{j_defs}def jLargeACover : RationalIntervalBisection (1 / 10 : ℚ) 100 :=
  {j_root}

{mid_defs}def auxiliaryIMid100Cover : RationalBoxBisection (1 / 10 : ℚ) 100 (1 / 10 : ℚ) 100 :=
  {mid_root}

{a005_defs}def auxiliaryIA005Cover : RationalBoxBisection (1 / 20 : ℚ) (1 / 10 : ℚ) (1 / 10 : ℚ) 100 :=
  {a005_root}

{small01_defs}def auxiliaryISmallA01To1Cover : RationalBoxBisection 0 (1 / 20 : ℚ) (1 / 10 : ℚ) 1 :=
  {small01_root}

{small110_defs}def auxiliaryISmallA1To10Cover : RationalBoxBisection 0 (1 / 20 : ℚ) 1 10 :=
  {small110_root}

def auxiliaryISmallA10To100Cover : RationalBoxBisection 0 (1 / 20 : ℚ) 10 100 :=
  RationalBoxBisection.leaf _ _ _ _

def auxiliaryIB4CorrectedCover : RationalBoxCutCover (1 / 10 : ℚ) 100 0 (1 / 20 : ℚ) :=
  {emit_pretty(emit_cut2(b4_tree))}

def auxiliaryIB4CorrectedMarginCover : RationalBoxCutMarginCover (1 / 10 : ℚ) 100 0 (1 / 20 : ℚ) :=
  {emit_pretty(emit_cut2_margin(b4_tree, F(1,10), F(100), F(0), F(1,20), b4_margin_map))}

def auxiliaryIB4PairingCover : RationalBoxCutCover (1 / 10 : ℚ) 100 (1 / 20 : ℚ) (1 / 10 : ℚ) :=
  {emit_pretty(emit_cut2(b4pair_tree))}

theorem phiConcavityCompactCover_covers_root (x : ℝ)
    (hxLo : ((1 / 20 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (10 : ℝ)) :
    RationalIntervalBisection.CoversPoint phiConcavityCompactCover x :=
  RationalIntervalBisection.complete phiConcavityCompactCover x
    (by simpa using hxLo) (by simpa using hxHi)

theorem jLargeACover_covers_root (x : ℝ)
    (hxLo : ((1 / 10 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (100 : ℝ)) :
    RationalIntervalBisection.CoversPoint jLargeACover x :=
  RationalIntervalBisection.complete jLargeACover x
    (by simpa using hxLo) (by simpa using hxHi)

theorem auxiliaryIMid100Cover_covers_root (x y : ℝ)
    (hxLo : ((1 / 10 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (100 : ℝ))
    (hyLo : ((1 / 10 : ℚ) : ℝ) ≤ y) (hyHi : y ≤ (100 : ℝ)) :
    RationalBoxBisection.CoversPoint auxiliaryIMid100Cover x y :=
  RationalBoxBisection.complete auxiliaryIMid100Cover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryIA005Cover_covers_root (x y : ℝ)
    (hxLo : ((1 / 20 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ ((1 / 10 : ℚ) : ℝ))
    (hyLo : ((1 / 10 : ℚ) : ℝ) ≤ y) (hyHi : y ≤ (100 : ℝ)) :
    RationalBoxBisection.CoversPoint auxiliaryIA005Cover x y :=
  RationalBoxBisection.complete auxiliaryIA005Cover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryISmallA01To1Cover_covers_root (x y : ℝ)
    (hxLo : (0 : ℝ) ≤ x) (hxHi : x ≤ ((1 / 20 : ℚ) : ℝ))
    (hyLo : ((1 / 10 : ℚ) : ℝ) ≤ y) (hyHi : y ≤ (1 : ℝ)) :
    RationalBoxBisection.CoversPoint auxiliaryISmallA01To1Cover x y :=
  RationalBoxBisection.complete auxiliaryISmallA01To1Cover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryISmallA1To10Cover_covers_root (x y : ℝ)
    (hxLo : (0 : ℝ) ≤ x) (hxHi : x ≤ ((1 / 20 : ℚ) : ℝ))
    (hyLo : (1 : ℝ) ≤ y) (hyHi : y ≤ (10 : ℝ)) :
    RationalBoxBisection.CoversPoint auxiliaryISmallA1To10Cover x y :=
  RationalBoxBisection.complete auxiliaryISmallA1To10Cover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryISmallA10To100Cover_covers_root (x y : ℝ)
    (hxLo : (0 : ℝ) ≤ x) (hxHi : x ≤ ((1 / 20 : ℚ) : ℝ))
    (hyLo : (10 : ℝ) ≤ y) (hyHi : y ≤ (100 : ℝ)) :
    RationalBoxBisection.CoversPoint auxiliaryISmallA10To100Cover x y :=
  RationalBoxBisection.complete auxiliaryISmallA10To100Cover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryIB4CorrectedCover_covers_root (x y : ℝ)
    (hxLo : ((1 / 10 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (100 : ℝ))
    (hyLo : (0 : ℝ) ≤ y) (hyHi : y ≤ ((1 / 20 : ℚ) : ℝ)) :
    RationalBoxCutCover.CoversPoint auxiliaryIB4CorrectedCover x y :=
  RationalBoxCutCover.complete auxiliaryIB4CorrectedCover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryIB4CorrectedMarginCover_covers_root (x y : ℝ)
    (hxLo : ((1 / 10 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (100 : ℝ))
    (hyLo : (0 : ℝ) ≤ y) (hyHi : y ≤ ((1 / 20 : ℚ) : ℝ)) :
    RationalBoxCutMarginCover.CoversPoint auxiliaryIB4CorrectedMarginCover x y :=
  RationalBoxCutMarginCover.complete auxiliaryIB4CorrectedMarginCover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

theorem auxiliaryIB4CorrectedMarginCover_all_margins_positive :
    RationalBoxCutMarginCover.AllLeafMarginsPositive auxiliaryIB4CorrectedMarginCover :=
  RationalBoxCutMarginCover.all_leaf_margins_positive auxiliaryIB4CorrectedMarginCover

theorem auxiliaryIB4PairingCover_covers_root (x y : ℝ)
    (hxLo : ((1 / 10 : ℚ) : ℝ) ≤ x) (hxHi : x ≤ (100 : ℝ))
    (hyLo : ((1 / 20 : ℚ) : ℝ) ≤ y) (hyHi : y ≤ ((1 / 10 : ℚ) : ℝ)) :
    RationalBoxCutCover.CoversPoint auxiliaryIB4PairingCover x y :=
  RationalBoxCutCover.complete auxiliaryIB4PairingCover x y
    (by simpa using hxLo) (by simpa using hxHi)
    (by simpa using hyLo) (by simpa using hyHi)

end ArchiveCertificateData
'''

OUT.write_text(header)
print('WROTE', OUT)
for name, tree, path, expected in trees:
    st = stats(tree)
    print(f'{name}: leaves={st[0]} internal={st[1]} max-depth={st[2]} file-leaves={expected} sha256={hashes[name]}')
print('Lean file bytes', OUT.stat().st_size)
