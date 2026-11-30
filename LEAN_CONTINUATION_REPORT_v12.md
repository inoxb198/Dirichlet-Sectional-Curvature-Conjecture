# Lean continuation report — v12

Date: 22 October 2026

## Increment delivered

Added `lean4/CurvatureFormalization/DirectIScalarMarginAudit.lean`, generated
from the exact rational corner table. It contains the full 41,229 rows from the
`mid100` and `a005` regions, re-ordered into depth-first order of the archived
rational subdivision trees. For each row it stores the rational box, original
row index, D/P/F/G ticks on the common grid 10^18, and the exact integer-scaled
margin numerator.

The Lean file defines `DirectIScalarCornerRecord.ValidMargin` and uses
`native_decide` on 81 chunks of at most 512 rows to check (i) positivity of each
corner constant and margin, and (ii) the exact identity

`margin = D_ticks^2 * 10^18 - P_ticks * F_ticks * G_ticks`.

The file also defines a depth-first leaf enumerator for the two archived cover
trees and states two `native_decide` equalities: the compact-region row boxes
match every leaf of `auxiliaryIMid100Cover` in order, and the mixed-strip row
boxes match every leaf of `auxiliaryIA005Cover` in order. A rational lemma
connects the integer numerator check to positivity of the scaled rational margin.

## Independent checks run in this environment

- The generator parsed both archive trees and matched every one of 32,576 and
  8,653 table boxes to exactly one tree leaf.
- The generator independently rechecked `D^2 * 10^18 > P*F*G` and the stored
  margin identity for all 41,229 rows using Python integers.
- The underlying independent exact-Fraction corner-data verifier passed all
  41,229 rows and checked both source hashes (the v11 log/source archive is
  retained in `audit/`).
- The source-hygiene checker is run after generation; see the final audit log.
- The new Lean file has not been compiled in this environment because neither
  `lean` nor `lake` is installed here. Hence `native_decide` statements are
  generated proof candidates awaiting compiler/kernel validation.

## What this closes, and what it does not

This increment formally specifies exact margin checks and the row/box mapping in
Lean source. Once compiled, the finite integer properties and the two ordered
box-list equalities will be kernel-checked. The independent Python checks are
not a substitute for that compilation.

It does not prove the endpoint-enclosure fields `delta_corner_bound`,
`phi_corner_bound`, `f_corner_bound`, and `gap_corner_bound` for every row, nor
does it complete the `I/b^4` regions, the full exterior-square regrouping, or
the concrete Lorentzian embedding and Gauss-equation bridge. The conditional
all-dimensional curvature theorem is still not end-to-end Lean-verified.

## Reproduction

From the package root, regenerate the source with:

```bash
python audit/generate_lean_direct_i_margin_audit.py
```

Then, from `lean4/`, after dependencies are installed:

```bash
lake build CurvatureFormalization.DirectIScalarMarginAudit
lake build
python scripts/check_lean_hygiene.py
```
