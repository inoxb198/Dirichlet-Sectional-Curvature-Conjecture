#!/usr/bin/env python3
"""Independent symbolic sanity check of the new boundary rational identities.

This check is diagnostic only; Lean kernel verification is still required.
"""
import sympy as s

fa, fb, fu, da, db, du = s.symbols("fa fb fu da db du", nonzero=True)
delta = fu - fa - fb
T1 = da * fb * (du - db) / delta
T2 = db * fa * (du - da) / delta
boundary = 2 * delta - da * db + T1 + T2
det = da * db - (da * fb * (du - db) + db * fa * (du - da)) / delta
ratio = da * db * du * (fu / du - fa / da - fb / db) / delta
gap_num = 2 * delta**2 - da * db * du * (fu / du - fa / da - fb / db)
checks = {
    "determinant identity": det - ratio,
    "boundary equals 2 delta minus determinant": boundary - (2 * delta - det),
    "boundary equals reduced gap divided by delta": boundary - gap_num / delta,
    "gap numerator equals delta times boundary": gap_num - delta * boundary,
}
for label, expr in checks.items():
    reduced = s.factor(expr)
    print(f"{label}: {reduced}")
    if reduced != 0:
        raise SystemExit(f"FAILED: {label}")
print(f"PASS: {len(checks)} symbolic identities simplify exactly to zero.")
