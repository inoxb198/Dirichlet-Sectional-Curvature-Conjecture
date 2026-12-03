# Lean continuation report — v13

Date: 22 October 2026

## Increment

This version extends the v12 exact rational margin audit with proof candidates for the endpoint inequalities that feed the direct-`I` scalar-leaf theorem.

New files:

- `lean4/CurvatureFormalization/DirectIScalarEndpointAudit.lean`
- `lean4/CurvatureFormalization/DirectIScalarEndpointReplay.lean`
- `audit/generate_lean_direct_i_endpoint_replay.py`
- `lean4/ENDPOINT_REPLAY_STATUS.md`

The endpoint module redefines the finite square/cube reciprocal-power sums and the signed Euler–Maclaurin endpoint expressions entirely over `ℚ`, proves cast identities into the real-valued series-model enclosures, defines an exact Boolean checker for box geometry and the four D/P/F/G outward-rounding comparisons, and turns a valid row into `SeriesScalarPositivityLeaf` using the existing leaf-soundness theorem.

The replay generator consumes all 41,229 exact rational rows: 32,576 leaves in `[1/10,100]^2` and 8,653 leaves in `[1/20,1/10] × [1/10,100]`. Rows are checked against rational endpoint formulas and split into chunks of at most 64 records for `native_decide`. The generated source then composes the per-row checks with stored positive-margin results and archived cover completeness, producing two source-level theorem declarations:

- `directIScalar_positive_on_mid100`
- `directIScalar_positive_on_a005`

They state positivity of the series-model auxiliary scalar on those complete root rectangles, if the Lean sources elaborate as intended. They do not establish positivity on all of `(0,∞)²`.

## Checks executed

- `python audit/generate_lean_direct_i_endpoint_replay.py` regenerated the replay source (183,584 bytes; 81 chunk-level list checks and 644 slice-level `native_decide` checks).
- `python audit/verify_series_scalar_corner_data.py` passed all 41,229 rows, checked the source hashes and row counts, verified outward-rounding directions for D/P/F/G, and recomputed every exact integer-scaled margin as strictly positive.
- `python lean4/scripts/check_lean_hygiene.py` passed the 32 Lean source files scanned at the time of the run; it found no `sorry`, `admit`, or custom `axiom` tokens. This is only a textual scan, not a syntax, elaboration, or kernel check.
- A separate invocation of `python certificates/audit_scripts/audit_I_direct_boxes.py` did not finish within the 300-second execution window in this run. This run is not counted as a fresh pass for that script; prior audit evidence remains in the archived logs.
- **No Lean compilation was possible.** `lean` and `lake` are not installed in the authoring environment. The generated declarations have not been kernel-checked; their `native_decide` chunks and composition proofs must be validated with Lean 4.19.0 and Mathlib v4.19.0.

## Exact status and remaining obligations

At the external audit-data level, the rational corner table, exact margins, outward-rounding, and row-to-leaf mapping have been checked. At source level, all four endpoint comparisons are now encoded as Lean Boolean checks, and the two region theorem declarations are composed through the box soundness and coverage proof APIs. A successful Lean build is required before reporting these as kernel-verified theorems.

Remaining mathematical gaps:

1. Prove the other regions of the global scalar inequality: very small `a` via the rescaled `I/a^2` estimate, small `b` via `I/b^4`, and the unbounded tail regions.
2. Instantiate every archived `phi'' < 0` leaf with a Lean proof of its actual analytic enclosure, not only cover geometry or external rational margins.
3. Complete the exterior-square quadratic-form identity connecting `2 A I^{∧2} − ∧²C` to the exact sum-of-squares expression used in the Schur argument.
4. Construct and differentiate the actual smooth Lorentzian embedding; prove its induced metric and second fundamental form, then formalize the Gauss equation and exact spectral curvature criterion for the concrete Dirichlet manifold.
5. Keep the Beta curvature lower bound as the explicit conditional hypothesis of the main theorem unless a separate proof of that bound is supplied.

## Reproduction

From the package root:

```bash
python audit/generate_lean_direct_i_endpoint_replay.py
python audit/verify_series_scalar_corner_data.py
python lean4/scripts/check_lean_hygiene.py
```

From `lean4/`, after dependencies are available:

```bash
lake build CurvatureFormalization.DirectIScalarEndpointReplay
lake build CurvatureFormalization
lake build
```

The full curvature theorem is not yet an end-to-end Lean-verified result.
