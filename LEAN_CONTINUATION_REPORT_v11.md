# Lean formalization continuation — v11

Date: 22 October 2026

## Concrete work added

1. **Derived global monotonicity for the series model.** `CurvatureFormalization/PhiMonotonicity.lean` joins the small, compact, and large regions proving `phiPrimeSeriesModel_pos_all`, derives strict monotonicity of `phiSeriesModel` on positive arguments, and proves that the additive increment `f(a+b)-f(a)-f(b)` is monotone in each positive argument by differentiating the difference map. These results apply to the explicitly defined reciprocal-power series model.

2. **Sharper interval corners.** `CurvatureFormalization/SeriesCertifiedLeaves.lean` now proves that a lower-left corner bound for the increment propagates to the whole box, and that the upper-x / upper-sum corner enclosures for `phi` and its gap are sound by monotonicity. The scalar leaf soundness theorem uses these derived facts rather than assuming the corner reductions.

3. **A concrete direct-I leaf.** `CurvatureFormalization/RegionalSeriesLeafExamples.lean` fills a `SeriesScalarPositivityLeaf` for the first archived box in `[1/10,100]^2`, with outward-rounded rational values for the increment, `phi`, `f`, and gap. The rational corner margin is strictly positive.

4. **Regional cover composition.** `CurvatureFormalization/ArchivedSeriesCertificateBridge.lean` proves that supplying every leaf of either of the two archived direct-I covers with a `SeriesScalarPositivityLeaf` implies positivity of the series-model auxiliary expression across the respective root rectangle. This is an implication conditional on leaf certificates, not a claim that every leaf has been instantiated.

5. **Exact corner data for all direct-I leaves.** `audit/generate_series_scalar_corner_data.py` generated `certificates/global_inequality_I_proof/series_scalar_corner_data.tsv` with 41,229 records: 32,576 leaves for `[1/10,100]^2` and 8,653 leaves for `[1/20,1/10] x [1/10,100]`. Each record contains its exact rational box, subdivision depth, and four outward-directed constants rounded to the `10^-18` grid. `audit/verify_series_scalar_corner_data.py` independently recomputes every entry against the separate legacy exact-fraction auditor and checks both source-file hashes, all rounding directions, and every positive exact common-denominator margin.

## Checks that passed

- `python audit/verify_regional_series_leaf_example.py`
- `python audit/verify_series_scalar_corner_data.py` — all 41,229 rows
- `python certificates/audit_scripts/audit_I_direct_boxes.py` — 8,653 and 32,576 boxes, respectively
- `python audit/verify_boundary_identities.py` — 4 identities
- `python audit/verify_new_lean_identities.py` — 5 algebraic identities
- `python audit/verify_new_series_identities.py` — 4 algebraic identities
- `python audit/verify_series_derivative_formulas.py` — derivative algebra identities
- `python lean4/scripts/check_lean_hygiene.py` — 29 Lean source files; no `sorry`, `admit`, or custom `axiom` tokens

These are exact-rational/symbolic/source-text checks, **not** Lean elaboration. This runtime has no `lean`/`lake` executable. In the user's Windows environment, Git's Mathlib clone continues to fail with `fatal: invalid hash`, so `lake build` has not passed.

## Explicitly remaining

- Convert the 41,229 rows into kernel-checked per-leaf Lean certificates (or a compact verified rational checker) and prove the whole direct-I regions in Lean. The TSV is audited data, not a substitute for the `delta_corner_bound`, `phi_corner_bound`, `f_corner_bound`, and `gap_corner_bound` fields in Lean.
- Formalize the separate rescaled `I/b^4` representation and connect the 11- and 18-leaf covers to it.
- Prove the full exterior-square quadratic-form regrouping, not only the local Schur lower bound.
- Formalize the actual Lorentzian embedding, second fundamental form, Gauss equation, and spectral bridge to the Dirichlet Fisher–Rao metric.
- Connect the series model to the named special-function definitions used in the manuscript and complete all global scalar inequalities.
- Run `lake build` on Lean 4.19.0 / Mathlib v4.19.0, resolve actual elaboration issues, and audit theorem dependencies.

No claim is made that the entire conditional all-dimensional curvature theorem is Lean-verified. The current development is a stronger proof-producing source layer plus an exact-rational dataset to support the next Lean certificate-generation pass.
