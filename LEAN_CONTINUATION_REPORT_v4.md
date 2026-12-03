# Lean continuation report v4 — 22 October 2026

## Scope

This increment targets the three open formalization layers: (1) the finite-sum Schur inequality and its concrete exterior-square coefficients; (2) the reciprocal-trigamma series estimates and the route toward machine-checkable interval certificates; and (3) Lorentzian matrix identities and the bridge toward the actual Gauss/spectral curvature formula.

## Changes

### 1. Schur/exterior-square algebra

`CurvatureFormalization/ExteriorSquareSchur.lean` contains a composed chain from weighted finite-sum Cauchy--Schwarz to each nuisance-block lower bound, a componentwise estimate for the Schur-denominator sum, the exact equality of the substituted Schur scalar with the aggregate-corner expression, and strict positivity of the separated-coordinate form. `CurvatureFormalization/RankOneGeometry.lean` adds the exact entrywise formula for `2 A I - ∧²(D-ppᵀ/A)` and the diagonal pair coefficient.

**Not complete:** there is still no proof that the full quadratic form over all pair coordinates, built from those compound-matrix entries, regroups to the exact separated-coordinate sum-of-squares expression used in `ExteriorSquareSchur.lean`. This is the missing concrete algebraic link; the scalar Schur result should not be described as fully instantiated until it is proved.

### 2. Reciprocal-square/cube series estimates

`BetaCurvature/TrigammaTailBounds.lean` now contains:

- summability of the reciprocal-square and reciprocal-cube series models;
- exact finite-head/infinite-tail decomposition;
- finite telescoping remainder bounds and their lift to actual `tsum` tails;
- monotonicity of each reciprocal-square term with respect to a positive argument;
- `trigammaSeries_enclosure_on_interval`, bounding the series from below by a right-endpoint partial sum and from above by a left-endpoint partial sum plus an explicit rational-form tail; and
- positivity and the elementary inverse-series estimate `(trigammaSeries x)⁻¹ ≤ x²`.

The series definition is intentionally named a *series model*. Equality with Mathlib's named trigamma function, termwise differentiation, the reciprocal-derivative identities, sharper Euler--Maclaurin remainder formulas, all interval endpoint evaluations, and the actual archive leaves have not yet been formalized. Consequently the global inequality `I(a,b)>0` is not proved in Lean by this increment.

### 3. Lorentzian/Gauss/spectral geometry

`CurvatureFormalization/RankOneGeometry.lean` adds `lorentzian_gram_quadratic_pos`: the rank-one Gram form is positive on every nonzero vector when `A>0`, by applying the finite-dimensional weighted Cauchy--Schwarz/rank-one theorem. The module also contains exact left/right Gram inverse identities, the `G⁻¹B` entry formula, diagonal similarity to the symmetric rank-one representative, the exterior-gap compound-entry identity, diagonal pair entries, and the abstract principal-frame Gauss quotient bound from a sorted spectrum.

**Not complete:** no smooth embedding function or derivative is defined, no identification of the geometric second fundamental form with the matrix is proved from derivatives, the Gauss equation of the concrete Fisher--Rao Dirichlet manifold is not formalized, and the concrete symmetric matrix has not been linked via a formal spectral theorem to the abstract ordered eigenvalue interface.

## Checks actually run

- `python audit/verify_new_lean_identities.py` passed its symbolic identity diagnostics.
- `python audit/verify_boundary_identities.py` passed four exact symbolic boundary identities.
- `python lean4/scripts/check_lean_hygiene.py` passed its text scan: 19 Lean sources, no occurrences of `sorry`, `admit`, or custom `axiom` declarations.
- Source scripts were not changed by the Lean work.

These checks do **not** parse Lean or verify proof terms. No `lean` or `lake` executable is installed in the authoring environment, and external dependencies could not be fetched from this runtime. Therefore no `lake build` was run and no compiler/kernel success is claimed. The newly added source remains subject to the user's pinned Lean 4.19.0 / Mathlib v4.19.0 build.

## Bottom line

The increment materially advances all three layers but does not finish them end-to-end. What is proved in source is separated from the three missing links above. The final conditional Dirichlet curvature theorem remains a research formalization in progress, not a fully kernel-checked proof.
