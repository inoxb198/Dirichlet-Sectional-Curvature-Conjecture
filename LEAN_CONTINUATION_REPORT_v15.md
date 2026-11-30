# Lean continuation report — v15

## Scope of this project refresh

Version 15 carries forward the v14 proof package and refines
`lean4/CurvatureFormalization/SeriesCertifiedLeaves.lean`. The scalar leaf
soundness argument now uses the general interval enclosures of the reciprocal-
power series model directly, rather than relying on the separate monotonicity
lemmas for the corner bounds. This makes the proof route conservative with
respect to the sign of the difference `phi(a+b) - phi(b)` by bounding its
contribution using `max gapUpper 0`.

The file still provides a *generic certificate interface*: a concrete leaf
must supply rational comparisons (`delta_corner_bound`, `phi_corner_bound`,
`f_corner_bound`, and `gap_corner_bound`) against the series-derived endpoint
bounds. The archived Euler–Maclaurin records have not all been instantiated
as values of this newer `SeriesScalarPositivityLeaf` structure.

## Files to start with

- `lean4/CurvatureFormalization/SeriesCertifiedLeaves.lean` — v15 refinement
  of the interval-based scalar-leaf soundness proof.
- `lean4/CurvatureFormalization/DirectIScalarEndpointReplay.lean` and
  `lean4/CurvatureFormalization/PhiSecondConcavityReplay.lean` — existing
  generated direct-I and compact concavity replay candidates.
- `lean4/BetaCurvature/SharpTailEnclosures.lean` and
  `lean4/BetaCurvature/FifthPowerTailEnclosure.lean` — series remainder
  infrastructure.
- `certificates/global_inequality_I_proof/series_scalar_corner_data.tsv` and
  `certificates/global_inequality_I_proof/phi_second_concavity_corner_data.tsv`
  — exact-rational certificate data.

## Checks and limitations

The source-hygiene script passed for 37 Lean files and found no textual
`sorry`, `admit`, or custom `axiom` declarations. This is only a static hygiene
scan: it neither parses Lean nor checks proof terms.

**No `lake build` success is claimed for v15.** The package has not been
compiled against Lean 4.19.0 and Mathlib v4.19.0 in this environment. The
new leaf proof and the generated replay modules must be compiled in a
network-enabled Lean environment before their declarations can be described
as kernel-verified.

The remaining global scalar regions, the full exterior-square quadratic-form
identity instantiated in the concrete matrix model, and the differential-
geometric chain identifying the Lorentzian embedding, second fundamental
form, Gauss equation, and concrete Dirichlet curvature are still open proof
obligations. The main all-dimensional Dirichlet result therefore remains
conditional and is not an end-to-end Lean-verified theorem in this package.

## Build

From `lean4/`, using the pinned toolchain and an available GitHub connection:

```bash
lake update
lake exe cache get
lake build
```

For focused checking, use the target modules first and then the complete
`CurvatureFormalization` library. Report and fix the first elaboration error;
the static checks are not substitutes for compilation.
