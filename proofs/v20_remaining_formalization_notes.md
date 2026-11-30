# v20 exact remaining proof obligations

This note is deliberately a list of propositions that must still be discharged, not a claim that their names amount to proofs.

## A. Concrete geometric constructor

Target: a concrete value
`dirichletGraphPathDataV20 : GaussWeingartenPathData ι`
for the graph map
`alpha ↦ ((chi (alpha i))_i, chi (∑ i, alpha i))`.

The generic pathwise theorem in `GaussWeingartenDifferentiateV20.lean` already derives the second-frame decomposition and normal-derivative pairing. The unfinished work is to populate each `HasDerivAt` field with actual chain-rule proofs. Required fields include:

- derivatives of frame paths from `chiD`/`chiDD`;
- derivatives of the first-frame/second-variation paths from `chiDD`/`chiDDD`;
- derivatives of the explicit tangent/normal coefficients defining `dirichletGraphConnectionCoefficient` and `dirichletGraphWeingartenSecondFormCoefficient`;
- derivative of the normalized graph normal path;
- value-identification lemmas at `t = 0`;
- concrete identification of the `secondForm` coefficient with the negative of the explicit Minkowski normal pairing / second-form entry;
- concrete mixed second derivative commutation, obtained from the already-stated symmetry of third mixed variations and the actual derivative formulas.

A valid completion should define the path functions from the graph formulas, prove the derivative statements, and apply the generic constructor. It must not introduce these derivative facts as fields of another data structure and call that a concrete proof.

## B. Small-a leaves

The table `small_a_scaled_leaves.tsv` has 10,567 rational rows. For each terminal box, populate a `SmallAScaledScalarLeaf box`. In addition to the exact margin fields, each term needs the four universal-in-the-box statements:

1. lower bound on `additiveIncrement fSeriesModel a b / a`;
2. upper bound on `phiSeriesModel a / a`;
3. upper bound on `fSeriesModel b`;
4. upper bound on `(phiSeriesModel (a+b) - phiSeriesModel b) / a`.

The data must be derived from proven EM endpoint enclosure lemmas at the listed endpoints, with closed-rational comparisons discharged inside Lean (e.g. `norm_num`/certified rational arithmetic after unfolding closed endpoint formulas). The Python `Fraction` audit alone cannot discharge these fields.

## C. Small-b leaves

The table `small_b4_component_leaves.tsv` has 29 rational rows. For each terminal box, populate a `SmallB4ScalarLeaf box`, proving pointwise lower bounds for `b4P`, `b4Q`, `b4V`, `b`, `b4L`, the square term, and the correction term. The exact cancellation-free identity `auxiliaryIOnSeriesModel_div_b4_identity` then applies the per-leaf positive margin.

## D. Other global scalar regions

Provide proofs for:

- `smallSquare : ∀ a b, 0<a≤1/10 → 0<b≤1/10 → 0<I(a,b)`;
- `largeAModerateB` when `a ≥ 100` and `1/10 ≤ b ≤ 100`;
- `largeASmallB` when `a ≥ 100` and `0 < b ≤ 1/10`;
- `largeB` when `b ≥ 100`.

These require analytic inequalities for the actual series model. Passing a finite interval audit or having a residual field named after a region is not enough.

## E. Build gate

Before the development can be described as formally verified, run `lake env lean CurvatureFormalizationEndToEnd.lean` (or the project’s equivalent target) using Lean 4.19.0 and the matching Mathlib dependencies, then resolve all elaboration errors. There is no compiler installed in the current runtime, so v20 cannot meet this gate here.
