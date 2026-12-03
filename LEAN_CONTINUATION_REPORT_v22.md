# v22 continuation report — derivative interval bridge and concrete path derivatives

## New source modules

### `CurvatureFormalization.PhiPrimeIntervalEnclosureV22`

Introduces lower and upper interval formulas for `phiPrimeSeriesModel`, proves
pointwise enclosures from the signed Euler–Maclaurin enclosures of `S₂`, `S₃`,
and `S₄`, and then applies the mean value theorem to bound
`(phiSeriesModel (a+b) - phiSeriesModel b) / a`. A positive lower interval
margin also yields positivity of `phiPrimeSeriesModel` at every point in that
interval.

### `CurvatureFormalization.DirichletGraphDefectPathV22`

Defines the actual graph-defect path along a coordinate line, proves its
aggregate coordinate identity, obtains its derivative from the one-dimensional
chain rule and finite sums, and differentiates the actual spatial and time
components of the normalized timelike normal. The denominator path is the graph
defect itself, not an independent path parameter.

### `CurvatureFormalization.DirichletGraphTangentPathV22`

Defines the actual tangent frame along the same coordinate path, derives the
reciprocal-square-root derivative, and proves the componentwise derivative of
the tangent path equals the graph's mixed second variation. It also packages
the existing pathwise third-variation derivative as a concrete coordinate-path
specialization.

## Checks run for this archive

- `audit_phi_prime_interval_bounds_v22.py`: PASS — 48 interval cases and 238
  high-precision point checks; the endpoint calculations use exact rational
  fractions.
- `audit_v22_graph_path_derivatives.py`: PASS — six rational polynomial
  configurations, now including the tangent-frame inverse-square-root path
  derivative as well as the scalar defect and spatial/time normal quotients.
- `check_lean_hygiene.py`: PASS — no textual `sorry`, `admit`, or custom
  `axiom` tokens in the 53 Lean source files. The scan does not parse Lean or
  certify theorem elaboration.
- ZIP integrity check: recorded in `audit/v22_check_log.txt` after packaging.

The earlier v21 standalone certificates (direct-I boxes 41,229; small-a boxes
10,567; small-b boxes 29; large-a tail intervals 77; compact concavity
intervals 17,207; small-square and analytic concavity-tail audits) are retained
in the archive. They are inherited results, not all rerun in this v22 pass.

## Remaining formalization obligations

1. Convert the exact rational small-a and small-b endpoint rows to actual Lean
   proofs of every leaf field. The endpoint tables and numerical audits are
   not proof terms, and the new `phi'` interval bridge is not yet enough to
   imply every archived small-a secant margin without the additional concavity
   comparison used by the table generator.
2. Prove the small-square and large/tail scalar regions in Lean and instantiate
   all of them into one unconditional theorem on the positive quadrant.
3. Fill concrete `connectionPath_hasDerivAt` and `secondFormPath_hasDerivAt`
   witnesses for the actual graph coefficient functions; until those are
   instantiated, the full smooth graph-to-Gauss chain is not complete.
4. Replace the generic third-variation path's global derivative hypothesis by
   positive-domain hypotheses and instantiate it with the series-model
   derivatives at the actual coordinate and aggregate points.
5. Build and kernel-check with the pinned Lean 4.19.0 + Mathlib v4.19.0
   toolchain. This runtime does not have `lean`, `lake`, or `elan`, and network
   DNS is unavailable, so this step was not possible here.

The package is a meaningful source-level continuation, not a claim that the
whole result has already been mechanically verified.
