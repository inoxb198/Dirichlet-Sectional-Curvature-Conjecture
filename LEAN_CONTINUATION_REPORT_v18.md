# Lean continuation report v18 — finite contraction, smooth graph jets, and scalar assembly

Date: 23 October 2026.

## v18 delta

1. Added `CurvatureFormalization/FiniteExteriorSquare.lean`, with the all-ordered-index contraction identity for the exterior-square gap and a separated theorem for the full rank-one contraction.
2. Added `CurvatureFormalization/SmoothDirichletThirdVariationV18.lean`: a coordinate frame path, its mixed-second-variation derivative, explicit third mixed variations, the relevant `HasDerivAt` chain rules, and variation-direction symmetry.
3. Added `CurvatureFormalization/GaussWeingartenVectorDerivationV18.lean`: vector-level Minkowski bilinearity, second-frame derivative pairing, actual mixed-derivative commutation, and the coordinate Gauss conclusion.
4. Corrected the timelike-normal sign convention in `ConcreteDirichletGaussBridge.lean`: the Gauss--Weingarten normal coefficient is `-⟨∂ᵢEⱼ,N⟩` for `⟨N,N⟩=-1`. The explicitly calculated graph normal-pairing matrix therefore needs a minus sign when inserted as the coefficient field.
5. Added `SmallB4ScalarCertificatesV18.lean` with the exact `I/b⁴` cancellation identity, soundness theorem for component-certified small-b leaves, and recursive composition over the 11- and 18-leaf cut-cover trees.
6. Added `ScalarRegionAssemblyV18.lean`, assembling the central direct-`I` replays, certificate families for the small-coordinate regimes, and explicit residual small-square / tail theorem obligations into a single global theorem.
7. Added independent rational regression checks and documentation in `proofs/v18_end_to_end_formalization_status.md`.

## Regression outcomes

Passed in this runtime:

- `audit/verify_v18_b4_identity.py`: 500 exact rational cases.
- `audit/verify_v18_gauss_algebra.py`: 250 exact-rational coordinate Gauss cases.
- `audit/verify_exterior_square_identity.py`: 1,000 compound entries; 120 finite exterior-square cases; 40 full ordered-index contractions; 250 Schur-minimizer equality cases.
- `audit/verify_boundary_identities.py`: four exact symbolic identities.
- `audit/verify_new_lean_identities.py`: Schur sum-of-squares, sharpness, denominator cancellation, weighted Cauchy–Schwarz factorization, and increment split identities.
- `audit/verify_new_series_identities.py`: square/cube telescoping and cancellation identities.
- `audit/verify_series_derivative_formulas.py`: three reciprocal-series derivative identities.
- `audit/verify_phi_second_corner_data.py`: all 17,207 exact-rational corner rows and source hash.

The combined run of `verify_series_scalar_corner_data.py` exceeded 180 seconds, but its separate standalone run completed and passed all 41,229 direct-I corner rows, including both source hashes, all outward-rounded endpoint constants, and all strict margins.

## What is now formalized at source level

The all-ordered-index exterior contraction is stated explicitly, with every cross term represented. The graph's scalar coordinate derivatives are extended to third variation. The coordinate Gauss equation is derived from vector-valued Gauss--Weingarten decomposition and ambient mixed-derivative commutation, and the concrete graph bridge now reflects the timelike sign correctly. The `I/b⁴` normalization is an exact identity and component-level leaf conditions imply positivity through a proved lemma.

## Remaining obligations — still real

- **No Lean kernel build:** this environment has no `lean`, `lake`, or `elan`; the new Lean terms have not been elaborated. Python checks are independent algebra/data regressions only.
- **Concrete graph Gauss–Weingarten constructor:** still needed are the tangent coefficient formula from the inverse Gram matrix, normal derivative pairing and its derivative, and the full second-frame derivative decomposition derived from the graph's variation formulas. `GaussWeingartenVectorData` is now the vector-level target of this construction, but it is not yet filled automatically from the explicit map.
- **Leaf instantiation:** the small-`a` schema is connected to its cover tree but the 10,567 per-leaf component-bound records are not populated. The small-`b` schema has 29 per-leaf bound obligations not populated; archived margin-only values do not prove the analytic bounds.
- **Remaining scalar domains:** small-square, large-`a`/moderate-`b`, large-`a`/small-`b`, and large-`b` positivity still enter the global assembly as explicit theorem fields.
- **Special-function identification:** no claim that the source series equals Mathlib's named trigamma function has been added.

Accordingly, v18 improves the formal source and makes the last proof obligations more explicit and composable, but is not an unconditional kernel-verified end-to-end proof of the global curvature theorem.
