# Lean continuation report v19 — concrete first-frame decomposition and audit boundary

Date: 23 October 2026.

## v19 source changes

1. `DirichletGraphFrameDecompositionV18.lean` is now imported by `lean4/CurvatureFormalizationEndToEnd.lean`.
2. The pointwise tangent-frame and timelike-normal coefficients are defined explicitly by solving the spatial-coordinate equations and the Minkowski normal pairing.
3. `dirichlet_graph_vector_frame_normal_decomposition` reconstructs any ambient vector from those coefficients when `A = f(sum alpha) - sum_i f(alpha_i)` and the square-root inputs are positive.
4. `dirichlet_graph_second_variation_weingarten_decomposition` applies the reconstruction to the actual mixed second variation of the Dirichlet graph. The connection coefficients are now defined by the explicit tangent coefficients rather than postulated separately.
5. `dirichletGraphWeingartenSecondFormCoefficient_eq_neg_entry` connects the actual normal coefficient to the explicit second-form matrix, including the negative sign forced by the timelike unit normal.
6. `FiniteExteriorSquare.lean` now adds nonnegativity and strict-positivity consequences of the full all-ordered-index identity, assuming the diagonal gaps and rank-one weights have the required signs. The third-variation path derivatives, vector-level Gauss derivation, `I/b^4` cancellation identity, and scalar cover assembly remain included in the end-to-end root.

## Checks run in this runtime

- `verify_v18_b4_identity.py`: 500 exact-rational cases.
- `verify_v18_gauss_algebra.py`: 250 exact-rational cases.
- `verify_exterior_square_identity.py`: 1,000 compound entries, 120 finite exterior-square cases, 40 full ordered-index contractions, and 250 Schur-minimizer equality cases.
- `verify_boundary_identities.py`: four exact symbolic identities.
- `verify_new_lean_identities.py`: Schur sum-of-squares, sharpness, denominator cancellation, weighted Cauchy–Schwarz, and increment split.
- `verify_new_series_identities.py`: square/cube telescoping and cancellation identities.
- `verify_series_derivative_formulas.py`: first, second, and third reciprocal-series derivative identities.
- `verify_phi_second_corner_data.py`: 17,207 exact-rational leaves and source hash.
- The standalone `verify_series_scalar_corner_data.py` run passed all 41,229 direct-I endpoint rows (8,653 plus 32,576), including source hashes, outward rounding, and strict margins.
- `verify_v19_graph_decomposition.py`: 250 exact-rational frame/normal reconstruction cases and 250 exact-rational timelike-normal sign/unit-norm cases.
- The source-hygiene script passed over 49 Lean source files with no textual `sorry`, `admit`, or custom `axiom` declarations. This is a hygiene scan, not Lean parsing or elaboration.

## Outstanding proof obligations

The source still cannot honestly be called an end-to-end kernel-verified proof.

- **Toolchain:** no `lean`, `lake`, or `elan` executable is installed in this runtime; no `lake build` or kernel elaboration was possible.
- **Full graph Gauss constructor:** the first-frame decomposition is now concrete. The derivatives of the explicit tangent coefficients, second-form coefficient, and normal along coordinate paths must still be derived and assembled into `GaussWeingartenVectorData`, including the second-frame decomposition and normal derivative pairing. The graph’s third-variation lemmas provide the derivative ingredients but do not alone establish those coefficient derivative formulas.
- **Scalar leaves:** the central direct-I endpoint replay is connected in source. The 10,567 small-a leaves and 29 small-b leaves still need analytic enclosure fields instantiated. The archived rational margin tree proves that the stored margins are positive; it does not establish that those margins bound the actual infinite-series expressions.
- **Other scalar domains:** positivity on the small-square, large-a/moderate-b, large-a/small-b, and large-b regions remains explicit input to the global assembly theorem. No bound has been fabricated to fill these fields.
- **Special-function identity:** the current theorem chain concerns the defined reciprocal-series model; identification with a named Mathlib trigamma function remains separate.

## Interpretation

This continuation closes the pointwise first-frame decomposition and its second-form sign bridge, and it leaves the remaining analytic/geometric hypotheses visible in types. It does not complete the requested unconditional global result: the concrete second-frame derivative constructor and scalar certificate instantiations are still missing, and all Lean terms remain uncompiled until a Lean/Lake toolchain is available.
