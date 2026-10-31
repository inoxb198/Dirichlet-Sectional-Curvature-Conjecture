# Lean 4 formalization map

Pinned toolchain: `leanprover/lean4:v4.19.0`; Mathlib pinned in `lakefile.lean` to `v4.19.0`.

## Added spectral estimate

`CurvatureFormalization/Spectral.lean` proves the scalar large-overlap case: if `A ≥ 1/2`, `μ₁ μ₂ ≤ d₁ d₂`, and `0 < dᵢ < 1`, then `-(μ₁ μ₂)/(4A) > -1/2`. The spectral domination premise is explicit; deriving it for the concrete Dirichlet matrix remains part of the geometric formalization.

## Added exact boundary module

`BetaCurvature/BoundaryIdentity.lean` adds algebraic proofs for the actual Beta boundary expression:

- `beta_determinant_eq_r_ratio`: derives the rank-one determinant formula as a rational identity.
- `beta_boundary_scalar_eq_two_delta_sub_det`: proves the expanded `L₀` formula equals `2 Δ - det C`.
- `beta_boundary_scalar_eq_gap_div`: proves `L₀ = G/Δ` directly, rather than requiring this identity as an unrelated hypothesis.
- `beta_curvature_gap_matches_boundary`: proves the reduced Beta gap numerator equals `Δ L₀`.
- `beta_reduced_curvature_iff_boundary_positive`: derives the equivalence between the reduced Beta curvature lower bound and positivity of the actual boundary scalar when `Δ > 0`.

These are rational-function identities over `ℝ`; the nonzero denominator conditions are explicit. They do not define the trigamma-based functions or establish the geometric determinant/Gauss identities.

## Combined conditional scalar chain

`CurvatureFormalization/Boundary.lean` now includes `beta_assumption_transfers_actual_boundary_to_interior`. This composes the actual algebraic Beta boundary theorem with `tail_transfer_positive`. The quantities that encode the two tail estimates remain explicit hypotheses:

- `A₀ Yᵢ ≤ E²`;
- `Tᵢ₀ A₀ / (A₀ + E + Yᵢ) ≤ Tᵢ`;
- `0 ≤ Tᵢ₀ ≤ A₀`, plus the stated nonnegativity assumptions.

So the scalar assembly is formalized conditionally; the special-function proof that supplies these inequalities has not yet been connected to Lean.

## Other modules

- `CurvatureFormalization/Algebra.lean`: reduced curvature-gap equivalence, eigenvalue-product scalar criterion, monotone-corner bound.
- `CurvatureFormalization/TailTransfer.lean`: one-term loss bound, two-term transfer, positivity propagation, denominator-clearing lemma.
- `CurvatureFormalization/GlobalAssembly.lean` and `BetaCurvature/GlobalAssembly.lean`: abstract regional coverage arguments. A bad bound hypothesis in one regional branch was corrected in `CurvatureFormalization/GlobalAssembly.lean`.
- `BetaCurvature/Core.lean`: reduced Beta curvature-gap equivalence and corner lemma.
- `BetaCurvature/RationalIdentities.lean`: polynomial identities over `ℚ` proved by `ring` and `norm_num`.


The tail-transfer layer was also strengthened: `TailTransfer.lean` now proves the exact cancellation of the common Schur denominator and a generic `transfer_term_lower_bound_of_monotone_numerator` lemma. `Boundary.lean` composes it in `beta_assumption_transfers_actual_boundary_to_interior_of_monotone_tails`, deriving the two normalized term-comparison inequalities from the simplified term formulas, nonnegative coefficients, and `du ≤ ds`. The separate bounds `T10,T20 ≤ A0` and `A0*Yi ≤ E²` remain explicit scalar-analytic inputs.

## Formalization continuation (22 October 2026)

Three source modules were added after the boundary/transfer work:

- `CurvatureFormalization/SchurScalar.lean`: an exact weighted scalar Schur lower bound. Given `p^2 ≤ q*m`, `A,d,q > 0`, it proves
  `d*u^2/(A+d*q) ≤ m + d/A*(u+p)^2`; a second theorem proves sharpness by an equality construction. The same module also proves weighted finite-sum Cauchy–Schwarz and packages it as `finite_sum_schur_lower_bound`. The remaining step is to instantiate this generic theorem with the exact coefficients and denominator comparisons in the concrete exterior-square reduction.
- `BetaCurvature/IncrementLemmas.lean`: proves the additive-increment split and the three-coordinate lower-bound deduction from explicit increment-monotonicity and two-coordinate lower-bound hypotheses. The reciprocal-trigamma facts supplying those hypotheses are not formalized here.
- `CurvatureFormalization/SplitCover.lean`: defines recursive x/y bisection trees over rational boxes and proves coverage of the root by the leaves. It is a general checked-tree interface, not yet instantiated by the archived certificate files; it does not yet certify the rational interval enclosures or positivity of any particular leaf.

`CurvatureFormalization.lean` imports the new modules so a successful `lake build` will exercise them. The authoring runtime still has no Lean executable and outbound DNS to `releases.lean-lang.org` fails, so these additions have not been compiled here. The status is source-level proof development with static checks; compiler/kernel verification remains pending.

## Not yet formalized

1. Identifying the explicit reciprocal-power series model and its derivative definitions with the named trigamma special function used by the source manuscript, and formalizing `r = f/φ` in the complete special-function interface.
2. The special-function inequalities and series/Hurwitz-zeta/Euler–Maclaurin remainder bounds.
3. Kernel-checking the nine generated cover trees and formalizing the soundness of each analytic endpoint enclosure and stored margin. Root coverage is encoded for those nine selected data files; the analytic correctness of the leaves is not yet proved.
4. The Lorentzian embedding, second fundamental form, Gauss equation, exterior-square reduction, and the relation between their eigenvalues and the concrete scalar conditions.
5. An end-to-end theorem whose hypotheses are only the Beta bound and whose conclusion is the geometric Dirichlet sectional-curvature bound.

No theorem in this code should be described as proving these absent pieces.


## Further continuation (22 October 2026, v4)

- `CurvatureFormalization/ExteriorSquareSchur.lean` now proves the two-block finite-sum Schur lower bound with the zero-`Q` case admitted algebraically, the componentwise aggregate tail upper bound, the exact identity between the substituted Schur gap and the manuscript's aggregate corner expression, and strict positivity of the *separated-coordinate* exterior form from that corner gap. `RankOneGeometry.lean` now supplies the entrywise compound-matrix expansion of `2 A I - ∧²(D-ppᵀ/A)` and its diagonal entries. **Still missing:** an end-to-end theorem that the full exterior-square quadratic form of that concrete matrix is exactly the separated-coordinate sum-of-squares form used by the Schur lemma, including every off-diagonal pair coupling. Thus the Schur reduction is not yet fully instantiated at the matrix-quadratic-form level.
- `BetaCurvature/TrigammaTailBounds.lean` now lifts the finite telescoping square/cube tail estimates to the actual convergent series model by `Real.tsum_le_of_sum_range_le`; proves a positive-argument monotonicity lemma for reciprocal-square terms; and gives `trigammaSeries_enclosure_on_interval`, with a finite partial sum at the right endpoint and a telescoping remainder at the left endpoint. It also proves positivity and the elementary bound `(trigammaSeries x)⁻¹ ≤ x²`. The identifier `trigammaSeries` is deliberately a series model: equality with Mathlib's named trigamma function is not formalized. The archived interval leaves, sharper Euler--Maclaurin endpoint enclosures, derivatives of the reciprocal, and the global two-variable inequality `I(a,b)>0` are not formalized by these new lemmas.
- `CurvatureFormalization/RankOneGeometry.lean` now includes a proof that the Lorentzian Gram quadratic form is positive for every nonzero finite-dimensional vector when `A>0`, the explicit left/right rank-one Gram inverse identities, the entrywise `G⁻¹B` formula and diagonal similarity to the symmetric rank-one representative, and the compound-entry identity for the exterior-square gap. The Gauss quotient and sorted-spectrum implication are formalized at an abstract principal-frame level. **Still missing:** the smooth global embedding map and its derivative, identification of its second fundamental form with the displayed matrix, the manifold Gauss equation for the actual Fisher--Rao metric, and a spectral decomposition that identifies the concrete symmetric matrix's top eigenvalues with the abstract `lambda` interface.

### Exact status of the requested milestones

1. **Schur/exterior-square connection:** advanced through an exact entrywise compound expansion and a fully composed finite-sum bound for the separated form, but the full quadratic-form identity and specialization are not closed.
2. **Trigamma/certificates:** advanced through convergence, finite/infinite tail bounds, and a useful series interval enclosure. Not closed: connection to the named trigamma special function, differentiated reciprocal-trigamma inequalities, replay of the archive's actual leaves and analytic tails.
3. **Lorentzian/Gauss/spectral chain:** advanced through Gram positivity/inverse and entrywise shape/exterior identities plus an abstract Gauss quotient theorem. Not closed: actual smooth geometry and concrete spectral theorem linkage.

No Lean compiler is available in the authoring environment, so no new theorem in this v4 increment has been compiler- or kernel-verified here. The hygiene scan and symbolic identities are supporting checks only; they do not turn this partial development into an end-to-end formal proof.

## Build / verification

Run `scripts/build.sh` from this folder. If elan is unavailable, `scripts/install_lean_or_source.sh` first tries elan and then falls back to cloning the Lean source at tag `v4.19.0` and building it with CMake. Both routes need network access. The source-clone command was attempted in the current restricted runtime and failed because `github.com` did not resolve; therefore no `lake build` result is claimed here.

The GitHub Actions workflow at the package root runs `lake update`, retrieves the Mathlib cache, builds all modules, and runs a simple source-hygiene scan when this package is pushed as a repository. The hygiene scan is not a substitute for compilation.


## v5 addition: arbitrary-precision reciprocal-series enclosure (22 October 2026)

`BetaCurvature/TrigammaTailBounds.lean` now proves the forward telescoping identity

`1/z^2 = (1/z - 1/(z+1)) + 1/(z^2*(z+1))` for `z > 0`.

Summing the identity and choosing a cutoff using the Archimedean property yields `1/x < trigammaSeries x`; hence the inverse series model is strictly smaller than `x`. A tail beginning at index one also gives `trigammaSeries x ≤ 1/x^2 + 1/x`, so `x^2/(x+1) ≤ reciprocalTrigammaSeries x`. The reciprocal-cube series satisfies `S₃(x) ≤ 1/x^3 + 1/x^2`.

The new approximation theorem states that for every `x, ε > 0`, a positive truncation length `N` exists with

`P_N(x) ≤ S₂(x) ≤ P_N(x) + ε`,

and another theorem inverts the enclosure to bound the reciprocal series between `1/(P_N+ε)` and `1/P_N`. Thus the series model has a rigorous arbitrary-precision head/tail interface. It is still not identified with a named trigamma object via a derivative or polygamma development, and the actual archived `I(a,b)` leaf covers are not yet terms of `ScalarBoxCertificate` / `SplitCover` with all endpoint fields proved.

## Current blocking obligations (unchanged in substance)

1. Prove the full exterior-square matrix quadratic-form regrouping and instantiate the Schur scalar bound on the concrete compound matrix.
2. Develop derivative and reciprocal-derivative facts for the series; prove the global `I(a,b)>0` and transfer inequalities from those facts; translate and verify the actual archive leaf bounds and regional coverage inside Lean.
3. Define the concrete smooth Lorentzian embedding of the Dirichlet family, prove its metric pullback and second fundamental form from derivatives, formalize the Gauss equation, and connect the actual symmetric shape operator's top eigenvalues to the abstract sorted-spectrum theorem.
4. Run `lake build` under Lean 4.19.0 / Mathlib v4.19.0. No compiler result is available from the authoring runtime, so no kernel-verified claim is made.


## v6 reciprocal-series differentiation (22 October 2026)

`BetaCurvature/SeriesDifferentiation.lean` is imported by the umbrella module `CurvatureFormalization.lean`. It uses `hasDerivAt_tsum_of_isPreconnected` and uniform summable majorants on `(x/2, ∞)` to prove the derivative identities for the explicit series model:

- `hasDerivAt_trigammaSeries_simple`: `S₂' = -2 S₃`;
- `hasDerivAt_reciprocalCubeSeries_simple`: `S₃' = -3 S₄`;
- `hasDerivAt_reciprocalFourthSeries_simple`: `S₄' = -4 S₅`;
- `hasDerivAt_reciprocalTrigammaSeries`: `(1/S₂)' = 2 S₃/S₂²`;
- `hasDerivAt_derivativeSeries_formula`: derivative of `2 S₃/S₂²`, producing `-6 S₄/S₂² + 8 S₃²/S₂³`;
- `hasDerivAt_phiSecondDerivativeSeries_formula`: derivative of the preceding expression, producing `24 S₅/S₂² - 72 S₃S₄/S₂³ + 48 S₃³/S₂⁴`.

`reciprocalFourthTerm_hasDerivAt`, `reciprocalFifthTerm_antitone`, `hasDerivAt_reciprocalFourthSeries`, and the exact constant-through-`tsum` lemmas support this chain. It is specifically a theorem about the reciprocal-power series model defined in `TrigammaTailBounds.lean`; identification with the paper's named special-function notation is still a separate obligation. None of these new theorems has been compiler-checked in this runtime.


## v7: exact archived subdivision coverage in Lean (22 October 2026)

`ArchiveCertificateData.lean` introduces midpoint-indexed interval/box bisection trees with inductive coverage theorems. A generator reconstructs and validates the exact midpoint trees encoded by two archived leaf files, then emits those trees as Lean terms:

- `phiConcavityCompactCover`: all 17,207 interval leaves from `phi_concavity_leaves.txt`, covering `[1/20,10]`, maximum depth 21.
- `auxiliaryIMid100Cover`: all 32,576 rectangular leaves from `ineq1_mid100_leaves.txt`, covering `[1/10,100] × [1/10,100]`, maximum depth 35.

The nine root coverage theorems are kernel-checkable inductive proofs if the module compiles. `audit/generate_archive_cover_trees.py` checks exact rational boundaries, reconstructs bisections and arbitrary rational cuts, checks every stored depth for midpoint trees, and embeds the data-file SHA-256 digests. This does not establish any scalar inequality at the leaves: the analytic enclosures and their connection to stored margins remain to be proved. The data library is separate (`lake build ArchiveCertificateData`) to let the user build/check it independently from the core files.

The Lean compiler is unavailable in the authoring runtime, so this source is not claimed compiler-verified.


## v8: concrete archived cover trees (22 October 2026)

`ArchiveCertificateData.lean` is now generated from nine actual source leaf files and is a separate optional library (`lake build ArchiveCertificateData`). It embeds concrete rational midpoint trees for seven files and exact-rational guillotine-cut trees for the two small-`b` strips. The inductive completeness theorems prove that every real point in each root interval/box is contained in a leaf represented by the Lean tree. The deterministic generator `audit/generate_archive_cover_trees.py` checks all source endpoint/depth data for midpoint trees, reconstructs each split tree by exact rational arithmetic, checks the arbitrary-cut partitions, verifies the stored margin is strictly positive for the corrected `[1/10,100] × [0,1/20]` strip, and records SHA-256 digests of the data files.

The corrected small-`b` tree additionally carries each of its 11 exact rational stored lower margins as a leaf parameter and a Lean positivity proof (`by positivity`). This proves positivity of the rational numbers as stored. It does **not** prove that the interval-arithmetic routines which generated those margins enclose the analytic function correctly; that depends on unformalized reciprocal-trigamma endpoint enclosures and the analytic identity underlying `I(a,b)/b^4`. The other 18-leaf paired strip has its exact coverage tree embedded, but its giant stored margins are not currently imported as Lean numerals. Thus the module closes a genuine regional-coverage obligation, not the global scalar inequality.

Root cover/leaf counts: `phi` 17,207; `J` 77; `mid100` 32,576; `a005` 8,653; `small01` 10,533; `small110` 33; `small10100` 1; `b4` 11; `b4pair` 18. The tree coverage statements and embedded margin proofs are source-level Lean proofs awaiting `lake build`; the generator and Python source validations are not substitutes for elaboration.


## v9: named series model and proof-carrying box bridge

- `BetaCurvature/SeriesModel.lean` names the series-defined reciprocal model and its derivative chain. `fSeriesModel_hasDerivAt`, `phiSeriesModel_hasDerivAt`, and `phiPrimeSeriesModel_hasDerivAt` compose the already-stated termwise differentiation lemmas through the third derivative of `f=1/S₂`. It also proves `f>0`, `f<x`, `f≤x²`, and `φ>0` for positive arguments.
- `CurvatureFormalization/SeriesCertificateBridge.lean` specializes generic scalar-box soundness to the series-defined `f` and `φ`, and exposes the composition of leaf soundness with a certified cover. Each `ScalarBoxCertificate` still needs actual endpoint enclosures proved in Lean; the concrete archive is not yet instantiated with these structures.

These additions advance the special-function interface and certificate composition, but do not establish `I(a,b)>0` globally. No compiler result is available in the authoring environment.

## v10: series-derived scalar leaf soundness (22 October 2026)

`CurvatureFormalization/SeriesCertifiedLeaves.lean` defines lower/upper interval bounds for the series-defined `f` and `φ` and composes them into safe corner bounds for `Δ(a,b)`, `φ(a)`, `f(b)`, and `φ(a+b)-φ(b)`. `SeriesScalarPositivityLeaf` requires rational corner constants and proofs that they bound these derived expressions, plus an exact positive corner margin. Its theorem proves the actual series-model scalar `I(a,b)>0` pointwise over that leaf, even without assuming the gap `φ(a+b)-φ(b)` is nonnegative (the proof uses `max G 0`). `series_model_positive_on_series_cover` composes these leaves with the inductive recursive-cover theorem. This removes all infinite-series endpoint inequalities from the leaf structure itself: endpoint soundness comes from the proved `S₂`,`S₃` truncation/telescope bounds. The archive's actual Euler–Maclaurin margins are not yet instantiated, and the wide elementary tails may not certify the existing compact boxes.

A new `AllLeavesSatisfy_mono` theorem in `SplitCover.lean` maps one leaf predicate to another without changing coverage. The v10 source remains uncompiled; no `lake build` result is available.

## v14 compact `phi'' < 0` certificate replay (22 October 2026)

`BetaCurvature/FifthPowerTailEnclosure.lean` adds the exact reciprocal-fifth-power signed-tail bound. It proves the one-step residual and majorant-gap identities by rational algebra, proves their signs from positive polynomial coefficients, telescopes the residual, and derives the two-sided series enclosure. `BetaCurvature/ConcavityScalarBound.lean` turns the `S₂`–`S₅` signed-tail enclosures into an upper bound for the numerator of `phi''` and shows that a negative endpoint margin forces `phiSecondSeriesModel < 0` on an interval.

`CurvatureFormalization/PhiSecondConcavityAudit.lean`, `PhiSecondConcavityData.lean`, and `PhiSecondConcavityReplay.lean` turn all 17,207 archived compact concavity leaves into exact rational rows, check their exact outward-rounded W margins with `native_decide` in chunks, match their intervals against the archived bisection tree, and compose those statements into `phiSecondSeriesModel_neg_on_compact`, covering `[1/20,10]`. The table generator and independent `Fraction` verifier are in `audit/generate_phi_second_concavity_data.py` and `audit/verify_phi_second_corner_data.py`.

This is a new source-level Lean proof candidate for the compact concavity region, not a compiler-verified claim: the authoring runtime still has no Lean executable. The `native_decide` declarations, cast bridges, row/tree match and root composition must pass a real Lean 4.19.0 / Mathlib 4.19.0 build. Other scalar regions and the concrete differential-geometric bridge remain unfinished.

## v18 continuation — 23 October 2026: finite contraction and vector-level Gauss route

- `CurvatureFormalization/FiniteExteriorSquare.lean` states the contraction over all ordered indices, and isolates its rank-one term as the row-square contraction. The expected factors of two/four are documented for the ordered-pair versus `i<j` convention.
- `CurvatureFormalization/SmoothDirichletThirdVariationV18.lean` extends the explicit graph-path derivative calculations through third variation and proves swap symmetry of mixed variations at the source level.
- `CurvatureFormalization/GaussWeingartenVectorDerivationV18.lean` derives the coordinate Gauss expression from vector-valued frame decompositions and ambient mixed-derivative commutation. The actual decomposition data for the Dirichlet graph have not been constructed from the embedding yet.
- `CurvatureFormalization/ConcreteDirichletGaussBridge.lean` now uses the correct timelike-normal sign: the decomposition coefficient is the negative of the graph's Minkowski normal pairing.
- `CurvatureFormalization/SmallB4ScalarCertificatesV18.lean` proves the exact `I/b^4` normalization and gives a per-leaf soundness rule using analytic component bounds; `ScalarRegionAssemblyV18.lean` combines those regional obligations with the two direct-`I` replay theorems.

The Python exact-rational checks of the ordered contraction (40 cases), exterior form (120 cases), small-`b` identity (500 cases), and coordinate Gauss algebra (250 cases) pass. The archived analytic component bounds have not been populated for all small-coordinate leaves, several tail-region lemmas remain explicit fields, and no Lean/Lake executable is available here. Thus these Lean proof candidates are not kernel-checked, and v18 is not an unconditional formal proof of the full scalar/geometric claim.


## v19 continuation: first-frame coefficients are now concrete

`DirichletGraphFrameDecompositionV18.lean` gives explicit tangent-frame coefficients and the timelike-normal coefficient for any ambient vector, proves the coordinate reconstruction identity, applies it to the graph's mixed second variation, and identifies the normal coefficient with the negative of the concrete second-form entry under `chi'' = -phi/(2 f^(3/2))`. The end-to-end root imports this file. The full derivative-level constructor remains open: the coefficient functions and normal must be differentiated along coordinate paths to fill `GaussWeingartenVectorData.second_frame_decomposition`, `normal_derivative_pairing`, and the symmetry fields from the concrete graph.

## v22 continuation: interval derivative and concrete graph paths

`CurvatureFormalization/PhiPrimeIntervalEnclosureV22.lean` converts the signed
Euler--Maclaurin enclosures for `S₂`, `S₃`, and `S₄` into interval bounds on
`phiPrimeSeriesModel`. Its mean-value theorem bridge bounds the scaled gap
`(phi(a+b)-phi(b))/a` by a uniform interval upper bound on `phi'`.

`CurvatureFormalization/DirichletGraphDefectPathV22.lean` differentiates the
actual scalar graph defect along a coordinate path, and then differentiates the
spatial/time components of the corresponding timelike normal whose denominator
is that same defect path. `CurvatureFormalization/DirichletGraphTangentPathV22.lean`
adds the corresponding actual tangent-frame path derivative and packages the
existing third-variation derivative along coordinate directions.

This continuation remains source-level: no Lean/Lake toolchain is available in
the execution runtime, and the connection-coefficient and second-form path
coefficient derivatives have not yet been assembled into a complete concrete
`GaussWeingartenPathData` instance. The scalar interval bounds likewise do not
automatically instantiate every archived leaf's rational endpoint fields.
