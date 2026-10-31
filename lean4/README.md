# Lean 4 formalization map

Pinned toolchain: `leanprover/lean4:v4.19.0`; mathlib version pinned in `lakefile.lean` to v4.19.0.

## New `CurvatureFormalization` modules

- `Algebra.lean`
  - defines the reduced scalar gap and reduced curvature expression;
  - proves `reduced_curvature_gt_neg_half_iff_gap_pos`;
  - proves the elementary top-two eigenvalue product criterion;
  - proves the monotone-corner lower-bound rule and its rectangle-positivity corollary.
- `Spectral.lean`
  - proves the large-overlap scalar case `A ≥ 1/2` from the explicit premise `μ₁ μ₂ ≤ d₁ d₂ < 1`;
  - leaves the actual matrix spectral-domination proof as an explicit, documented gap.
- `TailTransfer.lean`
  - proves a single loss estimate `T₀ - T ≤ E` from the explicit inequalities `0 ≤ T₀ ≤ A`, `A*Y ≤ E²`, and `T ≥ T₀*A/(A+E+Y)`;
  - sums two such estimates to prove `L ≥ L₀`;
  - proves that positivity of the boundary scalar implies positivity of the interior scalar under those hypotheses;
  - proves a denominator-clearing bridge `A₀ * X ≤ E² * D → A₀ * (X/D) ≤ E²` for `D>0`.
  - proves the exact denominator simplification for a Schur tail term and derives the normalized tail-term lower bound from a nonnegative coefficient and monotonicity `du ≤ ds`.
- `GlobalAssembly.lean`
  - proves an abstract case-split assembly theorem for regional positivity assumptions. It does not calculate any special-function interval bound itself.

- `SchurScalar.lean`
  - proves a weighted scalar lower bound `d*u^2/(A+d*q) ≤ m + d/A*(u+p)^2` from `p^2 ≤ q*m`, by an exact sum-of-squares identity;
  - proves sharpness by an equality construction;
  - proves the weighted finite-sum Cauchy–Schwarz inequality and a finite-sum version of the Schur bound. The theorem still needs to be instantiated in the concrete exterior-square geometric derivation.
- `SplitCover.lean`
  - defines a recursive split tree over rational boxes;
  - proves every point in a parent belongs to at least one child at each split, and hence any pointwise-certified set of leaves certifies the root box;
  - is only generic infrastructure: the archived adaptive certificate leaves have not yet been translated to a `SplitCover` term, and their analytic interval bounds are not checked by this module.
- `BetaCurvature/IncrementLemmas.lean`
  - formalizes the exact additive-increment splitting identity and the order-theoretic deduction of the three-coordinate lower bound from a two-coordinate bound and monotonicity hypotheses.

- `Boundary.lean` now composes the actual Beta boundary identity with the explicit tail-transfer assumptions, rather than treating the boundary identity as free data.

## Retained prior Beta modules

`BetaCurvature/Core.lean`, `RationalIdentities.lean`, and `GlobalAssembly.lean` preserve the submitted proof core: reduced curvature-gap equivalence, exact rational polynomial identities, a rational margin, and a regional assembly lemma.

## What is *not* yet formalized

The exact boundary identity is now algebraically formalized in `BetaCurvature/BoundaryIdentity.lean`; this is not the same as formalizing the special functions or proving the geometric identification. The project does not yet define `f=1/ψ₁`, `φ=f'`, or `r=f/φ` in Lean and prove all their analytic facts; it does not formalize the Hurwitz-zeta/Euler–Maclaurin remainder argument, replay every leaf of the certificate archive in Lean, nor derive the Lorentzian embedding and Gauss-equation representation of the actual Dirichlet Fisher–Rao manifold. The inputs to the tail-transfer theorem are explicit assumptions rather than concealed axioms. This boundary is intentional.

## Verification warning

`lean` and `lake` were not present in the authoring environment, so no `lake build` result is claimed. The source has been reviewed for the absence of `sorry`, `admit`, and custom `axiom` declarations, but a recipient should run the build and resolve any version-specific elaboration issues before citing the files as compilation-tested.


## v4 additions (22 October 2026)

`BetaCurvature/TrigammaTailBounds.lean` now proves infinite-tail bounds from the finite telescoping bounds and packages a finite-head/tail interval enclosure for the positive-argument reciprocal-square-series model. It also proves monotonicity in the argument and the elementary reciprocal bound `fSeries(x) ≤ x²` (where `fSeries` is the inverse of the series model declared in that module). This series has **not** yet been formally identified with Mathlib's named trigamma special function.

`CurvatureFormalization/RankOneGeometry.lean` adds Gram quadratic positivity and exact compound-gap entry formulas. `ExteriorSquareSchur.lean` composes the generic Schur bound with the aggregate corner scalar. The remaining gaps are the full exterior-square quadratic regrouping, formal special-function differentiation and actual interval-leaf enclosures, plus the smooth embedding and Gauss-equation connection. These are substantive outstanding theorems; this project must not be described as an end-to-end formalization yet.


## v5 series precision addition

`BetaCurvature/TrigammaTailBounds.lean` now proves the exact forward telescoping formula and resulting bounds `1/x < S₂(x) ≤ 1/x²+1/x`, `x²/(x+1) ≤ 1/S₂(x) < x`, and `S₃(x) ≤ 1/x³+1/x²`. It also proves that for any `ε>0`, some positive truncation `N` yields `P_N(x)≤S₂(x)≤P_N(x)+ε`, with the corresponding inverse-series enclosure. These are series-model theorems only. Derivatives, the two-variable positivity certificate, the actual interval leaves, and geometric curvature link remain unfinished.


## v6 reciprocal-series differentiation addition

`BetaCurvature/SeriesDifferentiation.lean` uses Mathlib's termwise differentiation theorem with uniform summable bounds on `(x/2, ∞)` to derive the series-model identities `S₂' = -2 S₃`, `S₃' = -3 S₄`, and `S₄' = -4 S₅`. It composes them with the reciprocal rule to derive the expressions

- `(1/S₂)' = 2 S₃/S₂²`;
- `(1/S₂)'' = -6 S₄/S₂² + 8 S₃²/S₂³`;
- `(1/S₂)''' = 24 S₅/S₂² - 72 S₃S₄/S₂³ + 48 S₃³/S₂⁴`.

These statements concern the explicit series model in `TrigammaTailBounds.lean`, not an external Mathlib trigamma API. The project has not been compiled by Lean in the authoring runtime; treat these source proofs as awaiting elaboration. The main remaining obligations are actual archived leaf replay, global auxiliary scalar inequalities and tail-transfer estimates, plus the concrete smooth embedding and Gauss-equation bridge.


## v8: concrete archive cover proof terms

A separate library, `ArchiveCertificateData`, embeds nine selected archived regional subdivisions. Seven are exact midpoint-bisection trees; two small-`b` strips use exact rational guillotine cuts. The generated inductive completeness theorems prove root coverage for each represented region. The 11-leaf corrected small-`b` tree also stores the exact rational lower-margin value at every leaf and carries a proof that each stored rational is positive. The generator `audit/generate_archive_cover_trees.py` exact-checks source endpoints, tree splits/depths, and hashes. Build it separately with `lake build ArchiveCertificateData`; the main library does not import these millions of characters of certificate terms by default.

This formalizes the combinatorial coverage of the listed regions and positivity of the 11 stored rationals. It does not prove the analytic soundness of the leaf bounds (the connection between the stored margin and the reciprocal-trigamma expression), and it does not prove the corresponding positive margins for the enormous-rational 18-leaf paired strip inside Lean. The source has not been compiled in the authoring environment, so all these Lean theorems remain awaiting `lake build`.


## v9 named series model and certificate interface (22 October 2026)

`BetaCurvature/SeriesModel.lean` introduces named functions `fSeriesModel`, `phiSeriesModel`, `phiPrimeSeriesModel`, and `phiSecondSeriesModel`, corresponding respectively to the reciprocal-square series and its first three derivatives. It composes the termwise differentiation and reciprocal-rule results from `SeriesDifferentiation.lean` into one derivative-chain theorem, and proves positivity and the elementary `f(x)<x` / `f(x)≤x²` bounds for the reciprocal model, plus positivity of the first-derivative model. The notation is deliberately series-defined; the source does not claim a relation to any separately imported Mathlib trigamma API.

`CurvatureFormalization/SeriesCertificateBridge.lean` connects the series-defined `f` and `φ` to the generic `ScalarBoxCertificate` theorem. It states that an actual leaf with its endpoint inequalities proved in Lean implies positivity of the manuscript's scalar expression on that box, and composes this with the generic recursive-cover theorem. This makes the missing analytic leaf obligations explicit as fields rather than hiding them in an axiom. It does not populate the archived leaves with the needed analytic proofs.

The v9 source-hygiene scan covered 23 Lean source files and found no `sorry`, `admit`, or custom `axiom` tokens. As before, the authoring container has no `lean`/`lake` executable and cannot resolve GitHub, so the source has not been elaborated. `lake build` and the actual leaf-enclosure proofs remain necessary before this work can be called kernel-verified.

## v10: series-derived scalar leaf proof

`CurvatureFormalization/SeriesCertifiedLeaves.lean` now turns the proven reciprocal-square/cube series enclosures into bounds for the additive increment and the factors in `I(a,b)`. A `SeriesScalarPositivityLeaf` is accepted only with exact comparisons for rational corner constants and a positive rational corner margin; its theorem derives `I(a,b)>0` over the entire rational box for the actual series-defined model. The proof uses `max(G,0)` so it does not hide a monotonicity assumption on the derivative gap. `series_model_positive_on_series_cover` composes the proof-carrying leaves with the recursive cover theorem. Existing archived leaves have not yet been instantiated with this structure, and the v10 additions have not been compiled by Lean.

## v14: compact concavity source replay

The root `CurvatureFormalization.lean` now imports `PhiSecondConcavityReplay.lean`. This module introduces a proof candidate `phiSecondSeriesModel_neg_on_compact` for strict negativity of the series-model `phi''` on `[1/20,10]`. Its 17,207 rational endpoint rows derive from `phi_second_concavity_corner_data.tsv` and are checked with chunked `native_decide`; their intervals are compared with the encoded `phiConcavityCompactCover` leaves. The result composes the exact tail bounds through `ConcavityScalarBound.lean`.

Reproduce the data and independent audit from the package root:

```bash
python audit/generate_phi_second_corner_data.py
python audit/verify_phi_second_corner_data.py
python audit/verify_fifth_em_identities.py
python audit/generate_lean_phi_second_concavity_data.py
python audit/generate_lean_phi_second_concavity_replay.py
python lean4/scripts/check_lean_hygiene.py
```

Then from `lean4/`, run `lake build CurvatureFormalization.PhiSecondConcavityReplay`. The authorship runtime cannot run Lean, so this module has not yet been compiler-checked. The compact concavity result should not be described as kernel-verified until that build succeeds.

## v22 continuation: derivative interval and concrete graph paths

The v22 sources add interval lower/upper bounds on `phiPrimeSeriesModel` from
the signed reciprocal-power series enclosures, then use the mean-value theorem
to bound a scaled finite difference of `phiSeriesModel`. The graph geometry
sources now differentiate the actual scalar graph-defect path, the resulting
spatial/time components of the timelike normal, and the actual tangent-frame
path. The first-frame-derivative path is also connected to the generic third
variation calculation. These additions are still uncompiled source candidates:
the runtime has no Lean/Lake toolchain, archived scalar endpoint rows have not
all been converted into pointwise Lean proof terms, and concrete connection and
second-form coefficient-path derivatives remain to instantiate the complete
Gauss--Weingarten path-data record.
