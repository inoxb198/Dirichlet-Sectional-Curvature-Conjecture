# v23 Proof Notes — Concrete Gauss–Weingarten Path Data, Global Concavity, and Full Scalar Replay

## 1. Positive-Domain Third-Variation Specialization and Concrete `GaussWeingartenPathData`

In `lean4/CurvatureFormalization/DirichletGraphGaussWeingartenPathV23.lean`:
- `dirichlet_second_variation_path_spatial_hasDerivAt_of_pos`, `dirichlet_second_variation_path_time_hasDerivAt_of_pos`, and `dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos` specialize the third-variation path derivatives along `line α i t` (`t = 0`) so that `f`, `phi`, and `chiDD` only require `HasDerivAt` at positive arguments (`0 < alpha j` and `0 < ∑ j, alpha j`).
- `dirichletGraphChiDDD f phi phiPrime x` defines the explicit derivative of `chiDD x = -phi x / (2 * (sqrt (f x))^3)`, and `dirichletGraphChiDD_hasDerivAt` (along with `dirichletGraphChiDD_seriesModel_hasDerivAt` for `fSeriesModel`) proves `HasDerivAt` on `{x | 0 < x}` without auxiliary axioms.
- `dirichletGraphSecondFormPath_hasDerivAt` and `dirichletGraphConnectionPath_hasDerivAt` differentiate `dirichletGraphSecondFormPath` and `dirichletGraphConnectionPath` at `t = 0`, establishing the missing fields of `GaussWeingartenPathData`.
- `dirichletGraphGaussWeingartenPathData` and `dirichletGraphGaussWeingartenPathData_seriesModel` instantiate `GaussWeingartenPathData`, and `dirichlet_graph_coordinate_gauss_equation_concrete` / `dirichlet_graph_coordinate_gauss_equation_seriesModel` derive the coordinate Gauss equation for the Dirichlet Lorentzian graph embedding.

## 2. Global Strict Concavity `phiSecondSeriesModel_neg_all` on `(0, ∞)`

In `lean4/CurvatureFormalization/PhiSecondConcavityGlobalV23.lean`:
- On `[10, ∞)`, `phiSecondSeriesModel_neg_large` expands the `P = 2` (`N = 0`) Euler–Maclaurin upper bound for `phiSecondNumerator x` in `y = x - 10 ≥ 0`, yielding a degree-16 polynomial with strictly negative coefficients divided by `(y + 10)^20`.
- On `(0, 1/20]`, `phiSecondSeriesModel_neg_small` applies the 1-step shift identities `S_p(x) = x^{-p} + S_p(1 + x)` (`p = 2, 3, 4, 5`) to cancel the singular terms $24 x^{-9} - 72 x^{-9} + 48 x^{-9} = 0$, proving `x^7 * phiSecondNumerator x < 0`.
- Together with `phiSecondSeriesModel_neg_on_compact` on `[1/20, 10]`, this proves `phiSecondSeriesModel_neg_all : ∀ {x : ℝ}, 0 < x → phiSecondSeriesModel x < 0` and all secant/Taylor consequences (`phiSeriesModel_secant_bounds`, `mul_phiPrimeSeriesModel_le_phiSeriesModel`, `phiSeriesModel_div_self_antitone`, `phiSeriesModel_secant_antitone_left`, `phiSeriesModel_gap_antitone_right`, `fSeriesModel_taylor_lower_bound`, `additiveIncrement_div_a_lower_bound`).

## 3. Exact Replay of the 10,567 Small-`a` Leaves and 29 Small-`b` Leaves

- `lean4/CurvatureFormalization/SmallAScaledEndpointAuditV23.lean`, `SmallAScaledDataV23.lean`, and `SmallAScaledEndpointReplayV23.lean` replay all 10,567 rows of `certificates/v20_leaf_constants/small_a_scaled_leaves.tsv` via `SmallAScaledRecord.Valid` and `smallAScaledLeafOfRecord`, proving `smallA01_all_leaves_certified`, `smallA1To10_all_leaves_certified`, and `smallA10To100_all_leaves_certified`.
- `lean4/CurvatureFormalization/SmallB4EndpointAuditV23.lean` and `SmallB4EndpointReplayV23.lean` prove the 1-step shift identities `b4F_eq_one_shift`, `b4Q_eq_one_shift`, `b4Omega_eq_one_shift`, `b4Omega_add_four_mul_b4Q_pos`, the midpoint MVT nonnegativity `b4V_nonneg`, and the finite `M = 32` telescoping MVT bounds, replaying all 29 rows of `certificates/v20_leaf_constants/small_b4_component_leaves.tsv` to prove `smallB4Low_all_leaves_certified` and `smallB4High_all_leaves_certified`.

## 4. Residual Analytic Regions and Unconditional Global Positivity

In `lean4/CurvatureFormalization/AnalyticTailAndSmallSquareRegionsV23.lean`:
- `auxiliaryI_positive_largeASmallB`, `auxiliaryI_positive_largeAModerateB` (via `jLargeACover_all_valid`), `auxiliaryI_positive_largeB`, and `auxiliaryI_positive_smallSquare` close the four remaining fields of `ArchivedScalarIResidualCertificatesV18`.
- `auxiliaryIOnSeriesModel_positive_all` establishes `0 < auxiliaryIOnSeriesModel a b` for all `a > 0, b > 0`.
