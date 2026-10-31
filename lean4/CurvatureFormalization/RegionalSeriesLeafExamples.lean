import CurvatureFormalization.SeriesCertifiedLeaves

/-!
# A concrete replay of one archived direct-I leaf

This file instantiates the proof-carrying series leaf structure at the first
box in the archived `[1/10,100]^2` direct-I cover.  The corner values are
outward rounded to multiples of `10⁻¹⁸` from the included exact-fraction
verifier.  Every comparison against the Lean series enclosures is left to
`norm_num`, which expands the finite partial sums and checks rational
arithmetic in the kernel.  This is a representative leaf, not the whole
32,576-leaf regional certificate.
-/

namespace CurvatureFormalization

open BetaCurvature

/-- First rational rectangle of the archived compact direct-I cover. -/
def mid100RepresentativeBox : RationalBox where
  xLo := 1 / 10
  xHi := 263143 / 2621440
  yLo := 1 / 10
  yHi := 132071 / 1310720

theorem mid100RepresentativeBox_x_order :
    mid100RepresentativeBox.xLo ≤ mid100RepresentativeBox.xHi := by
  norm_num [mid100RepresentativeBox]

theorem mid100RepresentativeBox_y_order :
    mid100RepresentativeBox.yLo ≤ mid100RepresentativeBox.yHi := by
  norm_num [mid100RepresentativeBox]

/-- A fully proof-carrying certificate for a real archived rational box. -/
def mid100RepresentativeLeaf :
    SeriesScalarPositivityLeaf mid100RepresentativeBox where
  N₂ := 20
  N₃ := 20
  N₂_pos := by norm_num
  N₃_pos := by norm_num
  x_order := mid100RepresentativeBox_x_order
  y_order := mid100RepresentativeBox_y_order
  x_lo_pos := by norm_num [mid100RepresentativeBox]
  y_lo_pos := by norm_num [mid100RepresentativeBox]
  deltaLower := 9176322676742353 / 500000000000000000
  phiUpper := 195272672711496013 / 1000000000000000000
  fUpper := 2001505519766153 / 200000000000000000
  gapUpper := 171662838226991547 / 1000000000000000000
  deltaLower_pos := by norm_num
  phiUpper_nonneg := by norm_num
  fUpper_nonneg := by norm_num
  corner_margin_pos := by norm_num
  delta_corner_bound := by
    norm_num [seriesBoxDeltaLower, seriesFLower, seriesFUpper,
      squareSeriesEMUpperAt, squareSeriesEMLowerAt, squareSeriesPartial,
      reciprocalSquareTerm, squareEMMain, squareEMBound,
      mid100RepresentativeBox]
  phi_corner_bound := by
    norm_num [seriesBoxPhiUpper, seriesPhiUpper, cubeSeriesEMUpperAt,
      squareSeriesEMLowerAt, cubeSeriesPartial, reciprocalCubeTerm,
      cubeEMMain, cubeEMBound, squareSeriesPartial, reciprocalSquareTerm,
      squareEMMain, squareEMBound, mid100RepresentativeBox]
  f_corner_bound := by
    norm_num [seriesBoxFUpper, seriesFUpper, squareSeriesEMLowerAt,
      squareSeriesPartial, reciprocalSquareTerm, squareEMMain,
      mid100RepresentativeBox]
  gap_corner_bound := by
    norm_num [seriesBoxGapUpper, seriesPhiUpper, seriesPhiLower,
      cubeSeriesEMUpperAt, cubeSeriesEMLowerAt, cubeSeriesPartial,
      reciprocalCubeTerm, cubeEMMain, cubeEMBound,
      squareSeriesEMLowerAt, squareSeriesPartial, reciprocalSquareTerm,
      squareEMMain, squareEMBound, mid100RepresentativeBox]

theorem mid100RepresentativeLeaf_proves_I_positive :
    ∀ a b : ℝ, InRationalBox mid100RepresentativeBox a b →
      0 < auxiliaryIOnSeriesModel a b :=
  mid100RepresentativeLeaf.positive

end CurvatureFormalization
