import CurvatureFormalization.DirectIScalarEndpointAudit

/-!
# A concrete replay of one archived direct-I leaf

This file instantiates the proof-carrying series leaf structure at the first
box in the archived `[1/10,100]^2` direct-I cover.  The corner values are
outward rounded to multiples of `10⁻¹⁸` from the included exact-fraction
verifier.  Every comparison against the Lean series enclosures is checked by
exact rational evaluation via `cast_qSeriesBox*` and `native_decide`.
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
noncomputable def mid100RepresentativeLeaf :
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
    rw [← cast_qSeriesBoxDeltaLower]
    exact_mod_cast (by native_decide :
      (9176322676742353 / 500000000000000000 : ℚ) ≤
        qSeriesBoxDeltaLower mid100RepresentativeBox)
  phi_corner_bound := by
    rw [← cast_qSeriesBoxPhiUpper]
    exact_mod_cast (by native_decide :
      qSeriesBoxPhiUpper mid100RepresentativeBox ≤
        (195272672711496013 / 1000000000000000000 : ℚ))
  f_corner_bound := by
    rw [← cast_qSeriesBoxFUpper]
    exact_mod_cast (by native_decide :
      qSeriesBoxFUpper mid100RepresentativeBox ≤
        (2001505519766153 / 200000000000000000 : ℚ))
  gap_corner_bound := by
    rw [← cast_qSeriesBoxGapUpper]
    exact_mod_cast (by native_decide :
      qSeriesBoxGapUpper mid100RepresentativeBox ≤
        (171662838226991547 / 1000000000000000000 : ℚ))

theorem mid100RepresentativeLeaf_proves_I_positive :
    ∀ a b : ℝ, InRationalBox mid100RepresentativeBox a b →
      0 < auxiliaryIOnSeriesModel a b :=
  mid100RepresentativeLeaf.positive

end CurvatureFormalization
