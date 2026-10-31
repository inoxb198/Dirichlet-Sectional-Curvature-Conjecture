import CurvatureFormalization.Algebra
import CurvatureFormalization.TailTransfer
import BetaCurvature.BoundaryIdentity

/-!
# The Beta boundary gap and its scalar transfer

This module formally composes the reduced Beta-curvature equivalence with the
boundary-to-interior tail-transfer lemma. The representation of the geometric
boundary scalar as `reducedGap / delta`, and the analytic inequalities needed
by `tail_transfer_positive`, are explicit inputs supplied by the mathematical
proof/certificate layer.
-/

namespace CurvatureFormalization

/--
A reduced Beta-curvature lower bound implies positivity of its boundary scalar
when that scalar is the reduced gap divided by a positive increment.
-/
theorem beta_curvature_to_boundary_positive
    {delta prod residual boundary : ℝ}
    (hdelta_ne : delta ≠ 0)
    (hdelta_pos : 0 < delta)
    (hbeta : reducedCurvature delta prod residual > -(1 : ℝ) / 2)
    (hboundary : boundary = reducedGap delta prod residual / delta) :
    0 < boundary := by
  have hgap : 0 < reducedGap delta prod residual :=
    (reduced_curvature_gt_neg_half_iff_gap_pos hdelta_ne).mp hbeta
  rw [hboundary]
  exact div_pos hgap hdelta_pos

/--
Composed formal scalar chain: the reduced Beta curvature gap yields positive
boundary scalar; under the explicit transfer estimates, the interior scalar is
positive too. This is the full *scalar transfer* chain, not the remaining
Lorentzian/exterior-square geometric reconstruction.
-/
theorem beta_boundary_gap_transfers_to_interior
    {delta prod residual A0 E Y1 Y2 X T10 T20 T1 T2 : ℝ}
    (hdelta_ne : delta ≠ 0)
    (hdelta_pos : 0 < delta)
    (hbeta : reducedCurvature delta prod residual > -(1 : ℝ) / 2)
    (hboundary : 2 * A0 - X + T10 + T20 =
      reducedGap delta prod residual / delta)
    (hA0 : 0 < A0)
    (hE : 0 ≤ E)
    (hY1 : 0 ≤ Y1)
    (hY2 : 0 ≤ Y2)
    (hT10_nonneg : 0 ≤ T10)
    (hT20_nonneg : 0 ≤ T20)
    (hT10_le : T10 ≤ A0)
    (hT20_le : T20 ≤ A0)
    (hY1_bound : A0 * Y1 ≤ E ^ 2)
    (hY2_bound : A0 * Y2 ≤ E ^ 2)
    (hT1 : T10 * A0 / (A0 + E + Y1) ≤ T1)
    (hT2 : T20 * A0 / (A0 + E + Y2) ≤ T2) :
    0 < 2 * (A0 + E) - X + T1 + T2 := by
  have hL0 : 0 < 2 * A0 - X + T10 + T20 := by
    have hgap : 0 < reducedGap delta prod residual :=
      (reduced_curvature_gt_neg_half_iff_gap_pos hdelta_ne).mp hbeta
    rw [hboundary]
    exact div_pos hgap hdelta_pos
  exact tail_transfer_positive hA0 hE hY1 hY2
    hT10_nonneg hT20_nonneg hT10_le hT20_le
    hY1_bound hY2_bound hT1 hT2 hL0


/--
Full scalar transfer from the actual Beta boundary formula to an interior
Dirichlet scalar. The exact boundary identity is proved in
`BetaCurvature.BoundaryIdentity`; only the analytic tail estimates are
hypotheses here. Thus this theorem does not silently assume the equality
between the Beta curvature gap and the boundary scalar.
-/
theorem beta_assumption_transfers_actual_boundary_to_interior
    {δ da db fa fb fu du A0 E Y1 Y2 X T10 T20 T1 T2 : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδpos : 0 < δ)
    (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0)
    (hA0eq : A0 = δ)
    (hXeq : X = da * db)
    (hT10eq : T10 = BetaCurvature.boundaryT₁ δ da fb du db)
    (hT20eq : T20 = BetaCurvature.boundaryT₂ δ db fa du da)
    (hBeta : BetaCurvature.reducedCurvature δ (da * db)
      (du * (fu / du - fa / da - fb / db)) > -(1 : ℝ) / 2)
    (hE : 0 ≤ E)
    (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2)
    (hT10_nonneg : 0 ≤ T10) (hT20_nonneg : 0 ≤ T20)
    (hT10_le : T10 ≤ A0) (hT20_le : T20 ≤ A0)
    (hY1_bound : A0 * Y1 ≤ E ^ 2)
    (hY2_bound : A0 * Y2 ≤ E ^ 2)
    (hT1 : T10 * A0 / (A0 + E + Y1) ≤ T1)
    (hT2 : T20 * A0 / (A0 + E + Y2) ≤ T2) :
    0 < 2 * (A0 + E) - X + T1 + T2 := by
  have hA0pos : 0 < A0 := by rw [hA0eq]; exact hδpos
  have hBetaBoundary : 0 < BetaCurvature.boundaryScalar δ da db fa fb du :=
    (BetaCurvature.beta_reduced_curvature_iff_boundary_positive
      hδ hδpos hda hdb hdu).mp hBeta
  have hL0eq :
      2 * A0 - X + T10 + T20 =
        BetaCurvature.boundaryScalar δ da db fa fb du := by
    rw [hA0eq, hXeq, hT10eq, hT20eq]
    rfl
  have hL0pos : 0 < 2 * A0 - X + T10 + T20 := by
    rw [hL0eq]
    exact hBetaBoundary
  exact tail_transfer_positive hA0pos hE hY1 hY2
    hT10_nonneg hT20_nonneg hT10_le hT20_le
    hY1_bound hY2_bound hT1 hT2 hL0pos

/--
A stronger conditional transfer theorem that derives the two term-comparison
hypotheses from monotonicity of the increment numerator. In contrast with
`beta_assumption_transfers_actual_boundary_to_interior`, this theorem does not
take `T10*A0/(A0+E+Y1) ≤ T1` and its second-coordinate analogue as premises:
it proves them from the simplified formulas for `T1,T2`, `du ≤ ds`, and
nonnegative numerator coefficients.

The remaining assumptions `T10 ≤ A0`, `T20 ≤ A0`, and `A0*Yi ≤ E²` are the
separate scalar estimates supplied by the reciprocal-trigamma analysis.
-/
theorem beta_assumption_transfers_actual_boundary_to_interior_of_monotone_tails
    {δ da db fa fb fu du ds A0 E Y1 Y2 X T10 T20 T1 T2 : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδpos : 0 < δ)
    (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0)
    (hA0eq : A0 = δ)
    (hXeq : X = da * db)
    (hT10eq : T10 = BetaCurvature.boundaryT₁ δ da fb du db)
    (hT20eq : T20 = BetaCurvature.boundaryT₂ δ db fa du da)
    (hBeta : BetaCurvature.reducedCurvature δ (da * db)
      (du * (fu / du - fa / da - fb / db)) > -(1 : ℝ) / 2)
    (hE : 0 ≤ E)
    (hY1 : 0 ≤ Y1) (hY2 : 0 ≤ Y2)
    (hcoeff1 : 0 ≤ da * fb) (hcoeff2 : 0 ≤ db * fa)
    (hdbdu : db ≤ du) (hdadu : da ≤ du) (hduDs : du ≤ ds)
    (hT10_le : T10 ≤ A0) (hT20_le : T20 ≤ A0)
    (hY1_bound : A0 * Y1 ≤ E ^ 2)
    (hY2_bound : A0 * Y2 ≤ E ^ 2)
    (hT1eq : T1 = da * fb * (ds - db) / (A0 + E + Y1))
    (hT2eq : T2 = db * fa * (ds - da) / (A0 + E + Y2)) :
    0 < 2 * (A0 + E) - X + T1 + T2 := by
  have hA0pos : 0 < A0 := by rw [hA0eq]; exact hδpos
  have hT10lin : T10 = da * fb * (du - db) / A0 := by
    calc
      T10 = BetaCurvature.boundaryT₁ δ da fb du db := hT10eq
      _ = da * fb * (du - db) / δ := rfl
      _ = da * fb * (du - db) / A0 := by rw [← hA0eq]
  have hT20lin : T20 = db * fa * (du - da) / A0 := by
    calc
      T20 = BetaCurvature.boundaryT₂ δ db fa du da := hT20eq
      _ = db * fa * (du - da) / δ := rfl
      _ = db * fa * (du - da) / A0 := by rw [← hA0eq]
  have hT10nonneg : 0 ≤ T10 := by
    rw [hT10lin]
    apply div_nonneg
    · exact mul_nonneg hcoeff1 (sub_nonneg.mpr hdbdu)
    · exact le_of_lt hA0pos
  have hT20nonneg : 0 ≤ T20 := by
    rw [hT20lin]
    apply div_nonneg
    · exact mul_nonneg hcoeff2 (sub_nonneg.mpr hdadu)
    · exact le_of_lt hA0pos
  have hT1lower : T10 * A0 / (A0 + E + Y1) ≤ T1 :=
    transfer_term_lower_bound_of_monotone_numerator
      (A0 := A0) (E := E) (Y := Y1) (A := A0 + E)
      (coeff := da * fb) (du := du) (ds := ds) (db := db)
      (T0 := T10) (T := T1)
      hA0pos hE hY1 rfl hcoeff1 hduDs hT10lin hT1eq
  have hT2lower : T20 * A0 / (A0 + E + Y2) ≤ T2 :=
    transfer_term_lower_bound_of_monotone_numerator
      (A0 := A0) (E := E) (Y := Y2) (A := A0 + E)
      (coeff := db * fa) (du := du) (ds := ds) (db := da)
      (T0 := T20) (T := T2)
      hA0pos hE hY2 rfl hcoeff2 hduDs hT20lin hT2eq
  have hBetaBoundary : 0 < BetaCurvature.boundaryScalar δ da db fa fb du :=
    (BetaCurvature.beta_reduced_curvature_iff_boundary_positive
      hδ hδpos hda hdb hdu).mp hBeta
  have hL0eq :
      2 * A0 - X + T10 + T20 =
        BetaCurvature.boundaryScalar δ da db fa fb du := by
    rw [hA0eq, hXeq, hT10eq, hT20eq]
    rfl
  have hL0pos : 0 < 2 * A0 - X + T10 + T20 := by
    rw [hL0eq]
    exact hBetaBoundary
  exact tail_transfer_positive hA0pos hE hY1 hY2
    hT10nonneg hT20nonneg hT10_le hT20_le
    hY1_bound hY2_bound hT1lower hT2lower hL0pos

end CurvatureFormalization
