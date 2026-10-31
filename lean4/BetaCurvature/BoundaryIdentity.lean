import BetaCurvature.Core

/-!
# Exact algebra at the Beta boundary

This module formalizes the rational-function identities connecting the
boundary expression in the Dirichlet reduction to the reduced Beta curvature
gap. It is algebra only: the identifications of `f`, `phi`, and `r` with
reciprocal-trigamma functions, and the geometric Gauss equation, remain separate
analytic/geometric inputs.
-/

namespace BetaCurvature

/-- First correction term in the two-coordinate boundary expression. -/
noncomputable def boundaryT₁ (δ da fb du db : ℝ) : ℝ :=
  da * fb * (du - db) / δ

/-- Second correction term in the two-coordinate boundary expression. -/
noncomputable def boundaryT₂ (δ db fa du da : ℝ) : ℝ :=
  db * fa * (du - da) / δ

/-- The boundary scalar `L₀ = 2 Δ - det C` in expanded form. -/
noncomputable def boundaryScalar (δ da db fa fb du : ℝ) : ℝ :=
  2 * δ - da * db + boundaryT₁ δ da fb du db + boundaryT₂ δ db fa du da

/-- Two-dimensional determinant after the rank-one correction. -/
noncomputable def betaDeterminant (δ da db fa fb du : ℝ) : ℝ :=
  da * db -
    (da * fb * (du - db) + db * fa * (du - da)) / δ

/-- Numerator of the reduced curvature gap. -/
noncomputable def betaGapNumerator (δ da db fa fb fu du : ℝ) : ℝ :=
  2 * δ ^ 2 - da * db * du * (fu / du - fa / da - fb / db)

/-- Exact determinant identity; no inequalities or approximations are used. -/
theorem beta_determinant_eq_r_ratio
    {δ da db fa fb fu du : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδne : δ ≠ 0) (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0) :
    betaDeterminant δ da db fa fb du =
      da * db * du * (fu / du - fa / da - fb / db) / δ := by
  have hδexpr : fu - fa - fb ≠ 0 := by
    intro hz
    apply hδne
    calc
      δ = fu - fa - fb := hδ
      _ = 0 := hz
  unfold betaDeterminant
  rw [hδ]
  field_simp [hδexpr, hda, hdb, hdu]
  <;> ring

/-- The determinant form and the expanded boundary form are exactly related. -/
theorem beta_boundary_scalar_eq_two_delta_sub_det
    {δ da db fa fb du : ℝ} (hδne : δ ≠ 0) :
    boundaryScalar δ da db fa fb du =
      2 * δ - betaDeterminant δ da db fa fb du := by
  unfold boundaryScalar boundaryT₁ boundaryT₂ betaDeterminant
  field_simp [hδne]
  <;> ring

/-- The boundary scalar is exactly the reduced Beta gap divided by `Δ`. -/
theorem beta_boundary_scalar_eq_gap_div
    {δ da db fa fb fu du : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδne : δ ≠ 0) (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0) :
    boundaryScalar δ da db fa fb du =
      betaGapNumerator δ da db fa fb fu du / δ := by
  have hdet := beta_determinant_eq_r_ratio hδ hδne hda hdb hdu
  calc
    boundaryScalar δ da db fa fb du =
        2 * δ - betaDeterminant δ da db fa fb du :=
      beta_boundary_scalar_eq_two_delta_sub_det hδne
    _ = betaGapNumerator δ da db fa fb fu du / δ := by
      unfold betaGapNumerator
      rw [hdet]
      field_simp [hδne, hda, hdb, hdu]
      <;> ring

/--
The reduced Beta gap numerator is `Δ` times the boundary scalar. This is the
identity used to match the two-dimensional determinant criterion with the
boundary expression in the conditional Dirichlet extension.
-/
theorem beta_curvature_gap_matches_boundary
    {δ da db fa fb fu du : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδne : δ ≠ 0) (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0) :
    2 * δ ^ 2 - da * db * (du * (fu / du - fa / da - fb / db)) =
      δ * boundaryScalar δ da db fa fb du := by
  have h := beta_boundary_scalar_eq_gap_div hδ hδne hda hdb hdu
  calc
    2 * δ ^ 2 - da * db * (du * (fu / du - fa / da - fb / db)) =
        betaGapNumerator δ da db fa fb fu du := by
          unfold betaGapNumerator
          ring
    _ = δ * boundaryScalar δ da db fa fb du := by
      rw [h]
      field_simp [hδne]
      <;> ring

/--
Under `Δ > 0`, the reduced Beta curvature bound is equivalent to positivity
of the actual boundary scalar, provided the displayed determinant identity
holds. This closes the algebraic boundary step without postulating a separate
identity for `L₀`.
-/
theorem beta_reduced_curvature_iff_boundary_positive
    {δ da db fa fb fu du : ℝ}
    (hδ : δ = fu - fa - fb)
    (hδpos : 0 < δ)
    (hda : da ≠ 0) (hdb : db ≠ 0) (hdu : du ≠ 0) :
    reducedCurvature δ (da * db) (du * (fu / du - fa / da - fb / db)) > -(1 : ℝ) / 2 ↔
      0 < boundaryScalar δ da db fa fb du := by
  have hKiff := reducedCurvature_gt_negHalf_iff_gap_pos
    (delta := δ) (prod := da * db)
    (residual := du * (fu / du - fa / da - fb / db)) (ne_of_gt hδpos)
  have hgap := beta_curvature_gap_matches_boundary hδ (ne_of_gt hδpos) hda hdb hdu
  constructor
  · intro hK
    have hg : 0 < gap δ (da * db) (du * (fu / du - fa / da - fb / db)) := hKiff.mp hK
    unfold gap at hg
    rw [hgap] at hg
    have hdiv : 0 < (δ * boundaryScalar δ da db fa fb du) / δ := div_pos hg hδpos
    have heq : (δ * boundaryScalar δ da db fa fb du) / δ =
        boundaryScalar δ da db fa fb du := by
      field_simp [ne_of_gt hδpos]
    rw [heq] at hdiv
    exact hdiv
  · intro hL
    have hg : 0 < δ * boundaryScalar δ da db fa fb du := mul_pos hδpos hL
    rw [← hgap] at hg
    have hgapPos : 0 < gap δ (da * db) (du * (fu / du - fa / da - fb / db)) := by
      unfold gap
      exact hg
    exact hKiff.mpr hgapPos

end BetaCurvature
