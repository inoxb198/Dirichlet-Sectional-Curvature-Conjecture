import Mathlib

/-!
# Algebraic curvature reductions

This file contains only algebraic implications over `ℝ`.  It does not define
trigamma functions or claim to prove the analytic estimates used by the
computer-assisted parts of the papers.
-/

namespace CurvatureFormalization

/-- Scalar gap corresponding to the reduced curvature formula. -/
def reducedGap (delta prod residual : ℝ) : ℝ :=
  2 * delta ^ 2 - prod * residual

/-- Curvature in reduced scalar coordinates. -/
noncomputable def reducedCurvature (delta prod residual : ℝ) : ℝ :=
  -(prod * residual) / (4 * delta ^ 2)

/-- The reduced curvature bound is equivalent to positivity of its gap. -/
theorem reduced_curvature_gt_neg_half_iff_gap_pos
    {delta prod residual : ℝ} (hdelta : delta ≠ 0) :
    reducedCurvature delta prod residual > -(1 : ℝ) / 2 ↔
      0 < reducedGap delta prod residual := by
  unfold reducedCurvature reducedGap
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_ne_zero hdelta
  have hden : 0 < (4 : ℝ) * delta ^ 2 := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Algebraic spectral criterion used after the Gauss equation. -/
theorem curvature_gt_neg_half_of_eigenvalue_product
    {A mu1 mu2 : ℝ} (hA : 0 < A)
    (hproduct : mu1 * mu2 < 2 * A) :
    -(mu1 * mu2) / (4 * A) > -(1 : ℝ) / 2 := by
  have hden : 0 < (4 : ℝ) * A := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden]
  nlinarith

/-- Coordinatewise monotonicity, abstracting the corner bounds in the interval checker. -/
def Monotone2 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a₀ a₁ b₀ b₁ : ℝ,
    a₀ ≤ a₁ → b₀ ≤ b₁ → F a₀ b₀ ≤ F a₁ b₁

/-- A nonnegative product is monotone when both nonnegative factors are bounded above. -/
theorem mul_le_mul_nonneg_both
    {x x' y y' : ℝ}
    (hxx' : x ≤ x') (hyy' : y ≤ y')
    (hy : 0 ≤ y) (hx' : 0 ≤ x') :
    x * y ≤ x' * y' := by
  calc
    x * y ≤ x' * y := mul_le_mul_of_nonneg_right hxx' hy
    _ ≤ x' * y' := mul_le_mul_of_nonneg_left hyy' hx'

/--
Corner principle for a gap `2 D^2 - P H`.  If `D` is lower-bounded at the
lower-left corner, while the nonnegative factors `P,H` are upper-bounded at
the upper-right corner, positivity of that rational corner bound implies
positivity throughout the box.
-/
theorem gap_ge_corner
    {delta delta₀ prod prod₀ residual residual₀ : ℝ}
    (hdelta₀ : 0 < delta₀)
    (hdelta : delta₀ ≤ delta)
    (hprod : prod ≤ prod₀)
    (hresidual : residual ≤ residual₀)
    (_hprod_nonneg : 0 ≤ prod)
    (hresidual_nonneg : 0 ≤ residual)
    (hprod₀_nonneg : 0 ≤ prod₀)
    (_hresidual₀_nonneg : 0 ≤ residual₀) :
    reducedGap delta₀ prod₀ residual₀ ≤ reducedGap delta prod residual := by
  have hdelta_sq : delta₀ ^ 2 ≤ delta ^ 2 := by
    have hmul : 0 ≤ (delta - delta₀) * (delta + delta₀) :=
      mul_nonneg (sub_nonneg.mpr hdelta) (by linarith)
    nlinarith [hmul]
  have hprod_residual : prod * residual ≤ prod₀ * residual₀ :=
    mul_le_mul_nonneg_both hprod hresidual hresidual_nonneg hprod₀_nonneg
  unfold reducedGap
  nlinarith [hdelta_sq, hprod_residual]

/-- Fully abstract interval-box positivity from coordinatewise monotonicity. -/
theorem positive_gap_on_box
    {D P H : ℝ → ℝ → ℝ}
    {a₀ a a₁ b₀ b b₁ : ℝ}
    (hDmono : Monotone2 D)
    (hPmono : Monotone2 P)
    (hHmono : Monotone2 H)
    (ha₀ : a₀ ≤ a) (ha₁ : a ≤ a₁)
    (hb₀ : b₀ ≤ b) (hb₁ : b ≤ b₁)
    (hD₀ : 0 < D a₀ b₀)
    (hPnonneg : ∀ x y, 0 ≤ P x y)
    (hHnonneg : ∀ x y, 0 ≤ H x y)
    (hcertificate :
      0 < reducedGap (D a₀ b₀) (P a₁ b₁) (H a₁ b₁)) :
    0 < reducedGap (D a b) (P a b) (H a b) := by
  have hDle : D a₀ b₀ ≤ D a b := hDmono a₀ a b₀ b ha₀ hb₀
  have hPle : P a b ≤ P a₁ b₁ := hPmono a a₁ b b₁ ha₁ hb₁
  have hHle : H a b ≤ H a₁ b₁ := hHmono a a₁ b b₁ ha₁ hb₁
  have hcorner :
      reducedGap (D a₀ b₀) (P a₁ b₁) (H a₁ b₁) ≤
      reducedGap (D a b) (P a b) (H a b) := by
    apply gap_ge_corner hD₀ hDle hPle hHle
    · exact hPnonneg a b
    · exact hHnonneg a b
    · exact hPnonneg a₁ b₁
    · exact hHnonneg a₁ b₁
  exact lt_of_lt_of_le hcertificate hcorner

end CurvatureFormalization
