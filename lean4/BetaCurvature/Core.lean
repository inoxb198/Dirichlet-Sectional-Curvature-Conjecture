import Mathlib

/-!
# Algebraic core of the Beta Fisher--Rao curvature certificate

This module formalizes (in Lean 4 + mathlib) the algebraic reduction

    K = -(P * H) / (4 * Delta^2),
    K > -1/2  <->  2 * Delta^2 - P * H > 0,

and the monotone-corner principle used by the rational interval checker.

It deliberately does not claim to formalize the analytic bridge from
polygamma functions to the Euler--Maclaurin enclosures in certificate.py.
See README.md for the exact formalization boundary.
-/

namespace BetaCurvature

/-- The reduced gap whose positivity is equivalent to `K > -1/2`. -/
def gap (delta prod residual : ℝ) : ℝ := 2 * delta ^ 2 - prod * residual

/-- Curvature written in the reduced scalar representation. -/
noncomputable def reducedCurvature (delta prod residual : ℝ) : ℝ :=
  -(prod * residual) / (4 * delta ^ 2)

/-- Exact algebraic equivalence between the curvature bound and the gap. -/
theorem reducedCurvature_gt_negHalf_iff_gap_pos
    {delta prod residual : ℝ} (hdelta : delta ≠ 0) :
    reducedCurvature delta prod residual > -(1 : ℝ) / 2 ↔
      0 < gap delta prod residual := by
  unfold reducedCurvature gap
  have hdelta_sq : 0 < delta ^ 2 := sq_pos_of_ne_zero hdelta
  have hden : 0 < (4 : ℝ) * delta ^ 2 := by positivity
  rw [gt_iff_lt, lt_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Coordinatewise monotonicity for a function of two real variables. -/
def Monotone2 (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ a₀ a₁ b₀ b₁ : ℝ,
    a₀ ≤ a₁ → b₀ ≤ b₁ → F a₀ b₀ ≤ F a₁ b₁

/--
If the first term in `gap` is bounded below and the two nonnegative product
factors are bounded above, then the corresponding gap is bounded below.
This is the elementary inequality behind all rectangle certificates.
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
    gap delta₀ prod₀ residual₀ ≤ gap delta prod residual := by
  have hdelta_sq : delta₀ ^ 2 ≤ delta ^ 2 := by
    have hmul : 0 ≤ (delta - delta₀) * (delta + delta₀) :=
      mul_nonneg (sub_nonneg.mpr hdelta) (by linarith)
    nlinarith [hmul]
  have hprod_residual : prod * residual ≤ prod₀ * residual₀ := by
    calc
      prod * residual ≤ prod₀ * residual :=
        mul_le_mul_of_nonneg_right hprod hresidual_nonneg
      _ ≤ prod₀ * residual₀ :=
        mul_le_mul_of_nonneg_left hresidual hprod₀_nonneg
  unfold gap
  nlinarith [hdelta_sq, hprod_residual]

/--
A box certificate: if `delta`, `prod`, and `residual` are coordinatewise
monotone and the lower-corner value `2 delta^2 - prod*residual` (using lower
`delta` and upper `prod,residual`) is strictly positive, the gap is positive
everywhere in the rectangle.
-/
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
      0 < gap (D a₀ b₀) (P a₁ b₁) (H a₁ b₁)) :
    0 < gap (D a b) (P a b) (H a b) := by
  have hDle : D a₀ b₀ ≤ D a b := hDmono a₀ a b₀ b ha₀ hb₀
  have hPle : P a b ≤ P a₁ b₁ := hPmono a a₁ b b₁ ha₁ hb₁
  have hHle : H a b ≤ H a₁ b₁ := hHmono a a₁ b b₁ ha₁ hb₁
  have hcorner :
      gap (D a₀ b₀) (P a₁ b₁) (H a₁ b₁) ≤
      gap (D a b) (P a b) (H a b) := by
    apply gap_ge_corner hD₀ hDle hPle hHle
    · exact hPnonneg a b
    · exact hHnonneg a b
    · exact hPnonneg a₁ b₁
    · exact hHnonneg a₁ b₁
  exact lt_of_lt_of_le hcertificate hcorner

end BetaCurvature
