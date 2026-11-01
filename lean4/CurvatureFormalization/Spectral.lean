import CurvatureFormalization.Algebra

/-!
# A formal spectral estimate on the large-overlap region

The geometric paper has `μ₁ μ₂ ≤ d₁ d₂ < 1`. Hence the desired lower
curvature bound is automatic when `A ≥ 1/2`. This module isolates the scalar
implication from the separate geometric obligation to prove spectral
interlacing/dominance for the concrete matrix `C`.
-/

namespace CurvatureFormalization

/-- The product of two positive numbers below one is below one. -/
theorem product_lt_one_of_pos_lt_one
    {d₁ d₂ : ℝ}
    (_hd₁pos : 0 < d₁) (hd₁lt : d₁ < 1)
    (hd₂pos : 0 < d₂) (hd₂lt : d₂ < 1) :
    d₁ * d₂ < 1 := by
  calc
    d₁ * d₂ < 1 * d₂ := mul_lt_mul_of_pos_right hd₁lt hd₂pos
    _ < 1 * 1 := mul_lt_mul_of_pos_left hd₂lt (by norm_num : 0 < (1 : ℝ))
    _ = 1 := by ring

/--
The scalar curvature target holds in the region `A ≥ 1/2` provided the top-two
spectral product is dominated by `d₁ d₂` and each `dᵢ` lies in `(0,1)`. The
matrix domination assumption is explicit; this theorem does not prove it for
the Dirichlet shape operator.
-/
theorem curvature_bound_when_A_ge_half
    {A d₁ d₂ μ₁ μ₂ : ℝ}
    (hA : (1 : ℝ) / 2 ≤ A)
    (hμ : μ₁ * μ₂ ≤ d₁ * d₂)
    (hd₁pos : 0 < d₁) (hd₁lt : d₁ < 1)
    (hd₂pos : 0 < d₂) (hd₂lt : d₂ < 1) :
    -(μ₁ * μ₂) / (4 * A) > -(1 : ℝ) / 2 := by
  have hdprod : d₁ * d₂ < 1 :=
    product_lt_one_of_pos_lt_one hd₁pos hd₁lt hd₂pos hd₂lt
  have hμprod : μ₁ * μ₂ < 1 := lt_of_le_of_lt hμ hdprod
  have hthreshold : 1 ≤ 2 * A := by nlinarith
  have hprod : μ₁ * μ₂ < 2 * A := lt_of_lt_of_le hμprod hthreshold
  have hApos : 0 < A := by linarith
  exact curvature_gt_neg_half_of_eigenvalue_product hApos hprod

end CurvatureFormalization
