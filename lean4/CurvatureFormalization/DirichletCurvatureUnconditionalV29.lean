import CurvatureFormalization.DirichletCurvatureMainV29
import CurvatureFormalization.TwoFifthsAndDefectComparisonV29
import CurvatureFormalization.BetaCurvatureGlobalV29

/-!
# Unconditional All-Dimensional Dirichlet & Beta Sectional Curvature Lower Bound (`K > -1/2`)

This module combines Milestones 1, 2, and 3 into completely hypothesis-free
theorems verified in Lean 4 with zero `sorry`, `admit`, or custom `axiom`:

1. `beta_sectional_curvature_gt_neg_half`:
   For all `a, b > 0`, the 2D Fisher--Rao Beta sectional curvature satisfies `K_Beta(a, b) > -1/2`.
2. `dirichlet_sectional_curvature_gt_neg_half`:
   For every dimension `n ≥ 2`, every positive parameter vector `α : ι → ℝ_{>0}`,
   and every linearly independent tangent pair `v, w` (`0 < dirichletBivectorAreaSq α v w`),
   the Fisher--Rao Dirichlet sectional curvature satisfies `K_α(v, w) > -1/2`.
-/

open BetaCurvature

namespace CurvatureFormalization

noncomputable section

/-- Unconditional 2D Beta Fisher--Rao sectional curvature lower bound: `K_Beta(a, b) > -1/2`
for all `a, b > 0`. -/
theorem beta_sectional_curvature_gt_neg_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    BetaCurvature.reducedCurvature
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b))
        (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) >
      -(1 : ℝ) / 2 := by
  have hδ : 0 < additiveIncrement fSeriesModel a b := fSeriesModel_superadditive ha hb
  rw [BetaCurvature.reducedCurvature_gt_negHalf_iff_gap_pos (ne_of_gt hδ)]
  have hG := betaGapNumerator_pos_all a b ha hb
  rw [betaGapNumerator_eq_G ha hb] at hG
  simpa [BetaCurvature.gap] using hG

/-- Unconditional all-dimensional Dirichlet Fisher--Rao sectional curvature lower bound:
`K_α(v, w) > -1/2` for all `|ι| ≥ 2`, `α : ι → ℝ_{>0}`, and linearly independent `v, w`. -/
theorem dirichlet_sectional_curvature_gt_neg_half
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (v w : ι → ℝ) (harea : 0 < dirichletBivectorAreaSq alpha v w) :
    dirichletSectionalCurvature hcard alpha halpha v w > -(1 : ℝ) / 2 :=
  dirichlet_sectional_curvature_gt_neg_half_of_scalar_bounds
    hcard alpha halpha
    additiveIncrement_gt_two_fifths_phi_mul
    betaGapNumerator_pos_all
    v w harea

end
end CurvatureFormalization
