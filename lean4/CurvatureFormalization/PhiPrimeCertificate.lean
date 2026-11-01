import BetaCurvature.SeriesModel

/-!
# Exact compact certificate for positivity of the reciprocal-series derivative

This module contains a recursive midpoint cover of `[1/20,2]`. Each terminal
leaf carries a theorem proving positivity of its exact rational lower margin
for `8*S₃² - 6*S₂*S₄`, with twenty finite terms and the signed tail enclosures
from `SharpTailEnclosures`. This file certifies the compact interval only; the
small and large tails are handled by separate analytic theorems in
`SeriesModel.lean`.

No floating-point values are used in the Lean certificate. The proof terms in
each leaf reduce the rational expression using `norm_num`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CurvatureFormalization
open BetaCurvature

/-- A midpoint bisection tree whose leaves prove the exact derivative-numerator margin. -/
inductive PhiPrimeMarginCover : ℚ → ℚ → Type
  | leaf {lo hi : ℚ}
      (hmargin : 0 < phiPrimeNumeratorEMLower (lo : ℝ) (hi : ℝ) 20 20 20) :
      PhiPrimeMarginCover lo hi
  | split {lo hi : ℚ}
      (left : PhiPrimeMarginCover lo ((lo + hi) / 2))
      (right : PhiPrimeMarginCover ((lo + hi) / 2) hi) :
      PhiPrimeMarginCover lo hi

namespace PhiPrimeMarginCover

/-- Every point in the root interval is certified by one leaf on its path. -/
theorem positive {lo hi : ℚ} (tree : PhiPrimeMarginCover lo hi)
    (hlo : 0 < (lo : ℝ)) (hord : (lo : ℝ) ≤ (hi : ℝ)) :
    ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ (hi : ℝ) → 0 < phiPrimeSeriesModel x := by
  induction tree with
  | leaf hmargin =>
      intro x hxlo hxhi
      exact phiPrimeSeriesModel_pos_of_EM_margin
        (x₀ := (lo : ℝ)) (x := x) (x₁ := (hi : ℝ))
        hlo hxlo hxhi 20 20 20 (by norm_num) (by norm_num) (by norm_num) hmargin
  | @split lo hi left right ihLeft ihRight =>
      intro x hxlo hxhi
      have hmidLo : (lo : ℝ) ≤ (((lo + hi) / 2 : ℚ) : ℝ) := by
        norm_num at hord ⊢
        linarith
      have hmidHi : (((lo + hi) / 2 : ℚ) : ℝ) ≤ (hi : ℝ) := by
        norm_num at hord ⊢
        linarith
      by_cases hcut : x ≤ (((lo + hi) / 2 : ℚ) : ℝ)
      · exact ihLeft hlo hmidLo x hxlo hcut
      · have hmidPos : 0 < (((lo + hi) / 2 : ℚ) : ℝ) := lt_of_lt_of_le hlo hmidLo
        exact ihRight hmidPos hmidHi x (le_of_lt (lt_of_not_ge hcut)) hxhi

end PhiPrimeMarginCover

/-- The audited 271-leaf compact cover of `[1/20,2]`. -/
def phiPrimeCompactCover : PhiPrimeMarginCover (1 / 20 : ℚ) 2 :=
PhiPrimeMarginCover.split
  (PhiPrimeMarginCover.split
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                    (PhiPrimeMarginCover.leaf (by
                      norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                        squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                        squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                        reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                  (PhiPrimeMarginCover.leaf (by
                    norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                      squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                      squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                      reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))))
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (by
                norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                  squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                  squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                  reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))))
  (PhiPrimeMarginCover.split
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))))
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm]))
                (PhiPrimeMarginCover.leaf (by
                  norm_num [phiPrimeNumeratorEMLower, cubeSeriesEMLowerAt, cubeSeriesPartial,
                    squareSeriesEMUpperAt, squareSeriesPartial, fourthSeriesEMUpperAt, fourthSeriesPartial,
                    squareEMMain, squareEMBound, cubeEMMain, cubeEMBound, fourthEMMain, fourthEMBound,
                    reciprocalSquareTerm, reciprocalCubeTerm, reciprocalFourthTerm])))))))))

/-- Strict positivity of `φ'` throughout the certified compact interval. -/
theorem phiPrimeSeriesModel_pos_compact {x : ℝ}
    (hxlo : (1 / 20 : ℝ) ≤ x) (hxhi : x ≤ 2) :
    0 < phiPrimeSeriesModel x := by
  exact PhiPrimeMarginCover.positive phiPrimeCompactCover (by norm_num) (by norm_num)
    x (by norm_num; linarith) (by norm_num; linarith)

end CurvatureFormalization
