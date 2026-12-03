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
  | @leaf lo hi hmargin =>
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


private def qRecipPowPartialPP (x : ℚ) (m N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, 1 / (x + (k : ℚ)) ^ m

private def qS2EMMainPP (x : ℚ) : ℚ :=
  1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / (30 * x ^ 5)
private def qS2EMBoundPP (x : ℚ) : ℚ := 1 / (42 * x ^ 7)
private def qS3EMMainPP (x : ℚ) : ℚ :=
  1 / (2 * x ^ 2) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) - 1 / (12 * x ^ 6)
private def qS4EMMainPP (x : ℚ) : ℚ :=
  1 / (3 * x ^ 3) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) - 1 / (6 * x ^ 7)
private def qS4EMBoundPP (x : ℚ) : ℚ := 2 / (9 * x ^ 9)

private def qS2EMUpperPP (x : ℚ) (N : ℕ) : ℚ :=
  qRecipPowPartialPP x 2 N + qS2EMMainPP (x + (N : ℚ)) + qS2EMBoundPP (x + (N : ℚ))
private def qS3EMLowerPP (x : ℚ) (N : ℕ) : ℚ :=
  qRecipPowPartialPP x 3 N + qS3EMMainPP (x + (N : ℚ))
private def qS4EMUpperPP (x : ℚ) (N : ℕ) : ℚ :=
  qRecipPowPartialPP x 4 N + qS4EMMainPP (x + (N : ℚ)) + qS4EMBoundPP (x + (N : ℚ))

private def qPhiPrimeNumEMLower (lo hi : ℚ) : ℚ :=
  8 * (qS3EMLowerPP hi 20) ^ 2 - 6 * qS2EMUpperPP lo 20 * qS4EMUpperPP lo 20

private theorem cast_qPhiPrimeNumEMLower (lo hi : ℚ) :
    ((qPhiPrimeNumEMLower lo hi : ℚ) : ℝ) =
      phiPrimeNumeratorEMLower (lo : ℝ) (hi : ℝ) 20 20 20 := by
  simp [qPhiPrimeNumEMLower, phiPrimeNumeratorEMLower,
    qS2EMUpperPP, qS3EMLowerPP, qS4EMUpperPP, qRecipPowPartialPP,
    qS2EMMainPP, qS2EMBoundPP, qS3EMMainPP, qS4EMMainPP, qS4EMBoundPP,
    squareSeriesEMUpperAt, squareSeriesPartial, reciprocalSquareTerm, squareEMMain, squareEMBound,
    cubeSeriesEMLowerAt, cubeSeriesPartial, reciprocalCubeTerm, cubeEMMain,
    fourthSeriesEMUpperAt, fourthSeriesPartial, reciprocalFourthTerm, fourthEMMain, fourthEMBound]

private theorem phiPrimeNumEMLower_pos_of_q {lo hi : ℚ}
    (h : 0 < qPhiPrimeNumEMLower lo hi) :
    0 < phiPrimeNumeratorEMLower (lo : ℝ) (hi : ℝ) 20 20 20 := by
  rw [← cast_qPhiPrimeNumEMLower]
  exact_mod_cast h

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
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                  (PhiPrimeMarginCover.split
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                    (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.split
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                  (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))))
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))))
  (PhiPrimeMarginCover.split
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))))
    (PhiPrimeMarginCover.split
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))
      (PhiPrimeMarginCover.split
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))))
        (PhiPrimeMarginCover.split
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))
          (PhiPrimeMarginCover.split
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))))
            (PhiPrimeMarginCover.split
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))
              (PhiPrimeMarginCover.split
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide)))
                (PhiPrimeMarginCover.leaf (phiPrimeNumEMLower_pos_of_q (by native_decide))))))))))

/-- Strict positivity of `φ'` throughout the certified compact interval. -/
theorem phiPrimeSeriesModel_pos_compact {x : ℝ}
    (hxlo : (1 / 20 : ℝ) ≤ x) (hxhi : x ≤ 2) :
    0 < phiPrimeSeriesModel x := by
  exact PhiPrimeMarginCover.positive phiPrimeCompactCover (by norm_num) (by norm_num)
    x (by norm_num; linarith) (by norm_num; linarith)

end CurvatureFormalization
