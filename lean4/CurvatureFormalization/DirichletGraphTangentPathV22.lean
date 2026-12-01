import CurvatureFormalization.DirichletGraphDefectPathV22
import CurvatureFormalization.SmoothDirichletThirdVariationV18

/-!
# Concrete tangent-frame path derivatives for the Dirichlet graph

The tangent field is defined from the actual reciprocal-square-root metric
coefficients along the coordinate path.  This file derives its derivative
from `f' = φ`, rather than postulating the frame-path witnesses needed by the
Gauss--Weingarten construction.  It also packages the existing third-variation
calculation with the actual coordinate directions.

These are Lean source candidates and require elaboration with the pinned
Lean/Mathlib toolchain; no compiler is available in the current runtime.
-/

namespace CurvatureFormalization

/-- The derivative of `1 / sqrt(f(x))` expressed in a form convenient for
quotient-rule calculations.  On the positive domain this is the familiar
`-φ(x)/(2 f(x)^(3/2))`. -/
noncomputable def dirichletGraphChiDD (f phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -phi x / (2 * (Real.sqrt (f x)) ^ 3)

/-- Reciprocal-square-root chain rule along an affine scalar path. -/
theorem reciprocalSqrtGraphPath_hasDerivAt
    (f phi : ℝ → ℝ) (x v : ℝ)
    (hx : 0 < f x)
    (hf : HasDerivAt f (phi x) x) :
    HasDerivAt (fun t : ℝ => 1 / Real.sqrt (f (t * v + x)))
      (dirichletGraphChiDD f phi x * v) 0 := by
  have hmul : HasDerivAt (fun t : ℝ => t * v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const v
  have hline : HasDerivAt (fun t : ℝ => t * v + x) v 0 :=
    hmul.add_const x
  have hcomp : HasDerivAt (fun t : ℝ => f (t * v + x)) (phi x * v) 0 := by
    have hfx : HasDerivAt f (phi x) (0 * v + x) := by simpa using hf
    simpa using hfx.comp 0 hline
  have hposPath : 0 < f (0 * v + x) := by simpa using hx
  have hroot : HasDerivAt
      (fun t : ℝ => Real.sqrt (f (t * v + x)))
      ((phi x * v) / (2 * Real.sqrt (f x))) 0 := by
    simpa using hcomp.sqrt (ne_of_gt hposPath)
  have hrootNonzero : Real.sqrt (f x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hx)
  have hinv := hroot.inv (by simpa using hrootNonzero)
  have hraw : HasDerivAt
      (fun t : ℝ => 1 / Real.sqrt (f (t * v + x)))
      (-((phi x * v) / (2 * Real.sqrt (f x))) /
        (Real.sqrt (f x)) ^ 2) 0 := by
    simpa [div_eq_mul_inv] using hinv
  have hformula :
      -((phi x * v) / (2 * Real.sqrt (f x))) /
          (Real.sqrt (f x)) ^ 2 = dirichletGraphChiDD f phi x * v := by
    dsimp [dirichletGraphChiDD]
    rw [show (Real.sqrt (f x)) ^ 3 = (Real.sqrt (f x)) ^ 2 * Real.sqrt (f x) by ring, Real.sq_sqrt (le_of_lt hx)]
    field_simp [hrootNonzero]
    left; trivial
  simpa [hformula] using hraw

/-- The actual tangent-frame path along the `i`-th coordinate curve, with the
`k`-th coordinate vector held fixed. -/
noncomputable def dirichletGraphTangentPath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i k : ι) (t : ℝ) :
    (ι → ℝ) × ℝ :=
  dirichletLorentzianTangent f
    (fun j => t * coordinateBasisVector i j + alpha j)
    (coordinateBasisVector k)

/-- At the path origin the graph tangent path is the ordinary coordinate frame. -/
theorem dirichletGraphTangentPath_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i k : ι) :
    dirichletGraphTangentPath f alpha i k 0 =
      dirichletLorentzianTangent f alpha (coordinateBasisVector k) := by
  apply Prod.ext
  · funext j
    simp [dirichletGraphTangentPath, dirichletLorentzianTangent]
  · simp [dirichletGraphTangentPath, dirichletLorentzianTangent,
      coordinatePath_sum_eq_aggregate, coordinateBasisVector_sum_eq_one]

/-- Both the spatial and the time components of the actual tangent path have
the derivatives given by the mixed second variation.  The positivity
hypotheses are only needed at the base-point coordinates and their aggregate. -/
theorem dirichletGraphTangentPath_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (i k : ι)
    (hcoord : ∀ j, 0 < f (alpha j))
    (hsum : 0 < f (∑ j, alpha j))
    (hf : ∀ x : ℝ, 0 < f x → HasDerivAt f (phi x) x) :
    (∀ j, HasDerivAt
      (fun t : ℝ => (dirichletGraphTangentPath f alpha i k t).1 j)
      ((dirichletLorentzianSecondVariation (dirichletGraphChiDD f phi)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).1 j) 0) ∧
    HasDerivAt
      (fun t : ℝ => (dirichletGraphTangentPath f alpha i k t).2)
      (dirichletLorentzianSecondVariation (dirichletGraphChiDD f phi)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).2 0 := by
  classical
  constructor
  · intro j
    have hscalar := reciprocalSqrtGraphPath_hasDerivAt f phi
      (alpha j) (coordinateBasisVector i j) (hcoord j)
      (hf (alpha j) (hcoord j))
    have hmul := hscalar.mul_const (coordinateBasisVector k j)
    simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
      dirichletLorentzianSecondVariation, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hmul
  · have hscalar := reciprocalSqrtGraphPath_hasDerivAt f phi
      (∑ j, alpha j) 1 hsum (hf (∑ j, alpha j) hsum)
    simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
      dirichletLorentzianSecondVariation, coordinatePath_sum_eq_aggregate,
      coordinateBasisVector_sum_eq_one, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hscalar

/-- The actual first-frame-derivative path along the `i`-th coordinate curve.
Its derivative is the concrete third variation, with no separate abstract
path symbol left in the statement. -/
noncomputable def dirichletGraphFirstFrameDerivativePath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiDD : ℝ → ℝ) (alpha : ι → ℝ) (i j k : ι) (t : ℝ) :
    (ι → ℝ) × ℝ :=
  dirichletLorentzianSecondVariationPath chiDD alpha
    (coordinateBasisVector j) (coordinateBasisVector k)
    (coordinateBasisVector i) t

/-- Derivative of every component of the concrete first-frame-derivative path:
the second-frame derivative is exactly the third mixed variation. -/
theorem dirichletGraphFirstFrameDerivativePath_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x, HasDerivAt chiDD (chiDDD x) x)
    (alpha : ι → ℝ) (i j k : ι) :
    (∀ m, HasDerivAt
      (fun t : ℝ => (dirichletGraphFirstFrameDerivativePath
        chiDD alpha i j k t).1 m)
      ((dirichletLorentzianThirdVariation chiDDD alpha
        (coordinateBasisVector j) (coordinateBasisVector k)
        (coordinateBasisVector i)).1 m) 0) ∧
    HasDerivAt
      (fun t : ℝ => (dirichletGraphFirstFrameDerivativePath
        chiDD alpha i j k t).2)
      (dirichletLorentzianThirdVariation chiDDD alpha
        (coordinateBasisVector j) (coordinateBasisVector k)
        (coordinateBasisVector i)).2 0 := by
  constructor
  · intro m
    simpa [dirichletGraphFirstFrameDerivativePath] using
      dirichlet_second_variation_path_spatial_hasDerivAt
        chiDD chiDDD hchiDD alpha (coordinateBasisVector j)
        (coordinateBasisVector k) (coordinateBasisVector i) m
  · simpa [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianThirdVariation, coordinateBasisVector_sum_eq_one] using
      dirichlet_second_variation_path_time_hasDerivAt
        chiDD chiDDD hchiDD alpha (coordinateBasisVector j)
        (coordinateBasisVector k) (coordinateBasisVector i)


/-- The actual reciprocal-trigamma series specialization: positivity of the
coordinates supplies every local square-root derivative side condition. -/
theorem dirichletGraphTangentPath_seriesModel_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (i k : ι)
    (halpha : ∀ j, 0 < alpha j)
    (hsum : 0 < ∑ j, alpha j) :
    (∀ j, HasDerivAt
      (fun t : ℝ =>
        (dirichletGraphTangentPath BetaCurvature.fSeriesModel alpha i k t).1 j)
      ((dirichletLorentzianSecondVariation
        (dirichletGraphChiDD BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).1 j) 0) ∧
    HasDerivAt
      (fun t : ℝ =>
        (dirichletGraphTangentPath BetaCurvature.fSeriesModel alpha i k t).2)
      (dirichletLorentzianSecondVariation
        (dirichletGraphChiDD BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).2 0 := by
  have htangent : ∀ j, HasDerivAt
      (fun t : ℝ => (dirichletGraphTangentPath BetaCurvature.fSeriesModel alpha i k t).1 j)
      (dirichletLorentzianSecondVariation
        (dirichletGraphChiDD BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).1 j 0 := by
    intro j
    have hscalar := reciprocalSqrtGraphPath_hasDerivAt
      BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel
      (alpha j) (coordinateBasisVector i j)
      (BetaCurvature.fSeriesModel_pos (halpha j))
      (BetaCurvature.fSeriesModel_hasDerivAt (halpha j))
    have hmul := hscalar.mul_const (coordinateBasisVector k j)
    simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
      dirichletLorentzianSecondVariation, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hmul
  have htime : HasDerivAt
      (fun t : ℝ => (dirichletGraphTangentPath BetaCurvature.fSeriesModel alpha i k t).2)
      (dirichletLorentzianSecondVariation
        (dirichletGraphChiDD BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel)
        alpha (coordinateBasisVector k) (coordinateBasisVector i)).2 0 := by
    have hscalar := reciprocalSqrtGraphPath_hasDerivAt
      BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel
      (∑ j, alpha j) 1
      (BetaCurvature.fSeriesModel_pos hsum)
      (BetaCurvature.fSeriesModel_hasDerivAt hsum)
    simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
      dirichletLorentzianSecondVariation, coordinatePath_sum_eq_aggregate,
      coordinateBasisVector_sum_eq_one, div_eq_mul_inv,
      mul_assoc, mul_comm, mul_left_comm] using hscalar
  exact ⟨htangent, htime⟩

end CurvatureFormalization
