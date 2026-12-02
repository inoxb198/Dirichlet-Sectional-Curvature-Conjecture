import CurvatureFormalization.GaussWeingartenDifferentiateV20
import CurvatureFormalization.DirichletGraphFrameDecompositionV18
import CurvatureFormalization.SmoothDirichletThirdVariationV18
import CurvatureFormalization.DirichletGraphDefectPathV22
import CurvatureFormalization.DirichletGraphTangentPathV22
import CurvatureFormalization.ConcreteDirichletGaussBridge

/-!
# Concrete Gauss--Weingarten Path Constructor for the Dirichlet Graph

This module constructs the complete value of `GaussWeingartenPathData` for the
Dirichlet graph embedding into flat Minkowski space, discharging the final
open structural obligations identified in `v20_remaining_formalization_notes.md`
and `LEAN_CONTINUATION_REPORT_v22.md`:

1. Replaces the global third-variation derivative hypothesis with positive-domain
   hypotheses (`0 < x → HasDerivAt chiDD (chiDDD x) x`) evaluated at the positive
   coordinates `alpha j` and aggregate `∑ j, alpha j`.
2. Defines `dirichletGraphChiDDD` and proves `dirichletGraphChiDD_hasDerivAt` on
   the positive half-line from `f' = phi` and `phi' = phiPrime`.
3. Defines the explicit coordinate connection path `dirichletGraphConnectionPath`
   and second-form path `dirichletGraphSecondFormPath` along `alpha + t e_i`,
   proves their base-point identities at `t = 0`, and derives their path derivatives
   via the quotient and product rules.
4. Proves commutation of mixed second derivatives from the 3-way permutation
   symmetry of `dirichletLorentzianThirdVariation`.
5. Constructs `dirichletGraphGaussWeingartenPathData` and proves the concrete
   Coordinate Gauss Equation `dirichlet_graph_coordinate_gauss_equation_concrete`.
6. Instantiates both the path data and the Coordinate Gauss Equation directly for
   the convergent series model (`BetaCurvature.fSeriesModel`, `phiSeriesModel`,
   `phiPrimeSeriesModel`) with no uninstantiated derivative assumptions.
-/

namespace CurvatureFormalization

open BetaCurvature

/-- Differentiate the spatial coordinates of the second variation using only a
positive-domain derivative hypothesis at the positive coordinate `alpha i`. -/
theorem dirichlet_second_variation_path_spatial_hasDerivAt_of_pos
    {ι : Type*} [Fintype ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (alpha v w u : ι → ℝ) (i : ι)
    (halpha : 0 < alpha i) :
    HasDerivAt
      (fun t : ℝ =>
        (dirichletLorentzianSecondVariationPath chiDD alpha v w u t).1 i)
      (chiDDD (alpha i) * v i * w i * u i) 0 := by
  change HasDerivAt
    (fun t : ℝ => chiDD (t * u i + alpha i) * v i * w i) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * u i) (u i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u i)
  have hlin : HasDerivAt (fun t : ℝ => t * u i + alpha i) (u i) 0 :=
    hmul.add_const (alpha i)
  have hchiAt : HasDerivAt chiDD (chiDDD (alpha i))
      (0 * u i + alpha i) := by simpa using hchiDD (alpha i) halpha
  have hcomp := hchiAt.comp 0 hlin
  have hfinal := (hcomp.mul_const (v i)).mul_const (w i)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

/-- Differentiate the aggregate/time coordinate of the second variation using only
a positive-domain derivative hypothesis at `∑ i, alpha i`. -/
theorem dirichlet_second_variation_path_time_hasDerivAt_of_pos
    {ι : Type*} [Fintype ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (alpha v w u : ι → ℝ)
    (halphaSum : 0 < ∑ i, alpha i) :
    HasDerivAt
      (fun t : ℝ =>
        (dirichletLorentzianSecondVariationPath chiDD alpha v w u t).2)
      (chiDDD (∑ i, alpha i) * (∑ i, v i) *
        (∑ i, w i) * (∑ i, u i)) 0 := by
  change HasDerivAt
    (fun t : ℝ => chiDD (∑ i, (t * u i + alpha i)) *
      (∑ i, v i) * (∑ i, w i)) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * (∑ i, u i)) (∑ i, u i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, u i)
  have hlin : HasDerivAt
      (fun t : ℝ => t * (∑ i, u i) + ∑ i, alpha i)
      (∑ i, u i) 0 := hmul.add_const (∑ i, alpha i)
  have hsum : (fun t : ℝ => ∑ i, (t * u i + alpha i)) =
      (fun t : ℝ => t * (∑ i, u i) + ∑ i, alpha i) := by
    funext t
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hlin' : HasDerivAt
      (fun t : ℝ => ∑ i, (t * u i + alpha i)) (∑ i, u i) 0 := by
    simpa only [hsum] using hlin
  have hchiAt : HasDerivAt chiDD (chiDDD (∑ i, alpha i))
      (∑ i, (0 * u i + alpha i)) := by simpa using hchiDD (∑ i, alpha i) halphaSum
  have hcomp := hchiAt.comp 0 hlin'
  have hfinal := (hcomp.mul_const (∑ i, v i)).mul_const (∑ i, w i)
  simpa [dirichletLorentzianSecondVariationPath,
    dirichletLorentzianSecondVariation, mul_assoc, mul_left_comm, mul_comm] using hfinal

/-- Positive-domain version of `dirichletGraphFirstFrameDerivativePath_hasDerivAt`. -/
theorem dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (alpha : ι → ℝ) (i j k : ι)
    (halpha : ∀ m, 0 < alpha m)
    (halphaSum : 0 < ∑ m, alpha m) :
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
      dirichlet_second_variation_path_spatial_hasDerivAt_of_pos
        chiDD chiDDD hchiDD alpha (coordinateBasisVector j)
        (coordinateBasisVector k) (coordinateBasisVector i) m (halpha m)
  · simpa [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianThirdVariation, coordinateBasisVector_sum_eq_one] using
      dirichlet_second_variation_path_time_hasDerivAt_of_pos
        chiDD chiDDD hchiDD alpha (coordinateBasisVector j)
        (coordinateBasisVector k) (coordinateBasisVector i) halphaSum

/-- Explicit third derivative `chi'''(x)` of the graph coordinate primitive,
obtained by differentiating `dirichletGraphChiDD f phi x = -phi x / (2 * (sqrt (f x))^3)`. -/
noncomputable def dirichletGraphChiDDD (f phi phiPrime : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((-phiPrime x) * (2 * (Real.sqrt (f x)) ^ 3) -
    (-phi x) * (2 * (3 * (Real.sqrt (f x)) ^ (3 - 1) * (phi x / (2 * Real.sqrt (f x)))))) /
    (2 * (Real.sqrt (f x)) ^ 3) ^ 2

/-- Quotient-rule derivation of `HasDerivAt (dirichletGraphChiDD f phi) (dirichletGraphChiDDD f phi phiPrime x) x`. -/
theorem dirichletGraphChiDD_hasDerivAt
    (f phi phiPrime : ℝ → ℝ) {x : ℝ}
    (hfx : 0 < f x)
    (hf : HasDerivAt f (phi x) x)
    (hphi : HasDerivAt phi (phiPrime x) x) :
    HasDerivAt (dirichletGraphChiDD f phi) (dirichletGraphChiDDD f phi phiPrime x) x := by
  have hsqrt : HasDerivAt (fun y => Real.sqrt (f y)) (phi x / (2 * Real.sqrt (f x))) x :=
    hf.sqrt (ne_of_gt hfx)
  have hpow3 : HasDerivAt (fun y => (Real.sqrt (f y)) ^ 3)
      (3 * (Real.sqrt (f x)) ^ (3 - 1) * (phi x / (2 * Real.sqrt (f x)))) x :=
    hsqrt.pow 3
  have hden : HasDerivAt (fun y => 2 * (Real.sqrt (f y)) ^ 3)
      (2 * (3 * (Real.sqrt (f x)) ^ (3 - 1) * (phi x / (2 * Real.sqrt (f x))))) x := by
    simpa using hpow3.const_mul 2
  have hnum : HasDerivAt (fun y => -phi y) (-phiPrime x) x := hphi.neg
  have hden_ne : 2 * (Real.sqrt (f x)) ^ 3 ≠ 0 := by
    have hrt : 0 < Real.sqrt (f x) := Real.sqrt_pos.2 hfx
    positivity
  unfold dirichletGraphChiDD dirichletGraphChiDDD
  exact hnum.div hden hden_ne

/-- Series-model specialization of `dirichletGraphChiDD_hasDerivAt` on `(0, ∞)`. -/
theorem dirichletGraphChiDD_seriesModel_hasDerivAt
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (dirichletGraphChiDD fSeriesModel phiSeriesModel)
      (dirichletGraphChiDDD fSeriesModel phiSeriesModel phiPrimeSeriesModel x) x :=
  dirichletGraphChiDD_hasDerivAt fSeriesModel phiSeriesModel phiPrimeSeriesModel
    (fSeriesModel_pos hx) (fSeriesModel_hasDerivAt hx) (phiSeriesModel_hasDerivAt hx)

/-- The coordinate connection path along the `i`-th coordinate curve. -/
noncomputable def dirichletGraphConnectionPath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f chiDD : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) (j k m : ι) : ℝ :=
  dirichletGraphTangentCoefficient f
    (fun l => t * coordinateBasisVector i l + alpha l)
    (dirichletGraphDefectPath f alpha i t)
    (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t) m

/-- The timelike-normal second-form path along the `i`-th coordinate curve. -/
noncomputable def dirichletGraphSecondFormPath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f chiDD : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) (j k : ι) : ℝ :=
  dirichletGraphWeingartenSecondFormCoefficient f chiDD
    (fun l => t * coordinateBasisVector i l + alpha l)
    (dirichletGraphDefectPath f alpha i t) j k

/-- At `t = 0`, the connection path recovers the base connection coefficient. -/
theorem dirichletGraphConnectionPath_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k m : ι)
    (hAdef : A = f (∑ l, alpha l) - ∑ l, f (alpha l)) :
    dirichletGraphConnectionPath f chiDD alpha i 0 j k m =
      dirichletGraphConnectionCoefficient f chiDD alpha A j k m := by
  classical
  dsimp [dirichletGraphConnectionPath, dirichletGraphConnectionCoefficient,
    dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath]
  have hA0 : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero, hAdef]
  simp [hA0, coordinateBasisVector]

/-- At `t = 0`, the second-form path recovers the base second-form coefficient. -/
theorem dirichletGraphSecondFormPath_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k : ι)
    (hAdef : A = f (∑ l, alpha l) - ∑ l, f (alpha l)) :
    dirichletGraphSecondFormPath f chiDD alpha i 0 j k =
      dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A j k := by
  classical
  dsimp [dirichletGraphSecondFormPath, dirichletGraphWeingartenSecondFormCoefficient,
    dirichletGraphNormalCoefficient, dirichletGraphFirstFrameDerivativePath,
    dirichletLorentzianSecondVariationPath]
  have hA0 : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero, hAdef]
  have hNorm0 : dirichletLorentzianNormal f
      (fun l => 0 * coordinateBasisVector i l + alpha l)
      (dirichletGraphDefectPath f alpha i 0) =
      dirichletLorentzianNormal f alpha A := by
    simp [hA0]
  simp [hA0, hNorm0]

/-- Numerator derivative for the second-form coefficient along the coordinate curve. -/
noncomputable def dirichletGraphSecondFormNumeratorPrime
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (i j k : ι) : ℝ :=
  let S := ∑ l, alpha l
  let vTimeDeriv := chiDDD S
  let rootF := Real.sqrt (f S)
  let rootFDeriv := phi S / (2 * rootF)
  let vTime0 := chiDD S
  (vTimeDeriv * rootF + vTime0 * rootFDeriv) -
    ∑ l, (chiDDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * coordinateBasisVector i l * Real.sqrt (f (alpha l)) +
      chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l *
        (phi (alpha l) * coordinateBasisVector i l / (2 * Real.sqrt (f (alpha l)))))

/-- Explicit derivative of the second-form coefficient along the `i`-th coordinate curve. -/
noncomputable def dirichletGraphSecondFormDerivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k : ι) : ℝ :=
  let num0 := chiDD (∑ l, alpha l) * Real.sqrt (f (∑ l, alpha l)) -
    ∑ l, chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * Real.sqrt (f (alpha l))
  let numPrime := dirichletGraphSecondFormNumeratorPrime f phi chiDD chiDDD alpha i j k
  let den0 := Real.sqrt A
  let denPrime := (phi (∑ l, alpha l) - phi (alpha i)) / (2 * Real.sqrt A)
  (numPrime * den0 - num0 * denPrime) / den0 ^ 2

/-- Derivative of the second-form path along the `i`-th coordinate curve, using
only positive-domain derivative hypotheses for `f` and `chiDD`. -/
theorem dirichletGraphSecondFormPath_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k : ι)
    (hA : 0 < A)
    (hAdef : A = f (∑ l, alpha l) - ∑ l, f (alpha l))
    (hfCoord : ∀ l, 0 < f (alpha l))
    (hfSum : 0 < f (∑ l, alpha l))
    (halpha : ∀ l, 0 < alpha l)
    (halphaSum : 0 < ∑ l, alpha l)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x) :
    HasDerivAt (fun t => dirichletGraphSecondFormPath f chiDD alpha i t j k)
      (dirichletGraphSecondFormDerivative f phi chiDD chiDDD alpha A i j k) 0 := by
  classical
  let S := ∑ l, alpha l
  have hApathValue : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero, hAdef]
  have hApos : 0 < dirichletGraphDefectPath f alpha i 0 := by
    rw [hApathValue]
    exact hA
  have hpathDeriv := dirichletGraphDefectPath_hasDerivAt f phi
    hf alpha i halpha halphaSum
  have hrootDenom : HasDerivAt
      (fun t => Real.sqrt (dirichletGraphDefectPath f alpha i t))
      ((phi S - phi (alpha i)) / (2 * Real.sqrt A)) 0 := by
    simpa [hApathValue] using hpathDeriv.sqrt (ne_of_gt hApos)
  have hDenomNonzero : Real.sqrt (dirichletGraphDefectPath f alpha i 0) ≠ 0 := by
    rw [hApathValue]
    exact ne_of_gt (Real.sqrt_pos.2 hA)
  have hTimeDeriv : HasDerivAt
      (fun t => (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).2)
      (chiDDD S) 0 := by
    have hthird := (dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
      chiDD chiDDD hchiDD alpha i j k halpha halphaSum).2
    simpa [dirichletLorentzianThirdVariation, coordinateBasisVector_sum_eq_one] using hthird
  have hTimeSqrtDeriv : HasDerivAt
      (fun t => Real.sqrt (f (t + S)))
      (phi S / (2 * Real.sqrt (f S))) 0 := by
    have hlin : HasDerivAt (fun t => t + S) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const S
    have hfS : HasDerivAt f (phi S) (0 + S) := by simpa using hf S halphaSum
    have hfcomp := hfS.comp 0 hlin
    have hf0 : 0 < f (0 + S) := by simpa using hfSum
    have hsqrt := hfcomp.sqrt (ne_of_gt hf0)
    simpa using hsqrt
  have hTerm1 : HasDerivAt
      (fun t => (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).2 * Real.sqrt (f (t + S)))
      (chiDDD S * Real.sqrt (f S) + chiDD S * (phi S / (2 * Real.sqrt (f S)))) 0 := by
    have h0 : (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k 0).2 = chiDD S := by
      simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath,
        dirichletLorentzianSecondVariation, coordinateBasisVector_sum_eq_one, S]
    refine (hTimeDeriv.mul hTimeSqrtDeriv).congr_deriv ?_
    simp [h0]
  have hSpatialTerm : ∀ l, HasDerivAt
      (fun t => (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 l *
        Real.sqrt (f (t * coordinateBasisVector i l + alpha l)))
      (chiDDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * coordinateBasisVector i l * Real.sqrt (f (alpha l)) +
        chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l *
          (phi (alpha l) * coordinateBasisVector i l / (2 * Real.sqrt (f (alpha l))))) 0 := by
    intro l
    have hspDeriv := (dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
      chiDD chiDDD hchiDD alpha i j k halpha halphaSum).1 l
    have hlin : HasDerivAt (fun t => t * coordinateBasisVector i l + alpha l) (coordinateBasisVector i l) 0 := by
      have hm : HasDerivAt (fun t => t * coordinateBasisVector i l) (coordinateBasisVector i l) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i l)
      exact hm.add_const (alpha l)
    have hfl : HasDerivAt f (phi (alpha l)) (0 * coordinateBasisVector i l + alpha l) := by
      simpa using hf (alpha l) (halpha l)
    have hfcomp := hfl.comp 0 hlin
    have hf0 : 0 < f (0 * coordinateBasisVector i l + alpha l) := by simpa using hfCoord l
    have hsqrt := hfcomp.sqrt (ne_of_gt hf0)
    have h0 : (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k 0).1 l =
        chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l := by
      simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath,
        dirichletLorentzianSecondVariation]
    have hspThird : (dirichletLorentzianThirdVariation chiDDD alpha
        (coordinateBasisVector j) (coordinateBasisVector k) (coordinateBasisVector i)).1 l =
        chiDDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * coordinateBasisVector i l := by
      simp [dirichletLorentzianThirdVariation]
    rw [← hspThird]
    refine (hspDeriv.mul hsqrt).congr_deriv ?_
    simp [h0]
  have hSumSpatial : HasDerivAt
      (fun t => ∑ l, (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 l *
        Real.sqrt (f (t * coordinateBasisVector i l + alpha l)))
      (∑ l, (chiDDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * coordinateBasisVector i l * Real.sqrt (f (alpha l)) +
        chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l *
          (phi (alpha l) * coordinateBasisVector i l / (2 * Real.sqrt (f (alpha l)))))) 0 := by
    simpa using HasDerivAt.sum (u := Finset.univ) (fun l _ => hSpatialTerm l)
  have hNumDeriv : HasDerivAt
      (fun t => ((dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).2 * Real.sqrt (f (t + S))) -
        ∑ l, (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 l *
          Real.sqrt (f (t * coordinateBasisVector i l + alpha l)))
      (dirichletGraphSecondFormNumeratorPrime f phi chiDD chiDDD alpha i j k) 0 := by
    dsimp [dirichletGraphSecondFormNumeratorPrime, S]
    exact hTerm1.sub hSumSpatial
  have hQuot := hNumDeriv.div hrootDenom hDenomNonzero
  have hEq : (fun t => dirichletGraphSecondFormPath f chiDD alpha i t j k) =ᶠ[nhds 0]
      (fun t => (((dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).2 * Real.sqrt (f (t + S))) -
        ∑ l, (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 l *
          Real.sqrt (f (t * coordinateBasisVector i l + alpha l))) /
        Real.sqrt (dirichletGraphDefectPath f alpha i t)) := by
    have hpos : ∀ᶠ t in nhds (0 : ℝ), 0 < dirichletGraphDefectPath f alpha i t :=
      hpathDeriv.continuousAt.eventually (isOpen_Ioi.mem_nhds hApos)
    filter_upwards [hpos] with t ht
    dsimp [dirichletGraphSecondFormPath, dirichletGraphWeingartenSecondFormCoefficient]
    have hform := dirichletGraphNormalCoefficient_formula f
      (fun l => t * coordinateBasisVector i l + alpha l)
      (dirichletGraphDefectPath f alpha i t)
      (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t) ht
    rw [coordinatePath_sum_eq_aggregate] at hform
    exact hform
  have hTarget : HasDerivAt (fun t => dirichletGraphSecondFormPath f chiDD alpha i t j k)
      (dirichletGraphSecondFormDerivative f phi chiDD chiDDD alpha A i j k) 0 := by
    have hres := hQuot.congr_of_eventuallyEq hEq
    dsimp [dirichletGraphSecondFormDerivative, S]
    have hnum0 : ((dirichletGraphFirstFrameDerivativePath chiDD alpha i j k 0).2 * Real.sqrt (f (0 + S))) -
        ∑ l, (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k 0).1 l *
          Real.sqrt (f (0 * coordinateBasisVector i l + alpha l)) =
        chiDD S * Real.sqrt (f S) -
        ∑ l, chiDD (alpha l) * coordinateBasisVector j l * coordinateBasisVector k l * Real.sqrt (f (alpha l)) := by
      simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath,
        dirichletLorentzianSecondVariation, coordinateBasisVector_sum_eq_one, S]
    simpa [hApathValue, hnum0] using hres
  exact hTarget

/-- Explicit derivative of the connection coefficient along the `i`-th coordinate curve. -/
noncomputable def dirichletGraphConnectionDerivative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k m : ι) : ℝ :=
  let rootFm := Real.sqrt (f (alpha m))
  let rootFmDeriv := phi (alpha m) * coordinateBasisVector i m / (2 * rootFm)
  let W0 := chiDD (alpha m) * coordinateBasisVector j m * coordinateBasisVector k m
  let WDeriv := chiDDD (alpha m) * coordinateBasisVector j m * coordinateBasisVector k m * coordinateBasisVector i m
  let termAPrime := rootFmDeriv * W0 + rootFm * WDeriv
  let fm := f (alpha m)
  let fmDeriv := phi (alpha m) * coordinateBasisVector i m
  let B0 := dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A j k
  let BDeriv := dirichletGraphSecondFormDerivative f phi chiDD chiDDD alpha A i j k
  let numB0 := B0 * fm
  let numBDeriv := BDeriv * fm + B0 * fmDeriv
  let den0 := Real.sqrt A
  let denPrime := (phi (∑ l, alpha l) - phi (alpha i)) / (2 * Real.sqrt A)
  let termBPrime := (numBDeriv * den0 - numB0 * denPrime) / den0 ^ 2
  termAPrime - termBPrime

/-- Derivative of the connection path along the `i`-th coordinate curve, using
only positive-domain derivative hypotheses for `f` and `chiDD`. -/
theorem dirichletGraphConnectionPath_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j k m : ι)
    (hA : 0 < A)
    (hAdef : A = f (∑ l, alpha l) - ∑ l, f (alpha l))
    (hfCoord : ∀ l, 0 < f (alpha l))
    (hfSum : 0 < f (∑ l, alpha l))
    (halpha : ∀ l, 0 < alpha l)
    (halphaSum : 0 < ∑ l, alpha l)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x) :
    HasDerivAt (fun t => dirichletGraphConnectionPath f chiDD alpha i t j k m)
      (dirichletGraphConnectionDerivative f phi chiDD chiDDD alpha A i j k m) 0 := by
  classical
  have hApathValue : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero, hAdef]
  have hApos : 0 < dirichletGraphDefectPath f alpha i 0 := by
    rw [hApathValue]
    exact hA
  have hrootDenom : HasDerivAt
      (fun t => Real.sqrt (dirichletGraphDefectPath f alpha i t))
      ((phi (∑ l, alpha l) - phi (alpha i)) / (2 * Real.sqrt A)) 0 := by
    have hpathDeriv := dirichletGraphDefectPath_hasDerivAt f phi
      hf alpha i halpha halphaSum
    simpa [hApathValue] using hpathDeriv.sqrt (ne_of_gt hApos)
  have hDenomNonzero : Real.sqrt (dirichletGraphDefectPath f alpha i 0) ≠ 0 := by
    rw [hApathValue]
    exact ne_of_gt (Real.sqrt_pos.2 hA)
  have hlin : HasDerivAt (fun t => t * coordinateBasisVector i m + alpha m) (coordinateBasisVector i m) 0 := by
    have hm : HasDerivAt (fun t => t * coordinateBasisVector i m) (coordinateBasisVector i m) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i m)
    exact hm.add_const (alpha m)
  have hfm : HasDerivAt f (phi (alpha m)) (0 * coordinateBasisVector i m + alpha m) := by
    simpa using hf (alpha m) (halpha m)
  have hfcomp := hfm.comp 0 hlin
  have hf0 : 0 < f (0 * coordinateBasisVector i m + alpha m) := by simpa using hfCoord m
  have hsqrtF := hfcomp.sqrt (ne_of_gt hf0)
  have hWDeriv := (dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
     chiDD chiDDD hchiDD alpha i j k halpha halphaSum).1 m
  have hW0 : (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k 0).1 m =
      chiDD (alpha m) * coordinateBasisVector j m * coordinateBasisVector k m := by
    simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath,
      dirichletLorentzianSecondVariation]
  have hTermA : HasDerivAt
      (fun t => Real.sqrt (f (t * coordinateBasisVector i m + alpha m)) *
        (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 m)
      ((phi (alpha m) * coordinateBasisVector i m / (2 * Real.sqrt (f (alpha m)))) *
        (chiDD (alpha m) * coordinateBasisVector j m * coordinateBasisVector k m) +
        Real.sqrt (f (alpha m)) *
          (chiDDD (alpha m) * coordinateBasisVector j m * coordinateBasisVector k m * coordinateBasisVector i m)) 0 := by
    refine (hsqrtF.mul hWDeriv).congr_deriv ?_
    simp [hW0, dirichletLorentzianThirdVariation]
  have hB_deriv := dirichletGraphSecondFormPath_hasDerivAt f phi chiDD chiDDD alpha A i j k
    hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD
  have hNumB : HasDerivAt
      (fun t => dirichletGraphSecondFormPath f chiDD alpha i t j k *
        f (t * coordinateBasisVector i m + alpha m))
      (dirichletGraphSecondFormDerivative f phi chiDD chiDDD alpha A i j k * f (alpha m) +
        dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A j k *
          (phi (alpha m) * coordinateBasisVector i m)) 0 := by
    have hB0 : dirichletGraphSecondFormPath f chiDD alpha i 0 j k =
        dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A j k :=
      dirichletGraphSecondFormPath_zero f chiDD alpha A i j k hAdef
    refine (hB_deriv.mul hfcomp).congr_deriv ?_
    simp [hB0]
  have hTermB := hNumB.div hrootDenom hDenomNonzero
  have hDiff := hTermA.sub hTermB
  have hEq : (fun t => dirichletGraphConnectionPath f chiDD alpha i t j k m) =ᶠ[nhds 0]
      (fun t => Real.sqrt (f (t * coordinateBasisVector i m + alpha m)) *
        (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t).1 m -
        (dirichletGraphSecondFormPath f chiDD alpha i t j k *
          f (t * coordinateBasisVector i m + alpha m)) /
          Real.sqrt (dirichletGraphDefectPath f alpha i t)) := by
    rfl
  have hres := hDiff.congr_of_eventuallyEq hEq.symm
  dsimp [dirichletGraphConnectionDerivative]
  refine hres.congr_deriv ?_
  simp [hApathValue, dirichletGraphSecondFormPath_zero f chiDD alpha A i j k hAdef]

/-- Commutation of mixed second derivatives from the symmetry of third variations. -/
theorem dirichletGraphMixedSecondDerivatives_commute
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (i j k : ι) :
    dirichletLorentzianThirdVariation chiDDD alpha (coordinateBasisVector j) (coordinateBasisVector k) (coordinateBasisVector i) =
      dirichletLorentzianThirdVariation chiDDD alpha (coordinateBasisVector i) (coordinateBasisVector k) (coordinateBasisVector j) := by
  have h1 := dirichletLorentzianThirdVariation_swap_wu chiDDD alpha (coordinateBasisVector j) (coordinateBasisVector k) (coordinateBasisVector i)
  have h2 := dirichletLorentzianThirdVariation_swap_vw chiDDD alpha (coordinateBasisVector j) (coordinateBasisVector i) (coordinateBasisVector k)
  have h3 := dirichletLorentzianThirdVariation_swap_wu chiDDD alpha (coordinateBasisVector i) (coordinateBasisVector j) (coordinateBasisVector k)
  rw [h1, h2, h3]

/-- Construct the concrete `GaussWeingartenPathData` record for the Dirichlet
graph embedding using only positive-domain derivative hypotheses. -/
noncomputable def dirichletGraphGaussWeingartenPathData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = f (∑ j, alpha j) - ∑ j, f (alpha j))
    (hfCoord : ∀ j, 0 < f (alpha j))
    (hfSum : 0 < f (∑ j, alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (hchiDD_eq : ∀ x, chiDD x = -phi x / (2 * (Real.sqrt (f x)) ^ 3)) :
    GaussWeingartenPathData ι := by
  classical
  have htangent_pos : ∀ i j,
      (∀ k, HasDerivAt
        (fun t : ℝ => (dirichletGraphTangentPath f alpha i j t).1 k)
        ((dirichletLorentzianSecondVariation (dirichletGraphChiDD f phi)
          alpha (coordinateBasisVector j) (coordinateBasisVector i)).1 k) 0) ∧
      HasDerivAt
        (fun t : ℝ => (dirichletGraphTangentPath f alpha i j t).2)
        (dirichletLorentzianSecondVariation (dirichletGraphChiDD f phi)
          alpha (coordinateBasisVector j) (coordinateBasisVector i)).2 0 := by
    intro i j
    constructor
    · intro k
      have hscalar := reciprocalSqrtGraphPath_hasDerivAt f phi
        (alpha k) (coordinateBasisVector i k) (hfCoord k)
        (hf (alpha k) (halpha k))
      have hmul := hscalar.mul_const (coordinateBasisVector j k)
      simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
        dirichletLorentzianSecondVariation, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm] using hmul
    · have hscalar := reciprocalSqrtGraphPath_hasDerivAt f phi
        (∑ k, alpha k) 1 hfSum (hf (∑ k, alpha k) halphaSum)
      simpa [dirichletGraphTangentPath, dirichletLorentzianTangent,
        dirichletLorentzianSecondVariation, coordinatePath_sum_eq_aggregate,
        coordinateBasisVector_sum_eq_one, div_eq_mul_inv,
        mul_assoc, mul_comm, mul_left_comm] using hscalar
  refine {
    frame := fun j => dirichletLorentzianTangent f alpha (coordinateBasisVector j)
    normal := dirichletLorentzianNormal f alpha A
    firstFrameDerivative := fun j k =>
      dirichletLorentzianSecondVariation chiDD alpha (coordinateBasisVector j) (coordinateBasisVector k)
    secondFrameDerivative := fun i j k =>
      dirichletLorentzianThirdVariation chiDDD alpha (coordinateBasisVector j) (coordinateBasisVector k) (coordinateBasisVector i)
    metric := fun i j => dirichletMetricBilinear f alpha (coordinateBasisVector i) (coordinateBasisVector j)
    connection := fun i j k => dirichletGraphConnectionCoefficient f chiDD alpha A i j k
    connectionDerivative := fun i j k m =>
      dirichletGraphConnectionDerivative f phi chiDD chiDDD alpha A i j k m
    secondForm := fun i j => dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A i j
    secondFormDerivative := fun i j k =>
      dirichletGraphSecondFormDerivative f phi chiDD chiDDD alpha A i j k
    normalDerivative := fun i =>
      (fun j => ((phi (alpha j) * coordinateBasisVector i j) / (2 * Real.sqrt (f (alpha j))) * Real.sqrt A -
        Real.sqrt (f (alpha j)) * ((phi (∑ k, alpha k) - phi (alpha i)) / (2 * Real.sqrt A))) / (Real.sqrt A) ^ 2,
       ((phi (∑ k, alpha k) / (2 * Real.sqrt (f (∑ k, alpha k)))) * Real.sqrt A -
        Real.sqrt (f (∑ k, alpha k)) * ((phi (∑ k, alpha k) - phi (alpha i)) / (2 * Real.sqrt A))) / (Real.sqrt A) ^ 2)
    framePath := fun i t j => dirichletGraphTangentPath f alpha i j t
    normalPath := fun i t => dirichletGraphNormalPath f alpha i t
    firstPath := fun i t j k => dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t
    connectionPath := fun i t j k m => dirichletGraphConnectionPath f chiDD alpha i t j k m
    secondFormPath := fun i t j k => dirichletGraphSecondFormPath f chiDD alpha i t j k
    metric_pairing := fun i j => dirichletLorentzianTangent_pairing_identity f alpha
      (coordinateBasisVector i) (coordinateBasisVector j) hfCoord hfSum
    normal_tangent_orthogonal := fun j => by
      rw [lorentzianMinkowskiInner_comm]
      exact dirichletLorentzianNormal_orthogonal f alpha (coordinateBasisVector j) A hA hfCoord hfSum
    normal_unit_timelike := dirichletLorentzianNormal_timelike_unit f alpha A hA hfCoord hfSum hAdef
    first_frame_decomposition_at_zero := fun j k =>
      dirichlet_graph_second_variation_weingarten_decomposition f chiDD alpha A hA hfCoord hfSum hAdef j k
    framePath_at_zero := fun i j => dirichletGraphTangentPath_zero f alpha i j
    normalPath_at_zero := fun i => dirichletGraphNormalPath_zero f alpha i A hAdef
    firstPath_at_zero := fun i j k => Prod.ext (by funext l; simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath, dirichletLorentzianSecondVariation]) (by simp [dirichletGraphFirstFrameDerivativePath, dirichletLorentzianSecondVariationPath, dirichletLorentzianSecondVariation])
    first_frame_decomposition_eventually := ?_
    framePath_spatial_hasDerivAt := ?_
    framePath_time_hasDerivAt := ?_
    normalPath_spatial_hasDerivAt := ?_
    normalPath_time_hasDerivAt := ?_
    normal_path_orthogonal_eventually := ?_
    connectionPath_at_zero := fun i j k m =>
      dirichletGraphConnectionPath_zero f chiDD alpha A i j k m hAdef
    secondFormPath_at_zero := fun i j k =>
      dirichletGraphSecondFormPath_zero f chiDD alpha A i j k hAdef
    firstPath_spatial_hasDerivAt := ?_
    firstPath_time_hasDerivAt := ?_
    connectionPath_hasDerivAt := fun i j k m =>
      dirichletGraphConnectionPath_hasDerivAt f phi chiDD chiDDD alpha A i j k m
        hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD
    secondFormPath_hasDerivAt := fun i j k =>
      dirichletGraphSecondFormPath_hasDerivAt f phi chiDD chiDDD alpha A i j k
        hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD
    mixed_second_derivatives_commute := fun i j k =>
      dirichletGraphMixedSecondDerivatives_commute chiDDD alpha i j k }
  · intro i j k
    have hposA : 0 < dirichletGraphDefectPath f alpha i 0 := by
      rw [dirichletGraphDefectPath_zero, hAdef]
      exact hA
    have hpathDeriv := dirichletGraphDefectPath_hasDerivAt f phi hf alpha i halpha halphaSum
    have hposA_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < dirichletGraphDefectPath f alpha i t :=
      hpathDeriv.continuousAt.eventually (isOpen_Ioi.mem_nhds hposA)
    have hposF_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < f (∑ l, (t * coordinateBasisVector i l + alpha l)) := by
      simp_rw [coordinatePath_sum_eq_aggregate]
      have hlin : HasDerivAt (fun t : ℝ => t + ∑ l, alpha l) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const (∑ l, alpha l)
      have hfcomp : HasDerivAt (fun t : ℝ => f (t + ∑ l, alpha l)) (phi (∑ l, alpha l) * 1) 0 := by
        have hf0 : HasDerivAt f (phi (∑ l, alpha l)) (0 + ∑ l, alpha l) := by
          simpa using hf (∑ l, alpha l) halphaSum
        exact hf0.comp 0 hlin
      have h0 : 0 < f (0 + ∑ l, alpha l) := by simpa using hfSum
      exact hfcomp.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
    have hposCoord_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ l, 0 < f (t * coordinateBasisVector i l + alpha l) := by
      have h_all : ∀ l, ∀ᶠ t in nhds (0 : ℝ), 0 < f (t * coordinateBasisVector i l + alpha l) := by
        intro l
        have hlin : HasDerivAt (fun t : ℝ => t * coordinateBasisVector i l + alpha l) (coordinateBasisVector i l) 0 := by
          have hm : HasDerivAt (fun t : ℝ => t * coordinateBasisVector i l) (coordinateBasisVector i l) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i l)
          exact hm.add_const (alpha l)
        have hfcomp : HasDerivAt (fun t : ℝ => f (t * coordinateBasisVector i l + alpha l))
            (phi (alpha l) * coordinateBasisVector i l) 0 := by
          have hf0 : HasDerivAt f (phi (alpha l)) (0 * coordinateBasisVector i l + alpha l) := by
            simpa using hf (alpha l) (halpha l)
          exact hf0.comp 0 hlin
        have h0 : 0 < f (0 * coordinateBasisVector i l + alpha l) := by simpa using hfCoord l
        exact hfcomp.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
      exact Filter.eventually_all.2 h_all
    filter_upwards [hposA_ev, hposF_ev, hposCoord_ev] with t htA htF htCoord
    have hAdef_t : dirichletGraphDefectPath f alpha i t =
        f (∑ l, (t * coordinateBasisVector i l + alpha l)) -
          ∑ l, f (t * coordinateBasisVector i l + alpha l) :=
      dirichletGraphDefectPath_eq_coordinatePath f alpha i t
    exact dirichlet_graph_vector_frame_normal_decomposition f
      (fun l => t * coordinateBasisVector i l + alpha l)
      (dirichletGraphDefectPath f alpha i t)
      (dirichletGraphFirstFrameDerivativePath chiDD alpha i j k t)
      htA htCoord htF hAdef_t
  · intro i j k
    have htangent := htangent_pos i j
    have hchiDD_eq' : ∀ x, dirichletGraphChiDD f phi x = chiDD x := by
      intro x; dsimp [dirichletGraphChiDD]; rw [hchiDD_eq x]
    have hswap : (dirichletLorentzianSecondVariation chiDD alpha (coordinateBasisVector j) (coordinateBasisVector i)).1 k =
        (dirichletLorentzianSecondVariation chiDD alpha (coordinateBasisVector i) (coordinateBasisVector j)).1 k := by
      simp [dirichletLorentzianSecondVariation, mul_comm, mul_left_comm, mul_assoc]
    rw [← hswap]
    simpa [dirichletLorentzianSecondVariation, hchiDD_eq'] using htangent.1 k
  · intro i j
    have htangent := htangent_pos i j
    have hchiDD_eq' : ∀ x, dirichletGraphChiDD f phi x = chiDD x := by
      intro x; dsimp [dirichletGraphChiDD]; rw [hchiDD_eq x]
    have hswap : (dirichletLorentzianSecondVariation chiDD alpha (coordinateBasisVector j) (coordinateBasisVector i)).2 =
        (dirichletLorentzianSecondVariation chiDD alpha (coordinateBasisVector i) (coordinateBasisVector j)).2 := by
      simp [dirichletLorentzianSecondVariation, mul_comm, mul_left_comm, mul_assoc]
    rw [← hswap]
    simpa [dirichletLorentzianSecondVariation, hchiDD_eq'] using htangent.2
  · intro i k
    exact dirichletGraphNormalPath_spatial_hasDerivAt f phi alpha i k A hA hAdef hfCoord hfSum hf halpha halphaSum
  · intro i
    exact dirichletGraphNormalPath_time_hasDerivAt f phi alpha i A hA hAdef hfCoord hfSum hf halpha halphaSum
  · intro i j
    have hposA : 0 < dirichletGraphDefectPath f alpha i 0 := by
      rw [dirichletGraphDefectPath_zero, hAdef]
      exact hA
    have hpathDeriv := dirichletGraphDefectPath_hasDerivAt f phi hf alpha i halpha halphaSum
    have hposA_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < dirichletGraphDefectPath f alpha i t :=
      hpathDeriv.continuousAt.eventually (isOpen_Ioi.mem_nhds hposA)
    have hposF_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < f (∑ l, (t * coordinateBasisVector i l + alpha l)) := by
      simp_rw [coordinatePath_sum_eq_aggregate]
      have hlin : HasDerivAt (fun t : ℝ => t + ∑ l, alpha l) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).add_const (∑ l, alpha l)
      have hfcomp : HasDerivAt (fun t : ℝ => f (t + ∑ l, alpha l)) (phi (∑ l, alpha l) * 1) 0 := by
        have hf0 : HasDerivAt f (phi (∑ l, alpha l)) (0 + ∑ l, alpha l) := by
          simpa using hf (∑ l, alpha l) halphaSum
        exact hf0.comp 0 hlin
      have h0 : 0 < f (0 + ∑ l, alpha l) := by simpa using hfSum
      exact hfcomp.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
    have hposCoord_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ l, 0 < f (t * coordinateBasisVector i l + alpha l) := by
      have h_all : ∀ l, ∀ᶠ t in nhds (0 : ℝ), 0 < f (t * coordinateBasisVector i l + alpha l) := by
        intro l
        have hlin : HasDerivAt (fun t : ℝ => t * coordinateBasisVector i l + alpha l) (coordinateBasisVector i l) 0 := by
          have hm : HasDerivAt (fun t : ℝ => t * coordinateBasisVector i l) (coordinateBasisVector i l) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i l)
          exact hm.add_const (alpha l)
        have hfcomp : HasDerivAt (fun t : ℝ => f (t * coordinateBasisVector i l + alpha l))
            (phi (alpha l) * coordinateBasisVector i l) 0 := by
          have hf0 : HasDerivAt f (phi (alpha l)) (0 * coordinateBasisVector i l + alpha l) := by
            simpa using hf (alpha l) (halpha l)
          exact hf0.comp 0 hlin
        have h0 : 0 < f (0 * coordinateBasisVector i l + alpha l) := by simpa using hfCoord l
        exact hfcomp.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)
      exact Filter.eventually_all.2 h_all
    filter_upwards [hposA_ev, hposF_ev, hposCoord_ev] with t htA htF htCoord
    have hortho := dirichletLorentzianNormal_orthogonal f
      (fun l => t * coordinateBasisVector i l + alpha l)
      (coordinateBasisVector j) (dirichletGraphDefectPath f alpha i t) htA htCoord htF
    rw [dirichletGraphNormalPath_eq_coordinateNormal, lorentzianMinkowskiInner_comm]
    exact hortho
  · intro i j k l
    exact (dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
      chiDD chiDDD hchiDD alpha i j k halpha halphaSum).1 l
  · intro i j k
    exact (dirichletGraphFirstFrameDerivativePath_hasDerivAt_of_pos
      chiDD chiDDD hchiDD alpha i j k halpha halphaSum).2

/-- End-to-end Coordinate Gauss Equation for the concrete Dirichlet graph. -/
theorem dirichlet_graph_coordinate_gauss_equation_concrete
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = f (∑ j, alpha j) - ∑ j, f (alpha j))
    (hfCoord : ∀ j, 0 < f (alpha j))
    (hfSum : 0 < f (∑ j, alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (hchiDD_eq : ∀ x, chiDD x = -phi x / (2 * (Real.sqrt (f x)) ^ 3)) :
    let P := dirichletGraphGaussWeingartenPathData f phi chiDD chiDDD alpha A
      hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD hchiDD_eq
    let D := P.toVectorData
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      dirichletGraphSecondForm f phi alpha A i k *
          dirichletGraphSecondForm f phi alpha A j l -
        dirichletGraphSecondForm f phi alpha A j k *
          dirichletGraphSecondForm f phi alpha A i l := by
  dsimp only
  intro i j k l
  let P := dirichletGraphGaussWeingartenPathData f phi chiDD chiDDD alpha A
    hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD hchiDD_eq
  let D := P.toVectorData
  have hB : ∀ r s, D.secondForm r s = -dirichletGraphSecondForm f phi alpha A r s := by
    intro r s
    dsimp [D, GaussWeingartenPathData.toVectorData, P, dirichletGraphGaussWeingartenPathData]
    exact dirichletGraphWeingartenSecondFormCoefficient_eq_neg_entry f phi chiDD alpha A
      hA hfCoord hfSum hchiDD_eq r s
  exact dirichlet_graph_gauss_equation_from_vector_data f phi alpha A D hB i j k l

/-- Concrete `GaussWeingartenPathData` instantiated directly with the reciprocal-trigamma
series model (`fSeriesModel`, `phiSeriesModel`, `phiPrimeSeriesModel`). -/
noncomputable def dirichletGraphGaussWeingartenPathData_seriesModel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = fSeriesModel (∑ j, alpha j) - ∑ j, fSeriesModel (alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j) :
    GaussWeingartenPathData ι :=
  dirichletGraphGaussWeingartenPathData
    fSeriesModel phiSeriesModel
    (dirichletGraphChiDD fSeriesModel phiSeriesModel)
    (dirichletGraphChiDDD fSeriesModel phiSeriesModel phiPrimeSeriesModel)
    alpha A hA hAdef
    (fun j => fSeriesModel_pos (halpha j))
    (fSeriesModel_pos halphaSum)
    halpha halphaSum
    (fun _ hx => fSeriesModel_hasDerivAt hx)
    (fun _ hx => dirichletGraphChiDD_seriesModel_hasDerivAt hx)
    (fun _ => rfl)

/-- Unconditional Coordinate Gauss Equation for the reciprocal-trigamma series model
on the positive orthant `∀ j, 0 < alpha j`. -/
theorem dirichlet_graph_coordinate_gauss_equation_seriesModel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = fSeriesModel (∑ j, alpha j) - ∑ j, fSeriesModel (alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j) :
    let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA hAdef halpha halphaSum
    let D := P.toVectorData
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i k *
          dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A j l -
        dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A j k *
          dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i l := by
  dsimp only
  intro i j k l
  exact dirichlet_graph_coordinate_gauss_equation_concrete
    fSeriesModel phiSeriesModel
    (dirichletGraphChiDD fSeriesModel phiSeriesModel)
    (dirichletGraphChiDDD fSeriesModel phiSeriesModel phiPrimeSeriesModel)
    alpha A hA hAdef
    (fun r => fSeriesModel_pos (halpha r))
    (fSeriesModel_pos halphaSum)
    halpha halphaSum
    (fun _ hx => fSeriesModel_hasDerivAt hx)
    (fun _ hx => dirichletGraphChiDD_seriesModel_hasDerivAt hx)
    (fun _ => rfl) i j k l

end CurvatureFormalization