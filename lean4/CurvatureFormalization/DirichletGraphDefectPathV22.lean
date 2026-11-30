import CurvatureFormalization.DirichletGraphFrameDecompositionV18
import BetaCurvature.SeriesModel

/-!
# The derivative of the concrete graph's defect path

Along the coordinate path `alpha + t e_i`, the scalar graph defect is
`A(t) = f(sum alpha(t)) - sum_j f(alpha_j(t))`.  This file proves its derivative
from the one-dimensional derivative chain and the coordinate-basis identity.
It is a first concrete ingredient for differentiating the graph's timelike
normal; it does not by itself finish all tangent/normal coefficient derivatives.
-/

namespace CurvatureFormalization

/-- Scalar defect along the `i`-th coordinate path `alpha + t e_i`.
The aggregate argument is written as `t + sum alpha`; this equals the sum of
the coordinate path by `coordinateBasisVector_sum_eq_one`. -/
noncomputable def dirichletGraphDefectPath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  f (t + ∑ j, alpha j) -
    ∑ j, f (t * coordinateBasisVector i j + alpha j)

/-- The sum of the actual coordinate path is the aggregate affine path.
This equality is what identifies the first term in the defect path with the
time-coordinate of the embedded graph. -/
theorem coordinatePath_sum_eq_aggregate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (i : ι) (t : ℝ) :
    (∑ j, (t * coordinateBasisVector i j + alpha j)) =
      t + ∑ j, alpha j := by
  classical
  calc
    (∑ j, (t * coordinateBasisVector i j + alpha j)) =
        (∑ j, t * coordinateBasisVector i j) + ∑ j, alpha j := by
          rw [Finset.sum_add_distrib]
    _ = t * (∑ j, coordinateBasisVector i j) + ∑ j, alpha j := by
          rw [← Finset.mul_sum]
    _ = t + ∑ j, alpha j := by
          rw [coordinateBasisVector_sum_eq_one]
          ring

/-- The defect path is exactly the graph defect evaluated along the coordinate
path; the aggregate formula is not a separate modelling assumption. -/
theorem dirichletGraphDefectPath_eq_coordinatePath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) :
    dirichletGraphDefectPath f alpha i t =
      f (∑ j, (t * coordinateBasisVector i j + alpha j)) -
        ∑ j, f (t * coordinateBasisVector i j + alpha j) := by
  rw [coordinatePath_sum_eq_aggregate]
  rfl

/-- At the base point, the defect path equals the usual graph defect. -/
theorem dirichletGraphDefectPath_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) :
    dirichletGraphDefectPath f alpha i 0 =
      f (∑ j, alpha j) - ∑ j, f (alpha j) := by
  classical
  simp [dirichletGraphDefectPath]

/-- The derivative of the defect along a coordinate path is the difference
between the derivative at the aggregate coordinate and at the moved coordinate.
No graph-specific derivative is assumed: it follows by the chain and finite-sum
rules from `f' = phi` on the positive half-line. -/
theorem dirichletGraphDefectPath_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (alpha : ι → ℝ) (i : ι)
    (halpha : ∀ j, 0 < alpha j)
    (hsum : 0 < ∑ j, alpha j) :
    HasDerivAt (fun t : ℝ => dirichletGraphDefectPath f alpha i t)
      (phi (∑ j, alpha j) - phi (alpha i)) 0 := by
  classical
  have hcoord : ∀ j, HasDerivAt
      (fun t : ℝ => t * coordinateBasisVector i j + alpha j)
      (coordinateBasisVector i j) 0 := by
    intro j
    have hmul : HasDerivAt
        (fun t : ℝ => t * coordinateBasisVector i j)
        (coordinateBasisVector i j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i j)
    exact hmul.add_const (alpha j)
  have hterm : ∀ j, HasDerivAt
      (fun t : ℝ => f (t * coordinateBasisVector i j + alpha j))
      (phi (alpha j) * coordinateBasisVector i j) 0 := by
    intro j
    have houter : HasDerivAt f (phi (alpha j)) (0 * coordinateBasisVector i j + alpha j) := by
      simpa using hf (alpha j) (halpha j)
    have hcomp := houter.comp 0 (hcoord j)
    simpa using hcomp
  have hsumRaw : HasDerivAt
      (fun t : ℝ => ∑ j, f (t * coordinateBasisVector i j + alpha j))
      (∑ j, phi (alpha j) * coordinateBasisVector i j) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hsumCoefficient :
      (∑ j, phi (alpha j) * coordinateBasisVector i j) = phi (alpha i) := by
    have hcongr :
        (∑ j, phi (alpha j) * coordinateBasisVector i j) =
        ∑ j, if j = i then phi (alpha i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · subst hji
        simp [coordinateBasisVector]
      · have hij : i ≠ j := Ne.symm hji
        simp [coordinateBasisVector, hji, hij]
    rw [hcongr]
    simp
  have hsumF : HasDerivAt
      (fun t : ℝ => ∑ j, f (t * coordinateBasisVector i j + alpha j))
      (phi (alpha i)) 0 := by
    simpa [hsumCoefficient] using hsumRaw
  have hlinear : HasDerivAt (fun t : ℝ => t + ∑ j, alpha j) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (∑ j, alpha j)
  have haggregate : HasDerivAt
      (fun t : ℝ => f (t + ∑ j, alpha j))
      (phi (∑ j, alpha j)) 0 := by
    have houter : HasDerivAt f (phi (∑ j, alpha j)) (0 + ∑ j, alpha j) := by
      simpa using hf (∑ j, alpha j) hsum
    have hcomp := houter.comp 0 hlinear
    simpa using hcomp
  change HasDerivAt
    (fun t : ℝ => f (t + ∑ j, alpha j) -
      ∑ j, f (t * coordinateBasisVector i j + alpha j)) _ _
  simpa [dirichletGraphDefectPath] using haggregate.sub hsumF

/-- Concrete series-model specialization of the graph-defect path derivative. -/
theorem dirichletGraphDefectPath_seriesModel_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (i : ι)
    (halpha : ∀ j, 0 < alpha j)
    (hsum : 0 < ∑ j, alpha j) :
    HasDerivAt
      (fun t : ℝ => dirichletGraphDefectPath BetaCurvature.fSeriesModel alpha i t)
      (BetaCurvature.phiSeriesModel (∑ j, alpha j) -
        BetaCurvature.phiSeriesModel (alpha i)) 0 := by
  exact dirichletGraphDefectPath_hasDerivAt
    BetaCurvature.fSeriesModel BetaCurvature.phiSeriesModel
    (fun _ hx => BetaCurvature.fSeriesModel_hasDerivAt hx)
    alpha i halpha hsum

/-- The timelike unit-normal field along the concrete coordinate path
`alpha + t e_i`, expressed with its actual scalar defect path. -/
noncomputable def dirichletGraphNormalPath
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) :
    (ι → ℝ) × ℝ :=
  (fun j => Real.sqrt (f (t * coordinateBasisVector i j + alpha j)) /
      Real.sqrt (dirichletGraphDefectPath f alpha i t),
    Real.sqrt (f (t + ∑ j, alpha j)) /
      Real.sqrt (dirichletGraphDefectPath f alpha i t))

/-- The explicit normal path agrees with the normal defined from the embedded
graph and its defect function. -/
theorem dirichletGraphNormalPath_eq_coordinateNormal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (t : ℝ) :
    dirichletGraphNormalPath f alpha i t =
      dirichletLorentzianNormal f
        (fun j => t * coordinateBasisVector i j + alpha j)
        (dirichletGraphDefectPath f alpha i t) := by
  apply Prod.ext
  · rfl
  · simp [dirichletGraphNormalPath, dirichletLorentzianNormal,
      coordinatePath_sum_eq_aggregate]

/-- At zero, the actual normal path returns the normal at `alpha` whenever
`A` is the scalar graph defect. -/
theorem dirichletGraphNormalPath_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (A : ℝ)
    (hAdef : A = f (∑ j, alpha j) - ∑ j, f (alpha j)) :
    dirichletGraphNormalPath f alpha i 0 =
      dirichletLorentzianNormal f alpha A := by
  classical
  apply Prod.ext
  · funext j
    simp [dirichletGraphNormalPath, dirichletLorentzianNormal,
      dirichletGraphDefectPath, coordinateBasisVector, hAdef]
  · simp [dirichletGraphNormalPath, dirichletLorentzianNormal,
      dirichletGraphDefectPath, coordinateBasisVector, hAdef]

/-- Derivative of the spatial components of the concrete normal path.  The
normalization derivative is the derivative of `sqrt(A(t))`, where `A(t)` is
itself the actual graph defect, not an independent path variable. -/
theorem dirichletGraphNormalPath_spatial_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (i j : ι) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = f (∑ k, alpha k) - ∑ k, f (alpha k))
    (hcoord : ∀ k, 0 < f (alpha k))
    (_hsum : 0 < f (∑ k, alpha k))
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (halpha : ∀ k, 0 < alpha k) (halphaSum : 0 < ∑ k, alpha k) :
    HasDerivAt (fun t : ℝ => (dirichletGraphNormalPath f alpha i t).1 j)
      (((phi (alpha j) * coordinateBasisVector i j) /
          (2 * Real.sqrt (f (alpha j))) * Real.sqrt A -
        Real.sqrt (f (alpha j)) *
          ((phi (∑ k, alpha k) - phi (alpha i)) / (2 * Real.sqrt A))) /
        (Real.sqrt A) ^ 2) 0 := by
  classical
  have hApathValue : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero]
    exact hAdef.symm
  have hApathPos : 0 < dirichletGraphDefectPath f alpha i 0 := by
    rw [hApathValue]
    exact hA
  have hApathDeriv := dirichletGraphDefectPath_hasDerivAt
    f phi hf alpha i halpha halphaSum
  have hrootDenom : HasDerivAt
      (fun t : ℝ => Real.sqrt (dirichletGraphDefectPath f alpha i t))
      ((phi (∑ k, alpha k) - phi (alpha i)) /
        (2 * Real.sqrt A)) 0 := by
    simpa [hApathValue] using hApathDeriv.sqrt (ne_of_gt hApathPos)
  have hcoordinatePath : HasDerivAt
      (fun t : ℝ => f (t * coordinateBasisVector i j + alpha j))
      (phi (alpha j) * coordinateBasisVector i j) 0 := by
    have hmul : HasDerivAt
        (fun t : ℝ => t * coordinateBasisVector i j)
        (coordinateBasisVector i j) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (coordinateBasisVector i j)
    have hline := hmul.add_const (alpha j)
    have houter : HasDerivAt f (phi (alpha j)) (0 * coordinateBasisVector i j + alpha j) := by
      simpa using hf (alpha j) (halpha j)
    have hcomp := houter.comp 0 hline
    simpa using hcomp
  have hrootNumerator : HasDerivAt
      (fun t : ℝ => Real.sqrt (f (t * coordinateBasisVector i j + alpha j)))
      ((phi (alpha j) * coordinateBasisVector i j) /
        (2 * Real.sqrt (f (alpha j)))) 0 := by
    have hpositivePath : 0 < f (0 * coordinateBasisVector i j + alpha j) := by
      simpa using hcoord j
    have hroot := hcoordinatePath.sqrt (ne_of_gt hpositivePath)
    simpa using hroot
  have hdenNonzero :
      Real.sqrt (dirichletGraphDefectPath f alpha i 0) ≠ 0 := by
    rw [hApathValue]
    exact ne_of_gt (Real.sqrt_pos.2 hA)
  have hquotient := hrootNumerator.div hrootDenom hdenNonzero
  simpa [dirichletGraphNormalPath, hApathValue, coordinateBasisVector] using hquotient

/-- Derivative of the aggregate (time) component of the concrete normal path. -/
theorem dirichletGraphNormalPath_time_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = f (∑ k, alpha k) - ∑ k, f (alpha k))
    (_hcoord : ∀ k, 0 < f (alpha k))
    (hsum : 0 < f (∑ k, alpha k))
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (halpha : ∀ k, 0 < alpha k) (halphaSum : 0 < ∑ k, alpha k) :
    HasDerivAt (fun t : ℝ => (dirichletGraphNormalPath f alpha i t).2)
      (((phi (∑ k, alpha k) /
          (2 * Real.sqrt (f (∑ k, alpha k)))) * Real.sqrt A -
        Real.sqrt (f (∑ k, alpha k)) *
          ((phi (∑ k, alpha k) - phi (alpha i)) / (2 * Real.sqrt A))) /
        (Real.sqrt A) ^ 2) 0 := by
  classical
  have hApathValue : dirichletGraphDefectPath f alpha i 0 = A := by
    rw [dirichletGraphDefectPath_zero]
    exact hAdef.symm
  have hApathPos : 0 < dirichletGraphDefectPath f alpha i 0 := by
    rw [hApathValue]
    exact hA
  have hApathDeriv := dirichletGraphDefectPath_hasDerivAt
    f phi hf alpha i halpha halphaSum
  have hrootDenom : HasDerivAt
      (fun t : ℝ => Real.sqrt (dirichletGraphDefectPath f alpha i t))
      ((phi (∑ k, alpha k) - phi (alpha i)) /
        (2 * Real.sqrt A)) 0 := by
    simpa [hApathValue] using hApathDeriv.sqrt (ne_of_gt hApathPos)
  have hlinear : HasDerivAt (fun t : ℝ => t + ∑ k, alpha k) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (∑ k, alpha k)
  have haggregate : HasDerivAt
      (fun t : ℝ => f (t + ∑ k, alpha k))
      (phi (∑ k, alpha k)) 0 := by
    have houter : HasDerivAt f (phi (∑ k, alpha k)) (0 + ∑ k, alpha k) := by
      simpa using hf (∑ k, alpha k) halphaSum
    simpa using houter.comp 0 hlinear
  have hrootNumerator : HasDerivAt
      (fun t : ℝ => Real.sqrt (f (t + ∑ k, alpha k)))
      (phi (∑ k, alpha k) /
        (2 * Real.sqrt (f (∑ k, alpha k)))) 0 := by
    have hpositivePath : 0 < f (0 + ∑ k, alpha k) := by
      simpa using hsum
    simpa using haggregate.sqrt (ne_of_gt hpositivePath)
  have hdenNonzero :
      Real.sqrt (dirichletGraphDefectPath f alpha i 0) ≠ 0 := by
    rw [hApathValue]
    exact ne_of_gt (Real.sqrt_pos.2 hA)
  have hquotient := hrootNumerator.div hrootDenom hdenNonzero
  simpa [dirichletGraphNormalPath, hApathValue] using hquotient

/-- The general chain rule for the square root of a positive path.  This small
lemma isolates the derivative needed for the square-root factors in the graph
normal and avoids repeatedly reproving the nonzero side condition. -/
theorem positivePath_sqrt_hasDerivAt
    {uPath : ℝ → ℝ} {uDerivative : ℝ}
    (hu : HasDerivAt uPath uDerivative 0) (hpos : 0 < uPath 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt (uPath t))
      (uDerivative / (2 * Real.sqrt (uPath 0))) 0 := by
  exact hu.sqrt (ne_of_gt hpos)

end CurvatureFormalization
