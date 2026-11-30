import CurvatureFormalization.LorentzianEmbeddingDerivatives

/-!
# Coordinate frame and third variation of the concrete Dirichlet graph

This module makes the differentiability chain for the graph explicit through
third order.  In particular, derivatives of the actual coordinate tangent
frame are the mixed second variations, and derivatives of those second
variations are the third variations.  All permutation symmetries are proved
from multiplication commutativity, not postulated.

This still does not assert the Gauss--Weingarten decomposition: that separate
step requires proving the tangent/normal coefficients from the Gram inverse.
-/

namespace CurvatureFormalization

noncomputable section

/-- The `i`-th standard coordinate vector. -/
def coordinateBasisVector {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun j => if j = i then 1 else 0

/-- The `i`-th tangent frame vector of the graph, written using `chi'`. -/
def dirichletLorentzianCoordinateFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiD : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) : (ι → ℝ) × ℝ :=
  dirichletLorentzianFirstVariation chiD alpha (coordinateBasisVector i)

/-- The coordinate tangent frame at `alpha + t w`. -/
def dirichletLorentzianCoordinateFramePath {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiD : ℝ → ℝ) (alpha : ι → ℝ) (i : ι) (w : ι → ℝ) (t : ℝ) :
    (ι → ℝ) × ℝ :=
  dirichletLorentzianCoordinateFrame chiD (fun j => t * w j + alpha j) i

/-- Differentiate a coordinate frame in a coordinate direction: this is the
actual mixed second variation of the graph map. -/
theorem dirichlet_coordinate_frame_path_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (chiD chiDD : ℝ → ℝ)
    (hchiD : ∀ x, HasDerivAt chiD (chiDD x) x)
    (alpha w : ι → ℝ) (i : ι) :
    (∀ k, HasDerivAt
      (fun t : ℝ => (dirichletLorentzianCoordinateFramePath chiD alpha i w t).1 k)
      ((dirichletLorentzianSecondVariation chiDD alpha
        (coordinateBasisVector i) w).1 k) 0) ∧
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianCoordinateFramePath chiD alpha i w t).2)
      (dirichletLorentzianSecondVariation chiDD alpha
        (coordinateBasisVector i) w).2 0 := by
  constructor
  · intro k
    by_cases hki : k = i
    · subst k
      have h := dirichlet_first_variation_path_spatial_hasDerivAt
        chiD chiDD hchiD alpha (coordinateBasisVector i) w i
      simpa [dirichletLorentzianCoordinateFramePath,
        dirichletLorentzianCoordinateFrame, coordinateBasisVector,
        dirichletLorentzianFirstVariationPath,
        dirichletLorentzianFirstVariation,
        dirichletLorentzianSecondVariation] using h
    · have hconst : (fun t : ℝ =>
          (dirichletLorentzianCoordinateFramePath chiD alpha i w t).1 k) =
          fun _ : ℝ => 0 := by
        funext t
        simp [dirichletLorentzianCoordinateFramePath,
          dirichletLorentzianCoordinateFrame,
          dirichletLorentzianFirstVariation, coordinateBasisVector, hki]
      rw [hconst]
      simpa [dirichletLorentzianSecondVariation, coordinateBasisVector, hki] using
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · have h := dirichlet_first_variation_path_time_hasDerivAt
      chiD chiDD hchiD alpha (coordinateBasisVector i) w
    simpa [dirichletLorentzianCoordinateFramePath,
      dirichletLorentzianCoordinateFrame,
      dirichletLorentzianFirstVariationPath,
      dirichletLorentzianFirstVariation,
      dirichletLorentzianSecondVariation,
      coordinateBasisVector] using h

/-- The second variation evaluated along a straight path. -/
def dirichletLorentzianSecondVariationPath {ι : Type*} [Fintype ι]
    (chiDD : ℝ → ℝ) (alpha v w u : ι → ℝ) (t : ℝ) : (ι → ℝ) × ℝ :=
  dirichletLorentzianSecondVariation chiDD
    (fun i => t * u i + alpha i) v w

/-- Third mixed variation of the explicit graph. -/
def dirichletLorentzianThirdVariation {ι : Type*} [Fintype ι]
    (chiDDD : ℝ → ℝ) (alpha v w u : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => chiDDD (alpha i) * v i * w i * u i,
    chiDDD (∑ i, alpha i) * (∑ i, v i) * (∑ i, w i) * (∑ i, u i))

/-- Differentiate the spatial coordinates of the second variation. -/
theorem dirichlet_second_variation_path_spatial_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x, HasDerivAt chiDD (chiDDD x) x)
    (alpha v w u : ι → ℝ) (i : ι) :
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
      (0 * u i + alpha i) := by simpa using hchiDD (alpha i)
  have hcomp := hchiAt.comp 0 hlin
  have hfinal := (hcomp.mul_const (v i)).mul_const (w i)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

/-- Differentiate the aggregate/time coordinate of the second variation. -/
theorem dirichlet_second_variation_path_time_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chiDD chiDDD : ℝ → ℝ)
    (hchiDD : ∀ x, HasDerivAt chiDD (chiDDD x) x)
    (alpha v w u : ι → ℝ) :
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
      (∑ i, (0 * u i + alpha i)) := by simpa using hchiDD (∑ i, alpha i)
  have hcomp := hchiAt.comp 0 hlin'
  have hfinal := (hcomp.mul_const (∑ i, v i)).mul_const (∑ i, w i)
  simpa [dirichletLorentzianSecondVariationPath,
    dirichletLorentzianSecondVariation, mul_assoc, mul_left_comm, mul_comm] using hfinal

/-- Third mixed variation is symmetric under swapping any two directions. -/
theorem dirichletLorentzianThirdVariation_swap_vw
    {ι : Type*} [Fintype ι]
    (chiDDD : ℝ → ℝ) (alpha v w u : ι → ℝ) :
    dirichletLorentzianThirdVariation chiDDD alpha v w u =
      dirichletLorentzianThirdVariation chiDDD alpha w v u := by
  apply Prod.ext
  · funext i
    simp [dirichletLorentzianThirdVariation, mul_assoc, mul_left_comm, mul_comm]
  · simp [dirichletLorentzianThirdVariation, mul_assoc, mul_left_comm, mul_comm]

theorem dirichletLorentzianThirdVariation_swap_wu
    {ι : Type*} [Fintype ι]
    (chiDDD : ℝ → ℝ) (alpha v w u : ι → ℝ) :
    dirichletLorentzianThirdVariation chiDDD alpha v w u =
      dirichletLorentzianThirdVariation chiDDD alpha v u w := by
  apply Prod.ext
  · funext i
    simp [dirichletLorentzianThirdVariation, mul_assoc, mul_left_comm, mul_comm]
  · simp [dirichletLorentzianThirdVariation, mul_assoc, mul_left_comm, mul_comm]

end

end CurvatureFormalization
